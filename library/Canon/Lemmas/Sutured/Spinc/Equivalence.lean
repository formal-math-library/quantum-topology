/-
Homologous fields of a sutured manifold form an equivalence relation.
-/
import Canon.Sutured.Spinc

/-!
# Homologous fields with the boundary condition

On compatible fields the relation `Sutured.SuturedManifold.AreHomologousFields` is reflexive,
symmetric and transitive, so two of them give the same `Spin^c` structure exactly when they are
homologous.  Straight segments between fields with the boundary condition keep it.

## Main results

* `Sutured.SuturedManifold.IsBoundaryVector.segment`: the boundary condition is convex.
* `Sutured.SuturedManifold.AreHomologousFields.trans`: transitivity.
* `Sutured.SuturedManifold.Spinc.mk_eq_mk_iff`: equal classes are homologous fields.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace Sutured.SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The outward vectors at a point form a convex set. -/
theorem isOutwardPointing_segment {x : M} {u v : TangentSpace (𝓡∂ 3) x}
    (hu : IsOutwardPointing (𝓡∂ 3) x u) (hv : IsOutwardPointing (𝓡∂ 3) x v) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : IsOutwardPointing (𝓡∂ 3) x ((1 - t) • u + t • v) := by
  obtain ⟨hb, ε, hε, hu⟩ := hu
  obtain ⟨-, δ, hδ, hv⟩ := hv
  refine ⟨hb, min ε δ, lt_min hε hδ, fun s hs hs' => ?_⟩
  have h := (𝓡∂ 3).convex_range.interior (hu s hs (hs'.trans_le (min_le_left _ _)))
    (hv s hs (hs'.trans_le (min_le_right _ _))) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  convert h using 1
  change _ - s • ((1 - t) • @id (EuclideanSpace ℝ (Fin 3)) u +
    t • @id (EuclideanSpace ℝ (Fin 3)) v) = _
  module

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}

/-- The boundary condition is convex. -/
theorem IsBoundaryVector.segment {x : M} {u v : TangentSpace (𝓡∂ 3) x}
    (hu : γ.IsBoundaryVector x u) (hv : γ.IsBoundaryVector x v) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : γ.IsBoundaryVector x ((1 - t) • u + t • v) := by
  refine ⟨fun h => isOutwardPointing_segment (hu.1 h) (hv.1 h) ht, fun h => ?_,
    fun i z s hs he => ?_⟩
  · have e : -((1 - t) • u + t • v) = (1 - t) • -u + t • -v := by module
    exact e ▸ isOutwardPointing_segment (hu.2.1 h) (hv.2.1 h) ht
  · obtain ⟨a, ha, hau⟩ := hu.2.2 i z s hs he
    obtain ⟨b, hb, hbv⟩ := hv.2.2 i z s hs he
    refine ⟨(1 - t) * a + t * b, ?_, ?_⟩
    · rcases ht.2.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) ha) (mul_nonneg ht.1 hb.le)
      · simpa [h] using hb
    · change (1 - t) • @id (EuclideanSpace ℝ (Fin 3)) u + t • @id (EuclideanSpace ℝ (Fin 3)) v = _
      rw [show @id (EuclideanSpace ℝ (Fin 3)) u = _ from hau,
        show @id (EuclideanSpace ℝ (Fin 3)) v = _ from hbv]
      module

variable {u v w : ∀ x : M, TangentSpace (𝓡∂ 3) x}

/-- A compatible field is homologous to itself. -/
theorem IsBoundaryCompatible.areHomologousFields_self (hu : γ.IsBoundaryCompatible u) :
    γ.AreHomologousFields u u := fun _ _ =>
  ⟨fun _ => u, (hu.1.comp continuous_snd).continuousOn, fun _ _ y _ => ⟨hu.2.1 y, hu.2.2.1 y⟩,
    fun _ _ => ⟨rfl, rfl⟩⟩

/-- Being homologous is symmetric: homotopies run backwards. -/
theorem AreHomologousFields.symm (h : γ.AreHomologousFields u v) :
    γ.AreHomologousFields v u := fun x hx => by
  obtain ⟨F, hF, hF', hF''⟩ := h x hx
  refine ⟨fun t => F (1 - t), ?_,
    fun t ht y hy => hF' (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ y hy,
    fun y hy => ⟨by simpa using (hF'' y hy).2, by simpa using (hF'' y hy).1⟩⟩
  refine hF.comp (f := fun p : ℝ × M => (1 - p.1, p.2)) (by fun_prop) ?_
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  exact ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, hy⟩

/-- Being homologous is transitive: one homotopy runs after the other. -/
theorem AreHomologousFields.trans (h : γ.AreHomologousFields u v)
    (h' : γ.AreHomologousFields v w) : γ.AreHomologousFields u w := fun x hx => by
  obtain ⟨F, hF, hF', hF''⟩ := h x hx
  obtain ⟨G, hG, hG', hG''⟩ := h' x hx
  classical
  refine ⟨fun t => if t ≤ 1 / 2 then F (2 * t) else G (2 * t - 1), ?_, fun t ht y hy => ?_,
    fun y hy => ⟨?_, ?_⟩⟩
  · have e : (fun p : ℝ × M => (⟨p.2, (if p.1 ≤ 1 / 2 then F (2 * p.1) else G (2 * p.1 - 1)) p.2⟩ :
          TangentBundle (𝓡∂ 3) M)) = fun p : ℝ × M => if p.1 ≤ 1 / 2 then
          (⟨p.2, F (2 * p.1) p.2⟩ : TangentBundle (𝓡∂ 3) M) else ⟨p.2, G (2 * p.1 - 1) p.2⟩ := by
      funext p; split_ifs <;> rfl
    rw [e]
    refine ContinuousOn.if (fun p hp => ?_) ?_ ?_
    · have hp' : p.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hp.2
      have h1 := (hF'' p.2 hp.1.2).2
      have h2 := (hG'' p.2 hp.1.2).1
      rw [show 2 * p.1 = 1 by linarith, show (1 : ℝ) - 1 = 0 by norm_num, h1, h2]
    · refine hF.comp (f := fun p : ℝ × M => (2 * p.1, p.2)) (by fun_prop) fun p hp => ?_
      have hp' : p.1 ≤ 1 / 2 := (isClosed_le continuous_fst continuous_const).closure_subset hp.2
      exact ⟨⟨by linarith [hp.1.1.1], by linarith⟩, hp.1.2⟩
    · refine hG.comp (f := fun p : ℝ × M => (2 * p.1 - 1, p.2)) (by fun_prop) fun p hp => ?_
      have hp' : p ∈ closure {b : ℝ × M | 1 / 2 ≤ b.1} :=
        closure_mono (fun b hb => (not_le.1 hb).le) hp.2
      have hp'' : 1 / 2 ≤ p.1 := (isClosed_le continuous_const continuous_fst).closure_subset hp'
      exact ⟨⟨by linarith, by linarith [hp.1.1.2]⟩, hp.1.2⟩
  · by_cases h2 : t ≤ 1 / 2
    · simp only [h2, if_true]
      exact hF' (2 * t) ⟨by linarith [ht.1], by linarith⟩ y hy
    · simp only [h2, if_false]
      exact hG' (2 * t - 1) ⟨by linarith [not_le.1 h2], by linarith [ht.2]⟩ y hy
  · norm_num
    exact (hF'' y hy).1
  · norm_num
    exact (hG'' y hy).2

/-- Two compatible fields give one `Spin^c` structure exactly when they are homologous. -/
theorem Spinc.mk_eq_mk_iff (hu : γ.IsBoundaryCompatible u) (hv : γ.IsBoundaryCompatible v) :
    Spinc.mk γ u hu = Spinc.mk γ v hv ↔ γ.AreHomologousFields u v := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  have he : Equivalence fun a b : {w : ∀ x : M, TangentSpace (𝓡∂ 3) x //
      γ.IsBoundaryCompatible w} => γ.AreHomologousFields a.1 b.1 :=
    ⟨fun a => a.2.areHomologousFields_self, fun h => h.symm, fun h h' => h.trans h'⟩
  exact he.eqvGen_iff.1 (Quot.eqvGen_exact h)

end Sutured.SuturedManifold
