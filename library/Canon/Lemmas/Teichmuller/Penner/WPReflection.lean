/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FareySet.LiftTranslates
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Teichmuller.Penner.WPGauge

/-!
# A reflection of the surface reverses the two-form

A homeomorphism of the surface with a lift that reverses the cyclic order of the cusps carries a
triangulation to one on the same Farey set whose faces list their sides in the opposite order.
Reading the lambda lengths of the carried edges is a smooth map of the logarithms of lambda
lengths, and it changes the sign of the two-form.

## Main statements

* `FareySet.IdealTriangulation.exists_reversed_triangulation`: the carried triangulation.
* `Teichmuller.Penner.exists_reflected`: the smooth map and the change of sign.
-/

open Filter Topology Set Surface

namespace FareySet.IdealTriangulation

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The reflection of the triangle carries the vertices. -/
theorem tendsto_mirror_vertexFilter {i j : Fin 3} (h : Equiv.swap (0 : Fin 3) 1 j = i) :
    Tendsto Surface.IdealTriangulation.mirror (vertexFilter i) (vertexFilter j) := by
  refine tendsto_comap_iff.2 ?_
  have e : ((fun z : idealTriangle => (z : Fin 3 → ℝ) j) ∘ Surface.IdealTriangulation.mirror) =
      fun z : idealTriangle => (z : Fin 3 → ℝ) i := funext fun z => by
    simp [h]
  rw [e]
  exact tendsto_comap

/-- **The carried triangulation.**  A lift reversing the cyclic order of the cusps carries the
triangulation to one on the same Farey set, over faces with the sides in opposite order. -/
theorem exists_reversed_triangulation (T : IdealTriangulation G p cusp ι) (m : S ≃ₜ S)
    (Ψ : E ≃ₜ E) (hm : ∀ e, m (p e) = p (Ψ e)) (φ : C ≃ C)
    (hφ : ∀ c, map Ψ (cusp c) = cusp (φ c))
    (hrev : ∀ a b c, sbtw a b c → sbtw (φ c) (φ b) (φ a)) :
    ∃ T₁ : IdealTriangulation G p cusp ι, (∀ s, T₁.label s = T.label (s.map φ.symm)) ∧
      ∀ {F : Type} (side : F → Fin 3 → ι), LiesOver G T.label side →
        LiesOver G T₁.label fun f k => side f (-k) := by
  have := T.isFareyAction
  have hφ' : ∀ c, map Ψ.symm (cusp c) = cusp (φ.symm c) := fun c => by
    conv_lhs => rw [← φ.apply_symm_apply c, ← hφ, map_map, Homeomorph.symm_comp_self, map_id]
  have hsmul := exists_smul_cusp_eq T m Ψ hm hφ
  have hsmul' := exists_smul_cusp_eq T m.symm Ψ.symm
    (fun e => by rw [m.symm_apply_eq, hm, Ψ.apply_symm_apply]) (φ := φ.symm) hφ'
  have hcross : ∀ s t : Sym2 C, Crosses s t → Crosses (s.map φ) (t.map φ) := by
    intro s t
    induction s using Sym2.ind with
    | _ a b =>
      induction t using Sym2.ind with
      | _ c d =>
        simp only [Sym2.map_mk, crosses_iff]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inr ⟨hrev _ _ _ h2, hrev _ _ _ h1⟩
        · exact Or.inl ⟨hrev _ _ _ h2, hrev _ _ _ h1⟩
  have hcross' : ∀ s t : Sym2 C, Crosses s t → Crosses (s.map φ.symm) (t.map φ.symm) := by
    have hrev' : ∀ a b c, sbtw a b c → sbtw (φ.symm c) (φ.symm b) (φ.symm a) := by
      intro a b c h
      have hab : φ.symm a ≠ φ.symm b := fun e => sbtw_irrefl_left (φ.symm.injective e ▸ h)
      have hbc : φ.symm b ≠ φ.symm c := fun e => sbtw_irrefl_right (φ.symm.injective e ▸ h)
      have hac : φ.symm a ≠ φ.symm c := fun e => sbtw_irrefl_left_right (φ.symm.injective e ▸ h)
      rcases sbtw_or_sbtw hac.symm hbc.symm hab with h' | h'
      · have := hrev _ _ _ h'
        simp only [Equiv.apply_symm_apply] at this
        exact absurd (sbtw_cyclic_left (sbtw_cyclic_left this)) (sbtw_asymm h)
      · exact h'
    intro s t
    induction s using Sym2.ind with
    | _ a b =>
      induction t using Sym2.ind with
      | _ c d =>
        simp only [Sym2.map_mk, crosses_iff]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inr ⟨hrev' _ _ _ h2, hrev' _ _ _ h1⟩
        · exact Or.inl ⟨hrev' _ _ _ h2, hrev' _ _ _ h1⟩
  have hmm : ∀ s : Sym2 C, (s.map φ).map φ.symm = s ∧ (s.map φ.symm).map φ = s := fun s => by
    simp [Sym2.map_map]
  have hcor : ∀ v x y, IsCorner (fun s => T.label (s.map φ.symm)) v x y →
      IsCorner T.label (φ.symm v) (φ.symm y) (φ.symm x) := by
    rintro v x y ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hne : φ.symm v ≠ φ.symm x ∧ φ.symm x ≠ φ.symm y ∧ φ.symm v ≠ φ.symm y :=
        ⟨fun e => sbtw_irrefl_left (φ.symm.injective e ▸ h1),
          fun e => sbtw_irrefl_right (φ.symm.injective e ▸ h1),
          fun e => sbtw_irrefl_left_right (φ.symm.injective e ▸ h1)⟩
      rcases sbtw_or_sbtw hne.2.2 hne.1 hne.2.1.symm with h' | h'
      · exact h'
      · have := hrev _ _ _ h'
        simp only [Equiv.apply_symm_apply] at this
        exact absurd this (sbtw_asymm h1)
    · simpa [Sym2.eq_swap (a := φ.symm v)] using h4
    · simpa [Sym2.eq_swap (a := φ.symm y)] using h3
    · simpa [Sym2.eq_swap (a := φ.symm x)] using h2
  have hcor' : ∀ v x y, IsCorner T.label v x y →
      IsCorner (fun s => T.label (s.map φ.symm)) (φ v) (φ y) (φ x) := by
    rintro v x y ⟨h1, h2, h3, h4⟩
    exact ⟨sbtw_cyclic_left (sbtw_cyclic_left (hrev _ _ _ h1)),
      by simpa [Sym2.eq_swap (a := v)] using h4, by simpa [Sym2.eq_swap (a := y)] using h3,
      by simpa [Sym2.eq_swap (a := x)] using h2⟩
  have hpi : ∀ {F : Type} (side : F → Fin 3 → ι) (π : C × C × C → F × Fin 3),
      (∀ v x y, IsCorner T.label v x y →
        T.label s(v, x) = some (side (π (v, x, y)).1 (π (v, x, y)).2)) →
      (∀ v x y, IsCorner T.label v x y →
        π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1)) →
      (∀ c : F × Fin 3, ∃ v x y, IsCorner T.label v x y ∧ π (v, x, y) = c) →
      (∀ v x y v' x' y', IsCorner T.label v x y → IsCorner T.label v' x' y' →
        (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))) →
      ∃ π' : C × C × C → F × Fin 3,
        ((∀ v x y, IsCorner (fun s => T.label (s.map φ.symm)) v x y →
          T.label (Sym2.map φ.symm s(v, x)) = some (side (π' (v, x, y)).1 (-(π' (v, x, y)).2))) ∧
        (∀ v x y, IsCorner (fun s => T.label (s.map φ.symm)) v x y →
          π' (x, y, v) = ((π' (v, x, y)).1, (π' (v, x, y)).2 + 1)) ∧
        (∀ c : F × Fin 3, ∃ v x y, IsCorner (fun s => T.label (s.map φ.symm)) v x y ∧ π' (v, x, y) = c) ∧
        ∀ v x y v' x' y', IsCorner (fun s => T.label (s.map φ.symm)) v x y → IsCorner (fun s => T.label (s.map φ.symm)) v' x' y' →
          (π' (v, x, y) = π' (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))) ∧
          ∀ v x y, π' (v, x, y) =
            ((π (φ.symm v, φ.symm y, φ.symm x)).1,
              1 - (π (φ.symm v, φ.symm y, φ.symm x)).2) := by
    intro F side π hlab hrot hsurj heq
    have k1 : ∀ k : Fin 3, -(1 - k) = k + 1 + 1 ∧ 1 - (k + 1) + 1 = 1 - k ∧
        1 - (1 - k) = k := by decide
    refine ⟨fun q => ((π (φ.symm q.1, φ.symm q.2.2, φ.symm q.2.1)).1,
      1 - (π (φ.symm q.1, φ.symm q.2.2, φ.symm q.2.1)).2), ⟨?_, ?_, ?_, ?_⟩, fun v x y => rfl⟩
    · intro v x y hc
      have h := hcor v x y hc
      have h' := hlab _ _ _ h.rotate.rotate
      rw [hrot _ _ _ h.rotate, hrot _ _ _ h] at h'
      simp only [Sym2.map_mk, (k1 _).1]
      rw [Sym2.eq_swap]
      exact h'
    · intro v x y hc
      have h := hcor v x y hc
      -- the corner at the next vertex is the previous one of the carried face
      have h2 := hrot _ _ _ (hcor x y v hc.rotate)
      dsimp only
      rw [h2]
      exact Prod.ext rfl ((k1 _).2.1).symm
    · intro c
      obtain ⟨v, y, x, hc, hq⟩ := hsurj (c.1, 1 - c.2)
      refine ⟨φ v, φ x, φ y, hcor' v y x hc, ?_⟩
      simp only [Equiv.symm_apply_apply, hq]
      exact Prod.ext rfl (k1 _).2.2
    · intro v x y v' x' y' hc hc'
      have key := heq _ _ _ _ _ _ (hcor v x y hc) (hcor v' x' y' hc')
      simp only [Prod.smul_mk, Prod.mk.injEq] at key ⊢
      constructor
      · rintro ⟨e1, e2⟩
        obtain ⟨g, g1, g2, g3⟩ := key.1 (Prod.ext e1 (sub_right_injective e2))
        obtain ⟨g', hg'⟩ := hsmul g
        have hh : ∀ a b, g • φ.symm a = φ.symm b → g' • a = b := fun a b h => by
          have := hg' (φ.symm a)
          rwa [h, φ.apply_symm_apply, φ.apply_symm_apply, eq_comm] at this
        exact ⟨g', hh _ _ g1, hh _ _ g3, hh _ _ g2⟩
      · rintro ⟨g, rfl, rfl, rfl⟩
        obtain ⟨g', hg'⟩ := hsmul' g
        have e := key.2 ⟨g', (hg' v).symm, (hg' y).symm, (hg' x).symm⟩
        exact ⟨congrArg Prod.fst e, congrArg (1 - ·.2) e⟩
  refine ⟨{ T with
    label := fun s => T.label (s.map φ.symm)
    label_smul := fun g s => by
      obtain ⟨g', hg'⟩ := hsmul' g
      have e : (s.map fun x => g • x).map φ.symm = (s.map φ.symm).map fun x => g' • x := by
        simp only [Sym2.map_map, Function.comp_def, hg']
      simp only [e, T.label_smul]
    exists_smul_eq := fun s t i hs ht => by
      obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ i hs ht
      obtain ⟨g', hg'⟩ := hsmul g
      refine ⟨g', ?_⟩
      have := congrArg (Sym2.map φ) hg
      simpa [Sym2.map_map, Function.comp_def, hg'] using this
    exists_label_eq := fun i => by
      obtain ⟨s, hs⟩ := T.exists_label_eq i
      exact ⟨s.map φ, by rw [(hmm s).1, hs]⟩
    label_eq_none_of_isDiag := fun s hs =>
      T.label_eq_none_of_isDiag _ ((Sym2.isDiag_map φ.symm.injective).2 hs)
    not_crosses := fun s t hs ht h => T.not_crosses _ _ hs ht (hcross' s t h)
    finite_crosses := fun s => ((T.finite_crosses (s.map φ.symm)).image (Sym2.map φ)).subset
      fun t ht => ⟨t.map φ.symm, ⟨ht.1, hcross' s t ht.2⟩, (hmm t).2⟩
    exists_crosses := fun s hs hn => by
      obtain ⟨t, ht, h⟩ := T.exists_crosses _
        (fun h => hs ((Sym2.isDiag_map φ.symm.injective).1 h)) hn
      refine ⟨t.map φ, by rwa [(hmm t).1], ?_⟩
      have := hcross _ _ h
      rwa [(hmm s).2] at this
    exists_surface := ?_ }, fun s => rfl, ?_⟩
  · obtain ⟨n, T₀, π, h1, h2, h3, h4, h5⟩ := T.exists_surface
    obtain ⟨π', ⟨q1, q2, q3, q4⟩, he⟩ := hpi T₀.side π h1 h2 h3 h4
    refine ⟨n, (T₀.congr m).mirrored, π', fun v x y hc => ?_, q2, q3, q4, fun v x y hc => ?_⟩
    · exact (q1 v x y hc).trans rfl
    obtain ⟨L, hL, hLp, l0, l1, l2⟩ := h5 _ _ _ (hcor v x y hc)
    refine ⟨fun z => Ψ (L (Surface.IdealTriangulation.mirror z)),
      Ψ.continuous.comp (hL.comp Surface.IdealTriangulation.mirror.continuous), fun z => ?_,
      ?_, ?_, ?_⟩
    · rw [← hm, hLp, he]
      simp
    all_goals
      generalize hk : (π (φ.symm v, φ.symm y, φ.symm x)).2 = k at l0 l1 l2
      rw [he, hk]
    · have e : Equiv.swap (0 : Fin 3) 1 k = 1 - k := by clear * - k; revert k; decide
      have h := (l0.comp (tendsto_mirror_vertexFilter e))
      have := (tendsto_map (f := Ψ)).comp h
      rwa [hφ, φ.apply_symm_apply] at this
    · have e : Equiv.swap (0 : Fin 3) 1 (k + 2) = 1 - k + 1 := by clear * - k; revert k; decide
      have h := (l2.comp (tendsto_mirror_vertexFilter e))
      have := (tendsto_map (f := Ψ)).comp h
      rwa [hφ, φ.apply_symm_apply] at this
    · have e : Equiv.swap (0 : Fin 3) 1 (k + 1) = 1 - k + 2 := by clear * - k; revert k; decide
      have h := (l1.comp (tendsto_mirror_vertexFilter e))
      have := (tendsto_map (f := Ψ)).comp h
      rwa [hφ, φ.apply_symm_apply] at this
  · rintro F side ⟨π, h1, h2, h3, h4⟩
    obtain ⟨π', ⟨q1, q2, q3, q4⟩, -⟩ := hpi side π h1 h2 h3 h4
    exact ⟨π', q1, q2, q3, q4⟩

end FareySet.IdealTriangulation

namespace Teichmuller.Penner

open Matrix FareySet FareySet.IdealTriangulation FareySet.Developing
open scoped ContDiff

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι]
  {T : FareySet.IdealTriangulation G p cusp ι} {B : BaseFace T}

omit [Fintype ι] in
/-- Sides read in the opposite order change the sign of the two-form. -/
theorem sideForm_neg_side {F : Type} [Fintype F] (side : F → Fin 3 → ι) (X Y : ι → ℝ) :
    sideForm (fun f k => side f (-k)) X Y = -sideForm side X Y := by
  simp only [sideForm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Fin.sum_univ_three]
  simp [show (-1 : Fin 3) = 2 from rfl, show (-2 : Fin 3) = 1 from rfl,
    show (1 + 1 : Fin 3) = 2 from rfl, show (2 + 1 : Fin 3) = 0 from rfl]
  ring

/-- The derivative of the logarithm of the determinant of two vectors. -/
theorem fderiv_log_abs_det_logVec {a b : C} (hab : a ≠ b) (y v : ι → ℝ) :
    fderiv ℝ (fun z => Real.log |det (of ![logVec T B z a, logVec T B z b])|) y v =
      dlogDet (logVec T B y a) (logVec T B y b)
        (fun i => fderiv ℝ (fun z => logVec T B z a i) y v)
        (fun i => fderiv ℝ (fun z => logVec T B z b i) y v) := by
  have hsm : ContDiff ℝ ∞ fun z => Real.log |det (of ![logVec T B z a, logVec T B z b])| := by
    simp only [det_pair, Real.log_abs]
    refine ContDiff.log (((contDiff_logVec a 0).mul (contDiff_logVec b 1)).sub
      ((contDiff_logVec a 1).mul (contDiff_logVec b 0))) fun z => ?_
    have := det_logVec_ne_zero (T := T) (B := B) z hab
    simpa only [det_pair] using this
  have h1 := hasDerivAt_line hsm y v
  have h2 := hasDerivAt_log_abs_det (u := fun t => logVec T B (y + t • v) a)
    (v := fun t => logVec T B (y + t • v) b)
    (fun i => hasDerivAt_line (contDiff_logVec a i) y v)
    (fun i => hasDerivAt_line (contDiff_logVec b i) y v)
    (det_logVec_ne_zero (T := T) (B := B) _ hab)
  simp only [zero_smul, add_zero] at h2
  exact h1.unique h2

/-- Translates of a pair of cusps have vectors with the same determinant up to sign. -/
theorem abs_det_logVec_smul (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b) (g : G) (a b : C)
    (y : ι → ℝ) : |det (of ![logVec T B y (g • a), logVec T B y (g • b)])| =
      |det (of ![logVec T B y a, logVec T B y b])| := by
  obtain ⟨ρ, hρ, -, hsgn⟩ := exists_holonomy (T := T) (B := B) hin
  obtain ⟨s, hs, ha⟩ := hsgn g a
  obtain ⟨t, ht, hb⟩ := hsgn g b
  have hd := det_mulVec_pair (ρ g y) (logVec T B y a) (logVec T B y b)
  rw [hρ, one_mul] at hd
  rw [← hd, ha y, hb y]
  simp only [det_pair, Pi.smul_apply, smul_eq_mul]
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    (try simp only [one_mul, neg_mul, mul_neg, neg_neg]) <;>
    first | rfl | (rw [← abs_neg]; ring_nf)

/-- **The reflected lambda lengths.**  A homeomorphism of the surface with a lift reversing the
cyclic order of the cusps gives a smooth map of the logarithms of lambda lengths, reading the
carried edges, which reverses the two-form. -/
theorem exists_reflected (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b) (m : S ≃ₜ S)
    (Ψ : E ≃ₜ E) (hm : ∀ e, m (p e) = p (Ψ e)) (φ : C ≃ C)
    (hφ : ∀ c, map Ψ (cusp c) = cusp (φ c))
    (hrev : ∀ a b c, sbtw a b c → sbtw (φ c) (φ b) (φ a)) :
    ∃ σ : (ι → ℝ) → ι → ℝ, ContDiff ℝ ∞ σ ∧
      (∀ y a b i, T.label s(a, b) = some i →
        σ y i = Real.log |det (of ![logVec T B y (φ a), logVec T B y (φ b)])|) ∧
      ∀ {F : Type} [Fintype F] {side : F → Fin 3 → ι}, LiesOver G T.label side →
        ∀ y v w, sideForm side (fderiv ℝ σ y v) (fderiv ℝ σ y w) = -sideForm side v w := by
  obtain ⟨T₁, hlab, hlies⟩ := T.exists_reversed_triangulation m Ψ hm φ hφ hrev
  have hex : ∀ i : ι, ∃ q : C × C, T.label s(q.1, q.2) = some i := fun i => by
    obtain ⟨s, hs⟩ := T.exists_label_eq i
    induction s using Sym2.ind with
    | _ a b => exact ⟨(a, b), hs⟩
  choose q hq using hex
  set σ : (ι → ℝ) → ι → ℝ := fun y i =>
    Real.log |det (of ![logVec T B y (φ (q i).1), logVec T B y (φ (q i).2)])| with hσ
  have hqne : ∀ i, φ (q i).1 ≠ φ (q i).2 := fun i h =>
    (T.isEdge_of_label_eq_some (hq i)).ne (φ.injective h)
  have hσs : ContDiff ℝ ∞ σ := contDiff_pi.2 fun i => by
    simp only [hσ, det_pair, Real.log_abs]
    refine ContDiff.log (((contDiff_logVec _ 0).mul (contDiff_logVec _ 1)).sub
      ((contDiff_logVec _ 1).mul (contDiff_logVec _ 0))) fun z => ?_
    have := det_logVec_ne_zero (T := T) (B := B) z (hqne i)
    simpa only [det_pair] using this
  have hval : ∀ y a b i, T.label s(a, b) = some i →
      σ y i = Real.log |det (of ![logVec T B y (φ a), logVec T B y (φ b)])| := by
    intro y a b i h
    obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ i h (hq i)
    obtain ⟨g', hg'⟩ := T.exists_smul_cusp_eq m Ψ hm hφ g
    have e := abs_det_logVec_smul (B := B) hin g' (φ a) (φ b) y
    rw [← hg', ← hg'] at e
    rw [Sym2.map_mk, Sym2.eq_iff] at hg
    rcases hg with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at e <;> simp only [hσ, ← e]
    rw [det_pair, det_pair, abs_sub_comm]
    ring_nf
  refine ⟨σ, hσs, hval, fun {F} _ side hlo y v w => ?_⟩
  set u := fun c => logVec T B y c with hu
  set δ : (ι → ℝ) → C → Fin 2 → ℝ := fun v c i =>
    fderiv ℝ (fun z => logVec T B z c i) y v with hδ
  have hinv : ∀ v (g : G) a b, dlogDet (u (g • a)) (u (g • b)) (δ v (g • a)) (δ v (g • b)) =
      dlogDet (u a) (u b) (δ v a) (δ v b) := by
    intro v g a b
    rcases eq_or_ne a b with rfl | hab
    · simp [dlogDet, det_pair, mul_comm]
    have e := fderiv_log_abs_det_logVec (T := T) (B := B) (a := g • a) (b := g • b)
      (fun h => hab (MulAction.injective g h)) y v
    rw [← fderiv_log_abs_det_logVec hab y v, ← e]
    simp only [abs_det_logVec_smul hin]
  have hvar : ∀ v, IsEdgeVariation T₁ u (δ v) (fderiv ℝ σ y v) := by
    intro v a b i h
    rw [hlab, Sym2.map_mk] at h
    have hab : a ≠ b := fun e => (T.isEdge_of_label_eq_some h).ne (congrArg φ.symm e)
    rw [← fderiv_log_abs_det_logVec hab y v]
    have e : (fun z => Real.log |det (of ![logVec T B z a, logVec T B z b])|) =
        fun z => σ z i := funext fun z => by
      rw [hval z _ _ i h, φ.apply_symm_apply, φ.apply_symm_apply]
    rw [e]
    exact (DFunLike.congr_fun
      (fderiv_apply (hσs.differentiable (by simp)).differentiableAt i) v).symm
  have key := sideForm_eq_of_liesOver (T := T) (T₁ := T₁) hlo (hlies side hlo)
    (fun a b => det_logVec_ne_zero (T := T) (B := B) y) (hinv v) (hinv w)
    (isEdgeVariation_fderiv hin y v) (isEdgeVariation_fderiv hin y w) (hvar v) (hvar w)
  rw [sideForm_neg_side] at key
  linarith

end Teichmuller.Penner
