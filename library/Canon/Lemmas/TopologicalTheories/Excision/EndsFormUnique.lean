/-
Forms supported in the ends of a bifold are unique.
-/
import Mathlib.Analysis.Matrix.PosDef
import Canon.TopologicalTheories.Excision.CylindricalEnd
import Canon.Lemmas.TopologicalTheories.Excision.EndOperators

/-!
# Forms supported in the ends are unique

On an end a self-dual 2-form is determined by its components with one time index, and a section
or a form is determined on every chart by its values at the free points of the product charts.  So
two paths have at most one pair of a section and a self-dual 2-form supported in the ends.

## Main results

* `FarTopology.Excision.EndsFormUnique.isEndsForm_unique`: uniqueness.
* `FarTopology.Excision.EndsFormUnique.endsForm_eq`: `endsForm` is any pair with the property.
-/

noncomputable section

namespace FarTopology.Excision.EndsFormUnique

open scoped Manifold ContDiff Matrix Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel
open EndOperators

/-- A point without zero coordinate is free. -/
theorem isFree_of_ne_zero {n : ℕ} {S : Finset (Fin n)} {x : Coord n} (hx : ∀ k, x k ≠ 0) :
    IsFree S x := fun s _ h => funext fun k => by
  have hk := congrArg (fun y : Coord n => y k) h
  simp only [signAct_apply] at hk
  rcases Int.units_eq_one_or (s k) with e | e
  · exact e
  · simp only [e, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hk
    exact absurd (by linarith) (hx k)

/-- Near every point there are free points. -/
theorem mem_closure_isFree {n : ℕ} (S : Finset (Fin n)) (x : Coord n) :
    x ∈ closure {y | IsFree S y} := by
  let f : ℝ → Coord n := fun ε => WithLp.toLp 2 fun k => x k + ε
  have hf : Tendsto f (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous f := (PiLp.continuous_toLp 2 _).comp (by fun_prop)
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [f] using this
  refine mem_closure_of_tendsto hf ?_
  have hk : ∀ k, ∀ᶠ ε in 𝓝[>] (0 : ℝ), x k + ε ≠ 0 := fun k => by
    rcases eq_or_ne (x k) 0 with h | h
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [h, zero_add]
      exact hε.ne'
    · exact ((continuous_const.add continuous_id).continuousAt.eventually_ne
        (by simpa using h)).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_all.2 hk] with ε hε
  exact isFree_of_ne_zero fun k => by simpa [f] using hε k

/-- A continuous function that vanishes at the free points of an open set vanishes on it. -/
theorem eq_zero_of_free {n : ℕ} {S : Finset (Fin n)} {U : Set (Coord n)} (hU : IsOpen U)
    {f : Coord n → End3} (hf : ContinuousOn f U) (h : ∀ y ∈ U, IsFree S y → f y = 0)
    {x : Coord n} (hx : x ∈ U) : f x = 0 := by
  by_contra hne
  obtain ⟨y, hy, hyf⟩ := mem_closure_iff.1 (mem_closure_isFree S x) _
    (hf.isOpen_inter_preimage hU isOpen_compl_singleton) ⟨hx, hne⟩
  exact hy.2 (h y hy.1 hyf)

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S₄} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M} {A₃ : BifoldAtlas 3 (𝓡 3) M S}
  {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {collar : ℝ × M → W} {T : Set ℝ}
  {v w : FrameZeroForm A × FrameTwoForm A}

/-- On an end two self-dual forms with the same time components are equal. -/
theorem twoForm_eq (e : CylindricalEnd g g₃ collar T) {i : A₃.Index} {t : ℝ} (ht : t ∈ T)
    {x : Coord 3} (hx : x ∈ A₃.domain i) {β γ : FrameTwoForm A}
    (hβ : ∀ a b, β (e.index i) (timeCons t x) b a = -β (e.index i) (timeCons t x) a b)
    (hγ : ∀ a b, γ (e.index i) (timeCons t x) b a = -γ (e.index i) (timeCons t x) a b)
    (sβ : ∀ a b, selfDual g β (e.index i) (timeCons t x) a b = β (e.index i) (timeCons t x) a b)
    (sγ : ∀ a b, selfDual g γ (e.index i) (timeCons t x) a b = γ (e.index i) (timeCons t x) a b)
    (h : ∀ μ : Fin 3, β (e.index i) (timeCons t x) 0 μ.succ =
      γ (e.index i) (timeCons t x) 0 μ.succ) :
    β (e.index i) (timeCons t x) = γ (e.index i) (timeCons t x) := by
  have hdet := (g₃.posDef_gram i x hx).det_pos
  set G := g₃.gram i x with hG
  let d : Fin 3 → End3 := fun k => β (e.index i) (timeCons t x) (k + 1).succ (k + 2).succ -
    γ (e.index i) (timeCons t x) (k + 1).succ (k + 2).succ
  have key : ∀ μ, ∑ k, G μ k • d k = 0 := fun μ => by
    have e₁ := two_selfDual_end e ht hx β hβ μ
    have e₂ := two_selfDual_end e ht hx γ hγ μ
    rw [sβ] at e₁
    rw [sγ, ← h μ] at e₂
    have e₃ : starTwo g₃ (fun j y a b => β (e.index j) (timeCons t y) a.succ b.succ) i x μ =
        starTwo g₃ (fun j y a b => γ (e.index j) (timeCons t y) a.succ b.succ) i x μ :=
      add_left_cancel (e₁.symm.trans e₂)
    simp only [starTwo, ← hG] at e₃
    have e₄ := smul_right_injective End3 (inv_ne_zero (Real.sqrt_ne_zero'.2 hdet)) e₃
    simp only [d, smul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 e₄
  have hd : ∀ k, d k = 0 := fun k => by
    have hinv : ∑ μ, G⁻¹ k μ • ∑ l, G μ l • d l = ∑ l, (G⁻¹ * G) k l • d l := by
      simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ =>
        (Finset.sum_smul (s := Finset.univ) (f := fun μ => G⁻¹ k μ * G μ l) (x := d l)).symm
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet.ne')] at hinv
    simp only [key] at hinv
    simpa [Matrix.one_apply, zero_smul_end, smul_zero_end] using hinv.symm
  have hz : ∀ (β : FrameTwoForm A), (∀ a b, β (e.index i) (timeCons t x) b a =
      -β (e.index i) (timeCons t x) a b) → ∀ a, β (e.index i) (timeCons t x) a a = 0 :=
    fun β hβ a => ((smul_eq_zero (R := ℝ) (M := End3)).1
      ((two_smul ℝ (β (e.index i) (timeCons t x) a a)).trans
        (eq_neg_iff_add_eq_zero.1 (hβ a a)))).resolve_left two_ne_zero
  have h0 : β (e.index i) (timeCons t x) 2 3 = γ (e.index i) (timeCons t x) 2 3 :=
    sub_eq_zero.1 (hd 0)
  have h1 : β (e.index i) (timeCons t x) 3 1 = γ (e.index i) (timeCons t x) 3 1 :=
    sub_eq_zero.1 (hd 1)
  have h2 : β (e.index i) (timeCons t x) 1 2 = γ (e.index i) (timeCons t x) 1 2 :=
    sub_eq_zero.1 (hd 2)
  have t1 : β (e.index i) (timeCons t x) 0 1 = γ (e.index i) (timeCons t x) 0 1 := h 0
  have t2 : β (e.index i) (timeCons t x) 0 2 = γ (e.index i) (timeCons t x) 0 2 := h 1
  have t3 : β (e.index i) (timeCons t x) 0 3 = γ (e.index i) (timeCons t x) 0 3 := h 2
  funext a b
  fin_cases a <;> fin_cases b <;>
    simp [hz β hβ, hz γ hγ, h0, h1, h2, t1, t2, t3, hβ 0 1, hγ 0 1, hβ 0 2, hγ 0 2, hβ 0 3,
      hγ 0 3, hβ 2 3, hγ 2 3, hβ 1 2, hγ 1 2, hβ 3 1, hγ 3 1]

/-- At a free point over the image of the end, forms with the same path on the end agree. -/
theorem eq_of_mem_image (e : CylindricalEnd g g₃ collar T) {P : BifoldBundle A}
    (hv₁ : P.IsZeroForm v.1) (hv₂ : P.IsTwoForm v.2) (hw₁ : P.IsZeroForm w.1)
    (hw₂ : P.IsTwoForm w.2)
    (sv : ∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g v.2 i z μ ν = v.2 i z μ ν)
    (sw : ∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g w.2 i z μ ν = w.2 i z μ ν)
    (h : ∀ i, ∀ t ∈ T, ∀ x ∈ A₃.domain i, (e.valuePath v t).1 i x = (e.valuePath w t).1 i x ∧
      (e.valuePath v t).2 i x = (e.valuePath w t).2 i x)
    {j : A.Index} {z : Coord 4} (hz : z ∈ A.domain j) (hf : IsFree (A.axes j) z)
    (hm : A.chart j z ∈ collar '' (T ×ˢ univ)) : v.1 j z = w.1 j z ∧ v.2 j z = w.2 j z := by
  obtain ⟨⟨t, y⟩, ⟨ht, -⟩, hy⟩ := hm
  obtain ⟨i, x, hx, rfl⟩ := A₃.exists_chart y
  have hk := mem_domain e ht hx
  obtain ⟨U, ψ, hU, hzU, hsub, hψ, hmaps, hd, hc⟩ := A.exists_lift j (e.index i) z hz _ hk
    (hy.symm.trans (e.chart_index i t ht x hx).symm)
  have hl : A.IsLift j (e.index i) U ψ := ⟨hU, hsub, hmaps, hd, hc⟩
  have hrot := P.isRotation j (e.index i) z (ψ z) ⟨hz, hf⟩ ⟨hmaps hzU, by
    by_contra hn
    exact (A.chart_mem_iff j z hz).not.2 (not_not.2 hf)
      (hc z hzU ▸ (A.chart_mem_iff _ _ (hmaps hzU)).2 hn)⟩ (hc z hzU).symm
  obtain ⟨a₁, a₂⟩ := h i t ht x hx
  have b₂ : v.2 (e.index i) (timeCons t x) = w.2 (e.index i) (timeCons t x) :=
    twoForm_eq e ht hx (fun a b => hv₂.2.2.2.1 _ _ a b) (fun a b => hw₂.2.2.2.1 _ _ a b)
      (sv _ _ hk) (sw _ _ hk) fun μ => congrFun a₂ μ
  have cancel : ∀ {p q : End3}, P.transition j (e.index i) z (ψ z) * p =
      P.transition j (e.index i) z (ψ z) * q → p = q := fun {p q} hpq => by
    have := congrArg (fun r => star (P.transition j (e.index i) z (ψ z)) * r) hpq
    simpa only [← mul_assoc, hrot.1, one_mul] using this
  refine ⟨cancel ?_, funext fun μ => funext fun ν => cancel ?_⟩
  · rw [← hv₁.2.2.2 j _ U ψ hl z hzU hf, ← hw₁.2.2.2 j _ U ψ hl z hzU hf, hψ]
    exact congrArg (· * _) a₁
  · rw [← hv₂.2.2.2.2 j _ U ψ hl z hzU hf μ ν, ← hw₂.2.2.2.2 j _ U ψ hl z hzU hf μ ν, hψ, b₂]

variable {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  {S' : Set M'} {A₃' : BifoldAtlas 3 (𝓡 3) M' S'} {g₃' : BifoldMetric A₃'}
  {collar' : ℝ × M' → W} {e : CylindricalEnd g g₃ collar (Iio (-1))}
  {e' : CylindricalEnd g g₃' collar' (Ioi 1)} {P : BifoldBundle A} {p : ℝ → FramePair A₃}
  {p' : ℝ → FramePair A₃'}

/-- Two paths have at most one pair supported in the ends. -/
theorem isEndsForm_unique (hv : IsEndsForm e e' P p p' v) (hw : IsEndsForm e e' P p p' w) :
    v = w := by
  obtain ⟨hv₁, hv₂, sv, ov, lv, rv⟩ := hv
  obtain ⟨hw₁, hw₂, sw, ow, lw, rw'⟩ := hw
  have free : ∀ j, ∀ z ∈ A.domain j, IsFree (A.axes j) z →
      v.1 j z = w.1 j z ∧ v.2 j z = w.2 j z := by
    intro j z hz hf
    by_cases hl : A.chart j z ∈ collar '' (Iio (-1) ×ˢ univ)
    · exact eq_of_mem_image e hv₁ hv₂ hw₁ hw₂ sv sw (fun i t ht x hx =>
        ⟨(lv i t ht x hx).1.trans (lw i t ht x hx).1.symm,
          (lv i t ht x hx).2.trans (lw i t ht x hx).2.symm⟩) hz hf hl
    by_cases hr : A.chart j z ∈ collar' '' (Ioi 1 ×ˢ univ)
    · exact eq_of_mem_image e' hv₁ hv₂ hw₁ hw₂ sv sw (fun i t ht x hx =>
        ⟨(rv i t ht x hx).1.trans (rw' i t ht x hx).1.symm,
          (rv i t ht x hx).2.trans (rw' i t ht x hx).2.symm⟩) hz hf hr
    exact ⟨(ov j z hz hl hr).1.trans (ow j z hz hl hr).1.symm,
      (ov j z hz hl hr).2.trans (ow j z hz hl hr).2.symm⟩
  refine Prod.ext (funext fun j => funext fun z => ?_) (funext fun j => funext fun z => ?_)
  · by_cases hz : z ∈ A.domain j
    · exact sub_eq_zero.1 (eq_zero_of_free (f := fun y => v.1 j y - w.1 j y) (A.isOpen_domain j)
        ((hv₁.1 j).continuousOn.sub (hw₁.1 j).continuousOn)
        (fun y hy hf => sub_eq_zero.2 (free j y hy hf).1) hz)
    · exact (hv₁.2.1 j z hz).trans (hw₁.2.1 j z hz).symm
  · by_cases hz : z ∈ A.domain j
    · funext μ ν
      exact sub_eq_zero.1 (eq_zero_of_free (f := fun y => v.2 j y μ ν - w.2 j y μ ν)
        (A.isOpen_domain j) ((hv₂.1 j μ ν).continuousOn.sub (hw₂.1 j μ ν).continuousOn)
        (fun y hy hf => sub_eq_zero.2 (by rw [(free j y hy hf).2])) hz)
    · exact (hv₂.2.1 j z hz).trans (hw₂.2.1 j z hz).symm

variable [hA : Fact A.IsOriented]

/-- For an oriented atlas and disjoint ends the chosen pair is any pair with the property. -/
theorem endsForm_eq (hd : Disjoint e.image e'.image) (hv : IsEndsForm e e' P p p' v) :
    endsForm e e' P p p' = v := by
  have h : (A.IsOriented ∧ Disjoint e.image e'.image) ∧ ∃! v, IsEndsForm e e' P p p' v :=
    ⟨⟨hA.out, hd⟩, v, hv, fun _ hw => isEndsForm_unique hw hv⟩
  rw [endsForm, dif_pos h]
  exact isEndsForm_unique h.2.choose_spec.1 hv

/-- Zero paths have the zero pair. -/
theorem endsForm_zero (e : CylindricalEnd g g₃ collar (Iio (-1)))
    (e' : CylindricalEnd g g₃' collar' (Ioi 1)) (P : BifoldBundle A) :
    endsForm e e' P (fun _ => 0) (fun _ => 0) = 0 := by
  by_cases hd : Disjoint e.image e'.image
  swap
  · exact dif_neg fun h => hd h.1.2
  exact endsForm_eq hd
    ⟨⟨fun _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ => by simp [star_zero_end],
      fun _ _ _ _ _ _ _ _ => by simp⟩,
    ⟨fun _ _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ _ => by simp [star_zero_end],
      fun _ _ _ _ => by simp, fun _ _ _ _ _ _ _ _ _ _ => by simp [smul_zero_end]⟩,
    fun _ _ _ _ _ => by simp [selfDual, smul_zero_end], fun _ _ _ _ _ => ⟨rfl, rfl⟩,
    fun _ _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩

end FarTopology.Excision.EndsFormUnique

end
