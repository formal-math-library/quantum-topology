/-
The product of a segment and a manifold in the product of the line and the manifold.
-/
import Canon.Lemmas.Manifold.Orientation.Circle
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Surface.IntervalCircle

/-!
# The product of a segment and a manifold

## Main definitions and results

* `Supplements.exists_basis_of_preservesAt`: a positive basis comes from a positive basis, under a
  map that preserves orientation.
* `Supplements.segmentIncl c d`: the product of the unit segment and a manifold as the part of the
  product of the line and the manifold between the heights `c` and `d`.
* `Supplements.preserves_segmentIncl`: it preserves orientation.
-/

open Module Set
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

section Basis

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- A positive basis comes from a positive basis, under a map that preserves orientation. -/
theorem exists_basis_of_preservesAt {o : Manifold.Orientation I M} {o' : Manifold.Orientation J N}
    {f : M → N} {x : M} (hf : o.PreservesAt o' f x) (h : finrank ℝ E = finrank ℝ E')
    (c : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J (f x)))
    (hc : c.orientation = o'.toFun (f x)) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x), b.orientation = o.toFun x ∧
      ∀ i, mfderiv I J f x (b i) = c (Fin.cast h i) := by
  obtain ⟨A, hA, hAo⟩ := hf
  let A₀ : E ≃ₗ[ℝ] E' := A
  let c₀ : Basis (Fin (finrank ℝ E')) ℝ E' := c
  let b₀ : Basis (Fin (finrank ℝ E)) ℝ E := (c₀.map A₀.symm).reindex (finCongr h.symm)
  have hb : ∀ i, A₀ (b₀ i) = c₀ (Fin.cast h i) := fun i => by
    rw [Basis.reindex_apply, Basis.map_apply, LinearEquiv.apply_symm_apply]
    rfl
  have hc₀ : (b₀.map A₀).reindex (finCongr A₀.finrank_eq) = c₀ := Basis.eq_of_apply_eq fun i => by
    rw [Basis.reindex_apply, Basis.map_apply, hb]
    rfl
  have key : _root_.Orientation.reindex ℝ E' (finCongr A₀.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E)) A₀ b₀.orientation) = c₀.orientation := by
    rw [← Basis.orientation_map, ← Basis.orientation_reindex, hc₀]
  exact ⟨b₀, (_root_.Orientation.map _ A₀).injective
    ((_root_.Orientation.reindex ℝ E' (finCongr A₀.finrank_eq)).injective
      (key.trans (hc.trans hAo.symm))), fun i => (hA _).symm.trans (hb i)⟩

end Basis

section Segment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] {c d : ℝ}

/-- The product of the unit segment and a manifold as the part of the product of the line and the
manifold between the heights `c` and `d`. -/
def segmentIncl (c d : ℝ) (q : Icc (0 : ℝ) 1 × N) : ℝ × N := (c + (d - c) * q.1, q.2)

omit [TopologicalSpace N] in
theorem segmentIncl_zero (x : N) : segmentIncl c d (0, x) = (c, x) :=
  Prod.ext (by simp [segmentIncl]) rfl

omit [TopologicalSpace N] in
theorem segmentIncl_one (x : N) : segmentIncl c d (1, x) = (d, x) :=
  Prod.ext (by simp [segmentIncl]) rfl

omit [FiniteDimensional ℝ E] in
theorem contMDiff_segmentIncl :
    ContMDiff ((𝓡∂ 1).prod I) (𝓘(ℝ, ℝ).prod I) ∞ (segmentIncl c d : Icc (0 : ℝ) 1 × N → ℝ × N) :=
  ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.comp
    (contMDiff_subtypeVal_Icc.comp contMDiff_fst)).prodMk contMDiff_snd

omit [TopologicalSpace N] in
theorem injective_segmentIncl (hcd : c < d) :
    Function.Injective (segmentIncl c d : Icc (0 : ℝ) 1 × N → ℝ × N) := fun _ _ h =>
  Prod.ext (Subtype.ext (mul_left_cancel₀ (sub_pos.2 hcd).ne'
    (add_left_cancel (Prod.mk.inj h).1))) (Prod.mk.inj h).2

omit [TopologicalSpace N] in
theorem range_segmentIncl (hcd : c < d) :
    range (segmentIncl c d : Icc (0 : ℝ) 1 × N → ℝ × N) = Icc c d ×ˢ univ := by
  have hdc := sub_pos.2 hcd
  ext ⟨s, x⟩
  constructor
  · rintro ⟨⟨t, y⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have h0 := mul_nonneg hdc.le t.2.1
    have h1 := mul_le_mul_of_nonneg_left t.2.2 hdc.le
    exact ⟨⟨by linarith, by linarith⟩, trivial⟩
  · rintro ⟨hs, -⟩
    refine ⟨(⟨(s - c) / (d - c), div_nonneg (sub_nonneg.2 hs.1) hdc.le,
      (div_le_one hdc).2 (sub_le_sub_right hs.2 c)⟩, x), Prod.ext ?_ rfl⟩
    show c + (d - c) * ((s - c) / (d - c)) = s
    rw [mul_div_cancel₀ _ hdc.ne']
    ring

/-- The inclusion preserves orientation. -/
theorem preserves_segmentIncl [IsManifold I 1 N] (o : Manifold.Orientation I N) (hcd : c < d) :
    ((Manifold.Orientation.icc 0 1).prod o).Preserves (Manifold.lineOrientation.prod o)
      (segmentIncl c d) := fun z => by
  have hval : MDifferentiable (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiable one_ne_zero
  have hd : ∀ t, HasDerivAt (fun s : ℝ => c + (d - c) * s) (d - c) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul (d - c)).const_add c
  have hscale : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) fun s : ℝ => c + (d - c) * s := fun t =>
    (hd t).differentiableAt.mdifferentiableAt
  have hline : (Manifold.Orientation.icc 0 1).Preserves Manifold.lineOrientation
      ((fun s : ℝ => c + (d - c) * s) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) := fun t =>
    Manifold.Orientation.PreservesAt.comp (Manifold.Orientation.preservesAt_real_of_deriv_pos rfl
      rfl ((sub_pos.2 hcd).trans_eq (hd _).deriv.symm))
      (Manifold.Orientation.preserves_subtypeVal_Icc t) (hscale _) (hval t)
  exact Manifold.Orientation.Preserves.prodMap hline o.preservesAt_id (hscale.comp hval)
    mdifferentiable_id z

end Segment

end Supplements

end
