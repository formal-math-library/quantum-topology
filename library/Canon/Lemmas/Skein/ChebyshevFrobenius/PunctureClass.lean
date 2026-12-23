/-
The class of a small loop around a puncture: independent of the loop, and central.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.DisjointCommute
import Canon.Lemmas.Skein.ChebyshevFrobenius.NestedLoops
import Canon.Lemmas.Skein.ChebyshevFrobenius.PunctureDisc
import Canon.Lemmas.Skein.ChebyshevFrobenius.PunctureLoop

/-!
# The class of a small loop around a puncture

On a punctured surface, the smooth simple closed curves which bound, in the closed surface, a disc
meeting the punctures in one given puncture `v` all have the same class in the skein algebra, and
this class is central, for every ring and every parameter.

Both statements come from the existence of such loops inside any neighbourhood of the puncture
(`Skein.KCF.exists_smooth_isPeripheralLoopAround`) and from the equality of the classes of two
nested loops (`Skein.KCF.curveClass_eq_of_nested`): two loops are compared with a third one nested
in both, and a loop is replaced by one which misses the projection of a given framed link, with
which it then commutes (`Skein.KCF.commute_curveClass_mk_of_disjoint`).

## Main results

* `Skein.KCF.curveClass_eq_of_isPeripheralLoopAround`: two small loops around the same puncture
  have the same class.
* `Skein.KCF.curveClass_mem_center_of_isPeripheralLoopAround`: the class of a small loop around a
  puncture is central.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- Two smooth small loops around the same puncture have the same class in the skein algebra: a
third one, with its disc inside the open discs of both, is nested in each. -/
theorem curveClass_eq_of_isPeripheralLoopAround {R : Type*} [CommRing R]
    (o : Manifold.Orientation I S) (A : Rˣ) {Sbar : Type*} [TopologicalSpace Sbar] {g s : ℕ}
    (ι : S → Sbar) (hS : Surface.IsPuncturedSurface ι g s) {v : Sbar} (hv : v ∉ Set.range ι)
    (γ γ' : C(Circle, S)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (himm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z))
    (hγ : Surface.IsPeripheralLoopAround (Set.range ι)ᶜ v (ι '' Set.range γ))
    (hinj' : Function.Injective γ')
    (hsm' : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ' (Circle.exp t))
    (himm' : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ' (Circle.exp t)) t ≠ 0)
    (hint' : ∀ z, I.IsInteriorPoint (γ' z))
    (hγ' : Surface.IsPeripheralLoopAround (Set.range ι)ᶜ v (ι '' Set.range γ')) :
    curveClass o R A (Set.range γ) = curveClass o R A (Set.range γ') := by
  obtain ⟨hvC, f, hf, hfC, hfV⟩ := Surface.isPeripheralLoopAround_iff.1 hγ
  obtain ⟨hvC', f', hf', hfC', hfV'⟩ := Surface.isPeripheralLoopAround_iff.1 hγ'
  have hvf : v ∈ Set.range f := (Set.ext_iff.1 hfV v).2 rfl |>.1
  have hvf' : v ∈ Set.range f' := (Set.ext_iff.1 hfV' v).2 rfl |>.1
  have hU : f '' {z | ‖(z : ℂ)‖ < 1} ∩ f' '' {z | ‖(z : ℂ)‖ < 1} ∈ nhds v :=
    Filter.inter_mem (image_ball_mem_nhds hS.1 hf hvf (hfC ▸ hvC))
      (image_ball_mem_nhds hS.1 hf' hvf' (hfC' ▸ hvC'))
  obtain ⟨γ₂, hinj₂, hsm₂, himm₂, hint₂, f₂, hf₂, hfC₂, hfV₂, hsub⟩ :=
    exists_smooth_isPeripheralLoopAround o ι hS hv hU
  rw [curveClass_eq_of_nested o A ι hS hv γ γ₂ hinj hsm himm hint hinj₂ hsm₂ himm₂ hint₂ hf hfC
      hfV hf₂ hfC₂ hfV₂ (hsub.trans Set.inter_subset_left),
    curveClass_eq_of_nested o A ι hS hv γ' γ₂ hinj' hsm' himm' hint' hinj₂ hsm₂ himm₂ hint₂ hf'
      hfC' hfV' hf₂ hfC₂ hfV₂ (hsub.trans Set.inter_subset_right)]

/-- The class of a smooth small loop around a puncture is central in the skein algebra: the loop
is replaced by one whose image misses the projection of a given framed link. -/
theorem curveClass_mem_center_of_isPeripheralLoopAround {R : Type*} [CommRing R]
    (o : Manifold.Orientation I S) (A : Rˣ) {Sbar : Type*} [TopologicalSpace Sbar] {g s : ℕ}
    (ι : S → Sbar) (hS : Surface.IsPuncturedSurface ι g s) {v : Sbar} (hv : v ∉ Set.range ι)
    (γ : C(Circle, S)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (himm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z))
    (hγ : Surface.IsPeripheralLoopAround (Set.range ι)ᶜ v (ι '' Set.range γ)) :
    curveClass o R A (Set.range γ) ∈
      Subalgebra.center R (SkeinModule (thickenedOrientation o) R A) := by
  obtain ⟨hvC, f, hf, hfC, hfV⟩ := Surface.isPeripheralLoopAround_iff.1 hγ
  have hvf : v ∈ Set.range f := (Set.ext_iff.1 hfV v).2 rfl |>.1
  have hT2 : T2Space Sbar := hS.1.t2Space
  rw [Subalgebra.mem_center_iff]
  intro y
  induction y using SkeinModule.induction_on with
  | hmk L =>
    have hK : IsCompact (ι '' (Prod.fst '' (L : Set (S × ℝ)))) :=
      ((FramedLink.isCompact_coe L).image continuous_fst).image hS.2.1.continuous
    have hvK : v ∉ ι '' (Prod.fst '' (L : Set (S × ℝ))) := fun h =>
      hv (Set.image_subset_range _ _ h)
    have hU : f '' {z | ‖(z : ℂ)‖ < 1} ∩ (ι '' (Prod.fst '' (L : Set (S × ℝ))))ᶜ ∈ nhds v :=
      Filter.inter_mem (image_ball_mem_nhds hS.1 hf hvf (hfC ▸ hvC))
        (hK.isClosed.isOpen_compl.mem_nhds hvK)
    obtain ⟨γ₂, hinj₂, hsm₂, himm₂, hint₂, f₂, hf₂, hfC₂, hfV₂, hsub⟩ :=
      exists_smooth_isPeripheralLoopAround o ι hS hv hU
    have hd : Disjoint (Set.range γ₂) (Prod.fst '' (L : Set (S × ℝ))) := by
      rw [Set.disjoint_left]
      intro x hx hxL
      have h1 : ι x ∈ f₂ '' {z | ‖(z : ℂ)‖ = 1} := hfC₂ ▸ Set.mem_image_of_mem ι hx
      exact (hsub (Set.image_subset_range _ _ h1)).2 (Set.mem_image_of_mem ι hxL)
    rw [curveClass_eq_of_nested o A ι hS hv γ γ₂ hinj hsm himm hint hinj₂ hsm₂ himm₂ hint₂ hf hfC
      hfV hf₂ hfC₂ hfV₂ (hsub.trans Set.inter_subset_left)]
    exact (commute_curveClass_mk_of_disjoint o A γ₂ hint₂ L hd).symm.eq
  | hadd x y hx hy => rw [add_mul, mul_add, hx, hy]
  | hsmul r x hx => rw [smul_mul_assoc, mul_smul_comm, hx]

end Skein.KCF
