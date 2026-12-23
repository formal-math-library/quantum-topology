import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.FormsCohomology

/-!
# Cohomology of forms with polynomial coefficients in central variables

Let `z i` be finitely many central elements of a Lie–Rinehart ring `L` and `W` a flat connection on
which they act like the partial derivatives on polynomials: each of them has a right inverse that
commutes with the others.  Then each closed form with values in `W` differs by an exact form from
one whose values the `z i` kill.

## Main results

* `SatakeTheory.CoarseFunctor.Fibres.IsPolynomialIn.isOntoOnForms`
-/

universe u v w

noncomputable section

open CategoryTheory ClassicalLanglands ClassicalLanglands.DeRhamForm

namespace SatakeTheory.CoarseFunctor.Fibres

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {N W : Type w} [AddCommGroup N] [Module A N] [LieRingModule L N]
  [IsFlatConnection A L N] [AddCommGroup W] [Module A W] [LieRingModule L W]
  [IsFlatConnection A L W]

variable (A L) in
/-- Central elements `z i` of `L` that act on `W` like partial derivatives on polynomials. -/
structure IsPolynomialIn {ι : Type*} (z : ι → L) (W : Type w) [AddCommGroup W] [Module A W]
    [LieRingModule L W] (g I : ι → W →ₗ[A] W) : Prop where
  lie_eq_zero (x : L) (i : ι) : ⁅x, z i⁆ = 0
  apply_eq (i : ι) (w : W) : g i w = ⁅z i, w⁆
  right_inv (i : ι) (w : W) : g i (I i w) = w
  comm {i j : ι} (h : i ≠ j) (w : W) : g i (I j w) = I j (g i w)

variable {ι : Type*} {z : ι → L} {g I : ι → W →ₗ[A] W}

/-- A closed form of positive degree differs by an exact form from one whose values finitely many of
the central elements kill. -/
theorem IsPolynomialIn.exists_comp_sub_diff_eq_zero (h : IsPolynomialIn A L z W g I) {p : ℕ}
    {θ : L [⋀^Fin (p + 1)]→ₗ[A] W} (hθ : diff (p + 1) θ = 0) (s : Finset ι) :
    ∃ η : L [⋀^Fin p]→ₗ[A] W, ∀ i ∈ s, (g i).compAlternatingMap (θ - diff p η) = 0 := by
  classical
  have hg (i : ι) (q : ℕ) (η : L [⋀^Fin q]→ₗ[A] W) :
      diff q ((g i).compAlternatingMap η) = (g i).compAlternatingMap (diff q η) :=
    Point.diff_compAlternatingMap (fun x w => by
      rw [h.apply_eq, h.apply_eq, leibniz_lie x, h.lie_eq_zero, zero_lie, zero_add]) q η
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert j s hj ih =>
    obtain ⟨η, hη⟩ := ih
    have hd : diff (p + 1) (θ - diff p η) = 0 := by rw [map_sub, hθ, diff_diff, sub_zero]
    let ζ := contract (fun _ : Unit => LinearMap.id (R := A)) (fun _ => z j) p (θ - diff p η)
    have hζ : diff p ζ = (g j).compAlternatingMap (θ - diff p η) := by
      have := diff_contract_add (isInvariantPairing_of_forall_lie_eq_zero (A := A) (N := W)
        fun x => h.lie_eq_zero x j) (Ω := g j) (by simp [h.apply_eq]) p (θ - diff p η)
      rwa [hd, map_zero, add_zero] at this
    refine ⟨η + (I j).compAlternatingMap ζ, fun i hi => ?_⟩
    have hs : (g i).compAlternatingMap (θ - diff p (η + (I j).compAlternatingMap ζ)) =
        (g i).compAlternatingMap (θ - diff p η) -
          diff p ((g i).compAlternatingMap ((I j).compAlternatingMap ζ)) := by
      rw [hg, map_add, ← sub_sub]
      exact AlternatingMap.ext fun v => map_sub (g i) _ _
    rw [hs]
    rcases eq_or_ne i j with rfl | hij
    · have : (g i).compAlternatingMap ((I i).compAlternatingMap ζ) = ζ :=
        AlternatingMap.ext fun v => h.right_inv i (ζ v)
      rw [this, hζ, sub_self]
    · have hi := hη i (Finset.mem_of_mem_insert_of_ne hi hij)
      have : (g i).compAlternatingMap ((I j).compAlternatingMap ζ) = 0 :=
        AlternatingMap.ext fun v => by
          have : g i (ζ v) = 0 := by
            have := DFunLike.congr_fun hi (Matrix.vecCons (z j) v)
            simpa [ζ, contract_apply] using this
          simp [h.comm hij, this]
      rw [this, hi, map_zero, sub_zero]

/-- **Closed forms come from the part that the central elements kill**, up to exact forms. -/
theorem IsPolynomialIn.isOntoOnForms [Finite ι] (h : IsPolynomialIn A L z W g I) {f : N →ₗ[A] W}
    (hf : ∀ (x : L) n, f ⁅x, n⁆ = ⁅x, f n⁆) (hinj : Function.Injective f)
    (hker : ∀ w, (∀ i, g i w = 0) → w ∈ LinearMap.range f) : IsOntoOnForms L f where
  exists_form_eq {θ} hθ := by
    obtain ⟨θ₀, rfl⟩ := exists_compAlternatingMap_eq_of_forall_mem hinj (θ := θ) fun v =>
      hker _ fun i => by
        have := contract_diff_zero (T := fun _ : Unit => LinearMap.id (R := A)) (e := fun _ => z i)
          (Ω := g i) (by simp [h.apply_eq]) θ
        rw [hθ, map_zero] at this
        exact DFunLike.congr_fun this.symm v
    refine ⟨θ₀, AlternatingMap.ext fun v => hinj ?_, rfl⟩
    rw [Point.diff_compAlternatingMap hf] at hθ
    exact (DFunLike.congr_fun hθ v).trans (map_zero f).symm
  exists_form_add_diff {p θ} hθ := by
    cases nonempty_fintype ι
    obtain ⟨η, hη⟩ := h.exists_comp_sub_diff_eq_zero hθ Finset.univ
    obtain ⟨θ₀, h₀⟩ := exists_compAlternatingMap_eq_of_forall_mem hinj (θ := θ - diff p η)
      fun v => hker _ fun i => DFunLike.congr_fun (hη i (Finset.mem_univ i)) v
    refine ⟨θ₀, η, ?_, by rw [h₀, sub_add_cancel]⟩
    have : f.compAlternatingMap (diff (p + 1) θ₀) = 0 := by
      rw [← Point.diff_compAlternatingMap hf, h₀, map_sub, hθ, diff_diff, sub_zero]
    exact AlternatingMap.ext fun v => hinj ((DFunLike.congr_fun this v).trans (map_zero f).symm)

end SatakeTheory.CoarseFunctor.Fibres
