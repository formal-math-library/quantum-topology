import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detect.TotalForms
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Exactness of forms with values in tensor products with a complex

Let `K` be a complex of flat connections over a Lie–Rinehart ring.  The flat connections `M` for
which the forms with values in `M ⊗ K` are exact are stable under sums and under inverting
horizontal functions.

## Main results

* `SatakeTheory.CoarseFunctor.Detect.isFormExact_of_away`: inverting a horizontal function.
* `SatakeTheory.CoarseFunctor.Detect.isFormExact_of_pieces`: the same for a sum of pieces that its
  powers carry into pieces with exact forms.
-/

universe u v w

open ClassicalLanglands ClassicalLanglands.DeRhamForm
open scoped TensorProduct

attribute [local instance] SatakeTheory.CoarseFunctor.Point.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Detect

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {K : Type u} [AddCommGroup K] [Module A K] [LieRingModule L K]
  [IsFlatConnection A L K] {δ : Module.End A K}

section Tensor

variable {M M' : Type u} [AddCommGroup M] [Module A M] [LieRingModule L M] [IsFlatConnection A L M]
  [AddCommGroup M'] [Module A M'] [LieRingModule L M'] [IsFlatConnection A L M']

variable (δ) in
/-- Horizontal maps give horizontal maps of tensor products with a complex. -/
theorem isHorizontalMap_rTensor {g : M →ₗ[A] M'} (hg : ∀ (x : L) m, g ⁅x, m⁆ = ⁅x, g m⁆) :
    IsHorizontalMap L (δ.lTensor M) (δ.lTensor M') (g.rTensor K) where
  map_lie x t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m κ => simp [hg]
    | add s t hs ht => simp only [lie_add, map_add, hs, ht]
  map_diff t := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]

end Tensor

variable [Module.Finite A L] [Module.Projective A L]

section Pieces

variable {Q : Type u} [AddCommGroup Q] [Module A Q] [LieRingModule L Q] [IsFlatConnection A L Q]
  {J : Type*} {M : J → Type u} [∀ j, AddCommGroup (M j)] [∀ j, Module A (M j)]
  [∀ j, LieRingModule L (M j)] [∀ j, IsFlatConnection A L (M j)]
  {ι : ∀ j, M j →ₗ[A] Q} {π : ∀ j, Q →ₗ[A] M j}

/-- Let `Q` be the sum of pieces `M j`, with horizontal projections.  If for each piece the closed
families of forms become exact in `Q ⊗ K` after some power of a horizontal endomorphism, this
holds for all closed families with values in `Q ⊗ K`. -/
theorem exists_pow_of_decomposition (hπ : ∀ j (x : L) q, π j ⁅x, q⁆ = ⁅x, π j q⁆)
    (hsum : ∀ q, ∀ᶠ F : Finset J in Filter.atTop, ∑ j ∈ F, ι j (π j q) = q)
    {s : Module.End A (Q ⊗[A] K)} (hs : IsHorizontalMap L (δ.lTensor Q) (δ.lTensor Q) s)
    (h : ∀ j (θ : ∀ p : ℕ, L [⋀^Fin p]→ₗ[A] M j ⊗[A] K), totalDiff (δ.lTensor (M j)) θ = 0 →
      ∃ (k : ℕ) (η : _), totalDiff (δ.lTensor Q) η =
        mapForms (s ^ k) (mapForms ((ι j).rTensor K) θ))
    {θ : ∀ p : ℕ, L [⋀^Fin p]→ₗ[A] Q ⊗[A] K} (hθ : totalDiff (δ.lTensor Q) θ = 0) :
    ∃ (k : ℕ) (η : _), totalDiff (δ.lTensor Q) η = mapForms (s ^ k) θ := by
  have hK (t : Q ⊗[A] K) : ∀ᶠ F : Finset J in Filter.atTop,
      ∑ j ∈ F, (ι j).rTensor K ((π j).rTensor K t) = t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul q κ =>
      refine (hsum q).mono fun F hF => ?_
      simp only [LinearMap.rTensor_tmul, ← TensorProduct.sum_tmul, hF]
    | add t t' ht ht' =>
      refine (ht.and ht').mono fun F hF => ?_
      simp only [map_add, Finset.sum_add_distrib, hF.1, hF.2]
  obtain ⟨r, e, ω, hω⟩ := exists_formCoords.{u, v, u} A L
  obtain ⟨F, hF⟩ := (eventually_formCoords e hK θ).exists
  have hθF : θ = ∑ j ∈ F, mapForms ((ι j).rTensor K) (mapForms ((π j).rTensor K) θ) := by
    refine funext fun p => AlternatingMap.ext fun x => ?_
    let ev : (∀ p : ℕ, L [⋀^Fin p]→ₗ[A] Q ⊗[A] K) →+ Q ⊗[A] K :=
      ⟨⟨fun η => η p x, rfl⟩, fun _ _ => rfl⟩
    refine Eq.trans ?_ (map_sum ev _ _).symm
    show θ p x = ∑ j ∈ F, (ι j).rTensor K ((π j).rTensor K (θ p x))
    rw [hω _ p (θ p) x]
    simp only [map_sum, map_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => by rw [← Finset.smul_sum, hF p t]
  rw [hθF]
  exact exists_pow_sum hs F fun j => by
    obtain ⟨k, η, hη⟩ := h j (mapForms ((π j).rTensor K) θ) (by
      rw [totalDiff_mapForms (isHorizontalMap_rTensor δ (hπ j)), hθ, map_zero])
    exact ⟨k, η, hη⟩

end Pieces

section Away

variable {Q Q' : Type u} [CommRing Q] [Algebra A Q] [CommRing Q'] [Algebra A Q'] [Algebra Q Q']
  [IsScalarTower A Q Q'] [LieRingModule L Q] [IsFlatConnection A L Q] [LieRingModule L Q']
  [IsFlatConnection A L Q'] (z : Q) [IsLocalization.Away z Q']

/-- **Exactness after inverting a horizontal function.** -/
theorem isFormExact_of_away (hQ : ∀ (x : L) (q : Q), ⁅x, z * q⁆ = z * ⁅x, q⁆)
    (hQ' : ∀ (x : L) (q : Q'), ⁅x, algebraMap Q Q' z * q⁆ = algebraMap Q Q' z * ⁅x, q⁆)
    (hmap : ∀ (x : L) (q : Q), algebraMap Q Q' ⁅x, q⁆ = ⁅x, algebraMap Q Q' q⁆)
    (h : ∀ θ : ∀ p : ℕ, L [⋀^Fin p]→ₗ[A] Q ⊗[A] K, totalDiff (δ.lTensor Q) θ = 0 →
      ∃ (k : ℕ) (η : _), totalDiff (δ.lTensor Q) η =
        mapForms ((LinearMap.mulLeft A (z ^ k)).rTensor K) θ) :
    IsFormExact L (δ.lTensor Q') := by
  let f : Q →ₗ[A] Q' := IsScalarTower.toAlgHom A Q Q'
  let g := TensorProduct.AlgebraTensorModule.rTensor A K (Algebra.linearMap Q Q')
  have hg : IsLocalizedModule (Submonoid.powers z) g := inferInstance
  have hgf (t : Q ⊗[A] K) : g t = f.rTensor K t := rfl
  have hpow (k : ℕ) (t : Q ⊗[A] K) :
      (((LinearMap.mulLeft A z).rTensor K) ^ k) t = z ^ k • t := by
    rw [LinearMap.rTensor_pow, LinearMap.pow_mulLeft]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul q κ => simp [TensorProduct.smul_tmul']
    | add s t hs ht => rw [map_add, smul_add, hs, ht]
  have hpow' (k : ℕ) (t : Q' ⊗[A] K) :
      (((LinearMap.mulLeft A (algebraMap Q Q' z)).rTensor K) ^ k) t = z ^ k • t := by
    rw [LinearMap.rTensor_pow, LinearMap.pow_mulLeft]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul q κ => simp [TensorProduct.smul_tmul', Algebra.smul_def]
    | add s t hs ht => rw [map_add, smul_add, hs, ht]
  refine isFormExact_of_localization (f := f.rTensor K) (s := (LinearMap.mulLeft A z).rTensor K)
    (s' := (LinearMap.mulLeft A (algebraMap Q Q' z)).rTensor K)
    (isHorizontalMap_rTensor δ hmap) (isHorizontalMap_rTensor δ fun x q => (hQ x q).symm)
    (isHorizontalMap_rTensor δ fun x q => (hQ' x q).symm) (fun t => ?_) ?_ (fun y => ?_)
    (fun t ht => ?_) fun θ hθ => ?_
  · rw [← hgf, ← hgf, ← pow_one ((LinearMap.mulLeft A z).rTensor K), hpow, map_smul, ← hpow',
      pow_one]
  · have h := IsLocalizedModule.map_units g (⟨z, Submonoid.mem_powers z⟩ : Submonoid.powers z)
    rw [Module.End.isUnit_iff] at h
    convert h using 1
    funext t
    rw [← pow_one ((LinearMap.mulLeft A _).rTensor K), hpow', pow_one]
    rfl
  · obtain ⟨⟨t, ⟨_, k, rfl⟩⟩, ht⟩ := IsLocalizedModule.surj (Submonoid.powers z) g y
    exact ⟨k, t, (hpow' k y).trans ht⟩
  · obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers z) (f := g)
      (x₁ := t) (x₂ := 0) (by rw [hgf, ht, map_zero])
    exact ⟨k, (hpow k t).trans (hk.trans (smul_zero _))⟩
  · obtain ⟨k, η, hη⟩ := h θ hθ
    exact ⟨k, η, by rw [hη, LinearMap.rTensor_pow, LinearMap.pow_mulLeft]⟩

variable {J : Type*} {M : J → Type u} [∀ j, AddCommGroup (M j)] [∀ j, Module A (M j)]
  [∀ j, LieRingModule L (M j)] [∀ j, IsFlatConnection A L (M j)]
  {ι : ∀ j, M j →ₗ[A] Q} {π : ∀ j, Q →ₗ[A] M j}

/-- **Exactness on a localisation of a sum of pieces**: let some power of a horizontal function `z`
carry each piece of an algebra into the sum of finitely many pieces with exact forms.  Then forms
are exact after inverting `z`. -/
theorem isFormExact_of_pieces (hQ : ∀ (x : L) (q : Q), ⁅x, z * q⁆ = z * ⁅x, q⁆)
    (hQ' : ∀ (x : L) (q : Q'), ⁅x, algebraMap Q Q' z * q⁆ = algebraMap Q Q' z * ⁅x, q⁆)
    (hmap : ∀ (x : L) (q : Q), algebraMap Q Q' ⁅x, q⁆ = ⁅x, algebraMap Q Q' q⁆)
    (hι : ∀ j (x : L) m, ι j ⁅x, m⁆ = ⁅x, ι j m⁆) (hπ : ∀ j (x : L) q, π j ⁅x, q⁆ = ⁅x, π j q⁆)
    (hsum : ∀ q, ∀ᶠ F : Finset J in Filter.atTop, ∑ j ∈ F, ι j (π j q) = q)
    (h : ∀ j, ∃ (k : ℕ) (F : Finset J),
      (∀ m, ∑ i ∈ F, ι i (π i (z ^ k * ι j m)) = z ^ k * ι j m) ∧
        ∀ i ∈ F, IsFormExact L (δ.lTensor (M i))) :
    IsFormExact L (δ.lTensor Q') := by
  refine isFormExact_of_away z hQ hQ' hmap fun θ hθ => ?_
  have hs := isHorizontalMap_rTensor δ (g := LinearMap.mulLeft A z) fun x q => (hQ x q).symm
  obtain ⟨k, η, hη⟩ := exists_pow_of_decomposition hπ hsum hs (fun j θ hθ => by
    obtain ⟨k, F, hF, hex⟩ := h j
    let φ := LinearMap.mulLeft A (z ^ k) ∘ₗ ι j
    have hz (k : ℕ) (x : L) (q : Q) : ⁅x, z ^ k * q⁆ = z ^ k * ⁅x, q⁆ := by
      induction k generalizing q with
      | zero => rw [pow_zero, one_mul, one_mul]
      | succ k ih => rw [pow_succ, mul_assoc, ih, hQ, mul_assoc]
    have hφ (x : L) (m : M j) : φ ⁅x, m⁆ = ⁅x, φ m⁆ := by
      change z ^ k * ι j ⁅x, m⁆ = ⁅x, z ^ k * ι j m⁆
      rw [hz, hι]
    have hπφ (i : J) (x : L) (m : M j) : (π i ∘ₗ φ) ⁅x, m⁆ = ⁅x, (π i ∘ₗ φ) m⁆ :=
      (congrArg (π i) (hφ x m)).trans (hπ i x (φ m))
    choose! η hη using fun i (hi : i ∈ F) => hex i hi (mapForms ((π i ∘ₗ φ).rTensor K) θ) (by
      rw [totalDiff_mapForms (isHorizontalMap_rTensor δ (hπφ i)), hθ, map_zero])
    refine ⟨k, ∑ i ∈ F, mapForms ((ι i).rTensor K) (η i), ?_⟩
    have hK (t : M j ⊗[A] K) :
        ∑ i ∈ F, (ι i).rTensor K ((π i ∘ₗ φ).rTensor K t) = φ.rTensor K t := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul m κ =>
        simp only [LinearMap.rTensor_tmul, ← TensorProduct.sum_tmul]
        exact congrArg (· ⊗ₜ[A] κ) (hF m)
      | add s t hs ht => simp only [map_add, Finset.sum_add_distrib, hs, ht]
    rw [map_sum, LinearMap.rTensor_pow, LinearMap.pow_mulLeft, Finset.sum_congr rfl fun i hi => by
      rw [totalDiff_mapForms (isHorizontalMap_rTensor δ (hι i)), hη i hi]]
    refine funext fun p => AlternatingMap.ext fun v => ?_
    let ev : L [⋀^Fin p]→ₗ[A] Q ⊗[A] K →+ Q ⊗[A] K := AddMonoidHom.mk' (· v) fun _ _ => rfl
    rw [Finset.sum_apply]
    exact (map_sum ev _ F).trans ((hK (θ p v)).trans (LinearMap.rTensor_comp_apply _ _ _ _))) hθ
  exact ⟨k, η, by rw [hη, LinearMap.rTensor_pow, LinearMap.pow_mulLeft]⟩

end Away

end SatakeTheory.CoarseFunctor.Detect
