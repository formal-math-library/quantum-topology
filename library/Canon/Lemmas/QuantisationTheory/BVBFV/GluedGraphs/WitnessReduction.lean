/-
The classes of the image of a compatible identification in a space of residual fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Identification
import Canon.Lemmas.FieldTheory.BVBFV.SeamForm
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.DualClasses
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Existence

/-!
# An identification as a reduction after a shear

Read in a space of residual fields of a glued manifold whose representatives restrict to those of
the pieces, a compatible identification need not send a class to forms of the same class.  The
difference vanishes on the classes that die on the first piece and takes its values in them, so its
square is zero.  Undoing it gives a reduction.

## Main definitions

* `QuantisationTheory.BVBFV.readA`, `QuantisationTheory.BVBFV.readB`: a class as coefficients.
* `QuantisationTheory.BVBFV.componentMapA₁` and its three siblings: the components of an
  identification as maps of cohomology.

## Main results

* `QuantisationTheory.BVBFV.classPairing_eq_add_components`: the pairing of classes in components.
* `QuantisationTheory.BVBFV.exists_reduction_identificationMatrix`: an identification is a
  reduction after a shear.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Shear

open Matrix

variable {R R' : Type} [Fintype R] [Fintype R'] [DecidableEq R'] {h : Matrix R' R' ℝ}

/-- A shear keeps a pairing. -/
theorem shear_mul_transpose (hh : h * h = 0) {A B : Matrix R' R ℝ} (hAB : A * Bᵀ = 1) :
    (1 - h) * A * ((1 + hᵀ) * B)ᵀ = 1 := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A, hAB, Matrix.one_mul, transpose_add,
    transpose_one, transpose_transpose, Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul,
    Matrix.one_mul, hh, sub_zero, sub_add_cancel]

omit [Fintype R] in
/-- A matrix from its sheared one. -/
theorem eq_shear_add (hh : h * h = 0) (A : Matrix R' R ℝ) :
    A = (1 - h) * A + h * ((1 - h) * A) := by
  rw [← Matrix.mul_assoc h, Matrix.mul_sub, Matrix.mul_one, hh, sub_zero, Matrix.sub_mul,
    Matrix.one_mul, sub_add_cancel]

omit [Fintype R] in
/-- A matrix from the one sheared by the transpose. -/
theorem eq_shear_sub (hh : h * h = 0) (B : Matrix R' R ℝ) :
    B = (1 + hᵀ) * B - hᵀ * ((1 + hᵀ) * B) := by
  rw [← Matrix.mul_assoc hᵀ, Matrix.mul_add, Matrix.mul_one, ← transpose_mul, hh, transpose_zero,
    add_zero, Matrix.add_mul, Matrix.one_mul, add_sub_cancel_right]

omit [Fintype R] [DecidableEq R'] in
/-- A product of matrices that keep degrees keeps them. -/
theorem mul_apply_eq_zero_of_degree {d : R → ℕ} {d' : R' → ℕ} {T : Matrix R' R' ℝ}
    {A : Matrix R' R ℝ} {t : R'} {r : R} (hT : ∀ u, d' t ≠ d' u → T t u = 0)
    (hA : ∀ u, d r ≠ d' u → A u r = 0) (hr : d r ≠ d' t) : (T * A) t r = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : d' t = d' u
  · rw [hA u (hu ▸ hr), mul_zero]
  · rw [hT u hu, zero_mul]

end Shear

section Bases

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P} (c : ResidualBases gf)

/-- A class of `H(M, ∂₁M)` of degree `p` as coefficients on the coordinates. -/
def readA (p : Fin (n + 2)) : P.cohomologyA p →ₗ[ℝ] (c.gaugeData.Res → ℝ) :=
  LinearMap.pi fun k => if h : k.1 = p then
    (c.basisA p).coord (Fin.cast (congrArg c.rank h) k.2) else 0

/-- A class of `H(M, ∂₂M)` of degree `d - p` as coefficients on the coordinates. -/
def readB (p : Fin (n + 2)) : P.cohomologyB (n + 1 - p) →ₗ[ℝ] (c.gaugeData.Res → ℝ) :=
  LinearMap.pi fun k => if h : k.1 = p then
    (c.basisB p).coord (Fin.cast (congrArg c.rank h) k.2) else 0

theorem readA_self (p : Fin (n + 2)) (x : P.cohomologyA p) (j : Fin (c.rank p)) :
    readA c p x ⟨p, j⟩ = (c.basisA p).repr x j :=
  LinearMap.congr_fun (dif_pos rfl) x

theorem readB_self (p : Fin (n + 2)) (y : P.cohomologyB (n + 1 - p)) (j : Fin (c.rank p)) :
    readB c p y ⟨p, j⟩ = (c.basisB p).repr y j :=
  LinearMap.congr_fun (dif_pos rfl) y

theorem readA_of_ne {p : Fin (n + 2)} {k : c.gaugeData.Res} (h : k.1 ≠ p) (x : P.cohomologyA p) :
    readA c p x k = 0 := by
  simp [readA, h]

theorem readB_of_ne {p : Fin (n + 2)} {k : c.gaugeData.Res} (h : k.1 ≠ p)
    (y : P.cohomologyB (n + 1 - p)) : readB c p y k = 0 := by
  simp [readB, h]

/-- A sum against the coefficients of a class. -/
theorem sum_readA_mul (p : Fin (n + 2)) (x : P.cohomologyA p) (f : c.gaugeData.Res → ℝ) :
    ∑ k, readA c p x k * f k = ∑ j, (c.basisA p).repr x j * f ⟨p, j⟩ := by
  refine (Fintype.sum_sigma _).trans ((Finset.sum_eq_single p (fun b _ hb =>
    Finset.sum_eq_zero fun j _ => ?_) (fun h => absurd (Finset.mem_univ p) h)).trans
      (Finset.sum_congr rfl fun j _ => ?_))
  · exact mul_eq_zero_of_left (readA_of_ne c (k := ⟨b, j⟩) hb x) _
  · exact congrArg (· * _) (readA_self c p x j)

/-- The form of the coefficients of a class is its representative. -/
theorem sum_readA_chi (p : Fin (n + 2)) (x : P.cohomologyA p) (z : P.M)
    (w : Fin (p : ℕ) → EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ k, readA c p x k * wedgeValue [⟨c.gaugeData.deg k, c.gaugeData.chi k z⟩] w =
      (gf.repA p x).1.1 z w := by
  refine (sum_representatives c p _ (fun k hk => readA_of_ne c hk x) z w).trans ?_
  simp only [readA_self, (c.basisA p).sum_repr]

/-- **The coefficients of two classes pair to their pairing.** -/
theorem sum_readA_mul_readB (p : Fin (n + 2)) (x : P.cohomologyA p)
    (y : P.cohomologyB (n + 1 - p)) :
    ∑ k, readA c p x k * readB c p y k = classPairing P p (n + 1 - p) y x := by
  have hd : ∀ i j, classPairing P p (n + 1 - p) (c.basisB p i) (c.basisA p j) =
      if i = j then 1 else 0 := fun i j => by
    rw [← c.duality p i j, ← classPairing_apply, gf.classB_repB, gf.classA_repA]
  conv_rhs => rw [← (c.basisA p).sum_repr x, ← (c.basisB p).sum_repr y]
  simp only [sum_readA_mul, readB_self, map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

end Bases

section Forms

/-- A form read in an equal degree. -/
theorem homForm_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ} (h : p = q)
    {A : E [⋀^Fin p]→L[ℝ] ℝ} {B : E [⋀^Fin q]→L[ℝ] ℝ}
    (hAB : ∀ v, A v = B (v ∘ Fin.cast h.symm)) : (⟨p, A⟩ : HomForm E) = ⟨q, B⟩ := by
  subst h
  exact congrArg (Sigma.mk p) (ContinuousAlternatingMap.ext fun v => hAB v)

/-- The zero form of any degree has value zero. -/
theorem wedgeValue_zero_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m q : ℕ}
    (w : Fin q → E) : wedgeValue [(⟨m, 0⟩ : HomForm E)] w = 0 := by
  by_cases h : m = q
  · subst h
    exact wedgeValue_singleton_apply _ w
  · exact dif_neg (by simpa [degreeSum] using h)

variable {n : ℕ} {P Q : PolarisedManifold n} (U : ResidualSpace P)

/-- A combination of representatives pulled back along a map. -/
theorem pullback_formA_apply (f : Q.M → P.M) (q : ℕ) (a : U.Res → ℝ) (z : Q.M)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (formA U q a).1 z v =
      ∑ r, a r * wedgeValue [⟨U.deg r,
        (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (U.deg r)]→L[ℝ] ℝ from
          Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (U.chi r).1 z)⟩] v := by
  refine (formA_apply U q a (f z) _).trans (Finset.sum_congr rfl fun r _ => congrArg _ ?_)
  exact (wedgeValue_map_comp (V := EuclideanSpace ℝ (Fin (n + 1)))
    (W := EuclideanSpace ℝ (Fin (n + 1))) [⟨U.deg r, (U.chi r).1 (f z)⟩]
    (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f z) v).symm

end Forms

section Components

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  (Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g)

theorem componentA_eq_compA (P : PolarisedManifold n) (p : ℕ) (v : ResidualFields P (1 - p)) :
    componentA P p v = compA P (1 - p) p v :=
  (compA_apply (by ring) v).symm

theorem componentB_eq_compB (P : PolarisedManifold n) (q : ℕ)
    (v : ResidualFields P ((n : ℤ) - 1 - q)) :
    componentB P q v = compB P ((n : ℤ) - 1 - q) q v :=
  (compB_apply (by ring) v).symm

/-- The component on the first piece of an `A`-class. -/
def componentMapA₁ (p : ℕ) : P.cohomologyA p →ₗ[ℝ] P₁.cohomologyA p :=
  compA P₁ (1 - p) p ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ Φ (1 - p) ∘ₗ residualA P p

/-- The component on the second piece of an `A`-class. -/
def componentMapA₂ (p : ℕ) : P.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p :=
  compA P₂ (1 - p) p ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ Φ (1 - p) ∘ₗ residualA P p

/-- The component on the first piece of a `B`-class. -/
def componentMapB₁ (q : ℕ) : P.cohomologyB q →ₗ[ℝ] P₁.cohomologyB q :=
  compB P₁ ((n : ℤ) - 1 - q) q ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ Φ _ ∘ₗ residualB P q

/-- The component on the second piece of a `B`-class. -/
def componentMapB₂ (q : ℕ) : P.cohomologyB q →ₗ[ℝ] P₂.cohomologyB q :=
  compB P₂ ((n : ℤ) - 1 - q) q ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ Φ _ ∘ₗ residualB P q

/-- A field without `B`-part is that of its `A`-component. -/
theorem eq_residualA_componentA {P : PolarisedManifold n} {p : ℕ} (v : ResidualFields P (1 - p))
    (hv : v.2 = 0) : v = residualA P p (componentA P p v) := by
  refine Prod.ext (funext fun k => ?_) hv
  obtain rfl : k = ⟨p, by ring⟩ := Subsingleton.elim _ _
  exact (componentA_residualA P p (componentA P p v)).symm

/-- A field without `A`-part is that of its `B`-component. -/
theorem eq_residualB_componentB {P : PolarisedManifold n} {q : ℕ}
    (v : ResidualFields P ((n : ℤ) - 1 - q)) (hv : v.1 = 0) :
    v = residualB P q (componentB P q v) := by
  refine Prod.ext hv (funext fun k => ?_)
  obtain rfl : k = ⟨q, by ring⟩ := Subsingleton.elim _ _
  exact (componentB_residualB P q (componentB P q v)).symm

variable {G Φ} {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}

/-- **The pairing of classes is the sum of those of their components.** -/
theorem classPairing_eq_add_components (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) {p q : ℕ} (x : P.cohomologyA p)
    (y : P.cohomologyB q) :
    classPairing P p q y x =
      classPairing P₁ p q (componentMapB₁ Φ q y) (componentMapA₁ Φ p x) +
        classPairing P₂ p q (componentMapB₂ Φ q y) (componentMapA₂ Φ p x) := by
  obtain ⟨hA₁, hA₂⟩ := hΦ.2.1 _ (residualA P p x) rfl
  obtain ⟨hB₁, hB₂⟩ := hΦ.2.2.1 _ (residualB P q y) rfl
  have h := hΦ.1 _ _ (residualB P q y) (residualA P p x)
  rw [hb.apply_classes] at h
  simp only [pairForm, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.fst_apply,
    LinearMap.snd_apply] at h
  rw [eq_residualA_componentA _ hA₁, eq_residualA_componentA _ hA₂,
    eq_residualB_componentB _ hB₁, eq_residualB_componentB _ hB₂, hb₁.apply_classes,
    hb₂.apply_classes, ← mul_add, componentA_eq_compA, componentA_eq_compA, componentB_eq_compB,
    componentB_eq_compB] at h
  exact (mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h).symm

variable (G) in
/-- Against a form that dies on the first piece, only the second piece counts. -/
theorem wedgeIntegral_eq_right {p q : ℕ} (α : P.closedA p) (β : P.closedB q)
    (α₂ : P₂.closedA p) (β₂ : P₂.closedB q)
    (h₁ : Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 = 0)
    (hα : Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1 = α₂.1.1)
    (hβ : β₂.1.1 = Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1) :
    P.wedgeIntegral β.1.1 α.1.1 = P₂.wedgeIntegral β₂.1.1 α₂.1.1 := by
  refine (G.wedgeIntegral_eq_add β.1.2.1 α.1.2.1).trans ?_
  rw [P₁.wedgeIntegral_eq_zero_right _ h₁, zero_add, hα, ← hβ]

end Components

section Glued

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) (c : ResidualBases gf) {U : ResidualSpace P}
  (σ : U.Res ≃ c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)

section Coefficients

variable (Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g)

/-- The components of an `A`-class as coefficients on the coordinates of the glued space. -/
def componentCoeffA (p : Fin (n + 2)) : P.cohomologyA p →ₗ[ℝ] (U.Res → ℝ) :=
  LinearMap.pi fun r => Sum.elim
    (fun k => LinearMap.proj k ∘ₗ readA c₁ p ∘ₗ componentMapA₁ Φ p)
    (fun k => LinearMap.proj k ∘ₗ readA c₂ p ∘ₗ componentMapA₂ Φ p) (σ r)

/-- The components of a `B`-class as coefficients on the coordinates of the glued space. -/
def componentCoeffB (p : Fin (n + 2)) (y : P.cohomologyB (n + 1 - p)) (r : U.Res) : ℝ :=
  Sum.elim (readB c₁ p (componentMapB₁ Φ _ y)) (readB c₂ p (componentMapB₂ Φ _ y)) (σ r)

theorem componentCoeffA_inl (p : Fin (n + 2)) (x : P.cohomologyA p) (k : c₁.gaugeData.Res) :
    componentCoeffA c₁ c₂ σ Φ p x (σ.symm (Sum.inl k)) =
      readA c₁ p (componentMapA₁ Φ p x) k := by
  simp [componentCoeffA]

theorem componentCoeffA_inr (p : Fin (n + 2)) (x : P.cohomologyA p) (k : c₂.gaugeData.Res) :
    componentCoeffA c₁ c₂ σ Φ p x (σ.symm (Sum.inr k)) =
      readA c₂ p (componentMapA₂ Φ p x) k := by
  simp [componentCoeffA]

/-- The components of a class live in its degree. -/
theorem componentCoeffA_eq_zero
    (hσ : ∀ r, U.deg r = Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg (σ r))
    (p : Fin (n + 2)) (x : P.cohomologyA p) :
    IsHomogeneous U p (componentCoeffA c₁ c₂ σ Φ p x) := fun r hr => by
  have hs := hσ r
  simp only [componentCoeffA, LinearMap.pi_apply]
  rcases hk : σ r with k | k <;> rw [hk] at hs <;>
    exact readA_of_ne _ (fun e => hr (hs.trans (congrArg Fin.val e))) _

variable (ι : Type)

/-- The row of an `A`-coordinate in the matrix of an identification. -/
theorem identificationMatrix_eq_componentCoeffA (i : ι) (p : Fin (n + 2)) (j : Fin (c.rank p))
    (r : U.Res) :
    identificationMatrix c₁ c₂ c ι Φ (true, i, ⟨p, j⟩) (true, i, σ r) =
      componentCoeffA c₁ c₂ σ Φ p (c.basisA p j) r := by
  rcases hk : σ r with ⟨p', j'⟩ | ⟨p', j'⟩ <;> conv_rhs => rw [← σ.symm_apply_apply r, hk]
  · refine Eq.trans ?_ (componentCoeffA_inl c₁ c₂ σ Φ p (c.basisA p j) ⟨p', j'⟩).symm
    by_cases hp : p' = p
    · subst hp
      refine Eq.trans ?_ (readA_self _ _ _ j').symm
      simp [identificationMatrix, componentMapA₁, componentA_eq_compA]
    · refine Eq.trans ?_ (readA_of_ne _ (k := ⟨p', j'⟩) hp _).symm
      simp [identificationMatrix, hp]
  · refine Eq.trans ?_ (componentCoeffA_inr c₁ c₂ σ Φ p (c.basisA p j) ⟨p', j'⟩).symm
    by_cases hp : p' = p
    · subst hp
      refine Eq.trans ?_ (readA_self _ _ _ j').symm
      simp [identificationMatrix, componentMapA₂, componentA_eq_compA]
    · refine Eq.trans ?_ (readA_of_ne _ (k := ⟨p', j'⟩) hp _).symm
      simp [identificationMatrix, hp]

/-- The row of a `B`-coordinate in the matrix of an identification. -/
theorem identificationMatrix_eq_componentCoeffB (i : ι) (p : Fin (n + 2)) (j : Fin (c.rank p))
    (r : U.Res) :
    identificationMatrix c₁ c₂ c ι Φ (false, i, ⟨p, j⟩) (false, i, σ r) =
      componentCoeffB c₁ c₂ σ Φ p (c.basisB p j) r := by
  rcases hk : σ r with ⟨p', j'⟩ | ⟨p', j'⟩
  · simp only [componentCoeffB, hk]
    by_cases hp : p' = p
    · subst hp
      refine Eq.trans ?_ (readB_self _ _ _ j').symm
      simp [identificationMatrix, componentMapB₁, componentB_eq_compB]
    · refine Eq.trans ?_ (readB_of_ne _ (k := ⟨p', j'⟩) hp _).symm
      simp [identificationMatrix, hp]
  · simp only [componentCoeffB, hk]
    by_cases hp : p' = p
    · subst hp
      refine Eq.trans ?_ (readB_self _ _ _ j').symm
      simp [identificationMatrix, componentMapB₂, componentB_eq_compB]
    · refine Eq.trans ?_ (readB_of_ne _ (k := ⟨p', j'⟩) hp _).symm
      simp [identificationMatrix, hp]

variable {G : BoundaryGluing P₁ P₂ P}
  {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}

/-- **The components of dual bases are dual.** -/
theorem sum_componentCoeff_mul (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
    (hb : IsResidualPairing P b) (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    (t t' : c.gaugeData.Res) :
    ∑ r, componentCoeffA c₁ c₂ σ Φ t.1 (c.basisA t.1 t.2) r *
        componentCoeffB c₁ c₂ σ Φ t'.1 (c.basisB t'.1 t'.2) r = if t = t' then 1 else 0 := by
  obtain ⟨p, j⟩ := t
  obtain ⟨p', j'⟩ := t'
  rw [← Equiv.sum_comp σ.symm, Fintype.sum_sum_type]
  simp only [componentCoeffA_inl, componentCoeffA_inr, componentCoeffB, Equiv.apply_symm_apply,
    Sum.elim_inl, Sum.elim_inr]
  by_cases hp : p = p'
  · subst hp
    rw [sum_readA_mul_readB, sum_readA_mul_readB,
      ← classPairing_eq_add_components hb₁ hb₂ hb hΦ, ← gf.classA_repA _ (c.basisA p j),
      ← gf.classB_repB _ (c.basisB p j'), classPairing_apply]
    refine (c.duality p j' j).trans (if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl)
    · exact e ▸ rfl
    · exact (eq_of_heq (Sigma.mk.inj e).2).symm
  · refine Eq.trans ?_ (if_neg fun e => hp (Sigma.mk.inj e).1).symm
    rw [Finset.sum_eq_zero (fun k _ => ?_), Finset.sum_eq_zero (fun k _ => ?_), add_zero] <;>
    · by_cases hk : k.1 = p
      · exact mul_eq_zero_of_right _ (readB_of_ne _ (fun e => hp (hk.symm.trans e)) _)
      · exact mul_eq_zero_of_left (readA_of_ne _ hk _) _

end Coefficients

section Restrictions

variable (G : BoundaryGluing P₁ P₂ P) (Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g)
  (hσ : ∀ r, U.deg r = Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg (σ r))

theorem pullback_formA_eq_add {q : ℕ} {Q : PolarisedManifold n} (f : Q.M → P.M) (a : U.Res → ℝ)
    (z : Q.M) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (formA U q a).1 z v =
      (∑ k, a (σ.symm (Sum.inl k)) * wedgeValue [⟨U.deg (σ.symm (Sum.inl k)),
        (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (U.deg (σ.symm (Sum.inl k)))]→L[ℝ] ℝ from
          Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (U.chi _).1 z)⟩] v) +
      ∑ k, a (σ.symm (Sum.inr k)) * wedgeValue [⟨U.deg (σ.symm (Sum.inr k)),
        (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (U.deg (σ.symm (Sum.inr k)))]→L[ℝ] ℝ from
          Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (U.chi _).1 z)⟩] v := by
  rw [pullback_formA_apply, ← Equiv.sum_comp σ.symm, Fintype.sum_sum_type]

include hσ

/-- The form of the components of a class restricts to the first piece as the representative of
its first component. -/
theorem pullback_componentCoeff_left
    (hA₁ : ∀ k x (v : Fin (U.deg (σ.symm (Sum.inl k))) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl)
          (U.chi (σ.symm (Sum.inl k))).1 x v =
        c₁.gaugeData.chi k x (v ∘ Fin.cast (by simp [hσ])))
    (hA₀ : ∀ k, Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl)
          (U.chi (σ.symm (Sum.inr k))).1 = 0)
    (p : Fin (n + 2)) (x : P.cohomologyA p) :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl)
        (formA U p (componentCoeffA c₁ c₂ σ Φ p x)).1 =
      (gf₁.repA p (componentMapA₁ Φ p x)).1.1 := by
  refine funext fun z => ContinuousAlternatingMap.ext fun v => ?_
  refine (pullback_formA_eq_add c₁ c₂ σ _ _ z v).trans ((congrArg₂ (· + ·) ?_ ?_).trans
    (add_zero _))
  · refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (sum_readA_chi c₁ p _ z v)
    rw [componentCoeffA_inl]
    exact congrArg (fun a : HomForm (EuclideanSpace ℝ (Fin (n + 1))) => _ * wedgeValue [a] v)
      (homForm_congr (E := EuclideanSpace ℝ (Fin (n + 1))) (by simp [hσ]) (hA₁ k z))
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [congrFun (hA₀ k) z]
    exact mul_eq_zero_of_right _ (wedgeValue_zero_form (E := EuclideanSpace ℝ (Fin (n + 1))) v)

/-- The form of the components of a class with zero first component restricts to the second piece
as the representative of its second component. -/
theorem pullback_componentCoeff_right
    (hA₂ : ∀ k x (v : Fin (U.deg (σ.symm (Sum.inr k))) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr)
          (U.chi (σ.symm (Sum.inr k))).1 x v =
        c₂.gaugeData.chi k x (v ∘ Fin.cast (by simp [hσ])))
    (p : Fin (n + 2)) (x : P.cohomologyA p) (h0 : componentMapA₁ Φ p x = 0) :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr)
        (formA U p (componentCoeffA c₁ c₂ σ Φ p x)).1 =
      (gf₂.repA p (componentMapA₂ Φ p x)).1.1 := by
  refine funext fun z => ContinuousAlternatingMap.ext fun v => ?_
  refine (pullback_formA_eq_add c₁ c₂ σ _ _ z v).trans ((congrArg₂ (· + ·) ?_ ?_).trans
    (zero_add _))
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [componentCoeffA_inl, h0, map_zero]
    exact zero_mul _
  · refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (sum_readA_chi c₂ p _ z v)
    rw [componentCoeffA_inr]
    exact congrArg (fun a : HomForm (EuclideanSpace ℝ (Fin (n + 1))) => _ * wedgeValue [a] v)
      (homForm_congr (E := EuclideanSpace ℝ (Fin (n + 1))) (by simp [hσ]) (hA₂ k z))

end Restrictions

/-- Matrices with cycle rows of the classes of the bases are a reduction. -/
theorem isResidualReduction_of_cycles (A B : Matrix c.gaugeData.Res U.Res ℝ)
    (hdA : ∀ t r, U.deg r ≠ c.gaugeData.deg t → A t r = 0)
    (hdB : ∀ t r, U.deg r ≠ c.gaugeData.deg t → B t r = 0) (hAB : A * B.transpose = 1)
    (hA : A * Matrix.of U.differential = 0) (hB : B * (Matrix.of U.differential).transpose = 0)
    (a : ∀ t : c.gaugeData.Res, cycles U t.1)
    (ha : ∀ t, P.classA _ (cycleForm U _ (a t)) = c.basisA t.1 t.2)
    (hrow : ∀ t r, A t r = (a t).1 r) :
    IsResidualReduction U (ResidualSpace.ofBases c) fun k t r => if k then A t r else B t r := by
  have hpair : ∀ t t', ∑ r, A t r * B t' r = if t = t' then 1 else 0 := fun t t' =>
    ((Matrix.mul_apply (M := A) (N := B.transpose)).symm.trans (congrFun (congrFun hAB t) t')).trans
      Matrix.one_apply
  have hD : ∀ t s, ∑ r, A t r * U.differential r s = 0 := fun t s =>
    (Matrix.mul_apply ..).symm.trans (congrFun (congrFun hA t) s)
  have hclass : ∀ (q : ℕ) (v : c.gaugeData.Res → ℝ) (β' β : P.closedA q),
      (∀ t, c.gaugeData.deg t ≠ q → v t = 0) →
      (∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        β'.1.1 x w = ∑ t, v t * wedgeValue [⟨c.gaugeData.deg t, c.gaugeData.chi t x⟩] w ∧
        β.1.1 x w = ∑ r, (∑ t, v t * A t r) * wedgeValue [⟨U.deg r, (U.chi r).1 x⟩] w) →
      P.classA q β = P.classA q β' := fun q v β' β hv hval => by
    refine classA_combination U c a ha v hv fun x w => ⟨(hval x w).1, (hval x w).2.trans ?_⟩
    refine Finset.sum_congr rfl fun r _ => congrArg (· * _) ?_
    exact Finset.sum_congr rfl fun t _ => congrArg (v t * ·) (hrow t r)
  have hzero : ∀ (t : c.gaugeData.Res) (f : c.gaugeData.Res → ℝ),
      ∑ u, (ResidualSpace.ofBases c).differential t u * f u = 0 :=
    fun t f => Finset.sum_eq_zero fun u _ => zero_mul _
  refine ⟨fun k => Bool.rec hdB hdA k, hpair, fun t s => (hD t s).trans (hzero t _).symm,
    fun t s => ((Matrix.mul_apply (M := B) (N := (Matrix.of U.differential).transpose)).symm.trans
      (congrFun (congrFun hB t) s)).trans (Finset.sum_eq_zero fun _ _ => zero_mul _).symm,
    hclass, fun q v β' β _ hval => classB_eq_of_classA_eq (W' := ResidualSpace.ofBases c)
      (fun k t r => if k then A t r else B t r) hdA hpair
      (fun t s => (hD t s).trans (hzero t _).symm) hclass q v β' β hval⟩

end Glued

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) (c : ResidualBases gf) {ι : Type}

/-- **An identification is a reduction after a shear.** For a space of residual fields whose
representatives restrict to those of the pieces, the identification is a matrix `1 + h`, of square
zero less one, times a reduction. -/
theorem exists_reduction_identificationMatrix (U : ResidualSpace P)
    (σ : U.Res ≃ c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)
    (hσ : ∀ r, U.deg r = Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg (σ r))
    (hA₁ : ∀ k x (v : Fin (U.deg (σ.symm (Sum.inl k))) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl)
          (U.chi (σ.symm (Sum.inl k))).1 x v =
        c₁.gaugeData.chi k x (v ∘ Fin.cast (by simp [hσ])))
    (hA₀ : ∀ k, Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl)
          (U.chi (σ.symm (Sum.inr k))).1 = 0)
    (hA₂ : ∀ k x (v : Fin (U.deg (σ.symm (Sum.inr k))) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr)
          (U.chi (σ.symm (Sum.inr k))).1 x v =
        c₂.gaugeData.chi k x (v ∘ Fin.cast (by simp [hσ])))
    {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
    {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
    (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
    (hb : IsResidualPairing P b) (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    (Mw : Bool → c.gaugeData.Res → U.Res → ℝ)
    (hMw : ∀ (k : Bool) (i : ι) t r,
      Mw k t r = identificationMatrix c₁ c₂ c ι Φ (k, i, t) (k, i, σ r))
    [Nonempty ι]
    (hkerA : ∀ t s, ∑ r, Mw true t r * U.differential r s = 0)
    (hkerB : ∀ t s, ∑ r, Mw false t r * U.differential s r = 0) :
    ∃ (h : Matrix c.gaugeData.Res c.gaugeData.Res ℝ)
      (M : Bool → c.gaugeData.Res → U.Res → ℝ),
      (∀ t u, c.gaugeData.deg t ≠ c.gaugeData.deg u → h t u = 0) ∧ h * h = 0 ∧
      IsResidualReduction U (ResidualSpace.ofBases c) M ∧
      (∀ t r, Mw true t r = M true t r + ∑ u, h t u * M true u r) ∧
      ∀ t r, Mw false t r = M false t r - ∑ u, h u t * M false u r := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hrowA : ∀ (p : Fin (n + 2)) j r,
      Mw true ⟨p, j⟩ r = componentCoeffA c₁ c₂ σ Φ p (c.basisA p j) r :=
    fun p j r => (hMw true i ⟨p, j⟩ r).trans
      (identificationMatrix_eq_componentCoeffA c₁ c₂ c σ Φ ι i p j r)
  have hrowB : ∀ (p : Fin (n + 2)) j r,
      Mw false ⟨p, j⟩ r = componentCoeffB c₁ c₂ σ Φ p (c.basisB p j) r :=
    fun p j r => (hMw false i ⟨p, j⟩ r).trans
      (identificationMatrix_eq_componentCoeffB c₁ c₂ c σ Φ ι i p j r)
  have hhom := componentCoeffA_eq_zero c₁ c₂ σ Φ hσ
  have hcyc : ∀ (p : Fin (n + 2)) x,
      differentialA U (componentCoeffA c₁ c₂ σ Φ p x) = 0 := fun p x => by
    have h0 : differentialA U ∘ₗ componentCoeffA c₁ c₂ σ Φ p = 0 :=
      (c.basisA p).ext fun j => funext fun s => by
        refine (differentialA_apply U _ s).trans (Eq.trans ?_ (hkerA ⟨p, j⟩ s))
        exact Finset.sum_congr rfl fun r _ => congrArg (· * _) (hrowA p j r).symm
    exact LinearMap.congr_fun h0 x
  -- their forms and the classes of these
  let cyc : ∀ p : Fin (n + 2), P.cohomologyA p →ₗ[ℝ] cycles U p := fun p =>
    (componentCoeffA c₁ c₂ σ Φ p).codRestrict _ fun x => ⟨hhom p x, hcyc p x⟩
  let cls : ∀ p : Fin (n + 2), P.cohomologyA p →ₗ[ℝ] P.cohomologyA p := fun p =>
    P.classA p ∘ₗ cycleForm U p ∘ₗ cyc p
  let N : ∀ p : Fin (n + 2), P.cohomologyA p →ₗ[ℝ] P.cohomologyA p := fun p =>
    cls p - LinearMap.id
  have hform₁ : ∀ (p : Fin (n + 2)) x, Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
      (G.fold ∘ Sum.inl) (cycleForm U p (cyc p x)).1.1 =
        (gf₁.repA p (componentMapA₁ Φ p x)).1.1 :=
    pullback_componentCoeff_left c₁ c₂ σ G Φ hσ hA₁ hA₀
  have hform₂ : ∀ (p : Fin (n + 2)) x, componentMapA₁ Φ p x = 0 →
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr)
        (cycleForm U p (cyc p x)).1.1 = (gf₂.repA p (componentMapA₂ Φ p x)).1.1 :=
    pullback_componentCoeff_right c₁ c₂ σ G Φ hσ hA₂
  choose resA rA hresA hrA using G.exists_restrictionA
  choose resB rB hresB hrB using G.exists_restrictionB
  have ha₁ : ∀ p α, componentMapA₁ Φ p (P.classA p α) = P₁.classA p (resA p α) := fun p α =>
    (componentA_eq_compA P₁ p _).symm.trans (hΦ.2.2.2.1 p α (resA p α) (hresA p α)).1
  have hb₂' : ∀ q β, componentMapB₂ Φ q (P.classB q β) = P₂.classB q (resB q β) := fun q β =>
    (componentB_eq_compB P₂ q _).symm.trans (hΦ.2.2.2.2 q β (resB q β) (hresB q β)).1
  have hN₁ : ∀ (p : Fin (n + 2)) x, componentMapA₁ Φ p (N p x) = 0 := fun p x => by
    simp only [N, cls, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub,
      sub_eq_zero]
    refine (ha₁ _ _).trans ?_
    rw [show resA p (cycleForm U p (cyc p x)) = gf₁.repA p (componentMapA₁ Φ p x) from
      Subtype.ext (Subtype.ext ((hresA _ _).trans (hform₁ p x))), gf₁.classA_repA]
  have hN₀ : ∀ (p : Fin (n + 2)) x, componentMapA₁ Φ p x = 0 → N p x = 0 := fun p x h0 => by
    refine eq_zero_of_classPairing_left P (q := n + 1 - p) (by omega) _ fun y => ?_
    obtain ⟨β, rfl⟩ := classB_surjective P _ y
    refine (map_sub _ _ _).trans (sub_eq_zero.2 ((classPairing_apply P β _).trans
      (Eq.trans ?_ (classPairing_eq_add_components hb₁ hb₂ hb hΦ x (P.classB _ β)).symm)))
    refine Eq.trans ?_ ((congrArg₂ (· + ·) ((congrArg _ h0).trans (map_zero _))
      (congrArg (fun y => classPairing P₂ p _ y _) (hb₂' _ β))).trans (zero_add _)).symm
    refine Eq.trans ?_ ((classPairing_apply P₂ (resB _ β) (gf₂.repA p _)).symm.trans
      (congrArg _ (gf₂.classA_repA p (componentMapA₂ Φ p x))))
    refine wedgeIntegral_eq_right G (cycleForm U p (cyc p x)) β _ _ ?_ (hform₂ p x h0) (hresB _ β)
    rw [hform₁, h0, map_zero]
    rfl
  have hNN : ∀ (p : Fin (n + 2)) x, N p (N p x) = 0 := fun p x => hN₀ p _ (hN₁ p x)
  -- the shear
  let h : Matrix c.gaugeData.Res c.gaugeData.Res ℝ := Matrix.of fun t u =>
    readA c t.1 (N t.1 (c.basisA t.1 t.2)) u
  let A : Matrix c.gaugeData.Res U.Res ℝ := Matrix.of (Mw true)
  let B : Matrix c.gaugeData.Res U.Res ℝ := Matrix.of (Mw false)
  have hdeg : ∀ t u, c.gaugeData.deg t ≠ c.gaugeData.deg u → h t u = 0 := fun t u hne =>
    readA_of_ne c (fun e => hne (congrArg Fin.val e.symm)) _
  have hsum : ∀ (p : Fin (n + 2)) z (L : ∀ b : Fin (n + 2), P.cohomologyA b →ₗ[ℝ] ℝ),
      ∑ u, readA c p z u * L u.1 (c.basisA u.1 u.2) = L p z := fun p z L => by
    conv_rhs => rw [← (c.basisA p).sum_repr z, map_sum]
    simp only [sum_readA_mul, map_smul, smul_eq_mul]
  have hh : h * h = 0 := Matrix.ext fun t u => by
    rw [Matrix.mul_apply]
    refine (hsum t.1 (N t.1 (c.basisA t.1 t.2)) fun b =>
      LinearMap.proj u ∘ₗ readA c b ∘ₗ N b).trans ?_
    simp [hNN]
  have hrow : ∀ (t : c.gaugeData.Res) (r : U.Res),
      ((1 - h) * A : Matrix c.gaugeData.Res U.Res ℝ) t r =
        componentCoeffA c₁ c₂ σ Φ t.1 (c.basisA t.1 t.2 - N t.1 (c.basisA t.1 t.2)) r :=
    fun t r => by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply, map_sub, Pi.sub_apply]
    refine congrArg₂ (· - ·) (hrowA t.1 t.2 r) ?_
    refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_)
      (hsum t.1 (N t.1 (c.basisA t.1 t.2)) fun b => LinearMap.proj r ∘ₗ componentCoeffA c₁ c₂ σ Φ b)
    exact congrArg (_ * ·) (hrowA u.1 u.2 r)
  have hpair : A * B.transpose = 1 := Matrix.ext fun t t' => by
    rw [Matrix.one_apply, ← sum_componentCoeff_mul c₁ c₂ c σ Φ hb₁ hb₂ hb hΦ t t',
      Matrix.mul_apply]
    exact Finset.sum_congr rfl fun r _ =>
      congrArg₂ (· * ·) (hrowA t.1 t.2 r) (hrowB t'.1 t'.2 r)
  have hMdeg : ∀ k t r, U.deg r ≠ c.gaugeData.deg t → Mw k t r = 0 := by
    rintro k ⟨p, j⟩ r hr
    have hs := hσ r
    cases k
    · rw [hrowB]
      simp only [componentCoeffB]
      rcases hk : σ r with u | u <;> rw [hk] at hs <;>
        exact readB_of_ne _ (fun e => hr (hs.trans (congrArg Fin.val e))) _
    · rw [hrowA]
      exact hhom p _ r hr
  have hne : ∀ t u, c.gaugeData.deg t ≠ c.gaugeData.deg u → t ≠ u := fun t u hu e => hu (e ▸ rfl)
  refine ⟨h, fun k t r => if k then ((1 - h) * A : Matrix c.gaugeData.Res U.Res ℝ) t r
    else ((1 + h.transpose) * B : Matrix c.gaugeData.Res U.Res ℝ) t r, hdeg, hh,
    isResidualReduction_of_cycles c ((1 - h) * A) ((1 + h.transpose) * B)
      (fun t r hr => ?_) (fun t r hr => ?_) (shear_mul_transpose hh hpair) ?_ ?_
      (fun t => cyc t.1 (c.basisA t.1 t.2 - N t.1 (c.basisA t.1 t.2))) (fun t => ?_) hrow,
    fun t r => ?_, fun t r => ?_⟩
  · exact mul_apply_eq_zero_of_degree (d' := c.gaugeData.deg) (fun u hu => by
      rw [Matrix.sub_apply, Matrix.one_apply_ne (hne t u hu), hdeg t u hu, sub_zero])
      (fun u => hMdeg true u r) hr
  · exact mul_apply_eq_zero_of_degree (d' := c.gaugeData.deg) (fun u hu => by
      rw [Matrix.add_apply, Matrix.one_apply_ne (hne t u hu), Matrix.transpose_apply,
        hdeg u t hu.symm, add_zero])
      (fun u => hMdeg false u r) hr
  · rw [Matrix.mul_assoc, show A * Matrix.of U.differential = 0 from
      Matrix.ext fun a a' => (Matrix.mul_apply ..).trans (hkerA a a'), Matrix.mul_zero]
  · rw [Matrix.mul_assoc, show B * (Matrix.of U.differential).transpose = 0 from
      Matrix.ext fun a a' => (Matrix.mul_apply ..).trans (hkerB a a'), Matrix.mul_zero]
  · show cls t.1 _ = _
    have e : ∀ y, cls t.1 y = y + N t.1 y := fun y => (add_sub_cancel y _).symm
    rw [e, map_sub, hNN, sub_zero, sub_add_cancel]
  · refine (congrFun (congrFun (eq_shear_add hh A) t) r).trans ?_
    rw [Matrix.add_apply, Matrix.mul_apply (M := h) (N := (1 - h) * A)]
    rfl
  · refine (congrFun (congrFun (eq_shear_sub hh B) t) r).trans ?_
    rw [Matrix.sub_apply, Matrix.mul_apply (M := h.transpose) (N := (1 + h.transpose) * B)]
    rfl

end QuantisationTheory.BVBFV
