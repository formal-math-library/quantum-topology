import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.Finiteness
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.LoopValues
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.FactorizationSums
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.HomogeneousPart
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.KinkModel

/-!
# The resolutions with a smoothed crossing as copies of the arcs at the crossings

The loop times powers of `v` identifies the resolution of two pairs of arcs with `n` shifted
copies of the arcs at the crossings, and each resolution with one wide edge with `n - 1`. In these
copies the maps between them are multiplication by `v` minus an end.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

namespace MatrixFactorization

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ} {M N L P Q : MatrixFactorization n w}

/-- A homotopy equivalence becomes an isomorphism. -/
lemma isIso_map_of_isHomotopyEquiv {f : M ⟶ N} (h : IsHomotopyEquiv f) :
    IsIso ((CategoryTheory.Quotient.functor (homotopic n w)).map f) := by
  obtain ⟨g, h₁, h₂⟩ := h
  exact (homotopyIso f g h₁ h₂).isIso_hom

/-- Taking parts of degree zero commutes with composing by maps of factorizations. -/
lemma degreeZeroPart_comp {g : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier}
    (hg : N.differential ∘ₗ g = g ∘ₗ M.differential) (f : N ⟶ P) :
    (degreeZeroPart g hg ≫ f).1 = GradedFreeModule.shiftPart (f.1 ∘ₗ g) 0 0 := by
  have h := GradedFreeModule.shiftPart_comp_left g f.2.1 0 0
  rw [add_zero, add_zero] at h
  exact h.symm

/-- Equal linear composites give equal composites of parts of degree zero. -/
lemma degreeZeroPart_comp_eq {g : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier}
    (hg : N.differential ∘ₗ g = g ∘ₗ M.differential) {g' : L.Carrier →ₗ[MvPolynomial σ ℚ] Q.Carrier}
    (hg' : Q.differential ∘ₗ g' = g' ∘ₗ L.differential) (f : N ⟶ P) (e : M ⟶ L) (f' : Q ⟶ P)
    (h : f.1 ∘ₗ g = (f'.1 ∘ₗ g') ∘ₗ e.1) :
    degreeZeroPart g hg ≫ f = e ≫ degreeZeroPart g' hg' ≫ f' := by
  have h' := GradedFreeModule.shiftPart_comp_right e.2.1 (f'.1 ∘ₗ g') 0 0
  rw [add_zero, add_zero] at h'
  refine hom_ext ((degreeZeroPart_comp hg f).trans ?_)
  rw [h]
  exact h'.trans (congrArg (· ∘ₗ e.1) (degreeZeroPart_comp hg' f').symm)

/-- A map out of a sum is homogeneous if it is so on each term. -/
lemma isHomogeneousMap_of_pi {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : ι → MatrixFactorization n w} {N : GradedFreeModule σ} {k : ℤ} {p : ZMod 2}
    (f : (MatrixFactorization.pi M).Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier)
    (h : ∀ j, GradedFreeModule.IsHomogeneousMap (M := (M j).toGradedFreeModule)
      (f ∘ₗ LinearMap.single _ (fun i => (M i).Carrier) j) k p) :
    GradedFreeModule.IsHomogeneousMap (M := (MatrixFactorization.pi M).toGradedFreeModule)
      f k p := by
  classical
  rintro ⟨j, x⟩ y m hm
  refine h j x y m ?_
  have e : (MatrixFactorization.pi M).basis ⟨j, x⟩ =
      LinearMap.single (MvPolynomial σ ℚ) (fun i => (M i).Carrier) j ((M j).basis x) := by
    show (Pi.basis fun i => (M i).basis) ⟨j, x⟩ = _
    rw [Pi.basis_apply]
    rfl
  rwa [e] at hm

end MatrixFactorization

open MatrixFactorization

namespace AntiparallelBigon

variable (ρ : Bool) (n : ℕ)

/-- The shifts of the copies: `κ`, `κ + 2`, …. -/
def copiesDegree (κ : ℤ) (d : ℕ) (j : Fin d) : ℤ := κ + 2 * (j : ℕ)

/-- Odd copies of the arcs at the crossings. -/
def copies (κ : ℤ) (d : ℕ) : MatrixFactorization n (boundaryPotential n (inward ρ)) :=
  MatrixFactorization.pi fun j : Fin d => (arcs ρ n false).shift 1 (copiesDegree κ d j)

/-- The passage to maps up to homotopy. -/
abbrev classFunctor : MatrixFactorization n (boundaryPotential n (inward ρ)) ⥤
    CategoryTheory.Quotient (homotopic n (boundaryPotential n (inward ρ))) :=
  CategoryTheory.Quotient.functor _

/-- The copies have finite-dimensional cohomology. -/
lemma copies_hasFiniteCohomology (κ : ℤ) (d : ℕ) : (copies ρ n κ d).HasFiniteCohomology :=
  hasFiniteCohomology_pi _ fun _ =>
    hasFiniteCohomology_shift (arcs_hasFiniteCohomology ρ n false) _ _

variable {ρ n}

namespace Elimination

variable {s : Finset (Fin 2)} (E : Elimination ρ n s)

/-- The degree of a set of rows of the model. -/
def modelDegree (T : Finset (Fin 2)) : ℤ :=
  offset n s + rowDegree n s (E.firstRow.succAbove E.lastRow) +
    ∑ i ∈ T, rowDegree n s (E.firstRow.succAbove (E.lastRow.succAbove i))

/-- A map out of shifted arcs into the model is homogeneous if its values at the unit vectors
have the right degrees. -/
lemma isHomogeneousMap_of_single (apart : Bool) {p : ZMod 2} {κ : ℤ}
    (f : (Finset (Fin 2) → EndRing) →ₗ[MvPolynomial (Fin 4) ℚ]
      (Finset (Fin 2) → AdjoinRoot E.modulus))
    (hf : ∀ S T, f (Pi.single S 1) T = 0 ∨ ((T.card : ZMod 2) + 1 = S.card + p ∧
      HasRootDegree E.monic (f (Pi.single S 1) T)
        ((S.card : ℤ) * (1 - (n : ℤ)) + κ - E.modelDegree T))) :
    GradedFreeModule.IsHomogeneousMap (M := ((arcs ρ n apart).shift p κ).toGradedFreeModule)
      (N := E.model.toGradedFreeModule) f 0 0 := by
  classical
  rintro ⟨S, a⟩ ⟨T, c⟩ m h
  have ha : a = 0 := Subsingleton.elim _ _
  subst ha
  have hb : ((arcs ρ n apart).shift p κ).basis ⟨S, (0 : PEmpty.{1} →₀ ℕ)⟩ =
      (Pi.single S 1 : Finset (Fin 2) → EndRing) := by
    show (Pi.basis fun _ => basisMonomials PEmpty.{1} (MvPolynomial (Fin 4) ℚ)) ⟨S, 0⟩ = _
    rw [Pi.basis_apply, coe_basisMonomials]
    rfl
  rw [hb] at h
  erw [rootModule_repr] at h
  change ((AdjoinRoot.modByMonicHom E.monic (f (Pi.single S 1) T)).coeff (c : ℕ)).coeff m ≠ 0 at h
  rcases hf S T with h0 | ⟨hp, hd⟩
  · rw [h0, map_zero] at h
    simp at h
  have := hd c m h
  refine ⟨show (T.card : ZMod 2) + 1 = S.card + p + 0 by rw [add_zero]; exact hp, ?_⟩
  show 2 * (m.degree : ℤ) + (E.modelDegree T + 2 * ((c : ℕ) : ℤ)) =
    (0 + ∑ _i ∈ S, (1 - (n : ℤ))) + 2 * ((0 : PEmpty.{1} →₀ ℕ).degree : ℤ) + κ + 0
  rw [Finset.sum_const, nsmul_eq_mul, map_zero]
  push_cast
  linarith

/-- The map with the signs `e` at the sets of rows and the powers of the root at the copies. -/
def rootValues (e : Finset (Fin 2) → AdjoinRoot E.modulus) (d : ℕ) :
    (Fin d → Finset (Fin 2) → EndRing) →ₗ[MvPolynomial (Fin 4) ℚ]
      (Finset (Fin 2) → AdjoinRoot E.modulus) :=
  LinearMap.pi fun T => LinearMap.mulLeft (MvPolynomial (Fin 4) ℚ) (e T) ∘ₗ
    (rootMap PUnit E.modulus).toLinearMap ∘ₗ Divisor.ofCoeffs (Fin 4) d ∘ₗ
      LinearMap.pi fun j => endValue.toLinearMap ∘ₗ LinearMap.proj T ∘ₗ LinearMap.proj j

lemma rootValues_apply (e : Finset (Fin 2) → AdjoinRoot E.modulus) {d : ℕ}
    (u : Fin d → Finset (Fin 2) → EndRing) (T : Finset (Fin 2)) :
    E.rootValues e d u T =
      e T * rootMap PUnit E.modulus (Divisor.ofCoeffs (Fin 4) d fun j => endValue (u j T)) := rfl

/-- The values of a matrix are multiplied by what it multiplies polynomials by. -/
lemma rootValues_tupleMap (e : Finset (Fin 2) → AdjoinRoot E.modulus) {d d' : ℕ}
    (Φ : (Fin d → MvPolynomial (Fin 4) ℚ) →ₗ[MvPolynomial (Fin 4) ℚ]
      (Fin d' → MvPolynomial (Fin 4) ℚ)) {v : OneMarkRing (Fin 4)}
    (hΦ : ∀ x, Divisor.ofCoeffs (Fin 4) d' (Φ x) = v * Divisor.ofCoeffs (Fin 4) d x)
    (u : Fin d → Finset (Fin 2) → EndRing) (T : Finset (Fin 2)) :
    E.rootValues e d' (tupleMap _ Φ u) T = rootMap PUnit E.modulus v * E.rootValues e d u T := by
  have h : (fun i => endValue (tupleMap _ Φ u i T)) = Φ fun j => endValue (u j T) := by
    funext i
    rw [tupleMap_apply, Finset.sum_apply, map_sum, apply_eq_sum_single]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, map_smul, smul_eq_mul]
  rw [rootValues_apply, rootValues_apply, h, hΦ, map_mul, mul_left_comm]

variable {e : Finset (Fin 2) → AdjoinRoot E.modulus} (he : ∀ T, e T = 1 ∨ e T = -1)

include he in
/-- The values are homogeneous. -/
lemma rootValues_isHomogeneousMap {κ : ℤ} {d : ℕ}
    (hdeg : ∀ T : Finset (Fin 2), E.modelDegree T = T.card * (1 - (n : ℤ)) + κ) :
    GradedFreeModule.IsHomogeneousMap (M := (copies ρ n κ d).toGradedFreeModule)
      (N := E.model.toGradedFreeModule) (E.rootValues e d) 0 0 := by
  classical
  refine isHomogeneousMap_of_pi _ fun j => E.isHomogeneousMap_of_single false _ fun S T => ?_
  have hval : E.rootValues e d (Pi.single j (Pi.single S 1)) T =
      if T = S then e T * AdjoinRoot.root E.modulus ^ (j : ℕ) else 0 := by
    rw [rootValues_apply]
    have hc : (fun i => endValue ((Pi.single j (Pi.single S 1) :
        Fin d → Finset (Fin 2) → EndRing) i T)) =
        if T = S then (Pi.single j 1 : Fin d → MvPolynomial (Fin 4) ℚ) else 0 := by
      funext i
      by_cases hi : i = j <;> by_cases hT : T = S <;> simp [hi, hT]
    rw [hc]
    split_ifs
    · rw [Divisor.ofCoeffs_single, map_pow, rootMap, aeval_X]
    · rw [map_zero, map_zero, mul_zero]
  show E.rootValues e d (Pi.single j (Pi.single S 1)) T = 0 ∨ (_ ∧
    HasRootDegree E.monic (E.rootValues e d (Pi.single j (Pi.single S 1)) T) _)
  rw [hval]
  split_ifs with hT
  swap
  · exact Or.inl rfl
  subst hT
  have hd := HasRootDegree.root_pow (hM := E.monic) E.modulus_degree (j : ℕ)
  refine Or.inr ⟨rfl, ?_⟩
  rcases he T with h' | h' <;> rw [h', hdeg, copiesDegree]
  · rw [one_mul]
    exact hd.congr (by ring)
  · rw [neg_one_mul]
    exact hd.neg.congr (by ring)

include he in
/-- As many copies as the degree of the polynomial fill the model. -/
lemma rootValues_bijective {d : ℕ} (hd : E.modulus.natDegree = d) :
    Function.Bijective (E.rootValues e d) := by
  have hee : ∀ T, e T * e T = 1 := fun T => by rcases he T with h | h <;> simp [h]
  have hroot : ∀ x : OneMarkRing (Fin 4),
      rootMap PUnit E.modulus x = AdjoinRoot.mk E.modulus (toUnivariate x) := fun x => by
    rw [← rootMap_symm (ι := PUnit)]
    exact congrArg _ ((toUnivariate).symm_apply_apply x).symm
  have hlt : ∀ x : Fin d → MvPolynomial (Fin 4) ℚ,
      (toUnivariate (Divisor.ofCoeffs (Fin 4) d x)).degree < E.modulus.degree := fun x => by
    rw [Polynomial.degree_eq_natDegree E.monic.ne_zero, hd]
    exact Divisor.degree_ofCoeffs_lt x
  refine Function.bijective_iff_has_inverse.2 ⟨fun y j T => endValue.symm
    ((AdjoinRoot.modByMonicHom E.monic (e T * y T)).coeff j), fun u => ?_, fun y => ?_⟩
  · funext j T
    dsimp only
    rw [rootValues_apply, ← mul_assoc, hee, one_mul, hroot, AdjoinRoot.modByMonicHom_mk,
      (Polynomial.modByMonic_eq_self_iff E.monic).2 (hlt _), ← Divisor.coeffs_apply,
      Divisor.coeffs_ofCoeffs, AlgEquiv.symm_apply_apply]
  · funext T
    set p := AdjoinRoot.modByMonicHom E.monic (e T * y T)
    have hp : p.degree < d := by
      have := Polynomial.degree_modByMonic_lt (Classical.choose
        (AdjoinRoot.mk_surjective (e T * y T))) E.monic
      rw [← hd, ← Polynomial.degree_eq_natDegree E.monic.ne_zero]
      simp only [p]
      conv_lhs => rw [← Classical.choose_spec (AdjoinRoot.mk_surjective (e T * y T))]
      rwa [AdjoinRoot.modByMonicHom_mk]
    have hx : (fun j : Fin d => endValue (endValue.symm (p.coeff j))) =
        Divisor.coeffs (Fin 4) d (toUnivariate.symm p) := by
      funext j
      rw [AlgEquiv.apply_symm_apply, Divisor.coeffs_apply, AlgEquiv.apply_symm_apply]
    rw [rootValues_apply, hx, Divisor.ofCoeffs_coeffs (by rwa [AlgEquiv.apply_symm_apply]), hroot,
      AlgEquiv.apply_symm_apply]
    simp only [p]
    rw [AdjoinRoot.mk_leftInverse E.monic (e T * y T), ← mul_assoc, hee, one_mul]

include he in
/-- A map with these values is an isomorphism up to homotopy. -/
lemma isIso_map_degreeZeroPart {κ : ℤ} {d : ℕ} (hd : E.modulus.natDegree = d)
    (hdeg : ∀ T : Finset (Fin 2), E.modelDegree T = T.card * (1 - (n : ℤ)) + κ)
    {g : (copies ρ n κ d).Carrier →ₗ[MvPolynomial (Fin 4) ℚ] (state ρ n s).Carrier}
    (hg : (state ρ n s).differential ∘ₗ g = g ∘ₗ (copies ρ n κ d).differential)
    (hval : E.hom.1 ∘ₗ g = E.rootValues e d) :
    IsIso ((CategoryTheory.Quotient.functor (homotopic n (boundaryPotential n (inward ρ)))).map
      (degreeZeroPart g hg)) := by
  let F := CategoryTheory.Quotient.functor (homotopic n (boundaryPotential n (inward ρ)))
  have hcomp : (degreeZeroPart g hg ≫ E.hom).1 = E.rootValues e d := by
    rw [degreeZeroPart_comp, hval]
    exact (E.rootValues_isHomogeneousMap he hdeg).shiftPart_eq
  have : IsIso (F.map E.hom) := isIso_map_of_isHomotopyEquiv E.isHomotopyEquiv_hom
  have h : IsHomotopyEquiv (degreeZeroPart g hg ≫ E.hom) :=
    isHomotopyEquiv_of_bijective _ (hcomp.symm ▸ E.rootValues_bijective he hd)
  have h' : IsIso (F.map (degreeZeroPart g hg) ≫ F.map E.hom) := by
    rw [← F.map_comp]
    exact isIso_map_of_isHomotopyEquiv h
  exact IsIso.of_isIso_comp_right _ (F.map E.hom)

end Elimination

end AntiparallelBigon

end Canon.LinkHomology.KhovanovRozansky
