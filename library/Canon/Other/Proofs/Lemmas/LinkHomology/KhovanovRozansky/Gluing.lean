import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.KoszulFactorization
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.MatrixFactorization.Homotopy
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Gluing factorizations along shared variables

Two factorizations, over the polynomials in the variables `σ₁` and `σ₂`, are glued by
substituting for their variables quantities of degree `2` in a ring of polynomials in internal
variables `ι` and external ones `σ` and tensoring over that ring. When the two potentials add up
to a polynomial in the external variables, the result is a factorization over these. Gluing is
functorial in both arguments and respects homotopy, so a homotopy equivalence inside a disc gives
one of the whole diagram.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule

/-- The free module on `K` over the polynomials in internal and external variables, as a graded
module over the external ones: a monomial `e` adds `2 e` to the degree of a member of `K`. -/
def extendedModule (ι σ : Type) {K : Type} (parity : K → ZMod 2) (degree : K → ℤ) :
    GradedFreeModule σ where
  Carrier := K →₀ MvPolynomial ι (MvPolynomial σ ℚ)
  Index := Σ _ : K, ι →₀ ℕ
  basis := Finsupp.basis fun _ => basisMonomials ι (MvPolynomial σ ℚ)
  parity x := parity x.1
  degree x := degree x.1 + 2 * x.2.degree

/-- A map of extended modules that is linear over all variables is homogeneous if its entries
are. -/
lemma isHomogeneousMap_extendedModule {ι σ K K' : Type} {par : K → ZMod 2} {deg : K → ℤ}
    {par' : K' → ZMod 2} {deg' : K' → ℤ} {k : ℤ} {p : ZMod 2}
    (f : (K →₀ MvPolynomial ι (MvPolynomial σ ℚ)) →ₗ[MvPolynomial ι (MvPolynomial σ ℚ)]
      (K' →₀ MvPolynomial ι (MvPolynomial σ ℚ)))
    (hp : ∀ i j, f (Finsupp.single i 1) j ≠ 0 → par' j = par i + p)
    (hd : ∀ i j, HasTotalDegree (f (Finsupp.single i 1) j) (deg i + k - deg' j)) :
    IsHomogeneousMap (M := extendedModule ι σ par deg) (N := extendedModule ι σ par' deg')
      (f.restrictScalars (MvPolynomial σ ℚ)) k p := by
  classical
  rintro ⟨i, a⟩ ⟨j, c⟩ e h
  change ((Finsupp.basis fun _ => basisMonomials ι (MvPolynomial σ ℚ)).repr
    (f ((Finsupp.basis fun _ => basisMonomials ι (MvPolynomial σ ℚ)) ⟨i, a⟩)) ⟨j, c⟩).coeff e ≠ 0
    at h
  rw [Finsupp.basis_repr, Finsupp.coe_basis] at h
  dsimp only at h
  rw [coe_basisMonomials] at h
  have hs : (Finsupp.single i (monomial a (1 : MvPolynomial σ ℚ)) :
      K →₀ MvPolynomial ι (MvPolynomial σ ℚ)) = monomial a (1 : MvPolynomial σ ℚ) •
        Finsupp.single i (1 : MvPolynomial ι (MvPolynomial σ ℚ)) := by
    rw [Finsupp.smul_single', mul_one]
  rw [hs, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
  change ((monomial a 1 * f (Finsupp.single i 1) j).coeff c).coeff e ≠ 0 at h
  rw [coeff_monomial_mul'] at h
  split at h
  · next hac =>
    rw [one_mul] at h
    refine ⟨hp i j fun h0 => h (by rw [h0, coeff_zero, coeff_zero]), ?_⟩
    have h' := hd i j _ _ h
    have hc : c.degree = (c - a).degree + a.degree := by
      rw [← map_add, tsub_add_cancel_of_le hac]
    change 2 * (e.degree : ℤ) + (deg' j + 2 * (c.degree : ℤ)) =
      deg i + 2 * (a.degree : ℤ) + k
    rw [hc, Nat.cast_add]
    omega
  · exact absurd (coeff_zero e) h

/-- A homogeneous map with its degree and parity written in another way. -/
lemma GradedFreeModule.IsHomogeneousMap.congr' {σ : Type} {M N : GradedFreeModule σ}
    {f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier} {k l : ℤ} {p q : ZMod 2}
    (hf : IsHomogeneousMap f k p) (hk : k = l) (hp : p = q) : IsHomogeneousMap f l q :=
  hk ▸ hp ▸ hf

namespace MatrixFactorization

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ}

/-- The sign of the parity on each basis vector. -/
def parityTwist (M : MatrixFactorization n w) : M.Carrier →ₗ[MvPolynomial σ ℚ] M.Carrier :=
  M.basis.constr ℕ fun i => (-1 : MvPolynomial σ ℚ) ^ (M.parity i).val • M.basis i

lemma parityTwist_basis (M : MatrixFactorization n w) (i : M.Index) :
    M.parityTwist (M.basis i) = (-1 : MvPolynomial σ ℚ) ^ (M.parity i).val • M.basis i :=
  M.basis.constr_basis ℕ _ i

lemma repr_parityTwist (M : MatrixFactorization n w) (v : M.Carrier) (i : M.Index) :
    M.basis.repr (M.parityTwist v) i = (-1) ^ (M.parity i).val * M.basis.repr v i := by
  classical
  have h : (Finsupp.lapply i ∘ₗ M.basis.repr.toLinearMap ∘ₗ M.parityTwist) =
      ((-1 : MvPolynomial σ ℚ) ^ (M.parity i).val) •
        (Finsupp.lapply i ∘ₗ M.basis.repr.toLinearMap) := by
    refine M.basis.ext fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp [parityTwist_basis]
    · simp [parityTwist_basis, hj]
  exact LinearMap.congr_fun h v

lemma parityTwist_parityTwist (M : MatrixFactorization n w) :
    M.parityTwist ∘ₗ M.parityTwist = LinearMap.id := by
  refine LinearMap.ext fun v => M.basis.repr.injective (Finsupp.ext fun i => ?_)
  rw [LinearMap.comp_apply, repr_parityTwist, repr_parityTwist, ← mul_assoc, ← mul_pow]
  simp

/-- An even map commutes and an odd map anticommutes with the sign of the parity. -/
lemma parityTwist_comp {M N : MatrixFactorization n w}
    {f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier} {k : ℤ} {p : ZMod 2}
    (hf : IsHomogeneousMap f k p) :
    N.parityTwist ∘ₗ f = (-1 : MvPolynomial σ ℚ) ^ p.val • (f ∘ₗ M.parityTwist) := by
  refine M.basis.ext fun i => N.basis.repr.injective (Finsupp.ext fun j => ?_)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, parityTwist_basis, map_smul,
    Finsupp.smul_apply, smul_eq_mul, repr_parityTwist]
  by_cases h : N.basis.repr (f (M.basis i)) j = 0
  · simp [h]
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 h
  rw [← mul_assoc, ← pow_add, (hf i j m hm).1]
  congr 1
  rw [neg_one_pow_eq_pow_mod_two, ZMod.val_add]
  rw [neg_one_pow_eq_pow_mod_two ((p.val) + _), add_comm p.val, Nat.mod_mod]

lemma isHomogeneousMap_parityTwist (M : MatrixFactorization n w) :
    IsHomogeneousMap (M := M.toGradedFreeModule) (N := M.toGradedFreeModule) M.parityTwist 0 0 :=
  fun i j m h => isHomogeneousMap_id (M := M.toGradedFreeModule) i j m fun h0 => h <| by
    rw [parityTwist_basis, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rcases neg_one_pow_eq_or (MvPolynomial σ ℚ) (M.parity i).val with hs | hs
    · rw [hs, one_mul]; exact h0
    · rw [hs, neg_one_mul]; exact ((lcoeff ℚ m).map_neg _).trans (neg_eq_zero.2 h0)

end MatrixFactorization

namespace Gluing

open MatrixFactorization

/-- The product of two coordinate vectors. -/
def tensorVec (S : Type) [CommRing S] (I J : Type) :
    (I →₀ S) →ₗ[S] (J →₀ S) →ₗ[S] (I × J →₀ S) :=
  Finsupp.linearCombination S fun i =>
    Finsupp.linearCombination S fun j => Finsupp.single (i, j) 1

lemma tensorVec_single (S : Type) [CommRing S] {I J : Type} (i : I) (j : J) (a b : S) :
    tensorVec S I J (Finsupp.single i a) (Finsupp.single j b) = Finsupp.single (i, j) (a * b) := by
  simp [tensorVec]

lemma tensorVec_apply (S : Type) [CommRing S] {I J : Type} (u : I →₀ S) (v : J →₀ S)
    (i : I) (j : J) : tensorVec S I J u v (i, j) = u i * v j := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp [hu, hu', add_mul]
  | single i' a =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v v' hv hv' => simp [hv, hv', mul_add]
    | single j' b =>
      rw [tensorVec_single, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
      by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [hi, hj, Prod.ext_iff]

section Coordinates

variable {τ ι σ : Type} (f : τ → MvPolynomial ι (MvPolynomial σ ℚ))

/-- The substitution of `f` as a ring map. -/
def subst : MvPolynomial τ ℚ →+* MvPolynomial ι (MvPolynomial σ ℚ) := (aeval f).toRingHom

/-- The coordinates of a vector after the substitution. -/
def coordinates (M : GradedFreeModule τ) :
    M.Carrier →ₛₗ[subst f] (M.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) where
  toFun v := (M.basis.repr v).mapRange (subst f) (map_zero _)
  map_add' u v := by
    rw [map_add, Finsupp.mapRange_add (map_add _)]
  map_smul' c v := by
    refine Finsupp.ext fun i => ?_
    simp [map_mul]

lemma coordinates_apply (M : GradedFreeModule τ) (v : M.Carrier) (i : M.Index) :
    coordinates f M v i = subst f (M.basis.repr v i) := rfl

lemma coordinates_basis (M : GradedFreeModule τ) (i : M.Index) :
    coordinates f M (M.basis i) = Finsupp.single i 1 := by
  show (M.basis.repr (M.basis i)).mapRange (subst f) (map_zero _) = _
  rw [Module.Basis.repr_self, Finsupp.mapRange_single, map_one]

end Coordinates

variable {σ₁ σ₂ ι σ : Type} (f₁ : σ₁ → MvPolynomial ι (MvPolynomial σ ℚ))
  (f₂ : σ₂ → MvPolynomial ι (MvPolynomial σ ℚ))

/-- The tensor product of two maps after the substitutions. -/
def tensorMap {M N : GradedFreeModule σ₁} {M' N' : GradedFreeModule σ₂}
    (F : M.Carrier →ₗ[MvPolynomial σ₁ ℚ] N.Carrier)
    (G : M'.Carrier →ₗ[MvPolynomial σ₂ ℚ] N'.Carrier) :
    (M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) →ₗ[MvPolynomial ι (MvPolynomial σ ℚ)]
      (N.Index × N'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) :=
  Finsupp.linearCombination _ fun x => tensorVec _ _ _ (coordinates f₁ N (F (M.basis x.1)))
    (coordinates f₂ N' (G (M'.basis x.2)))

variable {M N P : GradedFreeModule σ₁} {M' N' P' : GradedFreeModule σ₂}

lemma tensorMap_single (F : M.Carrier →ₗ[MvPolynomial σ₁ ℚ] N.Carrier)
    (G : M'.Carrier →ₗ[MvPolynomial σ₂ ℚ] N'.Carrier) (i : M.Index) (j : M'.Index) :
    tensorMap f₁ f₂ F G (Finsupp.single (i, j) 1) =
      tensorVec _ _ _ (coordinates f₁ N (F (M.basis i))) (coordinates f₂ N' (G (M'.basis j))) := by
  simp [tensorMap]

lemma tensorMap_tensorVec (F : M.Carrier →ₗ[MvPolynomial σ₁ ℚ] N.Carrier)
    (G : M'.Carrier →ₗ[MvPolynomial σ₂ ℚ] N'.Carrier) (v : M.Carrier) (v' : M'.Carrier) :
    tensorMap f₁ f₂ F G (tensorVec _ _ _ (coordinates f₁ M v) (coordinates f₂ M' v')) =
      tensorVec _ _ _ (coordinates f₁ N (F v)) (coordinates f₂ N' (G v')) := by
  have h₂ : ∀ i, tensorMap f₁ f₂ F G (tensorVec _ _ _ (coordinates f₁ M (M.basis i))
      (coordinates f₂ M' v')) =
      tensorVec _ _ _ (coordinates f₁ N (F (M.basis i))) (coordinates f₂ N' (G v')) := by
    intro i
    have h : (tensorMap f₁ f₂ F G ∘ₗ tensorVec _ _ _ (coordinates f₁ M (M.basis i))).comp
          (coordinates f₂ M') =
        (tensorVec _ _ _ (coordinates f₁ N (F (M.basis i)))).comp
          ((coordinates f₂ N').comp G) :=
      M'.basis.ext fun j => by
        simp [coordinates_basis, tensorVec_single, tensorMap_single]
    exact LinearMap.congr_fun h v'
  have h : (tensorMap f₁ f₂ F G ∘ₗ (tensorVec _ _ _).flip (coordinates f₂ M' v')).comp
        (coordinates f₁ M) =
      ((tensorVec _ _ _).flip (coordinates f₂ N' (G v'))).comp ((coordinates f₁ N).comp F) :=
    M.basis.ext fun i => by simpa using h₂ i
  exact LinearMap.congr_fun h v

lemma tensorMap_comp (F : M.Carrier →ₗ[MvPolynomial σ₁ ℚ] N.Carrier)
    (F' : N.Carrier →ₗ[MvPolynomial σ₁ ℚ] P.Carrier)
    (G : M'.Carrier →ₗ[MvPolynomial σ₂ ℚ] N'.Carrier)
    (G' : N'.Carrier →ₗ[MvPolynomial σ₂ ℚ] P'.Carrier) :
    tensorMap f₁ f₂ F' G' ∘ₗ tensorMap f₁ f₂ F G = tensorMap f₁ f₂ (F' ∘ₗ F) (G' ∘ₗ G) := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  obtain ⟨i, j⟩ := x
  simp [tensorMap_single, tensorMap_tensorVec]

lemma tensorMap_id :
    tensorMap f₁ f₂ (LinearMap.id : M.Carrier →ₗ[_] M.Carrier)
      (LinearMap.id : M'.Carrier →ₗ[_] M'.Carrier) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  obtain ⟨i, j⟩ := x
  simp [tensorMap_single, coordinates_basis, tensorVec_single]

lemma tensorMap_add_left (F F' : M.Carrier →ₗ[MvPolynomial σ₁ ℚ] N.Carrier)
    (G : M'.Carrier →ₗ[MvPolynomial σ₂ ℚ] N'.Carrier) :
    tensorMap f₁ f₂ (F + F') G = tensorMap f₁ f₂ F G + tensorMap f₁ f₂ F' G := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  obtain ⟨i, j⟩ := x
  simp [tensorMap_single]

lemma tensorMap_add_right (F : M.Carrier →ₗ[MvPolynomial σ₁ ℚ] N.Carrier)
    (G G' : M'.Carrier →ₗ[MvPolynomial σ₂ ℚ] N'.Carrier) :
    tensorMap f₁ f₂ F (G + G') = tensorMap f₁ f₂ F G + tensorMap f₁ f₂ F G' := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  obtain ⟨i, j⟩ := x
  simp [tensorMap_single]

lemma tensorMap_smul_left (c : MvPolynomial σ₁ ℚ)
    (F : M.Carrier →ₗ[MvPolynomial σ₁ ℚ] N.Carrier)
    (G : M'.Carrier →ₗ[MvPolynomial σ₂ ℚ] N'.Carrier) :
    tensorMap f₁ f₂ (c • F) G = subst f₁ c • tensorMap f₁ f₂ F G := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  obtain ⟨i, j⟩ := x
  simp [tensorMap_single]

lemma tensorMap_smul_right (F : M.Carrier →ₗ[MvPolynomial σ₁ ℚ] N.Carrier)
    (c : MvPolynomial σ₂ ℚ) (G : M'.Carrier →ₗ[MvPolynomial σ₂ ℚ] N'.Carrier) :
    tensorMap f₁ f₂ F (c • G) = subst f₂ c • tensorMap f₁ f₂ F G := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  obtain ⟨i, j⟩ := x
  simp [tensorMap_single]

/-- A tensor product of homogeneous maps is homogeneous, the degrees and parities adding up. -/
lemma isHomogeneousMap_tensorMap (h₁ : ∀ i, HasTotalDegree (f₁ i) 2)
    (h₂ : ∀ i, HasTotalDegree (f₂ i) 2)
    {F : M.Carrier →ₗ[MvPolynomial σ₁ ℚ] N.Carrier}
    {G : M'.Carrier →ₗ[MvPolynomial σ₂ ℚ] N'.Carrier} {k k' : ℤ} {p p' : ZMod 2}
    (hF : IsHomogeneousMap F k p) (hG : IsHomogeneousMap G k' p') :
    IsHomogeneousMap
      (M := extendedModule ι σ (fun x : M.Index × M'.Index => M.parity x.1 + M'.parity x.2)
        fun x => M.degree x.1 + M'.degree x.2)
      (N := extendedModule ι σ (fun x : N.Index × N'.Index => N.parity x.1 + N'.parity x.2)
        fun x => N.degree x.1 + N'.degree x.2)
      ((tensorMap f₁ f₂ F G).restrictScalars (MvPolynomial σ ℚ)) (k + k') (p + p') := by
  refine isHomogeneousMap_extendedModule _ (fun x y h => ?_) fun x y => ?_
  · obtain ⟨i, j⟩ := x
    obtain ⟨i', j'⟩ := y
    rw [tensorMap_single, tensorVec_apply, coordinates_apply, coordinates_apply] at h
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1
      fun (h0 : N.basis.repr (F (M.basis i)) i' = 0) =>
        left_ne_zero_of_mul h (by rw [h0, map_zero])
    obtain ⟨m', hm'⟩ := MvPolynomial.ne_zero_iff.1
      fun (h0 : N'.basis.repr (G (M'.basis j)) j' = 0) =>
        right_ne_zero_of_mul h (by rw [h0, map_zero])
    show N.parity i' + N'.parity j' = M.parity i + M'.parity j + (p + p')
    rw [(hF i i' m hm).1, (hG j j' m' hm').1]
    ring
  · obtain ⟨i, j⟩ := x
    obtain ⟨i', j'⟩ := y
    rw [tensorMap_single, tensorVec_apply, coordinates_apply, coordinates_apply]
    have e₁ : HasDegree (N.basis.repr (F (M.basis i)) i') (M.degree i + k - N.degree i') :=
      fun m hm => eq_sub_of_add_eq (hF i i' m hm).2
    have e₂ : HasDegree (N'.basis.repr (G (M'.basis j)) j') (M'.degree j + k' - N'.degree j') :=
      fun m hm => eq_sub_of_add_eq (hG j j' m hm).2
    exact ((hasTotalDegree_aeval e₁ h₁).mul (hasTotalDegree_aeval e₂ h₂)).congr (by
      show _ = M.degree i + M'.degree j + (k + k') - (N.degree i' + N'.degree j')
      ring)

end Gluing

namespace Gluing

open MatrixFactorization

variable {n : ℕ} {σ₁ σ₂ ι σ : Type}

/-- How two factorizations are glued: the quantities of degree `2` substituted for their
variables, which turn the two potentials into summands of a polynomial in the external
variables. -/
structure Data (n : ℕ) (ι : Type) {σ₁ σ₂ σ : Type} (w₁ : MvPolynomial σ₁ ℚ)
    (w₂ : MvPolynomial σ₂ ℚ) (w : MvPolynomial σ ℚ) where
  /-- The substitution for the variables of the first factor. -/
  left : σ₁ → MvPolynomial ι (MvPolynomial σ ℚ)
  /-- The substitution for the variables of the second factor. -/
  right : σ₂ → MvPolynomial ι (MvPolynomial σ ℚ)
  left_degree : ∀ i, HasTotalDegree (left i) 2
  right_degree : ∀ i, HasTotalDegree (right i) 2
  subst_add : subst left w₁ + subst right w₂ = C w

variable {w₁ : MvPolynomial σ₁ ℚ} {w₂ : MvPolynomial σ₂ ℚ} {w : MvPolynomial σ ℚ}
  (Φ : Data n ι w₁ w₂ w)

/-- The differential `d ⊗ ε + 1 ⊗ d` of glued factorizations, `ε` the sign of the parity. -/
def glueDifferential (M : MatrixFactorization n w₁) (M' : MatrixFactorization n w₂) :
    (M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) →ₗ[MvPolynomial ι (MvPolynomial σ ℚ)]
      (M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) :=
  tensorMap Φ.left Φ.right M.differential M'.parityTwist +
    tensorMap Φ.left Φ.right (LinearMap.id : M.Carrier →ₗ[_] M.Carrier) M'.differential

lemma differential_comp_self {τ : Type} {u : MvPolynomial τ ℚ} (M : MatrixFactorization n u) :
    M.differential ∘ₗ M.differential = u • (LinearMap.id : M.Carrier →ₗ[_] M.Carrier) :=
  LinearMap.ext fun v => M.differential_sq v

lemma parityTwist_anticomm {τ : Type} {u : MvPolynomial τ ℚ} {M N : MatrixFactorization n u}
    {f : M.Carrier →ₗ[MvPolynomial τ ℚ] N.Carrier} {k : ℤ} (hf : IsHomogeneousMap f k 1) :
    N.parityTwist ∘ₗ f + f ∘ₗ M.parityTwist = 0 := by
  rw [parityTwist_comp hf, ZMod.val_one, pow_one, neg_one_smul, neg_add_cancel]

lemma glueDifferential_comp_self (M : MatrixFactorization n w₁) (M' : MatrixFactorization n w₂) :
    glueDifferential Φ M M' ∘ₗ glueDifferential Φ M M' =
      (C w : MvPolynomial ι (MvPolynomial σ ℚ)) • LinearMap.id := by
  have h := parityTwist_anticomm (M := M') (N := M') M'.differential_isHomogeneous
  rw [glueDifferential, LinearMap.comp_add, LinearMap.add_comp, LinearMap.add_comp,
    tensorMap_comp, tensorMap_comp, tensorMap_comp, tensorMap_comp, LinearMap.comp_id,
    LinearMap.id_comp, LinearMap.id_comp, parityTwist_parityTwist, differential_comp_self,
    differential_comp_self, tensorMap_smul_left, tensorMap_smul_right, tensorMap_id,
    ← Φ.subst_add, add_smul]
  have hmid : tensorMap Φ.left Φ.right M.differential (M'.differential ∘ₗ M'.parityTwist) +
      tensorMap Φ.left Φ.right M.differential (M'.parityTwist ∘ₗ M'.differential) = 0 := by
    rw [← tensorMap_add_right, add_comm, h]
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    obtain ⟨i, j⟩ := x
    simp [tensorMap_single]
  rw [add_assoc, ← add_assoc (tensorMap Φ.left Φ.right M.differential _)
    (tensorMap Φ.left Φ.right M.differential _), hmid, zero_add]

lemma glueDifferential_isHomogeneousMap (M : MatrixFactorization n w₁)
    (M' : MatrixFactorization n w₂) :
    IsHomogeneousMap
      (M := extendedModule ι σ (fun x : M.Index × M'.Index => M.parity x.1 + M'.parity x.2)
        fun x => M.degree x.1 + M'.degree x.2)
      (N := extendedModule ι σ (fun x : M.Index × M'.Index => M.parity x.1 + M'.parity x.2)
        fun x => M.degree x.1 + M'.degree x.2)
      ((glueDifferential Φ M M').restrictScalars (MvPolynomial σ ℚ)) (n + 1) 1 := by
  have h₁ := isHomogeneousMap_tensorMap Φ.left Φ.right Φ.left_degree Φ.right_degree
    (M := M.toGradedFreeModule) (M' := M'.toGradedFreeModule)
    M.differential_isHomogeneous M'.isHomogeneousMap_parityTwist
  have h₂ := isHomogeneousMap_tensorMap Φ.left Φ.right Φ.left_degree Φ.right_degree
    (M := M.toGradedFreeModule) (M' := M'.toGradedFreeModule)
    (isHomogeneousMap_id (M := M.toGradedFreeModule)) M'.differential_isHomogeneous
  have h := (h₁.congr' (add_zero _) (add_zero _)).add (h₂.congr' (zero_add _) (zero_add _))
  intro x y m hm
  refine h x y m ?_
  convert hm using 4
  rfl

/-- Two factorizations glued. -/
def glue (M : MatrixFactorization n w₁) (M' : MatrixFactorization n w₂) :
    MatrixFactorization n w where
  toGradedFreeModule := extendedModule ι σ (fun x : M.Index × M'.Index =>
    M.parity x.1 + M'.parity x.2) fun x => M.degree x.1 + M'.degree x.2
  differential := LinearMap.restrictScalars
    (M := M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ))
    (M₂ := M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) (MvPolynomial σ ℚ)
    (glueDifferential Φ M M')
  differential_sq v := by
    refine (LinearMap.congr_fun (glueDifferential_comp_self Φ M M') v).trans ?_
    exact Finsupp.ext fun x => (smul_eq_C_mul _ w).symm
  differential_isHomogeneous := glueDifferential_isHomogeneousMap Φ M M'

/-- The underlying map of glued maps. -/
def glueLinear {M N : MatrixFactorization n w₁} {M' N' : MatrixFactorization n w₂}
    (F : M.Carrier →ₗ[MvPolynomial σ₁ ℚ] N.Carrier)
    (G : M'.Carrier →ₗ[MvPolynomial σ₂ ℚ] N'.Carrier) :
    (glue Φ M M').Carrier →ₗ[MvPolynomial σ ℚ] (glue Φ N N').Carrier :=
  LinearMap.restrictScalars
    (M := M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ))
    (M₂ := N.Index × N'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) (MvPolynomial σ ℚ)
    (tensorMap Φ.left Φ.right F G)

lemma isHomogeneousMap_glueLinear {M N : MatrixFactorization n w₁}
    {M' N' : MatrixFactorization n w₂} {F : M.Carrier →ₗ[MvPolynomial σ₁ ℚ] N.Carrier}
    {G : M'.Carrier →ₗ[MvPolynomial σ₂ ℚ] N'.Carrier} {k k' : ℤ} {p p' : ZMod 2}
    (hF : IsHomogeneousMap F k p) (hG : IsHomogeneousMap G k' p') :
    IsHomogeneousMap (glueLinear Φ F G) (k + k') (p + p') :=
  isHomogeneousMap_tensorMap Φ.left Φ.right Φ.left_degree Φ.right_degree hF hG

/-- Two maps glued. -/
def glueHom {M N : MatrixFactorization n w₁} {M' N' : MatrixFactorization n w₂} (f : M ⟶ N)
    (g : M' ⟶ N') : glue Φ M M' ⟶ glue Φ N N' :=
  ⟨glueLinear Φ f.1 g.1, by simpa using isHomogeneousMap_glueLinear Φ f.2.1 g.2.1, by
    have ht := parityTwist_comp g.2.1
    simp only [ZMod.val_zero, pow_zero, one_smul] at ht
    have h : glueDifferential Φ N N' ∘ₗ tensorMap Φ.left Φ.right f.1 g.1 =
        tensorMap Φ.left Φ.right f.1 g.1 ∘ₗ glueDifferential Φ M M' := by
      rw [glueDifferential, glueDifferential, LinearMap.add_comp, LinearMap.comp_add,
        tensorMap_comp, tensorMap_comp, tensorMap_comp, tensorMap_comp, f.2.2, ht, g.2.2,
        LinearMap.id_comp, LinearMap.comp_id]
    exact LinearMap.ext fun v => LinearMap.congr_fun h v⟩

/-- A homotopy of the first map gives one of the glued maps. -/
lemma isNullHomotopic_glueHom_left {M N : MatrixFactorization n w₁}
    {M' N' : MatrixFactorization n w₂} {f : M ⟶ N} (hf : IsNullHomotopic f) (g : M' ⟶ N') :
    IsNullHomotopic (glueHom Φ f g) := by
  obtain ⟨h, hh, he⟩ := hf
  refine ⟨glueLinear Φ h (g.1 ∘ₗ M'.parityTwist),
    (isHomogeneousMap_glueLinear Φ hh ((M'.isHomogeneousMap_parityTwist).comp g.2.1)).congr'
      (by ring) (by ring), ?_⟩
  have ht := parityTwist_comp g.2.1
  simp only [ZMod.val_zero, pow_zero, one_smul] at ht
  have hd := parityTwist_anticomm (M := M') (N := M') M'.differential_isHomogeneous
  have key : tensorMap Φ.left Φ.right f.1 g.1 =
      glueDifferential Φ N N' ∘ₗ tensorMap Φ.left Φ.right h (g.1 ∘ₗ M'.parityTwist) +
        tensorMap Φ.left Φ.right h (g.1 ∘ₗ M'.parityTwist) ∘ₗ glueDifferential Φ M M' := by
    rw [glueDifferential, glueDifferential, LinearMap.add_comp, LinearMap.comp_add,
      tensorMap_comp, tensorMap_comp, tensorMap_comp, tensorMap_comp]
    have a₁ : N'.parityTwist ∘ₗ g.1 ∘ₗ M'.parityTwist = g.1 := by
      rw [← LinearMap.comp_assoc, ht, LinearMap.comp_assoc, parityTwist_parityTwist,
        LinearMap.comp_id]
    have a₂ : (g.1 ∘ₗ M'.parityTwist) ∘ₗ M'.parityTwist = g.1 := by
      rw [LinearMap.comp_assoc, parityTwist_parityTwist, LinearMap.comp_id]
    have a₃ : N'.differential ∘ₗ g.1 ∘ₗ M'.parityTwist +
        (g.1 ∘ₗ M'.parityTwist) ∘ₗ M'.differential = 0 := by
      rw [← LinearMap.comp_assoc, g.2.2, LinearMap.comp_assoc, LinearMap.comp_assoc,
        ← LinearMap.comp_add, add_comm, hd, LinearMap.comp_zero]
    rw [a₁, a₂, LinearMap.id_comp, LinearMap.comp_id, add_add_add_comm, ← tensorMap_add_left,
      ← he, ← tensorMap_add_right, a₃]
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    obtain ⟨i, j⟩ := x
    simp [tensorMap_single]
  exact LinearMap.ext fun v => LinearMap.congr_fun key v

/-- A homotopy of the second map gives one of the glued maps. -/
lemma isNullHomotopic_glueHom_right {M N : MatrixFactorization n w₁}
    {M' N' : MatrixFactorization n w₂} (f : M ⟶ N) {g : M' ⟶ N'} (hg : IsNullHomotopic g) :
    IsNullHomotopic (glueHom Φ f g) := by
  obtain ⟨h, hh, he⟩ := hg
  refine ⟨glueLinear Φ f.1 h,
    (isHomogeneousMap_glueLinear Φ f.2.1 hh).congr' (by ring) (by ring), ?_⟩
  have hd := parityTwist_anticomm (M := M') (N := N') hh
  have key : tensorMap Φ.left Φ.right f.1 g.1 =
      glueDifferential Φ N N' ∘ₗ tensorMap Φ.left Φ.right f.1 h +
        tensorMap Φ.left Φ.right f.1 h ∘ₗ glueDifferential Φ M M' := by
    rw [glueDifferential, glueDifferential, LinearMap.add_comp, LinearMap.comp_add,
      tensorMap_comp, tensorMap_comp, tensorMap_comp, tensorMap_comp, f.2.2,
      LinearMap.id_comp, LinearMap.comp_id, add_add_add_comm, ← tensorMap_add_right, hd,
      ← tensorMap_add_right, ← he]
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    obtain ⟨i, j⟩ := x
    simp [tensorMap_single]
  exact LinearMap.ext fun v => LinearMap.congr_fun key v

lemma glueHom_id (M : MatrixFactorization n w₁) (M' : MatrixFactorization n w₂) :
    glueHom Φ (𝟙 M) (𝟙 M') = 𝟙 (glue Φ M M') :=
  MatrixFactorization.hom_ext (LinearMap.ext fun v =>
    LinearMap.congr_fun (tensorMap_id Φ.left Φ.right (M := M.toGradedFreeModule)
      (M' := M'.toGradedFreeModule)) v)

lemma glueHom_comp {M N P : MatrixFactorization n w₁} {M' N' P' : MatrixFactorization n w₂}
    (f : M ⟶ N) (f' : N ⟶ P) (g : M' ⟶ N') (g' : N' ⟶ P') :
    glueHom Φ (f ≫ f') (g ≫ g') = glueHom Φ f g ≫ glueHom Φ f' g' :=
  MatrixFactorization.hom_ext (LinearMap.ext fun v =>
    (LinearMap.congr_fun (tensorMap_comp Φ.left Φ.right f.1 f'.1 g.1 g'.1) v).symm)

lemma glueHom_add_left {M N : MatrixFactorization n w₁} {M' N' : MatrixFactorization n w₂}
    (f f' : M ⟶ N) (g : M' ⟶ N') :
    glueHom Φ (f + f') g = glueHom Φ f g + glueHom Φ f' g :=
  MatrixFactorization.hom_ext (LinearMap.ext fun v =>
    LinearMap.congr_fun (tensorMap_add_left Φ.left Φ.right f.1 f'.1 g.1) v)

lemma glueHom_add_right {M N : MatrixFactorization n w₁} {M' N' : MatrixFactorization n w₂}
    (f : M ⟶ N) (g g' : M' ⟶ N') :
    glueHom Φ f (g + g') = glueHom Φ f g + glueHom Φ f g' :=
  MatrixFactorization.hom_ext (LinearMap.ext fun v =>
    LinearMap.congr_fun (tensorMap_add_right Φ.left Φ.right f.1 g.1 g'.1) v)

/-- Homotopic maps glue to homotopic maps. -/
lemma homotopic_glueHom {M N : MatrixFactorization n w₁} {M' N' : MatrixFactorization n w₂}
    {f f' : M ⟶ N} {g g' : M' ⟶ N'} (hf : homotopic n w₁ f f') (hg : homotopic n w₂ g g') :
    homotopic n w (glueHom Φ f g) (glueHom Φ f' g') := by
  have h₁ : glueHom Φ f g = glueHom Φ (f - f') g + glueHom Φ f' g := by
    rw [← glueHom_add_left, sub_add_cancel]
  have h₂ : glueHom Φ f' g = glueHom Φ f' (g - g') + glueHom Φ f' g' := by
    rw [← glueHom_add_right, sub_add_cancel]
  have h : IsNullHomotopic (glueHom Φ f g - glueHom Φ f' g') := by
    rw [h₁, h₂, ← add_assoc, add_sub_cancel_right]
    exact (isNullHomotopic_glueHom_left Φ hf g).add (isNullHomotopic_glueHom_right Φ f' hg)
  exact h

/-- Gluing on to a fixed first factorization, on factorizations up to homotopy. -/
def glueRight (M : MatrixFactorization n w₁) :
    CategoryTheory.Quotient (homotopic n w₂) ⥤ CategoryTheory.Quotient (homotopic n w) :=
  CategoryTheory.Quotient.lift _
    { obj := fun M' => (CategoryTheory.Quotient.functor _).obj (glue Φ M M')
      map := fun g => (CategoryTheory.Quotient.functor _).map (glueHom Φ (𝟙 M) g)
      map_id := fun M' => by rw [glueHom_id, CategoryTheory.Functor.map_id]
      map_comp := fun g g' => by
        rw [← Functor.map_comp, ← glueHom_comp, Category.id_comp] }
    fun _ _ g g' h => CategoryTheory.Quotient.sound _
      (homotopic_glueHom Φ ((homotopic_equivalence n w₁ M M).refl _) h)

/-- Gluing as a functor of two factorizations up to homotopy. -/
def glueFunctor : CategoryTheory.Quotient (homotopic n w₁) ⥤
    CategoryTheory.Quotient (homotopic n w₂) ⥤ CategoryTheory.Quotient (homotopic n w) :=
  CategoryTheory.Quotient.lift _
    { obj := glueRight Φ
      map := fun {M N} f =>
        { app := fun X => (CategoryTheory.Quotient.functor _).map (glueHom Φ f (𝟙 X.as))
          naturality := fun X Y g => by
            obtain ⟨g₀, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective g
            show (CategoryTheory.Quotient.functor _).map _ ≫
                (CategoryTheory.Quotient.functor _).map _ =
              (CategoryTheory.Quotient.functor _).map _ ≫ (CategoryTheory.Quotient.functor _).map _
            rw [← Functor.map_comp, ← Functor.map_comp, ← glueHom_comp, ← glueHom_comp,
              Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id] }
      map_id := fun M => NatTrans.ext (funext fun X => by
        show (CategoryTheory.Quotient.functor _).map (glueHom Φ (𝟙 M) (𝟙 X.as)) = _
        rw [glueHom_id, CategoryTheory.Functor.map_id]
        rfl)
      map_comp := fun f f' => NatTrans.ext (funext fun X => by
        show (CategoryTheory.Quotient.functor _).map _ = (CategoryTheory.Quotient.functor _).map _
            ≫ (CategoryTheory.Quotient.functor _).map _
        rw [← Functor.map_comp, ← glueHom_comp, Category.comp_id]) }
    fun _ _ f f' h => NatTrans.ext (funext fun X => CategoryTheory.Quotient.sound _
      (homotopic_glueHom Φ h ((homotopic_equivalence n w₂ X.as X.as).refl _)))

instance (X : CategoryTheory.Quotient (homotopic n w₁)) :
    ((glueFunctor Φ).obj X).Additive where
  map_add {A B g g'} := by
    obtain ⟨g₀, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective g
    obtain ⟨g₁, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective g'
    exact congrArg (CategoryTheory.Quotient.functor _).map (glueHom_add_right Φ _ g₀ g₁)

instance (X : CategoryTheory.Quotient (homotopic n w₂)) :
    ((glueFunctor Φ).flip.obj X).Additive where
  map_add {A B f f'} := by
    obtain ⟨f₀, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
    obtain ⟨f₁, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f'
    exact congrArg (Quotient.functor _).map (glueHom_add_left Φ f₀ f₁ _)

end Gluing

end Canon.LinkHomology.KhovanovRozansky
