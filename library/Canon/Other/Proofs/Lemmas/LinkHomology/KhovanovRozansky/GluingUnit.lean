import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.GluingAssociativity
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.GluingKoszul
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.GluingShift
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.VariableExclusion

/-!
# The unit of gluing

A factorization glued to the Koszul factorization of straight arcs, each arc identifying an
internal variable with a linear form in the others, is homotopy equivalent, naturally, to the
factorization itself with these forms substituted. The first row is excluded as a variable of a
Koszul factorization is; here the coefficients form any free module with an operator.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

namespace Gluing

section Sliced

variable {k R R' : Type*} [CommRing k] [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
  {I : Type*} {m : ℕ}

/-- The differential of a module with an operator `A` tensored with the Koszul factorization of
`α` and `β`, on the vectors at the sets of rows. -/
def slicedDifferential (A : (I →₀ R) →ₗ[R] (I →₀ R)) (α β : Fin m → R)
    (f : Finset (Fin m) → (I →₀ R)) (T : Finset (Fin m)) : I →₀ R :=
  (-1 : R) ^ T.card • A (f T) +
    ∑ i, (koszulSign T i * if i ∈ T then α i else β i) • f (symmDiff T {i})

lemma koszulSign_succ {S : Type*} [CommRing S] (T : Finset (Fin (m + 1))) (j : Fin m) :
    (koszulSign T j.succ : S) = koszulSign (T.erase 0) j.succ := by
  unfold koszulSign
  congr 2
  ext r
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨fun h0 => absurd (h0 ▸ h₂) (Fin.not_lt_zero _), h₁⟩, h₂⟩
  · rintro ⟨⟨-, h₁⟩, h₂⟩
    exact ⟨h₁, h₂⟩

lemma koszulSign_zero {S : Type*} [CommRing S] (T : Finset (Fin (m + 1))) :
    (koszulSign T 0 : S) = (-1) ^ (T.erase 0).card := by
  unfold koszulSign
  congr 2
  ext r
  simp only [Finset.mem_filter, Finset.mem_erase, Fin.pos_iff_ne_zero]
  exact and_comm

/-- Coefficientwise application of a map on the vectors. -/
def mapVec (g : R →ₗ[k] R') : (I →₀ R) →ₗ[k] (I →₀ R') :=
  Finsupp.mapRange.linearMap g

variable {π : R →ₐ[k] R'} {α β : Fin (m + 1) → R} (e : RowSection π (β 0))
  (A : (I →₀ R) →ₗ[R] (I →₀ R)) (A' : (I →₀ R') →ₗ[R'] (I →₀ R'))

/-- The vectors at the sets without the first row, with `π` applied. -/
def slicedProjection (π : R →ₐ[k] R') (f : Finset (Fin (m + 1)) → (I →₀ R))
    (T : Finset (Fin m)) : I →₀ R' :=
  mapVec π.toLinearMap (f (withRow 0 T))

/-- The section on the vectors, zero at the sets with the first row. -/
def slicedLift (g : Finset (Fin m) → (I →₀ R')) (T : Finset (Fin (m + 1))) : I →₀ R :=
  if 0 ∈ T then 0 else mapVec e.lift (g (withoutRow 0 T))

/-- Division by the first row, from the sets without it to those with it. -/
def slicedHomotopy (f : Finset (Fin (m + 1)) → (I →₀ R)) (T : Finset (Fin (m + 1))) : I →₀ R :=
  if 0 ∈ T then (koszulSign T 0 : R) • mapVec e.quot (f (T.erase 0)) else 0

lemma mapVec_smul (r : R) (v : I →₀ R) :
    mapVec π.toLinearMap (r • v) = π r • mapVec π.toLinearMap v := by
  ext i
  simp [mapVec]

lemma mapVec_quot_sub (v : I →₀ R) :
    v - mapVec e.lift (mapVec π.toLinearMap v) = β 0 • mapVec e.quot v := by
  ext i
  simp [mapVec, e.mul_quot]

lemma mapVec_quot_smul (v : I →₀ R) : mapVec e.quot (β 0 • v) = v := by
  ext i
  simp [mapVec, e.quot_mul]

/-- The projection commutes with the differentials. -/
lemma slicedProjection_differential (hπ : π (β 0) = 0)
    (hA : ∀ v, mapVec π.toLinearMap (A v) = A' (mapVec π.toLinearMap v))
    (f : Finset (Fin (m + 1)) → (I →₀ R)) :
    slicedProjection π (slicedDifferential A α β f) =
      slicedDifferential A' (fun i => π (α i.succ)) (fun i => π (β i.succ))
        (slicedProjection π f) := by
  funext T
  simp only [slicedProjection, slicedDifferential, map_add, map_sum, mapVec_smul, hA,
    Fin.sum_univ_succ, map_mul, map_pow, map_neg, map_one, card_withRow]
  rw [if_neg (notMem_withRow T), hπ, mul_zero, zero_smul, zero_add]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Fin.succAbove_zero]
  simp only [mem_withRow, apply_ite π, withRow_symmDiff]
  rw [show π (koszulSign (withRow 0 T) ((0 : Fin (m + 1)).succAbove i)) =
      (koszulSign T i : R') by
    rw [koszulSign_withRow, koszulSign, koszulSign, map_pow, map_neg, map_one]]

lemma slicedLift_slicedProjection (f : Finset (Fin (m + 1)) → (I →₀ R))
    {T : Finset (Fin (m + 1))} (h : 0 ∉ T) :
    slicedLift e (slicedProjection π f) T = f T - β 0 • mapVec e.quot (f T) := by
  rw [slicedLift, if_neg h, ← mapVec_quot_sub e, slicedProjection, withRow_withoutRow h,
    sub_sub_cancel]

/-- The corrected section after the projection differs from the identity by a homotopy. -/
lemma sliced_id_sub (f : Finset (Fin (m + 1)) → (I →₀ R)) (T : Finset (Fin (m + 1))) :
    f T - slicedLift e (slicedProjection π f) T +
        slicedHomotopy e (slicedDifferential A α β (slicedLift e (slicedProjection π f))) T =
      slicedDifferential A α β (slicedHomotopy e f) T +
        slicedHomotopy e (slicedDifferential A α β f) T := by
  classical
  set L := slicedLift e (slicedProjection π f) with hL
  by_cases hT : (0 : Fin (m + 1)) ∈ T
  · have hL0 : L T = 0 := by rw [hL, slicedLift, if_pos hT]
    set S := T.erase 0 with hS
    have hS0 : (0 : Fin (m + 1)) ∉ S := Finset.notMem_erase _ _
    have hTS : symmDiff S {0} = T := by
      ext x
      simp only [hS, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hx : x = 0 <;> simp [hx, hT]
    have hflip : symmDiff T {0} = S := by rw [← hTS, symmDiff_symmDiff_cancel_right]
    have hTi : ∀ i : Fin m, (0 : Fin (m + 1)) ∈ symmDiff T {i.succ} := fun i => by
      simp [Finset.mem_symmDiff, hT, (Fin.succ_ne_zero i).symm]
    have hSi : ∀ i : Fin m, (0 : Fin (m + 1)) ∉ symmDiff S {i.succ} := fun i => by
      simp [Finset.mem_symmDiff, hS0, (Fin.succ_ne_zero i).symm]
    have her : ∀ i : Fin m, (symmDiff T {i.succ}).erase 0 = symmDiff S {i.succ} := fun i => by
      ext x
      simp only [hS, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hx : x = 0 <;> simp [hx, (Fin.succ_ne_zero i).symm]
    set y := fun U => mapVec e.quot (f U) with hy
    set Z := (-1 : R) ^ S.card • A (y S) +
      ∑ i : Fin m, (koszulSign S i.succ * if i.succ ∈ S then α i.succ else β i.succ) •
        y (symmDiff S {i.succ}) with hZ
    have hdiff : slicedDifferential A α β f S =
        slicedDifferential A α β L S + (β 0 • Z + (koszulSign T 0 : R) • β 0 • f T) := by
      have hsgn : (koszulSign S 0 : R) = koszulSign T 0 := by
        rw [koszulSign_zero, koszulSign_zero, Finset.erase_eq_of_notMem hS0]
      simp only [slicedDifferential, Fin.sum_univ_succ, hTS, if_neg hS0, hL0, smul_zero,
        zero_add, hsgn]
      have hv : ∀ U : Finset (Fin (m + 1)), 0 ∉ U → f U = L U + β 0 • y U := fun U hU => by
        rw [hL, slicedLift_slicedProjection e f hU, sub_add_cancel]
      rw [hv S hS0, map_add, map_smul, Finset.sum_congr rfl fun i _ => by
        rw [hv _ (hSi i), smul_add, smul_comm], Finset.sum_add_distrib, ← Finset.smul_sum, hZ,
        smul_add, smul_add, smul_comm _ (β 0) (A (y S)), mul_smul]
      abel
    have hA : slicedDifferential A α β (slicedHomotopy e f) T = -((koszulSign T 0 : R) • Z) := by
      simp only [slicedDifferential, Fin.sum_univ_succ, hflip]
      rw [show slicedHomotopy e f S = 0 from if_neg hS0, smul_zero, zero_add,
        show slicedHomotopy e f T = (koszulSign T 0 : R) • y S from if_pos hT, map_smul, hZ,
        smul_add, neg_add, Finset.smul_sum, ← Finset.sum_neg_distrib, smul_smul, smul_smul,
        ← neg_smul]
      refine congrArg₂ (· + ·) (congrArg (· • _) ?_) (Finset.sum_congr rfl fun i _ => ?_)
      · rw [← Finset.card_erase_add_one hT, ← hS, koszulSign_zero, ← hS, pow_succ]
        ring
      · rw [show slicedHomotopy e f (symmDiff T {i.succ}) =
            (koszulSign (symmDiff T {i.succ}) 0 : R) • y (symmDiff S {i.succ}) by
          rw [slicedHomotopy, if_pos (hTi i), her]]
        rw [smul_smul, ← neg_smul, smul_smul, koszulSign_symmDiff, if_pos (Fin.succ_pos i),
          koszulSign_succ T i, ← hS]
        refine congrArg (· • _) ?_
        have hmem : i.succ ∈ T ↔ i.succ ∈ S := by simp [hS, Fin.succ_ne_zero]
        simp only [hmem]
        ring
    rw [show slicedHomotopy e (slicedDifferential A α β f) T =
        (koszulSign T 0 : R) • mapVec e.quot (slicedDifferential A α β f S) from if_pos hT,
      show slicedHomotopy e (slicedDifferential A α β L) T =
        (koszulSign T 0 : R) • mapVec e.quot (slicedDifferential A α β L S) from if_pos hT,
      hA, hdiff, hL0, map_add, map_add, smul_comm _ (β 0) (f T), mapVec_quot_smul,
      mapVec_quot_smul, hZ]
    simp only [smul_add, smul_smul, show (koszulSign T 0 : R) * koszulSign T 0 = 1 by
      rw [koszulSign, ← mul_pow, neg_one_mul, neg_neg, one_pow], one_smul]
    abel
  · rw [show slicedHomotopy e (slicedDifferential A α β L) T = 0 from if_neg hT,
      show slicedHomotopy e (slicedDifferential A α β f) T = 0 from if_neg hT, add_zero, add_zero,
      hL, slicedLift_slicedProjection e f hT, sub_sub_cancel]
    simp only [slicedDifferential, Fin.sum_univ_succ]
    rw [show slicedHomotopy e f T = 0 from if_neg hT, map_zero, smul_zero, zero_add,
      Finset.sum_eq_zero fun i _ => by
        rw [slicedHomotopy, if_neg (show (0 : Fin (m + 1)) ∉ symmDiff T {i.succ} by
          simp [Finset.mem_symmDiff, hT, (Fin.succ_ne_zero i).symm]), smul_zero],
              add_zero, if_neg hT]
    have h0 : (0 : Fin (m + 1)) ∈ symmDiff T {0} := by simp [Finset.mem_symmDiff, hT]
    have he : (symmDiff T {0}).erase 0 = T := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hx : x = 0 <;> simp [hx, hT]
    rw [slicedHomotopy, if_pos h0, he, smul_smul, koszulSign_symmDiff, if_neg (lt_irrefl _),
      one_mul]
    refine congrArg (· • _) ?_
    have hsq : (koszulSign T 0 : R) * koszulSign T 0 = 1 := by
      rw [koszulSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination -(β 0) * hsq

/-- The projection kills the homotopy and undoes the section. -/
lemma slicedProjection_slicedLift (g : Finset (Fin m) → (I →₀ R')) :
    slicedProjection π (slicedLift e g) = g := by
  funext T
  rw [slicedProjection, slicedLift, if_neg (notMem_withRow T), withoutRow_withRow]
  ext i
  simp [mapVec, e.map_lift]

lemma slicedProjection_slicedHomotopy (f : Finset (Fin (m + 1)) → (I →₀ R)) :
    slicedProjection π (slicedHomotopy e f) = 0 := by
  funext T
  rw [slicedProjection, slicedHomotopy, if_neg (notMem_withRow T), map_zero, Pi.zero_apply]

end Sliced

section Slices

variable {R : Type} [CommRing R] {I J : Type}

/-- The vectors at the second components of pairs with a second component in `J`. -/
def slices (v : I × J →₀ R) (y : J) : I →₀ R :=
  v.comapDomain (fun i => (i, y)) (fun _ _ _ _ h => congrArg Prod.fst h)

lemma slices_apply (v : I × J →₀ R) (y : J) (i : I) : slices v y i = v (i, y) :=
  Finsupp.comapDomain_apply _ _ _ _

lemma slices_zero (y : J) : slices (0 : I × J →₀ R) y = 0 :=
  Finsupp.comapDomain_zero _

lemma slices_add (v v' : I × J →₀ R) (y : J) : slices (v + v') y = slices v y + slices v' y :=
  Finsupp.comapDomain_add_of_injective (fun _ _ h => congrArg Prod.fst h) _ _

lemma slices_ext {v v' : I × J →₀ R} (h : ∀ y, slices v y = slices v' y) : v = v' :=
  Finsupp.ext fun ⟨i, y⟩ => by rw [← slices_apply, ← slices_apply, h]

end Slices

section Coefficients

variable {τ ι σ : Type} {M N : GradedFreeModule τ} (f : τ → MvPolynomial ι (MvPolynomial σ ℚ))

/-- A map in coordinates after the substitution. -/
def substitutedMap (F : M.Carrier →ₗ[MvPolynomial τ ℚ] N.Carrier) :
    (M.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) →ₗ[MvPolynomial ι (MvPolynomial σ ℚ)]
      (N.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) :=
  Finsupp.linearCombination _ fun i => coordinates f N (F (M.basis i))

lemma subst_comp_algHom {ι' : Type}
    (π : MvPolynomial ι (MvPolynomial σ ℚ) →ₐ[MvPolynomial σ ℚ] MvPolynomial ι' (MvPolynomial σ ℚ))
    (q : MvPolynomial τ ℚ) : π (subst f q) = subst (fun i => π (f i)) q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [subst]
  | add q q' hq hq' => simp [hq, hq']
  | mul_X q i hq => rw [map_mul, map_mul, hq, map_mul]; simp [subst]

/-- Mapping the coefficients commutes with maps in coordinates. -/
lemma mapVec_substitutedMap {ι' : Type}
    (π : MvPolynomial ι (MvPolynomial σ ℚ) →ₐ[MvPolynomial σ ℚ] MvPolynomial ι' (MvPolynomial σ ℚ))
    (F : M.Carrier →ₗ[MvPolynomial τ ℚ] N.Carrier)
    (v : M.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) :
    mapVec π.toLinearMap (substitutedMap f F v) =
      substitutedMap (fun i => π (f i)) F (mapVec π.toLinearMap v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp [hu, hu']
  | single i c =>
    ext j
    simp [substitutedMap, mapVec, coordinates_apply, subst_comp_algHom]

end Coefficients

section Exclusion

open GradedFreeModule MatrixFactorization

variable {n : ℕ} {σ₁ σ₂ σ ι ι₂ : Type} [IsEmpty ι₂] {w₁ : MvPolynomial σ₁ ℚ}
  {w₂ : MvPolynomial σ₂ ℚ} {w : MvPolynomial σ ℚ} (Φ : Data n ι w₁ w₂ w) {m : ℕ}

/-- An entry of a column without internal variables, substituted. -/
def rowEntry (f : σ₂ → MvPolynomial ι (MvPolynomial σ ℚ))
    (a : MvPolynomial ι₂ (MvPolynomial σ₂ ℚ)) : MvPolynomial ι (MvPolynomial σ ℚ) :=
  subst f (a.coeff 0)

lemma koszul_repr {deg : Finset (Fin m) → ℤ}
    (v : (koszulModule ι₂ σ₂ deg).Carrier) (T : Finset (Fin m)) (z : ι₂ →₀ ℕ) :
    (koszulModule ι₂ σ₂ deg).basis.repr v ⟨T, z⟩ = (v T).coeff 0 := by
  rw [Subsingleton.elim z 0]
  exact Pi.basis_repr _ _ _

/-- The differential of a factorization glued to a Koszul factorization without internal
variables, slice by slice. -/
lemma slices_glue_differential {a b : Fin m → MvPolynomial ι₂ (MvPolynomial σ₂ ℚ)} {s : Fin m → ℤ}
    {o : ℤ} (hw : ∑ i, a i * b i = C w₂) (ha : ∀ i, HasTotalDegree (a i) (n + 1 - s i))
    (hb : ∀ i, HasTotalDegree (b i) (n + 1 + s i)) (M : MatrixFactorization n w₁)
    (v : M.Index × (Σ _ : Finset (Fin m), ι₂ →₀ ℕ) →₀ MvPolynomial ι (MvPolynomial σ ℚ))
    (T : Finset (Fin m)) (z : ι₂ →₀ ℕ) :
    slices (glueDifferential Φ M (koszulFactorization a b s o hw ha hb) v :
        M.Index × (Σ _ : Finset (Fin m), ι₂ →₀ ℕ) →₀ MvPolynomial ι (MvPolynomial σ ℚ)) ⟨T, z⟩ =
      slicedDifferential (substitutedMap Φ.left M.differential)
        (fun i => rowEntry Φ.right (a i)) (fun i => rowEntry Φ.right (b i))
        (fun U => slices v ⟨U, 0⟩) T := by
  classical
  let K := koszulFactorization a b s o hw ha hb
  refine Finsupp.ext fun j => ?_
  refine (slices_apply _ _ _).trans ?_
  let A : (M.Index × (Σ _ : Finset (Fin m), ι₂ →₀ ℕ) →₀ MvPolynomial ι (MvPolynomial σ ℚ))
      →ₗ[MvPolynomial ι (MvPolynomial σ ℚ)]
      (M.Index × (Σ _ : Finset (Fin m), ι₂ →₀ ℕ) →₀ MvPolynomial ι (MvPolynomial σ ℚ)) :=
    glueDifferential Φ M K
  have hA : ∀ i U, A (Finsupp.single (i, ⟨U, 0⟩) 1) (j, ⟨T, z⟩) =
      subst Φ.left (M.basis.repr (M.differential (M.basis i)) j) *
          subst Φ.right (K.basis.repr (K.parityTwist (K.basis ⟨U, 0⟩)) ⟨T, z⟩) +
        subst Φ.left (M.basis.repr (M.basis i) j) *
          subst Φ.right (K.basis.repr (K.differential (K.basis ⟨U, 0⟩)) ⟨T, z⟩) := fun i U => by
    refine (Finsupp.add_apply _ _ _).trans (congrArg₂ (· + ·) ?_ ?_) <;>
      exact (congrArg (fun u => u (j, (⟨T, z⟩ : K.Index))) (tensorMap_single Φ.left Φ.right
        (M' := K.toGradedFreeModule) (N' := K.toGradedFreeModule) _ _ i ⟨U, 0⟩)).trans
            (tensorVec_apply _ _ _ _ _)
  show A v (j, ⟨T, z⟩) = _
  clear_value A
  induction v using Finsupp.induction_linear with
  | zero => simp [slicedDifferential, slices_zero]
  | add u u' hu hu' =>
    rw [map_add, Finsupp.add_apply, hu, hu']
    simp only [slicedDifferential, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      smul_eq_mul, slices_apply, slices_add,
      map_add, mul_add, Finset.sum_add_distrib]
    abel
  | single x c =>
    obtain ⟨i, ⟨U, z'⟩⟩ := x
    obtain rfl : z' = 0 := Subsingleton.elim _ _
    rw [← mul_one c, ← Finsupp.smul_single', map_smul, Finsupp.smul_apply, hA]
    have hb' : K.basis ⟨U, 0⟩ = Pi.single U 1 := by
      refine (Pi.basis_apply _ _).trans ?_
      exact congrArg (Pi.single U) ((congrFun (coe_basisMonomials ι₂ _) 0).trans (by simp))
    have hε : K.basis.repr (K.parityTwist (K.basis ⟨U, 0⟩)) ⟨T, z⟩ =
        if U = T then (-1) ^ T.card else 0 := by
      refine (congrArg (fun u => K.basis.repr u ⟨T, z⟩)
        (parityTwist_koszulFactorization hw ha hb (K.basis ⟨U, 0⟩))).trans ?_
      refine (koszul_repr _ T z).trans ?_
      show coeff 0 ((-1) ^ T.card * (K.basis ⟨U, 0⟩ : Finset (Fin m) → _) T) = _
      rw [hb', Pi.single_apply]
      by_cases h : U = T
      · subst h
        rw [if_pos rfl, if_pos rfl, mul_one, show ((-1) ^ U.card :
          MvPolynomial ι₂ (MvPolynomial σ₂ ℚ)) = C ((-1) ^ U.card) by simp, coeff_C, if_pos rfl]
      · rw [if_neg (Ne.symm h), if_neg h, mul_zero, coeff_zero]
    have hd : K.basis.repr (K.differential (K.basis ⟨U, 0⟩)) ⟨T, z⟩ =
        ∑ r, if symmDiff T {r} = U then
          (-1) ^ (T.filter fun x => r < x).card * (if r ∈ T then a r else b r).coeff 0 else 0 := by
      refine (koszul_repr _ T z).trans ?_
      show coeff 0 (koszulDifferential a b (K.basis ⟨U, 0⟩ : Finset (Fin m) → _) T) = _
      rw [hb', koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply,
        ← constantCoeff_eq, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [koszulTerm_single]
      split
      · rw [map_mul, koszulSign, map_pow, map_neg, map_one]
      · rw [map_zero]
    rw [hε, hd]
    simp only [slicedDifferential, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      smul_eq_mul, slices_apply, map_sum, Finset.mul_sum, mul_add, apply_ite (subst Φ.right),
      map_zero, map_mul, map_pow, map_neg, map_one, Module.Basis.repr_self, Finsupp.single_apply,
      substitutedMap, Finsupp.linearCombination_apply]
    have hsl : slices (Finsupp.single (i, (⟨U, 0⟩ : Σ _ : Finset (Fin m), ι₂ →₀ ℕ)) (c * 1))
        ⟨T, 0⟩ = if U = T then Finsupp.single i c else 0 := by
      ext k
      rw [slices_apply, mul_one]
      by_cases h : U = T <;> simp [h, Finsupp.single_apply]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun r _ => ?_)
    · simp only [Finsupp.smul_single', hsl]
      by_cases h : U = T
      · rw [if_pos h, if_pos h, Finsupp.sum_single_index (by simp)]
        simp only [Finsupp.smul_apply, smul_eq_mul, coordinates_apply]
        ring
      · rw [if_neg h, if_neg h]
        simp
    · by_cases h : symmDiff T {r} = U <;> by_cases hk : i = j
      · subst hk
        simp [h, koszulSign, rowEntry, apply_ite (fun q => subst Φ.right (coeff 0 q))]
        ring_nf
      · simp [h, hk]
      · simp [h, Ne.symm h]
      · simp [h, hk]

/-- The differential of a factorization glued to rows without internal variables, on coordinate
vectors. -/
def rowsDifferential {a b : Fin m → MvPolynomial ι₂ (MvPolynomial σ₂ ℚ)} {s : Fin m → ℤ} (o : ℤ)
    (hw : ∑ i, a i * b i = C w₂) (ha : ∀ i, HasTotalDegree (a i) (n + 1 - s i))
    (hb : ∀ i, HasTotalDegree (b i) (n + 1 + s i)) (M : MatrixFactorization n w₁) :
    (M.Index × (Σ _ : Finset (Fin m), ι₂ →₀ ℕ) →₀ MvPolynomial ι (MvPolynomial σ ℚ))
      →ₗ[MvPolynomial ι (MvPolynomial σ ℚ)]
      (M.Index × (Σ _ : Finset (Fin m), ι₂ →₀ ℕ) →₀ MvPolynomial ι (MvPolynomial σ ℚ)) :=
  glueDifferential Φ M (koszulFactorization a b s o hw ha hb)

/-- The same slice by slice. -/
lemma slices_rowsDifferential {a b : Fin m → MvPolynomial ι₂ (MvPolynomial σ₂ ℚ)} {s : Fin m → ℤ}
    {o : ℤ} (hw : ∑ i, a i * b i = C w₂) (ha : ∀ i, HasTotalDegree (a i) (n + 1 - s i))
    (hb : ∀ i, HasTotalDegree (b i) (n + 1 + s i)) (M : MatrixFactorization n w₁)
    (v : M.Index × (Σ _ : Finset (Fin m), ι₂ →₀ ℕ) →₀ MvPolynomial ι (MvPolynomial σ ℚ))
    (T : Finset (Fin m)) (z : ι₂ →₀ ℕ) :
    slices (rowsDifferential Φ o hw ha hb M v) ⟨T, z⟩ =
      slicedDifferential (substitutedMap Φ.left M.differential)
        (fun i => rowEntry Φ.right (a i)) (fun i => rowEntry Φ.right (b i))
        (fun U => slices v ⟨U, 0⟩) T :=
  slices_glue_differential Φ hw ha hb M v T z

end Exclusion

section CoefficientMaps

open GradedFreeModule

variable {σ ι κ X Y : Type}

/-- Maps of coefficients between extended modules, one index to another, are homogeneous if their
values at monomials are. -/
lemma isHomogeneousMap_lsum {par : X → ZMod 2} {deg : X → ℤ} {par' : Y → ZMod 2} {deg' : Y → ℤ}
    {l : ℤ} {q : ZMod 2}
    (F : (X →₀ MvPolynomial ι (MvPolynomial σ ℚ)) →ₗ[MvPolynomial σ ℚ]
      (Y →₀ MvPolynomial κ (MvPolynomial σ ℚ)))
    (hp : ∀ x a y, F (Finsupp.single x (monomial a 1)) y ≠ 0 → par' y = par x + q)
    (hd : ∀ x a y, F (Finsupp.single x (monomial a 1)) y ≠ 0 →
      HasTotalDegree (F (Finsupp.single x (monomial a 1)) y)
        (deg x + 2 * (a.degree : ℤ) + l - deg' y)) :
    IsHomogeneousMap (M := extendedModule ι σ par deg) (N := extendedModule κ σ par' deg')
      F l q := by
  classical
  rintro ⟨x, a⟩ ⟨y, c⟩ d h
  change ((Finsupp.basis fun _ => basisMonomials κ (MvPolynomial σ ℚ)).repr
    (F ((Finsupp.basis fun _ => basisMonomials ι (MvPolynomial σ ℚ)) ⟨x, a⟩)) ⟨y, c⟩).coeff d ≠ 0
    at h
  rw [Finsupp.basis_repr, Finsupp.coe_basis] at h
  dsimp only at h
  rw [coe_basisMonomials] at h
  change ((F (Finsupp.single x (monomial a 1)) y).coeff c).coeff d ≠ 0 at h
  have h0 : F (Finsupp.single x (monomial a 1)) y ≠ 0 := fun h0 =>
    h (by rw [h0, coeff_zero, coeff_zero])
  refine ⟨hp x a y h0, ?_⟩
  have h' := hd x a y h0 c d h
  show 2 * (d.degree : ℤ) + (deg' y + 2 * (c.degree : ℤ)) = deg x + 2 * (a.degree : ℤ) + l
  omega

end CoefficientMaps

section Step

open GradedFreeModule MatrixFactorization

variable {n : ℕ} {σ₁ σ₂ σ ι ι' ι₂ : Type} {w₁ : MvPolynomial σ₁ ℚ}
  {w₂ : MvPolynomial σ₂ ℚ} {w : MvPolynomial σ ℚ} (Φ : Data n ι w₁ w₂ w) {m : ℕ}
  {e : Option ι' ≃ ι} {p : MvPolynomial ι' (MvPolynomial σ ℚ)} [IsEmpty ι₂]
  {a b : Fin (m + 1) → MvPolynomial ι₂ (MvPolynomial σ₂ ℚ)} {s : Fin (m + 1) → ℤ} {o : ℤ}
  (hw : ∑ i, a i * b i = C w₂) (ha : ∀ i, HasTotalDegree (a i) (n + 1 - s i))
  (hb : ∀ i, HasTotalDegree (b i) (n + 1 + s i))
  (hrow : (fun i => rowEntry Φ.right (b i)) 0 = exclusionForm e p ∨
    (fun i => rowEntry Φ.right (b i)) 0 = -exclusionForm e p)
  (hp : HasTotalDegree p 2) (hs : s 0 = 1 - (n : ℤ))

/-- The section at the first row. -/
abbrev firstRowSection : RowSection (substitution e p) (rowEntry Φ.right (b 0)) :=
  exclusionSection (b := fun i => rowEntry Φ.right (b i)) (r := 0) hrow

variable (a b) in
/-- The potential of the rows after the first. -/
def restPotential : MvPolynomial σ₂ ℚ :=
  ∑ i : Fin m, (a i.succ).coeff 0 * (b i.succ).coeff 0

omit [IsEmpty ι₂] in
include hw in
lemma restPotential_add : (a 0).coeff 0 * (b 0).coeff 0 + restPotential a b = w₂ := by
  have h := congrArg constantCoeff hw
  rw [map_sum, constantCoeff_C, Fin.sum_univ_succ] at h
  simp only [map_mul, constantCoeff_eq] at h
  exact h

lemma sum_rest : ∑ i : Fin m, a i.succ * b i.succ = C (restPotential a b) := by
  rw [restPotential, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [MvPolynomial.eq_C_of_isEmpty (a i.succ), MvPolynomial.eq_C_of_isEmpty (b i.succ)]
  rw [map_mul, ← constantCoeff_eq]

/-- The gluing with the first join excluded. -/
def excludedData : Data n ι' w₁ (restPotential a b) w where
  left i := substitution e p (Φ.left i)
  right i := substitution e p (Φ.right i)
  left_degree i := hasTotalDegree_substitution hp (Φ.left_degree i)
  right_degree i := hasTotalDegree_substitution hp (Φ.right_degree i)
  subst_add := by
    have h := congrArg (substitution e p) Φ.subst_add
    have h₂ := congrArg (fun q => substitution e p (subst Φ.right q)) (restPotential_add hw)
    simp only [map_add, map_mul] at h h₂
    rw [← h₂, show substitution e p (subst Φ.right ((b 0).coeff 0)) = 0 from
        (firstRowSection Φ hrow).map_eq_zero, mul_zero, zero_add, subst_comp_algHom,
      subst_comp_algHom] at h
    exact h.trans ((substitution e p).commutes w)

/-- The Koszul factorization of the rows after the first. -/
def excludedRows : MatrixFactorization n (restPotential a b) :=
  koszulFactorization (fun i : Fin m => a i.succ) (fun i => b i.succ) (fun i => s i.succ) o
    sum_rest (fun i => ha i.succ) (fun i => hb i.succ)

variable (M : MatrixFactorization n w₁)

variable (ι₂ m) in
/-- The indices of a factorization glued to rows without internal variables. -/
abbrev RowsIndex : Type := M.Index × (Σ _ : Finset (Fin m), ι₂ →₀ ℕ)

variable (e p) in
/-- The projection to the gluing with the first join excluded. -/
def stepProjection : (RowsIndex ι₂ (m + 1) M →₀ MvPolynomial ι (MvPolynomial σ ℚ))
    →ₗ[MvPolynomial σ ℚ] (RowsIndex ι₂ m M →₀ MvPolynomial ι' (MvPolynomial σ ℚ)) :=
  Finsupp.lsum (MvPolynomial σ ℚ) fun x =>
    if 0 ∈ x.2.1 then 0
    else Finsupp.lsingle (x.1, ⟨withoutRow 0 x.2.1, 0⟩) ∘ₗ (substitution e p).toLinearMap

variable (e p) in
/-- The section of the projection, not yet corrected. -/
def stepLift : (RowsIndex ι₂ m M →₀ MvPolynomial ι' (MvPolynomial σ ℚ))
    →ₗ[MvPolynomial σ ℚ] (RowsIndex ι₂ (m + 1) M →₀ MvPolynomial ι (MvPolynomial σ ℚ)) :=
  Finsupp.lsum (MvPolynomial σ ℚ) fun x =>
    Finsupp.lsingle (x.1, ⟨withRow 0 x.2.1, 0⟩) ∘ₗ (substitutionSection e p).lift

/-- The homotopy dividing by the first row. -/
def stepHomotopy : (RowsIndex ι₂ (m + 1) M →₀ MvPolynomial ι (MvPolynomial σ ℚ))
    →ₗ[MvPolynomial σ ℚ] (RowsIndex ι₂ (m + 1) M →₀ MvPolynomial ι (MvPolynomial σ ℚ)) :=
  Finsupp.lsum (MvPolynomial σ ℚ) fun x =>
    if 0 ∈ x.2.1 then 0
    else (koszulSign (insert 0 x.2.1) 0 : MvPolynomial ι (MvPolynomial σ ℚ)) •
      (Finsupp.lsingle (x.1, ⟨insert 0 x.2.1, 0⟩) ∘ₗ (firstRowSection Φ hrow).quot)

lemma slices_stepProjection (v : RowsIndex ι₂ (m + 1) M →₀ MvPolynomial ι (MvPolynomial σ ℚ))
    (T : Finset (Fin m)) (z : ι₂ →₀ ℕ) :
    slices (stepProjection e p M v) ⟨T, z⟩ =
      slicedProjection (substitution e p) (fun U => slices v ⟨U, 0⟩) T := by
  classical
  obtain rfl : z = 0 := Subsingleton.elim _ _
  refine Finsupp.ext fun j => ?_
  simp only [slices_apply, slicedProjection, mapVec, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_apply, AlgHom.toLinearMap_apply]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp [hu, hu']
  | single x c =>
    obtain ⟨i, ⟨U, z⟩⟩ := x
    obtain rfl : z = 0 := Subsingleton.elim _ _
    rw [stepProjection, Finsupp.lsum_single]
    by_cases hU : (0 : Fin (m + 1)) ∈ U
    · rw [if_pos hU, LinearMap.zero_apply, Finsupp.zero_apply,
        Finsupp.single_eq_of_ne' (fun h => notMem_withRow T (by
          simp only [Prod.mk.injEq, Sigma.mk.inj_iff] at h
          rw [← h.2.1]; exact hU)), map_zero]
    · rw [if_neg hU]
      by_cases h : i = j ∧ U = withRow 0 T
      · obtain ⟨rfl, rfl⟩ := h
        simp [withoutRow_withRow]
      · rw [Finsupp.single_apply, if_neg fun h' => h ⟨congrArg Prod.fst h',
          congrArg (fun x => x.2.1) h'⟩, map_zero]
        refine Finsupp.single_eq_of_ne' fun h' => h ?_
        simp only [Prod.mk.injEq, Sigma.mk.inj_iff] at h'
        exact ⟨h'.1, by rw [← h'.2.1, withRow_withoutRow hU]⟩

lemma slices_stepLift (v : RowsIndex ι₂ m M →₀ MvPolynomial ι' (MvPolynomial σ ℚ))
    (U : Finset (Fin (m + 1))) (z : ι₂ →₀ ℕ) :
    slices (stepLift e p M v) ⟨U, z⟩ =
      slicedLift (β := fun i => rowEntry Φ.right (b i)) (firstRowSection Φ hrow)
          (fun T => slices v ⟨T, 0⟩) U := by
  classical
  obtain rfl : z = 0 := Subsingleton.elim _ _
  refine Finsupp.ext fun j => ?_
  rw [slices_apply, slicedLift]
  induction v using Finsupp.induction_linear with
  | zero => by_cases hU : (0 : Fin (m + 1)) ∈ U <;> simp [hU, mapVec, slices_zero]
  | add u u' hu hu' =>
    rw [map_add, Finsupp.add_apply, hu, hu']
    by_cases hU : (0 : Fin (m + 1)) ∈ U <;> simp [hU, mapVec, slices_apply]
  | single x c =>
    obtain ⟨i, ⟨T, z⟩⟩ := x
    obtain rfl : z = 0 := Subsingleton.elim _ _
    rw [stepLift, Finsupp.lsum_single]
    by_cases hU : (0 : Fin (m + 1)) ∈ U
    · rw [if_pos hU, Finsupp.zero_apply]
      refine Finsupp.single_eq_of_ne' fun h => notMem_withRow (r := 0) T ?_
      simp only [Prod.mk.injEq, Sigma.mk.inj_iff] at h
      rw [h.2.1]
      exact hU
    · rw [if_neg hU]
      simp only [mapVec, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, slices_apply]
      by_cases h : i = j ∧ T = withoutRow 0 U
      · obtain ⟨rfl, rfl⟩ := h
        simp [withRow_withoutRow hU]
      · rw [Finsupp.single_apply, if_neg fun h' => h ⟨congrArg Prod.fst h',
          congrArg (fun x => x.2.1) h'⟩, map_zero]
        refine Finsupp.single_eq_of_ne' fun h' => h ?_
        simp only [Prod.mk.injEq, Sigma.mk.inj_iff] at h'
        exact ⟨h'.1, by rw [← h'.2.1, withoutRow_withRow]⟩

lemma slices_stepHomotopy (v : RowsIndex ι₂ (m + 1) M →₀ MvPolynomial ι (MvPolynomial σ ℚ))
    (U : Finset (Fin (m + 1))) (z : ι₂ →₀ ℕ) :
    slices (stepHomotopy Φ hrow M v) ⟨U, z⟩ =
      slicedHomotopy (β := fun i => rowEntry Φ.right (b i)) (firstRowSection Φ hrow)
          (fun T => slices v ⟨T, 0⟩) U := by
  classical
  obtain rfl : z = 0 := Subsingleton.elim _ _
  refine Finsupp.ext fun j => ?_
  rw [slices_apply, slicedHomotopy]
  induction v using Finsupp.induction_linear with
  | zero => by_cases hU : (0 : Fin (m + 1)) ∈ U <;> simp [hU, mapVec, slices_zero]
  | add u u' hu hu' =>
    rw [map_add, Finsupp.add_apply, hu, hu']
    by_cases hU : (0 : Fin (m + 1)) ∈ U <;> simp [hU, mapVec, slices_apply, mul_add]
  | single x c =>
    obtain ⟨i, ⟨T, z⟩⟩ := x
    obtain rfl : z = 0 := Subsingleton.elim _ _
    rw [stepHomotopy, Finsupp.lsum_single]
    by_cases hU : (0 : Fin (m + 1)) ∈ U
    · rw [if_pos hU]
      simp only [mapVec, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, slices_apply,
        Finsupp.smul_apply, smul_eq_mul]
      by_cases h : i = j ∧ T = U.erase 0
      · obtain ⟨rfl, rfl⟩ := h
        simp [Finset.insert_erase hU]
      · rw [Finsupp.single_apply, if_neg fun h' => h ⟨congrArg Prod.fst h',
          congrArg (fun x => x.2.1) h'⟩, map_zero, mul_zero]
        by_cases hT : (0 : Fin (m + 1)) ∈ T
        · simp [hT]
        · simp only [hT, if_false, LinearMap.smul_apply, LinearMap.comp_apply, Finsupp.smul_apply,
            Finsupp.lsingle_apply]
          rw [Finsupp.single_eq_of_ne' (fun h' => h (by
            simp only [Prod.mk.injEq, Sigma.mk.inj_iff] at h'
            exact ⟨h'.1, by rw [← h'.2.1, Finset.erase_insert hT]⟩)), smul_zero]
    · rw [if_neg hU, Finsupp.zero_apply]
      by_cases hT : (0 : Fin (m + 1)) ∈ T
      · simp [hT]
      · simp only [hT, if_false, LinearMap.smul_apply, LinearMap.comp_apply, Finsupp.smul_apply,
          Finsupp.lsingle_apply]
        rw [Finsupp.single_eq_of_ne' (fun h' => hU (by
          simp only [Prod.mk.injEq, Sigma.mk.inj_iff] at h'
          rw [← h'.2.1]; exact Finset.mem_insert_self _ _)), smul_zero]

end Step

section Naturality

open GradedFreeModule MatrixFactorization

variable {n : ℕ} {σ₁ σ₂ σ ι : Type} {w₁ : MvPolynomial σ₁ ℚ}
  {w₂ : MvPolynomial σ₂ ℚ} {w : MvPolynomial σ ℚ} (Φ : Data n ι w₁ w₂ w)

/-- A map glued to an identity acts slice by slice. -/
lemma slices_tensorMap_id {M N : GradedFreeModule σ₁} {M' : GradedFreeModule σ₂}
    (F : M.Carrier →ₗ[MvPolynomial σ₁ ℚ] N.Carrier)
    (v : M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) (y : M'.Index) :
    slices (tensorMap Φ.left Φ.right F (LinearMap.id : M'.Carrier →ₗ[_] M'.Carrier) v) y =
      substitutedMap Φ.left F (slices v y) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp [slices_zero]
  | add u u' hu hu' => simp [slices_add, hu, hu']
  | single x c =>
    obtain ⟨i, y'⟩ := x
    refine Finsupp.ext fun j => ?_
    have h : slices (Finsupp.single (i, y') c) y = if y' = y then Finsupp.single i c else 0 := by
      refine Finsupp.ext fun k => ?_
      rw [slices_apply]
      by_cases h : y' = y <;> simp [h, Finsupp.single_apply]
    rw [slices_apply, ← mul_one c, ← Finsupp.smul_single', map_smul, tensorMap_single,
      Finsupp.smul_apply, tensorVec_apply, Finsupp.smul_single', mul_one, h]
    by_cases hy : y' = y
    · simp [hy, coordinates_apply, substitutedMap]
    · simp [hy, coordinates_apply]

end Naturality

section StepIso

open GradedFreeModule MatrixFactorization

variable {n : ℕ} {σ₁ σ₂ σ ι ι' ι₂ : Type} {w₁ : MvPolynomial σ₁ ℚ}
  {w₂ : MvPolynomial σ₂ ℚ} {w : MvPolynomial σ ℚ} (Φ : Data n ι w₁ w₂ w) {m : ℕ}
  {e : Option ι' ≃ ι} {p : MvPolynomial ι' (MvPolynomial σ ℚ)} [IsEmpty ι₂]
  {a b : Fin (m + 1) → MvPolynomial ι₂ (MvPolynomial σ₂ ℚ)} {s : Fin (m + 1) → ℤ} {o : ℤ}
  (hw : ∑ i, a i * b i = C w₂) (ha : ∀ i, HasTotalDegree (a i) (n + 1 - s i))
  (hb : ∀ i, HasTotalDegree (b i) (n + 1 + s i))
  (hrow : (fun i => rowEntry Φ.right (b i)) 0 = exclusionForm e p ∨
    (fun i => rowEntry Φ.right (b i)) 0 = -exclusionForm e p)
  (hp : HasTotalDegree p 2) (hs : s 0 = 1 - (n : ℤ)) (M : MatrixFactorization n w₁)

omit [IsEmpty ι₂] in
lemma degree_eq_zero [IsEmpty ι₂] (z : ι₂ →₀ ℕ) : (z.degree : ℤ) = 0 := by
  rw [Subsingleton.elim z 0, map_zero, Nat.cast_zero]

/-- The projection commutes with the differentials. -/
lemma stepProjection_differential
    (v : RowsIndex ι₂ (m + 1) M →₀ MvPolynomial ι (MvPolynomial σ ℚ)) :
    rowsDifferential (excludedData Φ hw hrow hp) o sum_rest (fun i => ha i.succ)
        (fun i => hb i.succ) M (stepProjection e p M v) =
      stepProjection e p M (rowsDifferential Φ o hw ha hb M v) := by
  refine slices_ext fun ⟨T, z⟩ => ?_
  rw [slices_stepProjection, slices_rowsDifferential]
  simp only [slices_rowsDifferential, slices_stepProjection]
  rw [slicedProjection_differential (α := fun i => rowEntry Φ.right (a i))
    (β := fun i => rowEntry Φ.right (b i))
    (substitutedMap Φ.left M.differential) (substitutedMap _ M.differential)
    (firstRowSection Φ hrow).map_eq_zero
    (fun u => mapVec_substitutedMap Φ.left (substitution e p) M.differential u)]
  simp only [rowEntry, excludedData, subst_comp_algHom]

/-- The projection as a map of glued factorizations. -/
def stepHom : glue Φ M (koszulFactorization a b s o hw ha hb) ⟶
    glue (excludedData Φ hw hrow hp) M (excludedRows (o := o) ha hb) :=
  ⟨stepProjection e p M, by
    classical
    refine isHomogeneousMap_lsum (stepProjection e p M) (fun x c y h => ?_) fun x c y h => ?_
    all_goals
      obtain ⟨i, ⟨U, z⟩⟩ := x
      obtain ⟨j, ⟨T, z'⟩⟩ := y
      rw [stepProjection, Finsupp.lsum_single] at h
      by_cases hU : (0 : Fin (m + 1)) ∈ U
      · simp [hU] at h
      simp only [hU, if_false, LinearMap.comp_apply, Finsupp.lsingle_apply,
        Finsupp.single_apply, ne_eq, ite_eq_right_iff, not_forall] at h
      obtain ⟨he, -⟩ := h
      obtain rfl : i = j := congrArg Prod.fst he
      obtain rfl : withoutRow 0 U = T := congrArg (fun x => x.2.1) he
    · show M.parity i + ((withoutRow 0 U).card : ZMod 2) = M.parity i + (U.card : ZMod 2) + 0
      rw [← card_withRow (r := (0 : Fin (m + 1))), withRow_withoutRow hU, add_zero]
    · rw [stepProjection, Finsupp.lsum_single]
      simp only [hU, if_false, LinearMap.comp_apply, Finsupp.lsingle_apply,
          AlgHom.toLinearMap_apply]
      rw [Subsingleton.elim z' 0, Finsupp.single_eq_same]
      refine (hasTotalDegree_substitution hp (hasTotalDegree_monomial_one c)).congr ?_
      show _ = M.degree i + (o + ∑ r ∈ U, s r + 2 * (z.degree : ℤ)) + 2 * (c.degree : ℤ) + 0 -
        (M.degree i + (o + ∑ r ∈ withoutRow 0 U, s r.succ + 2 * ((0 : ι₂ →₀ ℕ).degree : ℤ)))
      rw [degree_eq_zero z, degree_eq_zero (0 : ι₂ →₀ ℕ), ← sum_withoutRow hU, Fin.succAbove_zero]
      ring,
    LinearMap.ext fun v => stepProjection_differential Φ hw ha hb hrow hp M v⟩

include hp hs in
lemma isHomogeneousMap_stepHomotopy :
    IsHomogeneousMap (M := (glue Φ M (koszulFactorization a b s o hw ha hb)).toGradedFreeModule)
      (N := (glue Φ M (koszulFactorization a b s o hw ha hb)).toGradedFreeModule)
      (stepHomotopy Φ hrow M) (-(n + 1)) 1 := by
  classical
  refine isHomogeneousMap_lsum (stepHomotopy Φ hrow M) (fun x c y h => ?_) fun x c y h => ?_
  all_goals
    obtain ⟨i, ⟨U, z⟩⟩ := x
    obtain ⟨j, ⟨T, z'⟩⟩ := y
    rw [stepHomotopy, Finsupp.lsum_single] at h
    by_cases hU : (0 : Fin (m + 1)) ∈ U
    · simp [hU] at h
    simp only [hU, if_false, LinearMap.smul_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
      Finsupp.smul_apply, smul_eq_mul] at h
    have he := right_ne_zero_of_mul h
    rw [Finsupp.single_apply] at he
    simp only [ne_eq, ite_eq_right_iff, not_forall] at he
    obtain ⟨he, -⟩ := he
    obtain rfl : i = j := congrArg Prod.fst he
    obtain rfl : insert 0 U = T := congrArg (fun x => x.2.1) he
  · show M.parity i + ((insert 0 U).card : ZMod 2) = M.parity i + (U.card : ZMod 2) + 1
    rw [Finset.card_insert_of_notMem hU, Nat.cast_add, Nat.cast_one, add_assoc]
  · rw [stepHomotopy, Finsupp.lsum_single]
    simp only [hU, if_false, LinearMap.smul_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
      Finsupp.smul_apply, smul_eq_mul]
    rw [Subsingleton.elim z' 0, Finsupp.single_eq_same]
    refine ((hasTotalDegree_koszulSign _ 0).mul (hasTotalDegree_exclusionSection_quot
      (b := fun i => rowEntry Φ.right (b i)) (r := 0) hrow hp
      (hasTotalDegree_monomial_one c))).congr ?_
    show _ = M.degree i + (o + ∑ r ∈ U, s r + 2 * (z.degree : ℤ)) + 2 * (c.degree : ℤ) +
      -((n : ℤ) + 1) -
        (M.degree i + (o + ∑ r ∈ insert 0 U, s r + 2 * ((0 : ι₂ →₀ ℕ).degree : ℤ)))
    rw [degree_eq_zero z, degree_eq_zero (0 : ι₂ →₀ ℕ), Finset.sum_insert hU, hs]
    ring

include Φ hw ha hb hrow hp in
lemma isHomogeneousMap_stepLift :
    IsHomogeneousMap
      (M := (glue (excludedData Φ hw hrow hp) M (excludedRows (o := o) ha hb)).toGradedFreeModule)
      (N := (glue Φ M (koszulFactorization a b s o hw ha hb)).toGradedFreeModule)
      (stepLift e p M) 0 0 := by
  classical
  refine isHomogeneousMap_lsum (stepLift e p M) (fun x c y h => ?_) fun x c y h => ?_
  all_goals
    obtain ⟨i, ⟨T, z⟩⟩ := x
    obtain ⟨j, ⟨U, z'⟩⟩ := y
    rw [stepLift, Finsupp.lsum_single] at h
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.single_apply, ne_eq,
      ite_eq_right_iff, not_forall] at h
    obtain ⟨he, -⟩ := h
    obtain rfl : i = j := congrArg Prod.fst he
    obtain rfl : withRow 0 T = U := congrArg (fun x => x.2.1) he
  · show M.parity i + ((withRow 0 T).card : ZMod 2) = M.parity i + (T.card : ZMod 2) + 0
    rw [card_withRow, add_zero]
  · rw [stepLift, Finsupp.lsum_single]
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [Subsingleton.elim z' 0, Finsupp.single_eq_same, substitutionSection_lift]
    refine (hasTotalDegree_rename_some (hasTotalDegree_monomial_one c)).congr ?_
    show _ = M.degree i + (o + ∑ r ∈ T, s r.succ + 2 * (z.degree : ℤ)) + 2 * (c.degree : ℤ) + 0 -
        (M.degree i + (o + ∑ r ∈ withRow 0 T, s r + 2 * ((0 : ι₂ →₀ ℕ).degree : ℤ)))
    rw [degree_eq_zero z, degree_eq_zero (0 : ι₂ →₀ ℕ), withRow, Finset.sum_map]
    simp only [Fin.succAboveEmb_apply, Fin.succAbove_zero]
    ring

/-- The section as a map of glued factorizations. -/
def stepLiftMap :
    (glue (excludedData Φ hw hrow hp) M (excludedRows (o := o) ha hb)).Carrier
      →ₗ[MvPolynomial σ ℚ] (glue Φ M (koszulFactorization a b s o hw ha hb)).Carrier :=
  stepLift e p M

/-- The homotopy as a map of glued factorizations. -/
def stepHomotopyMap :
    (glue Φ M (koszulFactorization a b s o hw ha hb)).Carrier
      →ₗ[MvPolynomial σ ℚ] (glue Φ M (koszulFactorization a b s o hw ha hb)).Carrier :=
  stepHomotopy Φ hrow M

/-- The corrected section. -/
def stepInclusion :
    (glue (excludedData Φ hw hrow hp) M (excludedRows (o := o) ha hb)).Carrier
      →ₗ[MvPolynomial σ ℚ] (glue Φ M (koszulFactorization a b s o hw ha hb)).Carrier :=
  stepLiftMap Φ hw ha hb hrow hp M -
    stepHomotopyMap Φ hw ha hb hrow M ∘ₗ
      (glue Φ M (koszulFactorization a b s o hw ha hb)).differential ∘ₗ
        stepLiftMap Φ hw ha hb hrow hp M

include Φ hrow in
lemma stepProjection_stepLift
    (v : RowsIndex ι₂ m M →₀ MvPolynomial ι' (MvPolynomial σ ℚ)) :
    stepProjection e p M (stepLift e p M v) = v := by
  refine slices_ext fun ⟨T, z⟩ => (slices_stepProjection M _ T z).trans ?_
  refine (congrArg (fun f => slicedProjection (substitution e p) f T)
    (funext fun U => slices_stepLift Φ hrow M v U 0)).trans ?_
  rw [slicedProjection_slicedLift, Subsingleton.elim z 0]

lemma stepProjection_stepHomotopy
    (v : RowsIndex ι₂ (m + 1) M →₀ MvPolynomial ι (MvPolynomial σ ℚ)) :
    stepProjection e p M (stepHomotopy Φ hrow M v) = 0 := by
  refine slices_ext fun ⟨T, z⟩ => (slices_stepProjection M _ T z).trans ?_
  refine (congrArg (fun f => slicedProjection (substitution e p) f T)
    (funext fun U => slices_stepHomotopy Φ hrow M v U 0)).trans ?_
  rw [slicedProjection_slicedHomotopy, Pi.zero_apply]
  exact (slices_zero _).symm

lemma stepHom_stepInclusion
    (v : (glue (excludedData Φ hw hrow hp) M (excludedRows (o := o) ha hb)).Carrier) :
    (stepHom Φ hw ha hb hrow hp M).1 (stepInclusion Φ hw ha hb hrow hp M v) = v :=
  (map_sub (stepHom Φ hw ha hb hrow hp M).1 _ _).trans <| by
    rw [show (stepHom Φ hw ha hb hrow hp M).1 (stepLiftMap Φ hw ha hb hrow hp M v) = v from
      stepProjection_stepLift Φ hrow M v]
    exact sub_eq_self.2 (stepProjection_stepHomotopy Φ hrow M _)

lemma sliced_homotopy (u : RowsIndex ι₂ (m + 1) M →₀ MvPolynomial ι (MvPolynomial σ ℚ)) :
    u - stepLift e p M (stepProjection e p M u) + stepHomotopy Φ hrow M
        (rowsDifferential Φ o hw ha hb M (stepLift e p M (stepProjection e p M u))) =
      rowsDifferential Φ o hw ha hb M (stepHomotopy Φ hrow M u) +
        stepHomotopy Φ hrow M (rowsDifferential Φ o hw ha hb M u) := by
  refine slices_ext fun ⟨U, z⟩ => ?_
  obtain rfl : z = 0 := Subsingleton.elim _ _
  have hsub : ∀ x x' : RowsIndex ι₂ (m + 1) M →₀ MvPolynomial ι (MvPolynomial σ ℚ),
      slices (x - x') ⟨U, (0 : ι₂ →₀ ℕ)⟩ = slices x ⟨U, 0⟩ - slices x' ⟨U, 0⟩ := fun x x' =>
    Finsupp.ext fun j => by simp [slices_apply]
  simp only [slices_add, hsub, slices_rowsDifferential, slices_stepHomotopy Φ hrow M,
    slices_stepLift Φ hrow M, slices_stepProjection]
  exact sliced_id_sub (α := fun i => rowEntry Φ.right (a i))
    (β := fun i => rowEntry Φ.right (b i)) (firstRowSection Φ hrow)
    (substitutedMap Φ.left M.differential) (fun U => slices u ⟨U, 0⟩) U

lemma stepInclusion_homotopy
    (v : (glue Φ M (koszulFactorization a b s o hw ha hb)).Carrier) :
    v - stepInclusion Φ hw ha hb hrow hp M ((stepHom Φ hw ha hb hrow hp M).1 v) =
      (glue Φ M (koszulFactorization a b s o hw ha hb)).differential
          (stepHomotopyMap Φ hw ha hb hrow M v) +
        stepHomotopyMap Φ hw ha hb hrow M
          ((glue Φ M (koszulFactorization a b s o hw ha hb)).differential v) := by
  rw [stepInclusion, LinearMap.sub_apply, sub_sub_eq_add_sub, add_sub_right_comm]
  exact sliced_homotopy Φ hw ha hb hrow M v

lemma stepInclusion_differential
    (v : (glue (excludedData Φ hw hrow hp) M (excludedRows (o := o) ha hb)).Carrier) :
    (glue Φ M (koszulFactorization a b s o hw ha hb)).differential
        (stepInclusion Φ hw ha hb hrow hp M v) =
      stepInclusion Φ hw ha hb hrow hp M
        ((glue (excludedData Φ hw hrow hp) M (excludedRows (o := o) ha hb)).differential v) := by
  set G := glue Φ M (koszulFactorization a b s o hw ha hb)
  set x := stepInclusion Φ hw ha hb hrow hp M v
  let H : G.Carrier →ₗ[MvPolynomial σ ℚ] G.Carrier := stepHomotopyMap Φ hw ha hb hrow M
  have hP : (stepHom Φ hw ha hb hrow hp M).1 x = v := stepHom_stepInclusion Φ hw ha hb hrow hp M v
  have h1 : x - stepInclusion Φ hw ha hb hrow hp M ((stepHom Φ hw ha hb hrow hp M).1 x) =
      G.differential (H x) + H (G.differential x) :=
    stepInclusion_homotopy Φ hw ha hb hrow hp M x
  have h2 : G.differential x - stepInclusion Φ hw ha hb hrow hp M
        ((stepHom Φ hw ha hb hrow hp M).1 (G.differential x)) =
      G.differential (H (G.differential x)) + H (G.differential (G.differential x)) :=
    stepInclusion_homotopy Φ hw ha hb hrow hp M (G.differential x)
  have hc := LinearMap.congr_fun (stepHom Φ hw ha hb hrow hp M).2.2 x
  simp only [LinearMap.comp_apply, hP] at hc
  rw [hP, sub_self] at h1
  rw [← hc] at h2
  have h3 := congrArg G.differential h1
  simp only [map_zero, map_add, G.differential_sq] at h3
  simp only [G.differential_sq, map_smul] at h2
  linear_combination (norm := abel) h2 - h3

include hs in
/-- Excluding the first join is an isomorphism up to homotopy. -/
lemma isIso_stepHom :
    IsIso ((CategoryTheory.Quotient.functor (homotopic n w)).map
      (stepHom Φ hw ha hb hrow hp M (o := o))) := by
  refine ⟨⟨(CategoryTheory.Quotient.functor _).map
    ⟨stepInclusion Φ hw ha hb hrow hp M, ?_,
      LinearMap.ext fun v => stepInclusion_differential Φ hw ha hb hrow hp M v⟩, ?_, ?_⟩⟩
  · have hL := isHomogeneousMap_stepLift Φ hw ha hb hrow hp M (o := o)
    have hh := (hL.comp (glue Φ M (koszulFactorization a b s o hw ha hb)).differential_isHomogeneous
      ).comp (isHomogeneousMap_stepHomotopy Φ hw ha hb hrow hp hs M : IsHomogeneousMap
          (stepHomotopyMap Φ hw ha hb hrow M) _ _)
    rw [show ((0 : ℤ) + (n + 1) + -(n + 1)) = 0 by ring,
      show ((0 : ZMod 2) + 1 + 1) = 0 by decide] at hh
    exact isHomogeneousMap_sub hL hh
  · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    refine CategoryTheory.Quotient.sound _
      ⟨-stepHomotopyMap Φ hw ha hb hrow M,
        (isHomogeneousMap_stepHomotopy Φ hw ha hb hrow hp hs M : IsHomogeneousMap
            (stepHomotopyMap Φ hw ha hb hrow M) _ _).neg, LinearMap.ext fun v => ?_⟩
    show stepInclusion Φ hw ha hb hrow hp M ((stepHom Φ hw ha hb hrow hp M).1 v) - v = _
    rw [← neg_sub, stepInclusion_homotopy Φ hw ha hb hrow hp M v]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply, map_neg, neg_add]
  · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact congrArg _ (MatrixFactorization.hom_ext
      (LinearMap.ext fun v => stepHom_stepInclusion Φ hw ha hb hrow hp M v))

lemma stepHom_naturality {N : MatrixFactorization n w₁} (f : M ⟶ N) :
    glueHom Φ f (𝟙 (koszulFactorization a b s o hw ha hb)) ≫ stepHom Φ hw ha hb hrow hp N =
      stepHom Φ hw ha hb hrow hp M ≫
        glueHom (excludedData Φ hw hrow hp) f (𝟙 (excludedRows (o := o) ha hb)) := by
  refine MatrixFactorization.hom_ext (LinearMap.ext fun v => slices_ext fun ⟨T, z⟩ => ?_)
  refine (slices_stepProjection N _ T z).trans ?_
  refine Eq.trans ?_ (slices_tensorMap_id (excludedData Φ hw hrow hp)
    (M' := (excludedRows (o := o) ha hb).toGradedFreeModule) f.1 (stepProjection e p M v)
    ⟨T, z⟩).symm
  refine Eq.trans ?_ (congrArg _ (slices_stepProjection M v T z)).symm
  refine Eq.trans ?_ (mapVec_substitutedMap Φ.left (substitution e p) f.1 _)
  exact congrArg (mapVec (substitution e p).toLinearMap) (slices_tensorMap_id Φ
    (M' := (koszulFactorization a b s o hw ha hb).toGradedFreeModule) f.1 v ⟨withRow 0 T, 0⟩)

/-- Excluding the first join, natural in the factorization glued to the rows. -/
def stepIso :
    (glueFunctor Φ).flip.obj
        ((CategoryTheory.Quotient.functor _).obj (koszulFactorization a b s o hw ha hb)) ≅
      (glueFunctor (excludedData Φ hw hrow hp)).flip.obj
        ((CategoryTheory.Quotient.functor _).obj (excludedRows (o := o) ha hb)) :=
  NatIso.ofComponents
    (fun X =>
      @asIso _ _ _ _ ((CategoryTheory.Quotient.functor _).map
        (stepHom Φ hw ha hb hrow hp X.as (o := o)))
        (isIso_stepHom Φ hw ha hb hrow hp hs X.as (o := o)))
    fun {X Y} f => by
      obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
      exact ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
        ((congrArg (CategoryTheory.Quotient.functor _).map
          (stepHom_naturality Φ hw ha hb hrow hp X.as f)).trans
            ((CategoryTheory.Quotient.functor _).map_comp _ _))

end StepIso

section Base

open GradedFreeModule MatrixFactorization

variable {n : ℕ} {σ₂ σ ι κ : Type} [IsEmpty ι] [IsEmpty κ] {w : MvPolynomial σ ℚ}
  {w₂ : MvPolynomial σ₂ ℚ} (Φ : Data n ι w w₂ w)
  (hleft : ∀ i, Φ.left i = C (X i))
  {a b : Fin 0 → MvPolynomial κ (MvPolynomial σ₂ ℚ)} {s : Fin 0 → ℤ}
  (hw : ∑ i, a i * b i = C w₂) (ha : ∀ i, HasTotalDegree (a i) (n + 1 - s i))
  (hb : ∀ i, HasTotalDegree (b i) (n + 1 + s i)) (M : MatrixFactorization n w)

omit [IsEmpty ι] in
include hleft in
lemma subst_left_eq_C (q : MvPolynomial σ ℚ) : subst Φ.left q = C q := by
  induction q using MvPolynomial.induction_on with
  | C r => exact RingHom.congr_fun (Subsingleton.elim ((subst Φ.left).comp C)
      ((C : MvPolynomial σ ℚ →+* MvPolynomial ι (MvPolynomial σ ℚ)).comp C)) r
  | add q q' hq hq' => simp [hq, hq']
  | mul_X q i hq => rw [map_mul, hq, map_mul, ← hleft i]; simp [subst]

omit [IsEmpty ι] in
include hleft in
/-- A map in coordinates, read at the constant coefficients. -/
lemma coeff_substitutedMap {M N : GradedFreeModule σ}
    (F : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier)
    (u : M.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) (j : N.Index) :
    (substitutedMap Φ.left F u j).coeff 0 =
      N.basis.repr (F (M.basis.repr.symm (u.mapRange constantCoeff (map_zero _)))) j := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' =>
    rw [map_add, Finsupp.add_apply, coeff_add, hu, hu', Finsupp.mapRange_add (map_add _), map_add,
      map_add, map_add, Finsupp.add_apply]
  | single i c =>
    simp [substitutedMap, coordinates_apply, subst_left_eq_C Φ hleft, constantCoeff_eq]
    rw [mul_comm, coeff_C_mul, mul_comm]

variable (κ) in
/-- With no rows and no internal variables the indices are those of the factorization. -/
def baseIndex : (Σ _ : RowsIndex κ 0 M, ι →₀ ℕ) ≃ M.Index where
  toFun x := x.1.1
  invFun i := ⟨(i, ⟨∅, 0⟩), 0⟩
  left_inv := by
    rintro ⟨⟨i, ⟨T, z⟩⟩, c⟩
    obtain rfl : T = ∅ := Finset.eq_empty_of_isEmpty T
    obtain rfl : z = 0 := Subsingleton.elim _ _
    obtain rfl : c = 0 := Subsingleton.elim _ _
    rfl
  right_inv _ := rfl

/-- With no rows and no internal variables, gluing changes nothing. -/
def baseLinear :
    (glue Φ M (koszulFactorization a b s 0 hw ha hb)).Carrier ≃ₗ[MvPolynomial σ ℚ] M.Carrier :=
  (glue Φ M (koszulFactorization a b s 0 hw ha hb)).basis.equiv M.basis (baseIndex κ M)

lemma repr_baseLinear (v : RowsIndex κ 0 M →₀ MvPolynomial ι (MvPolynomial σ ℚ)) (j : M.Index) :
    M.basis.repr (baseLinear Φ hw ha hb M v) j = (v (j, ⟨∅, 0⟩)).coeff 0 := by
  classical
  let B : (RowsIndex κ 0 M →₀ MvPolynomial ι (MvPolynomial σ ℚ)) ≃ₗ[MvPolynomial σ ℚ] M.Carrier :=
    (Finsupp.basis fun _ => basisMonomials ι (MvPolynomial σ ℚ)).equiv M.basis (baseIndex κ M)
  show M.basis.repr (B v) j = _
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp [hu, hu']
  | single x c =>
    obtain ⟨i, ⟨T, z⟩⟩ := x
    obtain rfl : T = ∅ := Finset.eq_empty_of_isEmpty T
    obtain rfl : z = 0 := Subsingleton.elim _ _
    rw [MvPolynomial.eq_C_of_isEmpty c]
    have h : Finsupp.single (i, (⟨∅, 0⟩ : Σ _ : Finset (Fin 0), κ →₀ ℕ))
        (C (c.coeff 0) : MvPolynomial ι (MvPolynomial σ ℚ)) = c.coeff 0 •
          (Finsupp.basis fun _ : RowsIndex κ 0 M => basisMonomials ι (MvPolynomial σ ℚ))
            ⟨(i, ⟨∅, 0⟩), 0⟩ := by
      simp [smul_eq_C_mul]
    rw [h, map_smul]
    simp only [B, Module.Basis.equiv_apply]
    by_cases hij : i = j
    · subst hij
      simp [baseIndex, smul_eq_C_mul]
    · simp [baseIndex, hij]

include hleft

/-- The comparison commutes with the differentials. -/
lemma baseLinear_differential (v : RowsIndex κ 0 M →₀ MvPolynomial ι (MvPolynomial σ ℚ)) :
    baseLinear Φ hw ha hb M (rowsDifferential Φ 0 hw ha hb M v) =
      M.differential (baseLinear Φ hw ha hb M v) := by
  classical
  refine M.basis.repr.injective (Finsupp.ext fun j => ?_)
  refine (repr_baseLinear Φ hw ha hb M _ j).trans ?_
  rw [← slices_apply, slices_rowsDifferential]
  simp only [slicedDifferential, Finset.card_empty, pow_zero, one_smul, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero]
  have hv : baseLinear Φ hw ha hb M v =
      M.basis.repr.symm ((slices v ⟨∅, 0⟩).mapRange constantCoeff (map_zero _)) :=
    M.basis.repr.injective <| Finsupp.ext fun k => by
      rw [LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply, slices_apply, constantCoeff_eq]
      exact repr_baseLinear Φ hw ha hb M v k
  rw [hv]
  exact coeff_substitutedMap Φ hleft _ _ j

/-- The comparison is natural. -/
lemma baseLinear_naturality {N : MatrixFactorization n w} (f : M ⟶ N)
    (v : RowsIndex κ 0 M →₀ MvPolynomial ι (MvPolynomial σ ℚ)) :
    baseLinear Φ hw ha hb N (tensorMap Φ.left Φ.right f.1
        (M' := (koszulFactorization a b s 0 hw ha hb).toGradedFreeModule)
        (N' := (koszulFactorization a b s 0 hw ha hb).toGradedFreeModule) LinearMap.id v :
        RowsIndex κ 0 N →₀ MvPolynomial ι (MvPolynomial σ ℚ)) =
      f.1 (baseLinear Φ hw ha hb M v) := by
  classical
  refine N.basis.repr.injective (Finsupp.ext fun j => ?_)
  refine (repr_baseLinear Φ hw ha hb N _ j).trans ?_
  refine (congrArg (coeff 0) (Eq.trans (slices_apply _ _ j).symm (congrArg (· j)
    (slices_tensorMap_id Φ (M' := (koszulFactorization a b s 0 hw ha hb).toGradedFreeModule)
      f.1 v ⟨∅, 0⟩)))).trans ?_
  have hv : baseLinear Φ hw ha hb M v =
      M.basis.repr.symm ((slices v ⟨∅, 0⟩).mapRange constantCoeff (map_zero _)) :=
    M.basis.repr.injective <| Finsupp.ext fun k => by
      rw [LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply, slices_apply, constantCoeff_eq]
      exact repr_baseLinear Φ hw ha hb M v k
  rw [hv]
  exact coeff_substitutedMap Φ hleft _ _ j

omit hleft in
lemma baseIndex_source (z : (glue Φ M (koszulFactorization a b s 0 hw ha hb)).Index) :
    M.parity (baseIndex κ M z) = (glue Φ M (koszulFactorization a b s 0 hw ha hb)).parity z ∧
      M.degree (baseIndex κ M z) =
        (glue Φ M (koszulFactorization a b s 0 hw ha hb)).degree z := by
  obtain ⟨⟨i, ⟨T, z⟩⟩, c⟩ := z
  obtain rfl : T = ∅ := Finset.eq_empty_of_isEmpty T
  obtain rfl : z = 0 := Subsingleton.elim _ _
  obtain rfl : c = 0 := Subsingleton.elim _ _
  constructor
  · show M.parity i = M.parity i + ((∅ : Finset (Fin 0)).card : ZMod 2)
    simp
  · show M.degree i = M.degree i + (0 + ∑ r ∈ (∅ : Finset (Fin 0)), s r +
      2 * ((0 : κ →₀ ℕ).degree : ℤ)) + 2 * ((0 : ι →₀ ℕ).degree : ℤ)
    simp

/-- Gluing to no rows as an isomorphism. -/
def baseIso : glue Φ M (koszulFactorization a b s 0 hw ha hb) ≅ M where
  hom := ⟨(baseLinear Φ hw ha hb M).toLinearMap,
    isHomogeneousMap_basisEquiv _ (fun z => (baseIndex_source Φ hw ha hb M z).1)
      fun z => (baseIndex_source Φ hw ha hb M z).2,
    LinearMap.ext fun v => (baseLinear_differential Φ hleft hw ha hb M v).symm⟩
  inv := ⟨(baseLinear Φ hw ha hb M).symm.toLinearMap,
    isHomogeneousMap_basisEquiv_symm _ (fun z => (baseIndex_source Φ hw ha hb M z).1)
      fun z => (baseIndex_source Φ hw ha hb M z).2,
    LinearMap.ext fun v => (baseLinear Φ hw ha hb M).injective <|
      (baseLinear_differential Φ hleft hw ha hb M _).trans <|
        ((congrArg M.differential ((baseLinear Φ hw ha hb M).apply_symm_apply v)).trans
          ((baseLinear Φ hw ha hb M).apply_symm_apply _).symm)⟩
  hom_inv_id := MatrixFactorization.hom_ext
    (LinearMap.ext fun v => (baseLinear Φ hw ha hb M).symm_apply_apply v)
  inv_hom_id := MatrixFactorization.hom_ext
    (LinearMap.ext fun v => (baseLinear Φ hw ha hb M).apply_symm_apply v)

omit M in
/-- Gluing to no rows is the identity. -/
def baseUnitIso :
    (glueFunctor Φ).flip.obj
        ((CategoryTheory.Quotient.functor _).obj (koszulFactorization a b s 0 hw ha hb)) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun X => (CategoryTheory.Quotient.functor _).mapIso (baseIso Φ hleft hw ha hb X.as))
    fun {X Y} f => by
      obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
      exact ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
        ((congrArg (CategoryTheory.Quotient.functor _).map (MatrixFactorization.hom_ext
          (LinearMap.ext fun v => baseLinear_naturality Φ hleft hw ha hb X.as f v) :
            glueHom Φ f (𝟙 (koszulFactorization a b s 0 hw ha hb)) ≫
                (baseIso Φ hleft hw ha hb Y.as).hom =
              (baseIso Φ hleft hw ha hb X.as).hom ≫ f)).trans
          ((CategoryTheory.Quotient.functor _).map_comp _ _))

end Base

section Unit

open MatrixFactorization

variable {σ σ₂ κ : Type} [IsEmpty κ] {n : ℕ}

/-- Gluing to straight arcs is naturally homotopic to the identity: the Koszul factorization has
one row for each join, whose second column is, after substitution, the difference of the internal
variable of the join and the external variable it replaces, up to a sign. -/
theorem nonempty_glueUnitIso {m : ℕ} {w : MvPolynomial σ ℚ} {w₂ : MvPolynomial σ₂ ℚ}
    (Φ : Data n (Fin m) w w₂ w) (p : Fin m ↪ σ) (hjoin : ∀ j, Φ.left (p j) = X j)
    (hrest : ∀ i, i ∉ Set.range p → Φ.left i = C (X i))
    (a b : Fin m → MvPolynomial σ₂ ℚ) (s : Fin m → ℤ) (hs : ∀ j, s j = 1 - (n : ℤ))
    (hw : ∑ j, (C (a j) : MvPolynomial κ (MvPolynomial σ₂ ℚ)) * C (b j) = C w₂)
    (ha : ∀ j, HasTotalDegree (C (a j) : MvPolynomial κ (MvPolynomial σ₂ ℚ)) (n + 1 - s j))
    (hb : ∀ j, HasTotalDegree (C (b j) : MvPolynomial κ (MvPolynomial σ₂ ℚ)) (n + 1 + s j))
    (hb' : ∀ j, subst Φ.right (b j) = X j - C (X (p j)) ∨
      subst Φ.right (b j) = -(X j - C (X (p j)))) :
    Nonempty ((glueFunctor Φ).flip.obj ((CategoryTheory.Quotient.functor _).obj
        (koszulFactorization (fun j => C (a j)) (fun j => C (b j)) s 0 hw ha hb)) ≅ 𝟭 _) := by
  induction m generalizing w₂ with
  | zero => exact ⟨baseUnitIso Φ (fun i => hrest i fun ⟨j, _⟩ => j.elim0) hw ha hb⟩
  | succ m ih =>
    let e : Option (Fin m) ≃ Fin (m + 1) := (finSuccEquiv m).symm
    let q : MvPolynomial (Fin m) (MvPolynomial σ ℚ) := C (X (p 0))
    have he0 : e none = 0 := finSuccEquiv_symm_none
    have hes : ∀ i, e (some i) = i.succ := fun i => finSuccEquiv_symm_some i
    have hq : HasTotalDegree q 2 := hasTotalDegree_C_of_forall fun c hc => by
      classical
      rw [coeff_X] at hc
      obtain ⟨rfl, -⟩ := (ite_ne_right_iff).1 hc
      simp
    have hpi : ∀ i : Fin (m + 1), substitution e q (X i) =
        if h : i = 0 then q else X (i.pred h) := fun i => by
      induction i using Fin.cases with
      | zero => rw [dif_pos rfl, ← he0, substitution_X_none]
      | succ i =>
        have h := substitution_X_some e q i
        rw [hes] at h
        rw [dif_neg (Fin.succ_ne_zero i), Fin.pred_succ, h]
    have hC : ∀ c, substitution e q (C c) = C c := fun c => (substitution e q).commutes c
    have hrow : (fun i => rowEntry Φ.right (C (b i) : MvPolynomial κ (MvPolynomial σ₂ ℚ))) 0 =
          exclusionForm e q ∨
        (fun i => rowEntry Φ.right (C (b i) : MvPolynomial κ (MvPolynomial σ₂ ℚ))) 0 =
          -exclusionForm e q := by
      simpa [rowEntry, exclusionForm, q, he0, rename_C] using hb' 0
    let A : Fin (m + 1) → MvPolynomial κ (MvPolynomial σ₂ ℚ) := fun j => C (a j)
    let B : Fin (m + 1) → MvPolynomial κ (MvPolynomial σ₂ ℚ) := fun j => C (b j)
    let Φ' : Data n (Fin m) w (restPotential A B) w :=
      excludedData (a := A) (b := B) Φ hw hrow hq
    have hjoin' : ∀ j : Fin m, Φ'.left (((Fin.succEmb m).trans p) j) = X j := fun j => by
      show substitution e q (Φ.left (p j.succ)) = X j
      rw [hjoin, hpi, dif_neg (Fin.succ_ne_zero j), Fin.pred_succ]
    have hrest' : ∀ i, i ∉ Set.range ((Fin.succEmb m).trans p) → Φ'.left i = C (X i) :=
      fun i hi => by
        show substitution e q (Φ.left i) = C (X i)
        by_cases h : i ∈ Set.range p
        · obtain ⟨j, rfl⟩ := h
          induction j using Fin.cases with
          | zero => rw [hjoin, hpi, dif_pos rfl]
          | succ j => exact absurd ⟨j, rfl⟩ hi
        · rw [hrest i h, hC]
    have hb'' : ∀ j : Fin m, subst Φ'.right (b j.succ) = X j - C (X (p j.succ)) ∨
        subst Φ'.right (b j.succ) = -(X j - C (X (p j.succ))) := fun j => by
      show subst (fun i => substitution e q (Φ.right i)) (b j.succ) = _ ∨
        subst (fun i => substitution e q (Φ.right i)) (b j.succ) = _
      rw [← subst_comp_algHom Φ.right (substitution e q) (b j.succ)]
      rcases hb' j.succ with h | h <;> [left; right] <;>
        simp [h, hpi, hC, Fin.succ_ne_zero]
    have hw' : ∑ j : Fin m, (C (a j.succ) : MvPolynomial κ (MvPolynomial σ₂ ℚ)) * C (b j.succ) =
        C (restPotential A B) := sum_rest (a := A) (b := B)
    obtain ⟨i⟩ := ih Φ' ((Fin.succEmb m).trans p) hjoin' hrest' (fun j => a j.succ)
      (fun j => b j.succ) (fun j => s j.succ) (fun j => hs j.succ) hw' (fun j => ha j.succ)
      (fun j => hb j.succ) hb''
    exact ⟨stepIso (a := A) (b := B) Φ hw ha hb hrow hq (hs 0) ≪≫ i⟩

end Unit

end Gluing

end Canon.LinkHomology.KhovanovRozansky
