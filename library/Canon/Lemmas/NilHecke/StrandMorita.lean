import Canon.Lemmas.NilHecke.InvariantContraction
import Canon.Lemmas.NilHecke.PresentedMorita
import Canon.Lemmas.NilHecke.StrandAcyclic
import Canon.Lemmas.PDG.Morita.Derived

/-!
# The polynomial module over the p-DG nilHecke algebra

The polynomials in `m + 1` variables, with the differential `D + g` of
`MvPolynomial.staircaseDifferential`, are a p-DG module over `NH_{m+1}`
(`NilHecke.polyModule`). The staircase monomials give a matrix frame (`NilHecke.strandFrame`) of
which it is a generator (`NilHecke.strandGenerator`); for `m + 1 < p` the frame has invertible
rank and the generator is unital (`NilHecke.card_strandFrame_ne_zero`,
`NilHecke.isUnital_strandGenerator`).
-/

noncomputable section

open MvPolynomial Module Finset

namespace NilHecke

universe u

variable {k : Type u} [Field k] (m : ℕ)

/-- The derivation of the polynomials that squares the variables. -/
def squareDerivation :
    Derivation k (MvPolynomial (Fin (m + 1)) k) (MvPolynomial (Fin (m + 1)) k) :=
  mkDerivation k fun i => X i ^ 2

/-- It squares the variables. -/
theorem squareDerivation_X (i : Fin (m + 1)) : squareDerivation (k := k) m (X i) = X i ^ 2 :=
  mkDerivation_X k _ i

/-- Every variable has degree `2`. -/
abbrev strandWeight : Fin (m + 1) → ℤ := fun _ => 2

variable {m}

/-- The staircase differential raises degrees by `2`. -/
theorem staircaseDifferential_isWeightedHomogeneous {P : MvPolynomial (Fin (m + 1)) k} {e : ℤ}
    (hP : IsWeightedHomogeneous (strandWeight m) P e) :
    IsWeightedHomogeneous (strandWeight m) (staircaseDifferential (squareDerivation m) P)
      (e + 2) := by
  classical
  rw [P.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun b hb => ?_
  rw [show monomial b (coeff b P) = coeff b P • monomial b (1 : k) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, staircaseDifferential_monomial
      (squareDerivation_X m)]
  refine Submodule.smul_mem (weightedHomogeneousSubmodule k (strandWeight m) (e + 2)) _ ?_
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  refine (mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial _ _ _ ?_)
  rw [map_add, hP (mem_support_iff.1 hb), Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp

variable {p : ℕ} [CharP k p] [Fact p.Prime]
  {DA : StrandAlgebra k (m + 1) →ₗ[k] StrandAlgebra k (m + 1)}
  (hDA : PDG.IsPDGAlgebra p 2 (strandGrading k (m + 1)) DA)
  (hx : ∀ i, DA (dot k i) = dot k i ^ 2)
  (hu : ∀ j, DA (crossing k j) =
    -(dot k (leftStrand j) * crossing k j) - crossing k j * dot k (rightStrand j))

/-- The derivation of the strand algebra on the presented algebra. -/
def presentedD (DA : StrandAlgebra k (m + 1) →ₗ[k] StrandAlgebra k (m + 1)) :
    NilHeckeAlgebra k m →ₗ[k] NilHeckeAlgebra k m :=
  (strandEquiv k m).toLinearMap ∘ₗ DA ∘ₗ (strandEquiv k m).symm.toLinearMap

omit [CharP k p] [Fact p.Prime] in
include hDA hx hu in
/-- It is the derivation of the presented algebra that squares the dots. -/
theorem presentedD_spec :
    (∀ a b, presentedD DA (a * b) = presentedD DA a * b + a * presentedD DA b) ∧
      (∀ i, presentedD DA (NilHeckeAlgebra.x k i) = NilHeckeAlgebra.x k i ^ 2) ∧
      ∀ j, presentedD DA (NilHeckeAlgebra.u k j) =
        -(NilHeckeAlgebra.x k j.castSucc * NilHeckeAlgebra.u k j) -
          NilHeckeAlgebra.u k j * NilHeckeAlgebra.x k j.succ := by
  refine ⟨fun a b => by simp [presentedD, hDA.leibniz _ _], fun i => ?_, fun j => ?_⟩
  · rw [← strandEquiv_dot]
    simp [presentedD, hx]
  · rw [← strandEquiv_crossing k m j, ← strandEquiv_dot k m, ← strandEquiv_dot k m]
    simp only [presentedD, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      AlgEquiv.symm_apply_apply, hu, map_sub, map_neg, map_mul]
    rfl

/-- The nilHecke algebra as a bundled p-DG algebra. -/
abbrev strandAlg : PDG.Alg k p 2 :=
  ⟨StrandAlgebra k (m + 1), strandGrading k (m + 1), DA, hDA⟩

/-- The action of the strand algebra on polynomials. -/
def polyRep : StrandAlgebra k (m + 1) →ₐ[k] Module.End k (MvPolynomial (Fin (m + 1)) k) :=
  (NilHeckeAlgebra.polynomialRep k m).comp (strandEquiv k m).toAlgHom

/-- An element of degree `d` raises the degrees of polynomials by `d`. -/
theorem polyRep_isWeightedHomogeneous {d e : ℤ} {a : StrandAlgebra k (m + 1)}
    (ha : a ∈ strandGrading k (m + 1) d) {P : MvPolynomial (Fin (m + 1)) k}
    (hP : IsWeightedHomogeneous (strandWeight m) P e) :
    IsWeightedHomogeneous (strandWeight m) (polyRep a P) (e + d) := by
  refine (NilHeckeAlgebra.mem_gradedPart_iff k m d (strandEquiv k m a)).1 ?_ e P hP
  rw [← map_strandGrading]
  exact ⟨a, ha, rfl⟩

/-- The polynomials as a p-DG module over the nilHecke algebra. -/
abbrev polyModule : PDG.Mod (strandAlg hDA) :=
  letI : Module (StrandAlgebra k (m + 1)) (MvPolynomial (Fin (m + 1)) k) :=
    Module.compHom _ (polyRep (k := k) (m := m)).toRingHom
  haveI : IsScalarTower k (StrandAlgebra k (m + 1)) (MvPolynomial (Fin (m + 1)) k) :=
    ⟨fun c a P => LinearMap.congr_fun (map_smul polyRep c a) P⟩
  { carrier := MvPolynomial (Fin (m + 1)) k
    grading := weightedHomogeneousSubmodule k (strandWeight m)
    d := staircaseDifferential (squareDerivation m)
    isInternal :=
      letI := weightedDecomposition k (strandWeight m)
      DirectSum.Decomposition.isInternal _
    smul_mem := fun i j a P ha hP => add_comm j i ▸ polyRep_isWeightedHomogeneous ha hP
    map_mem := fun _ _ hP => staircaseDifferential_isWeightedHomogeneous hP
    leibniz := fun a P => by
      obtain ⟨h1, h2, h3⟩ := presentedD_spec hDA hx hu
      have h := LinearMap.congr_fun
        (NilHeckeAlgebra.commutator_staircaseDifferential_polynomialRep (squareDerivation_X m)
          h1 h2 h3 (strandEquiv k m a)) P
      rw [LinearMap.sub_apply, sub_eq_iff_eq_add] at h
      refine h.trans ?_
      simp only [presentedD, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        AlgEquiv.symm_apply_apply]
      rfl
    pow_eq_zero := staircaseDifferential_pow_char (squareDerivation_X m) p }

variable (m) in
/-- The staircase span. -/
abbrev staircaseSpan (k : Type u) [Field k] : Submodule k (MvPolynomial (Fin (m + 1)) k) :=
  restrictSupport k (staircase m)

omit [CharP k p] [Fact p.Prime] in
/-- The coordinates in the staircase monomials are the coefficients. -/
theorem repr_staircase (w : staircaseSpan m k) (i : staircase m) :
    (basisRestrictSupport k (staircase m)).repr w i =
      coeff (i : Fin (m + 1) →₀ ℕ) (w : MvPolynomial (Fin (m + 1)) k) := rfl

omit [CharP k p] [Fact p.Prime] in
/-- A staircase monomial has the degree of its exponent. -/
theorem basis_isWeightedHomogeneous (l : staircase m) :
    IsWeightedHomogeneous (strandWeight m)
      ((basisRestrictSupport k (staircase m) l : staircaseSpan m k) : MvPolynomial (Fin (m + 1)) k)
      (Finsupp.weight (strandWeight m) (l : Fin (m + 1) →₀ ℕ)) := by
  erw [coe_basisRestrictSupport_staircase]
  exact isWeightedHomogeneous_monomial _ _ _ rfl

omit [CharP k p] [Fact p.Prime] in
/-- A homogeneous vector of the staircase span is a combination of the monomials of that degree. -/
theorem mem_span_staircase_of_isWeightedHomogeneous {w : staircaseSpan m k} {e : ℤ}
    (hw : IsWeightedHomogeneous (strandWeight m) (w : MvPolynomial (Fin (m + 1)) k) e) :
    w ∈ Submodule.span k (basisRestrictSupport k (staircase m) ''
      {i | Finsupp.weight (strandWeight m) (i : Fin (m + 1) →₀ ℕ) = e}) :=
  (Basis.mem_span_image _).2 fun i hi => hw (by
    rw [← repr_staircase]
    exact Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hi))

/-- The staircase exponents are finite in number. -/
instance instFintypeStaircase : Fintype (staircase m) :=
  Fintype.ofBijective
    (fun c => (⟨staircaseExponent m c, staircaseExponent_mem m c⟩ : staircase m))
    ⟨fun _ _ h => staircaseExponent_injective m (congrArg Subtype.val h),
      fun i => (exists_staircaseExponent_eq m i.2).imp fun _ h => Subtype.ext h⟩

omit [CharP k p] [Fact p.Prime] in
include hDA hx hu in
/-- The endomorphisms of the staircase span map into the strand algebra, compatibly with the
differentials and the degrees. -/
theorem exists_strandUnits :
    ∃ j : Module.End k (staircaseSpan m k) →ₐ[k] StrandAlgebra k (m + 1),
      (∀ φ, polyRep (j φ) = staircaseExtension k m φ) ∧
      (∀ φ, DA (j φ) = j ((staircaseDifferential (squareDerivation m)).restrict
          (fun _ => staircaseDifferential_mem (squareDerivation_X m)) * φ -
        φ * (staircaseDifferential (squareDerivation m)).restrict
          (fun _ => staircaseDifferential_mem (squareDerivation_X m)))) ∧
      ∀ i l : staircase m, j (((basisRestrictSupport k (staircase m)).coord l).smulRight
          (basisRestrictSupport k (staircase m) i)) ∈ strandGrading k (m + 1)
        (Finsupp.weight (strandWeight m) (i : Fin (m + 1) →₀ ℕ) -
          Finsupp.weight (strandWeight m) (l : Fin (m + 1) →₀ ℕ)) := by
  obtain ⟨h1, h2, h3⟩ := presentedD_spec hDA hx hu
  obtain ⟨Φ, hΦ, -, hd, hg⟩ :=
    NilHeckeAlgebra.exists_staircase_algHom (squareDerivation_X m) h1 h2 h3
  refine ⟨(strandEquiv k m).symm.toAlgHom.comp Φ, fun φ => ?_, fun φ => ?_, fun i l => ?_⟩
  · rw [← hΦ]
    simp [polyRep]
  · apply (strandEquiv k m).injective
    refine (hd φ).trans ?_
    simp
  · obtain ⟨a, ha, hae⟩ :
        Φ _ ∈ (strandGrading k (m + 1) _).map (strandEquiv k m).toLinearMap :=
      map_strandGrading k m _ ▸ hg (Finsupp.weight (strandWeight m) (i : Fin (m + 1) →₀ ℕ) -
        Finsupp.weight (strandWeight m) (l : Fin (m + 1) →₀ ℕ))
        (((basisRestrictSupport k (staircase m)).coord l).smulRight
        (basisRestrictSupport k (staircase m) i)) fun b hb => by
        classical
        rw [LinearMap.smulRight_apply, Submodule.coe_smul, coe_basisRestrictSupport_staircase]
        rcases eq_or_ne l ⟨b, hb⟩ with rfl | hne
        · exact Submodule.smul_mem (weightedHomogeneousSubmodule k (strandWeight m) _) _
            (isWeightedHomogeneous_monomial (strandWeight m) (i : Fin (m + 1) →₀ ℕ) (1 : k)
              (m := Finsupp.weight (strandWeight m) b + (Finsupp.weight (strandWeight m)
                (i : Fin (m + 1) →₀ ℕ) - Finsupp.weight (strandWeight m) b))
              (add_sub_cancel _ _).symm)
        · have hb' : (⟨monomial b (1 : k),
              (monomial_mem_restrictSupport (R := k)).mpr (Or.inl hb)⟩ :
              restrictSupport k (staircase m)) = basisRestrictSupport k (staircase m) ⟨b, hb⟩ :=
            Subtype.ext (coe_basisRestrictSupport_staircase k m ⟨b, hb⟩).symm
          rw [hb', Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne hne, zero_smul]
          exact isWeightedHomogeneous_zero _ _ _
    rw [AlgHom.comp_apply, ← hae]
    simpa using ha

/-- The matrix frame of the staircase monomials. -/
abbrev strandFrame : PDG.MatrixFrame (strandAlg hDA) where
  U := staircaseSpan m k
  ι := staircase m
  isNonempty := ⟨⟨0, zero_mem_staircase m⟩⟩
  basis := basisRestrictSupport k (staircase m)
  deg i := Finsupp.weight (strandWeight m) (i : Fin (m + 1) →₀ ℕ)
  dU := (staircaseDifferential (squareDerivation m)).restrict
    fun _ => staircaseDifferential_mem (squareDerivation_X m)
  dU_mem l := mem_span_staircase_of_isWeightedHomogeneous <|
    staircaseDifferential_isWeightedHomogeneous <| basis_isWeightedHomogeneous l
  dU_pow := LinearMap.ext fun w => Subtype.ext <| by
    rw [Module.End.pow_restrict, LinearMap.coe_restrict_apply,
      staircaseDifferential_pow_char (squareDerivation_X m) p]
    rfl
  j := (exists_strandUnits hDA hx hu).choose
  j_mem := (exists_strandUnits hDA hx hu).choose_spec.2.2
  j_d := (exists_strandUnits hDA hx hu).choose_spec.2.1

/-- The action of a matrix unit on polynomials. -/
theorem polyRep_strandFrame_j (φ : Module.End k (staircaseSpan m k)) :
    polyRep ((strandFrame hDA hx hu).j φ) = staircaseExtension k m φ :=
  (exists_strandUnits hDA hx hu).choose_spec.1 φ

/-- The polynomials are a generator of the staircase frame. -/
abbrev strandGenerator : (strandFrame hDA hx hu).Generator where
  P := polyModule hDA hx hu
  u := (staircaseSpan m k).subtype
  u_mem l := basis_isWeightedHomogeneous l
  u_d _ := rfl
  i₀ := ⟨0, zero_mem_staircase m⟩
  C := (NilHeckeAlgebra.symmetricMultipliers k m).map (strandEquiv k m).symm.toLinearMap
  units := by
    have h := NilHeckeAlgebra.isUnitsModule_polynomialRep
      (Φ := (strandEquiv k m).toAlgHom.comp (strandFrame hDA hx hu).j)
      (fun φ => polyRep_strandFrame_j hDA hx hu φ) (basisRestrictSupport k (staircase m))
      (i₀ := ⟨0, zero_mem_staircase m⟩)
      (by rw [coe_basisRestrictSupport_staircase]; exact C_1)
    refine ⟨h.equivariant, fun x => ?_, fun a b hab => (strandEquiv k m).injective (h.faithful
      (LinearMap.ext fun P => LinearMap.congr_fun hab P)), ?_, fun x => ?_⟩
    · obtain ⟨a, ha⟩ := h.generated x
      exact ⟨(strandEquiv k m).symm a, by
        refine Eq.trans ?_ ha
        exact congrArg (fun a => NilHeckeAlgebra.polynomialRep k m a _)
          ((strandEquiv k m).apply_symm_apply a)⟩
    · rintro _ ⟨c, hc, rfl⟩ a
      apply (strandEquiv k m).injective
      simpa using (h.central c hc (strandEquiv k m a)).eq
    · obtain ⟨c, hc, hcx⟩ := h.rankOne x
      refine ⟨(strandEquiv k m).symm c, ⟨c, hc, rfl⟩, hcx.trans ?_⟩
      exact congrArg (fun a => NilHeckeAlgebra.polynomialRep k m a _)
        ((strandEquiv k m).apply_symm_apply c).symm

include hx hu in
/-- In fewer than `p` strands the frame has invertible rank. -/
theorem card_strandFrame_ne_zero (hm : m + 1 < p) :
    (Fintype.card (strandFrame hDA hx hu).ι : k) ≠ 0 := by
  have hcard : Fintype.card (staircase m) = (m + 1).factorial :=
    (Fintype.card_congr (Equiv.ofBijective
      (fun c => (⟨staircaseExponent m c, staircaseExponent_mem m c⟩ : staircase m))
      ⟨fun _ _ h => staircaseExponent_injective m (congrArg Subtype.val h),
        fun i => (exists_staircaseExponent_eq m i.2).imp fun _ h => Subtype.ext h⟩)).symm.trans
      (card_staircase m)
  change ((Fintype.card (staircase m) : ℕ) : k) ≠ 0
  rw [hcard, Ne, CharP.cast_eq_zero_iff k p, (Fact.out : p.Prime).dvd_factorial]
  omega

/-- The symmetric polynomial `s` as an equivariant map. -/
def symmetricMap {s : MvPolynomial (Fin (m + 1)) k}
    (hs : s ∈ symmetricSubalgebra (Fin (m + 1)) k) :
    (strandFrame hDA hx hu).maps (polyModule hDA hx hu) :=
  ⟨(LinearMap.mulLeft k s).comp (staircaseSpan m k).subtype, fun e w => by
    change s * (e w : MvPolynomial (Fin (m + 1)) k) = polyRep ((strandFrame hDA hx hu).j e) (s * w)
    rw [polyRep_strandFrame_j, staircaseExtension_mul_symmetric m e s hs,
      staircaseExtension_apply]⟩

/-- An equivariant map is the multiplication by its value at `1`, which is symmetric. -/
theorem exists_eq_symmetricMap (f : (strandFrame hDA hx hu).maps (polyModule hDA hx hu)) :
    ∃ hs : (f.1 ((strandFrame hDA hx hu).basis ⟨0, zero_mem_staircase m⟩) :
        MvPolynomial (Fin (m + 1)) k) ∈ symmetricSubalgebra (Fin (m + 1)) k,
      f = symmetricMap hDA hx hu hs := by
  have h1 : (basisRestrictSupport k (staircase m) ⟨0, zero_mem_staircase m⟩ :
      MvPolynomial (Fin (m + 1)) k) = 1 := by
    rw [coe_basisRestrictSupport_staircase]; exact C_1
  obtain ⟨s, hs, hf⟩ := MvPolynomial.exists_symmetric_of_equivariant
    (basisRestrictSupport k (staircase m)) h1
    (f := (f.1 : staircaseSpan m k →ₗ[k] MvPolynomial (Fin (m + 1)) k))
    fun e w => (f.2 e w).trans (LinearMap.congr_fun (polyRep_strandFrame_j hDA hx hu e) _)
  have h0 := hf (basisRestrictSupport k (staircase m) ⟨0, zero_mem_staircase m⟩)
  rw [h1, mul_one] at h0
  refine ⟨h0.symm ▸ hs, Subtype.ext (LinearMap.ext fun w => ?_)⟩
  exact (hf w).trans (congrArg (· * (w : MvPolynomial (Fin (m + 1)) k)) h0.symm)

omit [Fact p.Prime] [CharP k p] in
/-- The weight of an exponent is twice its degree. -/
theorem weight_eq_two_mul_degree (b : Fin (m + 1) →₀ ℕ) :
    Finsupp.weight (strandWeight m) b = 2 * (b.degree : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp [mul_comm]

/-- In fewer than `p` strands there is a homotopy on the polynomials from the constant term to the
identity that keeps the symmetric ones and lowers degrees by `2 (p - 1)`. -/
theorem exists_symmetric_homotopy (hm : m + 1 < p) :
    ∃ h : Module.End k (MvPolynomial (Fin (m + 1)) k),
      (∀ s ∈ symmetricSubalgebra (Fin (m + 1)) k,
        h s ∈ symmetricSubalgebra (Fin (m + 1)) k) ∧
      (∀ (i : ℤ) Q, IsWeightedHomogeneous (strandWeight m) Q i →
        IsWeightedHomogeneous (strandWeight m) (h Q) (i - ((p : ℤ) - 1) * 2)) ∧
      ∀ Q, ∑ i ∈ range p, ((squareDerivation m).toLinearMap ^ (p - 1 - i))
        (h (((squareDerivation m).toLinearMap ^ i) Q)) = Q - C (constantCoeff Q) := by
  classical
  have hp : p.Prime := Fact.out
  let Dl : Module.End k (MvPolynomial (Fin (m + 1)) k) := (squareDerivation m).toLinearMap
  have hG : IsUnit ((Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin (m + 1))))) : k) := by
    rw [isUnit_iff_ne_zero, Fintype.card_congr Subgroup.topEquiv.toEquiv, Fintype.card_perm,
      Fintype.card_fin, Ne, CharP.cast_eq_zero_iff k p, hp.dvd_factorial]
    omega
  obtain ⟨h, hh, hdeg, hcomm⟩ := exists_invariant_contraction hp (CharP.cast_eq_zero k p)
    (squareDerivation_X m) (⊤ : Subgroup (Equiv.Perm (Fin (m + 1)))) hG
  let e : Module.End k (MvPolynomial (Fin (m + 1)) k) :=
    LinearMap.id - (Algebra.linearMap k _).comp (lcoeff k 0)
  have he (Q : MvPolynomial (Fin (m + 1)) k) : e Q = Q - C (constantCoeff Q) := rfl
  have hcc (Q : MvPolynomial (Fin (m + 1)) k) : constantCoeff (Dl Q) = 0 := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [Dl]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [Dl, squareDerivation_X] at hp ⊢
  have heD (i : ℕ) (Q : MvPolynomial (Fin (m + 1)) k) : (Dl ^ i) (e Q) = e ((Dl ^ i) Q) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, he, he, hcc, map_zero,
        sub_zero, map_sub, show Dl (C _) = 0 from derivation_C _ _, sub_zero]
  refine ⟨e * h, fun s hs => ?_, fun i Q hQ b hb => ?_, fun Q => ?_⟩
  · rw [Module.End.mul_apply, he, ← algebraMap_eq]
    refine sub_mem (fun g => ?_) (Subalgebra.algebraMap_mem _ _)
    rw [← hcomm g trivial, hs g]
  · rw [Module.End.mul_apply, he, coeff_sub, coeff_C] at hb
    obtain ⟨c, hc⟩ : ∃ c, coeff c Q ≠ 0 := exists_coeff_ne_zero fun h0 => hb (by simp [h0])
    have hci := hQ hc
    rw [weight_eq_two_mul_degree] at hci ⊢
    have hd : Q ∈ homogeneousSubmodule (Fin (m + 1)) k c.degree := fun q hq => by
      have hqc := hQ hq
      rw [weight_eq_two_mul_degree] at hqc
      change Finsupp.weight (fun _ => 1) q = _
      rw [← Finsupp.degree_eq_weight_one]
      omega
    have hb0 : b ≠ 0 := fun h0 => hb (by simp [h0, constantCoeff_eq])
    rw [if_neg hb0.symm, sub_zero] at hb
    have hbd : Finsupp.weight (fun _ => (1 : ℕ)) b = c.degree - (p - 1) := hdeg _ _ hd hb
    rw [← Finsupp.degree_eq_weight_one] at hbd
    have hbpos : b.degree ≠ 0 := fun h0 => hb0 ((Finsupp.degree_eq_zero_iff b).1 h0)
    have hp1 := hp.one_le
    have : (b.degree : ℤ) = (c.degree : ℤ) - ((p : ℤ) - 1) := by omega
    linarith
  · simp only [Module.End.mul_apply]
    rw [show ∑ i ∈ range p, (Dl ^ (p - 1 - i)) (e (h ((Dl ^ i) Q))) =
      e (∑ i ∈ range p, (Dl ^ (p - 1 - i)) (h ((Dl ^ i) Q))) by simp only [heD, map_sum],
      hh, he]
    simp

include hx hu in
/-- In fewer than `p` strands the generator is unital: the constants are homotopy equivalent to
the symmetric polynomials. -/
theorem isUnital_strandGenerator (hm : m + 1 < p) :
    (strandGenerator hDA hx hu).IsUnital := by
  obtain ⟨h, hsym, hdeg, hh⟩ := exists_symmetric_homotopy (k := k) hm
  let F := strandFrame hDA hx hu
  let o : staircase m := ⟨0, zero_mem_staircase m⟩
  let ev : F.maps (polyModule hDA hx hu) →ₗ[k] MvPolynomial (Fin (m + 1)) k :=
    (LinearMap.applyₗ (F.basis o)).comp (F.maps (polyModule hDA hx hu)).subtype
  have h1 : (staircaseSpan m k).subtype (F.basis o) = 1 :=
    (coe_basisRestrictSupport_staircase k m o).trans C_1
  have hev : ∀ f, ev f ∈ symmetricSubalgebra (Fin (m + 1)) k := fun f =>
    (exists_eq_symmetricMap hDA hx hu f).1
  have hev' (s) (hs : s ∈ symmetricSubalgebra (Fin (m + 1)) k) :
      ev (symmetricMap hDA hx hu hs) = s := by
    change s * _ = s
    rw [h1, mul_one]
  have hinj : Function.Injective ev := fun f g hfg => by
    obtain ⟨_, hf⟩ := exists_eq_symmetricMap hDA hx hu f
    obtain ⟨_, hg⟩ := exists_eq_symmetricMap hDA hx hu g
    rw [hf, hg]
    exact Subtype.ext (congrArg (fun s => (LinearMap.mulLeft k s).comp
      (staircaseSpan m k).subtype) hfg)
  have hevd (f) : ev (F.mapsD _ f) = (squareDerivation m).toLinearMap (ev f) := by
    obtain ⟨_, hf⟩ := exists_eq_symmetricMap hDA hx hu f
    conv_lhs => rw [hf]
    change staircaseDifferential (squareDerivation m) (ev f * _) -
      ev f * staircaseDifferential (squareDerivation m) _ = squareDerivation m (ev f)
    rw [h1, mul_one]
    simp [staircaseDifferential]
    ring
  have hevpow (i : ℕ) (f) :
      ev ((F.mapsD _ ^ i) f) = ((squareDerivation m).toLinearMap ^ i) (ev f) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', pow_succ', Module.End.mul_apply, hevd, ih]; rfl
  let H : F.maps (polyModule hDA hx hu) →ₗ[k] F.maps (polyModule hDA hx hu) :=
    { toFun := fun f => -symmetricMap hDA hx hu (hsym _ (hev f))
      map_add' := fun f g => hinj (by simp only [map_add, map_neg, hev']; abel)
      map_smul' := fun c f => hinj (by simp only [map_smul, map_neg, hev', RingHom.id_apply,
        smul_neg]) }
  have hu1 : ev (strandGenerator hDA hx hu).uMap = 1 := h1
  refine ⟨(lcoeff k (0 : Fin (m + 1) →₀ ℕ)).comp ev, fun n hn f hf => ?_, fun f => ?_, ?_,
    H, fun i f hf => ?_, fun f => hinj ?_⟩
  · by_contra hne
    have h0 := ((F.mem_mapsGrading _).1 hf o) hne
    exact hn (by simpa [F, o] using h0.symm)
  · change coeff 0 (ev (F.mapsD _ f)) = 0
    rw [show ev (F.mapsD _ f) = squareDerivation m (ev f) from hevd f, ← constantCoeff_eq]
    generalize ev f = Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq, add_zero]
    | mul_X p i hp => simp [squareDerivation_X] at hp ⊢
  · change coeff 0 (ev (strandGenerator hDA hx hu).uMap) = 1
    rw [hu1, coeff_zero_one]
  · refine neg_mem ((F.mem_mapsGrading _).2 fun l => ?_)
    have hw : IsWeightedHomogeneous (strandWeight m) (ev f) i := by
      have h' : ev f ∈ weightedHomogeneousSubmodule k (strandWeight m) (F.deg o + i) :=
        (F.mem_mapsGrading _).1 hf o
      rwa [show F.deg o = 0 from map_zero _, zero_add] at h'
    have := (hdeg i _ hw).mul ((strandGenerator hDA hx hu).u_mem l)
    rw [add_comm (i - ((p : ℤ) - 1) * 2)] at this
    exact this
  · rw [map_sub, map_smul, LinearMap.sum_apply, map_sum, hu1]
    have hsum := hh (ev f)
    rw [← neg_inj, ← sum_neg_distrib] at hsum
    refine Eq.trans ?_ (hsum.symm.trans (sum_congr rfl fun i _ => ?_))
    · rw [neg_sub, LinearMap.comp_apply, lcoeff_apply, ← C_eq_smul_one]
      rfl
    · change _ = ev ((F.mapsD (polyModule hDA hx hu) ^ (p - 1 - i))
        (-symmetricMap hDA hx hu (hsym _ (hev ((F.mapsD (polyModule hDA hx hu) ^ i) f)))))
      rw [hevpow, map_neg, hev', map_neg, hevpow]

end NilHecke
