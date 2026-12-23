/-
The comultiplication of the l-centre in coordinates and the restricted Hopf algebra structure.
-/
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationAntipode
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecializationCharacters
import Canon.Lemmas.RingTheory.HopfSubalgebraRestrict
import Canon.Published3.QuantumGroup.SpecialisationHopf
import Canon.QuantumGroup.DualPoissonGroup.Proofs.LCenterComul
import Canon.RingTheory.HopfAlgebra.RestrictedStructure
import Mathlib.Algebra.Algebra.Subalgebra.MulOpposite

/-!
# The Hopf algebra structure of the l-centre

At a root of unity of odd order `l` the `l`-centre is a Hopf subalgebra of the specialised
De Concini–Kac form. The proofs write its comultiplication in coordinates, as a homomorphism from an
algebra of polynomials to its tensor square. This is the comultiplication of the Hopf algebra
structure that is restricted from the official one of the specialised form.

## Main definitions and results

* `Published3.Links.LCenterHopf.comulAlgHom_eq`: the coproduct of the specialised form.
* `Published3.Links.LCenterHopf.lCenterHopfAlgebra`: the Hopf algebra structure of the `l`-centre.
* `Published3.Links.LCenterHopf.isRestrictedStructure_and_comul_eq`: it is restricted from the
  specialised form, and `QuantumGroup.Uq.lCenterComul` is its comultiplication in coordinates.
-/

noncomputable section

open Coalgebra HopfAlgebra MulOpposite QuantumGroup QuantumGroup.Uq TensorProduct
open deConciniKacSpecialization (E F K)

namespace Published3.Links.LCenterHopf

attribute [local instance] deConciniKacHopfAlgebra

variable {I : Type*} {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}

/-- The coproduct of the specialisation is computed in the generic quantum group. -/
theorem comul_mk {m : ℕ} (u v : Fin m → deConciniKacFormBase k (RootDatum.rootLattice C))
    (x : deConciniKacFormBase k (RootDatum.rootLattice C))
    (h : comul (R := RatFunc k) x.1 = ∑ i, (u i).1 ⊗ₜ (v i).1) :
    comul (R := k) (deConciniKacSpecialization.mk k C ζ x) =
      ∑ i, deConciniKacSpecialization.mk k C ζ (u i) ⊗ₜ
        deConciniKacSpecialization.mk k C ζ (v i) := by
  let := fieldSpecializationAlgebra k k ζ
  have := isScalarTower (laurentSubalgebra k k) (genericParameter k) (RootDatum.rootLattice C)
  have := Subalgebra.flat_of_isDedekindDomain (RatFunc k)
    (deConciniKacForm k k (RootDatum.rootLattice C))
  simp only [← DeConciniKac.toSpecialization_inclusion]
  exact comul_hopfAlgebraOfForm (K := RatFunc k) _ _ _ _ (DeConciniKac.baseChangeEquiv k C ζ) _
    u v h

/-- The antipode of the specialisation is computed in the form. -/
theorem antipode_mk (x : deConciniKacFormBase k (RootDatum.rootLattice C)) :
    antipode k (deConciniKacSpecialization.mk k C ζ x) = deConciniKacSpecialization.mk k C ζ
      (unop (deConciniKacSpecialization.antipodeBase k C x)) := by
  let := fieldSpecializationAlgebra k k ζ
  have := isScalarTower (laurentSubalgebra k k) (genericParameter k) (RootDatum.rootLattice C)
  have := Subalgebra.flat_of_isDedekindDomain (RatFunc k)
    (deConciniKacForm k k (RootDatum.rootLattice C))
  simp only [← DeConciniKac.toSpecialization_inclusion]
  exact antipode_hopfAlgebraOfForm (K := RatFunc k) _ _ _ _ (DeConciniKac.baseChangeEquiv k C ζ)
    (x := x) rfl

/-- The antipode of the generators. -/
theorem antipode_generators :
    (∀ i, antipode k (E k C ζ i) = -(E k C ζ i * K k C ζ (-Finsupp.single i 1))) ∧
      (∀ i, antipode k (F k C ζ i) = -(K k C ζ (Finsupp.single i 1) * F k C ζ i)) ∧
        ∀ μ, antipode k (K k C ζ μ) = K k C ζ (-μ) := by
  refine ⟨fun i => ?_, fun i => ?_, fun μ => ?_⟩
  all_goals refine (antipode_mk _).trans ?_
  · simp only [deConciniKacSpecialization.E, deConciniKacSpecialization.K, ← map_mul, ← map_neg]
    exact congrArg _ (Subtype.ext (congrArg unop (antipode_E i)))
  · simp only [deConciniKacSpecialization.F, deConciniKacSpecialization.K, ← map_mul, ← map_neg]
    exact congrArg _ (Subtype.ext (congrArg unop (antipode_F i)))
  · exact congrArg _ (Subtype.ext (congrArg unop (antipode_K μ)))

/-- The antipode is surjective. -/
theorem antipode_surjective :
    Function.Surjective (antipode k (A := deConciniKacSpecialization k C ζ)) := by
  intro y
  obtain ⟨hK0, hKm⟩ := deConciniKacSpecialization.K_relations k C ζ
  obtain ⟨hE, hF, hK⟩ := antipode_generators (k := k) (C := C) (ζ := ζ)
  have hy : y ∈ (⊤ : Subalgebra k _) := Algebra.mem_top
  rw [← deConciniKacSpecialization.adjoin_eq_top] at hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩ := hy
    · refine ⟨-(K k C ζ (-Finsupp.single i 1) * E k C ζ i), ?_⟩
      simp [antipode_mul_antidistrib, hE, hK, mul_assoc, hKm, hK0]
    · refine ⟨-(F k C ζ i * K k C ζ (Finsupp.single i 1)), ?_⟩
      simp [antipode_mul_antidistrib, hF, hK, ← mul_assoc, hKm, hK0]
    · exact ⟨K k C ζ (-μ), by simp [hK]⟩
  | algebraMap r => exact ⟨r • 1, by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add a b _ _ ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a + b, map_add _ _ _⟩
  | mul a b _ _ ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨b * a, antipode_mul_antidistrib _ _⟩

/-- The antipode carries the centre into itself. -/
theorem antipode_mem_center {a : deConciniKacSpecialization k C ζ}
    (ha : a ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ)) :
    antipode k a ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ) := by
  rw [Subalgebra.mem_center_iff] at ha ⊢
  intro y
  obtain ⟨y, rfl⟩ := antipode_surjective y
  rw [← antipode_mul_antidistrib, ← antipode_mul_antidistrib, ha]

/-- The antipode reverses the bracket of the centre. -/
theorem antipode_centreBracket {a b : deConciniKacSpecialization k C ζ}
    (ha : a ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ))
    (hb : b ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ)) :
    antipode k (centreBracket a b) = centreBracket (antipode k b) (antipode k a) := by
  have h := (isBracket_iff_centrePoisson ⟨a, ha⟩ ⟨b, hb⟩ (centreBracket a b)).2 rfl
  obtain ⟨x, y, z, rfl, rfl, hz, h⟩ := h
  refine (isBracket_iff_centrePoisson ⟨_, antipode_mem_center hb⟩
    ⟨_, antipode_mem_center ha⟩ _).1 ⟨_, _, _, (antipode_mk y).symm, (antipode_mk x).symm,
      (antipode_mk z).symm.trans (congrArg _ hz), ?_⟩
  have h' := congrArg (fun t => unop (deConciniKacSpecialization.antipodeBase k C t)) h
  simp only [map_sub, map_mul, unop_sub, unop_mul, AlgHom.commutes,
    MulOpposite.algebraMap_apply, unop_op] at h'
  rw [h', show deConciniKacSpecialization.antipodeBase k C
    (deConciniKacParameter k (RootDatum.rootLattice C)) =
      op (deConciniKacParameter k (RootDatum.rootLattice C)) from
    unop_injective (Subtype.ext (by
      simp [deConciniKacSpecialization.antipodeBase, deConciniKacParameter])), unop_op, mul_sub,
    sub_mul, Algebra.commutes]
  exact congrArg (· - _) (Subtype.ext (Algebra.commutes (RatFunc.X : RatFunc k) _).symm)

variable [Fintype I] [DecidableEq I] {l : ℕ} {w : List I} (hC : C.IsFiniteType)
  (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hζ : IsPrimitiveRoot (ζ : k) l)

/-- The official coproduct of the specialisation is that of the proofs. -/
theorem comulAlgHom_eq : Bialgebra.comulAlgHom k (deConciniKacSpecialization k C ζ) =
    comulSpec hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ) := by
  refine deConciniKacSpecialization.algHom_ext_generators (fun i => ?_) (fun i => ?_) fun i => ?_
  · refine Eq.trans ?_ (comulSpec_E _ _ i).symm
    let e : deConciniKacFormBase k (RootDatum.rootLattice C) := ⟨_, Checks.IntegralHopf.E_mem _ k i⟩
    refine (comul_mk ![e, 1] ![⟨_, Checks.IntegralHopf.K_mem _ k _⟩, e] e
      (by rw [Fin.sum_univ_two]; exact Uq.comul_E i)).trans ((Fin.sum_univ_two _).trans ?_)
    exact congrArg (fun z => _ + z ⊗ₜ _) (map_one (deConciniKacSpecialization.mk k C ζ))
  · refine Eq.trans ?_ (comulSpec_F _ _ i).symm
    let f : deConciniKacFormBase k (RootDatum.rootLattice C) := ⟨_, Checks.IntegralHopf.F_mem _ k i⟩
    refine (comul_mk ![f, ⟨_, Checks.IntegralHopf.K_mem _ k _⟩] ![1, f] f
      (by rw [Fin.sum_univ_two]; exact Uq.comul_F i)).trans ((Fin.sum_univ_two _).trans ?_)
    exact congrArg (fun z => _ ⊗ₜ z + _) (map_one (deConciniKacSpecialization.mk k C ζ))
  · refine Eq.trans ?_ (comulSpec_K _ _ _).symm
    let t : deConciniKacFormBase k (RootDatum.rootLattice C) :=
      ⟨_, Checks.IntegralHopf.K_mem _ k (Finsupp.single i 1)⟩
    exact (comul_mk ![t] ![t] t (by rw [Fin.sum_univ_one]; exact Uq.comul_K _)).trans
      (Fin.sum_univ_one _)

variable [CharZero k] (hw : C.IsLongestWord w)
include hC hl hodd hd hζ hw

/-- The antipode carries the `l`-centre into itself. -/
theorem antipode_mem_lCenter {x : deConciniKacSpecialization k C ζ}
    (hx : x ∈ deConciniKacSpecialization.lCenter k C ζ w l) :
    antipode k x ∈ deConciniKacSpecialization.lCenter k C ζ w l := by
  obtain ⟨hE, hF, hK⟩ := antipode_generators (k := k) (C := C) (ζ := ζ)
  have hx' := hx
  rw [← range_lCenterHom hC hl hodd hd hζ hw] at hx'
  obtain ⟨f, rfl⟩ := hx'
  set Z := deConciniKacSpecialization.lCenter k C ζ w l
  set e := lCenterHom hC hl hodd hd hζ hw
  have hZ : ∀ (x : deConciniKacSpecialization k C ζ) (μ : I →₀ ℤ) (p : k), x ^ l ∈ Z →
      K k C ζ μ * x = p • (x * K k C ζ μ) → (x * K k C ζ μ) ^ l ∈ Z := fun x μ p hx h => by
    obtain ⟨hK0, hKm⟩ := deConciniKacSpecialization.K_relations k C ζ
    have hpow (n : ℕ) : ∃ c : k, (x * K k C ζ μ) ^ n = c • (x ^ n * K k C ζ (n • μ)) := by
      induction n with
      | zero => exact ⟨1, by simp [hK0]⟩
      | succ n ih =>
        obtain ⟨c, hc⟩ := ih
        refine ⟨c * p ^ n, ?_⟩
        rw [pow_succ', hc, mul_smul_comm, mul_assoc x, ← mul_assoc _ (x ^ n),
          QOscillator.mul_pow_of_mul_eq_smul h, smul_mul_assoc, mul_smul_comm, smul_smul,
          mul_assoc (x ^ n), hKm, ← mul_assoc, ← pow_succ', succ_nsmul']
    obtain ⟨c, hc⟩ := hpow l
    rw [hc]
    refine Z.smul_mem (mul_mem hx ?_) c
    rw [← natCast_zsmul, ← coe_lCenterEquiv_torus hC hl hodd hd hζ hw]
    exact Subtype.property _
  have hpow (x : deConciniKacSpecialization k C ζ) (n : ℕ) :
      antipode k (x ^ n) = antipode k x ^ n :=
    congrArg unop (map_pow (antipodeAlgHomOp k _) x n)
  have hA : (Subalgebra.op Z).comap ((antipodeAlgHomOp k _).comp e) = ⊤ := by
    refine eq_top_of_bracket_closed hC hl hodd hd hζ hw _ (fun f hf g hg => ?_)
      (fun i p hp => ?_) (fun i p hp => ?_) fun μ => ?_
    · change antipode k (e _) ∈ Z
      rw [lCenterHom_bracket, antipode_centreBracket
        (lCenterHom_mem_center hC hl hodd hd hζ hw f) (lCenterHom_mem_center hC hl hodd hd hζ hw g)]
      exact centreBracket_mem_lCenter hC hl hodd hd hζ hw hg hf
    · obtain ⟨c, hc, h, -⟩ := exists_F_pow_eq_smul hC hl hodd hd hζ hw hp
      change antipode k (e _) ∈ Z
      rw [← inv_smul_smul₀ hc (e _), ← h, map_smul, hpow, hE, hodd.neg_pow]
      exact Z.smul_mem (Z.neg_mem (hZ _ _ _ (generator_pow_mem_lCenter hC hl hodd hd hζ hw i).1
        (deConciniKacSpecialization.K_mul_E k C ζ _ _))) _
    · obtain ⟨c, hc, -, h⟩ := exists_F_pow_eq_smul hC hl hodd hd hζ hw hp
      change antipode k (e _) ∈ Z
      rw [← inv_smul_smul₀ hc (e _), ← h, map_smul, hpow, hF, hodd.neg_pow,
        deConciniKacSpecialization.K_mul_F, smul_pow]
      exact Z.smul_mem (Z.neg_mem (Z.smul_mem (hZ _ _ _
        (generator_pow_mem_lCenter hC hl hodd hd hζ hw i).2
        (deConciniKacSpecialization.K_mul_F k C ζ _ _)) _)) _
    · change antipode k (e _) ∈ Z
      rw [lCenterHom_apply, coe_lCenterEquiv_torus, hK, ← smul_neg,
        ← coe_lCenterEquiv_torus hC hl hodd hd hζ hw]
      exact Subtype.property _
  exact (hA.ge Algebra.mem_top : f ∈ _)

omit [CharZero k] in
/-- The inclusion of the tensor square of the coordinates. -/
theorem tensorVal_map (T) : (deConciniKacSpecialization.lCenter k C ζ w l).tensorVal (K := k)
      (TensorProduct.map (lCenterEquiv hC hl hodd hd hζ hw).toLinearMap
        (lCenterEquiv hC hl hodd hd hζ hw).toLinearMap T) =
      Algebra.TensorProduct.map (lCenterHom hC hl hodd hd hζ hw)
        (lCenterHom hC hl hodd hd hζ hw) T := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The coproduct of an element of the `l`-centre. -/
theorem comul_coe_lCenterEquiv (f) :
    comul (R := k) (lCenterEquiv hC hl hodd hd hζ hw f : deConciniKacSpecialization k C ζ) =
      (deConciniKacSpecialization.lCenter k C ζ w l).tensorVal (K := k)
        (TensorProduct.map (lCenterEquiv hC hl hodd hd hζ hw).toLinearMap
          (lCenterEquiv hC hl hodd hd hζ hw).toLinearMap
          (lCenterComul hC hl hodd hd hζ hw f)) := by
  rw [tensorVal_map, map_lCenterComul]
  exact DFunLike.congr_fun (comulAlgHom_eq hC hl hodd hd hζ) _

/-- The coproduct carries the `l`-centre into its tensor square. -/
theorem comul_mem (x : deConciniKacSpecialization.lCenter k C ζ w l) :
    comul (R := k) (x : deConciniKacSpecialization k C ζ) ∈
      ((deConciniKacSpecialization.lCenter k C ζ w l).tensorVal (K := k)).range := by
  obtain ⟨f, rfl⟩ := (lCenterEquiv hC hl hodd hd hζ hw).surjective x
  exact ⟨_, (comul_coe_lCenterEquiv hC hl hodd hd hζ hw f).symm⟩

/-- The Hopf algebra structure of the `l`-centre. -/
@[reducible] def lCenterHopfAlgebra :
    HopfAlgebra k (deConciniKacSpecialization.lCenter k C ζ w l) :=
  (deConciniKacSpecialization.lCenter k C ζ w l).hopfAlgebraOfFractionRing
    (comul_mem hC hl hodd hd hζ hw) (fun _ => ⟨_, rfl⟩) fun x =>
      antipode_mem_lCenter hC hl hodd hd hζ hw x.2

/-- **The `l`-centre.** Its Hopf algebra structure is the restricted one, and the comultiplication
of the proofs is the comultiplication of this structure in coordinates. -/
theorem isRestrictedStructure_and_comul_eq :
    IsRestrictedStructure _ (lCenterHopfAlgebra hC hl hodd hd hζ hw) ∧
      ∀ f, (lCenterHopfAlgebra hC hl hodd hd hζ hw).comul (lCenterEquiv hC hl hodd hd hζ hw f) =
        TensorProduct.map (lCenterEquiv hC hl hodd hd hζ hw).toLinearMap
          (lCenterEquiv hC hl hodd hd hζ hw).toLinearMap (lCenterComul hC hl hodd hd hζ hw f) := by
  let Z := deConciniKacSpecialization.lCenter k C ζ w l
  have hcomul := Z.tensorVal_comulOfFractionRing (K := k) (comul_mem hC hl hodd hd hζ hw)
  refine ⟨?_, fun f => Z.tensorVal_injective (K := k)
    ((hcomul _).trans (comul_coe_lCenterEquiv hC hl hodd hd hζ hw f))⟩
  let i := lCenterHopfAlgebra hC hl hodd hd hζ hw
  refine ⟨BialgHom.ofAlgHom Z.val (AlgHom.ext fun x =>
    (Z.algebraMap_counitOfFractionRing (K := k) (fun _ => ⟨_, rfl⟩) x).symm)
    (AlgHom.ext fun x => Eq.trans ?_ (hcomul x)), fun x => ⟨rfl, rfl⟩⟩
  change Algebra.TensorProduct.map Z.val Z.val
    (Z.comulOfFractionRing (K := k) (comul_mem hC hl hodd hd hζ hw) x) = _
  generalize Z.comulOfFractionRing (K := k) _ x = y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

end Published3.Links.LCenterHopf
