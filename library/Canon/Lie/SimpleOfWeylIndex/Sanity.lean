import Canon.Lemmas.Lie.HighestWeightMaximalSubmodule
import Canon.Lemmas.Lie.LongestIntegral
import Canon.Lemmas.Lie.Sl2SimpleQuotient
import Canon.Lemmas.Lie.Sl2WeightLattice
import Canon.Lemmas.Lie.Sl3Chevalley
import Canon.Lemmas.Lie.WeylVectorShift
import Canon.Lie.SimpleHighestWeightModule.Sanity
import Canon.Lie.SimpleOfWeylIndex

/-!
# Tests for the simple highest weight modules `L_w^λ`

* A lattice between the root lattice and the weight lattice is stable under the Weyl group, its
  stabiliser `W_ζ` is a subgroup and contains the integral Weyl group of `λ`; a module of the
  class `L_w^λ` is simple, and the class is closed under isomorphism. For `sl₂` its highest
  weight differs from `λ` by a weight.
* For a longest element `w_ζ` of the integral Weyl group, the module `L(μ)` with
  `μ = (w w_ζ)(λ + ρ)`, the irreducible quotient of the Verma module of highest weight `μ - ρ`,
  belongs to `L_w^λ` when it is irreducible, and every module of `L_w^λ` is isomorphic to one of
  these.
* Every linear form has exactly one longest element of its integral Weyl group, so the class
  `L_w^λ` is one isomorphism class.
* In type `A₂`, where the Weyl group is not commutative, with simple roots `α`, `β`, the trivial
  one-dimensional module belongs to `L_w^λ` for `λ = -α` and `w = s_β s_α`: here
  `(w w_ζ) · λ = 0`, while `(w_ζ w) · λ` is not `0`. The Lie algebra `sl₃` has such a base.
* For `sl₂` with `e` a positive root vector, the Weyl group has the two elements `1` and the
  reflection `s`. For the weight lattice, the lattice of the simply connected group, `s` lies in
  `W_ζ` exactly when `2 λ(h)` is an integer; for the root lattice, the lattice of the adjoint
  group, exactly when `λ(h)` is an integer. When `λ(h)` is an
  integer, `w_ζ = s`: the class `L_s^λ` consists of the simple modules with highest weight `λ`
  and `L_1^λ` of those with highest weight `-λ - 2ρ`; for `λ(h) = n` a natural number the first
  have dimension `n + 1` and the second are not finite dimensional. When `λ(h)` is not an
  integer, `w_ζ = 1`: the class `L_1^λ` consists of the simple modules with highest weight `λ`
  and `L_s^λ` of those with highest weight `-λ - 2ρ`. Any two modules of one class are
  isomorphic.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.IsKilling

namespace IsSimpleOfWeylIndexSanity

open LieModule Module UniversalEnvelopingAlgebra

section general

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base) (Λ : AddSubgroup (Dual K H)) (l : Dual K H)

/-- The unit of the Weyl group lies in the stabiliser `W_ζ`, for every lattice. -/
theorem one_mem_weightStabilizer : (1 : (rootSystem H).weylGroup) ∈ weightStabilizer H Λ l := by
  change (1 : (rootSystem H).weylGroup) • l - l ∈ Λ
  rw [one_smul, sub_self]
  exact zero_mem _

/-- For a lattice stable under the Weyl group, the stabiliser `W_ζ` is a subgroup of the Weyl
group: the stabiliser of the class of `λ` modulo the lattice. -/
theorem exists_subgroup_eq_weightStabilizer
    (hΛ : ∀ w : (rootSystem H).weylGroup, ∀ μ ∈ Λ, w • μ ∈ Λ) :
    ∃ S : Subgroup (rootSystem H).weylGroup,
      (S : Set (rootSystem H).weylGroup) = weightStabilizer H Λ l :=
  ⟨{  carrier := weightStabilizer H Λ l
      one_mem' := one_mem_weightStabilizer H Λ l
      mul_mem' := fun {v w} hv hw => by
        change (v * w) • l - l ∈ Λ
        have h : (v * w) • l - l = v • (w • l - l) + (v • l - l) := by
          rw [mul_smul, smul_sub]
          abel
        rw [h]
        exact add_mem (hΛ v _ hw) hv
      inv_mem' := fun {w} hw => by
        change w⁻¹ • l - l ∈ Λ
        have h : w⁻¹ • l - l = -(w⁻¹ • (w • l - l)) := by
          rw [smul_sub, inv_smul_smul, neg_sub]
        rw [h]
        exact neg_mem (hΛ w⁻¹ _ hw) }, rfl⟩

/-- For a lattice that is stable under the Weyl group and contains the roots, the integral Weyl
group of `λ` is contained in the stabiliser `W_ζ`. -/
theorem integralReflectionGroup_subset
    (hΛ : ∀ w : (rootSystem H).weylGroup, ∀ μ ∈ Λ, w • μ ∈ Λ)
    (hroot : ∀ α : H.root, (rootSystem H).root α ∈ Λ) :
    (integralReflectionGroup H l : Set (rootSystem H).weylGroup) ⊆ weightStabilizer H Λ l := by
  obtain ⟨S, hS⟩ := exists_subgroup_eq_weightStabilizer H Λ l hΛ
  rw [← hS]
  refine (Subgroup.closure_le S).2 ?_
  rintro w ⟨α, ⟨n, hn⟩, rfl⟩
  rw [hS]
  change RootPairing.weylGroup.ofIdx (rootSystem H) α • l - l ∈ Λ
  have h1 : RootPairing.weylGroup.ofIdx (rootSystem H) α • l - l =
      (-n : ℤ) • (rootSystem H).root α := by
    change (rootSystem H).reflection α l - l = _
    rw [RootPairing.reflection_apply, sub_sub_cancel_left, neg_smul, neg_inj]
    change l (coroot α.1) • _ = _
    rw [hn, Int.cast_smul_eq_zsmul]
  rw [h1]
  exact zsmul_mem (hroot α) _

/-- The lattice of the simply connected group: the weight lattice. -/
abbrev simplyConnectedLattice : Set.Icc (rootLattice H) (weightLattice H) :=
  ⟨weightLattice H, rootLattice_le_weightLattice H, le_rfl⟩

/-- The lattice of the adjoint group: the root lattice. -/
abbrev adjointLattice : Set.Icc (rootLattice H) (weightLattice H) :=
  ⟨rootLattice H, le_rfl, rootLattice_le_weightLattice H⟩

variable (Λc : Set.Icc (rootLattice H) (weightLattice H))

/-- The lattice of a torus is stable under the Weyl group. -/
theorem smul_mem_lattice (w : (rootSystem H).weylGroup) (μ : Dual K H) (hμ : μ ∈ Λc.1) :
    w • μ ∈ Λc.1 := by
  obtain ⟨w, hw⟩ := w
  induction hw using RootPairing.weylGroup.induction generalizing μ with
  | mem α =>
    obtain ⟨n, hn⟩ := Λc.2.2 hμ α
    change (rootSystem H).reflection α μ ∈ Λc.1
    rw [RootPairing.reflection_apply]
    change μ - μ (coroot α.1) • _ ∈ Λc.1
    rw [hn]
    have he : (n : K) • (rootSystem H).root α = n • (rootSystem H).root α := by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.smul_apply, zsmul_eq_mul, smul_eq_mul]
    exact sub_mem hμ
      (he ▸ zsmul_mem (Λc.2.1 (root_mem_rootLattice H α)) n)
  | one => exact (congrArg (· ∈ Λc.1) (one_smul _ μ)).mpr hμ
  | mul x y hx hy ihx ihy =>
    exact (congrArg (· ∈ Λc.1)
      (mul_smul (⟨x, hx⟩ : (rootSystem H).weylGroup) ⟨y, hy⟩ μ)).mpr (ihx _ (ihy _ hμ))

/-- For the lattice of a torus the integral Weyl group of `λ` lies in the stabiliser `W_ζ`. -/
theorem integralReflectionGroup_subset_weightStabilizer :
    (integralReflectionGroup H l : Set (rootSystem H).weylGroup) ⊆ weightStabilizer H Λc.1 l :=
  integralReflectionGroup_subset H Λc.1 l (smul_mem_lattice H Λc)
    fun α => Λc.2.1 (root_mem_rootLattice H α)

/-- A module of the class `L_w^λ` is simple. -/
theorem isSimpleModule (w : weightStabilizer H Λc.1 l) {M : Type*} [AddCommGroup M]
    [Module (UniversalEnvelopingAlgebra K L) M] (hM : IsSimpleOfWeylIndex H b Λc l w M) :
    IsSimpleModule (UniversalEnvelopingAlgebra K L) M :=
  hM.1

/-- The class `L_w^λ` is closed under isomorphism. -/
theorem of_linearEquiv (w : weightStabilizer H Λc.1 l) {M M' : Type*} [AddCommGroup M]
    [Module (UniversalEnvelopingAlgebra K L) M] [AddCommGroup M']
    [Module (UniversalEnvelopingAlgebra K L) M']
    (φ : M ≃ₗ[UniversalEnvelopingAlgebra K L] M') (hM : IsSimpleOfWeylIndex H b Λc l w M) :
    IsSimpleOfWeylIndex H b Λc l w M' := by
  obtain ⟨hs, w₀, hw₀, v, hv, hn, hh⟩ := hM
  refine ⟨IsSimpleModule.congr φ.symm, w₀, hw₀, φ v, ?_, fun α hα x hx => ?_, fun h => ?_⟩
  · exact fun h0 => hv (φ.injective (h0.trans (map_zero φ).symm))
  · rw [← map_smul, hn α hα x hx, map_zero]
  · rw [← map_smul, hh h, map_smul]

/-- A simple module with a highest weight vector of weight `μ - ρ` is isomorphic to `L(μ)`, the
quotient of the Verma module `M(μ)` by the sum of its proper submodules, when this sum is
proper. -/
theorem nonempty_linearEquiv_shiftedSimpleModule (hne : vermaRadical H b l ≠ ⊤) {M : Type*}
    [AddCommGroup M] [Module (UniversalEnvelopingAlgebra K L) M]
    [IsSimpleModule (UniversalEnvelopingAlgebra K L) M] {v : M} (hv : v ≠ 0)
    (hn : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ι K x • v = 0)
    (hh : ∀ h : H, ι K (h : L) • v =
      algebraMap K (UniversalEnvelopingAlgebra K L) ((l - halfSumPos H b) h) • v) :
    Nonempty (M ≃ₗ[UniversalEnvelopingAlgebra K L] ShiftedSimpleModule H b l) := by
  have hS : ∀ s ∈ ({u | ∃ α : H.root, b.IsPos α ∧ ∃ x ∈ rootSpace H (α.1 : H → K), u = ι K x} ∪
      {u | ∃ h : H, u = ι K (h : L) - algebraMap K _ ((l - halfSumPos H b) h)} :
        Set (UniversalEnvelopingAlgebra K L)), s • v = 0 := by
    rintro s (⟨α, hα, x, hx, rfl⟩ | ⟨h, rfl⟩)
    · exact hn α hα x hx
    · rw [sub_smul, hh, sub_self]
  let φ : ShiftedVermaModule H b l →ₗ[UniversalEnvelopingAlgebra K L] M :=
    Ideal.quotientSpanLift _ v hS
  have hφ : φ (Submodule.Quotient.mk 1) = v :=
    (Ideal.quotientSpanLift_mk _ v hS 1).trans (one_smul _ v)
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    refine (eq_bot_or_eq_top (LinearMap.range φ)).resolve_left fun hbot => hv ?_
    have h1 : v ∈ LinearMap.range φ := ⟨_, hφ⟩
    rwa [hbot, Submodule.mem_bot] at h1
  have hsimple : IsSimpleModule (UniversalEnvelopingAlgebra K L)
      (ShiftedVermaModule H b l ⧸ LinearMap.ker φ) :=
    IsSimpleModule.congr (φ.quotKerEquivOfSurjective hsurj)
  have hker := ShiftedSimpleModuleSanity.eq_vermaRadical_of_isSimpleModule H b l hne _ hsimple
  exact ⟨(φ.quotKerEquivOfSurjective hsurj).symm.trans (Submodule.quotEquivOfEq _ _ hker)⟩

/-- For a longest element `w_ζ` of the integral Weyl group, the module `L((w w_ζ)(λ + ρ))`, of
highest weight `(w w_ζ)(λ + ρ) - ρ`, belongs to the class `L_w^λ` when it is irreducible. -/
theorem shiftedSimpleModule (w : weightStabilizer H Λc.1 l) (w₀ : (rootSystem H).weylGroup)
    (hw₀ : IsLongestIntegral H b l w₀)
    (hne : vermaRadical H b ((w.1 * w₀) • (l + halfSumPos H b)) ≠ ⊤) :
    IsSimpleOfWeylIndex H b Λc l w
      (ShiftedSimpleModule H b ((w.1 * w₀) • (l + halfSumPos H b))) := by
  refine ⟨(ShiftedSimpleModuleSanity.isSimpleModule_iff H b _).2 hne, w₀, hw₀,
    ShiftedSimpleModuleSanity.generator H b _, fun h0 => ?_, fun α hα x hx => ?_, fun h => ?_⟩
  · exact (ShiftedSimpleModuleSanity.vermaRadical_ne_top_iff H b _).1 hne
      ((Submodule.Quotient.mk_eq_zero _).1 h0)
  · exact ShiftedSimpleModuleSanity.ι_smul_generator_of_mem_rootSpace H b _ hα hx
  · rw [ShiftedSimpleModuleSanity.ι_smul_generator H b _ h, algebraMap_smul]

/-- Every module of the class `L_w^λ` is isomorphic to a module `L((w w_ζ)(λ + ρ))`, for a
longest element `w_ζ` of the integral Weyl group: the highest weight vector of the module shows
that this `L` is irreducible. -/
theorem exists_linearEquiv_shiftedSimpleModule (w : weightStabilizer H Λc.1 l) {M : Type*}
    [AddCommGroup M] [Module (UniversalEnvelopingAlgebra K L) M]
    (hM : IsSimpleOfWeylIndex H b Λc l w M) :
    ∃ w₀ : (rootSystem H).weylGroup, IsLongestIntegral H b l w₀ ∧
      Nonempty (M ≃ₗ[UniversalEnvelopingAlgebra K L]
        ShiftedSimpleModule H b ((w.1 * w₀) • (l + halfSumPos H b))) := by
  obtain ⟨hs, w₀, hw₀, v, hv, hn, hh⟩ := hM
  exact ⟨w₀, hw₀, nonempty_linearEquiv_shiftedSimpleModule H b _
    (vermaRadical_ne_top_of_highestWeight H b hv hn hh) hv hn hh⟩

/-- Every linear form has a longest element `w_ζ` of its integral Weyl group. -/
theorem exists_isLongestIntegral :
    ∃ w₀ : (rootSystem H).weylGroup, IsLongestIntegral H b l w₀ :=
  b.exists_mem_closure_forall_not_isPos (IsIntegralRoot H l)

/-- The longest element of the integral Weyl group is unique, for every root system and every
linear form. -/
theorem existsUnique_isLongestIntegral :
    ∃! w₀ : (rootSystem H).weylGroup, IsLongestIntegral H b l w₀ := by
  obtain ⟨w₀, hw₀⟩ := exists_isLongestIntegral H b l
  exact ⟨w₀, hw₀, fun _ h => h.unique hw₀⟩

/-- The class `L_w^λ` is one isomorphism class, for every root system and every linear form: any
two of its modules are isomorphic. -/
theorem nonempty_linearEquiv_of_mem (w : weightStabilizer H Λc.1 l) {M M' : Type*}
    [AddCommGroup M] [Module (UniversalEnvelopingAlgebra K L) M] [AddCommGroup M']
    [Module (UniversalEnvelopingAlgebra K L) M'] (hM : IsSimpleOfWeylIndex H b Λc l w M)
    (hM' : IsSimpleOfWeylIndex H b Λc l w M') :
    Nonempty (M ≃ₗ[UniversalEnvelopingAlgebra K L] M') := by
  obtain ⟨w₁, h₁, ⟨e₁⟩⟩ := exists_linearEquiv_shiftedSimpleModule H b l Λc w hM
  obtain ⟨w₂, h₂, ⟨e₂⟩⟩ := exists_linearEquiv_shiftedSimpleModule H b l Λc w hM'
  obtain rfl := h₁.unique h₂
  exact ⟨e₁.trans e₂.symm⟩

open RootPairing in
/-- In type `A₂`, with simple roots `α` and `β`, the trivial one-dimensional module belongs to
`L_w^λ` for `λ = -α` and `w = s_β s_α`: `w w_ζ = s_α` and `s_α · (-α) = 0`. -/
theorem trivial_of_pair (i j : H.root) (hb : (b.support : Set H.root) = {i, j})
    (hij : (rootSystem H).pairing i j = -1) (hji : (rootSystem H).pairing j i = -1) :
    ∃ w : weightStabilizer H Λc.1 (-(rootSystem H).root i),
      w.1 = weylGroup.ofIdx (rootSystem H) j * weylGroup.ofIdx (rootSystem H) i ∧
      letI : Module (UniversalEnvelopingAlgebra K L) K :=
        Module.compHom K (UniversalEnvelopingAlgebra.lift K (0 : L →ₗ⁅K⁆ K)).toRingHom
      IsSimpleOfWeylIndex H b Λc (-(rootSystem H).root i) w K := by
  have hi : i ∈ b.support := by rw [← Finset.mem_coe, hb]; simp
  set s := weylGroup.ofIdx (rootSystem H) i with hs
  set t := weylGroup.ofIdx (rootSystem H) j with ht
  have hint : ∀ α : H.root, IsIntegralRoot H (-(rootSystem H).root i) α := fun α =>
    neg_mem (root_mem_weightLattice H i) α
  have hgen : ∀ α, weylGroup.ofIdx (rootSystem H) α ∈
      integralReflectionGroup H (-(rootSystem H).root i) :=
    fun α => Subgroup.subset_closure ⟨α, hint α, rfl⟩
  have hwl : (t * s) • (-(rootSystem H).root i) - -(rootSystem H).root i ∈ Λc.1 :=
    sub_mem (smul_mem_lattice H Λc _ _ (Λc.2.1 (neg_mem (root_mem_rootLattice H i))))
      (Λc.2.1 (neg_mem (root_mem_rootLattice H i)))
  refine ⟨⟨t * s, hwl⟩, rfl, ?_⟩
  let ε := UniversalEnvelopingAlgebra.lift K (0 : L →ₗ⁅K⁆ K)
  let : Module (UniversalEnvelopingAlgebra K L) K := Module.compHom K ε.toRingHom
  have hsmul : ∀ (a : UniversalEnvelopingAlgebra K L) (c : K), a • c = ε a * c := fun _ _ => rfl
  have hι : ∀ x : L, ε (ι K x) = 0 := fun x => by
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.zero_apply]
  refine ⟨?_, s * t * s, ⟨mul_mem (mul_mem (hgen i) (hgen j)) (hgen i), fun α _ hα =>
    b.forall_not_isPos_smul_of_pair hb hij hji hα⟩, 1, one_ne_zero, fun α _ x _ => ?_, fun h => ?_⟩
  · refine { exists_pair_ne := ⟨⊥, ⊤, fun e => ?_⟩, eq_bot_or_eq_top := fun N => ?_ }
    · have h1 : (1 : K) ∈ (⊤ : Submodule (UniversalEnvelopingAlgebra K L) K) := Submodule.mem_top
      rw [← e, Submodule.mem_bot] at h1
      exact one_ne_zero h1
    · refine (eq_or_ne N ⊥).imp_right fun hN => eq_top_iff.2 fun c _ => ?_
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
      have hc : c = algebraMap K (UniversalEnvelopingAlgebra K L) (c / v) • v := by
        rw [hsmul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
          div_mul_cancel₀ c hv0]
      rw [hc]
      exact N.smul_mem _ hv
  · rw [hsmul, hι, zero_mul]
  · have hss : ∀ a : H.root, weylGroup.ofIdx (rootSystem H) a *
        weylGroup.ofIdx (rootSystem H) a = 1 := fun a => weylGroup_ext _ fun μ => by
      rw [mul_smul, one_smul]
      exact (rootSystem H).reflection_same a μ
    have e : (t * s * (s * t * s)) • (-(rootSystem H).root i + halfSumPos H b) -
        halfSumPos H b = 0 := by
      have e1 : t * s * (s * t * s) = s := by
        rw [show t * s * (s * t * s) = t * (s * s) * t * s by group, hs, ht, hss, mul_one, hss,
          one_mul]
      rw [e1, neg_add_eq_sub, ← ofIdx_smul_halfSumPos H b hi, ← hs, ← mul_smul, hs, hss,
        one_smul, sub_self]
    rw [hsmul, hsmul, hι, AlgHom.commutes, zero_mul, e, LinearMap.zero_apply, map_zero, zero_mul]

open RootPairing in
/-- In type `A₂`, with simple roots `α`, `β` and `λ = -α`, `w = s_β s_α`, the two orders differ:
`(w₀ w) · λ` is not `0` for any longest element `w₀` of the integral Weyl group. -/
theorem longest_mul_dot_ne_zero (i j : H.root) (hb : (b.support : Set H.root) = {i, j})
    (hij : (rootSystem H).pairing i j = -1) (w₀ : (rootSystem H).weylGroup)
    (hw₀ : IsLongestIntegral H b (-(rootSystem H).root i) w₀) :
    (w₀ * (weylGroup.ofIdx (rootSystem H) j * weylGroup.ofIdx (rootSystem H) i)) •
        (-(rootSystem H).root i + halfSumPos H b) - halfSumPos H b ≠ 0 := by
  intro e
  have hi : i ∈ b.support := by rw [← Finset.mem_coe, hb]; simp
  have hj : j ∈ b.support := by rw [← Finset.mem_coe, hb]; simp
  have hinv : w₀ • halfSumPos H b = -halfSumPos H b :=
    smul_halfSumPos_eq_neg H b fun α hα =>
      hw₀.2 α (neg_mem (root_mem_weightLattice H i) α) hα
  have hss : weylGroup.ofIdx (rootSystem H) i • weylGroup.ofIdx (rootSystem H) i •
      halfSumPos H b = halfSumPos H b := (rootSystem H).reflection_same i _
  rw [neg_add_eq_sub, ← ofIdx_smul_halfSumPos H b hi, mul_smul, mul_smul, hss,
    ofIdx_smul_halfSumPos H b hj, sub_eq_zero] at e
  have hneg : halfSumPos H b - (rootSystem H).root j = -halfSumPos H b :=
    smul_left_cancel w₀ (e.trans (by rw [smul_neg, hinv, neg_neg]))
  have hroot : (rootSystem H).root j = (2 : K) • halfSumPos H b := by
    rw [sub_eq_iff_eq_add] at hneg
    rw [two_smul]
    linear_combination (norm := module) -hneg
  have hs := congrArg (weylGroup.ofIdx (rootSystem H) i • ·) hroot
  change (rootSystem H).reflection i _ = (rootSystem H).reflection i _ at hs
  rw [map_smul, show (rootSystem H).reflection i (halfSumPos H b) = _ from
    ofIdx_smul_halfSumPos H b hi, smul_sub, ← hroot, reflection_apply_root] at hs
  have hji2 : ((rootSystem H).pairing j i - 2) • (rootSystem H).root i = 0 := by
    linear_combination (norm := module) -hs
  have h2 : (rootSystem H).pairing j i = 2 :=
    sub_eq_zero.1 ((smul_eq_zero.1 hji2).resolve_right ((rootSystem H).ne_zero i))
  have hle := b.pairingIn_le_zero_of_ne (i := j) (j := i) (by
    rintro rfl
    rw [(rootSystem H).pairing_same] at hij
    exact absurd hij (by norm_num)) hj hi
  have h2' : (rootSystem H).pairingIn ℤ j i = 2 := by
    apply FaithfulSMul.algebraMap_injective ℤ K
    rw [RootPairing.algebraMap_pairingIn, h2, map_ofNat]
  omega

/-- The Lie algebra `sl₃` has a base of two simple roots with both pairings `-1`, so the
statement on type `A₂` is not empty: for some simple roots `α`, `β` the trivial module belongs to
`L_w^λ` for `λ = -α` and `w = s_β s_α`. -/
theorem exists_trivial_sl3 :
    ∃ (i : Sl3Chevalley.cartan.root)
      (w : weightStabilizer Sl3Chevalley.cartan (weightLattice Sl3Chevalley.cartan)
        (-(rootSystem Sl3Chevalley.cartan).root i)),
      letI : Module (UniversalEnvelopingAlgebra ℚ (LieAlgebra.SpecialLinear.sl (Fin 3) ℚ)) ℚ :=
        Module.compHom ℚ (UniversalEnvelopingAlgebra.lift ℚ
          (0 : LieAlgebra.SpecialLinear.sl (Fin 3) ℚ →ₗ⁅ℚ⁆ ℚ)).toRingHom
      IsSimpleOfWeylIndex Sl3Chevalley.cartan Sl3Chevalley.basis.base
        (simplyConnectedLattice Sl3Chevalley.cartan) (-(rootSystem Sl3Chevalley.cartan).root i) w
        ℚ := by
  obtain ⟨i, j, -, hb, hij, hji⟩ := Sl3Chevalley.exists_simpleRoots
  obtain ⟨w, -, hw⟩ := trivial_of_pair Sl3Chevalley.cartan Sl3Chevalley.basis.base
    (simplyConnectedLattice Sl3Chevalley.cartan) i j hb hij hji
  exact ⟨i, w, hw⟩

end general

section sl2

open Sl2Chevalley SpecialLinear Polynomial

variable (K : Type*) [Field K] [CharZero K] (b : (rootSystem (cartan K)).Base)
  (Λ : Set.Icc (rootLattice (cartan K)) (weightLattice (cartan K))) (l : Dual K (cartan K))

/-- For `sl₂`, a root is integral for `λ` exactly when `λ(h)` is an integer. -/
theorem isIntegralRoot_iff (α : (cartan K).root) :
    IsIntegralRoot (cartan K) l α ↔ ∃ n : ℤ, l (hCartan K) = n := by
  unfold IsIntegralRoot
  rw [apply_coroot]
  rcases root_apply_hCartan K α with h | h <;> rw [h]
  · rw [div_self two_ne_zero, one_mul]
  · rw [neg_div, div_self two_ne_zero, neg_one_mul]
    exact ⟨fun ⟨n, hn⟩ => ⟨-n, by rw [Int.cast_neg, ← hn, neg_neg]⟩,
      fun ⟨n, hn⟩ => ⟨-n, by rw [Int.cast_neg, hn]⟩⟩

/-- For `sl₂` with `e` a positive root vector and `λ(h)` an integer, the longest elements of the
integral Weyl group of `λ` are the elements of the Weyl group that act as `-1`: `w_ζ = s`. -/
theorem isLongestIntegral_iff_of_int
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)
    (hl : ∃ n : ℤ, l (hCartan K) = n) (w₀ : (rootSystem (cartan K)).weylGroup) :
    IsLongestIntegral (cartan K) b l w₀ ↔ ∀ μ : Dual K (cartan K), w₀ • μ = -μ := by
  refine (exists_root_apply_two K).elim fun α hα => ?_
  constructor
  · intro hw₀
    refine (weylGroup_smul K w₀).elim (fun h1 => ?_) fun h1 => h1
    have hneg := hw₀.2 α ((isIntegralRoot_iff K l α).2 hl) ((hb α).2 hα)
    have hval : (w₀ • α).1 (hCartan K) = 2 := by
      rw [smul_root_apply_hCartan, h1]
      exact hα
    exact absurd ((hb (w₀ • α)).2 hval) hneg
  · intro h1
    refine ⟨?_, fun β _ hβ hpos => ?_⟩
    · rw [weylGroup_eq_ofIdx K h1 α]
      exact Subgroup.subset_closure ⟨α, (isIntegralRoot_iff K l α).2 hl, rfl⟩
    · have h2 := (hb _).1 hpos
      rw [smul_root_apply_hCartan, h1, LinearMap.neg_apply] at h2
      have h3 : (rootSystem (cartan K)).root β (hCartan K) = 2 := (hb β).1 hβ
      rw [h3] at h2
      norm_num at h2

/-- For `sl₂` with `λ(h)` not an integer, the integral Weyl group of `λ` is trivial and its
longest element is `1`: `w_ζ = 1`. -/
theorem isLongestIntegral_iff_of_not_int (hl : ¬ ∃ n : ℤ, l (hCartan K) = n)
    (w₀ : (rootSystem (cartan K)).weylGroup) :
    IsLongestIntegral (cartan K) b l w₀ ↔ w₀ = 1 := by
  have hempty : {w : (rootSystem (cartan K)).weylGroup | ∃ α : (cartan K).root,
      IsIntegralRoot (cartan K) l α ∧
        w = RootPairing.weylGroup.ofIdx (rootSystem (cartan K)) α} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun w hw =>
      hw.elim fun α hα => hl ((isIntegralRoot_iff K l α).1 hα.1)
  constructor
  · intro hw₀
    have h1 := hw₀.1
    unfold integralReflectionGroup at h1
    rwa [hempty, Subgroup.closure_empty, Subgroup.mem_bot] at h1
  · intro h1
    rw [h1]
    exact ⟨one_mem _, fun α hα => absurd ((isIntegralRoot_iff K l α).1 hα) hl⟩

/-- For `sl₂` and the weight lattice, the lattice of the simply connected group, the reflection
`s` lies in the stabiliser `W_ζ` exactly when `2 λ(h)` is an integer. -/
theorem ofIdx_mem_weightStabilizer_iff (α : (cartan K).root) :
    RootPairing.weylGroup.ofIdx (rootSystem (cartan K)) α ∈
        weightStabilizer (cartan K) (weightLattice (cartan K)) l ↔
      ∃ n : ℤ, 2 * l (hCartan K) = n := by
  change RootPairing.weylGroup.ofIdx (rootSystem (cartan K)) α • l - l ∈
    weightLattice (cartan K) ↔ _
  rw [ofIdx_smul, mem_weightLattice_iff, LinearMap.sub_apply, LinearMap.neg_apply]
  exact ⟨fun ⟨n, hn⟩ => ⟨-n, by rw [Int.cast_neg, ← hn]; ring⟩,
    fun ⟨n, hn⟩ => ⟨-n, by rw [Int.cast_neg, ← hn]; ring⟩⟩

/-- For `sl₂` and the root lattice, the lattice of the adjoint group, the reflection `s` lies in
the stabiliser `W_ζ` exactly when `λ(h)` is an integer. -/
theorem ofIdx_mem_weightStabilizer_rootLattice_iff (α : (cartan K).root) :
    RootPairing.weylGroup.ofIdx (rootSystem (cartan K)) α ∈
        weightStabilizer (cartan K) (rootLattice (cartan K)) l ↔
      ∃ n : ℤ, l (hCartan K) = n := by
  change RootPairing.weylGroup.ofIdx (rootSystem (cartan K)) α • l - l ∈
    rootLattice (cartan K) ↔ _
  rw [ofIdx_smul, mem_rootLattice_iff, LinearMap.sub_apply, LinearMap.neg_apply]
  exact ⟨fun ⟨n, hn⟩ => ⟨-n, by rw [Int.cast_neg]; linear_combination -hn / 2⟩,
    fun ⟨n, hn⟩ => ⟨-n, by rw [Int.cast_neg, hn]; ring⟩⟩

/-- For `sl₂` and a linear form `λ` with `λ(h)` not an integer and `2 λ(h)` an integer, such as
half of the fundamental weight, the stabiliser `W_ζ` is the whole Weyl group for the weight
lattice and is trivial for the root lattice: it depends on the lattice of the group. -/
theorem weightStabilizer_weightLattice_ne_rootLattice (hl : ¬ ∃ n : ℤ, l (hCartan K) = n)
    (hl2 : ∃ n : ℤ, 2 * l (hCartan K) = n) :
    weightStabilizer (cartan K) (weightLattice (cartan K)) l = Set.univ ∧
      weightStabilizer (cartan K) (rootLattice (cartan K)) l = {1} := by
  refine (exists_root_apply_two K).elim fun α _ => ⟨Set.eq_univ_of_forall fun w => ?_,
    Set.eq_singleton_iff_unique_mem.2 ⟨one_mem_weightStabilizer (cartan K) _ l, fun w hw => ?_⟩⟩
  · refine (weylGroup_smul K w).elim (fun h1 => ?_) fun h1 => ?_
    · rw [weylGroup_eq_one K h1]
      exact one_mem_weightStabilizer (cartan K) _ l
    · rw [weylGroup_eq_ofIdx K h1 α]
      exact (ofIdx_mem_weightStabilizer_iff K l α).2 hl2
  · refine (weylGroup_smul K w).elim (fun h1 => weylGroup_eq_one K h1) fun h1 => ?_
    rw [weylGroup_eq_ofIdx K h1 α] at hw
    exact absurd ((ofIdx_mem_weightStabilizer_rootLattice_iff K l α).1 hw) hl

/-- For `sl₂` with `e` a positive root vector, the class `L_w^λ` in terms of the signs by which
`w` and the longest element `w_ζ` act: it consists of the simple modules with a nonzero vector
killed by `e` on which `h` acts by the value at `h` of `(w w_ζ)(λ + ρ) - ρ`. -/
theorem iff_of_smul (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)
    (w : weightStabilizer (cartan K) Λ.1 l) {ε ε₀ : K}
    (hw : ∀ μ : Dual K (cartan K), w.1 • μ = ε • μ) {w₀ : (rootSystem (cartan K)).weylGroup}
    (hw₀ : ∀ μ : Dual K (cartan K), w₀ • μ = ε₀ • μ)
    (hlong : ∀ w₁, IsLongestIntegral (cartan K) b l w₁ ↔ w₁ = w₀) (M : Type*) [AddCommGroup M]
    [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M] :
    IsSimpleOfWeylIndex (cartan K) b Λ l w M ↔
      IsSimpleModule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M ∧
        ∃ v : M, v ≠ 0 ∧ ι K (e K) • v = 0 ∧ ι K (h K) • v =
          algebraMap K (UniversalEnvelopingAlgebra K (sl (Fin 2) K))
            (ε * ε₀ * (l (hCartan K) + 1) - 1) • v := by
  have hwt : ((w.1 * w₀) • (l + halfSumPos (cartan K) b) - halfSumPos (cartan K) b)
      (hCartan K) = ε * ε₀ * (l (hCartan K) + 1) - 1 := by
    have h1 : (w.1 * w₀) • (l + halfSumPos (cartan K) b) =
        ε • ε₀ • (l + halfSumPos (cartan K) b) :=
      (RootPairing.weylGroup_mul_smul _ w.1 w₀ _).trans
        ((congrArg (fun μ => w.1 • μ) (hw₀ _)).trans (hw _))
    rw [h1, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.add_apply, ShiftedVermaModuleSanity.halfSumPos_apply_hCartan K b hb, smul_eq_mul,
      smul_eq_mul, mul_assoc]
  refine (exists_root_apply_two K).elim fun α hα => ?_
  constructor
  · intro hM
    refine hM.2.elim fun w₁ hM₁ => hM₁.2.elim fun v hM₂ => ?_
    have hh := hM₂.2.2 (hCartan K)
    rw [(hlong w₁).1 hM₁.1, hwt] at hh
    exact ⟨hM.1, v, hM₂.1, hM₂.2.1 α ((hb α).2 hα) (e K) (e_mem_rootSpace_of_apply K hα), hh⟩
  · intro hM
    refine hM.2.elim fun v hM₂ => ?_
    refine ⟨hM.1, w₀, (hlong w₀).2 rfl, v, hM₂.1,
      fun β hβ x hx => ι_smul_eq_zero_of_mem_rootSpace K hM₂.2.1 ((hb β).1 hβ) hx,
      ι_cartan_smul K _ ?_⟩
    rw [hwt]
    exact hM₂.2.2

/-- For `sl₂`, an element of the stabiliser `W_ζ` other than `1` acts on the linear forms as
`-1`: it is the reflection `s`. -/
theorem smul_eq_neg_of_ne_one (w : weightStabilizer (cartan K) Λ.1 l) (hw : w.1 ≠ 1)
    (μ : Dual K (cartan K)) : w.1 • μ = (-1 : K) • μ :=
  (weylGroup_smul K w.1).elim (fun h1 => absurd (weylGroup_eq_one K h1) hw)
    fun h1 => (h1 μ).trans (neg_one_smul K μ).symm

/-- For `sl₂` with `e` a positive root vector and `λ(h)` an integer, so that `w_ζ = s`: the class
`L_1^λ` consists of the simple modules of highest weight `s · λ = -λ - 2ρ`, those with a nonzero
vector killed by `e` on which `h` acts by `-λ(h) - 2`. -/
theorem iff_one_of_int (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)
    (hl : ∃ n : ℤ, l (hCartan K) = n) (M : Type*) [AddCommGroup M]
    [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M] :
    IsSimpleOfWeylIndex (cartan K) b Λ l ⟨1, one_mem_weightStabilizer (cartan K) Λ.1 l⟩ M ↔
      IsSimpleModule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M ∧
        ∃ v : M, v ≠ 0 ∧ ι K (e K) • v = 0 ∧ ι K (h K) • v =
          algebraMap K (UniversalEnvelopingAlgebra K (sl (Fin 2) K))
            (-l (hCartan K) - 2) • v := by
  refine (exists_root_apply_two K).elim fun α _ => ?_
  have hc : (1 : K) * -1 * (l (hCartan K) + 1) - 1 = -l (hCartan K) - 2 := by ring
  refine (iff_of_smul K b Λ l hb ⟨1, one_mem_weightStabilizer (cartan K) Λ.1 l⟩
    (fun μ => (one_smul _ μ).trans (one_smul K μ).symm)
    (fun μ => (ofIdx_smul K α μ).trans (neg_one_smul K μ).symm)
    (fun w₁ => (isLongestIntegral_iff_of_int K b l hb hl w₁).trans
      ⟨fun h1 => weylGroup_eq_ofIdx K h1 α, fun h1 μ => by rw [h1]; exact ofIdx_smul K α μ⟩)
    M).trans ?_
  rw [hc]

/-- For `sl₂` with `e` a positive root vector and `λ(h)` an integer, so that `w_ζ = s`: the class
`L_s^λ` consists of the simple modules of highest weight `λ`, those with a nonzero vector killed
by `e` on which `h` acts by `λ(h)`. -/
theorem iff_of_ne_one_of_int (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)
    (hl : ∃ n : ℤ, l (hCartan K) = n) (w : weightStabilizer (cartan K) Λ.1 l) (hw : w.1 ≠ 1)
    (M : Type*) [AddCommGroup M] [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M] :
    IsSimpleOfWeylIndex (cartan K) b Λ l w M ↔
      IsSimpleModule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M ∧
        ∃ v : M, v ≠ 0 ∧ ι K (e K) • v = 0 ∧ ι K (h K) • v =
          algebraMap K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) (l (hCartan K)) • v := by
  refine (exists_root_apply_two K).elim fun α _ => ?_
  have hc : (-1 : K) * -1 * (l (hCartan K) + 1) - 1 = l (hCartan K) := by ring
  refine (iff_of_smul K b Λ l hb w (smul_eq_neg_of_ne_one K Λ l w hw)
    (fun μ => (ofIdx_smul K α μ).trans (neg_one_smul K μ).symm)
    (fun w₁ => (isLongestIntegral_iff_of_int K b l hb hl w₁).trans
      ⟨fun h1 => weylGroup_eq_ofIdx K h1 α, fun h1 μ => by rw [h1]; exact ofIdx_smul K α μ⟩)
    M).trans ?_
  rw [hc]

/-- For `sl₂` with `e` a positive root vector and `λ(h)` not an integer, so that `w_ζ = 1`: the
class `L_1^λ` consists of the simple modules of highest weight `λ`, those with a nonzero vector
killed by `e` on which `h` acts by `λ(h)`. -/
theorem iff_one_of_not_int (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)
    (hl : ¬ ∃ n : ℤ, l (hCartan K) = n) (M : Type*) [AddCommGroup M]
    [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M] :
    IsSimpleOfWeylIndex (cartan K) b Λ l ⟨1, one_mem_weightStabilizer (cartan K) Λ.1 l⟩ M ↔
      IsSimpleModule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M ∧
        ∃ v : M, v ≠ 0 ∧ ι K (e K) • v = 0 ∧ ι K (h K) • v =
          algebraMap K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) (l (hCartan K)) • v := by
  have hc : (1 : K) * 1 * (l (hCartan K) + 1) - 1 = l (hCartan K) := by ring
  refine (iff_of_smul K b Λ l hb ⟨1, one_mem_weightStabilizer (cartan K) Λ.1 l⟩
    (fun μ => (one_smul _ μ).trans (one_smul K μ).symm)
    (fun μ => (one_smul _ μ).trans (one_smul K μ).symm)
    (isLongestIntegral_iff_of_not_int K b l hl) M).trans ?_
  rw [hc]

/-- For `sl₂` with `e` a positive root vector and `λ(h)` not an integer, so that `w_ζ = 1`: the
class `L_s^λ`, for `s` in the stabiliser `W_ζ`, consists of the simple modules of highest weight
`s · λ = -λ - 2ρ`, those with a nonzero vector killed by `e` on which `h` acts by `-λ(h) - 2`. -/
theorem iff_of_ne_one_of_not_int (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)
    (hl : ¬ ∃ n : ℤ, l (hCartan K) = n) (w : weightStabilizer (cartan K) Λ.1 l) (hw : w.1 ≠ 1)
    (M : Type*) [AddCommGroup M] [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M] :
    IsSimpleOfWeylIndex (cartan K) b Λ l w M ↔
      IsSimpleModule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M ∧
        ∃ v : M, v ≠ 0 ∧ ι K (e K) • v = 0 ∧ ι K (h K) • v =
          algebraMap K (UniversalEnvelopingAlgebra K (sl (Fin 2) K))
            (-l (hCartan K) - 2) • v := by
  have hc : (-1 : K) * 1 * (l (hCartan K) + 1) - 1 = -l (hCartan K) - 2 := by ring
  refine (iff_of_smul K b Λ l hb w (smul_eq_neg_of_ne_one K Λ l w hw)
    (fun μ => (one_smul _ μ).trans (one_smul K μ).symm)
    (isLongestIntegral_iff_of_not_int K b l hl) M).trans ?_
  rw [hc]

/-- For `sl₂` with `e` a positive root vector and the root lattice, the lattice of the adjoint
group, when `λ(h)` is not an integer the stabiliser `W_ζ` is trivial and `w_ζ = 1`: every class
`L_w^λ` consists of the simple modules of highest weight `λ`. For the weight lattice and
`2 λ(h)` an integer there is a second class, of the simple modules of highest weight
`-λ - 2ρ`. -/
theorem iff_of_not_int_rootLattice (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)
    (hl : ¬ ∃ n : ℤ, l (hCartan K) = n)
    (w : weightStabilizer (cartan K) (rootLattice (cartan K)) l) (M : Type*) [AddCommGroup M]
    [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M] :
    IsSimpleOfWeylIndex (cartan K) b (adjointLattice (cartan K)) l w M ↔
      IsSimpleModule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M ∧
        ∃ v : M, v ≠ 0 ∧ ι K (e K) • v = 0 ∧ ι K (h K) • v =
          algebraMap K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) (l (hCartan K)) • v := by
  have hw : w.1 = 1 := by
    refine (exists_root_apply_two K).elim fun α _ => ?_
    refine (weylGroup_smul K w.1).elim (fun h1 => weylGroup_eq_one K h1) fun h1 => ?_
    have h2 := w.2
    rw [weylGroup_eq_ofIdx K h1 α] at h2
    exact absurd ((ofIdx_mem_weightStabilizer_rootLattice_iff K l α).1 h2) hl
  obtain ⟨w, hwm⟩ := w
  subst hw
  exact iff_one_of_not_int K b _ l hb hl M

/-- For `sl₂` with `e` a positive root vector, the module `L(μ)`, of highest weight `μ - ρ`, is
simple, and its generator is a nonzero vector killed by `e` on which `h` acts by `μ(h) - 1`. -/
theorem shiftedSimpleModule_highestWeight
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) (μ : Dual K (cartan K)) :
    IsSimpleModule (UniversalEnvelopingAlgebra K (sl (Fin 2) K))
        (ShiftedSimpleModule (cartan K) b μ) ∧
      ∃ v : ShiftedSimpleModule (cartan K) b μ, v ≠ 0 ∧ ι K (e K) • v = 0 ∧ ι K (h K) • v =
        algebraMap K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) (μ (hCartan K) - 1) • v :=
  ⟨ShiftedSimpleModuleSanity.isSimpleModule K b μ hb,
    ShiftedSimpleModuleSanity.generator (cartan K) b μ,
    ShiftedSimpleModuleSanity.generator_ne_zero K b μ hb,
    (exists_root_apply_two K).elim fun α hα =>
      ShiftedSimpleModuleSanity.ι_smul_generator_of_mem_rootSpace (cartan K) b μ ((hb α).2 hα)
        (e_mem_rootSpace_of_apply K hα),
    (ShiftedSimpleModuleSanity.ι_h_smul_generator K b μ hb).trans (algebraMap_smul _ _ _).symm⟩

/-- For `sl₂` with `e` a positive root vector, a simple module with a nonzero vector killed by
`e` on which `h` acts by `μ(h) - 1` is isomorphic to `L(μ)`. -/
theorem nonempty_linearEquiv_of_highestWeight
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) (μ : Dual K (cartan K))
    {M : Type*} [AddCommGroup M] [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M]
    (hM : IsSimpleModule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M ∧
      ∃ v : M, v ≠ 0 ∧ ι K (e K) • v = 0 ∧ ι K (h K) • v =
        algebraMap K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) (μ (hCartan K) - 1) • v) :
    Nonempty (M ≃ₗ[UniversalEnvelopingAlgebra K (sl (Fin 2) K)]
      ShiftedSimpleModule (cartan K) b μ) := by
  have := hM.1
  refine hM.2.elim fun v hv => ?_
  have hval : (μ - halfSumPos (cartan K) b) (hCartan K) = μ (hCartan K) - 1 := by
    rw [LinearMap.sub_apply, ShiftedVermaModuleSanity.halfSumPos_apply_hCartan K b hb]
  refine nonempty_linearEquiv_shiftedSimpleModule (cartan K) b μ
    ((ShiftedSimpleModuleSanity.vermaRadical_ne_top_iff (cartan K) b μ).2
      (ShiftedSimpleModuleSanity.generator_notMem_vermaRadical K b μ hb)) hv.1
    (fun β hβ x hx => ι_smul_eq_zero_of_mem_rootSpace K hv.2.1 ((hb β).1 hβ) hx)
    (ι_cartan_smul K (μ - halfSumPos (cartan K) b) ?_)
  rw [hval]
  exact hv.2.2

/-- For `sl₂` with `e` a positive root vector and `λ(h) = n` a natural number, the modules of the
class `L_s^λ` have dimension `n + 1`: they are the simple modules of highest weight `λ`. -/
theorem finrank_eq_of_ne_one (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)
    (n : ℕ) (hl : l (hCartan K) = n) (w : weightStabilizer (cartan K) Λ.1 l) (hw : w.1 ≠ 1)
    {M : Type*} [AddCommGroup M] [Module K M]
    [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M]
    (hM : IsSimpleOfWeylIndex (cartan K) b Λ l w M) : Module.finrank K M = n + 1 := by
  have h1 := (iff_of_ne_one_of_int K b Λ l hb ⟨n, by rw [hl, Int.cast_natCast]⟩ w hw M).1 hM
  have hval : (l + halfSumPos (cartan K) b) (hCartan K) = n + 1 := by
    rw [LinearMap.add_apply, ShiftedVermaModuleSanity.halfSumPos_apply_hCartan K b hb, hl]
  have hval2 : (l + halfSumPos (cartan K) b) (hCartan K) - 1 = l (hCartan K) := by
    rw [hval, hl, add_sub_cancel_right]
  rw [← hval2] at h1
  refine (nonempty_linearEquiv_of_highestWeight K b hb _ h1).elim fun φ => ?_
  exact (φ.restrictScalars K).finrank_eq.trans
    (ShiftedSimpleModuleSanity.finrank_eq K b _ hb n hval)

/-- For `sl₂` with `e` a positive root vector and `λ(h) = n` a natural number, the modules of the
class `L_1^λ` are not finite dimensional: they are the simple modules of highest weight
`-λ - 2ρ`, which are Verma modules. -/
theorem not_finite_one (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)
    (n : ℕ) (hl : l (hCartan K) = n) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M]
    (hM : IsSimpleOfWeylIndex (cartan K) b Λ l ⟨1, one_mem_weightStabilizer (cartan K) Λ.1 l⟩ M) :
    ¬ Module.Finite K M := by
  have h1 := (iff_one_of_int K b Λ l hb ⟨n, by rw [hl, Int.cast_natCast]⟩ M).1 hM
  have hval : (-(l + halfSumPos (cartan K) b)) (hCartan K) = -(n + 1) := by
    rw [LinearMap.neg_apply, LinearMap.add_apply,
      ShiftedVermaModuleSanity.halfSumPos_apply_hCartan K b hb, hl]
  have hval2 : (-(l + halfSumPos (cartan K) b)) (hCartan K) - 1 = -l (hCartan K) - 2 := by
    rw [hval, hl]
    ring
  rw [← hval2] at h1
  refine (nonempty_linearEquiv_of_highestWeight K b hb _ h1).elim fun φ hfin => ?_
  refine (ShiftedSimpleModuleSanity.not_finite K b _ hb fun j hj => ?_).2
    (Module.Finite.equiv (φ.restrictScalars K))
  rw [hval] at hj
  have h2 : ((n + 1 + (j + 1) : ℕ) : K) = 0 := by
    push_cast
    linear_combination -hj
  exact absurd (Nat.cast_eq_zero.1 h2) (by omega)

/-- For `sl₂` with `e` a positive root vector and `λ(h)` an integer, the class `L_s^λ` contains
`L(λ + ρ)`, the irreducible quotient of the Verma module of highest weight `λ`. -/
theorem shiftedSimpleModule_of_ne_one_of_int
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)
    (hl : ∃ n : ℤ, l (hCartan K) = n) (w : weightStabilizer (cartan K) Λ.1 l) (hw : w.1 ≠ 1) :
    IsSimpleOfWeylIndex (cartan K) b Λ l w
      (ShiftedSimpleModule (cartan K) b (l + halfSumPos (cartan K) b)) := by
  have hval : (l + halfSumPos (cartan K) b) (hCartan K) - 1 = l (hCartan K) := by
    rw [LinearMap.add_apply, ShiftedVermaModuleSanity.halfSumPos_apply_hCartan K b hb,
      add_sub_cancel_right]
  have h1 := shiftedSimpleModule_highestWeight K b hb (l + halfSumPos (cartan K) b)
  rw [hval] at h1
  exact (iff_of_ne_one_of_int K b Λ l hb hl w hw _).2 h1

/-- For `sl₂` with `e` a positive root vector and `λ(h)` an integer, the class `L_1^λ` contains
`L(-(λ + ρ))`, the irreducible quotient of the Verma module of highest weight `-λ - 2ρ`. -/
theorem shiftedSimpleModule_one_of_int
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)
    (hl : ∃ n : ℤ, l (hCartan K) = n) :
    IsSimpleOfWeylIndex (cartan K) b Λ l ⟨1, one_mem_weightStabilizer (cartan K) Λ.1 l⟩
      (ShiftedSimpleModule (cartan K) b (-(l + halfSumPos (cartan K) b))) := by
  have hval : (-(l + halfSumPos (cartan K) b)) (hCartan K) - 1 = -l (hCartan K) - 2 := by
    rw [LinearMap.neg_apply, LinearMap.add_apply,
      ShiftedVermaModuleSanity.halfSumPos_apply_hCartan K b hb]
    ring
  have h1 := shiftedSimpleModule_highestWeight K b hb (-(l + halfSumPos (cartan K) b))
  rw [hval] at h1
  exact (iff_one_of_int K b Λ l hb hl _).2 h1

/-- For `sl₂` with `e` a positive root vector and `λ(h)` not an integer, the class `L_1^λ`
contains `L(λ + ρ)`, the irreducible quotient of the Verma module of highest weight `λ`. -/
theorem shiftedSimpleModule_one_of_not_int
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)
    (hl : ¬ ∃ n : ℤ, l (hCartan K) = n) :
    IsSimpleOfWeylIndex (cartan K) b Λ l ⟨1, one_mem_weightStabilizer (cartan K) Λ.1 l⟩
      (ShiftedSimpleModule (cartan K) b (l + halfSumPos (cartan K) b)) := by
  have hval : (l + halfSumPos (cartan K) b) (hCartan K) - 1 = l (hCartan K) := by
    rw [LinearMap.add_apply, ShiftedVermaModuleSanity.halfSumPos_apply_hCartan K b hb,
      add_sub_cancel_right]
  have h1 := shiftedSimpleModule_highestWeight K b hb (l + halfSumPos (cartan K) b)
  rw [hval] at h1
  exact (iff_one_of_not_int K b Λ l hb hl _).2 h1

/-- For `sl₂` with `e` a positive root vector and the weight lattice, `λ(h)` not an integer and
`2 λ(h)` an integer, the stabiliser `W_ζ` contains an element `s` other than `1`, although the
integral Weyl group is trivial, and the class `L_s^λ` contains `L(-(λ + ρ))`, the irreducible
quotient of the Verma module of highest weight `-λ - 2ρ`. -/
theorem exists_ne_one_of_not_int (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)
    (hl : ¬ ∃ n : ℤ, l (hCartan K) = n) (hl2 : ∃ n : ℤ, 2 * l (hCartan K) = n) :
    ∃ w : weightStabilizer (cartan K) (weightLattice (cartan K)) l, w.1 ≠ 1 ∧
      IsSimpleOfWeylIndex (cartan K) b (simplyConnectedLattice (cartan K)) l w
        (ShiftedSimpleModule (cartan K) b (-(l + halfSumPos (cartan K) b))) := by
  refine (exists_root_apply_two K).elim fun α _ => ?_
  have hval : (-(l + halfSumPos (cartan K) b)) (hCartan K) - 1 = -l (hCartan K) - 2 := by
    rw [LinearMap.neg_apply, LinearMap.add_apply,
      ShiftedVermaModuleSanity.halfSumPos_apply_hCartan K b hb]
    ring
  have h1 := shiftedSimpleModule_highestWeight K b hb (-(l + halfSumPos (cartan K) b))
  rw [hval] at h1
  exact ⟨⟨_, (ofIdx_mem_weightStabilizer_iff K l α).2 hl2⟩, ofIdx_ne_one K α,
    (iff_of_ne_one_of_not_int K b _ l hb hl _ (ofIdx_ne_one K α) _).2 h1⟩

/-- For `sl₂` with `e` a positive root vector and the weight lattice, `λ(h)` not an integer and
`2 λ(h)` an integer, the stabiliser `W_ζ` contains an element `s` other than `1`, and the class
`L_s^λ` consists of the simple modules of highest weight `s · λ = -λ - 2ρ`. -/
theorem exists_ne_one_iff_of_not_int
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)
    (hl : ¬ ∃ n : ℤ, l (hCartan K) = n) (hl2 : ∃ n : ℤ, 2 * l (hCartan K) = n) :
    ∃ w : weightStabilizer (cartan K) (weightLattice (cartan K)) l, w.1 ≠ 1 ∧
      ∀ (M : Type*) [AddCommGroup M] [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M],
      IsSimpleOfWeylIndex (cartan K) b (simplyConnectedLattice (cartan K)) l w M ↔
        IsSimpleModule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M ∧
          ∃ v : M, v ≠ 0 ∧ ι K (e K) • v = 0 ∧ ι K (h K) • v =
            algebraMap K (UniversalEnvelopingAlgebra K (sl (Fin 2) K))
              (-l (hCartan K) - 2) • v :=
  (exists_root_apply_two K).elim fun α _ =>
    ⟨⟨_, (ofIdx_mem_weightStabilizer_iff K l α).2 hl2⟩, ofIdx_ne_one K α, fun M _ _ =>
      iff_of_ne_one_of_not_int K b _ l hb hl _ (ofIdx_ne_one K α) M⟩

/-- For `sl₂` and the weight lattice, when `2 λ(h)` is not an integer the stabiliser `W_ζ` is
trivial. -/
theorem eq_one_of_not_int (hl2 : ¬ ∃ n : ℤ, 2 * l (hCartan K) = n)
    (w : weightStabilizer (cartan K) (weightLattice (cartan K)) l) : w.1 = 1 := by
  refine (exists_root_apply_two K).elim fun α _ => ?_
  refine (weylGroup_smul K w.1).elim (fun h1 => weylGroup_eq_one K h1) fun h1 => ?_
  have h2 := w.2
  rw [weylGroup_eq_ofIdx K h1 α] at h2
  exact absurd ((ofIdx_mem_weightStabilizer_iff K l α).1 h2) hl2

/-- For `sl₂` with `e` a positive root vector, any two modules of the class `L_w^λ` are
isomorphic. -/
theorem nonempty_linearEquiv (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)
    (w : weightStabilizer (cartan K) Λ.1 l) {M M' : Type*} [AddCommGroup M]
    [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M] [AddCommGroup M']
    [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M']
    (hM : IsSimpleOfWeylIndex (cartan K) b Λ l w M)
    (hM' : IsSimpleOfWeylIndex (cartan K) b Λ l w M') :
    Nonempty (M ≃ₗ[UniversalEnvelopingAlgebra K (sl (Fin 2) K)] M') := by
  have key : ∃ c : K,
      (IsSimpleModule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M ∧
        ∃ v : M, v ≠ 0 ∧ ι K (e K) • v = 0 ∧ ι K (h K) • v =
          algebraMap K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) c • v) ∧
      (IsSimpleModule (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M' ∧
        ∃ v : M', v ≠ 0 ∧ ι K (e K) • v = 0 ∧ ι K (h K) • v =
          algebraMap K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) c • v) := by
    by_cases hl : ∃ n : ℤ, l (hCartan K) = n
    · by_cases hw : w.1 = 1
      · obtain ⟨w, hwm⟩ := w
        subst hw
        exact ⟨_, (iff_one_of_int K b Λ l hb hl M).1 hM, (iff_one_of_int K b Λ l hb hl M').1 hM'⟩
      · exact ⟨_, (iff_of_ne_one_of_int K b Λ l hb hl w hw M).1 hM,
          (iff_of_ne_one_of_int K b Λ l hb hl w hw M').1 hM'⟩
    · by_cases hw : w.1 = 1
      · obtain ⟨w, hwm⟩ := w
        subst hw
        exact ⟨_, (iff_one_of_not_int K b Λ l hb hl M).1 hM,
          (iff_one_of_not_int K b Λ l hb hl M').1 hM'⟩
      · exact ⟨_, (iff_of_ne_one_of_not_int K b Λ l hb hl w hw M).1 hM,
          (iff_of_ne_one_of_not_int K b Λ l hb hl w hw M').1 hM'⟩
  refine key.elim fun c hc => ?_
  have hval : ((c + 1) • halfSumPos (cartan K) b) (hCartan K) - 1 = c := by
    rw [LinearMap.smul_apply, ShiftedVermaModuleSanity.halfSumPos_apply_hCartan K b hb,
      smul_eq_mul, mul_one, add_sub_cancel_right]
  have h1 := hc.1
  have h2 := hc.2
  rw [← hval] at h1 h2
  exact (nonempty_linearEquiv_of_highestWeight K b hb _ h1).elim fun φ =>
    (nonempty_linearEquiv_of_highestWeight K b hb _ h2).elim fun ψ => ⟨φ.trans ψ.symm⟩

/-- For `sl₂` with `e` a positive root vector and the lattice of a torus, a module of the class
`L_w^λ` has a highest weight in `λ` plus the weight lattice: its value at `h` differs from
`λ(h)` by an integer, as for the objects of the category `O` of `λ`. -/
theorem exists_highestWeight_sub_eq_int
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)
    (w : weightStabilizer (cartan K) Λ.1 l) {M : Type*} [AddCommGroup M]
    [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M]
    (hM : IsSimpleOfWeylIndex (cartan K) b Λ l w M) :
    ∃ (c : K) (v : M), v ≠ 0 ∧ ι K (e K) • v = 0 ∧
      ι K (h K) • v = algebraMap K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) c • v ∧
      ∃ n : ℤ, c - l (hCartan K) = n := by
  by_cases hl : ∃ n : ℤ, l (hCartan K) = n
  · obtain ⟨m, hm⟩ := hl
    by_cases hw : w.1 = 1
    · obtain ⟨w, hwm⟩ := w
      subst hw
      obtain ⟨-, v, hv⟩ := (iff_one_of_int K b Λ l hb ⟨m, hm⟩ M).1 hM
      exact ⟨_, v, hv.1, hv.2.1, hv.2.2, -2 * m - 2, by rw [hm]; push_cast; ring⟩
    · obtain ⟨-, v, hv⟩ := (iff_of_ne_one_of_int K b Λ l hb ⟨m, hm⟩ w hw M).1 hM
      exact ⟨_, v, hv.1, hv.2.1, hv.2.2, 0, by rw [sub_self, Int.cast_zero]⟩
  · by_cases hw : w.1 = 1
    · obtain ⟨w, hwm⟩ := w
      subst hw
      obtain ⟨-, v, hv⟩ := (iff_one_of_not_int K b Λ l hb hl M).1 hM
      exact ⟨_, v, hv.1, hv.2.1, hv.2.2, 0, by rw [sub_self, Int.cast_zero]⟩
    · obtain ⟨-, v, hv⟩ := (iff_of_ne_one_of_not_int K b Λ l hb hl w hw M).1 hM
      obtain ⟨n, hn⟩ := (mem_weightLattice_iff K _).1 (Λ.2.2 w.2)
      rw [LinearMap.sub_apply, smul_eq_neg_of_ne_one K Λ l w hw, LinearMap.smul_apply,
        smul_eq_mul] at hn
      exact ⟨_, v, hv.1, hv.2.1, hv.2.2, n - 2, by push_cast; linear_combination hn⟩

/-- For `sl₂` and the weight lattice there are, for every natural number `n`, a system of
positive roots, a linear form `λ` and an element `w` other than `1` of the stabiliser `W_ζ` such
that the class `L_w^λ` contains a module of dimension `n + 1`. -/
theorem exists_finrank_eq (n : ℕ) :
    ∃ (b : (rootSystem (cartan K)).Base) (l : Dual K (cartan K))
      (w : weightStabilizer (cartan K) (weightLattice (cartan K)) l), w.1 ≠ 1 ∧
        IsSimpleOfWeylIndex (cartan K) b (simplyConnectedLattice (cartan K)) l w
          (ShiftedSimpleModule (cartan K) b (l + halfSumPos (cartan K) b)) ∧
        Module.finrank K (ShiftedSimpleModule (cartan K) b (l + halfSumPos (cartan K) b)) =
          n + 1 := by
  refine (exists_base_isPos_iff K).elim fun b hb => (exists_root_apply_two K).elim fun α _ => ?_
  have hl : ((n : K) • halfSumPos (cartan K) b) (hCartan K) = n := by
    rw [LinearMap.smul_apply, ShiftedVermaModuleSanity.halfSumPos_apply_hCartan K b hb,
      smul_eq_mul, mul_one]
  have hint : ∃ m : ℤ, ((n : K) • halfSumPos (cartan K) b) (hCartan K) = m :=
    ⟨n, by rw [hl, Int.cast_natCast]⟩
  have hint2 : ∃ m : ℤ, 2 * ((n : K) • halfSumPos (cartan K) b) (hCartan K) = m :=
    ⟨2 * n, by rw [hl]; push_cast; ring⟩
  have hmem := shiftedSimpleModule_of_ne_one_of_int K b (simplyConnectedLattice (cartan K)) _ hb hint
    ⟨_, (ofIdx_mem_weightStabilizer_iff K _ α).2 hint2⟩ (ofIdx_ne_one K α)
  exact ⟨b, _, _, ofIdx_ne_one K α, hmem,
    finrank_eq_of_ne_one K b _ _ hb n hl _ (ofIdx_ne_one K α) hmem⟩

/-- For `sl₂` there are a system of positive roots and a linear form `λ` such that the class
`L_1^λ` contains a module that is not finite dimensional. -/
theorem exists_not_finite :
    ∃ (b : (rootSystem (cartan K)).Base) (l : Dual K (cartan K)),
      IsSimpleOfWeylIndex (cartan K) b Λ l ⟨1, one_mem_weightStabilizer (cartan K) Λ.1 l⟩
          (ShiftedSimpleModule (cartan K) b (-(l + halfSumPos (cartan K) b))) ∧
        ¬ Module.Finite K (ShiftedSimpleModule (cartan K) b (-(l + halfSumPos (cartan K) b))) := by
  refine (exists_base_isPos_iff K).elim fun b hb => ?_
  have hint : ∃ m : ℤ, (0 : Dual K (cartan K)) (hCartan K) = m :=
    ⟨0, by rw [LinearMap.zero_apply, Int.cast_zero]⟩
  have hmem := shiftedSimpleModule_one_of_int K b Λ 0 hb hint
  exact ⟨b, 0, hmem, not_finite_one K b Λ 0 hb 0
    (by rw [LinearMap.zero_apply, Nat.cast_zero]) hmem⟩

end sl2

end IsSimpleOfWeylIndexSanity

end LieAlgebra.IsKilling

end
