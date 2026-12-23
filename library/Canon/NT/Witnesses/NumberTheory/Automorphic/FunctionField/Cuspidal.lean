import Canon.NumberTheory.Automorphic.FunctionField.Cuspidal
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.FieldTheory.RatFunc.AsPolynomial

noncomputable section

open IsDedekindDomain HeightOneSpectrum Topology

open scoped WithZero Polynomial

namespace NT.Witnesses.NumberTheory.Automorphic.FunctionField.Cuspidal

section Local

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- Every local integer of `K_v` is congruent modulo `𝔪_v` to a global integer. -/
theorem exists_valued_sub_lt_one {x : v.adicCompletion K} (hx : Valued.v x ≤ 1) :
    ∃ r : R, Valued.v (x - algebraMap R (v.adicCompletion K) r) < 1 := by
  have hU : IsOpen {y : v.adicCompletion K | Valued.v (x - y) < 1} := by
    have h := (Valued.isOpen_ball (v.adicCompletion K) 1).preimage
      (continuous_const.sub continuous_id : Continuous fun y : v.adicCompletion K => x - y)
    simpa only [Set.preimage_ofPred_eq, Valuation.restrict_lt_one_iff, Pi.sub_apply] using h
  obtain ⟨f, hf⟩ := (denseRange_algebraMap K v).exists_mem_open hU ⟨x, by simp⟩
  have hf1 : Valued.v (x - algebraMap K (v.adicCompletion K) f) < 1 := hf
  have e : ∀ g : K, Valued.v (algebraMap K (v.adicCompletion K) g) = v.valuation K g := by
    intro g
    simp [algebraMap_adicCompletion]
  have hf' : v.valuation K f ≤ 1 := by
    rw [← e, show algebraMap K (v.adicCompletion K) f =
      x - (x - algebraMap K (v.adicCompletion K) f) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hx hf1.le)
  obtain ⟨r, hr⟩ := exists_valuation_sub_lt_of_integer v hf' 1
  refine ⟨r, ?_⟩
  have hr' : Valued.v (algebraMap K (v.adicCompletion K) (algebraMap R K r - f)) < 1 := by
    rw [e]; simpa using hr
  have h2 : algebraMap R (v.adicCompletion K) r =
      algebraMap K (v.adicCompletion K) (algebraMap R K r) := by
    simp [algebraMap_adicCompletion]
  rw [h2, show x - algebraMap K (v.adicCompletion K) (algebraMap R K r) =
    (x - algebraMap K (v.adicCompletion K) f) -
      algebraMap K (v.adicCompletion K) (algebraMap R K r - f) by rw [map_sub]; ring]
  exact (Valuation.map_sub _ _ _).trans_lt (max_lt hf1 hr')

/-- The residue field of `K_v` is a quotient of `R ⧸ v`, so it is finite when `R ⧸ v` is. -/
theorem finite_residueField [Finite (R ⧸ v.asIdeal)] :
    Finite (IsLocalRing.ResidueField (Valued.integer (v.adicCompletion K))) := by
  let φ : R →+* Valued.integer (v.adicCompletion K) :=
    (algebraMap R (v.adicCompletion K)).codRestrict _ fun r => by
      change Valued.v (algebraMap R (v.adicCompletion K) r) ≤ 1
      rw [valuedAdicCompletion_eq_valuation]
      exact v.valuation_le_one r
  let ψ := (IsLocalRing.residue (Valued.integer (v.adicCompletion K))).comp φ
  have hker : ∀ r ∈ v.asIdeal, ψ r = 0 := by
    intro r hr
    refine (IsLocalRing.residue_eq_zero_iff _).2 ?_
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    change Valued.v (algebraMap R (v.adicCompletion K) r) < 1
    rw [valuedAdicCompletion_eq_valuation]
    exact (v.valuation_lt_one_iff_mem r).2 hr
  refine Finite.of_surjective (Ideal.Quotient.lift v.asIdeal ψ hker) ?_
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨r, hr⟩ := exists_valued_sub_lt_one v x.2
  refine ⟨Ideal.Quotient.mk _ r, ?_⟩
  rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  change Valued.v (algebraMap R (v.adicCompletion K) r - x) < 1
  rwa [Valuation.map_sub_swap]

open Valued.integer in
/-- `O_v` is compact when `R ⧸ v` is finite. -/
theorem compactSpace_integer [Finite (R ⧸ v.asIdeal)] :
    CompactSpace (Valued.integer (v.adicCompletion K)) := by
  let _ := Valuation.IsRankOneDiscrete.rankOne
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) (e := 2) one_lt_two
  have : IsDiscreteValuationRing (Valued.integer (v.adicCompletion K)) :=
    inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers K))
  have : CompleteSpace (Valued.integer (v.adicCompletion K)) :=
    (Valued.isClosed_integer _).completeSpace_coe
  rw [compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField]
  exact ⟨inferInstance, inferInstance, finite_residueField v⟩

/-- The local units `O_v^× ≤ K_v^×`: the elements of valuation `1`. -/
def localUnits : Subgroup (v.adicCompletion K)ˣ where
  carrier := {x | Valued.v (x : v.adicCompletion K) = 1}
  mul_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, map_mul] at ha hb ⊢
    rw [ha, hb, one_mul]
  one_mem' := by simp
  inv_mem' ha := by
    simp only [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val, map_inv₀] at ha ⊢
    rw [ha, inv_one]

/-- Membership in `O_v^×` is `|x|_v = 1`. -/
theorem mem_localUnits {x : (v.adicCompletion K)ˣ} :
    x ∈ localUnits v ↔ Valued.v (x : v.adicCompletion K) = 1 := Iff.rfl

/-- `O_v^×` is open in `K_v^×`. -/
theorem isOpen_localUnits :
    IsOpen (localUnits (K := K) v : Set (v.adicCompletion K)ˣ) := by
  have h := (Valued.isOpen_sphere (v.adicCompletion K) (r := 1) one_ne_zero).preimage
    Units.continuous_val
  simp only [Set.preimage_ofPred_eq, Valuation.restrict_eq_one_iff] at h
  exact h

/-- `O_v^×` is compact when `R ⧸ v` is finite. -/
theorem isCompact_localUnits [Finite (R ⧸ v.asIdeal)] :
    IsCompact (localUnits (K := K) v : Set (v.adicCompletion K)ˣ) := by
  have := compactSpace_integer (K := K) v
  rw [Units.isEmbedding_val₀.isCompact_iff]
  have hc : IsCompact (Valued.integer (v.adicCompletion K) : Set (v.adicCompletion K)) :=
    isCompact_iff_compactSpace.2 this
  have hcl : IsClosed {x : v.adicCompletion K | Valued.v x = 1} := by
    have h := Valued.isClosed_sphere (v.adicCompletion K) (1 : MonoidWithZeroHom.ValueGroup₀
      (.ofClass (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)))
    simpa only [Valuation.restrict_eq_one_iff] using h
  have himg : Units.val '' (localUnits (K := K) v : Set (v.adicCompletion K)ˣ) =
      {x : v.adicCompletion K | Valued.v x = 1} := by
    ext x
    refine ⟨?_, fun hx => ⟨Units.mk0 x fun h0 => by simp [h0] at hx, hx, rfl⟩⟩
    rintro ⟨u, hu, rfl⟩
    exact hu
  rw [himg]
  exact hc.of_isClosed_subset hcl fun x hx => (le_of_eq hx : Valued.v x ≤ 1)

end Local

section Polynomial

variable {k : Type*} [Field k] [Finite k]

/-- `k[X] ⧸ v` is finite for every maximal ideal `v` of `k[X]`, `k` finite. -/
theorem finite_quotient (v : HeightOneSpectrum k[X]) : Finite (k[X] ⧸ v.asIdeal) := by
  obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal v.asIdeal).principal
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact v.ne_bot (by simpa using hp)
  have : Module.Finite k (AdjoinRoot p) := (AdjoinRoot.powerBasis hp0).finite
  have : Finite (AdjoinRoot p) := Module.finite_of_finite k
  rw [hp]
  exact this

end Polynomial

section Global

open RestrictedProduct

/-- The place `∞` of `F_2(t)`, seen as the place `s = 0` of `F_2(s)`, `s = 1/t`. -/
def placeInfty : HeightOneSpectrum (ZMod 2)[X] where
  asIdeal := Ideal.span {Polynomial.X}
  isPrime := (Ideal.span_singleton_prime Polynomial.X_ne_zero).2 Polynomial.prime_X
  ne_bot := by simp [Polynomial.X_ne_zero]

/-- `1/t` is transcendental over `F_2`. -/
theorem transcendental_X_inv : Transcendental (ZMod 2) (RatFunc.X⁻¹ : RatFunc (ZMod 2)) :=
  fun h => RatFunc.transcendental_X (IsAlgebraic.inv_iff.1 h)

/-- `t ↦ 1/s`: the embedding of `F_2(t)` into `F_2(s)` along which `K_∞ = F_2((s))`. -/
def invX : RatFunc (ZMod 2) →+* RatFunc (ZMod 2) :=
  RatFunc.liftRingHom (Polynomial.aeval (RatFunc.X⁻¹ : RatFunc (ZMod 2))).toRingHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (transcendental_iff_injective.1 transcendental_X_inv))

/-- The `O_v^×` are open, so the restricted product is a topological group. -/
instance : Fact (∀ v : HeightOneSpectrum (ZMod 2)[X],
    IsOpen (localUnits (K := RatFunc (ZMod 2)) v : Set (v.adicCompletion (RatFunc (ZMod 2)))ˣ)) :=
  ⟨fun v => isOpen_localUnits v⟩

/-- The ideles `G_m(A)` of `F = F_2(t)`: the restricted product of the `K_v^×` over the finite
places `v` of `F_2[t]`, relative to the `O_v^×`, times `K_∞^×`. -/
abbrev Ideles : Type :=
  (Πʳ v : HeightOneSpectrum (ZMod 2)[X], [(v.adicCompletion (RatFunc (ZMod 2)))ˣ,
    localUnits (K := RatFunc (ZMod 2)) v]) × (placeInfty.adicCompletion (RatFunc (ZMod 2)))ˣ

local notation "F" => RatFunc (ZMod 2)

/-- The valuation of `K_v` restricts to that of `F`. -/
theorem valued_algebraMap (v : HeightOneSpectrum (ZMod 2)[X]) (f : F) :
    Valued.v (algebraMap F (v.adicCompletion F) f) = v.valuation F f := by
  simp [algebraMap_adicCompletion]

/-- A nonzero `f ∈ F` is a unit at all but finitely many finite places. -/
theorem eventually_mem_localUnits (f : Fˣ) :
    ∀ᶠ v : HeightOneSpectrum (ZMod 2)[X] in Filter.cofinite,
      Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom f ∈ localUnits (K := F) v := by
  have hfin := (HeightOneSpectrum.Support.finite (ZMod 2)[X] (f : F)).union
    (HeightOneSpectrum.Support.finite (ZMod 2)[X] ((f⁻¹ : Fˣ) : F))
  refine Filter.eventually_cofinite.2 (hfin.subset fun v hv => ?_)
  simp only [Set.mem_ofPred_eq, mem_localUnits, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_coe, valued_algebraMap] at hv
  rcases lt_or_gt_of_ne hv with h | h
  · right
    change 1 < v.valuation F ((f⁻¹ : Fˣ) : F)
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    exact one_lt_inv_iff₀.2 ⟨(map_ne_zero _).2 f.ne_zero |>.bot_lt, h⟩
  · exact Or.inl h

/-- The diagonal embedding `F^× → G_m(A)`. -/
def diag : Fˣ →* Ideles where
  toFun f := (⟨fun v => Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom f,
    eventually_mem_localUnits f⟩, Units.map ((algebraMap F _).comp invX).toMonoidHom f)
  map_one' := Prod.ext (RestrictedProduct.ext _ _ fun v => Units.ext (by simp))
    (Units.ext (by simp))
  map_mul' f g := Prod.ext (RestrictedProduct.ext _ _ fun v => map_mul (Units.map _) f g)
    (Units.ext (by simp))

/-- A unit of `F` integral at every finite place is a unit of `F_2[t]`, hence `1`. -/
theorem eq_one_of_forall_valuation (f : Fˣ)
    (h : ∀ v : HeightOneSpectrum (ZMod 2)[X], v.valuation F f = 1) : f = 1 := by
  obtain ⟨p, hp⟩ := mem_integers_of_valuation_le_one (R := (ZMod 2)[X]) (K := F) (f : F)
    fun v => (h v).le
  obtain ⟨q, hq⟩ := mem_integers_of_valuation_le_one (R := (ZMod 2)[X]) (K := F)
      ((f⁻¹ : Fˣ) : F) fun v => by
    rw [Units.val_inv_eq_inv_val, map_inv₀, h v, inv_one]
  have hpq : p * q = 1 := by
    apply IsFractionRing.injective (ZMod 2)[X] F
    rw [map_mul, hp, hq, map_one, Units.mul_inv]
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.1 (IsUnit.of_mul_eq_one q hpq)
  have hr1 : r = 1 := by
    have : ∀ r : ZMod 2, r ≠ 0 → r = 1 := by decide
    exact this r hr.ne_zero
  ext
  rw [← hp, hr1, map_one, map_one, Units.val_one]

/-- `F^×` is discrete in `G_m(A)`. -/
theorem discreteTopology_diag_range : DiscreteTopology diag.range := by
  refine discreteTopology_of_isOpen_singleton_one ?_
  refine isOpen_induced_iff.2 ⟨Prod.fst ⁻¹' {x | ∀ v, x.1 v ∈ localUnits (K := F) v},
    (isOpen_forall_mem fun v => isOpen_localUnits v).preimage continuous_fst, ?_⟩
  ext ⟨_, f, rfl⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hf
    refine Subtype.ext (show diag f = 1 from ?_)
    rw [eq_one_of_forall_valuation f fun v => ?_, map_one]
    have := hf v
    change Valued.v (algebraMap F (v.adicCompletion F) (f : F)) = 1 at this
    rwa [valued_algebraMap] at this
  · intro hf v
    rw [Subtype.ext_iff] at hf
    change (diag f).1 v ∈ localUnits v
    rw [show diag f = 1 from hf]
    exact one_mem _

/-- The residue fields of `F_2[t]` are finite. -/
instance (v : HeightOneSpectrum (ZMod 2)[X]) : Finite ((ZMod 2)[X] ⧸ v.asIdeal) :=
  finite_quotient v

/-- The level `K = ∏_v O_v^× × O_∞^×`, the integral ideles. -/
def integralIdeles : Subgroup Ideles where
  carrier :=
    {x | (∀ v, x.1 v ∈ localUnits (K := F) v) ∧ x.2 ∈ localUnits (K := F) placeInfty}
  mul_mem' ha hb := ⟨fun v => mul_mem (ha.1 v) (hb.1 v), mul_mem ha.2 hb.2⟩
  one_mem' := ⟨fun v => one_mem (localUnits (K := F) v), one_mem _⟩
  inv_mem' ha := ⟨fun v => inv_mem (ha.1 v), inv_mem ha.2⟩

/-- The level is open. -/
theorem isOpen_integralIdeles : IsOpen (integralIdeles : Set Ideles) :=
  ((isOpen_forall_mem fun v => isOpen_localUnits v).preimage continuous_fst).inter
    ((isOpen_localUnits placeInfty).preimage continuous_snd)

/-- The level is compact. -/
theorem isCompact_integralIdeles : IsCompact (integralIdeles : Set Ideles) := by
  have : ∀ v : HeightOneSpectrum (ZMod 2)[X],
      CompactSpace (localUnits (K := F) v : Set (v.adicCompletion F)ˣ) :=
    fun v => isCompact_iff_compactSpace.1 (isCompact_localUnits v)
  have h : (integralIdeles : Set Ideles) =
      Set.range (structureMap (fun v : HeightOneSpectrum (ZMod 2)[X] =>
        (v.adicCompletion F)ˣ) (fun v => (localUnits (K := F) v : Set _)) Filter.cofinite) ×ˢ
        (localUnits (K := F) placeInfty : Set (placeInfty.adicCompletion F)ˣ) := by
    rw [range_structureMap]
    rfl
  rw [h]
  exact (isCompact_range isEmbedding_structureMap.continuous).prod
    (isCompact_localUnits placeInfty)

/-- The uniformizer `ϖ_∞ = 1/t` at `∞`, as an idele. -/
def uniformizerInfty : Ideles :=
  (1, Units.mk0 (algebraMap F (placeInfty.adicCompletion F) RatFunc.X)
    ((map_ne_zero _).2 RatFunc.X_ne_zero))

/-- Witness, uncited — `G_m` over `F = F_2(t)`: `G(A) = A^×`, `G(F) = F^×` embedded
diagonally, `K_N = O^×` (level `N = ∅`), `Ξ = ϖ_∞^ℤ`, and no proper parabolic (a torus), so
no `U(A)`. -/
def gmQuotient : FunctionField.AutomorphicQuotient Ideles where
  rat := diag.range
  discrete_rat := discreteTopology_diag_range
  level := integralIdeles
  isOpen_level := isOpen_integralIdeles
  isCompact_level := isCompact_integralIdeles
  lattice := Subgroup.zpowers uniformizerInfty
  lattice_le_center := by
    rw [CommGroup.center_eq_top]
    exact le_top
  unipotentRadicals := ∅
  isClosed_unipotentRadical := fun _ h => h.elim
  cocompact_unipotentRadical := fun _ h => h.elim

/-- Witness, uncited — the isogeny `Υ : G_m → G_m`, `x ↦ x²`, on adelic points: continuous,
carrying `F^×` into `F^×` and `Ξ` into `Ξ`. -/
def squareHom : gmQuotient.Hom gmQuotient where
  toMonoidHom := powMonoidHom 2
  continuous_toFun := continuous_pow 2
  map_rat := by
    rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
    exact ⟨f ^ 2, map_pow diag f 2⟩
  map_lattice := by
    change Subgroup.map (powMonoidHom 2) (Subgroup.zpowers uniformizerInfty) ≤
      Subgroup.zpowers uniformizerInfty
    rw [MonoidHom.map_zpowers]
    exact Subgroup.zpowers_le.2 (pow_mem (Subgroup.mem_zpowers _) 2)

end Global

end NT.Witnesses.NumberTheory.Automorphic.FunctionField.Cuspidal
