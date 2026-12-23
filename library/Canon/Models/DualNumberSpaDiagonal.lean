import Canon.AlgebraicGeometry.Adic.PreAdicSpace
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Nilpotent.Basic

noncomputable section
universe u

namespace Canon.Models.DualNumberSpaDiagonal
open CategoryTheory Opposite TopologicalSpace Topology
open scoped TensorProduct
open AlgebraicGeometry

/-- Every element of `R` is a unit or nilpotent. -/
def UnitOrNil (R : Type u) [CommRing R] : Prop :=
  ∀ x : R, IsUnit x ∨ IsNilpotent x

section Ring
variable {R : Type u} [CommRing R]

/-- `x * y` is nilpotent if `x` is. -/
theorem nil_mul {x : R} (y : R) (hx : IsNilpotent x) : IsNilpotent (x * y) := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, by rw [mul_pow, hn, zero_mul]⟩

/-- If `x * u` is nilpotent for a unit `u`, so is `x`. -/
theorem nil_of_mul_unit {x u : R} (hu : IsUnit u) (h : IsNilpotent (x * u)) : IsNilpotent x := by
  have := nil_mul (↑hu.unit⁻¹ : R) h
  rwa [mul_assoc, IsUnit.mul_val_inv, mul_one] at this

/-- In a nontrivial ring whose elements are units or nilpotent, nilpotent means non-unit. -/
theorem UnitOrNil.isNilpotent_iff [Nontrivial R] (hR : UnitOrNil R) (x : R) :
    IsNilpotent x ↔ ¬ IsUnit x :=
  ⟨fun h hu => hu.not_isNilpotent h, fun h => (hR x).resolve_left h⟩

/-- The property is carried along a ring isomorphism. -/
theorem UnitOrNil.of_ringEquiv {S : Type u} [CommRing S] (hR : UnitOrNil R) (e : R ≃+* S) :
    UnitOrNil S := by
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  exact (hR x).imp (fun h => h.map e) (fun h => h.map e)

/-- The valuative relation `|x| ≤ |y| ↔ (y nilpotent → x nilpotent)`. -/
@[instance_reducible]
def nilRel [Nontrivial R] (hR : UnitOrNil R) : ValuativeRel R where
  vle x y := IsNilpotent y → IsNilpotent x
  vle_total x y := by
    by_cases hx : IsNilpotent x
    · exact Or.inl fun _ => hx
    · exact Or.inr fun h => (hx h).elim
  vle_trans h₁ h₂ hz := h₁ (h₂ hz)
  vle_add h₁ h₂ hz := Commute.isNilpotent_add (Commute.all _ _) (h₁ hz) (h₂ hz)
  mul_vle_mul_left {x y} h z hyz := by
    rcases hR z with hz | hz
    · exact nil_mul z (h (nil_of_mul_unit hz hyz))
    · rw [mul_comm]; exact nil_mul x hz
  vle_mul_cancel {x y z} h₀ h hy := by
    have hz : IsUnit z := (hR z).resolve_right fun hz => h₀ fun _ => hz
    exact nil_of_mul_unit hz (h (nil_mul z hy))
  not_vle_one_zero h := isUnit_one.not_isNilpotent (h IsNilpotent.zero)
  vle_mul_comm h := by rwa [mul_comm]

/-- Nilpotents lie in every prime. -/
theorem mem_of_isNilpotent (p : PrimeSpectrum R) {x : R} (hx : IsNilpotent x) :
    x ∈ p.asIdeal := by
  obtain ⟨n, hn⟩ := hx
  exact p.isPrime.mem_of_pow_mem n (hn ▸ p.asIdeal.zero_mem)

/-- If every element is a unit or nilpotent, each prime consists of the nilpotents. -/
theorem mem_prime_iff (hR : UnitOrNil R) (p : PrimeSpectrum R) (x : R) :
    x ∈ p.asIdeal ↔ IsNilpotent x :=
  ⟨fun h => (hR x).resolve_left fun hu => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu),
    mem_of_isNilpotent p⟩

/-- If every element is a unit or nilpotent, the ring has at most one prime. -/
theorem subsingleton_primeSpectrum (hR : UnitOrNil R) : Subsingleton (PrimeSpectrum R) :=
  ⟨fun p q => PrimeSpectrum.ext (Ideal.ext fun x =>
    (mem_prime_iff hR p x).trans (mem_prime_iff hR q x).symm)⟩

/-- If every element is a unit or nilpotent, the complement of a prime consists of units. -/
theorem primeCompl_le_isUnit (hR : UnitOrNil R) (p : PrimeSpectrum R) :
    p.asIdeal.primeCompl ≤ IsUnit.submonoid R :=
  fun a ha => (hR a).resolve_right fun h => ha (mem_of_isNilpotent p h)

end Ring

namespace DiscreteSpa
variable {A : Type u} [CommRing A] [TopologicalSpace A] [DiscreteTopology A] (T : Finset A)
  (s : A)

/-- A rational localisation of a discrete ring is discrete. -/
scoped instance : DiscreteTopology (Spa.RationalLocalization T s) := by
  let t₀ : TopologicalSpace (Localization.Away s) := ⊥
  have : DiscreteTopology (Localization.Away s) := ⟨rfl⟩
  let τ₀ : RingTopology (Localization.Away s) :=
    { toTopologicalSpace := t₀, toIsTopologicalRing := inferInstance }
  have hle : Spa.rationalLocalizationTopology T s ≤ τ₀ := by
    refine sInf_le ⟨fun U hU => ⟨⊥, isOpen_discrete _, ?_⟩, continuous_of_discreteTopology,
      fun t _ U hU => ⟨{0}, (isOpen_discrete _).mem_nhds rfl, fun v hv _ _ => ?_⟩⟩
    · rintro x hx
      rw [SetLike.mem_coe, AddSubgroup.mem_bot] at hx
      exact hx ▸ mem_of_mem_nhds hU
    · rw [Set.mem_singleton_iff.1 hv, zero_mul]
      exact mem_of_mem_nhds hU
  exact ⟨le_antisymm hle bot_le⟩

/-- A rational localisation of a discrete ring has the discrete uniformity. -/
scoped instance : DiscreteUniformity (Spa.RationalLocalization T s) := by
  rw [discreteUniformity_iff_setRelId_mem_uniformity, uniformity_eq_comap_nhds_zero]
  refine ⟨{0}, (isOpen_discrete _).mem_nhds rfl, fun p hp => ?_⟩
  exact (sub_eq_zero.1 (Set.mem_singleton_iff.1 hp)).symm

/-- A rational localisation of a discrete ring is complete. -/
scoped instance : CompleteSpace (Spa.RationalLocalization T s) := by
  refine ⟨fun {F} hF => ?_⟩
  obtain ⟨S, hS, hSS⟩ :=
    Filter.mem_prod_self_iff.1 (hF.2 (DiscreteUniformity.relId_mem_uniformity _))
  obtain ⟨a, ha⟩ := hF.1.nonempty_of_mem hS
  refine ⟨a, ?_⟩
  rw [nhds_discrete, Filter.le_pure_iff]
  exact Filter.mem_of_superset hS fun x hx => hSS (Set.mk_mem_prod hx ha)

/-- `A(T/s) → A(T/s)^` is onto for discrete `A`. -/
theorem coe_surjective :
    Function.Surjective ((↑) : Spa.RationalLocalization T s → Spa.RationalCompletion T s) := by
  have h := (UniformSpace.Completion.isUniformEmbedding_coe
    (Spa.RationalLocalization T s)).isUniformInducing.isComplete_range.isClosed
  rw [← Set.range_eq_univ, ← (UniformSpace.Completion.denseRange_coe).closure_range,
    h.closure_eq]

/-- The completed rational localisation of a discrete ring is discrete. -/
scoped instance : DiscreteTopology (Spa.RationalCompletion T s) :=
  ((UniformSpace.Completion.isUniformEmbedding_coe
    (Spa.RationalLocalization T s)).isEmbedding.toHomeomorphOfSurjective
      (coe_surjective T s)).discreteTopology

/-- For nilpotent `s`, `A(T/s)^ = 0`. -/
theorem subsingleton_of_isNilpotent (h : IsNilpotent s) :
    Subsingleton (Spa.RationalCompletion T s) := by
  obtain ⟨n, hn⟩ := h
  have : Subsingleton (Spa.RationalLocalization T s) :=
    IsLocalization.subsingleton (S := Localization.Away s) (M := Submonoid.powers s)
      ⟨n, hn⟩
  exact (coe_surjective T s).subsingleton

/-- For a unit `s`, `A → A(T/s)^` is bijective. -/
theorem bijective_of_isUnit (hs : IsUnit s) :
    Function.Bijective (Spa.toRationalCompletion T s) := by
  let e := IsLocalization.atUnit A (Localization.Away s) s hs
  have he : ∀ a, e a = algebraMap A (Localization.Away s) a := fun a => e.commutes a
  have hb : Function.Bijective (algebraMap A (Spa.RationalLocalization T s)) := by
    refine ⟨fun a b h => e.injective ?_, fun y => ?_⟩
    · rw [he, he]; exact h
    · obtain ⟨a, ha⟩ := e.surjective y
      exact ⟨a, (he a).symm.trans ha⟩
  refine ⟨(UniformSpace.Completion.coe_injective _).comp hb.1,
    (coe_surjective T s).comp hb.2⟩

/-- `A → A(T/s)^` is onto when `s` is a unit or nilpotent. -/
theorem surjective_of_unitOrNil (hA : UnitOrNil A) :
    Function.Surjective (Spa.toRationalCompletion T s) := by
  rcases hA s with hs | hs
  · exact (bijective_of_isUnit T s hs).2
  · have := subsingleton_of_isNilpotent T s hs
    exact fun _ => ⟨0, Subsingleton.elim _ _⟩

end DiscreteSpa

open DiscreteSpa

section SpecSpace
variable {R : Type u} [CommRing R] [Nontrivial R] (hR : UnitOrNil R)

/-- The stalk of `Spec R` is `R`. -/
def stalkEquiv (x : PrimeSpectrum R) :
    R ≃+* (Spec.locallyRingedSpaceObj (CommRingCat.of R)).presheaf.stalk x :=
  (IsLocalization.atUnits R x.asIdeal.primeCompl
    (S := (Spec.structureSheaf R).presheaf.stalk x) (primeCompl_le_isUnit hR x)).toRingEquiv

omit [Nontrivial R] in
/-- `stalkEquiv` is the map of `R` to its stalk. -/
theorem stalkEquiv_apply (x : PrimeSpectrum R) (a : R) :
    stalkEquiv hR x a = StructureSheaf.toStalk R x a :=
  AlgEquiv.commutes (IsLocalization.atUnits R x.asIdeal.primeCompl
    (S := (Spec.structureSheaf R).presheaf.stalk x) (primeCompl_le_isUnit hR x)) a

omit [Nontrivial R] in
include hR in
/-- Every element of the stalk of `Spec R` is a unit or nilpotent. -/
theorem unitOrNil_stalk (x : PrimeSpectrum R) :
    UnitOrNil ((Spec.locallyRingedSpaceObj (CommRingCat.of R)).presheaf.stalk x) :=
  hR.of_ringEquiv (stalkEquiv hR x)

/-- `Spec R` with the valuation `nilRel` on its stalk. -/
abbrev vlrs : ValuedLocallyRingedSpace.{u} where
  toLocallyRingedSpace := Spec.locallyRingedSpaceObj (CommRingCat.of R)
  valuation x := nilRel (unitOrNil_stalk hR x)
  vle_zero_iff x f :=
    ⟨fun h => ((unitOrNil_stalk hR x).isNilpotent_iff f).1 (h IsNilpotent.zero),
      fun h _ => ((unitOrNil_stalk hR x).isNilpotent_iff f).2 h⟩

/-- The map `R → 𝒪(U)`. -/
abbrev section' (U : Opens (vlrs hR).carrier) : R →+* (vlrs hR).presheaf.obj (op U) :=
  @algebraMap R _ _ _ (StructureSheaf.openAlgebra R (op U))

omit [Nontrivial R] in
/-- The germ of the image of `a ∈ R` is `stalkEquiv a`. -/
theorem germ_section' (U : Opens (vlrs hR).carrier) (x : (vlrs hR).carrier) (hx : x ∈ U)
    (a : R) : (vlrs hR).presheaf.germ U x hx (section' hR U a) = stalkEquiv hR x a :=
  (StructureSheaf.algebraMap_germ_apply U x hx a).trans (stalkEquiv_apply hR x a).symm

variable [TopologicalSpace R] [DiscreteTopology R]

/-- The point `nilRel` of `Spa(R, R)`. -/
def spaPt : Spa (HuberPair.ofDiscrete R) :=
  ⟨nilRel hR, fun _ => isOpen_discrete _, fun _ _ h => (isUnit_one.not_isNilpotent h).elim⟩

omit [Nontrivial R] [TopologicalSpace R] [DiscreteTopology R] in
/-- A nilpotent element has valuation `0`. -/
theorem vle_zero_of_isNilpotent (v : ValuativeRel R) {n : R} (hn : IsNilpotent n) :
    v.vle n 0 := by
  by_contra h
  have key : ∀ k : ℕ, ¬ v.vle (n ^ k) 0 := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact v.not_vle_one_zero
    | succ k ih =>
      intro hk
      rw [pow_succ, ← zero_mul n] at hk
      exact ih (v.vle_mul_cancel h hk)
  obtain ⟨m, hm⟩ := hn
  exact key m (hm ▸ @ValuativeRel.vle_refl _ _ v 0)

/-- `Spa(R, R)` is the single point `spaPt`. -/
theorem eq_spaPt (x : Spa (HuberPair.ofDiscrete R)) : x = spaPt hR := by
  have hplus : ∀ a, x.1.vle a 1 := fun a => x.2.2 a trivial
  have hunit : ∀ {u : R}, IsUnit u → x.1.vle 1 u := fun {u} hu => by
    have h := x.1.mul_vle_mul_left (hplus ↑hu.unit⁻¹) u
    rwa [IsUnit.val_inv_mul, one_mul] at h
  refine Subtype.ext <| ValuativeRel.ext <| funext fun a => funext fun b => propext ⟨fun h hb => ?_,
    fun h => ?_⟩
  · refine (hR a).resolve_left fun ha => x.1.not_vle_one_zero ?_
    exact x.1.vle_trans (hunit ha) (x.1.vle_trans h (vle_zero_of_isNilpotent x.1 hb))
  · rcases hR b with hb | hb
    · exact x.1.vle_trans (hplus a) (hunit hb)
    · exact x.1.vle_trans (vle_zero_of_isNilpotent x.1 (h hb)) (@ValuativeRel.zero_vle _ _ x.1 b)

/-- The point of `Spec R`. -/
def pt : PrimeSpectrum R :=
  Classical.choice (PrimeSpectrum.nonempty_iff_nontrivial.2 inferInstance)

/-- `Spec R ≃ Spa(R, R)`. -/
def homeomorph : (⊤ : Opens (vlrs hR).carrier) ≃ₜ Spa (HuberPair.ofDiscrete R) where
  toFun _ := spaPt hR
  invFun _ := ⟨pt, trivial⟩
  left_inv _ := Subtype.ext ((subsingleton_primeSpectrum hR).elim _ _)
  right_inv x := (eq_spaPt hR x).symm
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- A point lies in the rational subset `W` exactly when its denominator `s` is a unit. -/
theorem mem_V_iff (W : RationalPreimage (homeomorph hR)) (x : (vlrs hR).carrier) :
    x ∈ W.V ↔ IsUnit W.s := by
  refine (W.mem_iff ⟨x, trivial⟩).trans ?_
  show (∀ t ∈ W.T, IsNilpotent W.s → IsNilpotent t) ∧ ¬ (IsNilpotent (0 : R) → IsNilpotent W.s)
    ↔ _
  refine ⟨fun h => (hR W.s).resolve_right fun hs => h.2 fun _ => hs, fun h => ⟨fun _ _ hs =>
    (h.not_isNilpotent hs).elim, fun h' => h.not_isNilpotent (h' IsNilpotent.zero)⟩⟩

/-- `ψ_W : R(T/s)^ → 𝒪(W)`. -/
def ψ (W : RationalPreimage (homeomorph hR)) :
    Spa.RationalCompletion W.T W.s →+* (vlrs hR).presheaf.obj (op W.V) :=
  RingHom.liftOfRightInverse (Spa.toRationalCompletion W.T W.s) _
    (Function.rightInverse_surjInv (DiscreteSpa.surjective_of_unitOrNil W.T W.s hR))
    ⟨section' hR W.V, fun a ha => by
      rcases hR W.s with hs | hs
      · rw [RingHom.mem_ker] at ha ⊢
        rw [(DiscreteSpa.bijective_of_isUnit W.T W.s hs).1 (ha.trans (map_zero _).symm),
          map_zero]
      · have hV : W.V = ⊥ := eq_bot_iff.2 fun x hx =>
          (((mem_V_iff hR W x).1 hx).not_isNilpotent hs).elim
        exact @Subsingleton.elim _ (CommRingCat.subsingleton_of_isTerminal
          ((Spec.structureSheaf R).isTerminalOfEqEmpty hV)) _ _⟩

/-- `ψ_W` restricts to the map `R → 𝒪(W)` on `R`. -/
theorem ψ_comp (W : RationalPreimage (homeomorph hR)) :
    (ψ hR W).comp (Spa.toRationalCompletion W.T W.s) = section' hR W.V :=
  RingHom.liftOfRightInverse_comp _ _ _ _

/-- `ψ_W` sends the image of `a ∈ R` to the section `a`. -/
theorem ψ_apply (W : RationalPreimage (homeomorph hR)) (a : R) :
    ψ hR W (Spa.toRationalCompletion W.T W.s a) = section' hR W.V a :=
  RingHom.congr_fun (ψ_comp hR W) a

/-- The chart `Spec R ≅ Spa^ind(R, R)`. -/
def chart : (vlrs hR).AffinoidChart where
  U := ⊤
  A := R
  P := HuberPair.ofDiscrete R
  t2Space := inferInstance
  complete F hF hC := by
    obtain ⟨S, hS, hSS⟩ := hC {0} ((isOpen_discrete _).mem_nhds rfl)
    obtain ⟨a, ha⟩ := hF.nonempty_of_mem hS
    refine ⟨a, ?_⟩
    rw [nhds_discrete, Filter.le_pure_iff]
    exact Filter.mem_of_superset hS fun x hx => sub_eq_zero.1 (hSS x hx a ha)
  e := homeomorph hR
  φ := section' hR ⊤
  vle_iff y a b := by
    show (IsNilpotent ((vlrs hR).presheaf.germ ⊤ y.1 y.2 (section' hR ⊤ b)) →
      IsNilpotent ((vlrs hR).presheaf.germ ⊤ y.1 y.2 (section' hR ⊤ a))) ↔
        (IsNilpotent b → IsNilpotent a)
    rw [germ_section', germ_section', IsNilpotent.map_iff (stalkEquiv hR y.1).injective,
      IsNilpotent.map_iff (stalkEquiv hR y.1).injective]
  ψ := ψ hR
  ψ_comp W := by rw [ψ_comp]; rfl
  exists_restrict W W' h := by
    have hker : RingHom.ker (Spa.toRationalCompletion W.T W.s) ≤
        RingHom.ker (Spa.toRationalCompletion W'.T W'.s) := by
      rcases hR W.s with hs | hs
      · intro a ha
        rw [RingHom.mem_ker] at ha ⊢
        rw [(DiscreteSpa.bijective_of_isUnit W.T W.s hs).1 (ha.trans (map_zero _).symm),
          map_zero]
      · have hs' : IsNilpotent W'.s := by
          refine (hR W'.s).resolve_left fun h' => ?_
          exact ((mem_V_iff hR W pt).1 (h ((mem_V_iff hR W' pt).2 h'))).not_isNilpotent hs
        have := DiscreteSpa.subsingleton_of_isNilpotent W'.T W'.s hs'
        exact fun _ _ => Subsingleton.elim _ _
    let ρ := RingHom.liftOfRightInverse (Spa.toRationalCompletion W.T W.s) _
      (Function.rightInverse_surjInv (DiscreteSpa.surjective_of_unitOrNil W.T W.s hR))
      ⟨_, hker⟩
    have hρ : ρ.comp (Spa.toRationalCompletion W.T W.s) = Spa.toRationalCompletion W'.T W'.s :=
      RingHom.liftOfRightInverse_comp _ _ _ _
    refine ⟨ρ, continuous_of_discreteTopology, hρ, ?_⟩
    refine (RingHom.cancel_right (DiscreteSpa.surjective_of_unitOrNil W.T W.s hR)).1
      (RingHom.ext fun a => ?_)
    have h3 := RingHom.congr_fun hρ a
    simp only [RingHom.comp_apply] at h3 ⊢
    rw [ψ_apply, h3, ψ_apply]
    rfl
  exists_germ_eq y f := by
    let W₀ : RationalPreimage (homeomorph hR) :=
      ⟨∅, 1, isOpen_discrete _, ⊤, le_rfl, fun _ => iff_of_true trivial
        ⟨fun t ht => absurd ht (Finset.notMem_empty t),
          fun h => isUnit_one.not_isNilpotent (h IsNilpotent.zero)⟩⟩
    refine ⟨W₀, trivial, Spa.toRationalCompletion W₀.T W₀.s ((stalkEquiv hR y.1).symm f), ?_⟩
    exact (congrArg _ (ψ_apply hR W₀ _)).trans
      ((germ_section' hR W₀.V y.1 trivial _).trans (RingEquiv.apply_symm_apply _ f))
  exists_restrict_eq_zero y W hy g h0 := by
    obtain ⟨a, rfl⟩ := DiscreteSpa.surjective_of_unitOrNil W.T W.s hR g
    refine ⟨W, le_rfl, hy, RingHom.id _, continuous_id, RingHom.id_comp _, ?_⟩
    rw [ψ_apply, germ_section'] at h0
    rw [RingHom.id_apply, (stalkEquiv hR y.1).map_eq_zero_iff.1 h0, map_zero]
  isOpen_not_vle _ _ _ _ := isOpen_discrete _

end SpecSpace

section ResK
variable {k : Type u} [Field k]

/-- Every element of `A` is a scalar plus a nilpotent. -/
def ResK (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] : Prop :=
  ∀ x : A, ∃ c : k, IsNilpotent (x - algebraMap k A c)

/-- A scalar plus a nilpotent is a unit or nilpotent. -/
theorem ResK.unitOrNil {A : Type u} [CommRing A] [Algebra k A] (h : ResK k A) : UnitOrNil A := by
  intro x
  obtain ⟨c, hc⟩ := h x
  by_cases c0 : c = 0
  · right
    rwa [c0, map_zero, sub_zero] at hc
  · left
    have hu : IsUnit (algebraMap k A c) := (Ne.isUnit c0).map _
    have := hc.isUnit_add_left_of_commute hu (Commute.all _ _)
    rwa [add_sub_cancel] at this

/-- Every element of `k` is a scalar. -/
theorem resK_self : ResK k k :=
  fun x => ⟨x, by rw [Algebra.algebraMap_self_apply, sub_self]; exact IsNilpotent.zero⟩

/-- An algebra map sends a scalar plus a nilpotent to a scalar plus a nilpotent. -/
theorem ResK.map {D E : Type u} [CommRing D] [Algebra k D] [CommRing E] [Algebra k E]
    (φ : D →ₐ[k] E) (hD : ResK k D) (x : D) : ∃ c : k, IsNilpotent (φ x - algebraMap k E c) := by
  obtain ⟨c, hc⟩ := hD x
  exact ⟨c, by rw [← φ.commutes, ← map_sub]; exact hc.map φ⟩

/-- `B ⊗_k C` inherits the property from `B` and `C`. -/
theorem resK_tensor {B C : Type u} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
    (hB : ResK k B) (hC : ResK k C) : ResK k (B ⊗[k] C) := by
  have hmul : ∀ x y : B ⊗[k] C, (∃ c : k, IsNilpotent (x - algebraMap k _ c)) →
      (∃ c : k, IsNilpotent (y - algebraMap k _ c)) →
        ∃ c : k, IsNilpotent (x * y - algebraMap k _ c) := by
    rintro x y ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    have : x * y - algebraMap k (B ⊗[k] C) (c * d) = (x - algebraMap k _ c) * y +
        (y - algebraMap k _ d) * algebraMap k _ c := by
      rw [map_mul]; ring
    rw [this]
    exact Commute.isNilpotent_add (Commute.all _ _) (nil_mul y hc) (nil_mul _ hd)
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero, sub_zero]; exact IsNilpotent.zero⟩
  | tmul b c =>
    have : b ⊗ₜ[k] c = (b ⊗ₜ[k] (1 : C)) * ((1 : B) ⊗ₜ[k] c) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [this]
    exact hmul _ _
      (hB.map (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := B) (B := C)) b)
      (hC.map (Algebra.TensorProduct.includeRight (R := k) (A := B)) c)
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    refine ⟨c + d, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact Commute.isNilpotent_add (Commute.all _ _) hc hd

/-- Every dual number `a + bε` is the scalar `a` plus the nilpotent `bε`. -/
theorem resK_dualNumber : ResK k (DualNumber k) := by
  intro x
  refine ⟨x.fst, ?_⟩
  have : x - algebraMap k (DualNumber k) x.fst = TrivSqZeroExt.inr x.snd :=
    sub_eq_of_eq_add' (TrivSqZeroExt.inl_fst_add_inr_snd_eq x).symm
  rw [this]
  exact ⟨2, by rw [pow_two, TrivSqZeroExt.inr_mul_inr]⟩

/-- `k[ε] ⊗_k k[ε]` is nontrivial: it maps onto `k`. -/
scoped instance nontrivial_dualNumber_tensor : Nontrivial (DualNumber k ⊗[k] DualNumber k) :=
  (Algebra.TensorProduct.lift (TrivSqZeroExt.fstHom k k k) (TrivSqZeroExt.fstHom k k k)
    fun _ _ => Commute.all _ _).toRingHom.domain_nontrivial

end ResK

section Pullback
open Limits

/-- `Spec` of a pushout of rings is the fibre product in locally ringed spaces (`Γ ⊣ Spec`). -/
theorem existsUnique_lrs {K B : CommRingCat.{u}} (ι : K ⟶ B) {c : PushoutCocone ι ι}
    (hc : IsColimit c) (T : LocallyRingedSpace.{u})
    (a b : T ⟶ Spec.toLocallyRingedSpace.obj (op B))
    (hab : a ≫ Spec.toLocallyRingedSpace.map ι.op = b ≫ Spec.toLocallyRingedSpace.map ι.op) :
    ∃! h : T ⟶ Spec.toLocallyRingedSpace.obj (op c.pt),
      h ≫ Spec.toLocallyRingedSpace.map c.inl.op = a ∧
        h ≫ Spec.toLocallyRingedSpace.map c.inr.op = b := by
  let adj := ΓSpec.locallyRingedSpaceAdjunction.{u}
  let α := (adj.homEquiv _ _).symm a
  let β := (adj.homEquiv _ _).symm b
  have w : ι ≫ α.unop = ι ≫ β.unop := by
    have := congrArg (adj.homEquiv _ _).symm hab
    rw [adj.homEquiv_naturality_right_symm, adj.homEquiv_naturality_right_symm] at this
    simpa only [unop_comp, Quiver.Hom.unop_op] using congrArg Quiver.Hom.unop this
  let γ := PushoutCocone.IsColimit.desc hc α.unop β.unop w
  have key : ∀ h : T ⟶ Spec.toLocallyRingedSpace.obj (op c.pt),
      (adj.homEquiv _ _).symm (h ≫ Spec.toLocallyRingedSpace.map c.inl.op) =
        (c.inl ≫ ((adj.homEquiv _ _).symm h).unop).op ∧
      (adj.homEquiv _ _).symm (h ≫ Spec.toLocallyRingedSpace.map c.inr.op) =
        (c.inr ≫ ((adj.homEquiv _ _).symm h).unop).op := fun h =>
    ⟨by rw [adj.homEquiv_naturality_right_symm]; rfl,
      by rw [adj.homEquiv_naturality_right_symm]; rfl⟩
  refine ⟨adj.homEquiv _ _ γ.op, ⟨?_, ?_⟩, fun h ⟨h1, h2⟩ => ?_⟩
  · apply (adj.homEquiv _ _).symm.injective
    rw [(key _).1, Equiv.symm_apply_apply, Quiver.Hom.unop_op, PushoutCocone.IsColimit.inl_desc]
    rfl
  · apply (adj.homEquiv _ _).symm.injective
    rw [(key _).2, Equiv.symm_apply_apply, Quiver.Hom.unop_op, PushoutCocone.IsColimit.inr_desc]
    rfl
  · rw [← (adj.homEquiv _ _).apply_symm_apply h]
    congr 1
    apply Quiver.Hom.unop_inj
    refine PushoutCocone.IsColimit.hom_ext hc ?_ ?_
    · have e := (key h).1
      rw [h1] at e
      rw [Quiver.Hom.unop_op, PushoutCocone.IsColimit.inl_desc]
      exact (congrArg Quiver.Hom.unop e).symm
    · have e := (key h).2
      rw [h2] at e
      rw [Quiver.Hom.unop_op, PushoutCocone.IsColimit.inr_desc]
      exact (congrArg Quiver.Hom.unop e).symm

end Pullback

section Diagonal
open Limits
variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] [Nontrivial B]
  [Nontrivial (B ⊗[k] B)] (hB : ResK k B)

variable (k B) in
/-- `b ↦ b ⊗ 1`. -/
abbrev inl' : CommRingCat.of B ⟶ CommRingCat.of (B ⊗[k] B) :=
  CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom

variable (k B) in
/-- `b ↦ 1 ⊗ b`. -/
abbrev inr' : CommRingCat.of B ⟶ CommRingCat.of (B ⊗[k] B) :=
  CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := k) (A := B) (B := B)).toRingHom

variable (k B) in
/-- The multiplication `B ⊗_k B → B`. -/
def mulHom : CommRingCat.of (B ⊗[k] B) ⟶ CommRingCat.of B :=
  PushoutCocone.IsColimit.desc (CommRingCat.pushoutCoconeIsColimit k B B) (𝟙 _) (𝟙 _) rfl

omit [Nontrivial B] [Nontrivial (B ⊗[k] B)] in
/-- `(b ↦ b ⊗ 1)` followed by the multiplication is the identity. -/
theorem inl_mulHom : inl' k B ≫ mulHom k B = 𝟙 _ :=
  PushoutCocone.IsColimit.inl_desc (CommRingCat.pushoutCoconeIsColimit k B B) (𝟙 _) (𝟙 _) rfl

omit [Nontrivial B] [Nontrivial (B ⊗[k] B)] in
/-- `(b ↦ 1 ⊗ b)` followed by the multiplication is the identity. -/
theorem inr_mulHom : inr' k B ≫ mulHom k B = 𝟙 _ :=
  PushoutCocone.IsColimit.inr_desc (CommRingCat.pushoutCoconeIsColimit k B B) (𝟙 _) (𝟙 _) rfl

/-- The stalk map of a composite, applied to an element. -/
theorem stalkMap_comp_apply {X Y Z : LocallyRingedSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)
    (z : Z.presheaf.stalk (g.base (f.base x))) :
    (f ≫ g).stalkMap x z = f.stalkMap x (g.stalkMap (f.base x) z) := by
  rw [LocallyRingedSpace.stalkMap_comp]; rfl

end Diagonal

section Kaehler

/-- The test map `ℚ[ε] ⊗_ℚ ℚ[ε] → ℚ ⊕ ℚ²` (square-zero extension): `ε ⊗ 1 ↦ (1, 0)`,
`1 ⊗ ε ↦ (1, 1)`. -/
def testHom : DualNumber ℚ ⊗[ℚ] DualNumber ℚ →ₐ[ℚ] TrivSqZeroExt ℚ (ℚ × ℚ) :=
  Algebra.TensorProduct.lift (TrivSqZeroExt.map (LinearMap.inl ℚ ℚ ℚ))
    (TrivSqZeroExt.map (LinearMap.prod LinearMap.id LinearMap.id)) fun _ _ => Commute.all _ _

/-- The scalar part of `testHom` is the scalar part of the product `b ⊗ c ↦ b c`. -/
theorem fst_testHom (x : DualNumber ℚ ⊗[ℚ] DualNumber ℚ) :
    (testHom x).fst = ((mulHom ℚ (DualNumber ℚ)).hom x).fst := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    have : b ⊗ₜ[ℚ] c = (b ⊗ₜ[ℚ] (1 : DualNumber ℚ)) * ((1 : DualNumber ℚ) ⊗ₜ[ℚ] c) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hl := congrArg (fun g => g.hom b) (inl_mulHom (k := ℚ) (B := DualNumber ℚ))
    have hr := congrArg (fun g => g.hom c) (inr_mulHom (k := ℚ) (B := DualNumber ℚ))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id, RingHom.id_apply]
      at hl hr
    rw [this, map_mul, map_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul]
    erw [hl, hr]
    simp [testHom]
  | add x y hx hy => simp only [map_add, TrivSqZeroExt.fst_add, hx, hy]

/-- Ring-level core: if `m : S → T` corresponds to the multiplication `ℚ[ε] ⊗_ℚ ℚ[ε] → ℚ[ε]`
under isomorphisms `e : ℚ[ε] ⊗_ℚ ℚ[ε] ≅ S` and `ℚ[ε] ≅ T`, then `e(ε ⊗ 1) − e(1 ⊗ ε)` is not in
`(ker m)²`. -/
theorem sub_not_mem_ker_sq {S T : Type u} [CommRing S] [CommRing T]
    (e : DualNumber ℚ ⊗[ℚ] DualNumber ℚ ≃+* S) (m : S →+* T) (eY : DualNumber ℚ ≃+* T)
    (hm : ∀ w, m (e w) = eY ((mulHom ℚ (DualNumber ℚ)).hom w)) (x : S)
    (hx : x = e (DualNumber.eps ⊗ₜ[ℚ] 1) - e (1 ⊗ₜ[ℚ] DualNumber.eps)) :
    x ∉ RingHom.ker m ^ 2 := by
  let Ψ := testHom.toRingHom.comp e.symm.toRingHom
  have hker : ∀ s ∈ RingHom.ker m, (Ψ s).fst = 0 := by
    intro s hs
    rw [RingHom.mem_ker] at hs
    have hs' : eY ((mulHom ℚ (DualNumber ℚ)).hom (e.symm s)) = 0 := by
      rw [← hm, e.apply_symm_apply, hs]
    rw [map_eq_zero_iff _ eY.injective] at hs'
    change (testHom (e.symm s)).fst = 0
    rw [fst_testHom, hs', TrivSqZeroExt.fst_zero]
  have hsq : RingHom.ker m ^ 2 ≤ RingHom.ker Ψ := by
    rw [sq, Ideal.mul_le]
    intro a ha b hb
    rw [RingHom.mem_ker, map_mul]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [TrivSqZeroExt.fst_mul, hker a ha, zero_mul, TrivSqZeroExt.fst_zero]
    · rw [TrivSqZeroExt.snd_mul, hker a ha, hker b hb, zero_smul, MulOpposite.op_zero, zero_smul,
        add_zero, TrivSqZeroExt.snd_zero]
  intro h
  have h0 := hsq h
  rw [RingHom.mem_ker, hx] at h0
  change testHom (e.symm (e (DualNumber.eps ⊗ₜ[ℚ] 1) - e (1 ⊗ₜ[ℚ] DualNumber.eps))) = 0 at h0
  rw [← map_sub, RingEquiv.symm_apply_apply, map_sub] at h0
  have h5 := congrArg (fun z => z.snd.2) h0
  simp [testHom] at h5

end Kaehler

end Canon.Models.DualNumberSpaDiagonal
