import Canon.NumberTheory.ArithmeticDuality.EtaleSheaf
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.ZMod

noncomputable section

universe u

open CategoryTheory

namespace EtaleSheafSanity

/-- `ℤ_2` is a henselian local ring (from `I`-adic completeness at its maximal ideal). -/
instance henselianLocalRing_padicInt_two : HenselianLocalRing ℤ_[2] where
  is_henselian f hf a₀ h₁ h₂ :=
    HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal ℤ_[2]) f hf a₀ h₁ (h₂.map _)

/-- `1/2 ∈ ℚ_2` is not integral over `ℤ_2`. -/
theorem not_isIntegral_two_inv : ¬ IsIntegral ℤ_[2] ((2 : ℚ_[2])⁻¹) := by
  intro h
  obtain ⟨y, hy⟩ := UniqueFactorizationMonoid.integer_of_integral (A := ℤ_[2]) (K := ℚ_[2]) h
  have h1 : ‖(2 : ℚ_[2])⁻¹‖ ≤ 1 := by rw [← hy]; exact y.2
  have h2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using Padic.norm_p (p := 2)
  rw [norm_inv, h2, inv_inv] at h1
  norm_num at h1

/-- `4 ∈ (2)^n` in `ℤ` iff `n ≤ 2`. -/
theorem four_mem_span_two_pow_iff (n : ℕ) : (4 : ℤ) ∈ Ideal.span {(2 : ℤ)} ^ n ↔ n ≤ 2 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · intro h
    have h' : ((2 ^ n : ℕ) : ℤ) ∣ ((2 ^ 2 : ℕ) : ℤ) := by push_cast; simpa using h
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 (Int.natCast_dvd_natCast.1 h')
  · intro h
    exact (pow_dvd_pow 2 h).trans (by norm_num)

/-- A cochain map of `ℕ`-indexed complexes is surjective on `H^0` when every `0`-cocycle of the
target is the image of a `0`-cocycle of the source. -/
theorem surjective_homologyMap_degree_zero {k : Type u} [CommRing k]
    {L K : CochainComplex (ModuleCat.{u} k) ℕ} (φ : L ⟶ K)
    (h : ∀ y, (K.d 0 1).hom y = 0 → ∃ x, (L.d 0 1).hom x = 0 ∧ (φ.f 0).hom x = y) :
    Function.Surjective (HomologicalComplex.homologyMap φ 0).hom := by
  intro c
  have hK : K.d 0 0 = 0 := K.shape 0 0 (Nat.succ_ne_zero 0)
  obtain ⟨z, rfl⟩ : ∃ z, (K.homologyπ 0).hom z = c :=
    ⟨(K.isoHomologyπ 0 0 CochainComplex.prev_nat_zero hK).inv.hom c,
      congrArg (fun f => f.hom c) (K.isoHomologyπ 0 0 CochainComplex.prev_nat_zero hK).inv_hom_id⟩
  have hz : (K.d 0 1).hom ((K.iCycles 0).hom z) = 0 := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] using congrArg (fun f => f.hom z) (K.iCycles_d 0 1)
  obtain ⟨x, hx, hφx⟩ := h _ hz
  have hl : ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x) ≫ L.d 0 1 = 0 := by
    ext1
    refine LinearMap.ext_ring ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.toSpanSingleton_apply, one_smul, ModuleCat.hom_zero, LinearMap.zero_apply]
    exact hx
  refine ⟨(L.homologyπ 0).hom ((L.liftCycles _ 1 (CochainComplex.next ℕ 0) hl).hom 1), ?_⟩
  have hmono : Function.Injective (K.iCycles 0).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have key : (HomologicalComplex.cyclesMap φ 0).hom
      ((L.liftCycles _ 1 (CochainComplex.next ℕ 0) hl).hom 1) = z := by
    apply hmono
    have h1 := congrArg (fun f => f.hom ((L.liftCycles _ 1 (CochainComplex.next ℕ 0) hl).hom 1))
      (HomologicalComplex.cyclesMap_i φ 0)
    have h2 := congrArg (fun f => f.hom (1 : k)) (L.liftCycles_i _ 1 (CochainComplex.next ℕ 0) hl)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
    rw [h1, h2, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul, hφx]
  have h3 := congrArg (fun f => f.hom ((L.liftCycles _ 1 (CochainComplex.next ℕ 0) hl).hom 1))
    (HomologicalComplex.homologyπ_naturality φ 0)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h3
  rw [h3, key]

/-- An additive map `M → K^{s×}` read in the carrier of `M^D`. -/
def unitsDualOfAddMonoidHom (K Ks : Type) [Field K] [Field Ks] [Algebra K Ks]
    (M : Rep.{0} ℤ (Ks ≃ₐ[K] Ks)) (g : M →+ Additive Ksˣ) : Rep.unitsDual K Ks M :=
  @LinearMap.mk ℤ ℤ _ _ (RingHom.id ℤ) M (Additive Ksˣ) _ _ M.hV2 _ g.toAddHom fun c x => by
    rw [RingHom.id_apply]
    exact (congrArg g (int_smul_eq_zsmul M.hV2 c x)).trans
      ((map_zsmul g c x).trans (int_smul_eq_zsmul _ c (g x)).symm)

/-- `1 ↦ ζ` in `(ℤ/n)^D` for `ζ ∈ μ_n(K^s)`. -/
def unitsDualZModOfRoot (K Ks : Type) [Field K] [Field Ks] [Algebra K Ks] (n : ℕ)
    (ζ : rootsOfUnity n Ks) : Rep.unitsDual K Ks (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) (ZMod n)) :=
  unitsDualOfAddMonoidHom K Ks _ (ZMod.lift n
    ⟨zmultiplesHom _ (Additive.ofMul (ζ : Ksˣ)), by
      rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, (mem_rootsOfUnity _ _).1 ζ.2,
        ofMul_one]⟩)

/-- `unitsDualZModOfRoot ζ` sends `k` to `ζ^k`. -/
theorem unitsDualZModOfRoot_apply (K Ks : Type) [Field K] [Field Ks] [Algebra K Ks] (n : ℕ)
    (ζ : rootsOfUnity n Ks) (k : ℤ) :
    (show @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) (ZMod n))
        (Additive Ksˣ) _ _ (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) (ZMod n)).hV2 _ from
      unitsDualZModOfRoot K Ks n ζ) (k : ZMod n) = k • Additive.ofMul (ζ : Ksˣ) :=
  ZMod.lift_coe n ⟨zmultiplesHom _ (Additive.ofMul (ζ : Ksˣ)), by
      rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, (mem_rootsOfUnity _ _).1 ζ.2,
        ofMul_one]⟩ k

/-- Evaluation at `1`, `(ℤ/n)^D ≅ μ_n(K^s)`, as an additive equivalence. -/
def unitsDualZModEquiv (K Ks : Type) [Field K] [Field Ks] [Algebra K Ks] (n : ℕ) :
    Rep.unitsDual K Ks (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) (ZMod n)) ≃+
      Additive (rootsOfUnity n Ks) where
  toFun f := Additive.ofMul ⟨Additive.toMul
      ((show @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) (ZMod n))
        (Additive Ksˣ) _ _ (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) (ZMod n)).hV2 _ from f) 1), by
    have h := map_nsmul (show @LinearMap ℤ ℤ _ _ (RingHom.id ℤ)
      (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) (ZMod n)) (Additive Ksˣ) _ _
      (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) (ZMod n)).hV2 _ from f) n (1 : ZMod n)
    rw [nsmul_one, ZMod.natCast_self, map_zero] at h
    rw [mem_rootsOfUnity, ← toMul_nsmul, ← h, toMul_zero]⟩
  invFun ζ := unitsDualZModOfRoot K Ks n (Additive.toMul ζ)
  left_inv f := by
    refine DFunLike.coe_injective (F := @LinearMap ℤ ℤ _ _ (RingHom.id ℤ)
      (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) (ZMod n)) (Additive Ksˣ) _ _
      (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) (ZMod n)).hV2 _) (funext fun x => ?_)
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    refine (unitsDualZModOfRoot_apply K Ks n _ k).trans ?_
    have h := map_zsmul (show @LinearMap ℤ ℤ _ _ (RingHom.id ℤ)
      (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) (ZMod n)) (Additive Ksˣ) _ _
      (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) (ZMod n)).hV2 _ from f) k (1 : ZMod n)
    rw [zsmul_one] at h
    exact h.symm
  right_inv ζ := by
    refine Additive.toMul.injective (Subtype.ext ?_)
    have h := unitsDualZModOfRoot_apply K Ks n (Additive.toMul ζ) 1
    rw [Int.cast_one, one_zsmul] at h
    exact congrArg Additive.toMul h
  map_add' _ _ := rfl

/-- `Gal(K^s/K)` preserves the ideal `√(𝔪_R B)` of the integral closure `B` of `R` in `K^s`. -/
theorem smul_mem_radical_map_maximalIdeal (K Ks R : Type u) [Field K]
    [Field Ks] [Algebra K Ks] [CommRing R] [HenselianLocalRing R] [Algebra R K] [Algebra R Ks]
    [IsScalarTower R K Ks] (σ : Ks ≃ₐ[K] Ks) {b : integralClosure R Ks}
    (hb : b ∈ ((IsLocalRing.maximalIdeal R).map (algebraMap R (integralClosure R Ks))).radical) :
    σ • b ∈ ((IsLocalRing.maximalIdeal R).map (algebraMap R (integralClosure R Ks))).radical := by
  let φ := MulSemiringAction.toRingHom (Ks ≃ₐ[K] Ks) (integralClosure R Ks) σ
  have hφ : φ.comp (algebraMap R (integralClosure R Ks)) = algebraMap R (integralClosure R Ks) :=
    RingHom.ext fun r => Subtype.ext (by
      change σ (algebraMap R Ks r) = algebraMap R Ks r
      rw [IsScalarTower.algebraMap_apply R K Ks, AlgEquiv.commutes])
  have h := Ideal.map_radical_le φ (Ideal.mem_map_of_mem φ hb)
  rwa [Ideal.map_map, hφ] at h

/-- A degree-`1` cycle whose homology class vanishes is a coboundary. -/
theorem iCycles_mem_range_d_of_homologyπ_eq_zero {k : Type u} [CommRing k]
    (K : CochainComplex (ModuleCat.{u} k) ℕ) (z : K.cycles 1)
    (hz : (K.homologyπ 1).hom z = 0) :
    (K.iCycles 1).hom z ∈ LinearMap.range (K.d 0 1).hom := by
  have hi : (ComplexShape.up ℕ).prev 1 = 0 := CochainComplex.prev_nat_succ 0
  have hk : (ComplexShape.up ℕ).next 1 = 2 := CochainComplex.next ℕ 1
  let S := K.sc' 0 1 2
  let e := K.cyclesIsoSc' 0 1 2 hi hk
  have h1 : S.homologyπ.hom (e.hom.hom z) = 0 := by
    have := congrArg (fun f => f.hom z) (K.π_homologyIsoSc'_hom 0 1 2 hi hk)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [← this, hz, map_zero]
  have h2 :
      S.moduleCatLeftHomologyData.π.hom (S.moduleCatCyclesIso.hom.hom (e.hom.hom z)) = 0 := by
    have := congrArg (fun f => f.hom (e.hom.hom z)) S.π_moduleCatCyclesIso_hom
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [← this, h1, map_zero]
  change (LinearMap.range S.moduleCatToCycles).mkQ _ = 0 at h2
  obtain ⟨y, hy⟩ := LinearMap.mem_range.1 ((Submodule.Quotient.mk_eq_zero _).1 h2)
  refine ⟨y, ?_⟩
  have h3 := congrArg Subtype.val hy
  have h4 := congrArg (fun f => f.hom (e.hom.hom z)) S.moduleCatCyclesIso_hom_i
  have h5 := congrArg (fun f => f.hom z) (K.cyclesIsoSc'_hom_iCycles 0 1 2 hi hk)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h4 h5
  exact h3.trans (h4.trans h5)

/-- `H^1` of a trivial group vanishes. -/
theorem subsingleton_inhomogeneousCohomology_one {k Q : Type u} [CommRing k] [Group Q]
    [TopologicalSpace Q] [IsTopologicalGroup Q] [Subsingleton Q]
    (B : Rep.{u} k Q) [TopologicalSpace B] [IsTopologicalAddGroup B] [ContinuousConstSMul k B]
    (hB : Continuous fun p : Q × B => B.ρ p.1 p.2) :
    Subsingleton (ContinuousCohomology.inhomogeneousCohomology B hB 1) := by
  let K := ContinuousCohomology.inhomogeneousCochains B hB
  suffices h : ∀ x : ContinuousCohomology.inhomogeneousCohomology B hB 1, x = 0 from
    ⟨fun x y => (h x).trans (h y).symm⟩
  intro x
  obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 1)).1 inferInstance x
  have key : ∀ b : C(Fin 1 → Q, B),
      (_root_.inhomogeneousCochains.d B 1).hom ⇑b (fun _ => 1) = 0 → b = 0 := by
    intro b hb
    have hc : ∀ x : Fin 1 → Q, b x = b (fun _ => 1) := fun x => congrArg b (Subsingleton.elim _ _)
    simp only [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, hc,
      map_one, Module.End.one_apply] at hb
    norm_num [Fin.val_succ] at hb
    exact ContinuousMap.ext fun x => (hc x).trans hb
  have hb : (K.iCycles 1).hom w = 0 := by
    have hd := congrArg (fun f => f.hom w) (K.iCycles_d 1 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at hd
    exact key _ (congrArg (fun f : C(Fin 2 → Q, B) => f fun _ => 1) hd)
  have hw : w = 0 := (ModuleCat.mono_iff_injective (K.iCycles 1)).1 inferInstance
    (by rw [hb, map_zero])
  rw [hw]
  exact map_zero _

/-- An integer in every `(2)^n` is `0`. -/
theorem eq_zero_of_forall_mem_span_two_pow {y : ℤ} (h : ∀ n : ℕ, y ∈ Ideal.span {(2 : ℤ)} ^ n) :
    y = 0 := by
  have hy := h y.natAbs
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hy
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hy ?_
  rw [Int.natAbs_pow]
  exact Nat.lt_two_pow_self

end EtaleSheafSanity

namespace Rep

/-- `M^D` has the topology induced by `f ↦ (f(m))_m` into `∏_m K^{s×}`. -/
theorem unitsDualTopology_eq_induced (K Ks : Type u) [Field K] [Field Ks] [Algebra K Ks]
    [TopologicalSpace Ks] (M : Rep.{u} ℤ (Ks ≃ₐ[K] Ks)) :
    Rep.unitsDualTopology K Ks M = TopologicalSpace.induced
      (fun (f : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) M (Additive Ksˣ) _ _ M.hV2 _) (m : M) => f m)
      Pi.topologicalSpace :=
  rfl

/-- A map into `M^D` is continuous iff each evaluation `y ↦ g(y)(m) ∈ K^{s×}` is continuous:
the topology is pointwise convergence (neither discrete nor indiscrete). -/
theorem continuous_to_unitsDual_iff (K Ks : Type u) [Field K] [Field Ks] [Algebra K Ks]
    [TopologicalSpace Ks] (M : Rep.{u} ℤ (Ks ≃ₐ[K] Ks)) {Y : Type*} [TopologicalSpace Y]
    (g : Y → Rep.unitsDual K Ks M) :
    @Continuous Y _ _ (Rep.unitsDualTopology K Ks M) g ↔ ∀ m : M,
      Continuous fun y => (show @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) M (Additive Ksˣ) _ _ M.hV2 _
        from g y) m :=
  continuous_induced_rng.trans continuous_pi_iff

/-- For `M` finite and `K^s` discrete, `M^D` is discrete. -/
theorem discreteTopology_unitsDual (K Ks : Type u) [Field K] [Field Ks] [Algebra K Ks]
    [TopologicalSpace Ks] [DiscreteTopology Ks] (M : Rep.{u} ℤ (Ks ≃ₐ[K] Ks)) [Finite M] :
    @DiscreteTopology _ (Rep.unitsDualTopology K Ks M) := by
  let _ := Rep.unitsDualTopology K Ks M
  exact DiscreteTopology.of_continuous_injective (α := Rep.unitsDual K Ks M)
    (f := fun (f : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) M (Additive Ksˣ) _ _ M.hV2 _) (m : M) => f m)
    continuous_induced_dom
    (DFunLike.coe_injective (F := @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) M (Additive Ksˣ) _ _ M.hV2 _))

/-- `(ℤ/2)^D` over `𝔽_3` (discrete) is discrete. -/
theorem discreteTopology_unitsDual_zmod_three :
    @DiscreteTopology _ (@Rep.unitsDualTopology (ZMod 3) (ZMod 3) _ _ _ ⊥
      (Rep.trivial ℤ (ZMod 3 ≃ₐ[ZMod 3] ZMod 3) (ZMod 2))) := by
  let _ : TopologicalSpace (ZMod 3) := ⊥
  have _ : DiscreteTopology (ZMod 3) := ⟨rfl⟩
  have _ : Finite (Rep.trivial ℤ (ZMod 3 ≃ₐ[ZMod 3] ZMod 3) (ZMod 2)) :=
    inferInstanceAs (Finite (ZMod 2))
  exact discreteTopology_unitsDual (ZMod 3) (ZMod 3) _

/-- `(ℤ/n)^D ≅ μ_n(K^s)` as `Gal(K^s/K)`-modules (by evaluation at `1`). -/
theorem unitsDual_zmod_equiv_rootsOfUnity (K Ks : Type) [Field K] [Field Ks] [Algebra K Ks]
    (n : ℕ) :
    ∃ e : Rep.unitsDual K Ks (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) (ZMod n)) ≃+
        Additive (rootsOfUnity n Ks),
      ∀ (σ : Ks ≃ₐ[K] Ks) f,
        (((Additive.toMul (e ((Rep.unitsDual K Ks _).ρ σ f)) : rootsOfUnity n Ks) : Ksˣ) : Ks) =
          σ (((Additive.toMul (e f) : rootsOfUnity n Ks) : Ksˣ) : Ks) :=
  ⟨EtaleSheafSanity.unitsDualZModEquiv K Ks n, fun _ _ => rfl⟩

/-- For `K^s = ℂ` (not discrete), evaluation at `1` is a homeomorphism `ℤ^D ≅ ℂ^×`: the
topology on `M^D` is the one from `K^s`, neither discrete nor indiscrete. -/
theorem isHomeomorph_unitsDual_int_eval_one :
    @IsHomeomorph (Rep.unitsDual ℝ ℂ (Rep.trivial ℤ (ℂ ≃ₐ[ℝ] ℂ) ℤ)) ℂˣ
      (Rep.unitsDualTopology ℝ ℂ _) _ fun f => Additive.toMul
        ((show @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) (Rep.trivial ℤ (ℂ ≃ₐ[ℝ] ℂ) ℤ) (Additive ℂˣ)
          _ _ (Rep.trivial ℤ (ℂ ≃ₐ[ℝ] ℂ) ℤ).hV2 _ from f) 1) := by
  let _ := Rep.unitsDualTopology ℝ ℂ (Rep.trivial ℤ (ℂ ≃ₐ[ℝ] ℂ) ℤ)
  let F := @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) (Rep.trivial ℤ (ℂ ≃ₐ[ℝ] ℂ) ℤ) (Additive ℂˣ)
    _ _ (Rep.trivial ℤ (ℂ ≃ₐ[ℝ] ℂ) ℤ).hV2 _
  let inv : ℂˣ → Rep.unitsDual ℝ ℂ (Rep.trivial ℤ (ℂ ≃ₐ[ℝ] ℂ) ℤ) := fun u =>
    EtaleSheafSanity.unitsDualOfAddMonoidHom ℝ ℂ _ (zmultiplesHom _ (Additive.ofMul u))
  refine (Homeomorph.mk (X := Rep.unitsDual ℝ ℂ (Rep.trivial ℤ (ℂ ≃ₐ[ℝ] ℂ) ℤ)) (Y := ℂˣ)
    ⟨fun f => Additive.toMul ((show F from f) 1), inv, fun f => ?_, fun u => ?_⟩
    ?_ ?_).isHomeomorph
  · refine DFunLike.coe_injective (F := F) (funext fun m => ?_)
    have h := map_zsmul (show F from f) m (1 : ℤ)
    rw [zsmul_one, Int.cast_id] at h
    change m • Additive.ofMul (Additive.toMul ((show F from f) 1)) = _
    rw [ofMul_toMul]
    exact h.symm
  · change Additive.toMul ((1 : ℤ) • Additive.ofMul u) = u
    rw [one_zsmul, toMul_ofMul]
  · exact continuous_toMul.comp ((continuous_apply 1).comp continuous_induced_dom)
  · refine continuous_induced_rng.2 (continuous_pi fun m => ?_)
    change Continuous fun u : ℂˣ => m • Additive.ofMul u
    exact continuous_ofMul.comp (continuous_zpow m)

end Rep

namespace Rep

/-- The homomorphism `ℤ → ℚ_2^×`, `1 ↦ u`, as an element of `ℤ^D`. -/
def twoAdicDual (u : ℚ_[2]ˣ) :
    (Rep.unitsDual ℚ_[2] ℚ_[2] (Rep.trivial ℤ (ℚ_[2] ≃ₐ[ℚ_[2]] ℚ_[2]) ℤ)).V :=
  LinearMap.toSpanSingleton ℤ (Additive ℚ_[2]ˣ) (Additive.ofMul u)

/-- Values of elements of `M^d` lie in `K^un`. -/
theorem mem_maxUnramifiedExtension_of_mem_unramifiedUnitsDual (K Ks R : Type u) [Field K]
    [Field Ks] [Algebra K Ks] [CommRing R] [HenselianLocalRing R] [Algebra R K] [Algebra R Ks]
    [IsScalarTower R K Ks] (M : Rep.{u} ℤ (Ks ≃ₐ[K] Ks)) (f : Rep.unitsDual K Ks M)
    (hf : f ∈ Rep.unramifiedUnitsDual K Ks R M) (m : M) :
    ((Additive.toMul ((show @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) M (Additive Ksˣ) _ _ M.hV2 _
      from f) m) : Ksˣ) : Ks) ∈ HenselianLocalRing.maxUnramifiedExtension R K Ks :=
  (Algebra.mem_inf.1 ((Submonoid.mem_units_iff _ _).1 (hf m)).1).2

/-- `1 ↦ 2` is in `M^D` but not in `M^d` for `M = ℤ`, `R = ℤ_2`: `2` is a unit of `ℚ_2` but not
of `ℤ_2`. -/
theorem twoAdicDual_two_not_mem : twoAdicDual (Units.mk0 2 two_ne_zero) ∉
    Rep.unramifiedUnitsDual ℚ_[2] ℚ_[2] ℤ_[2] (Rep.trivial ℤ (ℚ_[2] ≃ₐ[ℚ_[2]] ℚ_[2]) ℤ) := by
  intro h
  have h1 : Additive.toMul ((1 : ℤ) • Additive.ofMul (Units.mk0 (2 : ℚ_[2]) two_ne_zero)) ∈
      (integralClosure ℤ_[2] ℚ_[2] ⊓ Subalgebra.restrictScalars ℤ_[2]
        (HenselianLocalRing.maxUnramifiedExtension ℤ_[2] ℚ_[2] ℚ_[2]).toSubalgebra
        ).toSubmonoid.units :=
    h 1
  rw [one_smul, toMul_ofMul] at h1
  have h2 := (Algebra.mem_inf.1 ((Submonoid.mem_units_iff _ _).1 h1).2).1
  rw [mem_integralClosure_iff, Units.val_inv_eq_inv_val, Units.val_mk0] at h2
  exact EtaleSheafSanity.not_isIntegral_two_inv h2

/-- `1 ↦ -1` is in `M^d` for `M = ℤ`, `R = ℤ_2`: `-1` is a unit of `ℤ_2`. -/
theorem twoAdicDual_neg_one_mem : twoAdicDual (-1) ∈
    Rep.unramifiedUnitsDual ℚ_[2] ℚ_[2] ℤ_[2] (Rep.trivial ℤ (ℚ_[2] ≃ₐ[ℚ_[2]] ℚ_[2]) ℤ) := by
  intro m
  change Additive.toMul (m • Additive.ofMul (-1 : ℚ_[2]ˣ)) ∈ _
  rw [toMul_zsmul, toMul_ofMul]
  refine Subgroup.zpow_mem _ ((Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩) m <;> simp

/-- Degenerate case: for `R = K = K^s` a field, `M^d = M^D`. -/
theorem unramifiedUnitsDual_field (K : Type u) [Field K] (M : Rep.{u} ℤ (K ≃ₐ[K] K)) :
    Rep.unramifiedUnitsDual K K K M = ⊤ := by
  refine eq_top_iff.2 fun f _ m => ?_
  have hy : ∀ y : K, y ∈ (integralClosure K K ⊓ Subalgebra.restrictScalars K
      (HenselianLocalRing.maxUnramifiedExtension K K K).toSubalgebra) :=
    fun y => ⟨Algebra.IsIntegral.isIntegral y, by
      simpa using (HenselianLocalRing.maxUnramifiedExtension K K K).algebraMap_mem y⟩
  exact (Submonoid.mem_units_iff _ _).2 ⟨hy _, hy _⟩

/-- `M^d` is a `G`-submodule of `M^D`: `(σf)(m) = σ f(σ⁻¹m)` takes values in `R^{un×}` when `f`
does (`σ` is `R`-linear, and the inertia group is normal, so `K^un` is `σ`-stable). -/
theorem unitsDual_ρ_mem_unramifiedUnitsDual (K Ks R : Type u) [Field K]
    [Field Ks] [Algebra K Ks] [CommRing R] [HenselianLocalRing R] [Algebra R K] [Algebra R Ks]
    [IsScalarTower R K Ks] (M : Rep.{u} ℤ (Ks ≃ₐ[K] Ks)) (σ : Ks ≃ₐ[K] Ks)
    (f : Rep.unitsDual K Ks M) (hf : f ∈ Rep.unramifiedUnitsDual K Ks R M) :
    (Rep.unitsDual K Ks M).ρ σ f ∈ Rep.unramifiedUnitsDual K Ks R M := by
  have hS : ∀ y ∈ (integralClosure R Ks ⊓ Subalgebra.restrictScalars R
      (HenselianLocalRing.maxUnramifiedExtension R K Ks).toSubalgebra), σ y ∈
      (integralClosure R Ks ⊓ Subalgebra.restrictScalars R
        (HenselianLocalRing.maxUnramifiedExtension R K Ks).toSubalgebra) := by
    rintro y ⟨hy₁, hy₂⟩
    refine ⟨hy₁.map ((σ : Ks →ₐ[K] Ks).restrictScalars R), ?_⟩
    change σ y ∈ IntermediateField.fixedField (HenselianLocalRing.extensionInertiaGroup R K Ks)
    change y ∈ IntermediateField.fixedField (HenselianLocalRing.extensionInertiaGroup R K Ks)
      at hy₂
    rw [IntermediateField.mem_fixedField_iff] at hy₂ ⊢
    intro τ hτ
    have hconj : σ⁻¹ * τ * σ ∈ HenselianLocalRing.extensionInertiaGroup R K Ks := by
      intro b
      have h := EtaleSheafSanity.smul_mem_radical_map_maximalIdeal K Ks R σ⁻¹ (hτ (σ • b))
      rwa [smul_sub, inv_smul_smul, ← mul_smul, ← mul_smul] at h
    simpa [AlgEquiv.mul_apply] using congrArg σ (hy₂ _ hconj)
  intro m
  obtain ⟨h₁, h₂⟩ := (Submonoid.mem_units_iff _ _).1 (hf (M.ρ σ⁻¹ m))
  exact (Submonoid.mem_units_iff _ _).2 ⟨hS _ h₁, hS _ h₂⟩

end Rep

namespace Rep

/-- For `G = Gal(K^s/K)` acting on `O = K^s`, `Hom(M, O^×)` is `M^D = Hom(M, K^{s×})`, Mathlib's
internal Hom into the units with their Galois action. -/
theorem ringUnitsDual_algEquiv (K Ks : Type u) [Field K] [Field Ks] [Algebra K Ks]
    (M : Rep.{u} ℤ (Ks ≃ₐ[K] Ks)) :
    Rep.ringUnitsDual (Ks ≃ₐ[K] Ks) Ks M = (Rep.ihom M).obj (Rep.ofAlgebraAutOnUnits K Ks) :=
  rfl

/-- On `M = ℤ`, `G = Gal(ℂ/ℝ)`, `O = ℂ`: conjugation sends `f : 1 ↦ i` to `1 ↦ conj(i) = -i`. -/
theorem ringUnitsDual_conj_I :
    ((Additive.toMul ((show ℤ →ₗ[ℤ] Additive ℂˣ from
      (Rep.ringUnitsDual (ℂ ≃ₐ[ℝ] ℂ) ℂ (Rep.trivial ℤ (ℂ ≃ₐ[ℝ] ℂ) ℤ)).ρ Complex.conjAe
        (LinearMap.toSpanSingleton ℤ (Additive ℂˣ)
          (Additive.ofMul (Units.mk0 Complex.I Complex.I_ne_zero)))) 1) : ℂˣ) : ℂ) =
      -Complex.I := by
  change Complex.conjAe ((Additive.toMul ((1 : ℤ) •
    Additive.ofMul (Units.mk0 Complex.I Complex.I_ne_zero)) : ℂˣ) : ℂ) = -Complex.I
  rw [one_smul, toMul_ofMul, Units.val_mk0, Complex.conjAe_coe, Complex.conj_I]

end Rep

namespace AddMonoidHom

/-- For `f` onto, `z(f) = [Ker f]` (the kernel is the numerator). -/
theorem herbrandQuotient_of_surjective {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (hf : Function.Surjective f) : f.herbrandQuotient = Nat.card f.ker := by
  have h : Nat.card (Y ⧸ f.range) = 1 := by
    change f.range.index = 1
    rw [AddMonoidHom.range_eq_top.2 hf, AddSubgroup.index_top]
  rw [herbrandQuotient, h, Nat.cast_one, div_one]

/-- `z(n · : ℤ → ℤ) = 1/n` for `n ≠ 0`: trivial kernel, cokernel `ℤ/n`. -/
theorem herbrandQuotient_mulLeft_int (n : ℕ) (hn : n ≠ 0) :
    (AddMonoidHom.mulLeft (n : ℤ)).herbrandQuotient = 1 / n := by
  have hker : (AddMonoidHom.mulLeft (n : ℤ)).ker = ⊥ :=
    (AddMonoidHom.ker_eq_bot_iff _).2 (mul_right_injective₀ (by exact_mod_cast hn))
  have hrange : (AddMonoidHom.mulLeft (n : ℤ)).range = AddSubgroup.zmultiples (n : ℤ) := by
    ext x
    rw [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, by rw [smul_eq_mul, mul_comm]; exact hy⟩,
      fun ⟨y, hy⟩ => ⟨y, by rw [← hy, smul_eq_mul, mul_comm]; rfl⟩⟩
  have hc : Nat.card (ℤ ⧸ (AddMonoidHom.mulLeft (n : ℤ)).range) = n := by
    rw [Nat.card_congr ((QuotientAddGroup.quotientAddEquivOfEq hrange).trans
      (Int.quotientZMultiplesNatEquivZMod n)).toEquiv, Nat.card_zmod]
  rw [herbrandQuotient, hker, AddSubgroup.card_bot, hc, Nat.cast_one]

/-- `z(3 · : ℤ → ℤ) = 1/3`. -/
theorem herbrandQuotient_mulLeft_three :
    (AddMonoidHom.mulLeft (3 : ℤ)).herbrandQuotient = 1 / 3 := by
  simpa using herbrandQuotient_mulLeft_int 3 (by norm_num)

/-- `z(0 : ℤ → ℤ) = 0`, the junk value: the kernel `ℤ` is infinite. -/
theorem herbrandQuotient_zero_int : (0 : ℤ →+ ℤ).herbrandQuotient = 0 := by
  have : Infinite (0 : ℤ →+ ℤ).ker :=
    Infinite.of_injective (fun n : ℤ => (⟨n, by simp⟩ : (0 : ℤ →+ ℤ).ker))
      (fun a b h => congrArg Subtype.val h)
  rw [herbrandQuotient, Nat.card_eq_zero_of_infinite, Nat.cast_zero, zero_div]

end AddMonoidHom

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
  (hA : Continuous fun p : G × A => A.ρ p.1 p.2)
  {V : Type*} {Gv : V → Type u} [∀ v, Group (Gv v)] [∀ v, TopologicalSpace (Gv v)]
  [∀ v, IsTopologicalGroup (Gv v)] (ι : ∀ v, Gv v →ₜ* G)
  (I : ∀ v, Subgroup (Gv v)) [∀ v, (I v).Normal]

omit [IsTopologicalGroup G] in
/-- `H^0_un(K_v,M) = H^0(K_v,M)`: inflation from `H^0(G_v/I_v, M^{I_v})` is onto. -/
theorem unramifiedCohomology_degree_zero_eq_top (v : V) :
    unramifiedCohomology A hA ι I v 0 = ⊤ := by
  refine LinearMap.range_eq_top.2
    (EtaleSheafSanity.surjective_homologyMap_degree_zero _ fun y hy => ?_)
  change C(Fin 0 → Gv v, Rep.res (ι v).toMonoidHom A) at y
  have hc : ∀ x : Fin 0 → Gv v, y x = y Fin.elim0 := fun x => congrArg y (Subsingleton.elim _ _)
  have hinv : ∀ g : Gv v, A.ρ (ι v g) (y Fin.elim0) = y Fin.elim0 := by
    intro g
    have := congrArg (fun f : C(Fin 1 → Gv v, Rep.res (ι v).toMonoidHom A) => f fun _ => g) hy
    change (_root_.inhomogeneousCochains.d (Rep.res (ι v).toMonoidHom A) 0).hom y (fun _ => g)
      = 0 at this
    simp only [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, hc,
      Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, add_zero, MonoidHom.coe_comp,
      Function.comp_apply, ContinuousMonoidHom.coe_toMonoidHom] at this
    rwa [← sub_eq_add_neg, sub_eq_zero] at this
  refine ⟨⟨fun _ => ⟨y Fin.elim0, fun i => hinv i⟩, continuous_const⟩, ?_, ?_⟩
  · refine ContinuousMap.ext fun q => Subtype.ext ?_
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (q 0)
    show ((_root_.inhomogeneousCochains.d ((Rep.res (ι v).toMonoidHom A).quotientToInvariants
      (I v)) 0).hom (fun _ => ⟨y Fin.elim0, fun i => hinv i⟩) q).1 = (0 : A)
    simp only [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, add_zero, ← hg]
    rw [Submodule.coe_add, Submodule.coe_neg]
    change A.ρ (ι v g) (y Fin.elim0) + -y Fin.elim0 = 0
    rw [hinv, add_neg_cancel]
  · exact ContinuousMap.ext fun g => (hc g).symm

/-- `H^0_nr = H^0`: every invariant is unramified everywhere. -/
theorem everywhereUnramifiedCohomology_zero_eq_top :
    everywhereUnramifiedCohomology A hA ι I 0 = ⊤ := by
  simp only [everywhereUnramifiedCohomology, unramifiedCohomology_degree_zero_eq_top,
    Submodule.comap_top, iInf_top]

/-- With no places imposed (`V = ∅`), every class is unramified: `H^r_nr = H^r`. -/
theorem everywhereUnramifiedCohomology_of_isEmpty [IsEmpty V] (r : ℕ) :
    everywhereUnramifiedCohomology A hA ι I r = ⊤ := by
  simp only [everywhereUnramifiedCohomology, iInf_of_empty]

/-- Exclusion: `H^1_nr ≠ H^1` for `G = ℤ/2`, `A = ℤ/2` (trivial action) and one place with
`G_v = G`, `ι = id`, `I = G`. The unramified part is inflated from the trivial group, so it is
`0`, while the identity `ℤ/2 → ℤ/2` is a non-zero class of `H^1 = Hom(ℤ/2, ℤ/2)`. -/
theorem everywhereUnramifiedCohomology_zmod_two_ne_top :
    everywhereUnramifiedCohomology (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2))
      continuous_of_discreteTopology (V := Unit) (fun _ => ContinuousMonoidHom.id _)
      (fun _ => ⊤) 1 ≠ ⊤ := by
  intro h
  let A := Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)
  have hA : Continuous fun p : Multiplicative (ZMod 2) × A => A.ρ p.1 p.2 :=
    continuous_of_discreteTopology
  let Cc := inhomogeneousCochains A hA
  let a : C(Fin 1 → Multiplicative (ZMod 2), A) :=
    ⟨fun g => Multiplicative.toAdd (g 0), continuous_of_discreteTopology⟩
  have ha : (Cc.d 1 2).hom a = 0 := by
    refine ContinuousMap.ext fun g => ?_
    change (_root_.inhomogeneousCochains.d A 1).hom ⇑a g = 0
    simp [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_two, a, Fin.contractNth]
    generalize Multiplicative.toAdd (g 0) = x
    generalize Multiplicative.toAdd (g 1) = y
    revert x y
    decide
  have hl : ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _ a) ≫ Cc.d 1 2 = 0 := by
    ext1
    refine LinearMap.ext_ring ?_
    change (Cc.d 1 2).hom ((1 : ZMod 2) • a) = 0
    rw [one_smul]
    exact ha
  let z := (Cc.liftCycles _ 2 (CochainComplex.next ℕ 1) hl).hom 1
  have hz : (Cc.iCycles 1).hom z = a := by
    have h2 := congrArg (fun f => f.hom (1 : ZMod 2))
      (Cc.liftCycles_i _ 2 (CochainComplex.next ℕ 1) hl)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
    exact h2.trans (one_smul (ZMod 2) a)
  have hx : ∀ x, x ∈ everywhereUnramifiedCohomology
      (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2))
      continuous_of_discreteTopology (V := Unit) (fun _ => ContinuousMonoidHom.id _)
      (fun _ => ⊤) 1 := fun x => h ▸ Submodule.mem_top
  obtain ⟨y, hy⟩ := (Submodule.mem_iInf _).1 (hx ((Cc.homologyπ 1).hom z)) ()
  beta_reduce at y hy
  have hy0 : y = 0 := by
    have : Subsingleton (Multiplicative (ZMod 2) ⧸ (⊤ : Subgroup (Multiplicative (ZMod 2)))) :=
      QuotientGroup.subsingleton_quotient_top
    refine @Subsingleton.elim _ ?_ y 0
    exact EtaleSheafSanity.subsingleton_inhomogeneousCohomology_one _ _
  rw [hy0, map_zero] at hy
  let Cc' := inhomogeneousCochains
    (Rep.res (ContinuousMonoidHom.id (Multiplicative (ZMod 2))).toMonoidHom A)
    continuous_of_discreteTopology
  let φ : Cc ⟶ Cc' := inhomogeneousCochainsMap _ _ hA
    (ContinuousMonoidHom.id _) (𝟙 _) continuous_id
  have hn := congrArg (fun f => f.hom z) (HomologicalComplex.homologyπ_naturality φ 1)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
  have h0 : (Cc'.homologyπ 1).hom ((HomologicalComplex.cyclesMap φ 1).hom z) = 0 := by
    rw [← hn]
    exact hy.symm
  obtain ⟨m, hm⟩ := EtaleSheafSanity.iCycles_mem_range_d_of_homologyπ_eq_zero _ _ h0
  have hc := congrArg (fun f => f.hom z) (HomologicalComplex.cyclesMap_i φ 1)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  rw [hc, hz] at hm
  have hg := congrArg (fun f : C(Fin 1 → Multiplicative (ZMod 2), A) =>
    f fun _ => Multiplicative.ofAdd 1) hm
  have hr : (show C(Fin 1 → Multiplicative (ZMod 2), A) from (φ.f 1).hom a)
      (fun _ => Multiplicative.ofAdd 1) = (1 : ZMod 2) := rfl
  have hl0 : (show C(Fin 1 → Multiplicative (ZMod 2), A) from (Cc'.d 0 1).hom m)
      (fun _ => Multiplicative.ofAdd 1) = (0 : ZMod 2) := by
    change (_root_.inhomogeneousCochains.d
      (Rep.res (ContinuousMonoidHom.id (Multiplicative (ZMod 2))).toMonoidHom A) 0).hom
      ⇑(show C(Fin 0 → Multiplicative (ZMod 2),
        Rep.res (ContinuousMonoidHom.id (Multiplicative (ZMod 2))).toMonoidHom A) from m)
      (fun _ => Multiplicative.ofAdd 1) = (0 : ZMod 2)
    simp [inhomogeneousCochains.d_hom_apply]
    rw [Subsingleton.elim (Fin.contractNth _ _ _) fun _ : Fin 0 => Multiplicative.ofAdd 1]
    exact CharTwo.add_self_eq_zero (R := ZMod 2) _
  exact zero_ne_one (hl0.symm.trans (hg.trans hr))

end ContinuousCohomology

namespace Ideal

/-- `1 ∉ (2)` in `ℤ`. -/
private theorem one_notMem_span_two : (1 : ℤ) ∉ span {(2 : ℤ)} := by
  rw [mem_span_singleton]
  decide

/-- `5` is primary at `(2)`: `1 ≡ 5 mod 4` (`ℚ(√5)/ℚ` is unramified at `2`). -/
theorem isKummerPrimary_int_five : (Ideal.span {(2 : ℤ)}).IsKummerPrimary 2 (-1) 5 := by
  refine ⟨1, one_notMem_span_two, fun n hn => ?_⟩
  rw [show ((-1 : ℤ) - 1) ^ 2 = 4 by norm_num] at hn
  rw [show (1 : ℤ) ^ 2 - 5 = -4 by norm_num]
  exact (Ideal.neg_mem_iff _).2 hn

/-- `3` is not primary at `(2)`: `x^2 ≢ 3 mod 4` (`ℚ(√3)/ℚ` is ramified at `2`). -/
theorem not_isKummerPrimary_int_three : ¬ (Ideal.span {(2 : ℤ)}).IsKummerPrimary 2 (-1) 3 := by
  rintro ⟨x, -, hx⟩
  have h := hx 2 (by
    rw [show ((-1 : ℤ) - 1) ^ 2 = 4 by norm_num]
    exact (EtaleSheafSanity.four_mem_span_two_pow_iff 2).2 le_rfl)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  have h' : ((x ^ 2 - 3 : ℤ) : ZMod 4) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (by norm_num at h ⊢; exact h)
  push_cast at h'
  generalize (x : ZMod 4) = y at h'
  revert y
  decide

/-- `17` is hyperprimary at `(2)`: `1 ≡ 17 mod 8` (`2` splits in `ℚ(√17)`). -/
theorem isKummerHyperprimary_int_seventeen :
    (Ideal.span {(2 : ℤ)}).IsKummerHyperprimary 2 (-1) 17 := by
  refine ⟨1, one_notMem_span_two, fun n hn => ?_⟩
  rw [show ((-1 : ℤ) - 1) ^ 2 = 4 by norm_num, EtaleSheafSanity.four_mem_span_two_pow_iff] at hn
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact (pow_dvd_pow 2 (by omega : n + 1 ≤ 4)).trans (by norm_num)

/-- `5` is primary but not hyperprimary at `(2)`: `x^2 ≢ 5 mod 8` (`2` is inert in `ℚ(√5)`). -/
theorem not_isKummerHyperprimary_int_five :
    ¬ (Ideal.span {(2 : ℤ)}).IsKummerHyperprimary 2 (-1) 5 := by
  rintro ⟨x, -, hx⟩
  have h := hx 2 (by
    rw [show ((-1 : ℤ) - 1) ^ 2 = 4 by norm_num]
    exact (EtaleSheafSanity.four_mem_span_two_pow_iff 2).2 le_rfl)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  have h' : ((x ^ 2 - 5 : ℤ) : ZMod 8) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).2 (by norm_num at h ⊢; exact h)
  push_cast at h'
  generalize (x : ZMod 8) = y at h'
  revert y
  decide

section Prime

variable {R : Type*} [CommRing R] {𝔭 : Ideal R} {p : ℕ} {ζ a : R}

/-- Hyperprimary implies primary. -/
theorem isKummerPrimary_of_isKummerHyperprimary (h : 𝔭.IsKummerHyperprimary p ζ a) :
    𝔭.IsKummerPrimary p ζ a := by
  obtain ⟨x, hx, hx'⟩ := h
  exact ⟨x, hx, fun n hn => Ideal.pow_le_pow_right n.le_succ (hx' n hn)⟩

/-- A primary element is prime to `𝔭`, as the source assumes. -/
theorem notMem_of_isKummerPrimary (h𝔭 : 𝔭.IsPrime) (hζ : (ζ - 1) ^ p ∈ 𝔭)
    (h : 𝔭.IsKummerPrimary p ζ a) : a ∉ 𝔭 := by
  obtain ⟨x, hx, hx'⟩ := h
  intro ha
  have h1 := hx' 1 (by rwa [pow_one])
  rw [pow_one] at h1
  exact hx (h𝔭.mem_of_pow_mem p (by simpa using 𝔭.add_mem h1 ha))

/-- **The source's condition**: if `a` is prime to `𝔭`, it is primary as soon as `X^p ≡ a` has a
nonzero solution modulo the `𝔭`-part of `λ^p`. -/
theorem isKummerPrimary_iff_of_notMem (hp : p ≠ 0) (hζ : (ζ - 1) ^ p ∈ 𝔭) (ha : a ∉ 𝔭) :
    𝔭.IsKummerPrimary p ζ a ↔
      ∃ x : R, x ≠ 0 ∧ ∀ n : ℕ, (ζ - 1) ^ p ∈ 𝔭 ^ n → x ^ p - a ∈ 𝔭 ^ n := by
  refine exists_congr fun x => and_congr_left fun hx =>
    ⟨fun h e => h (e ▸ 𝔭.zero_mem), fun _ h => ?_⟩
  have h1 := hx 1 (by rwa [pow_one])
  rw [pow_one] at h1
  exact ha (by simpa using 𝔭.sub_mem (𝔭.pow_mem_of_mem h p hp.bot_lt) h1)

/-- **The source's condition**: if `a` is prime to `𝔭`, it is hyperprimary as soon as `X^p ≡ a` has
a nonzero solution modulo the `𝔭`-part of `𝔭 λ^p`. -/
theorem isKummerHyperprimary_iff_of_notMem (hp : p ≠ 0) (ha : a ∉ 𝔭) :
    𝔭.IsKummerHyperprimary p ζ a ↔
      ∃ x : R, x ≠ 0 ∧ ∀ n : ℕ, (ζ - 1) ^ p ∈ 𝔭 ^ n → x ^ p - a ∈ 𝔭 ^ (n + 1) := by
  refine exists_congr fun x => and_congr_left fun hx =>
    ⟨fun h e => h (e ▸ 𝔭.zero_mem), fun _ h => ?_⟩
  have h1 := hx 0 (by simp)
  rw [zero_add, pow_one] at h1
  exact ha (by simpa using 𝔭.sub_mem (𝔭.pow_mem_of_mem h p hp.bot_lt) h1)

end Prime

/-- `12` is not primary at `(2)`, though `2^2 ≡ 12 mod 4`: the solution `2` is not prime to `2`
(`2` ramifies in `ℚ(√12) = ℚ(√3)`). Nor is any other even number. -/
theorem not_isKummerPrimary_int_even (m : ℤ) :
    ¬ (Ideal.span {(2 : ℤ)}).IsKummerPrimary 2 (-1) (2 * m) := fun h =>
  notMem_of_isKummerPrimary ((span_singleton_prime two_ne_zero).2 Int.prime_two)
    (mem_span_singleton.2 (by norm_num)) h (mem_span_singleton.2 (dvd_mul_right 2 m))

/-- Degenerate case `ζ = 1` (`λ = 0`): at `(2)` in `ℤ`, `a` is primary iff `a = x^2` for some odd
`x`, since `⋂_n (2)^n = 0`. -/
theorem isKummerPrimary_int_one_iff (a : ℤ) :
    (Ideal.span {(2 : ℤ)}).IsKummerPrimary 2 1 a ↔ ∃ x : ℤ, ¬ 2 ∣ x ∧ x ^ 2 = a := by
  simp only [IsKummerPrimary, mem_span_singleton]
  refine ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, sub_eq_zero.1
    (EtaleSheafSanity.eq_zero_of_forall_mem_span_two_pow fun n => h n (by simp))⟩,
    fun ⟨x, hx, h⟩ => ⟨x, hx, fun n _ => by simp [h]⟩⟩

/-- Degenerate case `ζ = 1` (`λ = 0`): at `(2)` in `ℤ`, `a` is hyperprimary iff `a = x^2` for some
odd `x`, as for primary. -/
theorem isKummerHyperprimary_int_one_iff (a : ℤ) :
    (Ideal.span {(2 : ℤ)}).IsKummerHyperprimary 2 1 a ↔ ∃ x : ℤ, ¬ 2 ∣ x ∧ x ^ 2 = a := by
  simp only [IsKummerHyperprimary, mem_span_singleton]
  refine ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, sub_eq_zero.1
    (EtaleSheafSanity.eq_zero_of_forall_mem_span_two_pow fun n =>
      Ideal.pow_le_pow_right n.le_succ (h n (by simp)))⟩,
    fun ⟨x, hx, h⟩ => ⟨x, hx, fun n _ => by simp [h]⟩⟩

end Ideal

