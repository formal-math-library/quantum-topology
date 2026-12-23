/-
Infection keeps the cyclic Alexander module.
-/
import Canon.Lemmas.TopologicalTheories.Rank.InfectionHomology
import Canon.Lemmas.TopologicalTheories.Rank.InfectionModule.TorusUnion
import Canon.Lemmas.TopologicalTheories.Rank.InfectionModule.Transfer
import Mathlib.Analysis.Convex.Contractible

/-!
# Infection keeps the Alexander module

In the splice of `M₁` along a solid torus with `M₂`, whose solid torus carries the first homology,
the fundamental group maps onto that of `M₁`, and every homomorphism with commuting values on
what goes to the powers of the axis factors through this map. So the cyclic module is kept.

Route: Seifert–van Kampen for two collared pieces, used for the splice and for the filling.

## Main results

* `FarTopology.Rank.InfectionModule.hasCyclicRootModule_of_infection`.
-/

open CategoryTheory AlgebraicTopology Function Set Metric Topology TopManifold
open FundamentalGroup (mapOfEq mapOfEq_rfl_apply mapOfEq_comp map_comp_apply)

noncomputable section

namespace FarTopology.Rank.InfectionModule

variable {M₁ M₂ M : Type} [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace M]

/-- The torus in the boundary of the outside of a solid torus. -/
def torusMap {z : C(Circle × ℂ, M₁)} (hz : IsOpenEmbedding z) :
    C(Circle × Circle, ↥(z '' {u | ‖u.2‖ < 1})ᶜ) :=
  ⟨fun p => ⟨z (p.1, p.2), fun ⟨u, hu, e⟩ => by
      obtain rfl := hz.injective e
      exact (ne_of_lt (show ‖(p.2 : ℂ)‖ < 1 from hu)) (Circle.norm_coe p.2)⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

/-- The torus is embedded, with the expected range. -/
theorem torusMap_spec {z : C(Circle × ℂ, M₁)} (hz : IsOpenEmbedding z) :
    IsEmbedding (torusMap hz) ∧
      range (torusMap hz) = Subtype.val ⁻¹' (z '' {u | ‖u.2‖ = 1}) := by
  refine ⟨(hz.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)).codRestrict _
    fun p => (torusMap hz p).2, ?_⟩
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(p.1, p.2), Circle.norm_coe p.2, rfl⟩
  · rintro ⟨u, hu, e⟩
    exact ⟨(u.1, ⟨u.2, mem_sphere_zero_iff_norm.2 hu⟩), Subtype.ext e⟩

/-- The inclusion of the outside of a solid torus. -/
abbrev outsideIncl (z : C(Circle × ℂ, M₁)) : C(↥(z '' {u | ‖u.2‖ < 1})ᶜ, M₁) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The torus in the boundary of the closed solid torus. -/
def rimMap : C(Circle × Circle, Circle × closedBall (0 : ℂ) 1) :=
  ⟨fun p => (p.1, ⟨p.2, mem_closedBall_zero_iff.2 (Circle.norm_coe p.2).le⟩), by fun_prop⟩

/-- The meridian dies in the closed solid torus. -/
theorem map_rimMap_meridianClass : FundamentalGroup.map rimMap (1, 1) meridianClass = 1 := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  refine FundamentalGroup.eq_one_of_map_fst_eq_one (X := Circle) (Y := closedBall (0 : ℂ) 1) ?_
  exact ((map_comp_apply ContinuousMap.fst rimMap (1, 1) meridianClass).symm.trans
    (map_meridianClass (ContinuousMap.fst.comp rimMap))).trans (loopClass_const (1 : Circle))

/-- The longitude projects to the standard loop. -/
theorem map_fst_rimMap_longitudeClass :
    FundamentalGroup.map ContinuousMap.fst _ (FundamentalGroup.map rimMap (1, 1) longitudeClass) =
      circleClass :=
  (map_comp_apply ContinuousMap.fst rimMap (1, 1) longitudeClass).symm.trans
    ((map_longitudeClass (ContinuousMap.fst.comp rimMap)).trans rfl)

/-- The classes of the closed solid torus are powers of the longitude. -/
theorem exists_eq_zpow_rimMap
    (g : FundamentalGroup (Circle × closedBall (0 : ℂ) 1) (rimMap (1, 1))) :
    ∃ n : ℤ, g = FundamentalGroup.map rimMap (1, 1) longitudeClass ^ n := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  let E := FundamentalGroup.fstMulEquiv (1 : Circle) (rimMap (1, 1)).2
  obtain ⟨n, hn⟩ := exists_eq_zpow (E g)
  refine ⟨n, E.injective (hn.trans ?_)⟩
  refine Eq.trans ?_ (map_zpow E _ n).symm
  exact congrArg (· ^ n) map_fst_rimMap_longitudeClass.symm

variable {z₁ : C(Circle × ℂ, M₁)}

/-- **The filling.** The fundamental group of the outside of a solid torus maps onto that of the
manifold, and homomorphisms that kill the meridian extend. -/
theorem filling [T2Space M₁] (hz₁ : IsOpenEmbedding z₁)
    [PathConnectedSpace ↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ] :
    Surjective (FundamentalGroup.map (outsideIncl z₁) (torusMap hz₁ (1, 1))) ∧
      ∀ {G : Type} [Group G]
        (ψ : FundamentalGroup ↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ (torusMap hz₁ (1, 1)) →* G),
        ψ (FundamentalGroup.map (torusMap hz₁) (1, 1) meridianClass) = 1 →
          ∃ Ψ : FundamentalGroup M₁ (outsideIncl z₁ (torusMap hz₁ (1, 1))) →* G,
            Ψ.comp (FundamentalGroup.map (outsideIncl z₁) (torusMap hz₁ (1, 1))) = ψ := by
  have : PathConnectedSpace (closedBall (0 : ℂ) 1) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩)
  obtain ⟨Q, hQ, htQ, hd⟩ := exists_annulusNhd hz₁
  obtain ⟨ht, hr⟩ := torusMap_spec hz₁
  let κ : C(Circle × closedBall (0 : ℂ) 1, Circle × ℂ) := ⟨fun p => (p.1, p.2.1), by fun_prop⟩
  have hκ : IsEmbedding κ := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have hj₁ : IsClosedEmbedding (outsideIncl z₁) :=
    (hz₁.isOpenMap _ (isOpen_lt continuous_snd.norm continuous_const)).isClosed_compl
      |>.isClosedEmbedding_subtypeVal
  classical
  have hj₂ : IsClosedEmbedding (z₁.comp κ) :=
    (z₁.comp κ).continuous.isClosedEmbedding (hz₁.injective.comp hκ.injective)
  have hr₀ : range rimMap = {p | ‖(p.2 : ℂ)‖ = 1} := by
    ext u
    exact ⟨fun ⟨p, hp⟩ => hp ▸ Circle.norm_coe p.2,
      fun hu => ⟨(u.1, ⟨u.2, mem_sphere_zero_iff_norm.2 hu⟩), rfl⟩⟩
  have hcov : range (outsideIncl z₁) ∪ range (z₁.comp κ) = univ := eq_univ_of_forall fun x =>
    if hx : x ∈ (z₁ '' {u | ‖u.2‖ < 1})ᶜ then Or.inl ⟨⟨x, hx⟩, rfl⟩ else by
      obtain ⟨u, hu, rfl⟩ := not_not.1 hx
      exact Or.inr ⟨(u.1, ⟨u.2, mem_closedBall_zero_iff.2 hu.le⟩), rfl⟩
  have hmeet : ∀ x y, outsideIncl z₁ x = z₁.comp κ y →
      ∃ p, torusMap hz₁ p = x ∧ rimMap p = y := fun x y e => by
    have h1 : ‖(y.2 : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 y.2.2)
      (not_lt.1 fun hlt => x.2 ⟨κ y, hlt, e.symm⟩)
    exact ⟨(y.1, ⟨y.2, mem_sphere_zero_iff_norm.2 h1⟩), Subtype.ext e.symm, rfl⟩
  have hQ₀ : IsOpen {p : Circle × closedBall (0 : ℂ) 1 | 1 / 2 < ‖(p.2 : ℂ)‖} :=
    isOpen_lt continuous_const (by fun_prop)
  have htQ₀ : range rimMap ⊆ {p : Circle × closedBall (0 : ℂ) 1 | 1 / 2 < ‖(p.2 : ℂ)‖} :=
    hr₀ ▸ fun p (hp : ‖(p.2 : ℂ)‖ = 1) => show 1 / 2 < ‖(p.2 : ℂ)‖ by rw [hp]; norm_num
  refine ⟨fun y => ?_, fun {G} _ ψ hψ => ?_⟩
  · have hS := eq_top_of_pieces (x₀ := outsideIncl z₁ (torusMap hz₁ (1, 1))) hj₁ hj₂ hcov
      (fun _ => rfl) hmeet hQ hQ₀ (hr ▸ htQ) htQ₀ (hr ▸ hd) (hr₀ ▸ deformsInto_rim) rfl rfl
      (FundamentalGroup.map (outsideIncl z₁) (torusMap hz₁ (1, 1))).range
      (fun g => ⟨g, (mapOfEq_rfl_apply _ g).symm⟩) fun g => by
        obtain ⟨n, rfl⟩ := exists_eq_zpow_rimMap g
        refine ⟨FundamentalGroup.map (torusMap hz₁) (1, 1) longitudeClass ^ n, ?_⟩
        refine (map_zpow _ _ _).trans (Eq.trans ?_ (map_zpow _ _ _).symm)
        congr 1
        refine Eq.trans ?_ (mapOfEq_rfl_apply (z₁.comp κ)
          (FundamentalGroup.map rimMap (1, 1) longitudeClass)).symm
        exact ((map_comp_apply (outsideIncl z₁) (torusMap hz₁) _ _).symm.trans rfl).trans
          (map_comp_apply (z₁.comp κ) rimMap _ _)
    exact MonoidHom.mem_range.1 (hS ▸ Subgroup.mem_top y)
  · let χ : FundamentalGroup (Circle × closedBall (0 : ℂ) 1) (rimMap (1, 1)) →* G :=
      (zpowersHom G (ψ (FundamentalGroup.map (torusMap hz₁) (1, 1) longitudeClass))).comp
        ((Circle.fundamentalGroupEquiv 1).toMonoidHom.comp
          (FundamentalGroup.map ContinuousMap.fst _))
    have hL : χ (FundamentalGroup.map rimMap (1, 1) longitudeClass) =
        ψ (FundamentalGroup.map (torusMap hz₁) (1, 1) longitudeClass) := by
      show zpowersHom G _ (Circle.fundamentalGroupEquiv 1 _) = _
      refine (congrArg _ ((congrArg (Circle.fundamentalGroupEquiv 1)
        map_fst_rimMap_longitudeClass).trans fundamentalGroupEquiv_circleClass)).trans ?_
      rw [zpowersHom_apply]
      exact zpow_one _
    obtain ⟨Ψ, hΨ, -⟩ := exists_monoidHom_of_pieces (x₀ := outsideIncl z₁ (torusMap hz₁ (1, 1)))
      hj₁ hj₂ hcov (fun _ => rfl) hmeet hQ hQ₀ (hr ▸ htQ) htQ₀ (hr ▸ hd) (hr₀ ▸ deformsInto_rim)
      rfl rfl ht ψ χ fun a => by
        obtain ⟨i, j, rfl⟩ := exists_eq_zpow_mul_zpow a
        simp only [map_mul, map_zpow]
        rw [hψ, map_rimMap_meridianClass, map_one, hL]
    exact ⟨Ψ, MonoidHom.ext fun g => (congrArg Ψ (mapOfEq_rfl_apply _ g).symm).trans
      (DFunLike.congr_fun hΨ g)⟩

/-- **The map of the splice.** The fundamental group of the splice maps onto that of `M₁`,
carrying the axis to the axis, and homomorphisms with commuting values on what goes to the powers
of the axis factor through it. -/
theorem exists_surjective_monoidHom_of_splice [T2Space M₁] (hz₁ : IsOpenEmbedding z₁)
    {z₂ : C(Circle × ℂ, M₂)} (hz₂ : IsOpenEmbedding z₂)
    [PathConnectedSpace ↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ] [PathConnectedSpace ↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ]
    (hH₂ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z₂)))
    {a₁ : C(↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ, M)} {a₂ : C(↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ, M)}
    (ha₁ : IsClosedEmbedding a₁) (ha₂ : IsClosedEmbedding a₂)
    {c₂ : C(Circle, ↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ)} (hc₂ : ∀ u, (c₂ u : M₂) = z₂ (u, 1))
    (hC₂ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c₂)))
    (hcov : range a₁ ∪ range a₂ = univ)
    (hmeet : ∀ x y, a₁ x = a₂ y ↔ ∃ u, ‖u.2‖ = 1 ∧ z₁ u = x.1 ∧ z₂ u = y.1) :
    let x₁ := torusMap hz₁ (1, 1)
    let L := FundamentalGroup.map a₁ x₁
      (FundamentalGroup.map (torusMap hz₁) (1, 1) longitudeClass)
    let L₁ := FundamentalGroup.map (outsideIncl z₁) x₁
      (FundamentalGroup.map (torusMap hz₁) (1, 1) longitudeClass)
    ∃ r : FundamentalGroup M (a₁ x₁) →* FundamentalGroup M₁ (outsideIncl z₁ x₁),
      Surjective r ∧ r L = L₁ ∧
        ∀ (H : Type) [Group H] (φ : FundamentalGroup M (a₁ x₁) →* H),
          (∀ g g', r g ∈ Subgroup.zpowers L₁ → r g' ∈ Subgroup.zpowers L₁ →
            Commute (φ g) (φ g')) →
          ∃ Ψ : FundamentalGroup M₁ (outsideIncl z₁ x₁) →* H, φ = Ψ.comp r := by
  intro x₁ L L₁
  obtain ⟨hsurj, hext⟩ := filling hz₁
  obtain ⟨Q₁, hQ₁, htQ₁, hd₁⟩ := exists_annulusNhd hz₁
  obtain ⟨Q₂, hQ₂, htQ₂, hd₂⟩ := exists_annulusNhd hz₂
  obtain ⟨ht₁, hr₁⟩ := torusMap_spec hz₁
  obtain ⟨-, hr₂⟩ := torusMap_spec hz₂
  set t₁ := torusMap hz₁
  set t₂ := torusMap hz₂
  have hseam : ∀ p, a₁ (t₁ p) = a₂ (t₂ p) := fun p =>
    (hmeet _ _).2 ⟨(p.1, p.2), Circle.norm_coe p.2, rfl, rfl⟩
  have hmeet' : ∀ x y, a₁ x = a₂ y → ∃ p, t₁ p = x ∧ t₂ p = y := fun x y e => by
    obtain ⟨u, hu, hx, hy⟩ := (hmeet x y).1 e
    exact ⟨(u.1, ⟨u.2, mem_sphere_zero_iff_norm.2 hu⟩), Subtype.ext hx, Subtype.ext hy⟩
  have he : a₂ (t₂ (1, 1)) = a₁ (t₁ (1, 1)) := (hseam _).symm
  -- the degree on the outside in `M₂`
  have hC : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (t₂.comp longitude))) := by
    rwa [show t₂.comp longitude = c₂ from ContinuousMap.ext fun u => Subtype.ext (hc₂ u).symm]
  have hinj : Injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (outsideIncl z₂))) := by
    have h := hH₂.comp (bijective_homology_circle_prod_one 1)
    rw [← ConcreteCategory.coe_comp, ← Functor.map_comp, show
        TopCat.ofHom (⟨fun u => (u, 1), by fun_prop⟩ : C(Circle, Circle × ℂ)) ≫ TopCat.ofHom z₂ =
          TopCat.ofHom c₂ ≫ TopCat.ofHom (outsideIncl z₂) from
      TopCat.hom_ext (ContinuousMap.ext fun u => (hc₂ u).symm), Functor.map_comp,
      ConcreteCategory.coe_comp, Bijective.of_comp_iff _ hC₂] at h
    exact h.1
  set L₂ := FundamentalGroup.map t₂ (1, 1) longitudeClass with hL₂
  obtain ⟨χ, hχ1, hχ⟩ : ∃ χ : FundamentalGroup _ (t₂ (1, 1)) →* Multiplicative ℤ,
      χ L₂ = Multiplicative.ofAdd 1 ∧ ∀ g, g * (L₂ ^ (χ g).toAdd)⁻¹ ∈ commutator _ := by
    rw [hL₂, show FundamentalGroup.map t₂ (1, 1) longitudeClass = _ from map_longitudeClass t₂]
    exact exists_degree (t₂.comp longitude) hC
  have hmer : FundamentalGroup.map t₂ (1, 1) meridianClass ∈
      commutator (FundamentalGroup ↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ (t₂ (1, 1))) := by
    refine mem_commutator_of_map_eq_one (outsideIncl z₂) hinj ?_
    let j : C(Circle × closedBall (0 : ℂ) 1, M₂) := z₂.comp ⟨fun p => (p.1, p.2.1), by fun_prop⟩
    exact (map_comp_apply (outsideIncl z₂) t₂ (1, 1) meridianClass).symm.trans
      ((map_comp_apply j rimMap (1, 1) meridianClass).trans
        ((congrArg _ map_rimMap_meridianClass).trans (map_one _)))
  have hmer₁ : FundamentalGroup.map (outsideIncl z₁) x₁
      (FundamentalGroup.map t₁ (1, 1) meridianClass) = 1 := by
    let j : C(Circle × closedBall (0 : ℂ) 1, M₁) := z₁.comp ⟨fun p => (p.1, p.2.1), by fun_prop⟩
    exact (map_comp_apply (outsideIncl z₁) t₁ (1, 1) meridianClass).symm.trans
      ((map_comp_apply j rimMap (1, 1) meridianClass).trans
        ((congrArg _ map_rimMap_meridianClass).trans (map_one _)))
  have hkill : ∀ {H : Type} [Group H] (f : FundamentalGroup ↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ
      (t₂ (1, 1)) →* H), (∀ g g', Commute (f g) (f g')) → ∀ g, f g = f L₂ ^ (χ g).toAdd :=
    fun f hf g => by
      have h := map_eq_one_of_mem_commutator hf (hχ g)
      rwa [MonoidHom.map_mul, MonoidHom.map_inv, mul_inv_eq_one, MonoidHom.map_zpow] at h
  -- the map
  obtain ⟨r, hr₁', hr₂'⟩ := exists_monoidHom_of_pieces (x₀ := a₁ x₁) ha₁ ha₂ hcov hseam
    hmeet' hQ₁ hQ₂ (hr₁ ▸ htQ₁) (hr₂ ▸ htQ₂) (hr₁ ▸ hd₁) (hr₂ ▸ hd₂) rfl he ht₁
    (FundamentalGroup.map (outsideIncl z₁) x₁) ((zpowersHom _ L₁).comp χ) fun a => by
      obtain ⟨i, j, rfl⟩ := exists_eq_zpow_mul_zpow a
      have h2 : χ (FundamentalGroup.map t₂ (1, 1) meridianClass) = 1 :=
        map_eq_one_of_mem_commutator (fun _ _ => Commute.all _ _) hmer
      simp only [MonoidHom.map_mul, MonoidHom.map_zpow]
      rw [hmer₁, MonoidHom.comp_apply, MonoidHom.comp_apply, h2, hχ1, MonoidHom.map_one,
        zpowersHom_apply, toAdd_ofAdd, zpow_one]
  have hr₁a : ∀ g, r (FundamentalGroup.map a₁ x₁ g) =
      FundamentalGroup.map (outsideIncl z₁) x₁ g := fun g =>
    (congrArg r (mapOfEq_rfl_apply a₁ g).symm).trans (DFunLike.congr_fun hr₁' g)
  have hrsurj : Surjective r := fun y => by
    obtain ⟨g, rfl⟩ := hsurj y
    exact ⟨_, hr₁a g⟩
  refine ⟨r, hrsurj, hr₁a _, fun H _ φ hφ => ?_⟩
  -- values on the two pieces
  have hseamT : ∀ a, mapOfEq a₂ he (FundamentalGroup.map t₂ (1, 1) a) =
      FundamentalGroup.map a₁ x₁ (FundamentalGroup.map t₁ (1, 1) a) := fun a => by
    refine Eq.trans ?_ (map_comp_apply a₁ t₁ (1, 1) a)
    rw [← mapOfEq_rfl_apply t₂, ← MonoidHom.comp_apply, mapOfEq_comp t₂ a₂ rfl he he,
      ← mapOfEq_rfl_apply (a₁.comp t₁)]
    congr 2
    exact ContinuousMap.ext fun p => (hseam p).symm
  have hz : ∀ g, r (mapOfEq a₂ he g) ∈ Subgroup.zpowers L₁ := fun g => by
    rw [show r (mapOfEq a₂ he g) = L₁ ^ (χ g).toAdd from DFunLike.congr_fun hr₂' g]
    exact ⟨_, rfl⟩
  have hφ2 : ∀ g g', Commute (φ.comp (mapOfEq a₂ he) g) (φ.comp (mapOfEq a₂ he) g') :=
    fun g g' => hφ _ _ (hz g) (hz g')
  obtain ⟨Ψ, hΨ⟩ := hext (φ.comp (FundamentalGroup.map a₁ x₁))
    ((congrArg φ (hseamT meridianClass).symm).trans (map_eq_one_of_mem_commutator hφ2 hmer))
  have hΨr : ∀ g g', Commute ((Ψ.comp r).comp (mapOfEq a₂ he) g)
      ((Ψ.comp r).comp (mapOfEq a₂ he) g') := fun g g' => by
    obtain ⟨i, hi⟩ := hz g
    obtain ⟨j, hj⟩ := hz g'
    simp only [MonoidHom.comp_apply, ← hi, ← hj]
    exact (((Commute.refl L₁).zpow_zpow i j).map Ψ)
  have h₁ : ∀ g, φ (FundamentalGroup.map a₁ x₁ g) =
      Ψ (r (FundamentalGroup.map a₁ x₁ g)) := fun g => by
    rw [hr₁a]
    exact (DFunLike.congr_fun hΨ g).symm
  refine ⟨Ψ, MonoidHom.ext fun g => ?_⟩
  have hS := eq_top_of_pieces (x₀ := a₁ x₁) ha₁ ha₂ hcov hseam hmeet' hQ₁ hQ₂
    (hr₁ ▸ htQ₁) (hr₂ ▸ htQ₂) (hr₁ ▸ hd₁) (hr₂ ▸ hd₂) rfl he (φ.eqLocus (Ψ.comp r))
    (fun g => by
      show φ _ = Ψ (r _)
      rw [mapOfEq_rfl_apply]
      exact h₁ g)
    fun g => by
      show φ.comp (mapOfEq a₂ he) g = (Ψ.comp r).comp (mapOfEq a₂ he) g
      rw [hkill _ hφ2 g, hkill _ hΨr g]
      congr 1
      simp only [MonoidHom.comp_apply, L₂, hseamT]
      exact h₁ _
  exact (hS ▸ Subgroup.mem_top g : g ∈ φ.eqLocus (Ψ.comp r))

/-- The outside of a solid torus in a path connected manifold is path connected. -/
theorem pathConnectedSpace_outside [T2Space M₁] [PathConnectedSpace M₁] (hz₁ : IsOpenEmbedding z₁) :
    PathConnectedSpace ↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ := by
  set N := (z₁ '' {u | ‖u.2‖ < 1})ᶜ
  have hN : IsClosed N :=
    (hz₁.isOpenMap _ (isOpen_lt continuous_snd.norm continuous_const)).isClosed_compl
  let κ : C(Circle × closedBall (0 : ℂ) 1, M₁) := z₁.comp ⟨fun p => (p.1, p.2.1), by fun_prop⟩
  have hK : IsClosed (range κ) := (isCompact_range κ.continuous).isClosed
  let t : C(Circle × Circle, M₁) := (outsideIncl z₁).comp (torusMap hz₁)
  have htN : range t ⊆ N := range_subset_iff.2 fun p => (torusMap hz₁ p).2
  refine isPathConnected_iff_pathConnectedSpace.1 ⟨t (1, 1), htN (mem_range_self _),
    fun {x} hx => ?_⟩
  refine JoinedIn.symm ?_
  set γ := PathConnectedSpace.somePath x (t (1, 1))
  have hT : IsCompact (γ ⁻¹' range κ) := (hK.preimage γ.continuous).isCompact
  have hne : (γ ⁻¹' range κ).Nonempty :=
    ⟨1, show γ 1 ∈ range κ by rw [γ.target]; exact ⟨rimMap (1, 1), rfl⟩⟩
  obtain ⟨s, hs, hmin⟩ := hT.exists_isMinOn hne continuous_id.continuousOn
  have hlt : ∀ r, r < s → γ r ∈ N := fun r hr hmem => by
    obtain ⟨u, hu, e⟩ := hmem
    exact not_le.2 hr (hmin ⟨(u.1, ⟨u.2, mem_closedBall_zero_iff.2 hu.le⟩), e⟩ : s ≤ r)
  have hsN : γ s ∈ N := by
    rcases eq_or_lt_of_le (unitInterval.nonneg' : (0 : unitInterval) ≤ s) with h | h
    · rw [← h, γ.source]
      exact hx
    · have hmem : s ∈ closure (Ico 0 s) := by rw [closure_Ico h.ne]; exact right_mem_Icc.2 h.le
      refine hN.closure_subset_iff.2 ?_ (mem_closure_image γ.continuous.continuousAt hmem)
      rintro _ ⟨r, hr, rfl⟩
      exact hlt r hr.2
  obtain ⟨p, hp⟩ := hs
  have h1 : ‖(p.2 : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 p.2.2)
    (not_lt.1 fun hlt' => hsN ⟨(p.1, p.2.1), hlt', hp⟩)
  have hsub : ∀ r, γ.subpath 0 s r ∈ N := fun r => by
    have hr := mem_range_self (f := γ.subpath 0 s) r
    rw [Path.range_subpath_of_le _ _ _ unitInterval.nonneg'] at hr
    obtain ⟨q, hq, e⟩ := hr
    rw [← e]
    rcases hq.2.eq_or_lt with h | h
    · exact h ▸ hsN
    · exact hlt q h
  refine JoinedIn.trans (y := γ s) ⟨(γ.subpath 0 s).cast γ.source.symm rfl, hsub⟩ ?_
  refine ((isPathConnected_range t.continuous).joinedIn (γ s)
    ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 h1⟩), hp⟩ _ (mem_range_self _)).mono htN

/-- **Infection keeps the cyclic module.** If the Alexander module of `M₁` is cyclic on the core
of the solid torus, that of the splice is cyclic on the pushed axis. -/
theorem hasCyclicRootModule_of_infection [T2Space M₁] [T2Space M₂] [PathConnectedSpace M₁]
    [PathConnectedSpace M₂] (hz₁ : IsOpenEmbedding z₁)
    {z₂ : C(Circle × ℂ, M₂)} (hz₂ : IsOpenEmbedding z₂)
    (hH₂ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z₂)))
    {a₁ : C(↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ, M)} {a₂ : C(↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ, M)}
    (ha₁ : IsClosedEmbedding a₁) (ha₂ : IsClosedEmbedding a₂)
    {c₂ : C(Circle, ↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ)} (hc₂ : ∀ u, (c₂ u : M₂) = z₂ (u, 1))
    (hC₂ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c₂)))
    (hcov : range a₁ ∪ range a₂ = univ)
    (hmeet : ∀ x y, a₁ x = a₂ y ↔ ∃ u, ‖u.2‖ = 1 ∧ z₁ u = x.1 ∧ z₂ u = y.1)
    (h : HasCyclicRootModule M₁ ⟨fun u => z₁ (u, 0), by fun_prop⟩) :
    HasCyclicRootModule M (a₂.comp c₂) := by
  have hα : a₁.comp ((torusMap hz₁).comp longitude) = a₂.comp c₂ := ContinuousMap.ext fun u =>
    (hmeet _ _).2 ⟨(u, 1), by simp, rfl, (hc₂ u).symm⟩
  have hhom : (⟨fun u => z₁ (u, 0), by fun_prop⟩ : C(Circle, M₁)).Homotopic
      ((outsideIncl z₁).comp ((torusMap hz₁).comp longitude)) :=
    ⟨{ toFun := fun p => z₁ (p.2, ((p.1 : ℝ) : ℂ))
       continuous_toFun := by fun_prop
       map_zero_left := fun u => by simp
       map_one_left := fun u => by
         show z₁ (u, _) = z₁ (u, ((1 : Circle) : ℂ))
         simp }⟩
  have := pathConnectedSpace_outside hz₁
  have := pathConnectedSpace_outside hz₂
  obtain ⟨r, hr, hrα, hfac⟩ :=
    exists_surjective_monoidHom_of_splice hz₁ hz₂ hH₂ ha₁ ha₂ hc₂ hC₂ hcov hmeet
  have hL : ∀ {Y : Type} [TopologicalSpace Y] (f : C(↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ, Y)),
      FundamentalGroup.map f _ (FundamentalGroup.map (torusMap hz₁) (1, 1) longitudeClass) =
        loopClass (f.comp ((torusMap hz₁).comp longitude)) := fun f =>
    (map_comp_apply f (torusMap hz₁) _ _).symm.trans (map_longitudeClass (f.comp (torusMap hz₁)))
  have hrα' := ((congrArg r (hL a₁)).symm.trans hrα).trans (hL (outsideIncl z₁))
  refine hα ▸ hasCyclicRootModule_of_factors (α := a₁.comp ((torusMap hz₁).comp longitude))
    (β := (outsideIncl z₁).comp ((torusMap hz₁).comp longitude))
    r hr hrα' (fun H _ φ hφ => hfac H φ fun g g' hg hg' => hφ g g' ?_ ?_)
    (hasCyclicRootModule_of_homotopic hhom h)
  · exact hL (outsideIncl z₁) ▸ hg
  · exact hL (outsideIncl z₁) ▸ hg'

end FarTopology.Rank.InfectionModule

end
