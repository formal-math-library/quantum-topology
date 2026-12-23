/-
A fibre on a middle level misses a disc of one of the sides.
-/
import Canon.Bridge.Proofs.Manifold3.PuncturedLevelInjective
import Canon.Bridge.Proofs.Manifold3.PuncturedLevelSplit
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.SideGroups
import Canon.Lemmas.Manifold3.SeifertIsotopy.TwoConeCommutator
import Canon.Lemmas.Manifold3.SeifertIsotopy.TwoConeKernel
import Canon.Lemmas.Surface.PointPush.PantsGroup
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Assembly
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Compress.Meridian
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Position

/-!
# The level is compressible off the fibre

On a middle level of the sweep-out let the image of an exceptional fibre of good multiplicity lie.
If every essential disc of the two sides met it, the level less the curve would inject in the
complement, which would then fibre with the group of the upper side, free on two generators, as
kernel.  That leaves the cones `(2, 3)`, `(3, 3)` and `(2, 4)` with a hyperbolic triangle, and
there the curve pushed up would be a power of the commutator of the two generators, whose image in
the orbifold group has infinite order, while that of the curve has finite order.

## Main results

* `Manifold3.SeifertIsotopy.exists_sideDisc_disjoint`
-/

open Set Function Topology Filter FundamentalGroup NormalSurfaces.SeifertClass
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A good multiplicity beside cones `(2, 3)`, `(3, 3)` or `(2, 4)` with the divisibility of a
fibred complement makes a hyperbolic triangle. -/
theorem hyperbolic_of_cases {β : Fin 3 → ℤ} (h3 : ∀ i, i ≠ 0 → 3 ≤ β i) {i j l : Fin 3}
    (hi : IsGoodIndex β i) (hji : j ≠ i) (hli : l ≠ i) {α q r : ℕ}
    (hα : (α : ℤ) = β i) (hq : (q : ℤ) = β j) (hr : (r : ℤ) = β l)
    (hc : (q = 2 ∧ r = 3 ∨ q = 3 ∧ r = 2) ∧ ¬2 ∣ α ∧ ¬3 ∣ α ∨ (q = 3 ∧ r = 3) ∧ ¬3 ∣ α ∨
      (q = 2 ∧ r = 4 ∨ q = 4 ∧ r = 2) ∧ ¬2 ∣ α) :
    q * r + α * r + α * q < α * q * r := by
  obtain ⟨h1, h2⟩ := And.intro (h3 1 (by decide)) (h3 2 (by decide))
  unfold IsGoodIndex at hi
  suffices h : (q = 2 ∧ r = 3 ∨ q = 3 ∧ r = 2) ∧ 7 ≤ α ∨ (q = 3 ∧ r = 3) ∧ 4 ≤ α ∨
      (q = 2 ∧ r = 4 ∨ q = 4 ∧ r = 2) ∧ 5 ≤ α by
    rcases h with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩ |
      ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ <;> omega
  split_ifs at hi with h
  · have hv : ∀ n, β n = 2 ∨ β n = 3 ∨ β n = 5 := fun n => by
      fin_cases n <;> simp only [Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;> omega
    have := hv j
    have := hv l
    omega
  · have hj := hi j
    have hl := hi l
    rcases hc with ⟨hc, hd, hd'⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩
    · refine Or.inl ⟨hc, le_of_not_gt fun hα7 => h ?_⟩
      obtain ⟨u, v, hu2, hv3, hvu, hiv⟩ : ∃ u v, β u = 2 ∧ β v = 3 ∧ i ≠ u ∧ i ≠ v := by
        rcases hc with ⟨hq2, hr3⟩ | ⟨hq3, hr2⟩
        exacts [⟨j, l, by omega, by omega, hji.symm, hli.symm⟩,
          ⟨l, j, by omega, by omega, hli.symm, hji.symm⟩]
      obtain rfl : u = 0 := by_contra fun hu0 => by
        have := h3 u hu0
        omega
      refine ⟨hu2, ?_⟩
      have hv0 : v ≠ 0 := fun e => by rw [e, hu2] at hv3; omega
      have hi5 : β i = 5 := by omega
      fin_cases i <;> fin_cases v <;> simp_all
    · exact Or.inr (Or.inl ⟨hc, by omega⟩)
    · exact Or.inr (Or.inr ⟨hc, by omega⟩)

/-- A free group of rank two has no centre. -/
theorem center_eq_bot_of_mulEquiv_freeGroup {G : Type*} [Group G]
    (h : Nonempty (G ≃* FreeGroup (Fin 2))) : Subgroup.center G = ⊥ := by
  obtain ⟨φ⟩ := h
  refine (Subgroup.eq_bot_iff_forall _).2 fun w hw => φ.injective ?_
  rw [map_one]
  refine Subgroup.mem_bot.1 (FreeGroup.center_eq_bot.le (Subgroup.mem_center_iff.2 fun g => ?_))
  obtain ⟨g, rfl⟩ := φ.surjective g
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hw]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  {B : SeifertBlocks o α β a b} {hβ : ∀ i, 0 < β i} {I : SeifertSymbol} {ε : ℝ}

omit [ConnectedSpace M] in
/-- The other two multiplicities are those of the other two cores. -/
theorem exists_indices_eq {i : Fin 3} (hβ2 : ∀ i, 2 ≤ β i)
    (P : SeifertFibration.ExteriorPresentation o (B.fibration hβ) I (B.coreTube hβ i).core) :
    ∃ j l, j ≠ i ∧ l ≠ i ∧ j ≠ l ∧ (P.q : ℤ) = β j ∧ (P.r : ℤ) = β l := by
  have hne : ∀ j k : Fin 3, (B.coreTube hβ j).core = (B.coreTube hβ k).core → j = k := by
    intro j k h
    rw [B.core_coreTube hβ, B.core_coreTube hβ] at h
    obtain ⟨s, hs⟩ := h.ge ⟨0, rfl⟩
    exact ((B.torus_eq_iff _ _ _ _ _ _).1 hs).1
  have key : ∀ j, j ≠ i → ∃ s : Bool, (B.coreTube hβ j).core = (P.sideTube s).core ∧
      β j = ((cond s P.r P.q : ℕ) : ℤ) := by
    intro j hj
    have h2 : 2 ≤ (B.coreTube hβ j).α := by
      have := B.coreTube_α hβ j
      have := hβ2 j
      omega
    rcases P.exceptional _ h2 with h | ⟨s, hs⟩
    · exact absurd (hne _ _ h) hj
    · refine ⟨s, hs, ?_⟩
      rw [← P.side_α s, ← B.coreTube_α hβ j,
        (B.coreTube hβ j).α_eq_of_fibreMk_eq (P.sideTube s) ((P.sideTube s).mem_core_iff.1
          ((Set.ext_iff.1 hs _).1 ((B.coreTube hβ j).mem_core_iff.2 rfl)))]
  obtain ⟨j, l, hj, hl, hjl⟩ : ∃ j l : Fin 3, j ≠ i ∧ l ≠ i ∧ j ≠ l :=
    (show ∀ n : Fin 3, ∃ j l : Fin 3, j ≠ n ∧ l ≠ n ∧ j ≠ l by decide) i
  obtain ⟨s, hs, hsj⟩ := key j hj
  obtain ⟨s', hs', hsl⟩ := key l hl
  have hss : s ≠ s' := fun h => hjl (hne _ _ (hs.trans (h ▸ hs'.symm)))
  cases s <;> cases s'
  exacts [absurd rfl hss, ⟨j, l, hj, hl, hjl, hsj.symm, hsl.symm⟩,
    ⟨l, j, hl, hj, hjl.symm, hsl.symm, hsj.symm⟩, absurd rfl hss]

/-- **The level is compressible off the fibre.** -/
theorem exists_sideDisc_disjoint (hI : I.IsNormalised)
    (hB : (B.fibration hβ).HasInvariants o I) (hsmall : I.IsSmallBase) (hβ2 : ∀ i, 2 ≤ β i)
    (hβ3 : ∀ i, i ≠ 0 → 3 ≤ β i) (hs : B.IsSweep ε)
    (hε : ε ≤ 1 / 1000) (hprofile : IsSaddleProfile (SeifertBlocks.Sweep.profile ε))
    (f : M ≃ₜ M) (i : Fin 3) (hi : IsGoodIndex β i) (k : M ≃ₜ M)
    (t : ℝ) (ht : t ∈ Ioo (SeifertBlocks.Sweep.lowSaddle ε) (SeifertBlocks.Sweep.highSaddle ε))
    (hsub : k '' (f '' coreSet B i) ⊆ B.height ε ⁻¹' {t}) :
    ∃ A ∈ ({B.height ε ⁻¹' Iic t, B.height ε ⁻¹' Ici t} : Set (Set M)), ∃ D,
      IsSideDisc (B.height ε ⁻¹' {t}) A D ∧ Disjoint D (k '' (f '' coreSet B i)) := by
  by_contra hno
  push Not at hno
  obtain ⟨hUpc, hUpf⟩ := hs.exists_freeBasis_above hε hprofile ht
  obtain ⟨hDownc, hDownf⟩ := hs.exists_freeBasis_below hε hprofile ht
  obtain ⟨δ, Θ, hΘ, -, hreg⟩ := hs.exists_isBandFlow (t := t) ⟨by
    linarith [ht.1, hs.values_ordered.1], by
    linarith [ht.2, hs.values_ordered.2.2]⟩ ht.1.ne' ht.2.ne
  set h := B.height ε
  have hh : Continuous h := (B.contMDiff_height ε).continuous
  have hLP := hasPlaneCharts_level (B.contMDiff_height ε) (t := t) fun x hx => hreg x (by
    rw [show h x = t from hx, sub_self, abs_zero]
    exact hΘ.pos.le)
  have hL : Canon.HasPlaneCharts ↥(h ⁻¹' {t}) := hLP
  -- the exterior presentation carried to the curve
  set V := B.coreTube hβ i
  have hα2 : 2 ≤ V.α := by
    have : (V.α : ℤ) = β i := B.coreTube_α hβ i
    have := hβ2 i
    omega
  obtain ⟨P⟩ := SeifertFibration.nonempty_exteriorPresentation hB hsmall V hα2
  obtain ⟨hq2, hr2, -⟩ := P.two_le hI
  let g : M ≃ₜ M := f.trans k
  let γ : C(Circle, M) := (g : C(M, M)).comp (SeifertFibration.coreLoop P.tube)
  have hγr : range γ = k '' (f '' coreSet B i) := by
    rw [ContinuousMap.coe_comp, range_comp, SeifertFibration.range_coreLoop, P.core_eq,
      B.core_coreTube hβ, image_image]
    rfl
  have hγi : Injective γ := g.injective.comp (SeifertFibration.injective_coreLoop P.tube)
  have hγL : range γ ⊆ h ⁻¹' {t} := hγr ▸ hsub
  have hnull : ¬γ.Nullhomotopic := fun hn => by
    refine SeifertFibration.not_nullhomotopic_coreLoop hI hB hsmall P.tube
      (by rw [P.tube_α_eq]; exact hα2) ?_
    have := hn.comp_right (g.symm : C(M, M))
    rwa [← ContinuousMap.comp_assoc, show (g.symm : C(M, M)).comp (g : C(M, M)) =
      ContinuousMap.id M from ContinuousMap.ext fun x => g.symm_apply_apply x,
      ContinuousMap.id_comp] at this
  have hinj := injective_map_puncturedLevel hh hΘ hL hγL hnull fun A hA D hD hDA hdisj =>
    hno A hA D ⟨hD, hDA⟩ (hγr ▸ hdisj)
  let E : ↥V.coreᶜ ≃ₜ ↥(range γ)ᶜ := g.subtype fun x => by
    rw [mem_compl_iff, mem_compl_iff, hγr, show V.core = coreSet B i from B.core_coreTube hβ i,
      image_image]
    exact not_congr g.injective.mem_set_image.symm
  let bm := boundaryMap P.tube P.boundary_mem (1, 1)
  let Φ := MulEquiv.ofBijective (FundamentalGroup.map (E : C(↥V.coreᶜ, ↥(range γ)ᶜ)) bm)
    (map_homeomorph_bijective E bm)
  have hh1 : Φ P.h ≠ 1 := fun e => one_ne_zero <| P.isTwoConeGroup.eq_zero_of_zpow_eq_one
    (by omega) (by omega) (n := 1) (by rw [zpow_one]; exact Φ.injective (e.trans (map_one _).symm))
  have hhc : Φ P.h ∈ Subgroup.center _ := Subgroup.mem_center_iff.2 fun u => by
    obtain ⟨u, rfl⟩ := Φ.surjective u
    rw [← map_mul, ← map_mul]
    exact congrArg _ (P.isTwoConeGroup.commute_fibre u).eq
  -- the fibring
  have hto : IsOpenEmbedding P.tube.openTube := P.tube.isTube_openTube.isOpenEmbedding
  have hcore : ∀ v, SeifertFibration.coreLoop P.tube v = P.tube.openTube (0, v) := fun v =>
    congrArg P.tube.toFun (Prod.ext (Subtype.ext (discMap_zero 0 1).symm) rfl)
  have hone : (1 : Circle) ≠ -1 := fun e => by
    have := congrArg (fun u : Circle => (u : ℂ).re) e
    norm_num at this
  have hN : g '' (P.tube.openTube '' {a | a.2 ≠ (-1 : Circle)}) ∈ 𝓝 (γ 1) :=
    (g.isOpenMap _ (hto.isOpenMap _ (isOpen_ne_fun continuous_snd continuous_const))).mem_nhds
      ⟨_, ⟨((0 : ℂ), (1 : Circle)), hone, rfl⟩, congrArg g (hcore 1).symm⟩
  obtain ⟨x, p, θ, ℓ, hℓN, hℓ1, hθh, hupinj, hker⟩ := exists_fibring_of_puncturedLevel hh hΘ hL
    (hs.isConnected_level_between hε hprofile ht) hγi hγL hinj hUpc hDownc
    (fun x => center_eq_bot_of_mulEquiv_freeGroup ⟨(hUpf x).choose⟩)
    (fun x => center_eq_bot_of_mulEquiv_freeGroup (hDownf x)) hhc hh1 hN
  let Φ' := Φ.trans (fundamentalGroupMulEquivOfPath p)
  have hG := P.isTwoConeGroup.map_mulEquiv Φ'
  -- the meridian goes to a generator
  have hμeq : Φ' (peripheralMeridian P.x P.y P.h P.tube.α P.β I.b) =
      peripheralMeridian (Φ' P.x) (Φ' P.y) (Φ' P.h) P.tube.α P.β I.b := by
    simp only [peripheralMeridian, map_mul, map_pow, map_inv, map_zpow]
  have hm : θ (peripheralMeridian (Φ' P.x) (Φ' P.y) (Φ' P.h) P.tube.α P.β I.b) =
        Multiplicative.ofAdd 1 ∨
      θ (peripheralMeridian (Φ' P.x) (Φ' P.y) (Φ' P.h) P.tube.α P.β I.b) =
        Multiplicative.ofAdd (-1) := by
    obtain ⟨c, hc⟩ := exists_circleMap ℓ
    let c' : C(Circle, ↥V.coreᶜ) := (E.symm : C(↥(range γ)ᶜ, ↥V.coreᶜ)).comp c
    obtain ⟨n, hn⟩ := SeifertFibration.exists_meridian_pow_of_mapsTo_arc P c' fun z => by
      obtain ⟨s, rfl⟩ := exists_unitInterval_exp_eq z
      obtain ⟨y, hy, hyc⟩ := hℓN s
      show g.symm (c (Circle.exp (2 * Real.pi * s)) : M) ∈ _
      rw [hc, ← hyc, g.symm_apply_apply]
      exact hy
    have h1 := hn.map (E : C(↥V.coreᶜ, ↥(range γ)ᶜ))
    rw [show (E : C(↥V.coreᶜ, ↥(range γ)ᶜ)).comp c' = c from
      ContinuousMap.ext fun z => E.apply_symm_apply (c z)] at h1
    obtain ⟨d, hd⟩ := isConj_iff.1 (((representsLoop_mulEquivOfPath_iff p).2 h1).isConj
      (representsLoop_fromPath ℓ c hc))
    set μ := θ (peripheralMeridian (Φ' P.x) (Φ' P.y) (Φ' P.h) P.tube.α P.β I.b)
    have h2 : μ ^ n = Multiplicative.ofAdd 1 := by
      rw [← hℓ1, ← hd, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul,
        ← map_zpow, ← hμeq, ← map_zpow]
      rfl
    have h3 := congrArg Multiplicative.toAdd h2
    rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at h3
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h3 with ⟨-, e⟩ | ⟨-, e⟩
    exacts [Or.inl (by rw [← ofAdd_toAdd μ, e]), Or.inr (by rw [← ofAdd_toAdd μ, e])]
  -- the kernel is free on the images of the basis
  obtain ⟨φ, hφ⟩ := hs.exists_coreBasis_above hε hprofile ht x
  set inc := FundamentalGroup.map (upperSideInclusion hγL) x
  set g₁ := inc (φ.symm (.of 0))
  set g₂ := inc (φ.symm (.of 1))
  have hlift : FreeGroup.lift ![g₁, g₂] = inc.comp φ.symm.toMonoidHom :=
    FreeGroup.ext_hom _ _ fun j => by fin_cases j <;> simp [g₁, g₂]
  have hfree : Injective (FreeGroup.lift ![g₁, g₂]) := by
    rw [hlift]
    exact hupinj.comp φ.symm.injective
  have hK : θ.ker = Subgroup.closure {g₁, g₂} := by
    rw [hker, ← Matrix.range_cons_cons_empty g₁ g₂ ![], ← FreeGroup.range_lift_eq_closure, hlift,
      MonoidHom.range_comp, (MonoidHom.range_eq_top (f := φ.symm.toMonoidHom)).2 φ.symm.surjective,
      ← MonoidHom.range_eq_map]
  have hθhΦ : θ (Φ' P.h) ≠ 1 := hθh
  -- the cases
  obtain ⟨j, l, hji, hli, hjl, hqj, hrl⟩ := exists_indices_eq hβ2 P
  have hαi : (P.tube.α : ℤ) = β i := by rw [P.tube_α_eq]; exact B.coreTube_α hβ i
  have hqr : 3 ≤ P.q ∨ 3 ≤ P.r := by
    rcases eq_or_ne j 0 with rfl | hj
    · exact Or.inr (by have := hβ3 l hjl.symm; omega)
    · exact Or.inl (by have := hβ3 j hj; omega)
  have hcop : ∀ q a, (q, a) ∈ I.pairs → IsCoprime (q : ℤ) a := fun q a hqa =>
    (hI (q, a) hqa).2.2
  have ha : IsCoprime (P.q : ℤ) P.a := hcop _ _ (by rw [P.pairs_eq]; simp)
  have hb : IsCoprime (P.r : ℤ) P.b := hcop _ _ (by rw [P.pairs_eq]; simp)
  have hcases := hG.cases_of_ker_eq_closure_pair hq2 hr2 hqr ha hb θ hθhΦ hK hm
  have hu := IsTwoConeGroup.isCoprime_of_peripheralMeridian hm
  have hc3 : (P.q = 2 ∧ P.r = 3 ∨ P.q = 3 ∧ P.r = 2) ∨ (P.q = 3 ∧ P.r = 3) ∨
      (P.q = 2 ∧ P.r = 4 ∨ P.q = 4 ∧ P.r = 2) :=
    hcases.imp And.left (Or.imp And.left And.left)
  have hhyp := hyperbolic_of_cases hβ3 hi hji hli hαi hqj hrl hcases
  -- the map to the orbifold group
  obtain ⟨χ, hsur, hχ, hχx, hχy, hχh⟩ := SeifertFibration.exists_orbifoldMap P
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let val : C(↥(range γ)ᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let q : Path (val (upperSideInclusion hγL x)) P.basePoint := PathConnectedSpace.somePath _ _
  let π := χ.comp ((fundamentalGroupMulEquivOfPath q).toMonoidHom.comp
    (FundamentalGroup.map val (upperSideInclusion hγL x)))
  have hinf : ¬IsOfFinOrder ⁅π g₁, π g₂⁆ := by
    have hg : ∀ j : Fin 2, ∃ (n : Fin 3) (m : ℤ) (u : OrbifoldGroup true 0 P.indices),
        ¬(P.indices n : ℤ) ∣ m ∧ π (inc (φ.symm (.of j))) = u * triangleCone P.indices n ^ m * u⁻¹ ∧
          (if n = 0 then (B.coreTube hβ j.succ).core = V.core
            else (B.coreTube hβ j.succ).core = (P.sideTube (decide (n = 2))).core) := by
      intro j
      obtain ⟨c, hci, hcr, hc⟩ := hφ j
      set w := fundamentalGroupMulEquivOfPath q
        (FundamentalGroup.map val _ (inc (φ.symm (.of j))))
      have hw : RepresentsLoop w c := by
        refine (representsLoop_mulEquivOfPath_iff q).2 ?_
        rw [← FundamentalGroup.map_comp_apply val (upperSideInclusion hγL) x]
        exact hc
      have hT : 2 ≤ (B.coreTube hβ j.succ).α := by
        have := B.coreTube_α hβ j.succ
        have := hβ2 j.succ
        omega
      rcases hw.of_range_eq hci (SeifertFibration.injective_coreLoop (B.coreTube hβ j.succ))
        (by rw [SeifertFibration.range_coreLoop, B.core_coreTube hβ, hcr]) with h' | h'
      · exact SeifertFibration.exists_cone_zpow_of_representsLoop hI P hχx hχy hχh _ hT h'
      · obtain ⟨n, m, u, hm', hu', hif⟩ :=
          SeifertFibration.exists_cone_zpow_of_representsLoop hI P hχx hχy hχh _ hT h'
        refine ⟨n, -m, u, by rwa [dvd_neg], ?_, hif⟩
        show χ w = _
        rw [← inv_inv (χ w), ← map_inv, hu', zpow_neg]
        group
    obtain ⟨n, m, u, hm₁, hu₁, hif⟩ := hg 0
    obtain ⟨n', m', u', hm₂, hu₂, hif'⟩ := hg 1
    have hnn : n ≠ n' := by
      rintro rfl
      have he : (B.coreTube hβ (Fin.succ 0)).core = (B.coreTube hβ (Fin.succ 1)).core := by
        split_ifs at hif hif' with h0
        exacts [hif.trans hif'.symm, hif.trans hif'.symm]
      rw [B.core_coreTube hβ, B.core_coreTube hβ] at he
      obtain ⟨s, hs'⟩ := he.ge ⟨0, rfl⟩
      exact absurd ((B.torus_eq_iff _ _ _ _ _ _).1 hs').1 (by decide)
    rw [show π g₁ = _ from hu₁, show π g₂ = _ from hu₂]
    exact not_isOfFinOrder_commutator_conj_cone (P.two_le_indices hI) hhyp hnn hm₁ hm₂ u u'
  -- the curve pushed to the upper side
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ v, Θ s (γ v) ∈ g '' range P.tube.openTube := by
    have h0 : ∀ v : Circle, ∀ᶠ z in 𝓝 ((0 : ℝ), v), Θ z.1 (γ z.2) ∈ g '' range P.tube.openTube :=
      fun v => by
      refine (hΘ.continuous.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd)))
        |>.continuousAt.eventually (IsOpen.mem_nhds (g.isOpenMap _ hto.isOpen_range) ?_)
      show Θ 0 (γ v) ∈ _
      rw [hΘ.map_zero]
      exact ⟨_, ⟨((0 : ℂ), v), rfl⟩, congrArg g (hcore v).symm⟩
    exact (isCompact_univ.eventually_forall_of_forall_eventually (P := fun s v =>
      Θ s (γ v) ∈ g '' range P.tube.openTube) (x₀ := (0 : ℝ)) fun v _ => h0 v).mono
        fun s h v => h v trivial
  obtain ⟨s, ⟨hsu, hs0⟩, hsδ⟩ : ∃ s : ℝ, ((∀ v, Θ s (γ v) ∈ g '' range P.tube.openTube) ∧
      0 < s) ∧ s ≤ δ := by
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hnear
    refine ⟨min (η / 2) δ, ⟨hball ?_, lt_min (by linarith) hΘ.pos⟩, min_le_right _ _⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by linarith) hΘ.pos)]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hheight : ∀ v, t < h (Θ s (γ v)) := fun v => by
    have hv : h (γ v) = t := hγL (mem_range_self v)
    rw [hΘ.height s _ (by rw [hv, sub_self, abs_zero]; exact hΘ.pos.le)
      (by rw [hv, add_sub_cancel_left, abs_of_pos hs0]; exact hsδ), hv]
    linarith
  let cU : C(Circle, ↥{x : M | t < h x}) := ⟨fun v => ⟨Θ s (γ v), hheight v⟩,
    (hΘ.continuous.comp (continuous_const.prodMk γ.continuous)).subtype_mk _⟩
  have := isPathConnected_iff_pathConnectedSpace.1 hUpc
  obtain ⟨u, hu'⟩ := exists_representsLoop x cU
  set cC : C(Circle, ↥(range γ)ᶜ) := (upperSideInclusion hγL).comp cU
  set z := inc u
  have hzc : RepresentsLoop z cC := hu'.map (upperSideInclusion hγL)
  have hθz : θ z = 1 := by
    have : z ∈ θ.ker := hker.ge ⟨u, rfl⟩
    exact this
  have hhom : (val.comp cC).Homotopic γ :=
    ContinuousMap.Homotopic.symm ⟨{
      toFun := fun r => Θ ((r.1 : ℝ) * s) (γ r.2)
      continuous_toFun := hΘ.continuous.comp
        ((Continuous.mul (by fun_prop) continuous_const).prodMk (γ.continuous.comp continuous_snd))
      map_zero_left := fun v => by simp [hΘ.map_zero]
      map_one_left := fun v => by simp; rfl }⟩
  have hfin : IsOfFinOrder (π z) := SeifertFibration.isOfFinOrder_map_image_coreLoop hI P hsur hχ
    (by exact hhyp) g
    ((representsLoop_mulEquivOfPath_iff q).2 ((hzc.map val).of_homotopic hhom))
  obtain ⟨c, hc⟩ : ∃ c, c * z * c⁻¹ ∈ Subgroup.closure {Φ' P.x * Φ' P.y, Φ' P.h} := by
    let c' : C(Circle, ↥V.coreᶜ) := (E.symm : C(↥(range γ)ᶜ, ↥V.coreᶜ)).comp cC
    obtain ⟨v, -, -, -, hv⟩ :=
      SeifertFibration.exists_torusClass_of_mapsTo_openTube P c' fun w => by
        obtain ⟨y, hy, hyw⟩ := hsu w
        show g.symm (Θ s (γ w)) ∈ _
        rw [← hyw, g.symm_apply_apply]
        exact hy
    have h1 := hv.map (E : C(↥V.coreᶜ, ↥(range γ)ᶜ))
    rw [show (E : C(↥V.coreᶜ, ↥(range γ)ᶜ)).comp c' = cC from
      ContinuousMap.ext fun w => E.apply_symm_apply (cC w)] at h1
    obtain ⟨c, hc⟩ := isConj_iff.1 (hzc.isConj ((representsLoop_mulEquivOfPath_iff p).2 h1))
    refine ⟨c, hc ▸ ?_⟩
    have hmem : Φ' (FundamentalGroup.map (boundaryMap P.tube P.boundary_mem) (1, 1) v) ∈
        (Subgroup.closure {P.x * P.y, P.h}).map Φ'.toMonoidHom :=
      ⟨_, P.range_eq.le ⟨v, rfl⟩, rfl⟩
    rw [MonoidHom.map_closure, image_pair, MulEquiv.coe_toMonoidHom, map_mul] at hmem
    exact hmem
  have hz1 := hG.eq_one_of_isOfFinOrder_map hc3 ha hb hθhΦ hu hfree hK hc hθz π hinf hfin
  have h1 : RepresentsLoop (1 : FundamentalGroup M (val (upperSideInclusion hγL x))) γ := by
    have := (hzc.map val).of_homotopic hhom
    rwa [hz1, map_one] at this
  exact hnull (h1.eq_one_iff_nullhomotopic.1 rfl)

end Manifold3.SeifertIsotopy

end
