/-
The planes of one toral piece: fibres, pairs of planes and the two planes of a small piece.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.ToralPlaneSystem
import Canon.Bridge.Proofs.JSJ.Cut
import Canon.Bridge.Proofs.TorusTheorem.Malnormal.Main
import Canon.Manifold3.TorusDecomposition.Proofs.IndexTwo
import Canon.Manifold3.TorusDecomposition.Proofs.SeifertTrees.FibreClass

/-!
# The planes of one piece

In a Seifert piece that is not virtually boundary a fibre spans a normal subgroup with a power in
each plane group, two planes share only such powers up to powers, and two squares do not commute.
A piece that is virtually boundary with a group that is not commutative has two planes, exchanged
by its group, and its squares commute.

## Main results

* `LowDimensionalTopology.Chambers.exists_isFibreElement`
* `LowDimensionalTopology.Chambers.exists_pow_eq_of_two_planes`
* `LowDimensionalTopology.Chambers.exists_not_commute_sq`
* `LowDimensionalTopology.Chambers.exists_two_planes`
-/

noncomputable section

open Set Function MulAction
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece manifoldBoundary curveClass)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open NormalSurfaces.TorusUniqueness (IsToralPiece IsVirtuallyBoundary)

namespace LowDimensionalTopology.Chambers

/-- The fundamental group of a product of two spaces with abelian groups is abelian. -/
private theorem commute_fundamentalGroup_prod {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y]
    (hX : ∀ (x : X) (a b : FundamentalGroup X x), Commute a b)
    (hY : ∀ (y : Y) (a b : FundamentalGroup Y y), Commute a b) (p : X × Y)
    (a b : FundamentalGroup (X × Y) p) : Commute a b :=
  (Path.Homotopic.prod_projLeft_projRight (a₁ := p.1) (b₁ := p.2) (a * b)).symm.trans
    ((congrArg₂ Path.Homotopic.prod
      (show FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ p (a * b) =
          FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ p (b * a) by
        rw [map_mul, map_mul]; exact (hX _ _ _).eq)
      (show FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ p (a * b) =
          FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ p (b * a) by
        rw [map_mul, map_mul]; exact (hY _ _ _).eq)).trans
      (Path.Homotopic.prod_projLeft_projRight (a₁ := p.1) (b₁ := p.2) (b * a)))

variable {X : Type} [TopologicalSpace X] {x₀ : X}

/-- A fibre of a piece: of infinite order, sent by conjugation to itself or its inverse, with a
power in each plane group. -/
structure IsFibreElement (x₀ : X) (t : FundamentalGroup X x₀) : Prop where
  /-- It has infinite order. -/
  not_isOfFinOrder : ¬ IsOfFinOrder t
  /-- Its conjugates are itself and its inverse. -/
  conj_eq : ∀ g, g * t * g⁻¹ = t ∨ g * t * g⁻¹ = t⁻¹
  /-- A power fixes each plane. -/
  power_fixes : ∀ w : Piece x₀ (manifoldBoundary 3 X), ∃ m : ℤ, m ≠ 0 ∧ t ^ m • w = w

/-- **A Seifert piece has a fibre.** -/
theorem exists_isFibreElement (hX : IsToralPiece X) (S : Manifold3.SeifertFibration X) (x₀ : X) :
    ∃ t : FundamentalGroup X x₀, NormalSurfaces.TorusFamily.IsOrbitClass S t ∧
      IsFibreElement x₀ t := by
  have : T2Space X := S.isOrientableManifold.t2Space
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  obtain ⟨t, ht⟩ := NormalSurfaces.TorusUniqueness.exists_isOrbitClass S x₀
  refine ⟨t, ht, NormalSurfaces.TorusUniqueness.not_isOfFinOrder_of_isOrbitClass hX ht,
    fun g => ?_, fun w => ?_⟩
  · obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    have e : fundamentalGroupMulEquivOfPath l t = g * t * g⁻¹ := by
      have hg : g = (qmk l : FundamentalGroup X x₀) := hl.symm
      subst hg
      rfl
    exact e ▸ NormalSurfaces.TorusUniqueness.eq_or_inv_of_isOrbitClass ht (ht.mulEquivOfPath l)
  · obtain ⟨z, hz, p, rfl⟩ := w.exists_of
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    obtain ⟨g, hg, hfib, hmem⟩ := NormalSurfaces.TorusUniqueness.exists_fibre_component hX S hz
    have hgb : ∀ a, g a ∈ manifoldBoundary 3 X := fun a => connectedComponentIn_subset _ _ (hmem a)
    obtain ⟨τ⟩ := hX.nonempty_torus z hz
    have : PathConnectedSpace (connectedComponentIn (manifoldBoundary 3 X) z) :=
      τ.symm.surjective.pathConnectedSpace τ.symm.continuous
    let η₀ : Path (⟨z, mem_connectedComponentIn hz⟩ : connectedComponentIn (manifoldBoundary 3 X) z)
      ⟨g 1, hmem 1⟩ := PathConnectedSpace.somePath _ _
    let η : Path z (g 1) := η₀.map continuous_subtype_val
    let l : Path x₀ (g 1) := γ.trans η
    obtain ⟨k, hk, hd⟩ := NormalSurfaces.TorusFamily.exists_zpow_isOrbitClass hg hfib
    rw [← NormalSurfaces.SeifertClass.mapOfEq_rfl,
      ← NormalSurfaces.TorusUniqueness.curveClass_eq_mapOfEq] at hd
    refine ⟨1, one_ne_zero, ?_⟩
    rw [zpow_one, show Piece.of hz (qmk γ) = Piece.of (hgb 1) (qmk l) by
      rw [Path.Homotopic.Quotient.mk_trans]
      exact (Piece.of_trans hz _ _ η fun u => connectedComponentIn_subset _ _ (η₀ u).2).symm,
      Piece.smul_mk_eq_iff]
    let g' : C(Circle, manifoldBoundary 3 X) := ⟨fun a => ⟨g a, hgb a⟩, g.continuous.subtype_mk _⟩
    let ι : C(manifoldBoundary 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have hmap : ∀ n : ℤ, FundamentalGroup.map ι (g' 1) (curveClass g' ^ n) = curveClass g ^ n :=
      fun n => by
        rw [map_zpow, ← NormalSurfaces.TorusUniqueness.curveClass_comp]
        rfl
    rcases NormalSurfaces.TorusUniqueness.eq_or_inv_of_isOrbitClass hd (ht.mulEquivOfPath l) with
      e | e
    · refine ⟨curveClass g' ^ k, (fundamentalGroupMulEquivOfPath l).symm_apply_eq.2 ?_⟩
      rw [e]
      exact hmap k
    · refine ⟨curveClass g' ^ (-k), (fundamentalGroupMulEquivOfPath l).symm_apply_eq.2 ?_⟩
      rw [e, ← zpow_neg]
      exact hmap _

variable (hX : IsToralPiece X) (hvb : ¬ IsVirtuallyBoundary X) {t : FundamentalGroup X x₀}
  (ht : IsFibreElement x₀ t)
include hX

omit hX in
/-- In a plane group an element has a power among the powers of another of infinite order, or
the two are independent. -/
theorem exists_pow_or_independent
    {s g : FundamentalGroup X x₀} (hs : ¬ IsOfFinOrder s) :
    (∃ n : ℕ, 0 < n ∧ ∃ j : ℤ, g ^ n = s ^ j) ∨ ∀ m n : ℤ, g ^ m * s ^ n = 1 → m = 0 ∧ n = 0 := by
  by_contra! h
  obtain ⟨h1, m, n, hmn, hne⟩ := h
  have e : g ^ m = s ^ (-n) := by rw [zpow_neg, ← mul_eq_one_iff_eq_inv]; exact hmn
  rcases Int.natAbs_eq m with hm | hm
  · by_cases hm0 : m = 0
    · refine hs (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, hne hm0, ?_⟩)
      rwa [hm0, zpow_zero, one_mul] at hmn
    · exact h1 m.natAbs (Int.natAbs_pos.2 hm0) (-n) (by rw [← zpow_natCast, ← hm, e])
  · by_cases hm0 : m = 0
    · refine hs (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, hne hm0, ?_⟩)
      rwa [hm0, zpow_zero, one_mul] at hmn
    · exact h1 m.natAbs (Int.natAbs_pos.2 hm0) n (by
        rw [← zpow_natCast, show (m.natAbs : ℤ) = -m by omega, zpow_neg, e, zpow_neg, inv_inv])

include hvb ht

/-- **Two planes share only powers of the fibre, up to powers.** -/
theorem exists_pow_eq_of_two_planes {u w : Piece x₀ (manifoldBoundary 3 X)} (huw : u ≠ w)
    {g : FundamentalGroup X x₀} (hu : g • u = u) (hw : g • w = w) :
    ∃ n : ℕ, 0 < n ∧ ∃ j : ℤ, g ^ n = t ^ j := by
  obtain ⟨m₁, h₁, hm₁⟩ := ht.power_fixes u
  obtain ⟨m₂, h₂, hm₂⟩ := ht.power_fixes w
  have hs : ¬ IsOfFinOrder (t ^ (m₁ * m₂)) := fun h => by
    obtain ⟨k, hk, he⟩ := isOfFinOrder_iff_zpow_eq_one.1 h
    exact ht.not_isOfFinOrder (isOfFinOrder_iff_zpow_eq_one.2
      ⟨m₁ * m₂ * k, mul_ne_zero (mul_ne_zero h₁ h₂) hk, by rw [zpow_mul, he]⟩)
  rcases exists_pow_or_independent hs (g := g) with ⟨n, hn, j, e⟩ | h
  · exact ⟨n, hn, m₁ * m₂ * j, by rw [e, ← zpow_mul]⟩
  refine absurd (TorusTheorem.eq_of_relIndex_stabilizer_ne_zero hX hvb u w ?_) huw
  have hsu : t ^ (m₁ * m₂) ∈ stabilizer (FundamentalGroup X x₀) u := by
    rw [zpow_mul]; exact Subgroup.zpow_mem _ hm₁ m₂
  have hsw : t ^ (m₁ * m₂) ∈ stabilizer (FundamentalGroup X x₀) w := by
    rw [mul_comm, zpow_mul]; exact Subgroup.zpow_mem _ hm₂ m₁
  obtain ⟨e⟩ := TorusTheorem.nonempty_stabilizer_equiv hX w
  have := NormalSurfaces.TorusFamily.finiteIndex_closure_pair e (u := ⟨g, hw⟩) (v := ⟨_, hsw⟩)
    fun m n hmn => h m n (by simpa using congrArg Subtype.val hmn)
  refine Subgroup.FiniteIndex.index_ne_zero (self := Subgroup.finiteIndex_of_le
    (H := Subgroup.closure {(⟨g, hw⟩ : stabilizer (FundamentalGroup X x₀) w), ⟨_, hsw⟩})
    (K := (stabilizer (FundamentalGroup X x₀) u).subgroupOf _) ?_)
  rw [Subgroup.closure_le]
  rintro a (rfl | rfl)
  exacts [hu, hsu]

omit hvb in
/-- A plane group has an element with no power other than one among the powers of the fibre. -/
theorem exists_independent (w : Piece x₀ (manifoldBoundary 3 X)) :
    ∃ b, b • w = w ∧ ∀ (n : ℕ) (j : ℤ), 0 < n → b ^ n ≠ t ^ j := by
  obtain ⟨m, hm, hw⟩ := ht.power_fixes w
  obtain ⟨e⟩ := TorusTheorem.nonempty_stabilizer_equiv hX w
  set s : stabilizer (FundamentalGroup X x₀) w := ⟨t ^ m, hw⟩ with hs
  set p := (e s).toAdd
  have hp : p ≠ 0 := fun h => ht.not_isOfFinOrder (isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm,
    congrArg Subtype.val (show s = 1 from e.injective ((map_one e).symm ▸ h))⟩)
  -- a vector off the line of the fibre
  obtain ⟨q, hq⟩ : ∃ q : ℤ × ℤ, ∀ a b : ℤ, a • q = b • p → a = 0 := by
    by_cases h1 : p.1 = 0
    · refine ⟨(1, 0), fun a b h => ?_⟩
      simpa [h1] using congrArg Prod.fst h
    · refine ⟨(0, 1), fun a b h => ?_⟩
      have e1 := congrArg Prod.fst h
      simp [h1] at e1
      simpa [e1] using congrArg Prod.snd h
  set b := e.symm (.ofAdd q)
  refine ⟨b.1, b.2, fun n j hn he => ?_⟩
  -- a common power of `t ^ j` in the plane group
  have h1 : b ^ ((n : ℤ) * m) = s ^ j := Subtype.ext (by
    rw [SubgroupClass.coe_zpow, SubgroupClass.coe_zpow, zpow_mul, zpow_natCast, he, ← zpow_mul,
      mul_comm, zpow_mul, hs])
  have h2 := congrArg (fun a => (e a).toAdd) h1
  simp only [map_zpow, toAdd_zpow, b, e.apply_symm_apply, toAdd_ofAdd] at h2
  exact mul_ne_zero (by omega : (n : ℤ) ≠ 0) hm (hq _ _ h2)

/-- **Two squares do not commute**, when the group fixes no plane. -/
theorem exists_not_commute_sq {u w : Piece x₀ (manifoldBoundary 3 X)} (huw : u ≠ w) :
    ∃ a b : FundamentalGroup X x₀, ¬ Commute (a * a) (b * b) := by
  by_contra! hc
  obtain ⟨a, hau, ha⟩ := exists_independent hX ht u
  obtain ⟨b, hbw, hb⟩ := exists_independent hX ht w
  have hbu : (b * b) • u = u := by
    by_contra hne
    obtain ⟨n, hn, j, e⟩ := exists_pow_eq_of_two_planes hX hvb ht hne (g := a * a)
      (by rw [← mul_smul, (hc a b).eq, mul_smul, mul_smul a a, hau, hau])
      (by rw [mul_smul, hau, hau])
    exact ha (2 * n) j (by omega) (by rw [pow_mul, pow_two]; exact e)
  obtain ⟨n, hn, j, e⟩ := exists_pow_eq_of_two_planes hX hvb ht huw hbu
    (by rw [mul_smul, hbw, hbw])
  exact hb (2 * n) j (by omega) (by rw [pow_mul, pow_two]; exact e)

omit hvb ht

omit hX in
/-- The group of a plane has finite index only if the piece is virtually boundary. -/
theorem isVirtuallyBoundary_of_finiteIndex (u : Piece x₀ (manifoldBoundary 3 X))
    (h : (stabilizer (FundamentalGroup X x₀) u).FiniteIndex) : IsVirtuallyBoundary X := by
  obtain ⟨z, hz, p, rfl⟩ := u.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  refine ⟨⟨z, hz⟩, ⟨fun h0 => h.index_ne_zero ?_⟩⟩
  rw [show stabilizer (FundamentalGroup X x₀) (Piece.of hz (qmk γ)) =
      Canon.CharacterVariety.pi1Image (manifoldBoundary 3 X) ⟨z, hz⟩ γ from
    Subgroup.ext fun g => mem_stabilizer_iff.trans (Piece.smul_mk_eq_iff g hz γ)]
  unfold Canon.CharacterVariety.pi1Image
  rw [MonoidHom.range_comp]
  exact (Subgroup.index_map_of_bijective
    (fundamentalGroupMulEquivOfPath γ).symm.bijective _).trans h0

omit hX in
/-- There is a second plane unless the piece is virtually boundary. -/
theorem exists_ne_plane (hvb : ¬ IsVirtuallyBoundary X) (u : Piece x₀ (manifoldBoundary 3 X)) :
    ∃ g : FundamentalGroup X x₀, g • u ≠ u := by
  by_contra! h
  refine hvb (isVirtuallyBoundary_of_finiteIndex u ?_)
  rw [show stabilizer (FundamentalGroup X x₀) u = ⊤ from
    (Subgroup.eq_top_iff' _).2 fun g => h g]
  infer_instance

/-- **A piece that is virtually boundary, with a group that is not commutative, has two planes,
exchanged by its group, and its squares commute.** -/
theorem exists_two_planes (hvb : IsVirtuallyBoundary X)
    (hne : ∃ a b : FundamentalGroup X x₀, ¬ Commute a b) :
    ∃ u w : Piece x₀ (manifoldBoundary 3 X), u ≠ w ∧ (∀ z, z = u ∨ z = w) ∧
      (∃ g : FundamentalGroup X x₀, g • u = w) ∧
      ∀ a b : FundamentalGroup X x₀, Commute (a * a) (b * b) := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := (hX.isOrientableManifold.1.isClosedTopologicalManifold_boundary
    (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  obtain ⟨hncomm, hc⟩ : (∀ z : manifoldBoundary 3 X, (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X)) z).range ≠ ⊤) ∧
      IsConnected (manifoldBoundary 3 X) := by
    have habel : (∀ a b : FundamentalGroup X x₀, Commute a b) → False := fun h =>
      let ⟨a, b, hab⟩ := hne; hab (h a b)
    refine ⟨fun z hz => habel fun a b => ?_, ?_⟩
    · obtain ⟨γ⟩ : Nonempty (Path x₀ (z : X)) := ⟨PathConnectedSpace.somePath _ _⟩
      refine (fundamentalGroupMulEquivOfPath γ).injective ?_
      obtain ⟨a', ha⟩ := (hz ▸ Subgroup.mem_top (fundamentalGroupMulEquivOfPath γ a) :
        fundamentalGroupMulEquivOfPath γ a ∈ (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X)) z).range)
      obtain ⟨b', hb⟩ := (hz ▸ Subgroup.mem_top (fundamentalGroupMulEquivOfPath γ b) :
        fundamentalGroupMulEquivOfPath γ b ∈ (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X)) z).range)
      obtain ⟨e⟩ := hX.nonempty_mulEquiv z
      rw [map_mul, map_mul, ← ha, ← hb, ← map_mul, ← map_mul,
        show a' * b' = b' * a' from e.injective (by rw [map_mul, map_mul, mul_comm])]
    · refine (hvb.product_or_connected hX).resolve_right fun ⟨φ⟩ => habel fun a b => ?_
      refine (Canon.fundamentalGroup_map_bijective_of_homeomorph φ x₀).1 ?_
      rw [map_mul, map_mul]
      refine (commute_fundamentalGroup_prod (fun p c d => ?_) (fun p c d => ?_) _ _ _).eq
      · obtain ⟨e⟩ := NormalSurfaces.TorusUniqueness.nonempty_mulEquiv_torus p
        exact e.injective (by rw [map_mul, map_mul, mul_comm])
      · have : ContractibleSpace unitInterval :=
          (convex_Icc (0 : ℝ) 1).contractibleSpace (Set.nonempty_Icc.2 zero_le_one)
        exact Subsingleton.elim _ _
  obtain ⟨z, hfin⟩ := hvb
  obtain ⟨γ⟩ : Nonempty (Path x₀ (z : X)) := ⟨PathConnectedSpace.somePath _ _⟩
  set u := Piece.of z.2 (qmk γ)
  have hidx : (stabilizer (FundamentalGroup X x₀) u).index = 2 := by
    rw [show stabilizer (FundamentalGroup X x₀) u =
        Canon.CharacterVariety.pi1Image (manifoldBoundary 3 X) z γ from
      Subgroup.ext fun g => mem_stabilizer_iff.trans (Piece.smul_mk_eq_iff g z.2 γ)]
    unfold Canon.CharacterVariety.pi1Image
    rw [MonoidHom.range_comp]
    refine (Subgroup.index_map_of_bijective
      (fundamentalGroupMulEquivOfPath γ).symm.bijective _).trans ?_
    exact NormalSurfaces.TorusFamily.index_eq_two_of_finiteIndex hX.isOrientableManifold.1
      (hX.isIrreducible.subsingleton_piTwo_of_manifoldBoundary_nonempty hX.isOrientableManifold
        hX.boundary_nonempty) Topology.IsEmbedding.subtypeVal Subtype.range_val
      (hX.isPi1Injective z) (hncomm z)
  -- one orbit
  have horb : ∀ w : Piece x₀ (manifoldBoundary 3 X), ∃ g : FundamentalGroup X x₀, g • u = w :=
    fun w => by
      obtain ⟨y, hy, p, rfl⟩ := w.exists_of
      have : ConnectedSpace (manifoldBoundary 3 X) := isConnected_iff_connectedSpace.1 hc
      have : PathConnectedSpace (manifoldBoundary 3 X) :=
        pathConnectedSpace_iff_connectedSpace.2 inferInstance
      let η := (PathConnectedSpace.somePath z (⟨y, hy⟩ : manifoldBoundary 3 X)).map
        continuous_subtype_val
      refine ⟨(FundamentalGroup.fromPath ((p.trans (qmk η).symm).trans (qmk γ).symm))⁻¹, ?_⟩
      rw [Piece.smul_of, inv_inv, Piece.of_eq_of_iff]
      refine ⟨η, fun t => Subtype.coe_prop _, ?_⟩
      show p = (((p.trans (qmk η).symm).trans (qmk γ).symm).trans (qmk γ)).trans (qmk η)
      simp only [Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (qmk γ).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  obtain ⟨g₁, hg₁, htwo⟩ : ∃ g₁ : FundamentalGroup X x₀, g₁ • u ≠ u ∧
      ∀ g : FundamentalGroup X x₀, g • u = u ∨ g • u = g₁ • u := by
    obtain ⟨a, ha⟩ := Subgroup.index_eq_two_iff.1 hidx
    refine ⟨a, ?_, fun g => ?_⟩
    · rcases ha 1 with ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd (one_mem _) h
      · rw [one_mul] at h
        exact fun e => h (mem_stabilizer_iff.2 e)
    · rcases ha g⁻¹ with ⟨h, -⟩ | ⟨h, -⟩
      · right
        have := mem_stabilizer_iff.1 (inv_mem h)
        rw [mul_inv_rev, inv_inv, mul_smul, inv_smul_eq_iff] at this
        rw [this]
      · exact .inl (mem_stabilizer_iff.1 (inv_mem_iff.1 h))
  have hall : ∀ w, w = u ∨ w = g₁ • u := fun w => by
    obtain ⟨g, rfl⟩ := horb w
    exact htwo g
  refine ⟨u, g₁ • u, Ne.symm hg₁, hall, ⟨g₁, rfl⟩, fun a b => ?_⟩
  have hsq : ∀ g : FundamentalGroup X x₀, (g * g) • u = u := fun g => by
    rcases hall (g • u) with e | e
    · rw [mul_smul, e, e]
    · rcases hall ((g * g) • u) with h | h
      · exact h
      · rw [← e, mul_smul] at h
        exact absurd (e.symm.trans (MulAction.injective g h)) hg₁
  obtain ⟨e⟩ := TorusTheorem.nonempty_stabilizer_equiv hX u
  have h2 := e.injective (show e (⟨_, hsq a⟩ * ⟨_, hsq b⟩) = e (⟨_, hsq b⟩ * ⟨_, hsq a⟩) by
    rw [map_mul, map_mul, mul_comm])
  exact congrArg Subtype.val h2

end LowDimensionalTopology.Chambers

end
