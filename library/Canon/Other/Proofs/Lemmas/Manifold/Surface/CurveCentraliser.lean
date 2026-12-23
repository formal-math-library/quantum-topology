import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimpleLoopRoot
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Pairs
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Other.Proofs.Manifold.Oriented

/-!
# The centraliser of a simple closed curve

On a closed oriented surface of genus at least two an element of the fundamental group commuting
with the class of an essential simple closed curve is a power of it. The covering of the abelian
group they generate is not compact, as the group of the surface has no abelian subgroup of finite
index; so the two lie in one cyclic subgroup, and the curve is no proper power. For the same
reason the centre of the group is trivial.

## Main results

* `Canon.exists_not_commute_of_four_lt_homTwoCard`
* `Canon.inCyclic_of_commute_of_not_commute`
* `Canon.eq_one_of_forall_commute`: the centre is trivial.
* `Canon.SimpleClosedCurve.mem_zpowers_of_commute`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup firstHandle exists_retraction)

namespace Canon

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

/-- The fundamental group of a closed oriented surface with more than four homomorphisms to
`ℤ/2` is not abelian. -/
theorem exists_not_commute_of_four_lt_homTwoCard (o : ManifoldOrientation (𝓡 2) M)
    (h : 4 < homTwoCard M) (x : M) : ∃ a b : FundamentalGroup M x, ¬Commute a b := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  rw [homTwoCard_eq x] at h
  by_contra! hall
  rcases SurfaceCells.isFreeGroup_or_orientableWord (I := 𝓡 2) finrank_euclideanSpace_fin ⟨o⟩ x
    with hG | ⟨g, ⟨e⟩⟩
  · let e := IsFreeGroup.toFreeGroup (FundamentalGroup M x)
    have := subsingleton_of_forall_commute_freeGroup fun u v => by
      simpa using (hall (e.symm u) (e.symm v)).map e.toMonoidHom
    have : Finite (IsFreeGroup.Generators (FundamentalGroup M x)) := Finite.of_subsingleton
    rw [← Nat.card_congr (IsFreeGroup.lift (G := FundamentalGroup M x)
      (H := Multiplicative (ZMod 2)))] at h
    refine absurd h (not_lt.2 ?_)
    simp only [Nat.card_fun, Nat.card_eq_fintype_card (α := Multiplicative (ZMod 2)),
      Fintype.card_multiplicative, ZMod.card]
    calc 2 ^ Nat.card (IsFreeGroup.Generators (FundamentalGroup M x)) ≤ 2 ^ 1 :=
          Nat.pow_le_pow_right two_pos (Finite.card_le_one_iff_subsingleton.2 inferInstance)
      _ ≤ 4 := by norm_num
  · match g with
    | 0 | 1 =>
      refine absurd h (not_lt.2 ((Nat.card_congr e.monoidHomCongrLeftEquiv).trans_le
        ((Nat.card_le_card_of_injective (fun f i => f (PresentedGroup.of i)) fun f f' hf =>
          PresentedGroup.ext (congrFun hf)).trans (by simp))))
    | m + 2 =>
      obtain ⟨r, hr, -⟩ := exists_retraction (m := m + 1) (by omega)
      have hc := ((hall (e.symm (firstHandle (m + 1) (.of 0)))
        (e.symm (firstHandle (m + 1) (.of 1)))).map (r.comp e.toMonoidHom))
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
        hr] at hc
      have h' := hc.map (FreeGroup.lift ![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2])
      simp only [FreeGroup.lift_apply_of, commute_iff_eq] at h'
      exact absurd (Equiv.ext_iff.1 h' 0) (by decide)

/-- On a closed oriented surface whose fundamental group is not abelian two commuting elements
lie in one cyclic subgroup. -/
theorem inCyclic_of_commute_of_not_commute {S : ClosedOrientedManifold 2}
    [ConnectedSpace S.carrier] {x : S.carrier}
    (hna : ∃ a b : FundamentalGroup S.carrier x, ¬Commute a b)
    {c P : FundamentalGroup S.carrier x} (hc : Commute c P) : InCyclic c P := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier
  obtain ⟨htf, hpairs⟩ := isMulTorsionFree_and_noncommutingPairsFree_of_surface (I := 𝓡 2)
    finrank_euclideanSpace_fin (fun _ => BoundarylessManifold.isInteriorPoint) S.orientation x
  obtain ⟨E, _, p₀, hp₀, hp₀s, _, _⟩ := exists_simplyConnected_covering (X := S.carrier) fun y => by
    obtain ⟨V, hV, hl⟩ := exists_nhds_loops_nullhomotopic (EuclideanSpace ℝ (Fin 2)) (U := univ)
      isOpen_univ (⟨y, trivial⟩ : (univ : Set S.carrier))
    refine ⟨(fun z => (⟨z, trivial⟩ : (univ : Set S.carrier))) ⁻¹' V,
      (continuous_id.subtype_mk fun _ => trivial).continuousAt.preimage_mem_nhds hV,
      fun a l hl' => ?_⟩
    let l' : Path (⟨a, trivial⟩ : (univ : Set S.carrier)) ⟨a, trivial⟩ :=
      l.map (f := fun z => (⟨z, trivial⟩ : (univ : Set S.carrier)))
        (continuous_id.subtype_mk fun _ => trivial)
    exact (hl _ l' fun t => hl' (mem_range_self t)).map ⟨Subtype.val, continuous_subtype_val⟩
  have hq₀ := isQuotientCoveringMap_deckTransformations hp₀ hp₀s
  obtain ⟨e₀, he₀⟩ := hp₀s x
  set Φ := hq₀.fundamentalGroupToMulOpposite (x := x) ⟨e₀, he₀⟩
  have hΦ : Injective Φ := hq₀.fundamentalGroupToMulOpposite_injective ⟨e₀, he₀⟩
  have hΦs : Surjective Φ := hq₀.fundamentalGroupToMulOpposite_surjective ⟨e₀, he₀⟩
  set H := Subgroup.closure ({(Φ c).unop, (Φ P).unop} : Set (deckTransformations p₀))
  have : IsMulCommutative H := Subgroup.isMulCommutative_closure fun u hu v hv => by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    exacts [rfl, (hc.map Φ).unop.eq, (hc.map Φ).unop.symm.eq, rfl]
  obtain ⟨π, hq, hπ, _, hπq⟩ := hq₀.exists_subgroupCover H
  set q : E → MulAction.orbitRel.Quotient H E := Quotient.mk (MulAction.orbitRel H E)
  by_cases hY : CompactSpace (MulAction.orbitRel.Quotient H E)
  · -- a compact covering: every element has a power in the abelian group
    exfalso
    have hfin : (π ⁻¹' {x}).Finite := by
      obtain ⟨t, ht, hcov⟩ := (isClosed_singleton.preimage hπ.continuous).isCompact
        |>.elim_nhds_subcover (fun y => (hπ.localInverseAt y).target)
        fun y _ => (hπ.localInverseAt y).open_target.mem_nhds (hπ.self_mem_localInverseAt_target)
      refine t.finite_toSet.subset fun z hz => ?_
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hcov hz)
      rw [hπ.injOn_localInverseAt_target hzy hπ.self_mem_localInverseAt_target
        (Eq.trans hz (Eq.symm (ht y hy)))]
      exact hy
    have hpow : ∀ a, ∃ n ≠ 0, (Φ (a ^ n : FundamentalGroup S.carrier x)).unop ∈ H := by
      intro a
      have hmem : ∀ n : ℕ, q (((Φ a).unop ^ n) • e₀) ∈ π ⁻¹' {x} := fun n => by
        rw [mem_preimage, hπq, hq₀.map_smul, he₀, mem_singleton_iff]
      obtain ⟨i, -, j, -, hij, he⟩ :=
        infinite_univ.exists_lt_map_eq_of_mapsTo (fun n _ => hmem n) hfin
      obtain ⟨h, hh⟩ := hq.apply_eq_iff_mem_orbit.1 he
      refine ⟨j - i, by omega, ?_⟩
      have h' : (h : deckTransformations p₀) * (Φ a).unop ^ j = (Φ a).unop ^ i :=
        hq₀.isCancelSMul.right_cancel _ _ e₀ ((mul_smul _ _ _).trans hh)
      rw [map_pow, MulOpposite.unop_pow, ← inv_inv ((Φ a).unop ^ (j - i))]
      refine inv_mem ?_
      rw [show ((Φ a).unop ^ (j - i))⁻¹ = (h : deckTransformations p₀) by
        rw [eq_comm, eq_inv_iff_mul_eq_one, ← mul_left_inj ((Φ a).unop ^ i), one_mul, mul_assoc,
          ← pow_add, Nat.sub_add_cancel hij.le, h']]
      exact h.2
    obtain ⟨a, b, hab⟩ := hna
    obtain ⟨n, hn, ha⟩ := hpow a
    obtain ⟨m, hm, hb⟩ := hpow b
    have hcomm : Commute (Φ (a ^ n)) (Φ (b ^ m)) := MulOpposite.commute_unop.1
      (congrArg Subtype.val (mul_comm' (⟨_, ha⟩ : H) ⟨_, hb⟩))
    have hab' : Commute (a ^ n) (b ^ m) := by
      refine hΦ ?_
      rw [map_mul, map_mul]
      exact hcomm
    have hF : Commute (FreeGroup.of (0 : Fin 2) ^ n) (FreeGroup.of (1 : Fin 2) ^ m) :=
      hpairs a b hab (by simpa [map_pow] using hab'.eq)
    obtain ⟨d, ⟨i, hi⟩, ⟨j, hj⟩⟩ := inCyclic_of_commute_of_isFreeGroup hF
    -- the exponent sums of the common root
    let σ : Fin 2 → FreeGroup (Fin 2) →* Multiplicative ℤ := fun k =>
      FreeGroup.lift (Pi.mulSingle k (Multiplicative.ofAdd 1))
    have h00 := congrArg (fun w => (σ 0 w).toAdd) hi
    have h01 := congrArg (fun w => (σ 0 w).toAdd) hj
    have h11 := congrArg (fun w => (σ 1 w).toAdd) hj
    simp [σ] at h00 h01 h11
    rcases h01 with rfl | h0
    · simp at h11; exact hm (by exact_mod_cast h11.symm)
    · simp [h0] at h00; exact hn (by exact_mod_cast h00.symm)
  · -- a covering that is not compact
    have : NoncompactSpace (MulAction.orbitRel.Quotient H E) := not_compactSpace_iff.1 hY
    obtain ⟨_, _, hπd⟩ : ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
        (MulAction.orbitRel.Quotient H E))
        (_ : IsManifold (𝓡 2) ∞ (MulAction.orbitRel.Quotient H E)),
          IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π :=
      hπ.exists_isManifold_pullback
    have : PathConnectedSpace (MulAction.orbitRel.Quotient H E) :=
      hq.surjective.pathConnectedSpace hq.toIsQuotientMap.continuous
    have : SecondCountableTopology E := secondCountableTopology_of_isCoveringMap hp₀
    have : SecondCountableTopology (MulAction.orbitRel.Quotient H E) :=
      hq.toIsQuotientMap.secondCountableTopology hq.isCoveringMap.isLocalHomeomorph.isOpenMap
    set Ψ := hq.fundamentalGroupToMulOpposite (x := q e₀) ⟨e₀, rfl⟩
    have hΨs : Surjective Ψ := hq.fundamentalGroupToMulOpposite_surjective ⟨e₀, rfl⟩
    have hΨ : Injective Ψ := hq.fundamentalGroupToMulOpposite_injective ⟨e₀, rfl⟩
    obtain ⟨c', hc'⟩ := hΨs (.op ⟨(Φ c).unop, Subgroup.subset_closure (Or.inl rfl)⟩)
    obtain ⟨P', hP'⟩ := hΨs (.op ⟨(Φ P).unop, Subgroup.subset_closure (Or.inr rfl)⟩)
    have hcomm : Commute c' P' := by
      refine hΨ ?_
      rw [map_mul, map_mul]
      exact MulOpposite.unop_injective (mul_comm' _ _)
    obtain ⟨d, ⟨i, hi⟩, ⟨j, hj⟩⟩ := inCyclic_of_commute_of_noncompact_surface (I := 𝓡 2)
      finrank_euclideanSpace_fin (fun _ => BoundarylessManifold.isInteriorPoint) hcomm
    obtain ⟨d', hd'⟩ := hΦs (.op ((Ψ d).unop : deckTransformations p₀))
    have key : ∀ (k : ℤ) {w : FundamentalGroup _ _} {v : FundamentalGroup S.carrier x},
        d ^ k = w → ((Ψ w).unop : deckTransformations p₀) = (Φ v).unop → d' ^ k = v := by
      intro k w v hw he
      refine hΦ (MulOpposite.unop_injective ?_)
      rw [← he, ← hw, map_zpow, map_zpow, hd']
      simp
    exact ⟨d', ⟨i, key i hi (by rw [hc']; rfl)⟩, ⟨j, key j hj (by rw [hP']; rfl)⟩⟩

/-- The centre of the fundamental group of a closed oriented surface is trivial unless the group
is abelian. -/
theorem eq_one_of_forall_commute {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier]
    {x : S.carrier} (hna : ∃ a b : FundamentalGroup S.carrier x, ¬Commute a b)
    {c : FundamentalGroup S.carrier x} (hc : ∀ a, Commute c a) : c = 1 := by
  by_contra hne
  obtain ⟨a, b, hab⟩ := hna
  obtain ⟨d, ⟨i, hi⟩, ⟨k, hk⟩⟩ := inCyclic_of_commute_of_not_commute ⟨a, b, hab⟩ (hc a)
  obtain ⟨e, ⟨i', hi'⟩, ⟨k', hk'⟩⟩ := inCyclic_of_commute_of_not_commute ⟨a, b, hab⟩ (hc b)
  simp only at hi hk hi' hk'
  have hde : ¬Commute d e := fun h => hab (hk ▸ hk' ▸ h.zpow_zpow k k')
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier
  obtain ⟨-, hpairs⟩ := isMulTorsionFree_and_noncommutingPairsFree_of_surface (I := 𝓡 2)
    finrank_euclideanSpace_fin (fun _ => BoundarylessManifold.isInteriorPoint) S.orientation x
  -- in the free group on the two roots a power of one generator is no power of the other
  have hw : FreeGroup.of (0 : Fin 2) ^ i = FreeGroup.of (1 : Fin 2) ^ i' :=
    hpairs d e hde (by simp [map_zpow, hi, hi'])
  have := congrArg (fun w => (FreeGroup.lift
    (Pi.mulSingle (0 : Fin 2) (Multiplicative.ofAdd (1 : ℤ))) w).toAdd) hw
  simp at this
  exact hne (by rw [← hi, this, zpow_zero])

/-- On a closed oriented surface of genus at least two what commutes with the class of an
essential simple closed curve is a power of it. -/
theorem SimpleClosedCurve.mem_zpowers_of_commute {S : ClosedOrientedManifold 2}
    [ConnectedSpace S.carrier] {g : ℕ} (hg : 2 ≤ g) (hS : homTwoCard S.carrier = 2 ^ (2 * g))
    (γ : SimpleClosedCurve (𝓡 2) S.carrier) {x : S.carrier} (p : Path x x)
    (hp : ∀ t : unitInterval, p t = γ t) (h1 : FundamentalGroup.fromPath (.mk p) ≠ 1)
    {c : FundamentalGroup S.carrier x} (hc : Commute c (FundamentalGroup.fromPath (.mk p))) :
    c ∈ Subgroup.zpowers (FundamentalGroup.fromPath (.mk p)) := by
  set P := FundamentalGroup.fromPath (.mk p)
  obtain ⟨d, ⟨i, rfl⟩, ⟨n, hn⟩⟩ := inCyclic_of_commute_of_not_commute
    (exists_not_commute_of_four_lt_homTwoCard S.orientation (by
      rw [hS]
      calc 4 < 2 ^ 4 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)) x) hc
  have hu := γ.natAbs_eq_one_of_zpow_eq S.orientation p hp h1 hn
  rcases Int.natAbs_eq_iff.1 hu with rfl | rfl
  · exact ⟨i, by simp only [← hn]; simp⟩
  · exact ⟨-i, by simp only [← hn]; simp⟩

end Canon
