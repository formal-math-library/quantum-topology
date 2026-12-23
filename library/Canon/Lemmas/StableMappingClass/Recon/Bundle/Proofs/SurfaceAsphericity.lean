/-
Punctured surfaces and closed surfaces of positive genus are aspherical.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.HomotopyGroup.Contractible
import Canon.Lemmas.StableMappingClass.EarleEells.Absorb
import Canon.Lemmas.StableMappingClass.EarleEells.SurfaceModel
import Canon.Lemmas.Surface.CoveringHomology
import Canon.Lemmas.Surface.PuncturedType

/-!
# Asphericity of surfaces

The higher homotopy groups of punctured surfaces and of closed surfaces of positive genus vanish.

Route: a punctured surface is a gate surface, and a sphere in the universal cover of a gate surface
is pushed into one half plane.
A sphere in a closed surface of positive genus lifts to the universal cover and meets a fibre
there in finitely many points, so in a connected finite covering with more sheets it misses a
point, and contracts in the punctured covering surface.

## Main results

* `StableMappingClass.EarleEells.GateData.subsingleton_homotopyGroup`.
* `StableMappingClass.IsPuncturedSurface.subsingleton_homotopyGroup`.
* `StableMappingClass.IsOfType.subsingleton_homotopyGroup_of_closed`.
-/

open Set Topology Function
open scoped unitInterval Topology.Homotopy

namespace StableMappingClass

open Surface

namespace EarleEells.GateData

/-- **Gate surfaces with one sheet are aspherical**: a sphere in the universal covering is moved
into one half plane. -/
theorem subsingleton_homotopyGroup (D : GateData) [Unique D.Sheet] (x : D.Point) {k : ℕ}
    (hk : 2 ≤ k) : Subsingleton (HomotopyGroup (Fin k) D.Point x) := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  -- the universal covering, with the half plane as root piece
  have hR : ∀ g ∈ (∅ : Set D.Gate), D.mate g ∈ (∅ : Set D.Gate) := fun g hg => hg.elim
  have : IsEmpty (rose 0 0).Gate := inferInstanceAs (IsEmpty (RoseBand 0 0 × Bool))
  let F : Hom (rose 0 0) D := ⟨fun _ => default, isEmptyElim, isEmptyElim, isEmptyElim,
    isEmptyElim, isEmptyElim⟩
  have hF : ∀ g, F.onGate g ∈ (∅ : Set D.Gate) := isEmptyElim
  let π := D.treeProj ∅ hR default
  let ι := F.toTree hR hF
  have hπ := π.isCoveringMap_toFun (D.isCovering_treeProj ∅ hR default)
  have hι : IsOpenEmbedding ι.toFun := .of_continuous_injective_isOpenMap
    ι.contMDiff_toFun.continuous (F.injective_toTree hR hF) ι.isLocalDiffeomorph_toFun.isOpenMap
  obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType isOfType_rose_zero isOfType_plane
  have := e.contractibleSpace
  obtain ⟨y, rfl⟩ : ∃ y, π.toFun y = x := by
    rcases D.exists_rep x with ⟨j, z, hz, rfl⟩ | ⟨g, a, ha, rfl⟩
    · exact ⟨_, (π.toFun_sheetPoint (j := D.treeRoot ∅ hR) hz).trans
        (by rw [Subsingleton.elim j (π.onSheet _)])⟩
    · exact ⟨_, π.toFun_linePoint (g := (D.treeRoot ∅ hR, g)) ha⟩
  refine hπ.subsingleton_homotopyGroup_base y (HomotopyGroup.subsingleton_iff.2 fun f => ?_)
  obtain ⟨φ, -, -, -, -, hφ⟩ := exists_absorb (P := ℝ) (F := F) (hF := hF) (hR := hR)
    (empty_subset _) isEmptyElim (isCompact_range f.1.continuous) isCompact_empty (empty_subset _)
  choose h hh using fun t => hφ 0 (f t) (mem_range_self t)
  have hc : Continuous h := hι.isEmbedding.continuous_iff.2 <| by
    rw [show ι.toFun ∘ h = fun t => φ.toFun (0, f t) from funext hh]
    exact φ.contMDiff_toFun.continuous.comp (continuous_const.prodMk f.1.continuous)
  let q : C((rose 0 0).Point, (D.tree ∅ hR).Point) := ⟨fun p => φ.invFun (0, ι.toFun p),
    φ.contMDiff_invFun.continuous.comp
      (continuous_const.prodMk ι.contMDiff_toFun.continuous)⟩
  have hq : ∀ t, f t = q (h t) := fun t => by
    show _ = φ.invFun (0, ι.toFun (h t))
    rw [hh, φ.left_inv]
  let G : Ω^ (Fin k) (rose 0 0).Point (h fun _ => 0) := ⟨⟨h, hc⟩, fun t ht => hι.injective <|
    (hh t).trans <| (congrArg (fun z => φ.toFun (0, z))
      ((f.2 t ht).trans (f.2 _ Cube.zero_mem_boundary).symm)).trans (hh _).symm⟩
  have key : ∀ (y : (D.tree ∅ hR).Point) (_ : q (h fun _ => 0) = y)
      (f : Ω^ (Fin k) (D.tree ∅ hR).Point y), (∀ t, f t = q (G t)) →
      GenLoop.Homotopic f GenLoop.const := by
    rintro _ rfl f hf
    exact GenLoop.homotopic_const_of_comp q (HomotopyGroup.subsingleton_iff.1
      (HomotopyGroup.subsingleton_of_contractibleSpace _) G) f hf
  exact key y ((hq _).symm.trans (f.2 _ Cube.zero_mem_boundary)) f hq

end EarleEells.GateData

/-- **Punctured surfaces are aspherical.** -/
theorem IsPuncturedSurface.subsingleton_homotopyGroup {S Sbar : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ} (hS : IsPuncturedSurface ι g (n + 1)) (x : S)
    {k : ℕ} (hk : 2 ≤ k) : Subsingleton (HomotopyGroup (Fin k) S x) := by
  obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType (EarleEells.isOfType_rose g n)
    (IsPuncturedSurface.isOfType hS)
  obtain ⟨p, rfl⟩ := e.surjective x
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  exact e.isCoveringMap.subsingleton_homotopyGroup_base p
    ((EarleEells.rose g n).subsingleton_homotopyGroup p hk)

/-- A connected finite quotient covering of a closed surface is a closed surface, of positive
genus when the surface is. -/
theorem IsOfType.exists_isOfType_covering_of_closed {X : Type} [TopologicalSpace X] {g : ℕ}
    (hX : IsOfType X g 0 0) (hg : 1 ≤ g) {x : X} {Q : Type} [Group Q] [Finite Q]
    (β : FundamentalGroup X x →* Q) (hβ : Surjective β) {E : Type} [TopologicalSpace E]
    [PathConnectedSpace E] [MulAction Q E] {q : E → X} (hq : IsQuotientCoveringMap q Q) {e : E}
    (φ : FundamentalGroup E e ≃* β.ker) : ∃ g', 1 ≤ g' ∧ IsOfType E g' 0 0 := by
  obtain ⟨N, W, ⟨h⟩⟩ := hX.exists_bordism
  obtain ⟨M', N', W', ε, -⟩ := BordismB.exists_bordism_of_isQuotientCoveringMap W
    (hq.homeomorph_comp h.symm)
  have : ConnectedSpace W'.carrier := ε.symm.surjective.connectedSpace ε.symm.continuous
  obtain ⟨w⟩ : Nonempty W'.carrier := inferInstance
  have hE := (BordismB.isOfType_carrier_endCount W' (ConnectedComponents.mk w)).of_homeomorph ε
  rw [(IsOfType.eq_zero_iff_of_isQuotientCoveringMap hq hE hX).2 rfl] at hE
  refine ⟨_, Nat.one_le_iff_ne_zero.2 fun h0 => ?_, hE⟩
  rw [h0] at hE
  obtain ⟨r, ⟨ψ⟩, -, hr⟩ := hX.exists_addEquiv_abelianization_ker x β hβ
  obtain ⟨ψ'⟩ := hE.nonempty_addEquiv_abelianization_of_closed e
  let Φ : (Fin r → ℤ) ≃+ (Fin (2 * 0) → ℤ) :=
    (ψ.symm.trans (MulEquiv.toAdditive (MulEquiv.abelianizationCongr φ.symm))).trans ψ'
  have hr' : 0 < r := by
    have := hr rfl
    have hQ : 0 < Nat.card Q := Nat.card_pos
    nlinarith
  have : Subsingleton (Fin r → ℤ) :=
    haveI : IsEmpty (Fin (2 * 0)) := ⟨fun i => absurd i.2 (by simp)⟩
    Φ.toEquiv.subsingleton
  exact zero_ne_one (congrFun (Subsingleton.elim (0 : Fin r → ℤ) 1) ⟨0, hr'⟩)

/-- The fundamental group of a closed surface of positive genus maps onto every cyclic group. -/
theorem IsOfType.exists_surjective_zmod {X : Type*} [TopologicalSpace X] {g : ℕ}
    (hX : IsOfType X g 0 0) (hg : 1 ≤ g) (x : X) (N : ℕ) :
    ∃ β : FundamentalGroup X x →* Multiplicative (ZMod N), Surjective β := by
  obtain ⟨ψ⟩ := hX.nonempty_addEquiv_abelianization_of_closed x
  let π : (Fin (2 * g) → ℤ) →+ ZMod N :=
    (Int.castAddHom (ZMod N)).comp (Pi.evalAddMonoidHom (fun _ => ℤ) ⟨0, by omega⟩)
  refine ⟨(AddMonoidHom.toMultiplicativeRight (π.comp ψ.toAddMonoidHom)).comp Abelianization.of,
    ?_⟩
  intro y
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective y.toAdd
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (ψ.symm (fun _ => m)).toMul
  refine ⟨a, ?_⟩
  show Multiplicative.ofAdd (π (ψ (Additive.ofMul (Abelianization.of a)))) = y
  rw [show Abelianization.of a = (ψ.symm fun _ => m).toMul from ha, ofMul_toMul,
    ψ.apply_symm_apply]
  show Multiplicative.ofAdd (m : ZMod N) = y
  rw [hm, ofAdd_toAdd]

/-- **Closed surfaces of positive genus are aspherical.** -/
theorem IsOfType.subsingleton_homotopyGroup_of_closed {X : Type} [TopologicalSpace X] {g : ℕ}
    (hX : IsOfType X g 0 0) (hg : 1 ≤ g) (x : X) {k : ℕ} (hk : 2 ≤ k) :
    Subsingleton (HomotopyGroup (Fin k) X x) := by
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  have := hX.compactSpace
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  have := Cube.simplyConnectedSpace (Fin k)
  have := Cube.locallyPathConnectedSpace (Fin k)
  have h0 : (fun _ => 0 : I^(Fin k)) ∈ Cube.boundary (Fin k) := Cube.zero_mem_boundary
  obtain ⟨U, tU, pU, hpU, hsurjU, hU⟩ :=
    hX.semilocallySimplyConnected.exists_isCoveringMap_simplyConnectedSpace
  obtain ⟨u, rfl⟩ := hsurjU x
  rw [HomotopyGroup.subsingleton_iff]
  intro f
  -- the lift to the universal cover meets the fibre in a finite set
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ :=
    hpU.existsUnique_continuousMap_lifts f.1 (fun _ => 0) u (f.2 _ h0).symm
  have hFb : ∀ y ∈ Cube.boundary (Fin k), F y = u := fun y hy => by
    rw [← hF0]
    refine hpU.constOn_of_comp Cube.isPreconnected_boundary F.continuous.continuousOn ?_ hy h0
    intro a ha a' ha'
    rw [show pU (F a) = f.1 a from congrFun hF a, show pU (F a') = f.1 a' from congrFun hF a',
      f.2 a ha, f.2 a' ha']
  have := hX.t2Space
  let C : Set U := range F ∩ pU ⁻¹' {pU u}
  have hCfin : C.Finite := by
    have := (hpU (pU u)).discreteTopology_fiber
    have : DiscreteTopology C := DiscreteTopology.of_subset this inter_subset_right
    exact IsCompact.finite ((isCompact_range F.continuous).inter_right
      (isClosed_singleton.preimage hpU.continuous)) (isDiscrete_iff_discreteTopology.2 this)
  -- a finite covering with more sheets
  have : NeZero (C.ncard + 1) := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨β, hβ⟩ := IsOfType.exists_surjective_zmod hX hg (pU u) (C.ncard + 1)
  obtain ⟨E, tE, aE, q, hq, ⟨e, he⟩, -, φ, hE, -⟩ := hX.exists_covering_mulEquiv_ker (pU u) β hβ
  obtain ⟨g', hg', hE'⟩ := IsOfType.exists_isOfType_covering_of_closed hX hg β hβ hq φ
  have : LocallyPathConnectedSpace U := hpU.isLocalHomeomorph.locallyPathConnectedSpace
  obtain ⟨ψ, ⟨hψu, hψ⟩, -⟩ :=
    hq.isCoveringMap.existsUnique_continuousMap_lifts ⟨pU, hpU.continuous⟩ u e he
  -- a point of the fibre that the lift misses
  obtain ⟨m, hm, hmC⟩ : ∃ m ∈ q ⁻¹' {pU u}, m ∉ ψ '' C := by
    by_contra h
    push Not at h
    have h1 : (q ⁻¹' {pU u}).ncard ≤ C.ncard :=
      (ncard_le_ncard h (hCfin.image ψ)).trans (ncard_image_le hCfin)
    rw [← Nat.card_coe_set_eq, Nat.card_congr (hq.fiberEquivGroup ⟨e, he⟩),
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h1
    omega
  have hmiss : ∀ y, ψ (F y) ∈ ({m}ᶜ : Set E) := fun y hy => by
    refine hmC ⟨F y, ⟨mem_range_self y, ?_⟩, hy⟩
    show pU (F y) = pU u
    exact (congrFun hψ (F y)).symm.trans ((congrArg q hy).trans hm)
  have hem : e ≠ m := fun h => hmC
    ⟨u, ⟨⟨_, hF0⟩, rfl⟩, hψu.trans h⟩
  -- the punctured covering surface is aspherical
  have := hE'.t2Space
  have hP : IsPuncturedSurface (Subtype.val : ({m}ᶜ : Set E) → E) g' 1 :=
    ⟨hE', isOpen_compl_singleton.isOpenEmbedding_subtypeVal, by simp, by simp⟩
  let G : Ω^ (Fin k) ({m}ᶜ : Set E) ⟨e, hem⟩ :=
    ⟨⟨fun y => ⟨ψ (F y), hmiss y⟩, (ψ.continuous.comp F.continuous).subtype_mk _⟩,
      fun y hy => Subtype.ext ((congrArg ψ (hFb y hy)).trans hψu)⟩
  have hG : GenLoop.Homotopic G GenLoop.const :=
    HomotopyGroup.subsingleton_iff.1
      (IsPuncturedSurface.subsingleton_homotopyGroup hP ⟨e, hem⟩ hk) G
  have key : ∀ (x : X) (h : q e = x) (f : Ω^ (Fin k) X x), (∀ y, f y = q (G y).1) →
      GenLoop.Homotopic f GenLoop.const := by
    rintro x rfl f hf
    exact GenLoop.homotopic_const_of_comp
      (⟨fun y => q y.1, hq.continuous.comp continuous_subtype_val⟩ : C(({m}ᶜ : Set E), X)) hG f hf
  exact key _ he f fun y => (congrFun hF y).symm.trans (congrFun hψ (F y)).symm

end StableMappingClass
