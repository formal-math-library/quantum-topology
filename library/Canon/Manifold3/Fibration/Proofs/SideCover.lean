/-
The rest of the boundary of a non-orientable manifold through its orientation cover.
-/
import Canon.Lemmas.Covering.PreimageBijective
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Manifold3.Fibration.Proofs.SideExclusions
import Canon.Manifold3.Fibration.Proofs.SurfaceTorsion

/-!
# The rest of the boundary of a non-orientable manifold

The ends of a non-orientable irreducible manifold that carry its fundamental group lift to the
orientation cover.  Were a component upstairs a disc, the group would have order two; were it a
sphere that covers its image twice, the group would have an element of order two, which for a
surface means order two again; a sphere mapped one to one is a boundary sphere downstairs.  So
the orientable case applies upstairs and descends.

## Main results

* `Canon.IsIrreducible.hasEulerChar_zero_and_meets_of_not_isOrientableB`
-/

noncomputable section

open Set Function Topology Metric Manifold.TwistedIBundle
open scoped Manifold ContDiff

/-- A two-sheeted covering by a space with trivial group makes the group of the base of order
two. -/
theorem IsCoveringMap.nonempty_mulEquiv_zmod_two {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [PathConnectedSpace E] {p : E → X} (hp : IsCoveringMap p)
    (h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2) (e : E) [Subsingleton (FundamentalGroup E e)] :
    Nonempty (FundamentalGroup X (p e) ≃* Multiplicative (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := hp.natCard_fiber_eq_index_range_map e
  rw [h2, (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range.eq_bot_iff_forall.2 ?_,
    Subgroup.index_bot] at h
  · exact ⟨mulEquivOfPrimeCardEq h.symm (by simp)⟩
  · rintro _ ⟨u, rfl⟩
    rw [Subsingleton.elim u 1, map_one]

/-- A sheet-exchanging map preserving a simply connected set gives an element of order two. -/
theorem IsCoveringMap.exists_sq_eq_one {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (hp : IsCoveringMap p) {τ : C(E, E)} (hpτ : ∀ e, p (τ e) = p e)
    (hττ : ∀ e, τ (τ e) = e) {C : Set E} [SimplyConnectedSpace C] (hτC : MapsTo τ C C) {e : E}
    (he : e ∈ C) (hne : τ e ≠ e) :
    ∃ γ : FundamentalGroup X (p e), γ ≠ 1 ∧ γ ^ 2 = 1 := by
  let P : Path (⟨e, he⟩ : C) ⟨τ e, hτC he⟩ := PathConnectedSpace.somePath _ _
  let Q : Path (τ e) e :=
    ((P.map continuous_subtype_val).map τ.continuous).cast rfl (hττ e).symm
  let A : Path e (τ e) := P.map continuous_subtype_val
  let γ : Path (p e) (p e) := (A.map hp.continuous).cast rfl (hpτ e).symm
  have hQ : (Q.map hp.continuous).cast (hpτ e).symm rfl = γ :=
    Path.ext (funext fun t => hpτ _)
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ), fun h1 => hne ?_, ?_⟩
  · have h := hp.monodromy_eq_of_map_eq (x := p e) (y := p e)
      (γ := Path.Homotopic.Quotient.mk γ) (ex := ⟨e, rfl⟩) (ey := ⟨τ e, hpτ e⟩)
      (Path.Homotopic.Quotient.mk A) rfl
    rw [show (Path.Homotopic.Quotient.mk γ) = Path.Homotopic.Quotient.refl (p e) from h1,
      hp.monodromy_refl] at h
    exact (congrArg Subtype.val h).symm
  · rw [pow_two]
    let D : Path (⟨e, he⟩ : C) ⟨e, he⟩ := P.trans
      ((P.map (f := fun z : C => (⟨τ z, hτC z.2⟩ : C)) (by fun_prop)).cast rfl
        (Subtype.ext (hττ e).symm))
    have hD : D.Homotopic (Path.refl _) := SimplyConnectedSpace.paths_homotopic D _
    have hD' : ((D.map continuous_subtype_val).map hp.continuous).Homotopic (Path.refl (p e)) :=
      (hD.map (⟨Subtype.val, continuous_subtype_val⟩ : C(C, E))).map ⟨p, hp.continuous⟩
    have hγγ : γ.trans γ = (D.map continuous_subtype_val).map hp.continuous := by
      rw [Path.map_trans, Path.map_trans]
      exact congrArg₂ Path.trans rfl hQ.symm
    exact (congrArg (fun q => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) hγγ).trans
      (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 hD'))

namespace Canon

/-- A local homeomorphism carries boundary points to boundary points and back. -/
theorem preimage_manifoldBoundary {n : ℕ} {E S : Type*} [TopologicalSpace E] [TopologicalSpace S]
    {p : E → S} (hp : IsLocalHomeomorph p) :
    p ⁻¹' manifoldBoundary n S = manifoldBoundary n E := by
  ext y
  obtain ⟨e, hy, rfl⟩ := hp y
  exact (OpenPartialHomeomorph.mem_manifoldBoundary_iff e hy).symm

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] {S₀ S₁ R : Set X}

/-- **The non-orientable case.**  In a non-orientable irreducible manifold every component of the
rest of the boundary between ends carrying the group, not of order two, has Euler characteristic
zero and meets both ends. -/
theorem IsIrreducible.hasEulerChar_zero_and_meets_of_not_isOrientableB (hirr : IsIrreducible X)
    (hnor : ¬ Manifold.IsOrientableB (𝓡∂ 3) X)
    (hbd : manifoldBoundary 3 X = S₀ ∪ R ∪ S₁) (h₀ : IsClosed S₀) (h₁ : IsClosed S₁)
    (hR : IsClosed R) (h01 : Disjoint S₀ S₁) (hS₀ : IsTopologicalManifoldWithBoundary 2 S₀)
    (hS₁ : IsTopologicalManifoldWithBoundary 2 S₁) (hRm : IsTopologicalManifoldWithBoundary 2 R)
    (hbS₀ : manifoldBoundary 2 S₀ = Subtype.val ⁻¹' R)
    (hbS₁ : manifoldBoundary 2 S₁ = Subtype.val ⁻¹' R)
    (hbR : manifoldBoundary 2 R = Subtype.val ⁻¹' (S₀ ∪ S₁))
    (hc₀ : IsConnected S₀) (hc₁ : IsConnected S₁)
    (hπ₀ : ∀ x : S₀, Bijective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S₀, X)) x))
    (hπ₁ : ∀ x : S₁, Bijective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S₁, X)) x))
    (htwo : ∀ x : S₀, IsEmpty (FundamentalGroup S₀ x ≃* Multiplicative (ZMod 2))) :
    ∀ y ∈ R, HasEulerChar (connectedComponentIn R y) 0 ∧
      (connectedComponentIn R y ∩ S₀).Nonempty ∧ (connectedComponentIn R y ∩ S₁).Nonempty := by
  classical
  have : IsManifold (𝓡∂ 3) 1 X := IsManifold.of_le (n := ∞) (by simp)
  let X' := Cover (𝓡∂ 3) X
  let p : X' → X := Cover.proj
  have hp : IsCoveringMap p := Cover.isCoveringMap_proj
  have h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2 := Cover.natCard_preimage_proj
  have hps : Surjective p := Cover.surjective_proj
  have : ConnectedSpace X' := Cover.connectedSpace_of_not_isOrientableB hnor
  have : CompactSpace X' :=
    ⟨by simpa using Cover.isCompact_preimage_proj (I := 𝓡∂ 3) (isCompact_univ (X := X))⟩
  have : T2Space X' := hp.t2Space
  have : SecondCountableTopology X' :=
    have := (𝓡∂ 3).secondCountableTopology
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X'
  have : LocallyPathConnectedSpace X' :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) X'
  have : PathConnectedSpace X' := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hor : IsOrientableManifold 3 X' :=
    Bridge.isOrientableManifold_of_isOrientableB_halfSpace ⟨Cover.orientation⟩
  have hlift : ∀ {A : Set X}, IsClosed A → IsTopologicalManifoldWithBoundary 2 A →
      IsClosed (p ⁻¹' A) ∧ IsTopologicalManifoldWithBoundary 2 (p ⁻¹' A) ∧
        ∀ B : Set X, manifoldBoundary 2 A = Subtype.val ⁻¹' B →
          manifoldBoundary 2 (p ⁻¹' A : Set X') = Subtype.val ⁻¹' (p ⁻¹' B) := by
    intro A hA hAm
    have hq := (hp.restrictPreimage A).isLocalHomeomorph
    have hAc := hA.preimage hp.continuous
    have : CompactSpace (p ⁻¹' A : Set X') := isCompact_iff_compactSpace.1 hAc.isCompact
    exact ⟨hAc, hAm.of_isLocalHomeomorph hq, fun B hB => by
      rw [← preimage_manifoldBoundary hq, hB]
      rfl⟩
  have hend : ∀ {A : Set X}, IsClosed A → IsTopologicalManifoldWithBoundary 2 A → IsConnected A →
      (∀ x : A, Bijective
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) x)) →
      IsConnected (p ⁻¹' A) ∧ ∀ x : (p ⁻¹' A : Set X'), Bijective
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(p ⁻¹' A, X')) x) := by
    intro A _ hAm hAc hπ
    have := hAm.locallyPathConnectedSpace
    have := isConnected_iff_connectedSpace.1 hAc
    exact ⟨(hp.isPathConnected_preimage_of_surjective_map hps
      (isPathConnected_iff_pathConnectedSpace.2 (pathConnectedSpace_iff_connectedSpace.2
        inferInstance)) fun x => (hπ x).2).isConnected, hp.bijective_map_val_preimage hπ⟩
  obtain ⟨h₀', hS₀', hb₀'⟩ := hlift h₀ hS₀
  obtain ⟨h₁', hS₁', hb₁'⟩ := hlift h₁ hS₁
  obtain ⟨hR', hRm', hbR'⟩ := hlift hR hRm
  obtain ⟨hc₀', hπ₀'⟩ := hend h₀ hS₀ hc₀ hπ₀
  obtain ⟨hc₁', hπ₁'⟩ := hend h₁ hS₁ hc₁ hπ₁
  have hbd' : manifoldBoundary 3 X' = p ⁻¹' S₀ ∪ p ⁻¹' R ∪ p ⁻¹' S₁ := by
    rw [← preimage_manifoldBoundary hp.isLocalHomeomorph, hbd]
    rfl
  -- no element of order two
  have hcard : ∀ x : X, ¬ Nonempty (FundamentalGroup X x ≃* Multiplicative (ZMod 2)) :=
    fun x ⟨d⟩ => by
      obtain ⟨x₀, hx₀⟩ := hc₀.nonempty
      exact (htwo ⟨x₀, hx₀⟩).false (((MulEquiv.ofBijective _ (hπ₀ ⟨x₀, hx₀⟩)).trans
        (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x₀ x)).trans d)
  have hχ' : ∀ z ∈ p ⁻¹' R, ∀ χ : ℤ, HasEulerChar (connectedComponentIn (p ⁻¹' R) z) χ → χ ≤ 0 := by
    intro z hz χ hχ
    by_contra! hpos
    obtain ⟨hKc, hKo, hKm, hKb⟩ := component_facts hR' hRm' hz
    set K := connectedComponentIn (p ⁻¹' R) z
    rcases sphere_or_contractible_end hor hbd' h₀' h₁' hR' (h01.preimage p) hS₀' hS₁' hRm'
      (hb₀' R hbS₀) (hb₁' R hbS₁) (hbR' _ hbR) hc₀' hc₁' (fun x => (hπ₀' x).1) (fun x => (hπ₁' x).1)
      hz hχ hpos
      with ⟨hdis, ⟨φ⟩⟩ | ⟨S, S', hcase, -, -, ⟨k, -, hkS⟩, -, hcontr⟩
    · have hKR : K ⊆ p ⁻¹' R := connectedComponentIn_subset _ _
      have hKconn : IsConnected K := isConnected_connectedComponentIn_iff.2 hz
      by_cases hd : ∃ ξ ∈ K, Cover.deck ξ ∈ K
      · obtain ⟨ξ, hξ, hdξ⟩ := hd
        have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
        have : SimplyConnectedSpace K :=
          φ.toHomotopyEquiv.simplyConnectedSpace
        have hmaps : MapsTo (Cover.deck (I := 𝓡∂ 3) (S := X)) K K := fun w hw => by
          rw [show K = connectedComponentIn (p ⁻¹' R) (Cover.deck ξ) from connectedComponentIn_eq hdξ]
          refine (hKconn.isPreconnected.image _
            Cover.continuous_deck.continuousOn).subset_connectedComponentIn
              (mem_image_of_mem _ hξ) ?_ (mem_image_of_mem _ hw)
          rintro _ ⟨v, hv, rfl⟩
          show p (Cover.deck v) ∈ R
          rw [show p (Cover.deck v) = p v from Cover.proj_deck v]
          exact hKR hv
        obtain ⟨γ, hne, hsq⟩ := hp.exists_sq_eq_one
          (τ := ⟨Cover.deck, Cover.continuous_deck⟩) Cover.proj_deck Cover.deck_deck hmaps hξ
          (Cover.deck_ne ξ)
        obtain ⟨x₀, hx₀⟩ := hc₀.nonempty
        let d := (MulEquiv.ofBijective _ (hπ₀ ⟨x₀, hx₀⟩)).trans
          (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x₀ (p ξ))
        have : CompactSpace S₀ := isCompact_iff_compactSpace.1 h₀.isCompact
        have := isConnected_iff_connectedSpace.1 hc₀
        obtain ⟨c⟩ := hS₀.nonempty_mulEquiv_zmod_two_of_sq_eq_one ⟨x₀, hx₀⟩ (γ := d.symm γ)
          (fun h => hne ((d.apply_symm_apply γ).symm.trans ((congrArg d h).trans (map_one d))))
          (by rw [← map_pow, hsq, map_one])
        exact (htwo _).false c
      · push Not at hd
        have hinj : InjOn p K := fun a ha b hb h => by
          rcases Cover.eq_or_eq_deck_of_proj_eq h with h' | h'
          · exact h'
          · exact absurd (h' ▸ ha) (hd b hb)
        set T := p '' K
        have hTR : T ⊆ R := image_subset_iff.2 hKR
        have hTc : IsClosed T := (hKc.isCompact.image hp.continuous).isClosed
        have hTR' : IsOpen (Subtype.val ⁻¹' T : Set R) := by
          convert (hp.restrictPreimage R).isOpenMap _ hKo using 1
          ext w
          refine ⟨fun ⟨v, hv, hvw⟩ => ⟨⟨v, hKR hv⟩, hv, Subtype.ext hvw⟩, ?_⟩
          rintro ⟨v, hv, rfl⟩
          exact ⟨v, hv, rfl⟩
        have hD : IsClosed (R \ T) := by
          convert hR.isClosedEmbedding_subtypeVal.isClosedMap _ hTR'.isClosed_compl using 1
          ext w
          simp
        have : CompactSpace K := isCompact_iff_compactSpace.1 hKc.isCompact
        obtain ⟨s, hs⟩ := hc₀.nonempty
        have hTS : ∀ w ∈ T, w ∉ S₀ ∪ S₁ := by
          rintro _ ⟨v, hv, rfl⟩ h
          exact disjoint_left.1 hdis hv h
        refine hirr.false_of_boundary_sphere (hTR.trans (hbd ▸ subset_union_right.trans
          subset_union_left)) hTc ?_ ⟨(((hp.continuous.comp continuous_subtype_val).isClosedEmbedding
            hinj.injective).isEmbedding.toHomeomorph.trans
              (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe]))).symm.trans φ⟩
          (z := s) (hbd.ge (Or.inl (Or.inl hs))) fun h => hTS s h (Or.inl hs)
        convert ((h₀.union h₁).union hD).isOpen_compl.preimage
          (continuous_subtype_val (p := (· ∈ manifoldBoundary 3 X))) using 1
        ext w
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rintro (h' | h')
          exacts [hTS _ h h', h'.2 h]
        · rcases hbd.le w.2 with (hw | hw) | hw
          exacts [absurd (Or.inl (Or.inl hw)) h, by_contra fun hwK => h (Or.inr ⟨hw, hwK⟩),
            absurd (Or.inl (Or.inr hw)) h]
    · have hπ : Bijective
          (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X')) ⟨k, hkS⟩) := by
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hπ₀' _, hπ₁' _]
      have : Subsingleton (FundamentalGroup X' k) := hπ.2.subsingleton
      exact hcard _ (hp.nonempty_mulEquiv_zmod_two h2 k)
  intro y hy
  obtain ⟨w, rfl⟩ := hps y
  have key := hasEulerChar_zero_and_meets_of_ends hor hbd' h₀' h₁' hR' (h01.preimage p) hS₀' hS₁'
    hRm' (hb₀' R hbS₀) (hb₁' R hbS₁) (hbR' _ hbR) hc₀' hc₁' hπ₀' hπ₁' hχ'
  set K := connectedComponentIn R (p w)
  obtain ⟨hKc, hKo, hKm, -⟩ := component_facts hR hRm hy
  have hdown : p '' connectedComponentIn (p ⁻¹' R) w ⊆ K :=
    (isPreconnected_connectedComponentIn.image _ hp.continuous.continuousOn
      ).subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hy))
        (image_subset_iff.2 (connectedComponentIn_subset _ _))
  obtain ⟨-, ⟨a, haK, ha⟩, b, hbK, hb⟩ := key w hy
  refine ⟨?_, ⟨p a, hdown ⟨a, haK, rfl⟩, ha⟩, ⟨p b, hdown ⟨b, hbK, rfl⟩, hb⟩⟩
  set L : Set X' := p ⁻¹' K
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc.isCompact
  have : CompactSpace L := isCompact_iff_compactSpace.1 (hKc.preimage hp.continuous).isCompact
  obtain ⟨χ, hχK, hχL⟩ := exists_hasEulerChar_of_two_sheeted hKm (hp.restrictPreimage K)
    fun x => (natCard_fibre_restrictPreimage K x).trans (h2 x.1)
  have hcomp : ∀ v : L, connectedComponentIn L v = connectedComponentIn (p ⁻¹' R) (v : X') :=
    fun v => by
      refine (connectedComponentIn_mono _ (preimage_mono (connectedComponentIn_subset _ _))).antisymm
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn (connectedComponentIn_subset R (p w) v.2)) ?_)
      intro u hu
      show p u ∈ connectedComponentIn R (p w)
      rw [connectedComponentIn_eq v.2]
      exact (isPreconnected_connectedComponentIn.image _ hp.continuous.continuousOn
        ).subset_connectedComponentIn
          (mem_image_of_mem _ (mem_connectedComponentIn (connectedComponentIn_subset R (p w) v.2)))
          (image_subset_iff.2 (connectedComponentIn_subset _ _)) (mem_image_of_mem _ hu)
  have hLm : IsTopologicalManifoldWithBoundary 2 L :=
    hKm.of_isLocalHomeomorph (hp.restrictPreimage K).isLocalHomeomorph
  have := hLm.locallyPathConnectedSpace
  have := hLm.finite_connectedComponents
  have hfin : (range (connectedComponent : L → Set L)).Finite :=
    (finite_range fun c : ConnectedComponents L => ConnectedComponents.mk ⁻¹' {c}).subset <|
      range_subset_iff.2 fun v => ⟨_, connectedComponents_preimage_singleton⟩
  have hzero : ∀ v : L, HasEulerChar (connectedComponent v) 0 := fun v =>
    (key v (connectedComponentIn_subset R (p w) v.2)).1.of_homeomorph <|
      ((IsEmbedding.subtypeVal.homeomorphImage _).trans
        (Homeomorph.setCongr ((connectedComponentIn_eq_image v.2).symm.trans (hcomp v)))).symm
  have := hχL.unique (hasEulerChar_of_components hfin (fun _ => 0) hzero)
  simp only [Finset.sum_const_zero] at this
  obtain rfl : χ = 0 := by omega
  exact hχK

end Canon
