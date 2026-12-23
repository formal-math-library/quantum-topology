/-
An end with a group of finite index carries the group.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Manifold3.Fibration.Proofs.Side
import Canon.Manifold3.Hyperbolisation.Proofs.TopPiece.CoverSurfaces
import Canon.Manifold3.TorusDecomposition.Proofs.IndexTwo

/-!
# An end with a group of finite index carries the group

Let the boundary of a compact connected orientable 3-manifold consist of two ends of one negative
Euler characteristic and a surface without components of positive Euler characteristic, and let
the group of the first end inject with finite index.  Were it not everything, the cover with that
group would have over the first end the lifted end and more, over the second end more again, so
three times the Euler characteristic on its boundary, which is more classes than twice those of
the end: half lives says no.

## Main results

* `Canon.surjective_map_of_finiteIndex_end`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {X : Type} [TopologicalSpace X] [T2Space X]

/-- Two disjoint closed surfaces in a space make a surface, bounded where they are. -/
theorem union_surface_facts [SecondCountableTopology X] {A C B : Set X} (hA : IsClosed A)
    (hC : IsClosed C) (hAC : Disjoint A C) (hAm : IsTopologicalManifoldWithBoundary 2 A)
    (hCm : IsTopologicalManifoldWithBoundary 2 C) (hbA : manifoldBoundary 2 A = Subtype.val ⁻¹' B)
    (hbC : manifoldBoundary 2 C = Subtype.val ⁻¹' B) :
    IsTopologicalManifoldWithBoundary 2 ↥(A ∪ C) ∧
      manifoldBoundary 2 ↥(A ∪ C) = Subtype.val ⁻¹' B ∧
      ∀ {a c : ℤ}, HasEulerChar A a → HasEulerChar C c → HasEulerChar ↥(A ∪ C) (a + c) := by
  have hA0 : IsOpen (Subtype.val ⁻¹' A : Set ↥(A ∪ C)) := by
    convert (hC.preimage (continuous_subtype_val (p := (· ∈ A ∪ C)))).isOpen_compl using 1
    ext z
    exact ⟨fun h => disjoint_left.1 hAC h, fun h => z.2.resolve_right h⟩
  have hC0 : IsOpen (Subtype.val ⁻¹' C : Set ↥(A ∪ C)) := by
    convert (hA.preimage (continuous_subtype_val (p := (· ∈ A ∪ C)))).isOpen_compl using 1
    ext z
    exact ⟨fun h h' => disjoint_left.1 hAC h' h, fun h => z.2.resolve_left h⟩
  have hAA : IsOpen (Subtype.val ⁻¹' A : Set A) := by
    rw [Subtype.coe_preimage_self]; exact isOpen_univ
  have hCC : IsOpen (Subtype.val ⁻¹' C : Set C) := by
    rw [Subtype.coe_preimage_self]; exact isOpen_univ
  refine ⟨IsTopologicalManifoldWithBoundary.of_pieces fun z hz => hz.elim
      (fun h => ⟨A, A, h, subset_union_left, subset_rfl, hA0, hAA, hAm⟩)
      fun h => ⟨C, C, h, subset_union_right, subset_rfl, hC0, hCC, hCm⟩, ?_, fun ha hc =>
    HasEulerChar.of_disjoint hA0 hC0
      (by rw [← preimage_union]; exact eq_univ_of_forall fun z => z.2) (hAC.preimage _)
      (ha.of_homeomorph (subsetHomeomorph subset_union_left))
      (hc.of_homeomorph (subsetHomeomorph subset_union_right))⟩
  ext ⟨z, hz⟩
  rcases hz with h | h
  · rw [mem_manifoldBoundary_iff_of_pieces (O := A) subset_union_left subset_rfl hA0 hAA h, hbA]
    rfl
  · rw [mem_manifoldBoundary_iff_of_pieces (O := C) subset_union_right subset_rfl hC0 hCC h, hbC]
    rfl

/-- The rest of the boundary between two ends is orientable. -/
theorem isOrientableManifold_rest {S₀ S₁ R B : Set X} (hB : B = S₀ ∪ R ∪ S₁) (h₀ : IsClosed S₀)
    (h₁ : IsClosed S₁) (hBor : IsOrientableManifold 2 B)
    (hRm : IsTopologicalManifoldWithBoundary 2 R)
    (hbR : manifoldBoundary 2 R = Subtype.val ⁻¹' (S₀ ∪ S₁)) : IsOrientableManifold 2 R := by
  refine hBor.of_piece hRm (O := R ∩ (S₀ ∪ S₁)ᶜ) inter_subset_left
    (inter_subset_left.trans (hB ▸ subset_union_right.trans subset_union_left)) ?_ ?_
    fun z hz => ⟨z.2, fun h => hbR.ge h hz⟩
  · rw [preimage_inter, Subtype.coe_preimage_self, univ_inter]
    exact (h₀.union h₁).isOpen_compl.preimage continuous_subtype_val
  · convert (h₀.union h₁).isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ B))) using 1
    ext z
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases hB.le z.2 with (h' | h') | h'
    exacts [absurd (Or.inl h') h, h', absurd (Or.inr h') h]

variable [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

/-- **An end with a group of finite index carries the group**, if the other end has the same
negative Euler characteristic and the rest of the boundary none of positive Euler
characteristic. -/
theorem surjective_map_of_finiteIndex_end (hor : IsOrientableManifold 3 X) {S₀ S₁ R : Set X}
    (hbd : manifoldBoundary 3 X = S₀ ∪ R ∪ S₁) (h₀ : IsClosed S₀) (h₁ : IsClosed S₁)
    (hR : IsClosed R) (h01 : Disjoint S₀ S₁) (hS₀ : IsTopologicalManifoldWithBoundary 2 S₀)
    (hS₁ : IsTopologicalManifoldWithBoundary 2 S₁) (hRm : IsTopologicalManifoldWithBoundary 2 R)
    (hbS₀ : manifoldBoundary 2 S₀ = Subtype.val ⁻¹' R)
    (hbS₁ : manifoldBoundary 2 S₁ = Subtype.val ⁻¹' R)
    (hbR : manifoldBoundary 2 R = Subtype.val ⁻¹' (S₀ ∪ S₁))
    (hc₀ : IsConnected S₀) (hc₁ : IsConnected S₁) {χ : ℤ} (hχ : χ < 0) (hχ₀ : HasEulerChar S₀ χ)
    (hχ₁ : HasEulerChar S₁ χ)
    (hχR : ∀ y ∈ R, ∀ w : ℤ, HasEulerChar (connectedComponentIn R y) w → w ≤ 0)
    (x : S₀)
    (hinj : Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S₀, X)) x))
    [hfi : (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S₀, X)) x).range.FiniteIndex] :
    Surjective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S₀, X)) x) := by
  classical
  by_contra hns
  set j₀ : C(S₀, X) := ⟨Subtype.val, continuous_subtype_val⟩
  set G := (FundamentalGroup.map j₀ x).range
  have hXm := hor.1
  have := hXm.secondCountable
  have := hXm.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨hBor, -⟩ := hor.manifoldBoundary_two
  set B := manifoldBoundary 3 X with hBdef
  have hB10 : B = S₁ ∪ R ∪ S₀ := hbd.trans (by ext; simp only [mem_union]; tauto)
  have hor₀ := isOrientableManifold_end hbd h₁ hR h01 hBor hS₀ hbS₀
  have hor₁ := isOrientableManifold_end hB10 h₀ hR h01.symm hBor hS₁ hbS₁
  have horR := isOrientableManifold_rest hbd h₀ h₁ hBor hRm hbR
  -- the covering of the group of the end
  obtain ⟨W, _, u, hu⟩ := hXm.exists_isUniversalCover
  obtain ⟨X', _, p, hp, e, _, hG⟩ := hu.exists_isCoveringMap_range_eq (j₀ x) G
  have hmem : ∀ η : FundamentalGroup X (j₀ x), η ∈ G ↔ hp.monodromy η e = e := fun η => by
    rw [← hG]
    exact hp.mem_range_mapOfEq_iff_o e η
  have : CompactSpace X' :=
    NormalSurfaces.TorusFamily.compactSpace_of_finiteIndex hp e G fun η h => (hmem η).1 h
  have : T2Space X' := hp.t2Space
  let _ : ChartedSpace (EuclideanHalfSpace 3) X' := hp.isLocalHomeomorph.pullbackChartedSpace
  have : IsManifold (𝓡∂ 3) ∞ X' := hp.isLocalHomeomorph.isManifold_pullbackChartedSpace _ _
  have : SecondCountableTopology X' :=
    have := (𝓡∂ 3).secondCountableTopology
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X'
  have hor' : IsOrientableManifold 3 X' :=
    hor.of_isLocalHomeomorph isTopologicalManifoldWithBoundary_of_chartedSpace hp.isLocalHomeomorph
  have hfin : ∀ z, (p ⁻¹' {z}).Finite := fun z => by
    have := (hp z).1
    have : CompactSpace (p ⁻¹' {z}) :=
      isCompact_iff_compactSpace.1 (isClosed_singleton.preimage hp.continuous).isCompact
    exact Set.finite_coe_iff.1 finite_of_compact_of_discrete
  -- the lifted end
  have : ConnectedSpace S₀ := isConnected_iff_connectedSpace.1 hc₀
  have : ConnectedSpace S₁ := isConnected_iff_connectedSpace.1 hc₁
  have : CompactSpace S₀ := isCompact_iff_compactSpace.1 h₀.isCompact
  have : CompactSpace S₁ := isCompact_iff_compactSpace.1 h₁.isCompact
  have : CompactSpace R := isCompact_iff_compactSpace.1 hR.isCompact
  have := hS₀.locallyPathConnectedSpace
  have : PathConnectedSpace S₀ := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨s, ⟨hsx, hps⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts_of_range_le (f := j₀) (a₀ := x) e.2 hG.ge
  have hbij : Bijective (FundamentalGroup.map s x) := by
    have hfac : ∀ γ, FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ (congrFun hps x)
        (FundamentalGroup.map s x γ) = FundamentalGroup.map j₀ x γ := fun γ => by
      induction γ using Path.Homotopic.Quotient.ind with | mk l => ?_
      rw [FundamentalGroup.mapOfEq_apply]
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => congrFun hps (l t)))
    have hr : (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ (congrFun hps x)).range = G := by
      have key : ∀ (w : X') (hw : p w = j₀ x), w = e →
          (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ hw).range = G := by
        rintro w hw rfl
        exact hG
      exact key _ _ hsx
    have hpi : Injective (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ (congrFun hps x)) :=
      fun δ δ' h => by
        simp only [FundamentalGroup.mapOfEq_apply] at h
        exact hp.injective_path_homotopic_map _ _
          (NormalSurfaces.TorusFamily.quotient_cast_injective _ _ h)
    refine ⟨fun γ γ' h => hinj (by rw [← hfac, ← hfac, h]), fun δ => ?_⟩
    obtain ⟨γ, hγ⟩ : FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ (congrFun hps x) δ ∈ G :=
      hr.le ⟨δ, rfl⟩
    exact ⟨γ, hpi ((hfac γ).trans hγ)⟩
  have hrank := (LinearEquiv.ofBijective _
    (RealFirstCohomology.bijective_map_of_bijective s x hbij)).finrank_eq
  -- over the first end lies more than the lift
  set A₀ := p ⁻¹' S₀
  set A₁ := p ⁻¹' S₁
  set A' := p ⁻¹' R
  have hq₀ : IsCoveringMap (S₀.restrictPreimage p) := hp.restrictPreimage S₀
  have : CompactSpace A₀ :=
    isCompact_iff_compactSpace.1 (h₀.preimage hp.continuous).isCompact
  have : CompactSpace A₁ :=
    isCompact_iff_compactSpace.1 (h₁.preimage hp.continuous).isCompact
  have : CompactSpace A' :=
    isCompact_iff_compactSpace.1 (hR.preimage hp.continuous).isCompact
  have hA₀m := hS₀.of_isLocalHomeomorph hq₀.isLocalHomeomorph
  have hA₁m := hS₁.of_isLocalHomeomorph (hp.restrictPreimage S₁).isLocalHomeomorph
  have hA'm := hRm.of_isLocalHomeomorph (hp.restrictPreimage R).isLocalHomeomorph
  have hps₀ : ∀ z : S₀, p (s z) = (z : X) := congrFun hps
  let s' : C(S₀, A₀) := ⟨fun z => ⟨s z, mem_preimage.2 (mem_of_eq_of_mem (hps₀ z) z.2)⟩,
    s.continuous.subtype_mk _⟩
  have hsec : ∀ z, S₀.restrictPreimage p (s' z) = z := fun z => Subtype.ext (congrFun hps z)
  have hopen : IsOpenMap s' := (IsLocalHomeomorph.of_comp (g := S₀.restrictPreimage p)
    (by rw [show S₀.restrictPreimage p ∘ s' = id from funext hsec]
        exact (Homeomorph.refl _).isLocalHomeomorph)
    hq₀.isLocalHomeomorph s'.continuous).isOpenMap
  have hclopen : IsClopen (range s') := ⟨(isCompact_range s'.continuous).isClosed, hopen.isOpen_range⟩
  obtain ⟨g, hg⟩ : ∃ g, g ∉ G := by
    by_contra h
    exact hns fun γ => not_not.1 fun hγ => h ⟨γ, hγ⟩
  set e₂ := hp.monodromy g e
  let z₂ : A₀ := ⟨e₂, show p e₂ ∈ S₀ from e₂.2.symm ▸ x.2⟩
  have hz₂ : z₂ ∉ range s' := fun ⟨z, hz⟩ => by
    have hzx : z = x := (hsec z).symm.trans
      ((congrArg (S₀.restrictPreimage p) hz).trans (Subtype.ext e₂.2))
    subst hzx
    exact hg ((hmem g).2 (Subtype.ext ((congrArg Subtype.val hz).symm.trans hsx)))
  have := hA₀m.locallyPathConnectedSpace
  have := hA₁m.locallyPathConnectedSpace
  have := hA₀m.finite_connectedComponents
  have := hA₁m.finite_connectedComponents
  have htwo : 2 ≤ Nat.card (ConnectedComponents A₀) := by
    have : Nontrivial (ConnectedComponents A₀) := by
      refine ⟨⟨ConnectedComponents.mk (s' x), ConnectedComponents.mk z₂, fun h => hz₂ ?_⟩⟩
      exact hclopen.connectedComponent_subset ⟨x, rfl⟩ (ConnectedComponents.coe_eq_coe'.1 h.symm)
    exact Finite.one_lt_card
  have := hS₁.locallyPathConnectedSpace
  have : PathConnectedSpace S₁ := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hps' : Surjective p := hp.surjective_of_pathConnectedSpace
  obtain ⟨x₁, hx₁⟩ := hc₁.nonempty
  obtain ⟨e₁, he₁⟩ := hps' x₁
  have hone : 1 ≤ Nat.card (ConnectedComponents A₁) :=
    Nat.card_pos_iff.2 ⟨⟨ConnectedComponents.mk ⟨e₁, show p e₁ ∈ S₁ from he₁.symm ▸ hx₁⟩⟩,
      inferInstance⟩
  -- the Euler characteristics
  have hfin' : ∀ {T : Set X} (t : T), (T.restrictPreimage p ⁻¹' {t}).Finite := fun {T} t =>
    ((hfin t).preimage Subtype.val_injective.injOn).subset fun z hz => congrArg Subtype.val hz
  have hcomp : ∀ {T : Set X} [ConnectedSpace T] {w : ℤ}, HasEulerChar T w →
      ∀ (t : T) (v : ℤ), HasEulerChar (connectedComponent t) v → v ≤ w := fun {T} _ {w} hw t v hv =>
    ((hv.of_homeomorph ((Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ t)).trans
      (Homeomorph.Set.univ T))).unique hw).le
  obtain ⟨w₀, hw₀, hw₀le⟩ := IsCoveringMap.exists_hasEulerChar_le hq₀ hfin' hor₀ (hcomp hχ₀)
  obtain ⟨w₁, hw₁, hw₁le⟩ :=
    IsCoveringMap.exists_hasEulerChar_le (hp.restrictPreimage S₁) hfin' hor₁ (hcomp hχ₁)
  obtain ⟨w, hw, hwle⟩ := IsCoveringMap.exists_hasEulerChar_le (hp.restrictPreimage R) hfin' horR
    (c := 0) fun y v hv => hχR y y.2 v (hv.of_homeomorph
      ((IsEmbedding.subtypeVal.homeomorphImage _).trans
        (Homeomorph.setCongr (connectedComponentIn_eq_image y.2).symm)))
  have hpre : ∀ {A C : Set X}, manifoldBoundary 2 A = Subtype.val ⁻¹' C →
      manifoldBoundary 2 (p ⁻¹' A : Set X') = Subtype.val ⁻¹' (p ⁻¹' C) := fun {A C} h => by
    rw [← preimage_manifoldBoundary (hp.restrictPreimage A).isLocalHomeomorph, h]
    rfl
  obtain ⟨hUm, hUb, hUχ⟩ := union_surface_facts (h₀.preimage hp.continuous)
    (h₁.preimage hp.continuous) (h01.preimage p) hA₀m hA₁m (hpre hbS₀) (hpre hbS₁)
  have hB' : manifoldBoundary 3 X' = A₀ ∪ A₁ ∪ A' := by
    rw [← preimage_manifoldBoundary hp.isLocalHomeomorph, ← hBdef, hbd]
    ext z
    simp only [A₀, A₁, A', mem_preimage, mem_union]
    tauto
  have hχB := (hUχ hw₀ hw₁).union_sets ((h₀.preimage hp.continuous).union (h₁.preimage hp.continuous))
    (hR.preimage hp.continuous) isClosed_empty (disjoint_empty _) hUm hA'm (fun z hz => hUb.ge hz)
    (fun z hz => Or.inl (hUb.le hz)) ((hpre hbR).trans (by rw [preimage_union])) hw
  -- half lives
  obtain ⟨hfd, hlives⟩ := finrank_realFirstCohomology_boundary_le (M := X') hor'
  obtain ⟨hB'or, hB'b⟩ := hor'.manifoldBoundary_two
  have : CompactSpace (manifoldBoundary 3 X') :=
    isCompact_iff_compactSpace.1 isClosed_manifoldBoundary.isCompact
  have hle := hB'or.two_mul_card_sub_le_finrank hB'b
    (hχB.of_homeomorph (Homeomorph.setCongr hB'.symm))
  obtain ⟨g₀, b₀, -, hχg, hr₀, hb₀⟩ := hor₀.exists_type_eulerChar
  have hg₀ := hχ₀.unique hχg
  rw [hrank, hr₀] at hlives
  simp only [surfaceEulerChar] at hg₀
  have := hB'or.1.locallyPathConnectedSpace
  have := hB'or.1.finite_connectedComponents
  have hz₀B : (z₂ : X') ∈ manifoldBoundary 3 X' := hB'.ge (Or.inl (Or.inl z₂.2))
  have hBpos : 1 ≤ Nat.card (ConnectedComponents (manifoldBoundary 3 X')) :=
    Nat.card_pos_iff.2 ⟨⟨ConnectedComponents.mk ⟨z₂, hz₀B⟩⟩, inferInstance⟩
  have hBtwo : b₀ = 0 → 2 ≤ Nat.card (ConnectedComponents (manifoldBoundary 3 X')) := fun h => by
    have hoff : ∀ z ∈ S₀, z ∉ R := fun z hz hzR =>
      (hb₀.1 h).le (hbS₀.ge (show ((⟨z, hz⟩ : S₀) : X) ∈ R from hzR))
    have hcl : IsClopen (Subtype.val ⁻¹' A₀ : Set (manifoldBoundary 3 X')) := by
      refine ⟨(h₀.preimage hp.continuous).preimage continuous_subtype_val, ?_⟩
      convert (((h₁.preimage hp.continuous).union (hR.preimage hp.continuous)).preimage
        (continuous_subtype_val (p := (· ∈ manifoldBoundary 3 X')))).isOpen_compl using 1
      ext z
      refine ⟨fun hz hz' => hz'.elim (disjoint_left.1 h01 hz) (hoff _ hz), fun hz => ?_⟩
      rcases hB'.le z.2 with (h' | h') | h'
      exacts [h', absurd (Or.inl h') hz, absurd (Or.inr h') hz]
    have : Nontrivial (ConnectedComponents (manifoldBoundary 3 X')) := by
      refine ⟨⟨ConnectedComponents.mk ⟨z₂, hz₀B⟩,
        ConnectedComponents.mk ⟨e₁, hB'.ge (Or.inl (Or.inr (show p e₁ ∈ S₁ from he₁.symm ▸ hx₁)))⟩,
        fun h' => ?_⟩⟩
      exact disjoint_left.1 h01
        (show p e₁ ∈ S₀ from hcl.connectedComponent_subset (show (⟨z₂, hz₀B⟩ :
          manifoldBoundary 3 X') ∈ _ from z₂.2) (ConnectedComponents.coe_eq_coe'.1 h'.symm))
        (he₁.symm ▸ hx₁)
    exact Finite.one_lt_card
  have e₀le : w₀ ≤ 2 * χ := hw₀le.trans (Int.mul_le_mul_of_nonpos_right (by exact_mod_cast htwo) hχ.le)
  have e₁le : w₁ ≤ χ := hw₁le.trans (by
    simpa using Int.mul_le_mul_of_nonpos_right (c := χ)
      (show (1 : ℤ) ≤ Nat.card (ConnectedComponents A₁) by exact_mod_cast hone) hχ.le)
  simp only [mul_zero] at hwle
  omega

end Canon

end
