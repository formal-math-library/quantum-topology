/-
The rest of the boundary between two ends with the group of an orientable 3-manifold.
-/
import Canon.Manifold3.Fibration.Proofs.BoundaryHalfLives
import Canon.Manifold3.Fibration.Proofs.BoundaryPieces
import Canon.Manifold3.Fibration.Proofs.BoundarySurface
import Canon.Other.Proofs.Lemmas.Manifold.Surface.AnnulusRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Examples
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerComponents

/-!
# The rest of the boundary

Let the boundary of a compact connected orientable 3-manifold consist of two disjoint connected
surfaces, the ends, each bijective on fundamental groups into the manifold, and a surface with no
component of positive Euler characteristic.  Half lives bounds the classes of the boundary, so
every component of the third surface has Euler characteristic zero; one with both circles on one
end would, glued to that end, give a surface with no more classes than the end, though the map to
the circle winding across it dies on the end.  So each component meets both ends.

## Main results

* `Canon.hasEulerChar_zero_and_meets_of_ends`
-/

noncomputable section

open Set Function Topology Real
open scoped Manifold ContDiff unitInterval

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- A component of a closed set that is a surface is a clopen surface in it, bounded where it is. -/
theorem component_facts [T2Space X] {R : Set X} (hR : IsClosed R)
    (hRm : IsTopologicalManifoldWithBoundary 2 R) {y : X} (hy : y ∈ R) :
    IsClosed (connectedComponentIn R y) ∧
      IsOpen (Subtype.val ⁻¹' connectedComponentIn R y : Set R) ∧
      IsTopologicalManifoldWithBoundary 2 (connectedComponentIn R y) ∧
      ∀ z : connectedComponentIn R y, z ∈ manifoldBoundary 2 (connectedComponentIn R y) ↔
        (⟨z, connectedComponentIn_subset R y z.2⟩ : R) ∈ manifoldBoundary 2 R := by
  have := hRm.locallyPathConnectedSpace
  have ho : IsOpen (Subtype.val ⁻¹' connectedComponentIn R y : Set R) := by
    rw [connectedComponentIn_eq_image hy, preimage_image_eq _ Subtype.val_injective]
    exact isOpen_connectedComponent
  have he := IsOpenEmbedding.inclusion (connectedComponentIn_subset R y) ho
  refine ⟨?_, ho, hRm.of_isOpenEmbedding he, fun z =>
    (mem_manifoldBoundary_iff_of_isOpenEmbedding he z).symm⟩
  rw [connectedComponentIn_eq_image hy]
  exact hR.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

/-- A component of the side with both circles on one end glues to it to a surface on which a
class dies that the manifold cannot carry. -/
theorem meets_of_ends [CompactSpace X] [T2Space X] [SecondCountableTopology X] {S S' R B : Set X}
    (hB : B = S ∪ R ∪ S') (hS : IsClosed S) (hS' : IsClosed S') (hR : IsClosed R)
    (hdisj : Disjoint S S') (hBor : IsOrientableManifold 2 B) [PreconnectedSpace B]
    (hSor : IsOrientableManifold 2 S) (hRm : IsTopologicalManifoldWithBoundary 2 R)
    (hbS : manifoldBoundary 2 S = Subtype.val ⁻¹' R)
    (hbR : manifoldBoundary 2 R = Subtype.val ⁻¹' (S ∪ S'))
    (hSc : IsConnected S) (hS'ne : S'.Nonempty)
    (hbij : Bijective (RealFirstCohomology.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X))))
    {y : X} (hy : y ∈ R) (hχ : HasEulerChar (connectedComponentIn R y) 0) :
    (connectedComponentIn R y ∩ S').Nonempty := by
  by_contra hKS'
  rw [not_nonempty_iff_eq_empty] at hKS'
  set K := connectedComponentIn R y
  obtain ⟨hKc, hKo, hKm, hKb⟩ := component_facts hR hRm hy
  have hKR : K ⊆ R := connectedComponentIn_subset R y
  have hKconn : IsConnected K := isConnected_connectedComponentIn_iff.2 hy
  set D := R \ K
  have hD : IsClosed D := by
    convert hR.isClosedEmbedding_subtypeVal.isClosedMap _ hKo.isClosed_compl using 1
    ext z
    simp [D]
    tauto
  set Q := S ∪ K
  have hQc : IsClosed Q := hS.union hKc
  set W : Set X := (S' ∪ D)ᶜ
  have hW : IsOpen W := (hS'.union hD).isOpen_compl
  have hQB : Q ⊆ B := hB ▸ union_subset (subset_union_left.trans subset_union_left)
    (hKR.trans (subset_union_right.trans subset_union_left))
  have hBW : B ∩ W = Q ∩ W := Subset.antisymm (fun z ⟨hz, hzW⟩ => ⟨by
      rw [hB] at hz
      rcases hz with (hzS | hzR) | hzS'
      · exact Or.inl hzS
      · exact Or.inr (by_contra fun hzK => hzW (Or.inr ⟨hzR, hzK⟩))
      · exact absurd (Or.inl hzS') hzW, hzW⟩) (inter_subset_inter_left _ hQB)
  -- the boundary of the component lies on the end
  have hKS : manifoldBoundary 2 K = Subtype.val ⁻¹' S := by
    ext z
    rw [hKb, hbR]
    exact ⟨fun h => h.resolve_right fun h' => hKS'.le ⟨z.2, h'⟩, Or.inl⟩
  obtain ⟨s', hs'⟩ := hS'ne
  have hs'B : s' ∈ B := hB ▸ Or.inr hs'
  -- a clopen part of the boundary surface would be all of it
  have hclopen : ∀ T : Set X, IsClosed T → T ⊆ B → T.Nonempty → s' ∉ T →
      ∀ U : Set X, IsOpen U → B ∩ U = T → False := fun T hT hTB ⟨t, ht⟩ hsT U hU hUT => by
    have hc : IsClopen (Subtype.val ⁻¹' T : Set B) := ⟨hT.preimage continuous_subtype_val, by
      convert hU.preimage (continuous_subtype_val (p := (· ∈ B))) using 1
      ext z
      exact ⟨fun h => (hUT.ge h).2, fun h => hUT.le ⟨z.2, h⟩⟩⟩
    exact hsT ((hc.eq_univ ⟨⟨t, hTB ht⟩, ht⟩).ge (mem_univ (⟨s', hs'B⟩ : B)))
  obtain ⟨z₀, hz₀K, hz₀S⟩ : (K ∩ S).Nonempty := by
    by_contra hKS0
    rw [not_nonempty_iff_eq_empty] at hKS0
    refine hclopen K hKc (subset_union_right.trans hQB) hKconn.nonempty
      (fun h => hKS'.le ⟨h, hs'⟩) (S ∪ S' ∪ D)ᶜ ((hS.union hS').union hD).isOpen_compl ?_
    ext z
    refine ⟨fun ⟨hz, hz'⟩ => ?_, fun hz => ⟨hQB (Or.inr hz), ?_⟩⟩
    · rw [hB] at hz
      rcases hz with (hzS | hzR) | hzS'
      · exact absurd (Or.inl (Or.inl hzS)) hz'
      · exact by_contra fun hzK => hz' (Or.inr ⟨hzR, hzK⟩)
      · exact absurd (Or.inl (Or.inr hzS')) hz'
    · rintro ((h | h) | h)
      exacts [hKS0.le ⟨hz, h⟩, hKS'.le ⟨hz, h⟩, h.2 hz]
  obtain ⟨x₁, hx₁S, hx₁D⟩ : (S ∩ D).Nonempty := by
    by_contra hSD
    rw [not_nonempty_iff_eq_empty] at hSD
    refine hclopen Q hQc hQB ⟨z₀, Or.inl hz₀S⟩ ?_ W hW (hBW.trans (inter_eq_left.2 ?_))
    · rintro (h | h)
      exacts [disjoint_left.1 hdisj h hs', hKS'.le ⟨h, hs'⟩]
    · rintro z (h | h) (h' | h')
      exacts [disjoint_left.1 hdisj h h', hSD.le ⟨h, h'⟩, hKS'.le ⟨h, h'⟩, h'.2 h]
  -- the union is an orientable surface with boundary
  have hOB : IsOpen (Subtype.val ⁻¹' (Q ∩ W) : Set B) := by
    rw [← hBW, preimage_inter, Subtype.coe_preimage_self, univ_inter]
    exact hW.preimage continuous_subtype_val
  have hOQ : IsOpen (Subtype.val ⁻¹' (Q ∩ W) : Set Q) := by
    rw [preimage_inter, Subtype.coe_preimage_self, univ_inter]
    exact hW.preimage continuous_subtype_val
  have hQK : IsOpen (Subtype.val ⁻¹' (Q \ K) : Set Q) := by
    rw [preimage_sdiff, Subtype.coe_preimage_self, ← compl_eq_univ_sdiff]
    exact (hKc.preimage continuous_subtype_val).isOpen_compl
  have hSK : IsOpen (Subtype.val ⁻¹' (Q \ K) : Set S) := by
    convert (hKc.preimage (continuous_subtype_val (p := (· ∈ S)))).isOpen_compl using 1
    ext z
    exact ⟨fun h => h.2, fun h => ⟨Or.inl z.2, h⟩⟩
  have hQKS : Q \ K ⊆ S := fun z hz => hz.1.resolve_right hz.2
  have hQm : IsTopologicalManifoldWithBoundary 2 Q :=
    IsTopologicalManifoldWithBoundary.of_pieces fun z hz => by
      by_cases hzK : z ∈ K
      · refine ⟨Q ∩ W, B, ⟨hz, ?_⟩, inter_subset_left, inter_subset_left.trans hQB, hOQ, hOB,
          hBor.1⟩
        rintro (h | h)
        exacts [hKS'.le ⟨hzK, h⟩, h.2 hzK]
      · exact ⟨Q \ K, S, ⟨hz, hzK⟩, sdiff_subset, hQKS, hQK, hSK, hSor.1⟩
  have hbdQ : ∀ z (hz : z ∈ Q), z ∉ W → (⟨z, hz⟩ : Q) ∈ manifoldBoundary 2 Q := fun z hz hzW => by
    have hzK : z ∉ K := fun h => hzW (by
      rintro (h' | h')
      exacts [hKS'.le ⟨h, h'⟩, h'.2 h])
    rw [mem_manifoldBoundary_iff_of_pieces (O := Q \ K) sdiff_subset hQKS hQK hSK ⟨hz, hzK⟩, hbS]
    rcases not_not.1 hzW with h | h
    exacts [absurd h (disjoint_left.1 hdisj (hQKS ⟨hz, hzK⟩)), h.1]
  have hQor : IsOrientableManifold 2 Q :=
    hBor.of_piece hQm inter_subset_left (inter_subset_left.trans hQB) hOQ hOB fun z hz =>
      ⟨z.2, by_contra fun hzW => hbdQ z z.2 hzW hz⟩
  have hQconn : IsConnected Q := hSc.union ⟨z₀, hz₀S, hz₀K⟩ hKconn
  have : ConnectedSpace Q := isConnected_iff_connectedSpace.1 hQconn
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 hSc
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQc.isCompact
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  have := hQm.locallyPathConnectedSpace
  have := hSor.1.locallyPathConnectedSpace
  have : PathConnectedSpace Q := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨g, b, htS, hχS, hrS, hbS0⟩ := hSor.exists_type_eulerChar
  obtain ⟨gQ, bQ, htQ, hχQ, hrQ, hbQ0⟩ := hQor.exists_type_eulerChar
  have hu : HasEulerChar Q (surfaceEulerChar g b + 0) :=
    hχS.union_sets hS hKc hD disjoint_sdiff_right hSor.1 hKm
      (fun z hz => hbS.ge (hKR hz))
      (fun z hz => (em ((z : X) ∈ K)).imp_right fun h => ⟨hbS.le hz, h⟩) hKS hχ
  have hu' := hu.unique hχQ
  have hb : b ≠ 0 := fun h => (hbS0.1 h).le (hbS.ge (show ((⟨x₁, hx₁S⟩ : S) : X) ∈ R from hx₁D.1))
  have hbQ : bQ ≠ 0 := fun h =>
    (hbQ0.1 h).le (hbdQ x₁ (Or.inl hx₁S) fun hx => hx (Or.inr hx₁D))
  simp only [surfaceEulerChar] at hu'
  have := htQ.finrank_realFirstCohomology.1
  have := htS.finrank_realFirstCohomology.1
  have hdim : Module.finrank ℝ (RealFirstCohomology Q) =
      Module.finrank ℝ (RealFirstCohomology S) := by
    rw [hrQ, hrS]
    omega
  let j : C(S, Q) := ⟨inclusion subset_union_left, continuous_inclusion _⟩
  have hjsurj : Surjective (RealFirstCohomology.map j) := fun v => by
    obtain ⟨w, hw⟩ := hbij.2 v
    refine ⟨RealFirstCohomology.map (⟨Subtype.val, continuous_subtype_val⟩ : C(Q, X)) w, ?_⟩
    refine Eq.trans ?_ hw
    show (w.comp (singularHomologyMap 1 _)).comp (singularHomologyMap 1 j) =
      w.comp (singularHomologyMap 1 _)
    refine AddMonoidHom.ext fun a => ?_
    show w (singularHomologyMap 1 _ (singularHomologyMap 1 j a)) = w (singularHomologyMap 1 _ a)
    rw [← singularHomologyMap_comp]
    rfl
  -- the component is an annulus
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc.isCompact
  have : ConnectedSpace K := isConnected_iff_connectedSpace.1 hKconn
  have hKor : IsOrientableManifold 2 K :=
    hBor.of_piece hKm (O := K ∩ Sᶜ) inter_subset_left
      (inter_subset_left.trans (subset_union_right.trans hQB)) (by
        rw [preimage_inter, Subtype.coe_preimage_self, univ_inter]
        exact hS.isOpen_compl.preimage continuous_subtype_val) (by
        convert (hW.inter hS.isOpen_compl).preimage (continuous_subtype_val (p := (· ∈ B))) using 1
        ext z
        refine ⟨fun ⟨h, h'⟩ => ⟨?_, h'⟩, fun ⟨h, h'⟩ => ⟨?_, h'⟩⟩
        · rintro (h'' | h'')
          exacts [hKS'.le ⟨h, h''⟩, h''.2 h]
        · exact (hBW.le ⟨z.2, h⟩).1.resolve_left h')
      fun z hz => ⟨z.2, fun h => hKS.ge h hz⟩
  obtain ⟨gK, bK, htK, hχK, -, hbK0⟩ := hKor.exists_type_eulerChar
  have hbK : bK ≠ 0 := fun h => (hbK0.1 h).le (hKS.ge (show ((⟨z₀, hz₀K⟩ : K) : X) ∈ S from hz₀S))
  have hK2 : gK = 0 ∧ bK = 2 := by
    have := hχ.unique hχK
    simp only [surfaceEulerChar] at this
    omega
  obtain ⟨rfl, rfl⟩ := hK2
  obtain ⟨Φ⟩ := htK.nonempty_homeomorph_annulus
  have hΦb : ∀ p, (Φ p : X) ∈ S ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 := fun p => by
    rw [← Annulus.mem_boundary_iff,
      ← mem_manifoldBoundary_iff_of_isOpenEmbedding Φ.isOpenEmbedding p, hKS]
    rfl
  -- the map to the circle winding across the component
  classical
  let f₀ : X → Circle := fun z =>
    if h : z ∈ K then Circle.exp (2 * π * ((Φ.symm ⟨z, h⟩).2 : ℝ)) else 1
  have hf₀K : ∀ p, f₀ (Φ p) = Circle.exp (2 * π * (p.2 : ℝ)) := fun p => by
    simp only [f₀, dif_pos (Φ p).2, Subtype.coe_eta, Φ.symm_apply_apply]
  have hf₀S : ∀ z ∈ S, f₀ z = 1 := fun z hz => by
    by_cases h : z ∈ K
    · obtain ⟨p, hp⟩ := Φ.surjective ⟨z, h⟩
      have hp' : (Φ p : X) = z := congrArg Subtype.val hp
      rw [← hp', hf₀K]
      rcases (hΦb p).1 (hp'.symm ▸ hz) with h0 | h0 <;> simp [h0]
    · exact dif_neg h
  have hf₀c : ContinuousOn f₀ Q := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS hKc
    · exact continuousOn_const.congr hf₀S
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (show Continuous fun z : K => Circle.exp (2 * π * ((Φ.symm z).2 : ℝ)) by fun_prop).congr
        fun z => by simp [f₀, Set.domRestrict, z.2]
  refine RealFirstCohomology.not_injective_map_of_circleMap j
    ⟨fun z => f₀ z, continuousOn_iff_continuous_domRestrict.1 hf₀c⟩ (fun z => hf₀S z z.2)
    (fun ⟨θ, hθ⟩ => ?_) ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hjsurj)
  have hS0 : ∀ z z' : S, θ (j z) = θ (j z') := fun z z' =>
    congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq (θ.continuous.comp j.continuous)
      (continuous_const (y := θ (j z'))) (funext fun w => by
        show Circle.exp (θ (j w)) = Circle.exp (θ (j z'))
        rw [hθ, hθ]
        exact (hf₀S w w.2).trans (hf₀S z' z'.2).symm) z' rfl) z
  let L : I → ℝ := fun t => θ ⟨Φ (1, t), Or.inr (Φ (1, t)).2⟩
  have hL : Continuous L := θ.continuous.comp
    ((continuous_subtype_val.comp (Φ.continuous.comp (by fun_prop))).subtype_mk _)
  have hLeq : L = fun t : I => L 0 + 2 * π * (t : ℝ) :=
    Circle.isCoveringMap_exp.eq_of_comp_eq hL (by fun_prop) (funext fun t => by
      show Circle.exp (L t) = Circle.exp (L 0 + 2 * π * (t : ℝ))
      rw [Circle.exp_add, hθ, hθ]
      show f₀ (Φ (1, t)) = f₀ (Φ (1, 0)) * _
      rw [hf₀K, hf₀K]
      simp) 0 (by simp)
  have h01 : L 0 = L 1 :=
    hS0 ⟨Φ (1, 0), (hΦb _).2 (Or.inl rfl)⟩ ⟨Φ (1, 1), (hΦb _).2 (Or.inr rfl)⟩
  have h1 : L 1 = L 0 + 2 * π * 1 := by simpa using congrFun hLeq 1
  nlinarith [Real.pi_pos]

/-- An end in the boundary surface is orientable. -/
theorem isOrientableManifold_end {S S' R B : Set X} (hB : B = S ∪ R ∪ S') (hS' : IsClosed S')
    (hR : IsClosed R) (hdisj : Disjoint S S') (hBor : IsOrientableManifold 2 B)
    (hSm : IsTopologicalManifoldWithBoundary 2 S)
    (hbS : manifoldBoundary 2 S = Subtype.val ⁻¹' R) : IsOrientableManifold 2 S := by
  refine hBor.of_piece hSm (O := S ∩ Rᶜ) inter_subset_left
    (inter_subset_left.trans (hB ▸ subset_union_left.trans subset_union_left)) ?_ ?_
    fun z hz => ⟨z.2, fun h => hbS.ge h hz⟩
  · rw [preimage_inter, Subtype.coe_preimage_self, univ_inter]
    exact hR.isOpen_compl.preimage continuous_subtype_val
  · convert (hR.union hS').isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ B))) using 1
    ext z
    refine ⟨fun ⟨h, h'⟩ => ?_, fun h => ?_⟩
    · rintro (h'' | h'')
      exacts [h' h'', disjoint_left.1 hdisj h h'']
    · have hz : (z : X) ∈ S ∪ R ∪ S' := hB.le z.2
      rcases hz with (hz | hz) | hz
      exacts [⟨hz, fun hr => h (Or.inl hr)⟩, absurd (Or.inl hz) h, absurd (Or.inr hz) h]

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

/-- **The rest of the boundary between two ends.**  For a compact connected orientable 3-manifold
whose boundary is two disjoint ends, bijective on fundamental groups, and a surface without
components of positive Euler characteristic, each component of this surface has Euler
characteristic zero and meets both ends. -/
theorem hasEulerChar_zero_and_meets_of_ends (hor : IsOrientableManifold 3 X) {S₀ S₁ R : Set X}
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
    (hχR : ∀ y ∈ R, ∀ χ : ℤ, HasEulerChar (connectedComponentIn R y) χ → χ ≤ 0) :
    ∀ y ∈ R, HasEulerChar (connectedComponentIn R y) 0 ∧
      (connectedComponentIn R y ∩ S₀).Nonempty ∧ (connectedComponentIn R y ∩ S₁).Nonempty := by
  classical
  obtain ⟨hBor, hBb⟩ := hor.manifoldBoundary_two
  obtain ⟨hfinB, hlives⟩ := finrank_realFirstCohomology_boundary_le hor
  have := hor.1.secondCountable
  set B := manifoldBoundary 3 X with hBdef
  have hB10 : B = S₁ ∪ R ∪ S₀ := hbd.trans (by ext; simp only [mem_union]; tauto)
  have hor₀ := isOrientableManifold_end hbd h₁ hR h01 hBor hS₀ hbS₀
  have hor₁ := isOrientableManifold_end hB10 h₀ hR h01.symm hBor hS₁ hbS₁
  have hBcl : IsClosed B := isClosed_manifoldBoundary
  have : CompactSpace B := isCompact_iff_compactSpace.1 hBcl.isCompact
  have := hor.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : ConnectedSpace S₀ := isConnected_iff_connectedSpace.1 hc₀
  have : ConnectedSpace S₁ := isConnected_iff_connectedSpace.1 hc₁
  have : CompactSpace S₀ := isCompact_iff_compactSpace.1 h₀.isCompact
  have : CompactSpace S₁ := isCompact_iff_compactSpace.1 h₁.isCompact
  have := hS₀.locallyPathConnectedSpace
  have := hS₁.locallyPathConnectedSpace
  have : PathConnectedSpace S₀ := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace S₁ := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨g₀, b₀, -, hχ₀, hr₀, hb₀⟩ := hor₀.exists_type_eulerChar
  obtain ⟨g₁, b₁, -, hχ₁, hr₁, hb₁⟩ := hor₁.exists_type_eulerChar
  obtain ⟨x₀, hx₀⟩ := hc₀.nonempty
  obtain ⟨x₁, hx₁⟩ := hc₁.nonempty
  have hbij₀ := RealFirstCohomology.bijective_map_of_bijective _ _ (hπ₀ ⟨x₀, hx₀⟩)
  have hbij₁ := RealFirstCohomology.bijective_map_of_bijective _ _ (hπ₁ ⟨x₁, hx₁⟩)
  have he₀ := (LinearEquiv.ofBijective _ hbij₀).finrank_eq
  have he₁ := (LinearEquiv.ofBijective _ hbij₁).finrank_eq
  rw [hr₀] at he₀
  rw [hr₁] at he₁
  -- the two ends together, and the side
  set A := S₀ ∪ S₁
  have hA0 : IsOpen (Subtype.val ⁻¹' S₀ : Set A) := by
    convert (h₁.preimage (continuous_subtype_val (p := (· ∈ A)))).isOpen_compl using 1
    ext z
    exact ⟨fun h => disjoint_left.1 h01 h, fun h => z.2.resolve_right h⟩
  have hA1 : IsOpen (Subtype.val ⁻¹' S₁ : Set A) := by
    convert (h₀.preimage (continuous_subtype_val (p := (· ∈ A)))).isOpen_compl using 1
    ext z
    exact ⟨fun h h' => disjoint_left.1 h01 h' h, fun h => z.2.resolve_left h⟩
  have hS0o : IsOpen (Subtype.val ⁻¹' S₀ : Set S₀) := by
    rw [Subtype.coe_preimage_self]; exact isOpen_univ
  have hS1o : IsOpen (Subtype.val ⁻¹' S₁ : Set S₁) := by
    rw [Subtype.coe_preimage_self]; exact isOpen_univ
  have hAm : IsTopologicalManifoldWithBoundary 2 A :=
    IsTopologicalManifoldWithBoundary.of_pieces fun z hz => hz.elim
      (fun h => ⟨S₀, S₀, h, subset_union_left, subset_rfl, hA0, hS0o, hS₀⟩)
      fun h => ⟨S₁, S₁, h, subset_union_right, subset_rfl, hA1, hS1o, hS₁⟩
  have hbA : manifoldBoundary 2 A = Subtype.val ⁻¹' R := by
    ext ⟨z, hz⟩
    rcases hz with h | h
    · rw [mem_manifoldBoundary_iff_of_pieces (O := S₀) subset_union_left subset_rfl hA0 hS0o h,
        hbS₀]
      rfl
    · rw [mem_manifoldBoundary_iff_of_pieces (O := S₁) subset_union_right subset_rfl hA1 hS1o h,
        hbS₁]
      rfl
  have hχA : HasEulerChar A (surfaceEulerChar g₀ b₀ + surfaceEulerChar g₁ b₁) :=
    HasEulerChar.of_disjoint hA0 hA1 (by rw [← preimage_union]; exact eq_univ_of_forall fun z => z.2)
      (h01.preimage _) (hχ₀.of_homeomorph (subsetHomeomorph subset_union_left))
      (hχ₁.of_homeomorph (subsetHomeomorph subset_union_right))
  have hRo : IsOpen (Subtype.val ⁻¹' (R ∩ Aᶜ) : Set B) := by
    convert (h₀.union h₁).isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ B))) using 1
    ext z
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases hbd.le z.2 with (h' | h') | h'
    exacts [absurd (Or.inl h') h, h', absurd (Or.inr h') h]
  have hRor : IsOrientableManifold 2 R :=
    hBor.of_piece hRm (O := R ∩ Aᶜ) inter_subset_left
      (inter_subset_left.trans (hbd ▸ subset_union_right.trans subset_union_left)) (by
        rw [preimage_inter, Subtype.coe_preimage_self, univ_inter]
        exact (h₀.union h₁).isOpen_compl.preimage continuous_subtype_val)
      hRo fun z hz => ⟨z.2, fun h => hbR.ge h hz⟩
  have hex : ∀ y : R, ∃ χ : ℤ, HasEulerChar (connectedComponentIn R y) χ := fun y => by
    obtain ⟨hKc, hKo, hKm, -⟩ := component_facts hR hRm y.2
    have hKor : IsOrientableManifold 2 (connectedComponentIn R (y : X)) :=
      hRor.of_piece hKm subset_rfl (connectedComponentIn_subset R y)
        (by rw [Subtype.coe_preimage_self]; exact isOpen_univ) hKo fun z _ => z.2
    have : CompactSpace (connectedComponentIn R (y : X)) :=
      isCompact_iff_compactSpace.1 hKc.isCompact
    have : ConnectedSpace (connectedComponentIn R (y : X)) :=
      isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 y.2)
    obtain ⟨g, b, -, h, -⟩ := hKor.exists_type_eulerChar
    exact ⟨_, h⟩
  let w : Set R → ℤ := fun C =>
    if h : ∃ χ : ℤ, HasEulerChar C χ then h.choose else 0
  have hw : ∀ y : R, HasEulerChar (connectedComponent y) (w (connectedComponent y)) ∧
      ∀ χ, HasEulerChar (connectedComponentIn R y) χ → χ = w (connectedComponent y) := fun y => by
    let e : connectedComponent y ≃ₜ connectedComponentIn R y :=
      (IsEmbedding.subtypeVal.homeomorphImage _).trans
        (Homeomorph.setCongr (connectedComponentIn_eq_image y.2).symm)
    obtain ⟨χ, hχ⟩ := hex y
    have h : ∃ χ : ℤ, HasEulerChar (connectedComponent y) χ := ⟨χ, hχ.of_homeomorph e.symm⟩
    have hc : HasEulerChar (connectedComponent y) (w (connectedComponent y)) := by
      simp only [w, dif_pos h]
      exact h.choose_spec
    exact ⟨hc, fun χ' hχ' => (hχ'.of_homeomorph e.symm).unique hc⟩
  have : CompactSpace R := isCompact_iff_compactSpace.1 hR.isCompact
  have := hRm.locallyPathConnectedSpace
  have := hRm.finite_connectedComponents
  have hfin : (range (connectedComponent : R → Set R)).Finite :=
    (finite_range fun c : ConnectedComponents R => ConnectedComponents.mk ⁻¹' {c}).subset <|
      range_subset_iff.2 fun y => ⟨_, connectedComponents_preimage_singleton⟩
  have hw0 : ∀ C ∈ hfin.toFinset, w C ≤ 0 := fun C hC => by
    obtain ⟨y, rfl⟩ := hfin.mem_toFinset.1 hC
    obtain ⟨χ, hχ⟩ := hex y
    exact (hw y).2 χ hχ ▸ hχR y y.2 χ hχ
  have hχR' := hasEulerChar_of_components hfin w fun y => (hw y).1
  have hχB := (hχA.union_sets (h₀.union h₁) hR isClosed_empty (disjoint_empty _) hAm hRm
    (hbA.ge) (by rw [union_empty, hbA]) hbR hχR').of_homeomorph
    (Homeomorph.setCongr (show A ∪ R = B by
      rw [hbd]; ext; simp only [A, mem_union]; tauto))
  have hcount := hBor.two_mul_card_sub_le_finrank hBb hχB
  have hsum := Finset.sum_nonpos hw0
  -- components of the boundary surface
  have := hBor.1.locallyPathConnectedSpace
  have := hBor.1.finite_connectedComponents
  let _ := Fintype.ofFinite (ConnectedComponents B)
  rw [Nat.card_eq_fintype_card] at hcount
  have hsep : ∀ (S : Set X), IsClosed S → IsOpen (Subtype.val ⁻¹' S : Set B) →
      ∀ a b : B, (a : X) ∈ S → (b : X) ∉ S →
        ConnectedComponents.mk a ≠ ConnectedComponents.mk b := fun S hS hSo a b ha hb h =>
    hb ((IsClopen.connectedComponent_subset ⟨hS.preimage continuous_subtype_val, hSo⟩ ha)
      (ConnectedComponents.coe_eq_coe'.1 h.symm))
  have hopen : ∀ {S S' : Set X}, B = S ∪ R ∪ S' → IsClosed S' → Disjoint S S' →
      (∀ z ∈ S, z ∉ R) → IsOpen (Subtype.val ⁻¹' S : Set B) := fun {S S'} h hS' hd hSR => by
    convert (hR.union hS').isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ B))) using 1
    ext z
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · rintro (h' | h')
      exacts [hSR _ hz h', disjoint_left.1 hd hz h']
    · rcases h.le z.2 with (h' | h') | h'
      exacts [h', absurd (Or.inl h') hz, absurd (Or.inr h') hz]
  let a₀ : B := ⟨x₀, hbd ▸ Or.inl (Or.inl hx₀)⟩
  let a₁ : B := ⟨x₁, hbd ▸ Or.inr hx₁⟩
  have hk1 : 1 ≤ Fintype.card (ConnectedComponents B) :=
    Fintype.card_pos_iff.2 ⟨ConnectedComponents.mk a₀⟩
  have hSR₀ : b₀ = 0 → ∀ z ∈ S₀, z ∉ R := fun h z hz hzR =>
    (hb₀.1 h).le (hbS₀.ge (show ((⟨z, hz⟩ : S₀) : X) ∈ R from hzR))
  have hSR₁ : b₁ = 0 → ∀ z ∈ S₁, z ∉ R := fun h z hz hzR =>
    (hb₁.1 h).le (hbS₁.ge (show ((⟨z, hz⟩ : S₁) : X) ∈ R from hzR))
  have hk2 : b₀ = 0 ∨ b₁ = 0 → 2 ≤ Fintype.card (ConnectedComponents B) := by
    rintro (h | h)
    · exact Fintype.one_lt_card_iff.2 ⟨_, _, hsep S₀ h₀ (hopen hbd h₁ h01 (hSR₀ h)) a₀ a₁ hx₀
        (disjoint_right.1 h01 hx₁)⟩
    · exact Fintype.one_lt_card_iff.2 ⟨_, _, hsep S₁ h₁ (hopen hB10 h₀ h01.symm (hSR₁ h)) a₁ a₀ hx₁
        (disjoint_left.1 h01 hx₀)⟩
  intro y hy
  have hk3 : b₀ = 0 → b₁ = 0 → 3 ≤ Fintype.card (ConnectedComponents B) := fun h h' => by
    have hy₀ : y ∉ S₀ := fun h'' => hSR₀ h y h'' hy
    have hy₁ : y ∉ S₁ := fun h'' => hSR₁ h' y h'' hy
    let c : B := ⟨y, hbd ▸ Or.inl (Or.inr hy)⟩
    exact Fintype.two_lt_card_iff.2 ⟨_, _, _,
      hsep S₀ h₀ (hopen hbd h₁ h01 (hSR₀ h)) a₀ a₁ hx₀ (disjoint_right.1 h01 hx₁),
      hsep S₀ h₀ (hopen hbd h₁ h01 (hSR₀ h)) a₀ c hx₀ hy₀,
      hsep S₁ h₁ (hopen hB10 h₀ h01.symm (hSR₁ h')) a₁ c hx₁ hy₁⟩
  simp only [surfaceEulerChar] at hcount
  have hkey : Fintype.card (ConnectedComponents B) = 1 ∧
      (∑ C ∈ hfin.toFinset, w C) = 0 := by
    by_cases hz₀ : b₀ = 0 <;> by_cases hz₁ : b₁ = 0
    · have := hk3 hz₀ hz₁; omega
    · have := hk2 (Or.inl hz₀); omega
    · have := hk2 (Or.inr hz₁); omega
    · omega
  have : PreconnectedSpace B := ⟨by
    rw [← (Set.eq_univ_of_forall fun z => ?_ : connectedComponent a₀ = univ)]
    · exact isPreconnected_connectedComponent
    · exact ConnectedComponents.coe_eq_coe'.1
        ((Fintype.card_le_one_iff.1 hkey.1.le) (ConnectedComponents.mk z) _)⟩
  have hK : HasEulerChar (connectedComponentIn R y) 0 := by
    obtain ⟨χ, hχ⟩ := hex ⟨y, hy⟩
    have h1 := (hw ⟨y, hy⟩).2 χ hχ
    rw [(Finset.sum_eq_zero_iff_of_nonpos hw0).1 hkey.2 _
      (hfin.mem_toFinset.2 ⟨⟨y, hy⟩, rfl⟩)] at h1
    exact h1 ▸ hχ
  refine ⟨hK, ?_, ?_⟩
  · exact meets_of_ends hB10 h₁ h₀ hR h01.symm hBor hor₁ hRm hbS₁ (by rw [hbR, union_comm]) hc₁
      hc₀.nonempty hbij₁ hy hK
  · exact meets_of_ends hbd h₀ h₁ hR h01 hBor hor₀ hRm hbS₀ hbR hc₀ hc₁.nonempty hbij₀ hy hK

end Canon
