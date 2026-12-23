import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SphereClassification
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Mathlib.Topology.Homotopy.Lifting

/-!
# A connected part of a surface without essential loops is a disc

In a closed surface that is no sphere let a compact connected surface with boundary have a
connected complement, and let each loop of it be null-homotopic in the closed surface. A boundary
circle bounds a disc. Were the disc on the side of the complement, every map of the closed surface
to a base of a covering would lift, so the surface would be a sphere. So the disc is the part.

## Main results

* `Canon.nonempty_homeomorph_closedBall_of_loops_nullhomotopic`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- Maps to the base of a covering lift from a space that is the union of a disc and of a path
connected closed set whose loops are null in the whole, meeting in a connected set. -/
private theorem exists_lift_of_union {Q : Set X} {G : ℂ → X} (hG : IsDiscMap G) [T2Space X]
    (hQc : IsClosed Q) [PathConnectedSpace Q] [LocallyPathConnectedSpace Q]
    (hu : G '' closedBall 0 1 ∪ Q = univ) (hi : G '' closedBall 0 1 ∩ Q = G '' sphere 0 1)
    (hnull : ∀ γ : C(Circle, Q),
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(Q, X)).comp γ).Nullhomotopic)
    {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {p : E → B} (hp : IsCoveringMap p)
    (hsurj : Surjective p) (g : C(X, B)) : ∃ F : C(X, E), ∀ x, p (F x) = g x := by
  classical
  set K := G '' closedBall 0 1
  have hK : IsClosed K := hG.isCompact_image.isClosed
  have hB : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have ha : G 1 ∈ Q := (hi.ge (mem_image_of_mem G h1)).2
  obtain ⟨e₀, he₀⟩ := hsurj (g (G 1))
  let u : C(closedBall (0 : ℂ) 1, X) :=
    ⟨fun z => G z, hG.continuousOn.domRestrict⟩
  obtain ⟨A, ⟨hA0, hA⟩, -⟩ := hp.existsUnique_continuousMap_lifts (g.comp u)
    ⟨1, sphere_subset_closedBall h1⟩ e₀ he₀
  let ι : C(Q, X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨C, ⟨hC0, hC⟩, -⟩ := hp.existsUnique_continuousMap_lifts_of_range_le
    (f := g.comp ι) (a₀ := ⟨G 1, ha⟩) he₀ (by
      rintro _ ⟨q, rfl⟩
      induction q using Path.Homotopic.Quotient.ind with | mk l => ?_
      have hl : (l.map (g.comp ι).continuous).Homotopic (Path.refl _) := by
        refine homotopic_refl_of_nullhomotopic_circleCurve ?_
        have h : (g.comp ι).comp l.circleCurve = (l.map (g.comp ι).continuous).circleCurve :=
          ContinuousMap.ext fun z => by
            obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
            simp [Path.circleCurve_exp]
        rw [← h]
        exact (hnull l.circleCurve).comp_right g
      rw [show FundamentalGroup.map (g.comp ι) ⟨G 1, ha⟩ (Path.Homotopic.Quotient.mk l) = 1 from
        Path.Homotopic.Quotient.eq.2 hl]
      exact one_mem _)
  -- the lift along the disc read in the disc
  let r : X → closedBall (0 : ℂ) 1 := fun x => if h : invFunOn G (closedBall 0 1) x ∈
    closedBall (0 : ℂ) 1 then ⟨_, h⟩ else ⟨0, mem_closedBall_self zero_le_one⟩
  have hr : ∀ z : closedBall (0 : ℂ) 1, r (G z) = z := fun z => by
    have h := hG.injOn.leftInvOn_invFunOn z.2
    exact (dif_pos (h.symm ▸ z.2)).trans (Subtype.ext h)
  have hrc : ContinuousOn r K := by
    refine continuousOn_iff_continuous_domRestrict.2 (Continuous.congr
      (((continuousOn_invFunOn (isCompact_closedBall _ _) hG.continuousOn hG.injOn
        ).domRestrict).subtype_mk fun x => invFunOn_mem x.2) fun x => ?_)
    exact (dif_pos (invFunOn_mem x.2)).symm
  -- on the common circle the two lifts agree
  have hsame : ∀ z (hz : z ∈ sphere (0 : ℂ) 1), ∀ h : G z ∈ Q,
      A ⟨z, sphere_subset_closedBall hz⟩ = C ⟨G z, h⟩ := by
    intro z hz h
    have : PreconnectedSpace (sphere (0 : ℂ) 1) := Subtype.preconnectedSpace
      (isPathConnected_sphere (by simp) (0 : ℂ) zero_le_one).isConnected.isPreconnected
    have hQ : ∀ w : sphere (0 : ℂ) 1, G w ∈ Q := fun w => (hi.ge (mem_image_of_mem G w.2)).2
    have := hp.eq_of_comp_eq (A := sphere (0 : ℂ) 1)
      (g₁ := fun w => A ⟨w, sphere_subset_closedBall w.2⟩) (g₂ := fun w => C ⟨G w, hQ w⟩)
      (A.continuous.comp (continuous_subtype_val.subtype_mk _))
      (C.continuous.comp ((hG.continuousOn.comp_continuous continuous_subtype_val
        fun w => sphere_subset_closedBall w.2).subtype_mk _))
      (funext fun w => (congrFun hA _).trans (congrFun hC ⟨G w, hQ w⟩).symm) ⟨1, h1⟩
      (hA0.trans hC0.symm)
    exact congrFun this ⟨z, hz⟩
  let F : X → E := fun x => if h : x ∈ Q then C ⟨x, h⟩ else A (r x)
  have hFK : EqOn F (fun x => A (r x)) K := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases h : G z ∈ Q
    · obtain ⟨w, hw, hwz⟩ := hi.le ⟨mem_image_of_mem G hz, h⟩
      obtain rfl : w = z := hG.injOn (sphere_subset_closedBall hw) hz hwz
      simp only [F, dif_pos h, hr ⟨w, hz⟩]
      exact (hsame w hw h).symm
    · exact dif_neg h
  have hFc : Continuous F := by
    rw [← continuousOn_univ, ← hu]
    refine ContinuousOn.union_of_isClosed ((A.continuous.comp_continuousOn hrc).congr hFK) ?_ hK hQc
    exact continuousOn_iff_continuous_domRestrict.2
      (C.continuous.congr fun x => show C x = F x by simp [F, x.2])
  refine ⟨⟨F, hFc⟩, fun x => ?_⟩
  rcases (hu.ge (mem_univ x)) with hx | hx
  · obtain ⟨z, hz, rfl⟩ := hx
    show p (F (G z)) = _
    rw [show F (G z) = A (r (G z)) from hFK (mem_image_of_mem G hz),
      show r (G z) = ⟨z, hz⟩ from hr ⟨z, hz⟩]
    exact congrFun hA ⟨z, hz⟩
  · show p (F x) = _
    rw [show F x = C ⟨x, hx⟩ from dif_pos hx]
    exact congrFun hC ⟨x, hx⟩

/-- In a closed surface that is no sphere a connected surface with boundary, with connected
complement and with all loops null-homotopic in the closed surface, is a disc. -/
theorem nonempty_homeomorph_closedBall_of_loops_nullhomotopic [T2Space X] [CompactSpace X]
    [ConnectedSpace X] (hX : manifoldInterior 2 X = univ)
    (hns : IsEmpty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) {Q : Set X}
    (hQc : IsClosed Q) (hQ : IsTopologicalManifoldWithBoundary 2 Q) (hQconn : IsConnected Q)
    (hb : (manifoldBoundary 2 Q).Nonempty) (hcompl : IsPreconnected Qᶜ)
    (hnull : ∀ γ : C(Circle, Q),
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(Q, X)).comp γ).Nullhomotopic) :
    Nonempty (Q ≃ₜ closedBall (0 : ℂ) 1) := by
  have hP := hasPlaneCharts_of_manifoldInterior_eq_univ hX
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQc.isCompact
  have : ConnectedSpace Q := isConnected_iff_connectedSpace.1 hQconn
  have := hQ.locallyPathConnectedSpace
  have : PathConnectedSpace Q := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x, hx⟩ := hb
  obtain ⟨-, ⟨ψ⟩⟩ := hQ.boundary_circles.2 ⟨x, hx⟩
  -- a boundary circle bounds a disc in the closed surface
  let c : C(Circle, Q) := ⟨fun z => (ψ.symm z).1.1, by fun_prop⟩
  let c' : C(Circle, X) := ⟨fun z => c z, by fun_prop⟩
  obtain ⟨L, hL⟩ : ∃ L : ℂ → X, ContinuousOn L (closedBall 0 1) ∧ ∀ z : Circle, L z = c z := by
    obtain ⟨y, ⟨H⟩⟩ := hnull c
    let cu : C(Circle, (univ : Set X)) := ⟨fun z => ⟨c z, mem_univ _⟩, by fun_prop⟩
    have hcu : cu.Nullhomotopic := ⟨⟨y, mem_univ _⟩, ⟨{
      toFun := fun q => ⟨H q, mem_univ _⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Subtype.ext (H.apply_zero z)
      map_one_left := fun z => Subtype.ext (H.apply_one z) }⟩⟩
    obtain ⟨f, hf, -, he⟩ := Chartwise.exists_disc_of_nullhomotopic cu hcu
    exact ⟨f, hf, he⟩
  have hci : Injective c := fun a b h => ψ.symm.injective (Subtype.ext (Subtype.ext h))
  have hLs : ∀ z (hz : z ∈ sphere (0 : ℂ) 1),
      L z = c ⟨z, mem_sphere_zero_iff_norm.2 (by simpa using hz)⟩ := fun z hz => hL.2 ⟨z, _⟩
  obtain ⟨G, hG, hrim⟩ := exists_isDiscMap_of_injOn_sphere hP hL.1 (fun a ha b hb h => by
    rw [hLs a ha, hLs b hb] at h
    exact congrArg Subtype.val (hci (Subtype.ext h)))
  set K := G '' closedBall 0 1
  set B := G '' ball 0 1
  have hrimQ : ∀ z ∈ sphere (0 : ℂ) 1, ∃ w : Q, w ∈ manifoldBoundary 2 Q ∧ (w : X) = G z :=
    fun z hz => by
      obtain ⟨a, ha, hza⟩ := hrim.le (mem_image_of_mem G hz)
      exact ⟨_, (ψ.symm _).1.2, (hLs a ha).symm.trans hza⟩
  have hKB : K = B ∪ G '' sphere 0 1 := by rw [← image_union, ball_union_sphere]
  have hrimK : ∀ y ∈ G '' sphere 0 1, y ∈ Q := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, -, hw⟩ := hrimQ z hz
    exact hw ▸ w.2
  have hBo : IsOpen B := hG.isOpen_image_ball hP
  have hKc : IsClosed K := hG.isCompact_image.isClosed
  have hBne : B.Nonempty := (nonempty_ball.2 one_pos).image G
  set I : Set X := Subtype.val '' manifoldInterior 2 Q
  have hIcl : Q ⊆ closure I := fun y hy => by
    exact image_closure_subset_closure_image continuous_subtype_val
      ⟨⟨y, hy⟩, hQ.dense_manifoldInterior _, rfl⟩
  have hIcov : I ⊆ B ∪ Kᶜ := by
    rintro _ ⟨w, hw, rfl⟩
    by_contra h
    rw [mem_union, mem_compl_iff, not_or, not_not, hKB] at h
    obtain ⟨z, hz, hzw⟩ := h.2.resolve_left h.1
    obtain ⟨v, hv, hvz⟩ := hrimQ z hz
    obtain rfl : v = w := Subtype.ext (hvz.trans hzw)
    exact hv hw
  have hcompl' : Qᶜ ⊆ B ∪ Kᶜ := fun y hy => by
    by_cases hyK : y ∈ K
    · rw [hKB] at hyK
      exact .inl (hyK.resolve_right fun h => hy (hrimK y h))
    · exact .inr hyK
  have hdis : Disjoint B Kᶜ := disjoint_left.2 fun y hy h => h (hKB ▸ .inl hy)
  have hsplit : ∀ S : Set X, IsPreconnected S → S ⊆ B ∪ Kᶜ → S ⊆ B ∨ S ⊆ Kᶜ := fun S hS hSsub =>
    isPreconnected_iff_subset_of_disjoint.1 hS B Kᶜ hBo hKc.isOpen_compl hSsub
      (by rw [hdis.inter_eq, inter_empty])
  have hmeet : B ⊆ Q → (B ∩ I).Nonempty := fun h => by
    obtain ⟨y, hy⟩ := hBne
    exact mem_closure_iff.1 (hIcl (h hy)) B hBo hy
  rcases hsplit I (hQ.isPreconnected_manifoldInterior.image _
      continuous_subtype_val.continuousOn) hIcov with hI | hI
  · have hQK : Q ⊆ K := fun y hy => closure_minimal (hI.trans (hKB ▸ subset_union_left)) hKc
      (hIcl hy)
    have hBQ : B ⊆ Q := by
      rcases hsplit _ hcompl hcompl' with h | h
      · -- the disc would be the whole surface
        have hall : K = univ := eq_univ_of_forall fun y => (em (y ∈ Q)).elim (fun hy => hQK hy)
          fun hy => hKB ▸ .inl (h hy)
        refine absurd ?_ (hG.notMem_interior hP (z := 1) norm_one)
        rw [show G '' closedBall 0 1 = univ from hall, interior_univ]
        exact mem_univ _
      · exact fun y hy => by_contra fun hn => h hn (hKB ▸ .inl hy)
    have heq : K = Q := Subset.antisymm (hKB ▸ union_subset hBQ hrimK) hQK
    have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
    exact ⟨(Homeomorph.setCongr heq.symm).trans (Continuous.homeoOfEquivCompactToT2
      (f := hG.injOn.bijOn_image.equiv G)
      (hG.continuousOn.domRestrict.subtype_mk _)).symm⟩
  · have hBdisQ : ∀ y ∈ B, y ∉ Q := fun y hy hyQ => by
      obtain ⟨w, hwB, hwI⟩ := mem_closure_iff.1 (hIcl hyQ) B hBo hy
      exact hI hwI (hKB ▸ .inl hwB)
    have hcB : Qᶜ ⊆ B := (hsplit _ hcompl hcompl').resolve_right fun h => by
      obtain ⟨y, hy⟩ := hBne
      exact h (hBdisQ y hy) (hKB ▸ .inl hy)
    have hu : K ∪ Q = univ := eq_univ_of_forall fun y => (em (y ∈ Q)).elim .inr
      fun hy => .inl (hKB ▸ .inl (hcB hy))
    have hi : K ∩ Q = G '' sphere 0 1 := Subset.antisymm
      (fun y hy => (hKB ▸ hy.1 : y ∈ B ∪ _).resolve_left fun h => hBdisQ y h hy.2)
      fun y hy => ⟨hKB ▸ .inr hy, hrimK y hy⟩
    refine (hns.false (nonempty_homeomorph_sphere_of_hasLiftableMaps hX ⟨fun g _ => ?_,
      fun g _ => ?_⟩).some).elim
    · exact exists_lift_of_union hG hQc hu hi hnull Circle.isCoveringMap_exp
        Circle.exp_surjective g
    · exact exists_lift_of_union hG hQc hu hi hnull RealProjectivePlane.isCoveringMap_mk
        RealProjectivePlane.surjective_mk g

end Canon

end
