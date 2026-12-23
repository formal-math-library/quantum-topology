/-
All Whitney moves from flat discs.
-/
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Clifford
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.FlatGlue
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Pairs
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Removal
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Thickening
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Transfer
import Canon.Manifold.SelfIntersection
import Canon.Manifold.Orientation.Euclidean
import Canon.TopManifold.FlatDisc

/-!
# Removing the crossings of dual families

Two families of sphere tubes with the intersection matrix the identity, crossed near their common
points and with simply connected complement in an open set, can be moved by a homeomorphism with
compact support in that set until each pair of dual cores has one common point and no other
cores meet: the crossings are paired by immersed Whitney discs, Clifford tori at the corners give
dual spheres in the exterior of small balls along the frontiers, so flat discs there with given
boundary tubes, as the disc embedding theorem produces, continue through the balls to Whitney
discs.

## Main results

* `SimplyConnectedFour.exists_homeomorph_whitney_of_flatDiscs`: the homeomorphism, given that
  algebraically dual spheres yield flat discs with the boundary tubes of given thickenings.
-/

open Set Function Filter Topology Metric Manifold AlgebraicTopology SingularHomology
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev P₂ : Type := EuclideanSpace ℝ (Fin 2)

variable {M : ClosedFour} {n : ℕ}

/-- **Whitney moves for dual families**, given the disc embedding theorem in the form `hdisc`,
which keeps the boundary tubes of given thickenings. -/
theorem exists_homeomorph_whitney_of_flatDiscs {O : Set M.carrier}
    (hO : IsOpen O) {F G : Fin n → SphereModel → M.carrier}
    (hF : ∀ i, IsSphereTube M (F i)) (hG : ∀ j, IsSphereTube M (G j))
    (hFd : Pairwise (Disjoint on fun i => sphereCore (F i)))
    (hGd : Pairwise (Disjoint on fun j => sphereCore (G j)))
    (hFO : ∀ i, sphereCore (F i) ⊆ O) (hGO : ∀ j, sphereCore (G j) ⊆ O)
    (hcr : ∀ i j, ∃ s, IsCrossed (F i) (G j) s)
    (hH' : ∀ j, Subsingleton (integralH1 ↥(sphereCore (G j))ᶜ))
    {Q : LinearMap.BilinForm ℤ (H₂ M.carrier)} (hQ : IsHomologyIntersectionForm M.orientation Q)
    {γ : H₂ S2} (hγ : ∀ y, ∃ k : ℤ, y = k • γ)
    (hd : ∀ i j, Q (push₂ (hF i).coreMap γ) (push₂ (hG j).coreMap γ) = if i = j then 1 else 0)
    (hS : IsSimplyConnected (O \ ((⋃ i, sphereCore (F i)) ∪ ⋃ j, sphereCore (G j))))
    (hdisc : ∀ {K : Type} [TopologicalSpace K] [T2Space K] [SecondCountableTopology K]
      [ChartedSpace (EuclideanHalfSpace 4) K] [IsManifold (𝓡∂ 4) ∞ K] [SimplyConnectedSpace K]
      (o : Manifold.Orientation (𝓡∂ 4) K) {m : ℕ} (f : Fin m → P₂ → K)
      (T : Fin m → P₂ × P₂ → K) (g : Fin m → FramedImmersedSphere K),
      (∀ i, IsGenericDiscImmersion (f i)) → (∀ i, IsNormalThickening (f i) (T i)) →
      (Pairwise fun i j => Disjoint (f i '' sphere 0 1) (f j '' sphere 0 1)) →
      (∀ i j, (g j).HasIntersectionNumber o (Orientation.euclidean 2)
        (f i ∘ OpenPartialHomeomorph.univUnitBall) (if i = j then 1 else 0)) →
      (∀ i j, (g j).HasIntersectionNumber o (sphereOrientation 2) (g i).core 0) →
      (∀ i, selfIntersectionNumber (sphereOrientation 2) o (g i).core = 0) →
      ∃ e : Fin m → closedBall (0 : P₂) 1 × P₂ → K,
        (∀ i, TopManifold.IsFlatDiscEmbedding (e i)) ∧
        (Pairwise fun i j => Disjoint (range (e i)) (range (e j))) ∧
        ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ (s : sphere (0 : P₂) 1) (v : P₂),
          e i (⟨s, sphere_subset_closedBall s.2⟩, v) =
            T i ((s : P₂), c • OpenPartialHomeomorph.univUnitBall v)) :
    ∃ (φ : M.carrier ≃ₜ M.carrier) (C : Set M.carrier), IsCompact C ∧ C ⊆ O ∧ EqOn φ id Cᶜ ∧
      (∀ i, ∃ p : S2, F i (p, 0) ∈ sphereCore (G i) ∧ F i (p, 0) ∉ C ∧
        sphereCore (F i) ∩ φ '' sphereCore (G i) = {F i (p, 0)}) ∧
      Pairwise fun i j => Disjoint (sphereCore (F i)) (φ '' sphereCore (G j)) := by
  classical
  set A := ⋃ i, sphereCore (F i)
  set B := ⋃ j, sphereCore (G j)
  set S := O \ (A ∪ B) with hSdef
  have := hS.simplyConnectedSpace
  obtain ⟨κ, _, a, b, Φ, U, N, p, hΦ, hdisj, hsheets, hgood, hp, hleft⟩ :=
    exists_genericModels hF hFd hG hGd hO hFO hGO hSdef hcr
      (signedCount_of_dual hF hG hH' hQ hγ hd)
  have hΦ' := fun k => (hΦ k).toIsFullModel
  have hSo : IsOpen S := hO.sdiff ((isClosed_iUnion_of_finite fun i => (hF i).isClosed_core).union
    (isClosed_iUnion_of_finite fun j => (hG j).isClosed_core))
  obtain ⟨g, C, hC, hCS, hgC, hgf, hgg, hμ⟩ := exists_cliffordSpheres hSo hΦ hdisj hgood
  obtain ⟨δ, ⟨⟨hδ1, -, hK, hchart, hman, o, hval, hpres, hbd, -, hlift⟩, ⟨r, hr⟩⟩, hmiss⟩ :=
    (((eventually_exists_exterior hΦ' hdisj hSo).and
      (eventually_exists_isSmallSize hΦ' hdisj)).and
      (eventually_disjoint_closedWedge hΦ' hC hCS)).exists
  have hbij : ∀ x, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4)
      (Subtype.val : ↥(exterior S Φ δ) → M.carrier) x) := fun x => by
    obtain ⟨P, hP, -⟩ := hpres x
    exact (funext hP : ⇑P = _) ▸ P.bijective
  choose T hTgen hTN hT using fun k => hr.exists_thickenedDisc hΦ hval hbij hbd hlift k
  have hTdisc : ∀ k, ∀ w ∈ ball (0 : P₂) 1,
      (T k (w, 0) : M.carrier) = modelDisc (Φ k) (beyondRadius δ 0 • w) := fun k w hw => by
    rw [hT k (w, 0) (mem_closedBall_zero_iff.1 (ball_subset_closedBall hw)), beyondTube_zero,
      modelDisc, map_smul]
  obtain ⟨g', -, hfg, hgg', hμ'⟩ := exists_spheres_exterior hΦ' hr.pos hδ1 o hval hpres hbd hlift g
    hgC hCS hmiss (fun k w => T k (w, 0)) hTdisc hgf hgg hμ
  set ε := Fintype.equivFin κ
  have hcirc : Pairwise fun i j : Fin (Fintype.card κ) =>
      Disjoint ((fun w => T (ε.symm i) (w, 0)) '' sphere (0 : P₂) 1)
        ((fun w => T (ε.symm j) (w, 0)) '' sphere (0 : P₂) 1) := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    rw [mem_sphere_zero_iff_norm] at hu hv
    have he' := congrArg Subtype.val he
    rw [hT _ (v, 0) hv.le, hT _ (u, 0) hu.le] at he'
    exact hij (ε.symm.injective (hr.eq_of_circle_eq (p := (v, 0)) (q := (u, 0)) hv hu he').1.symm)
  have := hK
  have := (𝓡∂ 4).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) M.carrier
  obtain ⟨e, he, hed, hec⟩ := hdisc o (fun i w => T (ε.symm i) (w, 0)) (fun i => T (ε.symm i))
    (fun i => g' (ε.symm i)) (fun i => hTgen (ε.symm i)) (fun i => hTN (ε.symm i)) hcirc
    (fun i j => by simpa only [ε.symm.injective.eq_iff] using hfg (ε.symm i) (ε.symm j))
    (fun i j => hgg' (ε.symm i) (ε.symm j)) fun i => hμ' (ε.symm i)
  choose c hc hec using hec
  obtain ⟨q, N', hN', hD, hq, hqdisj, hA, hB, hqO, hcorner⟩ :=
    exists_openEmbeddings_of_flatDiscs hΦ' hdisj hr
      (e := fun k p => (e (ε k) p : M.carrier)) (fun k =>
        continuous_subtype_val.comp (he (ε k)).isOpenEmbedding.continuous)
      (fun k => Subtype.val_injective.comp (he (ε k)).isOpenEmbedding.injective)
      (fun k p => (e (ε k) p).2)
      (fun k l hkl => disjoint_left.2 (by
        rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
        exact disjoint_left.1 (hed (ε.injective.ne hkl)) ⟨u, rfl⟩ ⟨v, Subtype.ext hv⟩))
      (c := fun k => c (ε k)) (fun k => hc (ε k))
      (fun k p hp => by
        rw [show p = (⟨(p.1 : P₂), sphere_subset_closedBall (mem_sphere_zero_iff_norm.2 hp)⟩, p.2)
            from rfl, hec (ε k) ⟨_, mem_sphere_zero_iff_norm.2 hp⟩, ε.symm_apply_apply]
        exact hT k _ hp.le)
      sdiff_subset (disjoint_left.2 fun x hx hxA => hx.2 (Or.inl hxA))
      (disjoint_left.2 fun x hx hxB => hx.2 (Or.inr hxB)) hsheets
  refine exists_homeomorph_of_whitneyDiscs hFd hGd hN' hD hq hA hB hqO hqdisj hp ?_
  rwa [iUnion_congr fun k => image_congr (hcorner k)]

end SimplyConnectedFour

end
