import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.ComponentSteps
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.DiscComponent
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.DiscSurface
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.IsotopicCut
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SidePiTwo
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SlabAbsorb
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SurfaceFix

/-!
# Isotopic rigidity along a hierarchy

A homeomorphism of a side that fixes the path classes of the edge keeps the components, and on a
ball it is isotopic to the identity by the Alexander trick. At a cut it is moved back to the
surface, then to the identity on the surface and on the slab, and isotopic rigidity of the core
finishes. So sides with hierarchies are isotopically rigid, given that such homeomorphisms can be
moved back to the surfaces. The covers of the sides are carried along as exhausted by balls, so
that the sides have no second homotopy.

## Main results

* `Canon.Chartwise.IsIsotopicallyRigid.of_side_homeomorph`
* `Canon.Chartwise.IsIsotopicallyRigid.of_hasComponentsWith`
* `Canon.Chartwise.isIsotopicallyRigid_of_chains`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff unitInterval Topology.Homotopy
open Path.Homotopic (Quotient)

namespace Canon.Chartwise

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h k : N → ℝ}

/-- A homeomorphism of compact sides carries isotopic rigidity. -/
theorem IsIsotopicallyRigid.of_side_homeomorph (hk : IsCompactSide k) (hh : IsCompactSide h)
    (hr : IsIsotopicallyRigid k) (Φ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ k x}) :
    IsIsotopicallyRigid h := by
  intro f hf
  have hzero : ∀ y : {x // 0 ≤ k x}, h (Φ.symm y).1 = 0 ↔ k y.1 = 0 := fun y => by
    rw [← hh.apply_eq_zero_iff_of_homeomorph hk Φ, Φ.apply_symm_apply]
  let g : {x // 0 ≤ k x} ≃ₜ {x // 0 ≤ k x} := Φ.symm.trans (f.trans Φ)
  have hg : FixesPathClasses {y : {x // 0 ≤ k x} | k y = 0} (g : C(_, _)) :=
    (FixesPathClasses.comap (j := (Φ.symm : C({x // 0 ≤ k x}, {x // 0 ≤ h x})))
      (A := {x : {x // 0 ≤ h x} | h x = 0}) (g := (g : C(_, _))) Φ.symm.injective
      (fun x y p q he => (quotientHomeomorphEquiv Φ.symm rfl rfl).injective (by
        simpa [quotientHomeomorphEquiv] using he))
      (f := (f : C(_, _))) (fun y => (Φ.symm_apply_apply _).symm) hf).mono
        (fun y hy => (hzero y).2 hy : {y : {x // 0 ≤ k x} | k y = 0} ⊆ _)
  rw [show f = Φ.symm.symm.trans (g.trans Φ.symm) from Homeomorph.ext fun x => by simp [g]]
  refine IsIsotopicToIdRel.mono ?_ ((hr g hg).conj Φ.symm)
  intro x hx
  exact ⟨Φ x, (hh.apply_eq_zero_iff_of_homeomorph hk Φ x).2 hx, Φ.symm_apply_apply x⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A proper compact side is isotopically rigid when the sides that its components are, are. -/
theorem IsIsotopicallyRigid.of_hasComponentsWith [ConnectedSpace N] (hk : IsCompactSide k)
    (hne : {x | 0 ≤ k x} ≠ univ) (hr : HasComponentsWith IsIsotopicallyRigid k) :
    IsIsotopicallyRigid k := by
  classical
  intro f hf
  have : LocallyPathConnectedSpace {x | 0 ≤ k x} := hk.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace {x // 0 ≤ k x} := hk.locallyPathConnectedSpace
  let X := {x // 0 ≤ k x}
  let C : range (connectedComponent : X → Set X) → Set X := fun i => i.1
  have himg : ∀ a : X, connectedComponentIn {x | 0 ≤ k x} a.1 =
      (Subtype.val : X → N) '' connectedComponent a := fun a =>
    connectedComponentIn_eq_image (show a.1 ∈ {x | 0 ≤ k x} from a.2)
  -- each component meets the edge, so is kept
  have hkeep : ∀ a : X, f '' connectedComponent a = connectedComponent a := fun a => by
    obtain ⟨kC, hkC, hkC0, -, hkCe⟩ := hk.exists_component a.2
    obtain ⟨z, hz⟩ := hkC.nonempty_edge ⟨a, hkC0.ge (mem_connectedComponentIn a.2)⟩
      fun hu => hne (univ_subset_iff.1 (hu ▸ hkC0.le.trans (connectedComponentIn_subset _ _)))
    obtain ⟨hzC, hz0⟩ := hkCe.le hz
    rw [himg] at hzC
    obtain ⟨z, hzC, rfl⟩ := hzC
    have hfz : f z = z := hf.apply_eq (x := z) hz0
    refine Subset.antisymm ?_ fun x hx => ?_
    · refine (f.continuous.image_connectedComponent_subset a).trans ?_
      rw [connectedComponent_eq (f.continuous.image_connectedComponent_subset a ⟨z, hzC, rfl⟩),
        hfz, ← connectedComponent_eq hzC]
    · refine ⟨f.symm x, ?_, f.apply_symm_apply x⟩
      rw [connectedComponent_eq hzC] at hx ⊢
      have := f.symm.continuous.image_connectedComponent_subset z (mem_image_of_mem _ hx)
      rwa [show f.symm z = z from f.symm_apply_eq.2 hfz.symm] at this
  have hmem : ∀ i, ∀ x : X, x ∈ C i ↔ f x ∈ C i := by
    rintro ⟨_, a, rfl⟩ x
    refine ⟨fun hx => (hkeep a).le ⟨x, hx, rfl⟩, fun hx => ?_⟩
    obtain ⟨y, hy, he⟩ := (hkeep a).ge hx
    rwa [← f.injective he]
  refine isIsotopicToIdRel_of_clopens C ?_ ?_ (eq_univ_of_forall fun x =>
    mem_iUnion.2 ⟨⟨_, x, rfl⟩, mem_connectedComponent⟩) (fun i => f.subtype (hmem i))
    (fun _ _ => rfl) ?_
  · rintro ⟨_, a, rfl⟩
    exact isOpen_connectedComponent
  · rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ hab
    exact connectedComponent_disjoint fun he => hab (Subtype.ext he)
  rintro ⟨_, a, rfl⟩
  obtain ⟨kC, hkC, hkC0, -, hkCe⟩ := hk.exists_component a.2
  have hsub : ∀ y : {x // 0 ≤ kC x}, 0 ≤ k y.1 := fun y =>
    connectedComponentIn_subset {y | 0 ≤ k y} (a : N) (hkC0.le y.2)
  let j : C({x // 0 ≤ kC x}, X) := ⟨fun y => ⟨y, hsub y⟩, by fun_prop⟩
  have hj : range j = connectedComponent a := by
    ext x
    refine ⟨?_, fun hx => ⟨⟨x.1, hkC0.ge ((himg a).ge ⟨x, hx, rfl⟩)⟩, rfl⟩⟩
    rintro ⟨y, rfl⟩
    obtain ⟨x, hx, he⟩ := (himg a).le (hkC0.le y.2)
    rwa [show j y = x from Subtype.ext he.symm]
  let Φ : {x // 0 ≤ kC x} ≃ₜ connectedComponent a :=
    { toFun := fun y => ⟨j y, hj.le (mem_range_self y)⟩
      invFun := fun x => ⟨x.1.1, hkC0.ge ((himg a).ge ⟨x.1, x.2, rfl⟩)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := j.continuous.subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let fa := f.subtype (hmem ⟨_, a, rfl⟩)
  let g : {x // 0 ≤ kC x} ≃ₜ {x // 0 ≤ kC x} := Φ.trans (fa.trans Φ.symm)
  have hzero : ∀ y : {x // 0 ≤ kC x}, kC y.1 = 0 ↔ k y.1 = 0 := fun y =>
    ⟨fun h0 => (hkCe.le h0).2, fun h0 => hkCe.ge ⟨hkC0.le y.2, h0⟩⟩
  have hg : FixesPathClasses {y : {x // 0 ≤ kC x} | kC y = 0} (g : C(_, _)) := by
    refine (FixesPathClasses.comap (j := j) (A := {x : X | k x = 0}) (g := (g : C(_, _)))
      (fun p q he => Subtype.ext (congrArg Subtype.val he :))
        (fun x y p q he => ?_) (f := (f : C(X, X))) (fun y => ?_) hf).mono
          fun y hy => (hzero y).1 hy
    · induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
      induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
      obtain ⟨F⟩ := Path.Homotopic.Quotient.eq.1 he
      have hF : ∀ z, F z ∈ connectedComponent a := fun z => by
        have h0 : F (0, 0) ∈ connectedComponent a := by
          rw [show F (0, 0) = j x from F.source 0]
          exact hj.le (mem_range_self x)
        rw [connectedComponent_eq h0]
        exact F.continuous.image_connectedComponent_subset (0, 0)
          ⟨z, (PreconnectedSpace.connectedComponent_eq_univ ((0, 0) : I × I)).ge (mem_univ z), rfl⟩
      refine Path.Homotopic.Quotient.eq.2 ⟨{
        toFun := fun z => Φ.symm ⟨F z, hF z⟩
        continuous_toFun := Φ.symm.continuous.comp (F.continuous.subtype_mk _)
        map_zero_left := fun t => Φ.symm_apply_eq.2 (Subtype.ext (F.apply_zero t))
        map_one_left := fun t => Φ.symm_apply_eq.2 (Subtype.ext (F.apply_one t))
        prop' := fun s t ht => Φ.symm_apply_eq.2 (Subtype.ext (F.eq_fst s ht)) }⟩
    · show f (j y) = (Φ (Φ.symm (fa (Φ y)))).1
      rw [Φ.apply_symm_apply]
      rfl
  show IsIsotopicToIdRel _ fa
  rw [show fa = Φ.symm.trans (g.trans Φ) from Homeomorph.ext fun x => by simp [g]]
  refine IsIsotopicToIdRel.mono ?_ ((hr a a.2 kC hkC hkC0 g hg).conj Φ)
  intro x hx
  exact ⟨Φ.symm x, (hzero _).2 hx, Φ.apply_symm_apply x⟩

/-- A connected side with a sphere in its edge is isotopically rigid, by the Alexander trick. -/
theorem IsCompactSide.isIsotopicallyRigid_of_sphere_mem_edge
    (hk : IsCompactSide k) (hb : SpheresBoundBalls {x | 0 < k x})
    (hc : IsConnected {x | 0 ≤ k x}) {x₀ : N} (hx₀ : k x₀ = 0)
    (hsph : Nonempty (connectedComponentIn {x | k x = 0} x₀ ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : IsIsotopicallyRigid k := by
  intro f hf
  obtain ⟨e₀⟩ := hk.nonempty_homeomorph_closedBall hb hx₀ hsph
  let e := (Homeomorph.setCongr ((hc.isPreconnected.subset_connectedComponentIn
    (x := x₀) hx₀.ge subset_rfl).antisymm (connectedComponentIn_subset _ _))).trans e₀
  have he := hk.norm_apply_eq_one_iff_zero e
  have hball := (isIsotopicToIdRel_closedBall (e.symm.trans (f.trans e)) fun v hv => by
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply]
    rw [show f (e.symm v) = e.symm v from
      hf.apply_eq ((he (e.symm v)).1 (by rwa [e.apply_symm_apply])),
      e.apply_symm_apply]).conj e.symm
  rw [show f = e.symm.symm.trans ((e.symm.trans (f.trans e)).trans e.symm) from
    Homeomorph.ext fun x => by simp]
  refine IsIsotopicToIdRel.mono ?_ hball
  intro x hx
  exact ⟨e x, (he x).2 hx, e.symm_apply_apply x⟩

/-- Proper compact sides into which discs retreat from an open set of an oriented manifold are
isotopically rigid when chains of stages there are finite, given that a homeomorphism of a side
without second homotopy that fixes the path classes of the edge can be moved, relative to it, to
keep a given π₁-injective surface each component of which meets the edge. -/
theorem isIsotopicallyRigid_of_chains [ConnectedSpace N] (oN : ManifoldOrientation (𝓡 3) N)
    (hpos : ∀ (k : N → ℝ) [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ k x}]
      [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ k x}] (S : Set {x // 0 ≤ k x}),
      ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ k x} → N) →
      manifoldBoundary 3 {x // 0 ≤ k x} = {x : {x // 0 ≤ k x} | k x = 0} →
      (∀ r : N → {x // 0 ≤ k x}, (∀ x : {x // 0 ≤ k x}, r x = x) →
        ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ k x}) →
      IsCompactSide k → IsConnected {x | 0 ≤ k x} → SpheresBoundBalls {x | 0 < k x} →
      (∀ x, Subsingleton (π_ 2 {x // 0 ≤ k x} x)) →
      IsSmoothTwoSidedSurface S → IsPi1Injective S →
      (∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 {x // 0 ≤ k x}).Nonempty) →
      ∀ f : {x // 0 ≤ k x} ≃ₜ {x // 0 ≤ k x},
        FixesPathClasses {x : {x // 0 ≤ k x} | k x = 0} (f : C(_, _)) →
        ∃ φ, IsIsotopicToIdRel {x : {x // 0 ≤ k x} | k x = 0} φ ∧ φ '' (f '' S) = S)
    {O : Set N} (hchain : ∀ (s : ℕ → N → ℝ) (g : ℕ → N → Circle), ¬ ∀ n, IsStageChain O s g n)
    (hh : IsCompactSide h) (hb : SpheresBoundBalls {x | 0 < h x}) (hsub : {x | 0 ≤ h x} ⊆ O)
    (hr : DiscsRetreat O {x | 0 ≤ h x}) (hne : {x | 0 ≤ h x} ≠ univ) :
    IsIsotopicallyRigid h := by
  -- one step
  have hstep : ∀ (k k' : N → ℝ) [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ k x}]
      [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ k x}] (S : Set {x // 0 ≤ k x}) (D : CutFrame S),
      ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ k x} → N) →
      manifoldBoundary 3 {x // 0 ≤ k x} = {x : {x // 0 ≤ k x} | k x = 0} →
      (∀ r : N → {x // 0 ≤ k x}, (∀ x : {x // 0 ≤ k x}, r x = x) →
        ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ k x}) →
      IsCompactSide k → IsConnected {x | 0 ≤ k x} → SpheresBoundBalls {x | 0 < k x} →
      HasBallCovers k → IsSmoothTwoSidedSurface S → IsPi1Injective S →
      (∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 {x // 0 ≤ k x}).Nonempty) →
      IsCompactSide k' → Nonempty (D.cutCore ≃ₜ {x // 0 ≤ k' x}) →
      IsIsotopicallyRigid k' → IsIsotopicallyRigid k := by
    intro k k' _ _ S D hval hbd hinv hk hkc hkb hbc hS hinj hmeet hk' ⟨e⟩ hr'
    refine isIsotopicallyRigid_of_cutCore hbd hk hkc hS hinj hmeet D hk' e (fun f hf => ?_) hr'
    have : CompactSpace {x // 0 ≤ k x} := isCompact_iff_compactSpace.1 hk.isCompact
    obtain ⟨φ, hφ, hφS⟩ := hpos k S hval hbd hinv hk hkc hkb
      (fun x => hbc.subsingleton_piTwo hk hkc x) hS hinj hmeet f hf
    obtain ⟨o⟩ := nonempty_orientation_side oN hval hinv
    have hf₁ := hφ.fixesPathClasses.comp hf
    rw [← hbd] at hφ hf₁ ⊢
    obtain ⟨ψ, hψ, hψS⟩ := hS.exists_isIsotopicToIdRel_eqOn_surface o D hinj hmeet
      (f := f.trans φ) hf₁ (by rwa [← image_comp] at hφS)
    obtain ⟨χ, hχ, hχS⟩ := D.exists_isIsotopicToIdRel_eqOn_slab hS.1 hmeet
      (f := (f.trans φ).trans ψ) (fun x hx =>
        ((hψ.fixesPathClasses.comp hf₁).apply_eq hx :)) hψS
    exact ⟨(φ.trans ψ).trans χ, (hφ.trans hψ).trans hχ, hχS⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  suffices h2 : HasBallCovers h ∧ IsIsotopicallyRigid h from h2.2
  refine property_of_steps (R := fun k => HasBallCovers k ∧ IsIsotopicallyRigid k)
    (fun h k hk hh hr Φ => ?_) (fun k hk hne hr => ⟨?_, ?_⟩) oN
    (fun k x₀ hk hkb hkc h0 hs => ⟨hk.hasBallCovers_of_sphere_mem_edge hkb hkc h0 hs,
      hk.isIsotopicallyRigid_of_sphere_mem_edge hkb hkc h0 hs⟩)
    (fun k k₁ e τ hk hkc hkb he hcut hr₁ => ?_)
    (fun k k' _ _ S D hval hbd hinv hs hS hinj hmeet hk' _ hset hr' => ?_)
    hchain hh hb hsub hr hne
  · have := hk.locallyPathConnectedSpace
    exact ⟨hr.1.of_homeomorph Φ, hr.2.of_side_homeomorph hk hh Φ⟩
  · have := hk.locallyPathConnectedSpace
    refine .of_components fun x hx => ?_
    obtain ⟨k', hk', hk0, -, -⟩ := hk.exists_component hx
    exact ⟨k', hk0, (hr x hx k' hk' hk0).1⟩
  · exact .of_hasComponentsWith hk hne fun x hx k' hk' heq => (hr x hx k' hk' heq).2
  · obtain ⟨cs, hM, hval, hbd, hinv⟩ := hk.exists_sideManifold
    obtain ⟨S, D, hS, hinj, hmeet, hΦ, -⟩ := hcut.exists_cutFrame_disc he hk hval hbd hinv
    have hbc : HasBallCovers k := fun x hx V _ g hg =>
      hcut.isBallExhausted_universalCover he hk hk.locallyPathConnectedSpace
        (hcut.isCompactSide he hk).locallyPathConnectedSpace hr₁.1 hx V g hg
    exact ⟨hbc, hstep k k₁ S D hval hbd hinv hk hkc hkb hbc hS hinj hmeet
      (hcut.isCompactSide he hk) hΦ hr₁.2⟩
  · have hk := hs.isCompactSide
    have : CompactSpace {x // 0 ≤ k x} := isCompact_iff_compactSpace.1 hk.isCompact
    obtain ⟨Φ, -⟩ := D.exists_homeomorph_core hS.1
    have hbc := hasBallCovers_of_cutFunction hk hs.isConnected hS hinj hmeet D hk' hset hr'.1
    exact ⟨hbc, hstep k k' S D hval hbd hinv hk hs.isConnected hs.spheresBoundBalls hbc hS hinj
      hmeet hk' ⟨(Φ.trans (IsEmbedding.subtypeVal.homeomorphImage _)).trans
        (Homeomorph.setCongr hset.symm)⟩ hr'.2⟩

end Canon.Chartwise

end
