import Canon.Other.Proofs.Lemmas.Knot.BlowUpDiagram
import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.Basic
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Hemispheres
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SphereGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.JoinTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SublinkGluing

/-!
# A split union presents two manifolds glued along a sphere

The plane between the two parts of a split union gives a sphere in the three-sphere that misses
thin tubes around both. In the manifold presented by the union it separates the two presented by
the parts, each without a disc.

## Main results

* `Canon.SpatialFramedLink.IsSplitUnion.exists_isGlued_pair`
-/

noncomputable section

open Set Filter Metric Function Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

private lemma toSphereThree_zero (p : E) :
    (toSphereThree p).1 0 = 2 * p 0 / (sqLength p + 1) := by
  simp [toSphereThree, SphereThree.mk']

private lemma toSphereThree_zero_neg_iff (p : E) : (toSphereThree p).1 0 < 0 ↔ p 0 < 0 := by
  rw [toSphereThree_zero, div_lt_iff₀ (sqLength_add_one_pos p), zero_mul]
  constructor <;> intro h <;> linarith

private lemma toSphereThree_zero_pos_iff (p : E) : 0 < (toSphereThree p).1 0 ↔ 0 < p 0 := by
  rw [toSphereThree_zero, lt_div_iff₀ (sqLength_add_one_pos p), zero_mul]
  constructor <;> intro h <;> linarith

/-- A compact set of negative values stays below some negative number. -/
private lemma exists_margin {K : Set SphereThree} (hK : IsCompact K) {f : SphereThree → ℝ}
    (hf : Continuous f) (h : ∀ q ∈ K, f q < 0) : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ q ∈ K, f q < -η := by
  refine hK.eventually_forall_of_forall_eventually fun q hq => ?_
  exact (isOpen_lt (hf.comp continuous_snd) continuous_fst.neg).mem_nhds
    (show f q < -(0 : ℝ) by simpa using h q hq)

namespace SpatialFramedLink

/-- A split union presents the two presented manifolds glued along one sphere, the discs smooth. -/
theorem IsSplitUnion.exists_isGlued_pair {A B L : SpatialFramedLink} (h : A.IsSplitUnion B L)
    {P Q : ClosedOrientedManifold 3} (hA : A.IsSurgeryPresentation P.orientation)
    (hB : B.IsSurgeryPresentation Q.orientation) :
    ∃ (N : ClosedOrientedManifold 3) (i : E → P.carrier) (j : E → Q.carrier)
      (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
      (oi : IsTopologicallyOrientationPreserving (standardOrientation 3) P.orientation i)
      (oj : IsTopologicallyOrientationPreserving (standardOrientation 3) (-Q.orientation) j),
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j ∧
      (SphereGluingData.pair P Q i j hi hj oi oj).IsGlued N ∧
        L.IsSurgeryPresentation N.orientation := by
  obtain ⟨A', B', hap, hAA, hBB, hl, hr, hL⟩ := h
  have hP := hA.of_isIsotopicUnoriented hAA.symm.isIsotopicUnoriented
  have hQ := hB.of_isIsotopicUnoriented hBB.symm.isIsotopicUnoriented
  -- tubes on the two sides
  obtain ⟨τA₀, hA₀⟩ := A'.exists_hasTubeFramings
  obtain ⟨τB₀, hB₀⟩ := B'.exists_hasTubeFramings
  have hside : Continuous fun x : E => x 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  choose δA hδA hδA' using fun i => hA₀.1.exists_thin i (isClosed_le continuous_const hside)
    (fun t => not_le.2 (hl i t))
  choose δB hδB hδB' using fun i => hB₀.1.exists_thin i (isClosed_le hside continuous_const)
    (fun t => not_le.2 (hr i t))
  set τA := fun i (p : ℝ × ℂ) => τA₀ i (p.1, squeeze (δA i) p.2)
  set τB := fun i (p : ℝ × ℂ) => τB₀ i (p.1, squeeze (δB i) p.2)
  have hτA : A'.toLink.HasTubeFramings τA A'.framingNumber := hA₀.shrink hδA
  have hτB : B'.toLink.HasTubeFramings τB B'.framingNumber := hB₀.shrink hδB
  have hAside : ∀ i p, τA i p 0 < 0 := fun i p =>
    not_le.1 (hδA' i p.1 _ (norm_squeeze_lt (hδA i) p.2))
  have hBside : ∀ i p, 0 < τB i p 0 := fun i p =>
    not_le.1 (hδB' i p.1 _ (norm_squeeze_lt (hδB i) p.2))
  have hτ := hasTubeFramings_join hap hτA hτB fun i j p q e =>
    lt_asymm (hAside i p) (e ▸ hBside j q)
  set J := A'.join B' hap
  -- the three surgeries
  obtain ⟨ψA, σA, gA⟩ := hP.exists_gluing_along hτA
  obtain ⟨ψB, σB, gB⟩ := hQ.exists_gluing_along hτB
  obtain ⟨N, ψN, σN, gN⟩ := hτ.1.exists_isSurgeryGluing
  have hLN : L.IsSurgeryPresentation N.orientation :=
    ⟨J, hL.isIsotopicUnoriented, _, ψN, σN, hτ, gN⟩
  obtain ⟨φA, UA, hUA, -, hφAψ, hφAσ, hφAi, hφAs⟩ := gA.exists_map_sublink gN
    (Fin.castAdd B'.numComponents) (Fin.castAdd_injective _ _) fun i => Fin.append_left _ _ i
  obtain ⟨φB, UB, hUB, -, hφBψ, hφBσ, hφBi, hφBs⟩ := gB.exists_map_sublink gN
    (Fin.natAdd A'.numComponents) (Fin.natAdd_injective _ _) fun i => Fin.append_right _ _ i
  -- the sides in the sphere
  have hAS : ∀ q ∈ A'.toLink.sphereImage, q.1 0 < 0 := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact (toSphereThree_zero_neg_iff _).2 (hl i t)
  have hBS : ∀ q ∈ B'.toLink.sphereImage, 0 < q.1 0 := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact (toSphereThree_zero_pos_iff _).2 (hr i t)
  have hJ : ∀ q, q ∈ J.toLink.sphereImage ↔
      q ∈ A'.toLink.sphereImage ∨ q ∈ B'.toLink.sphereImage := fun q => by
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      change Fin (A'.numComponents + B'.numComponents) at i
      induction i using Fin.addCases with
      | left i => exact .inl ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, by rw [join_curve_left]⟩
      | right i => exact .inr ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, by rw [join_curve_right]⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      · exact ⟨_, mem_iUnion.2 ⟨Fin.castAdd _ i, t, rfl⟩, by rw [join_curve_left]⟩
      · exact ⟨_, mem_iUnion.2 ⟨Fin.natAdd _ i, t, rfl⟩, by rw [join_curve_right]⟩
  have hq0 : Continuous fun q : SphereThree => q.1 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp continuous_subtype_val
  obtain ⟨η, ⟨hηA, hηB⟩, hη⟩ :=
    ((((exists_margin A'.toLink.isClosed_sphereImage.isCompact hq0 hAS).and
      (exists_margin B'.toLink.isClosed_sphereImage.isCompact hq0.neg fun q hq =>
        neg_neg_of_pos (hBS q hq))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  obtain ⟨u, u', ⟨hul, hui, huo, hub, hur⟩, ⟨hvl, hvi, hvo, hvb, hvr⟩, huv, hus⟩ :=
    exists_hemisphere_discs (η := η) hη
  have huA : ∀ v, u v ∉ A'.toLink.sphereImage := fun v hm => lt_asymm (hηA _ hm) (hur v)
  have hvB : ∀ v, u' v ∉ B'.toLink.sphereImage := fun v hm =>
    lt_asymm (hvr v) (neg_lt_neg_iff.1 (hηB _ hm))
  -- the discs
  set i : E → P.carrier := fun v => ψA (u v)
  set j : E → Q.carrier := fun v => ψB (u' v)
  have hil : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i := fun v =>
    (hul v).comp (hg := gA.exterior_localDiffeomorph _ (huA v))
  have hjl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j := fun v =>
    (hvl v).comp (hg := gB.exterior_localDiffeomorph _ (hvB v))
  have hii : Injective i := fun v w e => hui (gA.exterior_injective (huA v) (huA w) e)
  have hjj : Injective j := fun v w e => hvi (gB.exterior_injective (hvB v) (hvB w) e)
  have hi : IsOpenEmbedding i :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hil.contMDiff.continuous hii hil.isOpenMap
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hjl.contMDiff.continuous hjj hjl.isOpenMap
  have oi : IsTopologicallyOrientationPreserving (standardOrientation 3) P.orientation i :=
    isTopologicallyOrientationPreserving_of_mdifferentiable
      (hil.contMDiff.mdifferentiable (by simp)) fun v =>
      PreservesOrientationAt.comp
        (gA.preservesOrientationAt_exterior (huA v) A'.toLink.isClosed_sphereImage) (huo v)
        ((gA.exterior_localDiffeomorph _ (huA v)).mdifferentiableAt (by simp))
        ((hul v).mdifferentiableAt (by simp))
  have oj : IsTopologicallyOrientationPreserving (standardOrientation 3) (-Q.orientation) j :=
    isTopologicallyOrientationPreserving_of_mdifferentiable
      (hjl.contMDiff.mdifferentiable (by simp)) fun v =>
      PreservesOrientationAt.comp
        (preservesOrientationAt_neg_neg_iff.2
          (gB.preservesOrientationAt_exterior (hvB v) B'.toLink.isClosed_sphereImage)) (hvo v)
        ((gB.exterior_localDiffeomorph _ (hvB v)).mdifferentiableAt (by simp))
        ((hvl v).mdifferentiableAt (by simp))
  refine ⟨N, i, j, hi, hj, oi, oj, hil, hjl, ?_, hLN⟩
  set D := SphereGluingData.pair P Q i j hi hj oi oj
  let f : ∀ a, (D.part a).carrier → N.carrier := fun a => match a with
    | true => φA
    | false => φB
  -- the pieces without the open balls
  have hPart : ∀ x : P.carrier, (⟨true, x⟩ : D.Parts) ∈ D.exterior →
      (∃ q, q ∉ J.toLink.sphereImage ∧ q.1 0 ≤ 0 ∧ ψA q = x ∧ φA x = ψN q) ∨
        ∃ k t, σA k (t, 0) = x ∧ φA x = σN (Fin.castAdd _ k) (t, 0) := by
    intro x hx
    rcases gA.cover x with ⟨q, hq, rfl⟩ | ⟨k, t, rfl⟩
    · have hq0' : q.1 0 ≤ 0 := by
        by_contra! hpos
        obtain ⟨v, hv, e⟩ := hub.superset hpos
        exact SphereGluingData.mem_exterior_iff.1 hx () true v (mem_ball_zero_iff.1 hv)
          (congrArg (Sigma.mk (β := fun a => (D.part a).carrier) true) (congrArg ψA e.symm))
      have hqJ : q ∉ J.toLink.sphereImage := fun hm =>
        ((hJ q).1 hm).elim hq fun hm => absurd hq0' (not_le.2 (hBS q hm))
      exact .inl ⟨q, hqJ, hq0', rfl, hφAψ q hqJ⟩
    · exact .inr ⟨k, t, rfl, hφAσ k _⟩
  have hQart : ∀ x : Q.carrier, (⟨false, x⟩ : D.Parts) ∈ D.exterior →
      (∃ q, q ∉ J.toLink.sphereImage ∧ 0 ≤ q.1 0 ∧ ψB q = x ∧ φB x = ψN q) ∨
        ∃ k t, σB k (t, 0) = x ∧ φB x = σN (Fin.natAdd _ k) (t, 0) := by
    intro x hx
    rcases gB.cover x with ⟨q, hq, rfl⟩ | ⟨k, t, rfl⟩
    · have hq0' : 0 ≤ q.1 0 := by
        by_contra! hneg
        obtain ⟨v, hv, e⟩ := hvb.superset hneg
        exact SphereGluingData.mem_exterior_iff.1 hx () false v (mem_ball_zero_iff.1 hv)
          (congrArg (Sigma.mk (β := fun a => (D.part a).carrier) false) (congrArg ψB e.symm))
      have hqJ : q ∉ J.toLink.sphereImage := fun hm =>
        ((hJ q).1 hm).elim (fun hm => absurd hq0' (not_le.2 (hAS q hm))) hq
      exact .inl ⟨q, hqJ, hq0', rfl, hφBψ q hqJ⟩
    · exact .inr ⟨k, t, rfl, hφBσ k _⟩
  have hmA : ∀ x : P.carrier, (⟨true, x⟩ : D.Parts) ∈ D.exterior → x ∈ UA := fun x hx => by
    rw [hUA]
    rintro ⟨q', ⟨hq', hqA⟩, e⟩
    rcases hPart x hx with ⟨q, hqJ, -, rfl, -⟩ | ⟨k, t, rfl, -⟩
    · exact hqJ (gA.exterior_injective hqA (fun hm => hqJ ((hJ q).2 (.inl hm))) e ▸ hq')
    · exact gA.core_notMem k t ⟨q', hqA, e⟩
  have hmB : ∀ x : Q.carrier, (⟨false, x⟩ : D.Parts) ∈ D.exterior → x ∈ UB := fun x hx => by
    rw [hUB]
    rintro ⟨q', ⟨hq', hqB⟩, e⟩
    rcases hQart x hx with ⟨q, hqJ, -, rfl, -⟩ | ⟨k, t, rfl, -⟩
    · exact hqJ (gB.exterior_injective hqB (fun hm => hqJ ((hJ q).2 (.inr hm))) e ▸ hq')
    · exact gB.core_notMem k t ⟨q', hqB, e⟩
  -- points of the two pieces with one image lie on the sphere
  have hcross : ∀ (x : P.carrier) (y : Q.carrier), (⟨true, x⟩ : D.Parts) ∈ D.exterior →
      (⟨false, y⟩ : D.Parts) ∈ D.exterior → φA x = φB y →
        ∃ v ∈ sphere (0 : E) 1, i v = x ∧ j v = y := by
    intro x y hx hy e
    rcases hPart x hx with ⟨q, hq, hq0', rfl, e1⟩ | ⟨k, t, rfl, e1⟩ <;>
      rcases hQart y hy with ⟨q', hq', hq0'', rfl, e2⟩ | ⟨k', t', rfl, e2⟩ <;>
      rw [e1, e2] at e
    · obtain rfl := gN.exterior_injective hq hq' e
      obtain ⟨v, hv, rfl⟩ := hus.superset (le_antisymm hq0' hq0'')
      exact ⟨v, hv, rfl, congrArg ψB (huv v hv).symm⟩
    · exact (gN.core_notMem _ t' ⟨q, hq, e⟩).elim
    · exact (gN.core_notMem _ t ⟨q', hq', e.symm⟩).elim
    · have := congrArg Fin.val (gN.core_eq_imp _ _ _ _ e).1
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
  have hback : ∀ v ∈ sphere (0 : E) 1, φA (i v) = φB (j v) := fun v hv => by
    have hv0 : (u v).1 0 = 0 := hus.subset (mem_image_of_mem u hv)
    have huJ : u v ∉ J.toLink.sphereImage := fun hm => ((hJ _).1 hm).elim
      (fun hm => (hAS _ hm).ne hv0) fun hm => (hBS _ hm).ne' hv0
    show φA (ψA (u v)) = φB (ψB (u' v))
    rw [← huv v hv, hφAψ _ huJ, hφBψ _ huJ]
  refine ⟨f, fun x hx => ?_, fun y _ => ?_, fun x hx y hy => ⟨fun e => ?_, ?_⟩, fun a => ?_⟩
  · refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨_ | _, x⟩ := x
    · refine (IsOpenEmbedding.sigmaMk (σ := fun a => (D.part a).carrier)
        (i := false)).continuousAt_iff.1 ?_
      exact (continuous_sigmaMk (σ := fun _ : Unit => N.carrier) (i := ())).continuousAt.comp
        (hφBs x (hmB x hx)).1.continuousAt
    · refine (IsOpenEmbedding.sigmaMk (σ := fun a => (D.part a).carrier)
        (i := true)).continuousAt_iff.1 ?_
      exact (continuous_sigmaMk (σ := fun _ : Unit => N.carrier) (i := ())).continuousAt.comp
        (hφAs x (hmA x hx)).1.continuousAt
  · obtain ⟨⟨⟩, y⟩ := y
    suffices ∃ a, ∃ x : (D.part a).carrier, (⟨a, x⟩ : D.Parts) ∈ D.exterior ∧ f a x = y by
      obtain ⟨a, x, hx, e⟩ := this
      exact ⟨⟨a, x⟩, hx, congrArg (Sigma.mk (β := fun _ : Unit => N.carrier) ()) e⟩
    rcases gN.cover y with ⟨q, hq, rfl⟩ | ⟨k, t, rfl⟩
    · rcases le_total (q.1 0) 0 with h0 | h0
      · refine ⟨true, ψA q, SphereGluingData.mem_exterior_iff.2 fun s b v hv e => ?_,
          hφAψ q hq⟩
        obtain rfl : true = b := congrArg Sigma.fst e
        have e' : ψA q = ψA (u v) := eq_of_heq (Sigma.mk.inj e).2
        rw [gA.exterior_injective (fun hm => hq ((hJ q).2 (.inl hm))) (huA v) e'] at h0
        exact h0.not_gt (hub.subset (mem_image_of_mem u (mem_ball_zero_iff.2 hv)))
      · refine ⟨false, ψB q, SphereGluingData.mem_exterior_iff.2 fun s b v hv e => ?_,
          hφBψ q hq⟩
        obtain rfl : false = b := congrArg Sigma.fst e
        have e' : ψB q = ψB (u' v) := eq_of_heq (Sigma.mk.inj e).2
        rw [gB.exterior_injective (fun hm => hq ((hJ q).2 (.inr hm))) (hvB v) e'] at h0
        exact h0.not_gt (hvb.subset (mem_image_of_mem u' (mem_ball_zero_iff.2 hv)))
    · change Fin (A'.numComponents + B'.numComponents) at k
      induction k using Fin.addCases with
      | left k =>
        refine ⟨true, σA k (t, 0), SphereGluingData.mem_exterior_iff.2 fun s b v hv e => ?_,
          hφAσ k _⟩
        obtain rfl : true = b := congrArg Sigma.fst e
        exact gA.core_notMem k t ⟨u v, huA v, (eq_of_heq (Sigma.mk.inj e).2).symm⟩
      | right k =>
        refine ⟨false, σB k (t, 0), SphereGluingData.mem_exterior_iff.2 fun s b v hv e => ?_,
          hφBσ k _⟩
        obtain rfl : false = b := congrArg Sigma.fst e
        exact gB.core_notMem k t ⟨u' v, hvB v, (eq_of_heq (Sigma.mk.inj e).2).symm⟩
  · have e' : f x.1 x.2 = f y.1 y.2 := eq_of_heq (Sigma.mk.inj e).2
    obtain ⟨_ | _, x⟩ := x <;> obtain ⟨_ | _, y⟩ := y
    · exact .inl (congrArg (Sigma.mk (β := fun a => (D.part a).carrier) false)
        (hφBi (hmB x hx) (hmB y hy) e'))
    · obtain ⟨v, hv, rfl, rfl⟩ := hcross y x hy hx e'.symm
      exact .inr ⟨(), false, v, hv, rfl, rfl⟩
    · obtain ⟨v, hv, rfl, rfl⟩ := hcross x y hx hy e'
      exact .inr ⟨(), true, v, hv, rfl, rfl⟩
    · exact .inl (congrArg (Sigma.mk (β := fun a => (D.part a).carrier) true)
        (hφAi (hmA x hx) (hmA y hy) e'))
  · rintro (rfl | ⟨_, _ | _, v, hv, rfl, rfl⟩)
    · rfl
    · exact congrArg (Sigma.mk (β := fun _ : Unit => N.carrier) ()) (hback v hv).symm
    · exact congrArg (Sigma.mk (β := fun _ : Unit => N.carrier) ()) (hback v hv)
  · have hgood : ∀ x : D.interior a, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (f a) (x : (D.part a).carrier) ∧
        PreservesOrientationAt (D.part a).orientation N.orientation (f a)
          (x : (D.part a).carrier) := by
      intro x
      cases a
      · exact hφBs x.1 (hmB x.1 (SphereGluingData.mk_mem_exterior_of_mem_interior x.2))
      · exact hφAs x.1 (hmA x.1 (SphereGluingData.mk_mem_exterior_of_mem_interior x.2))
    exact isTopologicallyOrientationPreserving_of_mdifferentiable
      (fun x => ((hgood x).1.mdifferentiableAt (by simp)).comp x
        ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero x))
      fun x => PreservesOrientationAt.comp (hgood x).2
        (ManifoldOrientation.isOrientationPreserving_restrict (D.part a).orientation
          (D.interior a) x)
        ((hgood x).1.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero x)

end SpatialFramedLink

end Canon

end
