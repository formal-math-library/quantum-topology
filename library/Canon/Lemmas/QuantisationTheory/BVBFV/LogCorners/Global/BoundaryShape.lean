/-
Shapes in a patch of configurations of boundary points from their blow-up in a Euclidean space.
-/
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.Forms
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.ModelTreeLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.ModelTreeScale
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Chart

/-!
# Shapes of boundary configurations in a patch

The boundary is embedded in a Euclidean space and finitely many of its points lie in a patch.
Near a limit of blown-up configurations of the embedded boundary the shapes of the configurations
read in the patch are smooth functions of positions and normalised clusters, as the patch reading
extends to a smooth map of the ambient space and has a Lipschitz inverse, and the logarithms of
the radii of the clusters are those of the scales plus smooth functions.

## Main definitions

* `QuantisationTheory.BVBFV.boundaryLift`: boundary configurations in the half space.
* `QuantisationTheory.BVBFV.boundaryCluster`: the boundary points of a cluster.
* `QuantisationTheory.BVBFV.clusterShift`: the points of a cluster in units of their scale.
* `QuantisationTheory.BVBFV.readingShape`: the shapes as functions of the blown-up configuration.

## Main results

* `QuantisationTheory.BVBFV.exists_boundaryReading`: the extension of the patch reading.
* `QuantisationTheory.BVBFV.exists_readingShape`: the shapes near a limit.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open FieldTheoryResults.BVBFV BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m D : ℕ}

/-- Finitely many germs of smooth maps extend to one smooth map. -/
theorem exists_contDiff_eventuallyEq_finset {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : Finset P)
    (f : P → P → F) (hf : ∀ a ∈ A, ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ (f a) x) :
    ∃ g : P → F, ContDiff ℝ ∞ g ∧ ∀ a ∈ A, g =ᶠ[𝓝 a] f a := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0, contDiff_const, by simp⟩
  | insert a A ha ih =>
    obtain ⟨g, hg, hgA⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    obtain ⟨g', hg', hga⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
      (hf a (Finset.mem_insert_self a A))
    obtain ⟨R, hR, hRA⟩ := Metric.isOpen_iff.1 A.finite_toSet.isClosed.isOpen_compl a ha
    let χ : ContDiffBump a := ⟨R / 4, R / 2, by positivity, by linarith⟩
    refine ⟨fun x => g x + χ x • (g' x - g x), hg.add (χ.contDiff.smul (hg'.sub hg)),
      fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · filter_upwards [χ.eventuallyEq_one, hga] with x h1 h2
      simp [show χ x = 1 from h1, h2]
    · have hfar : ∀ᶠ x in 𝓝 b, χ x • (g' x - g x) = 0 := by
        have hd : R ≤ dist b a := (not_lt.1 fun h => hRA (Metric.mem_ball.2 h) hb)
        filter_upwards [(continuous_id.dist continuous_const).tendsto b |>.eventually
          (lt_mem_nhds (show R / 2 < dist b a by linarith))] with x hx
        rw [χ.zero_of_le_dist (show R / 2 ≤ dist x a from hx.le), zero_smul]
      filter_upwards [hgA b hb, hfar] with x h1 h2
      simp only [h1] at h2 ⊢
      rw [h2, add_zero]

variable {Q : PolarisedManifold n} {ε : Q.N → EuclideanSpace ℝ (Fin D)}

/-- **The reading of a patch extended.** Near finitely many boundary points in a patch the
coordinates in the patch are values of a smooth map of the ambient space, with a smooth left
inverse. -/
theorem exists_boundaryReading (hε : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (hεe : Topology.IsEmbedding ε)
    (hdε : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y)) (C : Patch Q)
    (A : Finset Q.N) (hA : ∀ c ∈ A, ∃ u ∈ C.domain, 0 ≤ u 0 ∧ C.toM u = Q.incl c) :
    ∃ (G : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin n))
      (E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin D)) (O : Set Q.N),
      ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ E ∧ IsOpen O ∧ (↑A : Set Q.N) ⊆ O ∧
      ∀ y ∈ O, horizontalLift n (G (ε y)) ∈ C.domain ∧ C.toN (G (ε y)) = y ∧
        E (G (ε y)) = ε y := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨c₀, -⟩
  · exact ⟨0, 0, ∅, contDiff_const, contDiff_const, isOpen_empty, by simp, by simp⟩
  have : Nonempty Q.N := ⟨c₀⟩
  have : Nonempty Q.M := ⟨Q.incl c₀⟩
  obtain ⟨Ur, r, hUr, hr, hεU, hrε⟩ :=
    Manifold.exists_smooth_retraction_of_embedding hε hεe.injective hdε
  choose! u hu hu0 huc using hA
  choose! x₀ v B hB huB hv hC using fun c (hc : c ∈ A) => C.exists_chart (u c) (hu c hc) (hu0 c hc)
  -- the coordinate of the patch near each point
  set f : Q.N → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin n) := fun c e =>
    horizontalProj n (extChartAt (𝓡∂ (n + 1)) (x₀ c) (Q.incl (r e)) + v c) with hf
  have hsrc : ∀ c ∈ A, Q.incl c ∈ (extChartAt (𝓡∂ (n + 1)) (x₀ c)).source ∧
      extChartAt (𝓡∂ (n + 1)) (x₀ c) (Q.incl c) = u c - v c := by
    intro c hc
    obtain ⟨h1, h2⟩ := hC c hc _ (huB c hc) (hu0 c hc)
    rw [← huc c hc, h2]
    exact ⟨(extChartAt (𝓡∂ (n + 1)) (x₀ c)).map_target h1,
      (extChartAt (𝓡∂ (n + 1)) (x₀ c)).right_inv h1⟩
  have hwall : ∀ c ∈ A, ∀ y, Q.incl y ∈ (extChartAt (𝓡∂ (n + 1)) (x₀ c)).source →
      (extChartAt (𝓡∂ (n + 1)) (x₀ c) (Q.incl y) + v c) 0 = 0 := fun c hc y hy => by
    rw [PiLp.add_apply, hv c hc, add_zero]
    exact (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
      (by rwa [extChartAt_source] at hy)).1 (isBoundaryPoint_incl Q y)
  have hu00 : ∀ c ∈ A, u c 0 = 0 := fun c hc => by
    have h := hwall c hc c (hsrc c hc).1
    rwa [(hsrc c hc).2, sub_add_cancel] at h
  have hfc : ∀ c ∈ A, f c (ε c) = horizontalPart (u c) := fun c hc => by
    simp only [hf, hrε, (hsrc c hc).2, sub_add_cancel, horizontalProj_eq_horizontalPart]
  have hev : ∀ c ∈ A, ∀ᶠ e in 𝓝 (ε c), ContDiffAt ℝ ∞ (f c) e := by
    intro c hc
    have hcomp : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (𝓡∂ (n + 1)) ∞
        (Q.incl ∘ r) Ur := Q.smooth_incl.comp_contMDiffOn hr
    have hopen : IsOpen (Ur ∩ (Q.incl ∘ r) ⁻¹' (extChartAt (𝓡∂ (n + 1)) (x₀ c)).source) :=
      hcomp.continuousOn.isOpen_inter_preimage hUr (isOpen_extChartAt_source _)
    filter_upwards [hopen.mem_nhds ⟨hεU c, by
      rw [mem_preimage, comp_apply, hrε]; exact (hsrc c hc).1⟩] with e he
    refine (horizontalProj n).contDiff.contDiffAt.comp e (ContDiffAt.add ?_ contDiffAt_const)
    exact contMDiffAt_iff_contDiffAt.1 (((contMDiffOn_extChartAt (x := x₀ c)).contMDiffAt
      ((isOpen_extChartAt_source (x₀ c)).mem_nhds he.2 |> fun h => by
        rwa [extChartAt_source] at h)).comp e (hcomp.contMDiffAt (hUr.mem_nhds he.1)))
  obtain ⟨G, hG, hGe⟩ := exists_contDiff_eventuallyEq_finset (A.image ε)
    (fun a => f (Function.invFun ε a)) (by
      intro a ha
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
      rw [Function.leftInverse_invFun hεe.injective c]
      exact hev c hc)
  -- near each point the reading gives back the point
  have hread : ∀ c ∈ A, ∀ᶠ y in 𝓝 c,
      horizontalLift n (G (ε y)) ∈ C.domain ∧ C.toN (G (ε y)) = y := by
    intro c hc
    have hGc : ∀ᶠ y in 𝓝 c, G (ε y) = f c (ε y) := by
      have h := (hε.continuous.tendsto c).eventually (hGe (ε c) (Finset.mem_image_of_mem ε hc))
      rwa [Function.leftInverse_invFun hεe.injective c] at h
    have hs : ∀ᶠ y in 𝓝 c, Q.incl y ∈ (extChartAt (𝓡∂ (n + 1)) (x₀ c)).source :=
      (Q.smooth_incl.continuous.tendsto c).eventually
        ((isOpen_extChartAt_source _).mem_nhds (hsrc c hc).1)
    have hcont : ContinuousAt
        (fun y => extChartAt (𝓡∂ (n + 1)) (x₀ c) (Q.incl y) + v c) c :=
      ((continuousAt_extChartAt' (hsrc c hc).1).comp Q.smooth_incl.continuous.continuousAt).add
        continuousAt_const
    have hB' : ∀ᶠ y in 𝓝 c, extChartAt (𝓡∂ (n + 1)) (x₀ c) (Q.incl y) + v c ∈ B c ∩ C.domain :=
      hcont.eventually (((hB c hc).inter C.isOpen_domain).mem_nhds (by
        dsimp only
        rw [(hsrc c hc).2, sub_add_cancel]; exact ⟨huB c hc, hu c hc⟩))
    filter_upwards [hGc, hs, hB'] with y hy hys hyB
    have hlift : horizontalLift n (G (ε y)) =
        extChartAt (𝓡∂ (n + 1)) (x₀ c) (Q.incl y) + v c := by
      rw [hy, hf]
      simp only [hrε, horizontalProj_eq_horizontalPart]
      exact horizontalLift_horizontalPart (hwall c hc y hys)
    refine ⟨hlift ▸ hyB.2, Q.isBoundary.2.1.injective ?_⟩
    rw [C.incl_toN _ (hlift ▸ hyB.2), hlift, (hC c hc _ hyB.1 (hwall c hc y hys).ge).2,
      add_sub_cancel_right, (extChartAt (𝓡∂ (n + 1)) (x₀ c)).left_inv hys]
  -- the inverse
  set φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin D) := ε ∘ C.toN
  have hφ : ∀ c ∈ A, ∀ᶠ h in 𝓝 (horizontalPart (u c)), ContDiffAt ℝ ∞ φ h := fun c hc => by
    filter_upwards [(C.isOpen_domain.preimage (horizontalLift n).continuous).mem_nhds
      (show horizontalPart (u c) ∈ horizontalLift n ⁻¹' C.domain by
        rw [mem_preimage, horizontalLift_horizontalPart (hu00 c hc)]; exact hu c hc)] with h hh
    exact contMDiffAt_iff_contDiffAt.1
      ((hε (C.toN h)).comp h (C.contMDiffAt_toN h hh))
  obtain ⟨E, hE, hEe⟩ := exists_contDiff_eventuallyEq_finset
    (A.image fun c => horizontalPart (u c)) (fun _ => φ) (by
      intro a ha
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
      exact hφ c hc)
  have hgood : ∀ c ∈ A, ∀ᶠ y in 𝓝 c, horizontalLift n (G (ε y)) ∈ C.domain ∧
      C.toN (G (ε y)) = y ∧ E (G (ε y)) = ε y := by
    intro c hc
    have hGc : G (ε c) = horizontalPart (u c) := by
      have h := (hGe (ε c) (Finset.mem_image_of_mem ε hc)).self_of_nhds
      rw [Function.leftInverse_invFun hεe.injective c] at h
      exact h.trans (hfc c hc)
    have hE' : ∀ᶠ y in 𝓝 c, E (G (ε y)) = φ (G (ε y)) :=
      ((hG.continuous.comp hε.continuous).tendsto c).eventually
        (show ∀ᶠ h in 𝓝 (G (ε c)), E h = φ h from
          hGc ▸ hEe _ (Finset.mem_image_of_mem _ hc))
    filter_upwards [hread c hc, hE'] with y hy hyE
    exact ⟨hy.1, hy.2, by simp only [hyE, φ, comp_apply, hy.2]⟩
  refine ⟨G, E, interior {y | horizontalLift n (G (ε y)) ∈ C.domain ∧
    C.toN (G (ε y)) = y ∧ E (G (ε y)) = ε y}, hG, hE, isOpen_interior,
    fun c hc => mem_interior_iff_mem_nhds.2 (hgood c hc), fun y hy => ?_⟩
  exact (interior_subset hy :)

/-- Boundary configurations in the half space, numbered as points of a patch. -/
def boundaryLift (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    Fin 0 ⊕ Fin m → EuclideanSpace ℝ (Fin (n + 1)) :=
  Sum.elim Fin.elim0 fun b => horizontalLift n (v b)

/-- The boundary points of a cluster. -/
def boundaryCluster (C : PointCluster (Fin 0 ⊕ Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun b => Sum.inr b ∈ C.1

@[simp] theorem card_boundaryCluster (C : PointCluster (Fin 0 ⊕ Fin m)) :
    (boundaryCluster C).card = C.1.card := by
  refine Finset.card_bij (fun b _ => Sum.inr b) (fun b hb => (Finset.mem_filter.1 hb).2)
    (fun a _ b _ h => Sum.inr_injective h) fun p hp => ?_
  rcases p with i | b
  · exact i.elim0
  · exact ⟨b, by simp [boundaryCluster, hp], rfl⟩

theorem boundaryLift_apply_zero (v : Fin m → EuclideanSpace ℝ (Fin n)) (p : Fin 0 ⊕ Fin m) :
    boundaryLift v p 0 = 0 := by
  rcases p with i | b
  · exact i.elim0
  · exact horizontalLift_apply_zero _

theorem contDiff_boundaryLift : ContDiff ℝ ∞ (boundaryLift (n := n) (m := m)) :=
  contDiff_pi.2 fun p => by
    rcases p with i | b
    · exact i.elim0
    · exact (horizontalLift n).contDiff.comp (contDiff_apply ℝ _ b)

section Radius

variable {P : Type*} [DecidableEq P] [Fintype P]

/-- Two points of a cluster differ by twice its radius at most. -/
theorem norm_sub_le_two_mul_clusterRadius {C : PointCluster P}
    (x : P → EuclideanSpace ℝ (Fin (n + 1))) {p p' : P} (hp : p ∈ C.1) (hp' : p' ∈ C.1) :
    ‖x p - x p'‖ ≤ 2 * clusterRadius C x := by
  have hle : ∀ l, ‖relativePositions C x l‖ ≤ clusterRadius C x := fun l =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum
      (f := fun i => ‖relativePositions C x i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ l))
  have e : x p - x p' = relativePositions C x p - relativePositions C x p' := by
    simp [relativePositions, hp, hp']
  rw [e, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hle p) (hle p'))

omit [Fintype P] in
/-- Affine equivariance of relative positions. -/
theorem relativePositions_add_smul {C : PointCluster P} {a : EuclideanSpace ℝ (Fin (n + 1))}
    (ha : C.2 = true → a 0 = 0) {r : ℝ} {x v : P → EuclideanSpace ℝ (Fin (n + 1))}
    (h : ∀ p ∈ C.1, x p = a + r • v p) :
    relativePositions C x = r • relativePositions C v := by
  funext p
  by_cases hp : p ∈ C.1
  · have hc : clusterCentre C x = clusterCentre C (r • v) - -a :=
      clusterCentre_sub ⟨p, hp⟩ (fun h2 => by simp [ha h2]) fun q hq => by
        simp [h q hq, add_comm]
    simp only [relativePositions, if_pos hp, Pi.smul_apply, hc, clusterCentre_smul, h p hp,
      smul_sub]
    abel
  · simp [relativePositions, hp]

/-- The radius follows an affine map with non-negative factor. -/
theorem clusterRadius_add_smul {C : PointCluster P} {a : EuclideanSpace ℝ (Fin (n + 1))}
    (ha : C.2 = true → a 0 = 0) {r : ℝ} (hr : 0 ≤ r) {x v : P → EuclideanSpace ℝ (Fin (n + 1))}
    (h : ∀ p ∈ C.1, x p = a + r • v p) : clusterRadius C x = r * clusterRadius C v := by
  simp only [clusterRadius, relativePositions_add_smul ha h, Pi.smul_apply, norm_smul,
    Real.norm_eq_abs, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _), abs_of_nonneg hr]

/-- The radius is smooth where it does not vanish. -/
theorem contDiffAt_clusterRadius {C : PointCluster P} {x : P → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : 0 < clusterRadius C x) : ContDiffAt ℝ ∞ (clusterRadius C) x :=
  ContDiffAt.sqrt (ContDiff.sum fun i _ =>
    ((contDiff_pi.1 (contDiff_relativePositions C) i).norm_sq ℝ)).contDiffAt
    (Real.sqrt_pos.1 hx).ne'

end Radius

/-- The mean of the positions of the points of `S`. -/
def meanPosition (S : Finset (Fin m)) (x : Fin m → EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  (S.card : ℝ)⁻¹ • ∑ b ∈ S, x b

variable (G : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin n))

/-- The points of a cluster read by `G` and moved by their mean, in units of their scale. -/
def clusterShift (S : Finset (Fin m)) (z : BlowupSpace D m) :
    Fin 0 ⊕ Fin m → EuclideanSpace ℝ (Fin (n + 1)) :=
  boundaryLift fun b => differenceQuotient G
    (meanPosition S z.1, clusterPairing z.1 (z.2 S) S, z.2 S b)

/-- The positions and shapes read by `G` as functions of the blown-up configuration. -/
def readingShape (z : BlowupSpace D m) : HalfBlowup (Fin 0 ⊕ Fin m) n :=
  (boundaryLift fun b => G (z.1 b), fun C => if 2 ≤ C.1.card then
    (clusterRadius C (clusterShift G (boundaryCluster C) z))⁻¹ •
      relativePositions C (clusterShift G (boundaryCluster C) z) else 0)

variable {G}

theorem contDiff_clusterShift (hG : ContDiff ℝ ∞ G) (S : Finset (Fin m)) :
    ContDiff ℝ ∞ (clusterShift (n := n) G S) := by
  have hp : ContDiff ℝ ∞ fun z : BlowupSpace D m => clusterPairing z.1 (z.2 S) S :=
    ContDiff.sum fun i _ => ContDiff.inner ℝ
      ((contDiff_pi.1 (show ContDiff ℝ ∞ fun x : Fin m → EuclideanSpace ℝ (Fin D) =>
        centredPositions x S from contDiff_pi.2 fun j => by
          simp only [centredPositions]
          split_ifs <;> fun_prop) i).comp contDiff_fst)
      ((contDiff_apply ℝ _ i).comp ((contDiff_apply ℝ _ S).comp contDiff_snd))
  refine contDiff_boundaryLift.comp (contDiff_pi.2 fun b => ?_)
  refine (contDiff_differenceQuotient hG).comp (ContDiff.prodMk ?_ (hp.prodMk ?_))
  · unfold meanPosition
    fun_prop
  · exact (contDiff_apply ℝ _ b).comp ((contDiff_apply ℝ _ S).comp contDiff_snd)

/-- The points of a cluster are the point of their mean plus their scale times the shift. -/
theorem boundaryLift_eq_add_smul_clusterShift (hG : ContDiff ℝ ∞ G)
    {x : Fin m → EuclideanSpace ℝ (Fin D)} (hx : Injective x) {S : Finset (Fin m)}
    (hS : 2 ≤ S.card) {b : Fin m} (hb : b ∈ S) :
    boundaryLift (fun b => G (x b)) (Sum.inr b) = horizontalLift n (G (meanPosition S x)) +
      clusterScale x S • clusterShift G S (blowupMap x) (Sum.inr b) := by
  have hpos := clusterScale_pos hS hx
  have hxb : meanPosition S x + clusterScale x S • (blowupMap x).2 S b = x b := by
    simp [blowupMap, smul_smul, mul_inv_cancel₀ hpos.ne', centredPositions, hb, meanPosition]
  have hpair : clusterPairing (blowupMap x).1 ((blowupMap x).2 S) S = clusterScale x S :=
    clusterPairing_blowupMap hx hS
  simp only [boundaryLift, Sum.elim_inr, clusterShift, hpair, ← map_smul, ← map_add]
  rw [show (blowupMap x).1 = x from rfl, smul_differenceQuotient hG, hxb, add_sub_cancel]

/-- **Shapes near a limit of configurations.** -/
theorem exists_readingShape (hε : Continuous ε) (hεe : Topology.IsEmbedding ε)
    (hG : ContDiff ℝ ∞ G) {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin D)}
    (hE : ContDiff ℝ ∞ E) {O : Set Q.N} (hO : IsOpen O) (hGE : ∀ y ∈ O, E (G (ε y)) = ε y)
    {z₀ : BlowupSpace D m}
    (hz₀ : z₀ ∈ closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin m → Q.N | Injective y}))
    (hzO : ∀ b, ∃ c ∈ O, ε c = z₀.1 b) :
    ∃ Oz : Set (BlowupSpace D m), IsOpen Oz ∧ z₀ ∈ Oz ∧
      ContDiffOn ℝ ∞ (readingShape G) Oz ∧
      (∀ C : PointCluster (Fin 0 ⊕ Fin m), 2 ≤ C.1.card → ContDiffOn ℝ ∞
        (fun z => Real.log (clusterRadius C (clusterShift G (boundaryCluster C) z))) Oz) ∧
      ∀ y, Injective y → blowupMap (ε ∘ y) ∈ Oz → (∀ b, y b ∈ O) ∧
        readingShape G (blowupMap (ε ∘ y)) = halfBlowupMap (boundaryLift fun b => G (ε (y b))) ∧
        ∀ C : PointCluster (Fin 0 ⊕ Fin m), 2 ≤ C.1.card →
          Real.log (clusterRadius C (boundaryLift fun b => G (ε (y b)))) =
            Real.log (clusterScale (ε ∘ y) (boundaryCluster C)) +
              Real.log (clusterRadius C (clusterShift G (boundaryCluster C)
                (blowupMap (ε ∘ y)))) := by
  obtain ⟨O', hO', hO'eq⟩ := hεe.isInducing.isOpen_iff.1 hO
  set O₁ : Set (BlowupSpace D m) := ⋂ b, (fun z => z.1 b) ⁻¹' O' with hO₁
  have hO₁o : IsOpen O₁ := isOpen_iInter_of_finite fun b =>
    hO'.preimage ((continuous_apply b).comp continuous_fst)
  have hz₀O₁ : z₀ ∈ O₁ := mem_iInter.2 fun b => by
    obtain ⟨c, hc, hcb⟩ := hzO b
    show z₀.1 b ∈ O'
    exact hcb ▸ (show c ∈ ε ⁻¹' O' from hO'eq ▸ hc)
  have hmem : ∀ y : Fin m → Q.N, blowupMap (ε ∘ y) ∈ O₁ → ∀ b, y b ∈ O := fun y hy b => by
    rw [← hO'eq]
    exact mem_iInter.1 hy b
  obtain ⟨R, hR⟩ := ((isCompact_univ (X := Q.N)).image
    (hG.continuous.comp hε)).isBounded.exists_norm_le
  obtain ⟨K, hK⟩ := (hE.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn
    |>.exists_lipschitzOnWith (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
      one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  set L : ℝ := m * (K * ‖horizontalProj n‖ * 2) + 1
  have hL : 0 < L := by positivity
  -- the scale is bounded by the radius
  have hbound : ∀ (y : Fin m → Q.N), (∀ b, y b ∈ O) → ∀ C : PointCluster (Fin 0 ⊕ Fin m),
      clusterScale (ε ∘ y) (boundaryCluster C) ≤
        L * clusterRadius C (boundaryLift fun b => G (ε (y b))) := by
    intro y hy C
    set X := boundaryLift fun b => G (ε (y b))
    have hρ : 0 ≤ clusterRadius C X := Real.sqrt_nonneg _
    have hpair : ∀ a ∈ boundaryCluster C, ∀ b ∈ boundaryCluster C,
        ‖ε (y a) - ε (y b)‖ ≤ K * ‖horizontalProj n‖ * 2 * clusterRadius C X := by
      intro a ha b hb
      have e : G (ε (y a)) - G (ε (y b)) = horizontalProj n (X (Sum.inr a) - X (Sum.inr b)) := by
        simp [X, boundaryLift, map_sub]
      have h1 := hK.norm_sub_le (x := G (ε (y a))) (y := G (ε (y b)))
        (mem_closedBall_zero_iff.2 (hR _ ⟨y a, mem_univ _, rfl⟩))
        (mem_closedBall_zero_iff.2 (hR _ ⟨y b, mem_univ _, rfl⟩))
      rw [hGE _ (hy a), hGE _ (hy b), e] at h1
      refine h1.trans ?_
      rw [mul_assoc (K : ℝ), mul_assoc (K : ℝ)]
      refine mul_le_mul_of_nonneg_left (((horizontalProj n).le_opNorm _).trans ?_) K.2
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_sub_le_two_mul_clusterRadius X
        (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2) (norm_nonneg _)
    have hi : ∀ i, ‖centredPositions (ε ∘ y) (boundaryCluster C) i‖ ≤
        K * ‖horizontalProj n‖ * 2 * clusterRadius C X := by
      intro i
      by_cases hi : i ∈ boundaryCluster C
      · have hne : ((boundaryCluster C).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hi)
        have e : centredPositions (ε ∘ y) (boundaryCluster C) i =
            ((boundaryCluster C).card : ℝ)⁻¹ •
              ∑ b ∈ boundaryCluster C, (ε (y i) - ε (y b)) := by
          rw [centredPositions, if_pos hi, Finset.sum_sub_distrib, Finset.sum_const,
            ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hne, one_smul]
          rfl
        rw [e, norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀
          (lt_of_le_of_ne (Nat.cast_nonneg _) hne.symm)]
        exact (norm_sum_le_of_le _ fun b hb => hpair i hi b hb).trans_eq (by simp)
      · simp only [centredPositions, if_neg hi, norm_zero]
        positivity
    calc clusterScale (ε ∘ y) (boundaryCluster C)
        ≤ ∑ i, ‖centredPositions (ε ∘ y) (boundaryCluster C) i‖ :=
          Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
            Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩
      _ ≤ ∑ _i : Fin m, K * ‖horizontalProj n‖ * 2 * clusterRadius C X :=
          Finset.sum_le_sum fun i _ => hi i
      _ ≤ L * clusterRadius C X := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, L,
            ← mul_assoc, add_mul, one_mul]
          linarith
  -- on configurations the shift gives the shape
  have haff : ∀ y : Fin m → Q.N, Injective y → ∀ C : PointCluster (Fin 0 ⊕ Fin m),
      2 ≤ C.1.card → ∀ p ∈ C.1, boundaryLift (fun b => G (ε (y b))) p =
        horizontalLift n (G (meanPosition (boundaryCluster C) (ε ∘ y))) +
          clusterScale (ε ∘ y) (boundaryCluster C) •
            clusterShift G (boundaryCluster C) (blowupMap (ε ∘ y)) p := by
    intro y hy C hC p hp
    rcases p with i | b
    · exact i.elim0
    · exact boundaryLift_eq_add_smul_clusterShift hG (hεe.injective.comp hy)
        (by rwa [card_boundaryCluster]) (by simp [boundaryCluster, hp])
  have hrad : ∀ y : Fin m → Q.N, Injective y → ∀ C : PointCluster (Fin 0 ⊕ Fin m),
      2 ≤ C.1.card → clusterRadius C (boundaryLift fun b => G (ε (y b))) =
        clusterScale (ε ∘ y) (boundaryCluster C) *
          clusterRadius C (clusterShift G (boundaryCluster C) (blowupMap (ε ∘ y))) :=
    fun y hy C hC => clusterRadius_add_smul (fun _ => horizontalLift_apply_zero _)
      (Real.sqrt_nonneg _) (haff y hy C hC)
  have hlow : ∀ C : PointCluster (Fin 0 ⊕ Fin m), 2 ≤ C.1.card →
      0 < clusterRadius C (clusterShift G (boundaryCluster C) z₀) := by
    intro C hC
    have hcont : Continuous fun z => clusterRadius C (clusterShift G (boundaryCluster C) z) :=
      Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
        (((continuous_apply i).comp ((contDiff_relativePositions C).continuous.comp
          (contDiff_clusterShift hG _).continuous)).norm).pow 2)
    refine lt_of_lt_of_le (one_div_pos.2 hL) ((isClosed_le continuous_const hcont).closure_subset
      (closure_mono ?_ (hO₁o.inter_closure ⟨hz₀O₁, hz₀⟩)))
    rintro _ ⟨hyO, y, hy, rfl⟩
    have hs := clusterScale_pos (S := boundaryCluster C) (by rwa [card_boundaryCluster])
      (hεe.injective.comp hy)
    have h := hbound y (hmem y hyO) C
    rw [hrad y hy C hC] at h
    show 1 / L ≤ _
    rw [div_le_iff₀ hL]
    nlinarith
  set Oz : Set (BlowupSpace D m) := O₁ ∩ ⋂ C : PointCluster (Fin 0 ⊕ Fin m),
    {z | 2 ≤ C.1.card → 0 < clusterRadius C (clusterShift G (boundaryCluster C) z)} with hOz
  have hOzo : IsOpen Oz := hO₁o.inter (isOpen_iInter_of_finite fun C => by
    by_cases hC : 2 ≤ C.1.card
    · simp only [hC, forall_const]
      exact isOpen_lt continuous_const (Real.continuous_sqrt.comp (continuous_finsetSum _
        fun i _ => (((continuous_apply i).comp ((contDiff_relativePositions C).continuous.comp
          (contDiff_clusterShift hG _).continuous)).norm).pow 2))
    · simp [hC])
  have hsm : ∀ C : PointCluster (Fin 0 ⊕ Fin m), 2 ≤ C.1.card → ∀ z ∈ Oz,
      ContDiffAt ℝ ∞ (fun z => clusterRadius C (clusterShift G (boundaryCluster C) z)) z :=
    fun C hC z hz => (contDiffAt_clusterRadius (mem_iInter.1 hz.2 C hC)).comp z
      (contDiff_clusterShift hG _).contDiffAt
  refine ⟨Oz, hOzo, ⟨hz₀O₁, mem_iInter.2 hlow⟩, fun z hz => ?_, fun C hC z hz => ?_,
    fun y hy hyz => ?_⟩
  · refine ((contDiff_boundaryLift.comp (contDiff_pi.2 fun b =>
      hG.comp ((contDiff_apply ℝ _ b).comp contDiff_fst))).contDiffAt.prodMk
        (contDiffAt_pi.2 fun C => ?_)).contDiffWithinAt
    by_cases hC : 2 ≤ C.1.card
    · simp only [if_pos hC]
      exact ((hsm C hC z hz).inv (mem_iInter.1 hz.2 C hC).ne').smul
        ((contDiff_relativePositions C).comp (contDiff_clusterShift hG _)).contDiffAt
    · simp only [if_neg hC]
      exact contDiffAt_const
  · exact ((hsm C hC z hz).log (mem_iInter.1 hz.2 C hC).ne').contDiffWithinAt
  · refine ⟨hmem y hyz.1, Prod.ext rfl (funext fun C => ?_), fun C hC => ?_⟩
    · by_cases hC : 2 ≤ C.1.card
      · have hs := clusterScale_pos (S := boundaryCluster C) (by rwa [card_boundaryCluster])
          (hεe.injective.comp hy)
        simp only [readingShape, halfBlowupMap, if_pos hC, hrad y hy C hC]
        rw [relativePositions_add_smul (fun _ => horizontalLift_apply_zero _)
          (haff y hy C hC), smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
      · simp only [readingShape, halfBlowupMap, if_neg hC]
        have h0 : relativePositions C (boundaryLift fun b => G (ε (y b))) = 0 := by
          rcases Finset.eq_empty_or_nonempty C.1 with h | ⟨p, hp⟩
          · funext i; simp [relativePositions, h]
          · refine (relativePositions_eq_zero_iff ⟨p, hp⟩).2
              ⟨_, fun _ => boundaryLift_apply_zero (fun b => G (ε (y b))) p, fun i hi => ?_⟩
            rw [(Finset.card_le_one.1 (by omega)) i hi p hp]
        simp [h0]
    · rw [hrad y hy C hC, Real.log_mul (clusterScale_pos (by rwa [card_boundaryCluster])
        (hεe.injective.comp hy)).ne' (mem_iInter.1 hyz.2 C hC).ne']

end QuantisationTheory.BVBFV

end
