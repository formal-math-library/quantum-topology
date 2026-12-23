/-
Balls cut along discs.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.Extension
import Canon.Lemmas.Topology.ConvexCuts
import Canon.NormalSurfaces.BallJoins.Proofs.Union
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Balls cut along discs

A ball is cut along a new disc with a given circle of its sphere as rim, given as the rim of a
disc in the sphere.  In the model the ball is a double cone, the circle its equator and the new
disc the equatorial section.

## Main results

* `NormalSurfaces.exists_cut_of_disc`: the cut.
-/

open Set Metric Topology WithLp BallCut

namespace NormalSurfaces

/-- The space of the double cone. -/
private abbrev DoubleCone : Type :=
  WithLp 1 (EuclideanSpace ℝ (Fin 2) × ℝ)

/-- The double cone. -/
private abbrev solidCone : Set DoubleCone :=
  closedBall 0 1

/-- The norm of the double cone. -/
private theorem norm_eq_add (p : DoubleCone) : ‖p‖ = ‖p.fst‖ + |p.snd| := by
  rw [prod_norm_eq_add (by norm_num)]
  simp

/-- The parts of a point of the sphere of the double cone have norms with sum one. -/
private theorem fst_add_abs_snd {p : DoubleCone} (hp : p ∈ sphere (0 : DoubleCone) 1) :
    ‖p.fst‖ + |p.snd| = 1 :=
  (norm_eq_add p).symm.trans (mem_sphere_zero_iff_norm.1 hp)

/-- Two discs with the same rim put on the two halves of the sphere of the double cone give a
one-to-one map. -/
private theorem injOn_halves {X : Type*} [TopologicalSpace X] {f g' : Canon.planeDisc → X}
    (hf : IsEmbedding f) (hg' : IsEmbedding g') (hfg : range f ∩ range g' ⊆ f '' {p | ‖p.1‖ = 1})
    (hfg' : ∀ p, ‖p.1‖ = 1 → g' p = f p) {pt : DoubleCone → Canon.planeDisc}
    (hpt : ∀ p ∈ sphere (0 : DoubleCone) 1, (pt p : EuclideanSpace ℝ (Fin 2)) = p.fst) :
    InjOn (fun p => if p.snd ≤ 0 then f (pt p) else g' (pt p)) (sphere (0 : DoubleCone) 1) := by
  intro p hp q hq e
  have hval : pt p = pt q → p.fst = q.fst ∧ |p.snd| = |q.snd| := fun h => by
    have h1 : p.fst = q.fst := by
      rw [← hpt p hp, ← hpt q hq, h]
    exact ⟨h1, by linarith [fst_add_abs_snd hp, fst_add_abs_snd hq, congrArg (‖·‖) h1]⟩
  -- a point of both discs is on the equator
  have hmix : ∀ a ∈ sphere (0 : DoubleCone) 1, ∀ b ∈ sphere (0 : DoubleCone) 1,
      f (pt a) = g' (pt b) →
      pt a = pt b ∧ a.snd = 0 ∧ b.snd = 0 := by
    intro a ha b hb hab
    obtain ⟨r, hr, hra⟩ := hfg ⟨mem_range_self (pt a), hab ▸ mem_range_self (pt b)⟩
    obtain rfl := hf.injective hra
    have hab' : pt a = pt b := hg'.injective ((hfg' _ hr).trans hab)
    have hn : ‖a.fst‖ = 1 := hpt a ha ▸ hr
    have hn' : ‖b.fst‖ = 1 := hpt b hb ▸ hab' ▸ hr
    exact ⟨hab', abs_eq_zero.1 (by linarith [fst_add_abs_snd ha]),
      abs_eq_zero.1 (by linarith [fst_add_abs_snd hb])⟩
  have hsign : pt p = pt q ∧ (p.snd = q.snd ∨ p.snd * q.snd ≥ 0) := by
    by_cases h : p.snd ≤ 0 <;> by_cases h' : q.snd ≤ 0 <;> simp only [h, h', if_true,
      if_false] at e
    · exact ⟨hf.injective e, .inr (mul_nonneg_of_nonpos_of_nonpos h h')⟩
    · obtain ⟨h1, h2, h3⟩ := hmix p hp q hq e
      exact ⟨h1, .inl (h2.trans h3.symm)⟩
    · obtain ⟨h1, h2, h3⟩ := hmix q hq p hp e.symm
      exact ⟨h1.symm, .inl (h3.trans h2.symm)⟩
    · exact ⟨hg'.injective e, .inr (by nlinarith)⟩
  obtain ⟨h1, h2⟩ := hval hsign.1
  have h3 : p.snd = q.snd := hsign.2.elim id fun h => by
    rcases abs_eq_abs.1 h2 with h4 | h4
    · exact h4
    · nlinarith
  exact ofLp_injective 1 (Prod.ext h1 h3)

/-- The sphere of the double cone carried onto the sphere of the ball, the lower half onto the
given disc. -/
private theorem exists_sphere_map {X : Type*} [TopologicalSpace X] [T2Space X] {W R C : Set X}
    {φ : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X} {f : Canon.planeDisc → X}
    (hφ : IsEmbedding φ) (hφR : φ '' {p | ‖p.1‖ = 1} = W ∩ R) (hf : IsEmbedding f)
    (hfC : f '' {p | ‖p.1‖ = 1} = range f ∩ C) (hDW : range f ⊆ W ∩ R) :
    ∃ θ : DoubleCone → X, ContinuousOn θ (sphere (0 : DoubleCone) 1) ∧
      BijOn θ (sphere (0 : DoubleCone) 1) (W ∩ R) ∧
      (∀ p ∈ sphere (0 : DoubleCone) 1, p.snd ≤ 0 ↔ θ p ∈ range f) ∧
      ∀ p ∈ sphere (0 : DoubleCone) 1, p.snd = 0 ↔ θ p ∈ range f ∩ C := by
  classical
  obtain ⟨g, hg, hgC, hfg, hgun⟩ := Canon.exists_disc_complement hφ hf (hφR ▸ hDW)
  obtain ⟨g', hg', hgr, hfg'⟩ := Canon.exists_disc_eq_on_rim hf hg hgC
  rw [hφR, ← hgr] at hgun
  rw [← hgr] at hfg
  -- the boundary of the double cone goes to the sphere of the ball
  let o : Canon.planeDisc := ⟨0, mem_closedBall_self zero_le_one⟩
  let pt : DoubleCone → Canon.planeDisc := fun p =>
    if h : ‖p.fst‖ ≤ 1 then ⟨p.fst, mem_closedBall_zero_iff.2 h⟩ else o
  have hpt : ∀ p : DoubleCone, ‖p.fst‖ ≤ 1 → (pt p : (EuclideanSpace ℝ (Fin 2))) = p.fst :=
    fun p h => by simp [pt, h]
  let θ : DoubleCone → X := fun p => if p.snd ≤ 0 then f (pt p) else g' (pt p)
  have hSn : ∀ p ∈ sphere (0 : DoubleCone) 1, ‖p.fst‖ + |p.snd| = 1 := fun p =>
    fst_add_abs_snd
  have hle : ∀ p ∈ sphere (0 : DoubleCone) 1, ‖p.fst‖ ≤ 1 := fun p hp => by
    linarith [hSn p hp, abs_nonneg p.snd]
  have hrim : ∀ p ∈ sphere (0 : DoubleCone) 1, p.snd = 0 → f (pt p) = g' (pt p) := fun p hp h => by
    refine (hfg' _ ?_).symm
    rw [hpt p (hle p hp)]
    simpa [h] using hSn p hp
  have hptc : ContinuousOn pt (sphere (0 : DoubleCone) 1) := by
    refine (IsInducing.subtypeVal.continuousOn_iff).2 ?_
    exact (continuous_fst.comp
      (prod_continuous_ofLp 1 (EuclideanSpace ℝ (Fin 2)) ℝ)).continuousOn.congr
      fun p hp => hpt p (hle p hp)
  have hsndc : Continuous fun p : DoubleCone => p.snd :=
    continuous_snd.comp (prod_continuous_ofLp 1 (EuclideanSpace ℝ (Fin 2)) ℝ)
  have hθc : ContinuousOn θ (sphere (0 : DoubleCone) 1) := by
    refine ContinuousOn.if (fun p hp => hrim p hp.1 ?_)
      (hf.continuous.comp_continuousOn (hptc.mono inter_subset_left))
      (hg'.continuous.comp_continuousOn (hptc.mono inter_subset_left))
    exact frontier_le_subset_eq hsndc continuous_const hp.2
  have hsubS : range f ∪ range g' = W ∩ R := hgun
  have hθb : BijOn θ (sphere (0 : DoubleCone) 1) (W ∩ R) := by
    refine ⟨fun p _ => ?_, injOn_halves hf hg' hfg hfg' fun p hp => hpt p (hle p hp),
      fun y hy => ?_⟩
    · rw [← hsubS]
      by_cases h : p.snd ≤ 0 <;> simp [θ, h]
    · rw [← hsubS] at hy
      rcases hy with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · have hz := mem_closedBall_zero_iff.1 z.2
        refine ⟨toLp 1 ((z : (EuclideanSpace ℝ (Fin 2))), ‖(z : (EuclideanSpace ℝ (Fin 2)))‖ - 1),
          ?_, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_eq_add]
          show ‖(z : (EuclideanSpace ℝ (Fin 2)))‖ + |‖(z : (EuclideanSpace ℝ (Fin 2)))‖ - 1| = 1
          rw [abs_of_nonpos (sub_nonpos.2 hz)]
          ring
        · simp [θ, pt, hz]
      · have hz := mem_closedBall_zero_iff.1 z.2
        by_cases h1 : ‖(z : (EuclideanSpace ℝ (Fin 2)))‖ = 1
        · refine ⟨toLp 1 ((z : (EuclideanSpace ℝ (Fin 2))), 0), ?_, ?_⟩
          · rw [mem_sphere_zero_iff_norm, norm_eq_add]
            simp [h1]
          · simp [θ, pt, hz, ← hfg' z h1]
        · refine ⟨toLp 1 ((z : (EuclideanSpace ℝ (Fin 2))), 1 - ‖(z : (EuclideanSpace ℝ (Fin 2)))‖),
            ?_, ?_⟩
          · rw [mem_sphere_zero_iff_norm, norm_eq_add]
            show ‖(z : (EuclideanSpace ℝ (Fin 2)))‖ + |1 - ‖(z : (EuclideanSpace ℝ (Fin 2)))‖| = 1
            rw [abs_of_nonneg (sub_nonneg.2 hz)]
            ring
          · simp [θ, pt, hz, show ¬ 1 - ‖(z : (EuclideanSpace ℝ (Fin 2)))‖ ≤ 0 by
              linarith [lt_of_le_of_ne hz h1]]
  refine ⟨θ, hθc, hθb, fun p hp => ⟨fun h => by simp [θ, h], fun h => ?_⟩, fun p hp => ?_⟩
  · by_contra hpos
    rw [show θ p = g' (pt p) by simp [θ, hpos]] at h
    obtain ⟨r, hr, hrx⟩ := hfg ⟨h, mem_range_self _⟩
    have : r = pt p := hg'.injective ((hfg' r hr).trans hrx)
    have hn1 : ‖p.fst‖ = 1 := hpt _ (hle _ hp) ▸ this ▸ hr
    exact hpos (abs_eq_zero.1 (by linarith [hSn _ hp])).le
  · rw [← hfC]
    constructor
    · intro h
      refine ⟨pt p, ?_, by simp [θ, h]⟩
      show ‖(pt p : (EuclideanSpace ℝ (Fin 2)))‖ = 1
      rw [hpt _ (hle _ hp)]
      simpa [h] using hSn _ hp
    · rintro ⟨r, hr, hrx⟩
      by_cases hneg : p.snd ≤ 0
      · have hrx' : f r = f (pt p) := by simpa [θ, hneg] using hrx
        have hn1 : ‖p.fst‖ = 1 := hpt _ (hle _ hp) ▸ hf.injective hrx' ▸ hr
        exact abs_eq_zero.1 (by linarith [hSn _ hp])
      · have h : f r = g' (pt p) := by simpa [θ, hneg] using hrx
        have : r = pt p := hg'.injective ((hfg' r hr).trans h)
        have hn1 : ‖p.fst‖ = 1 := hpt _ (hle _ hp) ▸ this ▸ hr
        exact abs_eq_zero.1 (by linarith [hSn _ hp])

/-- The double cone is a ball. -/
private theorem isBallPair_solidCone
    (hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ DoubleCone) :
    IsBallPair (EuclideanSpace ℝ (Fin 3)) solidCone (sphere (0 : DoubleCone) 1) := by
  have hfr : frontier solidCone = sphere (0 : DoubleCone) 1 := frontier_closedBall _ one_ne_zero
  have hi : (interior solidCone).Nonempty :=
    ⟨0, interior_mono Subset.rfl (ball_subset_interior_closedBall (mem_ball_self one_pos))⟩
  have h := BallCut.isBallPair_convex (E := EuclideanSpace ℝ (Fin 3)) (K := solidCone)
    (T := sphere (0 : DoubleCone) 1) hdim
    (convex_closedBall 0 1) (isCompact_closedBall 0 1) hi Subset.rfl fun x _ => by rw [hfr]
  have h' := isBallPair_image_of_isEmbedding (e := ((↑) : solidCone → DoubleCone)) .subtypeVal h
  rwa [image_preimage_eq_inter_range, image_preimage_eq_inter_range, Subtype.range_coe,
    inter_self, inter_eq_left.2 sphere_subset_closedBall] at h'

/-- The double cone carried onto the ball, its lower boundary half onto the given disc. -/
private theorem exists_cone_chart {X : Type*} [TopologicalSpace X] [T2Space X] {W R C : Set X}
    {f : Canon.planeDisc → X} (hW : IsBallPair (EuclideanSpace ℝ (Fin 3)) W R) (hf : IsEmbedding f)
    (hfC : f '' {p | ‖p.1‖ = 1} = range f ∩ C) (hDW : range f ⊆ W ∩ R)
    (hmodel : IsBallPair (EuclideanSpace ℝ (Fin 3)) solidCone (sphere (0 : DoubleCone) 1)) :
    ∃ j : solidCone → X, IsEmbedding j ∧ range j = W ∧
      (∀ x : solidCone, j x ∈ R ↔ (x : DoubleCone) ∈ sphere (0 : DoubleCone) 1) ∧
      ∀ x : solidCone, (x : DoubleCone) ∈ sphere (0 : DoubleCone) 1 →
        ((x : DoubleCone).snd ≤ 0 ↔ j x ∈ range f) ∧
        ((x : DoubleCone).snd = 0 ↔ j x ∈ range f ∩ C) := by
  obtain ⟨φ, hφ, hφr, hφR⟩ := exists_isEmbedding_of_isBallPair hW
  obtain ⟨θ, hθc, hθb, hθ0, hθC⟩ := exists_sphere_map hφ hφR hf hfC hDW
  obtain ⟨k, hkc, hkb, hke⟩ := exists_extend_ball hmodel hW
    (by rwa [inter_eq_right.2 sphere_subset_closedBall])
    (by rwa [inter_eq_right.2 sphere_subset_closedBall])
  rw [inter_eq_right.2 sphere_subset_closedBall] at hke
  let j : solidCone → X := fun x => k x
  have hj : IsEmbedding j := by
    have : CompactSpace solidCone := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    exact ((continuousOn_iff_continuous_domRestrict.1 hkc).isClosedEmbedding
      hkb.injOn.injective).isEmbedding
  have hjW : range j = W := (image_eq_range k solidCone).symm.trans hkb.image_eq
  have hjS : ∀ x : solidCone, j x ∈ R ↔ (x : DoubleCone) ∈ sphere (0 : DoubleCone) 1 := by
    refine fun x => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨y, hy, hyx⟩ := hθb.surjOn ⟨hjW ▸ mem_range_self x, h⟩
      rw [← hke hy] at hyx
      exact hkb.injOn (sphere_subset_closedBall hy) x.2 hyx ▸ hy
    · show k x ∈ R
      rw [hke h]
      exact (hθb.mapsTo h).2
  refine ⟨j, hj, hjW, hjS, fun x hx => ?_⟩
  rw [show j x = θ x from hke hx]
  exact ⟨hθ0 _ hx, hθC _ hx⟩

/-- A ball with a disc `D` in its sphere, with rim `C`, is cut by a disc `Δ` with rim `C` into a
ball with sphere `D ∪ Δ` and one with the rest of the sphere and `Δ` as sphere. -/
theorem exists_cut_of_disc {X : Type*} [TopologicalSpace X] [T2Space X] {W R D C : Set X}
    (hW : IsBallPair (EuclideanSpace ℝ (Fin 3)) W R)
    (hD : IsBallPair (EuclideanSpace ℝ (Fin 2)) D C) (hDW : D ⊆ W ∩ R) :
    ∃ Δ W₁ W₂ : Set X, W₁ ∪ W₂ = W ∧ W₁ ∩ W₂ = Δ ∧ Δ ∩ R = D ∩ C ∧
      W₁ ∩ R = D ∧ W₂ ∩ R = (W ∩ R) \ (D \ C) ∧ IsBallPair (EuclideanSpace ℝ (Fin 2)) Δ (D ∩ C) ∧
      IsBallPair (EuclideanSpace ℝ (Fin 3)) W₁ (D ∪ Δ) ∧
      IsBallPair (EuclideanSpace ℝ (Fin 3)) W₂ ((W ∩ R) \ (D \ C) ∪ Δ) := by
  obtain ⟨f, hf, rfl, hfC⟩ := exists_isEmbedding_of_isBallPair hD
  -- the double cone is a ball
  have hfr : frontier solidCone = sphere (0 : DoubleCone) 1 := frontier_closedBall _ one_ne_zero
  have hi : (interior solidCone).Nonempty :=
    ⟨0, interior_mono Subset.rfl (ball_subset_interior_closedBall (mem_ball_self one_pos))⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ DoubleCone := by
    simp [(WithLp.linearEquiv 1 ℝ ((EuclideanSpace ℝ (Fin 2)) × ℝ)).finrank_eq]
  have hdim' : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 = Module.finrank ℝ DoubleCone := by
    rw [← hdim]; simp
  have hmodel := isBallPair_solidCone hdim
  obtain ⟨j, hj, hjW, hjS, hhalf⟩ := exists_cone_chart hW hf hfC hDW hmodel
  let S : Set solidCone := (↑) ⁻¹' frontier solidCone
  let s : DoubleCone →ᵃ[ℝ] ℝ :=
    ((LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
      (WithLp.linearEquiv 1 ℝ ((EuclideanSpace ℝ (Fin 2)) × ℝ)).toLinearMap).toAffineMap
  have hs : ∀ p, s p = p.snd := fun p => rfl
  have hex : ∀ c : ℝ, |c| ≤ 1 → ∃ x ∈ solidCone, s x = c := fun c hc =>
    ⟨toLp 1 (0, c), by rw [mem_closedBall_zero_iff, norm_eq_add]; simpa using hc, rfl⟩
  have hn : ∃ x ∈ solidCone, s x < 0 := (hex (-1) (by simp)).imp fun x h => ⟨h.1, by simp [h.2]⟩
  have hp : ∃ x ∈ solidCone, 0 < s x := (hex 1 (by simp)).imp fun x h => ⟨h.1, by simp [h.2]⟩
  obtain ⟨hlow, -, -⟩ := BallCut.hyperplane_side (f := -s) (E := EuclideanSpace ℝ (Fin 3))
    (A := {x : solidCone | 0 ≤ (-s) x}) (D := {x : solidCone | (-s) x = 0}) (S := S) hdim
    (convex_closedBall 0 1) (isCompact_closedBall 0 1) hi
    (hp.imp fun x h => ⟨h.1, by simpa using h.2⟩) (hn.imp fun x h => ⟨h.1, by simpa using h.2⟩)
    rfl rfl rfl
  obtain ⟨hup, -, -⟩ := BallCut.hyperplane_side (f := s) (E := EuclideanSpace ℝ (Fin 3))
    (A := {x : solidCone | 0 ≤ s x}) (D := {x : solidCone | s x = 0}) (S := S) hdim
    (convex_closedBall 0 1) (isCompact_closedBall 0 1) hi hn hp rfl rfl rfl
  have hmid := BallCut.isBallPair_section (F := EuclideanSpace ℝ (Fin 2)) (f := s) hdim'
    (convex_closedBall 0 1) (isCompact_closedBall 0 1) hi hn hp
  simp only [AffineMap.coe_neg, Pi.neg_apply, neg_nonneg, neg_eq_zero, hs] at hlow
  simp only [hs] at hup hmid
  -- the halves of the sphere
  have hf0 : ∀ x : solidCone, x ∈ S → ((x : DoubleCone).snd ≤ 0 ↔ j x ∈ range f) :=
    fun x hx => (hhalf x (hfr ▸ hx)).1
  have hC0 : ∀ x : solidCone, x ∈ S → ((x : DoubleCone).snd = 0 ↔ j x ∈ range f ∩ C) :=
    fun x hx => (hhalf x (hfr ▸ hx)).2
  have hRj : ∀ x : solidCone, j x ∈ R ↔ x ∈ S := fun x =>
    (hjS x).trans (by show _ ↔ (x : DoubleCone) ∈ frontier solidCone; rw [hfr])
  have hout : ∀ y ∈ W ∩ R, ∃ x : solidCone, x ∈ S ∧ j x = y := fun y hy => by
    obtain ⟨x, rfl⟩ := hjW.superset hy.1
    exact ⟨x, (hRj x).1 hy.2, rfl⟩
  refine ⟨j '' {x | (x : DoubleCone).snd = 0}, j '' {x | (x : DoubleCone).snd ≤ 0},
    j '' {x | 0 ≤ (x : DoubleCone).snd},
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← image_union, ← hjW, ← image_univ]
    exact congrArg _ (eq_univ_of_forall fun x => (le_total (x : DoubleCone).snd 0).imp id id)
  · rw [← image_inter hj.injective]
    exact congrArg _ (Set.ext fun x => (le_antisymm_iff (a := (x : DoubleCone).snd)).symm)
  · ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact (hC0 x ((hRj x).1 hy)).1 hx
    · rintro hy
      obtain ⟨x, hxS, rfl⟩ := hout y (hDW hy.1)
      exact ⟨mem_image_of_mem j ((hC0 x hxS).2 hy), (hRj x).2 hxS⟩
  · ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact (hf0 x ((hRj x).1 hy)).1 hx
    · rintro hy
      obtain ⟨x, hxS, rfl⟩ := hout y (hDW hy)
      exact ⟨mem_image_of_mem j ((hf0 x hxS).2 hy), (hRj x).2 hxS⟩
  · ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨⟨hjW ▸ mem_range_self x, hy⟩, fun h => h.2 ((hC0 x ((hRj x).1 hy)).1
        (le_antisymm ((hf0 x ((hRj x).1 hy)).2 h.1) hx)).2⟩
    · rintro ⟨hy, hn'⟩
      obtain ⟨x, hxS, rfl⟩ := hout y hy
      refine ⟨mem_image_of_mem j ?_, hy.2⟩
      show 0 ≤ (x : DoubleCone).snd
      by_contra h
      refine hn' ⟨(hf0 x hxS).1 (not_le.1 h).le, fun hC' => ?_⟩
      exact h ((hC0 x hxS).2 ⟨(hf0 x hxS).1 (not_le.1 h).le, hC'⟩).ge
  · obtain ⟨a, ha⟩ := isBallPair_image_of_isEmbedding hj hmid
    refine ⟨a, fun y => Iff.trans ?_ (ha y)⟩
    obtain ⟨x, hx, hxy⟩ := y.2
    rw [← hxy, hj.injective.mem_set_image]
    exact ⟨fun h => (hRj x).1 (hDW h.1).2, fun h => (hC0 x h).1 hx⟩
  · obtain ⟨a, ha⟩ := isBallPair_image_of_isEmbedding hj hlow
    refine ⟨a, fun y => Iff.trans ?_ (ha y)⟩
    obtain ⟨x, hx, hxy⟩ := y.2
    rw [← hxy, hj.injective.mem_set_image, mem_union, mem_union, hj.injective.mem_set_image]
    exact or_congr_left' fun _ => ⟨fun h => (hRj x).1 (hDW h).2, fun h => (hf0 x h).1 hx⟩
  · obtain ⟨a, ha⟩ := isBallPair_image_of_isEmbedding hj hup
    refine ⟨a, fun y => Iff.trans ?_ (ha y)⟩
    obtain ⟨x, hx, hxy⟩ := y.2
    rw [← hxy, hj.injective.mem_set_image, mem_union, mem_union, hj.injective.mem_set_image]
    refine or_congr_left' fun hne => ⟨fun h => (hRj x).1 h.1.2, fun h => ?_⟩
    exact ⟨⟨hjW ▸ mem_range_self x, (hRj x).2 h⟩, fun h' =>
      hne (le_antisymm ((hf0 x h).2 h'.1) hx)⟩

end NormalSurfaces
