/-
A square cut along arcs that cross it is a family of squares.
-/
import Canon.Lemmas.Jordan.StripCrossing
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.CutModel
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.ThinRims
import Canon.Other.Proofs.Lemmas.Topology.Plane.Straightening
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Topology.UnitInterval

/-!
# Squares cut along crossing arcs

Disjoint arcs across a square from its left side to its right side have their right ends in the
order of their left ends, as crossing paths meet.  So a homeomorphism of the square that fixes the
frontier carries straight segments to them: both are straightened to the same chords of a disc.
The trapezia between successive segments are the model of the square cut along the arcs.

## Main definitions and results

* `Manifold3.Hyperbolisation.modelSquare`, `Manifold3.Hyperbolisation.squareRim`.
* `Manifold3.Hyperbolisation.IsSpanArc c`: the arc runs across from left to right.
* `Manifold3.Hyperbolisation.exists_rectangle_model`: the model.
-/

open Set Metric Function Topology unitInterval
open scoped ComplexConjugate

noncomputable section

namespace Manifold3.Hyperbolisation

/-- The square with sides from `-1` to `1`. -/
abbrev modelSquare : Type := Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1

/-- The frontier of the square. -/
def squareRim : Set modelSquare := {z | |(z.1 : ℝ)| = 1 ∨ |(z.2 : ℝ)| = 1}

/-- The frontier of the square is thin. -/
theorem isThin_squareRim : IsThin squareRim := isThin_Icc.prod isThin_Icc

/-- An arc across the square, from the left side to the right one. -/
structure IsSpanArc (c : C(I, modelSquare)) : Prop where
  injective : Injective c
  left : ((c 0).1 : ℝ) = -1
  right : ((c 1).1 : ℝ) = 1
  abs_left_lt : |((c 0).2 : ℝ)| < 1
  abs_right_lt : |((c 1).2 : ℝ)| < 1
  inner : ∀ t, c t ∈ squareRim → t = 0 ∨ t = 1

/-- The square as a part of the plane. -/
private def toPlane (z : modelSquare) : ℂ := ⟨z.1, z.2⟩

private theorem continuous_toPlane : Continuous toPlane :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))

private theorem toPlane_injective : Injective toPlane := fun _ _ h =>
  Prod.ext (Subtype.ext (congrArg Complex.re h)) (Subtype.ext (congrArg Complex.im h))

/-- **Crossing arcs keep their order.** -/
theorem IsSpanArc.right_lt {c c' : C(I, modelSquare)} (hc : IsSpanArc c) (hc' : IsSpanArc c')
    (hd : Disjoint (range c) (range c')) (h : (c 0).2 < (c' 0).2) : (c 1).2 < (c' 1).2 := by
  rcases lt_trichotomy (c 1).2 (c' 1).2 with h' | h' | h'
  · exact h'
  · refine absurd (disjoint_left.1 hd (mem_range_self 1) ⟨1, ?_⟩) not_false
    exact Prod.ext (Subtype.ext (hc'.right.trans hc.right.symm)) h'.symm
  exfalso
  set K : Set ℂ := range (toPlane ∘ c') ∪
    ((fun y : ℝ => (⟨-1, y⟩ : ℂ)) '' Icc ((c' 0).2 : ℝ) 1 ∪
      (fun y : ℝ => (⟨1, y⟩ : ℂ)) '' Icc (-1) ((c' 1).2 : ℝ))
  have hv : ∀ a : ℝ, Continuous fun y : ℝ => (⟨a, y⟩ : ℂ) := fun a =>
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hK : IsCompact K := (isCompact_range (continuous_toPlane.comp c'.continuous)).union
    ((isCompact_Icc.image (hv _)).union (isCompact_Icc.image (hv _)))
  have hKc : IsPreconnected K := by
    have h0 : toPlane (c' 0) = ⟨-1, (c' 0).2⟩ := Complex.ext hc'.left rfl
    have h1 : toPlane (c' 1) = ⟨1, (c' 1).2⟩ := Complex.ext hc'.right rfl
    rw [show K = range (toPlane ∘ c') ∪ (fun y : ℝ => (⟨-1, y⟩ : ℂ)) '' Icc ((c' 0).2 : ℝ) 1 ∪
      (fun y : ℝ => (⟨1, y⟩ : ℂ)) '' Icc (-1) ((c' 1).2 : ℝ) from (union_assoc _ _ _).symm]
    exact IsPreconnected.union (toPlane (c' 1)) (Or.inl (mem_range_self 1))
      ⟨_, right_mem_Icc.2 (c' 1).2.2.1, h1.symm⟩
      (IsPreconnected.union (toPlane (c' 0)) (mem_range_self 0)
        ⟨_, left_mem_Icc.2 (c' 0).2.2.2, h0.symm⟩
        (isPreconnected_range (continuous_toPlane.comp c'.continuous))
        (isPreconnected_Icc.image _ (hv _).continuousOn))
      (isPreconnected_Icc.image _ (hv _).continuousOn)
  have hdK : Disjoint (range (toPlane ∘ c)) K := by
    rw [disjoint_left]
    rintro _ ⟨t, rfl⟩ (⟨s, hs⟩ | ⟨y, hy, he⟩ | ⟨y, hy, he⟩)
    · exact disjoint_left.1 hd (mem_range_self t) ⟨s, toPlane_injective hs⟩
    · have hre : ((c t).1 : ℝ) = -1 := (congrArg Complex.re he).symm
      rcases hc.inner t (Or.inl (by simp [hre])) with rfl | rfl
      · have : y = ((c 0).2 : ℝ) := congrArg Complex.im he
        exact (not_le.2 (show ((c 0).2 : ℝ) < (c' 0).2 from h)) (this ▸ hy.1)
      · linarith [hc.right]
    · have hre : ((c t).1 : ℝ) = 1 := (congrArg Complex.re he).symm
      rcases hc.inner t (Or.inl (by simp [hre])) with rfl | rfl
      · linarith [hc.left]
      · have : y = ((c 1).2 : ℝ) := congrArg Complex.im he
        exact (not_le.2 (show ((c' 1).2 : ℝ) < (c 1).2 from h')) (this ▸ hy.2)
  obtain ⟨δ, hδ, hδK⟩ := (isCompact_range (continuous_toPlane.comp c.continuous)
    ).exists_cthickening_subset_open hK.isClosed.isOpen_compl hdK.subset_compl_right
  let γ : ℝ → ℂ := fun s =>
    toPlane (c (projIcc 0 1 zero_le_one s)) + ((δ * (2 * s - 1) : ℝ) : ℂ)
  have hγ : Continuous γ :=
    (continuous_toPlane.comp (c.continuous.comp continuous_projIcc)).add (by fun_prop)
  have hγmem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ Kᶜ := fun s hs => by
    refine hδK (mem_cthickening_of_dist_le _ (toPlane (c (projIcc 0 1 zero_le_one s))) δ _
      (mem_range_self _) ?_)
    simp only [γ, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hre : ∀ z ∈ K, -1 ≤ z.re ∧ z.re ≤ 1 := by
    rintro _ (⟨s, rfl⟩ | ⟨y, -, rfl⟩ | ⟨y, -, rfl⟩)
    exacts [(c' s).1.2, ⟨le_rfl, by norm_num⟩, ⟨by norm_num, le_rfl⟩]
  obtain ⟨_, ⟨s, hs, rfl⟩, hsK⟩ := Jordan.inter_nonempty_of_crossing hK hKc hγ.continuousOn
    (b := -1) (t := 1) (p := ⟨1, -1⟩) (q := ⟨-1, 1⟩)
    (Or.inr (Or.inr ⟨-1, left_mem_Icc.2 (c' 1).2.2.1, rfl⟩)) rfl
    (Or.inr (Or.inl ⟨1, right_mem_Icc.2 (c' 0).2.2.2, rfl⟩)) rfl
    (fun s _ => by
      simp only [γ, toPlane, Complex.add_im, Complex.ofReal_im, add_zero]
      exact (c (projIcc 0 1 zero_le_one s)).2.2)
    (fun z hz => by
      have := (hre z hz).1
      simp only [γ, toPlane, projIcc_left, Complex.add_re, Complex.ofReal_re]
      rw [show (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = 0 from rfl, hc.left]
      linarith)
    fun z hz => by
      have := (hre z hz).2
      simp only [γ, toPlane, projIcc_right, Complex.add_re, Complex.ofReal_re]
      rw [show (⟨1, right_mem_Icc.2 zero_le_one⟩ : I) = 1 from rfl, hc.right]
      linarith
  exact hγmem s hs hsK

variable {ι : Type} {c : ι → C(I, modelSquare)}

/-- The straight arc between heights on the two sides. -/
private def straightArc (a b : Icc (-1 : ℝ) 1) : C(I, modelSquare) where
  toFun t := (⟨2 * t - 1, by linarith [t.2.1], by linarith [t.2.2]⟩,
    ⟨(1 - t) * a + t * b, (convex_Icc (-1 : ℝ) 1) a.2 b.2 (by linarith [t.2.2]) t.2.1 (by ring)⟩)
  continuous_toFun := by fun_prop

private theorem isSpanArc_straightArc {a b : Icc (-1 : ℝ) 1} (ha : |(a : ℝ)| < 1)
    (hb : |(b : ℝ)| < 1) : IsSpanArc (straightArc a b) where
  injective s t h := by
    have : (2 * s - 1 : ℝ) = 2 * t - 1 := congrArg (fun z : modelSquare => (z.1 : ℝ)) h
    exact Subtype.ext (by linarith)
  left := by simp [straightArc]
  right := by show (2 * (1 : ℝ) - 1) = 1; norm_num
  abs_left_lt := by simpa [straightArc] using ha
  abs_right_lt := by simpa [straightArc] using hb
  inner t ht := by
    rcases ht with ht | ht
    · rcases (abs_eq zero_le_one).1 (show |(2 * (t : ℝ) - 1)| = 1 from ht) with h | h
      · exact Or.inr (Subtype.ext (show (t : ℝ) = 1 by linarith))
      · exact Or.inl (Subtype.ext (show (t : ℝ) = 0 by linarith))
    · have h : |(1 - t : ℝ) * a + t * b| = 1 := ht
      rcases t.2.2.eq_or_lt with h1 | h1
      · exact Or.inr (Subtype.ext h1)
      refine absurd h (ne_of_lt ?_)
      rw [abs_lt] at ha hb ⊢
      constructor <;>
        nlinarith [t.2.1, mul_lt_mul_of_pos_left ha.1 (sub_pos.2 h1),
          mul_lt_mul_of_pos_left ha.2 (sub_pos.2 h1), mul_le_mul_of_nonneg_left hb.1.le t.2.1,
          mul_le_mul_of_nonneg_left hb.2.le t.2.1]

/-- **Crossing arcs are straightened**, by a homeomorphism that fixes the frontier. -/
private theorem exists_straightened [Finite ι] (hc : ∀ i, IsSpanArc (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    ∃ θ : modelSquare ≃ₜ modelSquare, (∀ z ∈ squareRim, θ z = z) ∧
      ∀ i, θ '' range (straightArc (c i 0).2 (c i 1).2) = range (c i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set A : Set ℂ := Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1
  have hA : A = range toPlane := Subset.antisymm
    (fun z hz => ⟨(⟨z.re, hz.1⟩, ⟨z.im, hz.2⟩), Complex.ext rfl rfl⟩)
    (range_subset_iff.2 fun z => ⟨z.1.2, z.2.2⟩)
  have hAc : IsCompact A := hA ▸ isCompact_range continuous_toPlane
  have hint : interior A = Ioo (-1 : ℝ) 1 ×ℂ Ioo (-1 : ℝ) 1 := by
    rw [Complex.interior_reProdIm, interior_Icc]
  have hconv : Convex ℝ A :=
    ((convex_Icc (-1 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Icc (-1 : ℝ) 1).linear_preimage Complex.imLm)
  obtain ⟨h, hi, hcl, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv
    (hint ▸ ⟨0, by norm_num, by norm_num⟩) hAc.isBounded
  rw [hAc.isClosed.closure_eq] at hcl
  let ρ : modelSquare → ℂ := fun z => h (toPlane z)
  have hρc : Continuous ρ := h.continuous.comp continuous_toPlane
  have hρi : Injective ρ := h.injective.comp toPlane_injective
  have hρr : range ρ = closedBall 0 1 := by rw [← hcl, hA, ← range_comp]; rfl
  have hρ1 : ∀ z, ‖ρ z‖ = 1 ↔ z ∈ squareRim := fun z => by
    have hball : ρ z ∈ ball (0 : ℂ) 1 ↔ z ∉ squareRim := by
      rw [← hi, h.injective.mem_set_image, hint]
      show ((z.1 : ℝ) ∈ Ioo (-1 : ℝ) 1 ∧ (z.2 : ℝ) ∈ Ioo (-1 : ℝ) 1) ↔ _
      rw [mem_Ioo, mem_Ioo, ← abs_lt, ← abs_lt]
      show _ ↔ ¬ (_ ∨ _)
      rw [not_or]
      exact ⟨fun h => ⟨h.1.ne, h.2.ne⟩,
        fun h => ⟨(abs_le.2 z.1.2).lt_of_ne h.1, (abs_le.2 z.2.2).lt_of_ne h.2⟩⟩
    rw [mem_ball_zero_iff] at hball
    have hle : ‖ρ z‖ ≤ 1 := mem_closedBall_zero_iff.1 (hρr ▸ mem_range_self z)
    exact ⟨fun h1 => by_contra fun hz => (hball.2 hz).ne h1,
      fun hz => hle.antisymm (not_lt.1 fun hlt => hball.1 hlt hz)⟩
  -- both families are straightened to the same chords
  let e : C(I, modelSquare) → ℝ → ℂ := fun c s => ρ (c (projIcc 0 1 zero_le_one s))
  have he : ∀ {c : C(I, modelSquare)}, IsSpanArc c → Canon.IsCrosscut (e c) := fun {c} hc =>
    { continuousOn := (hρc.comp (c.continuous.comp continuous_projIcc)).continuousOn
      injOn := fun s hs t ht hst => by
        simpa [projIcc_of_mem _ hs, projIcc_of_mem _ ht] using hc.injective (hρi hst)
      norm_zero := (hρ1 _).2 (Or.inl (by simp [hc.left]))
      norm_one := (hρ1 _).2 (Or.inl (by simp [hc.right]))
      norm_lt := fun t ht => by
        refine (mem_closedBall_zero_iff.1 (hρr ▸ mem_range_self _)).lt_of_ne fun h1 => ?_
        rcases hc.inner _ ((hρ1 _).1 h1) with h' | h' <;>
          simp [projIcc_of_mem _ (Ioo_subset_Icc_self ht), Subtype.ext_iff] at h' <;>
          linarith [ht.1, ht.2] }
  have hst : ∀ i, IsSpanArc (straightArc (c i 0).2 (c i 1).2) := fun i =>
    isSpanArc_straightArc (hc i).abs_left_lt (hc i).abs_right_lt
  have himg : ∀ c : C(I, modelSquare), e c '' Icc 0 1 = ρ '' range c := fun c => by
    rw [← range_comp]
    exact Subset.antisymm (image_subset_iff.2 fun s _ => ⟨_, rfl⟩)
      (range_subset_iff.2 fun t => ⟨t, t.2, by simp [e]⟩)
  have hends : ∀ i, e (c i) 0 = e (straightArc (c i 0).2 (c i 1).2) 0 ∧
      e (c i) 1 = e (straightArc (c i 0).2 (c i 1).2) 1 := fun i => by
    refine ⟨congrArg ρ (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)),
      congrArg ρ (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
    · simp [straightArc, (hc i).left]
    · simp [straightArc]
    · simp [straightArc, (hc i).right]; norm_num
    · simp [straightArc]
  have hd' : Pairwise fun i j =>
      Disjoint (range (straightArc (c i 0).2 (c i 1).2))
        (range (straightArc (c j 0).2 (c j 1).2)) := fun i j hij => by
    wlog hlt : (c i 0).2 < (c j 0).2 generalizing i j with H
    · refine (H j i hij.symm (lt_of_le_of_ne (not_lt.1 hlt) fun he => ?_)).symm
      exact disjoint_left.1 (hd hij) (mem_range_self 0)
        ⟨0, Prod.ext (Subtype.ext ((hc j).left.trans (hc i).left.symm)) he⟩
    have hr : ((c i 1).2 : ℝ) < (c j 1).2 := (hc i).right_lt (hc j) (hd hij) hlt
    rw [disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ht
    have hst : (2 * t - 1 : ℝ) = 2 * s - 1 := congrArg Subtype.val h1
    obtain rfl : t = s := Subtype.ext (by linarith)
    have h2' : (1 - t : ℝ) * (c j 0).2 + t * (c j 1).2 = (1 - t) * (c i 0).2 + t * (c i 1).2 :=
      congrArg Subtype.val h2
    rcases t.2.2.eq_or_lt with h' | h'
    · rw [h'] at h2'; linarith
    · nlinarith [mul_lt_mul_of_pos_left (show ((c i 0).2 : ℝ) < (c j 0).2 from hlt) (sub_pos.2 h'),
        mul_le_mul_of_nonneg_left hr.le t.2.1]
  have hne : ∀ d : ι → C(I, modelSquare), (∀ i, IsSpanArc (d i)) →
      Pairwise (fun i j => Disjoint (range (d i)) (range (d j))) →
      ∃ G, Canon.IsDiscAut G ∧ ∀ i, G '' segment ℝ (e (d i) 0) (e (d i) 1) = ρ '' range (d i) := by
    intro d hs hdd
    have hdI : ∀ i j, i ≠ j → Disjoint (e (d i) '' Icc 0 1) (e (d j) '' Icc 0 1) := fun i j hij => by
      rw [himg, himg]
      exact (disjoint_image_iff hρi).2 (hdd hij)
    obtain ⟨G, hG, hGe⟩ := Canon.exists_straighten_crosscuts Finset.univ (fun i _ => he (hs i))
      (fun i _ j _ hij => (hdI i j hij).mono (image_mono Ioo_subset_Icc_self)
        (image_mono Ioo_subset_Icc_self)) fun i _ j _ hij h => by
      refine disjoint_left.1 (hdI i j hij) (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)) ?_
      rcases (h ▸ mem_insert _ _ : e (d i) 0 ∈ ({e (d j) 0, e (d j) 1} : Set ℂ)) with h' | h' <;>
        rw [h']
      exacts [mem_image_of_mem _ (left_mem_Icc.2 zero_le_one),
        mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)]
    refine ⟨G, hG, fun i => ?_⟩
    rw [← himg, ← insert_endpoints_openSegment, image_insert_eq, image_insert_eq,
      hGe i (Finset.mem_univ i), hG.apply_eq _ (he (hs i)).norm_zero,
      hG.apply_eq _ (he (hs i)).norm_one,
      show Icc (0 : ℝ) 1 = insert 0 (insert 1 (Ioo 0 1)) by
        rw [Ioo_insert_right zero_lt_one, Ioc_insert_left zero_le_one],
      image_insert_eq, image_insert_eq]
  obtain ⟨G, hG, hGc⟩ := hne c hc hd
  obtain ⟨G', hG', hGs⟩ := hne _ hst hd'
  have hD : Canon.IsDiscAut (G ∘ invFunOn G' (closedBall 0 1)) := hG.comp hG'.symm
  have hmem : ∀ z, (G ∘ invFunOn G' (closedBall 0 1)) (ρ z) ∈ range ρ := fun z => by
    rw [hρr]
    exact hD.mapsTo (hρr ▸ mem_range_self z)
  choose θ hθ using hmem
  have hθc : Continuous θ := by
    have h1 : Continuous fun z => ρ (θ z) :=
      (hD.continuousOn.comp_continuous hρc fun z => hρr ▸ mem_range_self z).congr fun z => (hθ z).symm
    exact (hρc.isClosedEmbedding hρi).isInducing.continuous_iff.2 h1
  have hθb : Bijective θ := by
    refine ⟨fun z w hzw => hρi (hD.injOn (hρr ▸ mem_range_self z) (hρr ▸ mem_range_self w)
      (by rw [← hθ, ← hθ, hzw])), fun w => ?_⟩
    obtain ⟨x, hx, hxe⟩ := hD.image_eq.ge (hρr ▸ mem_range_self w)
    obtain ⟨z, rfl⟩ := hρr.ge hx
    exact ⟨z, hρi ((hθ z).trans hxe)⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective θ hθb) hθc,
    fun z hz => hρi ((hθ z).trans (hD.apply_eq _ ((hρ1 z).2 hz))), fun i => ?_⟩
  show θ '' _ = _
  refine hρi.image_injective ?_
  rw [← image_comp, show ρ ∘ θ = (G ∘ invFunOn G' (closedBall 0 1)) ∘ ρ from funext hθ, image_comp,
    ← hGs i, ← hGc i, (hends i).1, (hends i).2, ← image_comp]
  refine image_congr fun x hx => ?_
  have hx1 : x ∈ closedBall (0 : ℂ) 1 := (convex_closedBall _ _).segment_subset
    (mem_closedBall_zero_iff.2 (he (hst i)).norm_zero.le)
    (mem_closedBall_zero_iff.2 (he (hst i)).norm_one.le) hx
  rw [comp_apply, comp_apply, hG'.symm_apply (mem_closedBall_zero_iff.1 hx1)]

/-- Heights extended by the two edges stay increasing. -/
private theorem strictMono_pad {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a)
    (h : ∀ i, |a i| < 1) : StrictMono (Fin.cons (-1) (Fin.snoc a 1) : Fin (n + 2) → ℝ) := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  rw [Fin.cons_succ]
  induction i using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, Fin.cons_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Fin.snoc]
    · rw [show (0 : Fin (n + 1)) = Fin.castSucc ⟨0, hn⟩ from rfl, Fin.snoc_castSucc]
      exact (abs_lt.1 (h _)).1
  | succ j =>
    rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.snoc_castSucc]
    rcases Fin.eq_castSucc_or_eq_last j.succ with ⟨l, hl⟩ | hl
    · rw [hl, Fin.snoc_castSucc]
      refine ha (Fin.lt_def.2 ?_)
      have := congrArg Fin.val hl
      simp only [Fin.val_succ, Fin.val_castSucc] at this
      omega
    · rw [hl, Fin.snoc_last]
      exact (abs_lt.1 (h _)).2

/-- **The trapezia between straight arcs.** -/
private theorem exists_strips_model {n : ℕ} {a b : Fin n → Icc (-1 : ℝ) 1}
    (ha : StrictMono a) (hb : StrictMono b) (ha1 : ∀ i, |(a i : ℝ)| < 1)
    (hb1 : ∀ i, |(b i : ℝ)| < 1) :
    ∃ f : (Σ _ : Fin (n + 1), modelSquare) → modelSquare,
      IsCutMap f (⋃ i, range (straightArc (a i) (b i))) ∧
      ∀ z, (|((f z).1 : ℝ)| = 1 ↔ |(z.2.1 : ℝ)| = 1) ∧
        ((f z ∈ squareRim ∨ f z ∈ ⋃ i, range (straightArc (a i) (b i))) ↔ z.2 ∈ squareRim) := by
  classical
  set A : Fin (n + 2) → ℝ := Fin.cons (-1) (Fin.snoc (fun i => (a i : ℝ)) 1)
  set B : Fin (n + 2) → ℝ := Fin.cons (-1) (Fin.snoc (fun i => (b i : ℝ)) 1)
  let e : Fin (n + 2) → Icc (-1 : ℝ) 1 → ℝ := fun k x =>
    (1 - x) / 2 * A k + (1 + x) / 2 * B k
  have hA : StrictMono A := strictMono_pad (fun i j h => ha h) ha1
  have hB : StrictMono B := strictMono_pad (fun i j h => hb h) hb1
  have he : ∀ x, StrictMono fun k => e k x := fun x i j hij => by
    have := hA hij
    have := hB hij
    rcases x.2.1.eq_or_lt with h | h
    · show e i x < e j x
      simp only [e, ← h]
      linarith
    · show e i x < e j x
      simp only [e]
      nlinarith [mul_le_mul_of_nonneg_left (hA hij).le (show (0 : ℝ) ≤ (1 - x) / 2 by
        linarith [x.2.2]), mul_lt_mul_of_pos_left (hB hij) (show (0 : ℝ) < (1 + x) / 2 by linarith)]
  have he0 : ∀ x, e 0 x = -1 := fun x => by simp only [e, A, B, Fin.cons_zero]; ring
  have hel : ∀ x, e (Fin.last _) x = 1 := fun x => by
    simp only [e, A, B, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
    ring
  have hcont : ∀ k, Continuous (e k) := fun k => by fun_prop
  let v : Fin (n + 1) → modelSquare → ℝ := fun k z =>
    (1 - z.2) / 2 * e k.castSucc z.1 + (1 + z.2) / 2 * e k.succ z.1
  have hv : ∀ k z, e k.castSucc z.1 ≤ v k z ∧ v k z ≤ e k.succ z.1 := fun k z => by
    have hlt : e k.castSucc z.1 < e k.succ z.1 := he z.1 Fin.castSucc_lt_succ
    constructor <;> simp only [v] <;> nlinarith [z.2.2.1, z.2.2.2]
  have hvm : ∀ k z, v k z ∈ Icc (-1 : ℝ) 1 := fun k z =>
    ⟨(he0 z.1).ge.trans (((he z.1).monotone (Fin.zero_le _)).trans (hv k z).1),
      ((hv k z).2.trans ((he z.1).monotone (Fin.le_last _))).trans (hel z.1).le⟩
  have hbot : ∀ k z, v k z = e k.castSucc z.1 ↔ (z.2 : ℝ) = -1 := fun k z => by
    have hlt : e k.castSucc z.1 < e k.succ z.1 := he z.1 Fin.castSucc_lt_succ
    refine ⟨fun h => ?_, fun h => by simp only [v, h]; ring⟩
    simp only [v] at h
    nlinarith
  have htop : ∀ k z, v k z = e k.succ z.1 ↔ (z.2 : ℝ) = 1 := fun k z => by
    have hlt : e k.castSucc z.1 < e k.succ z.1 := he z.1 Fin.castSucc_lt_succ
    refine ⟨fun h => ?_, fun h => by simp only [v, h]; ring⟩
    simp only [v] at h
    nlinarith
  let f : (Σ _ : Fin (n + 1), modelSquare) → modelSquare := fun z =>
    (z.2.1, ⟨v z.1 z.2, hvm _ _⟩)
  have harc : ∀ z : modelSquare, (z ∈ ⋃ i, range (straightArc (a i) (b i))) ↔
      ∃ i : Fin n, (z.2 : ℝ) = e i.castSucc.succ z.1 := fun z => by
    simp only [mem_iUnion, e, A, B, Fin.cons_succ, Fin.snoc_castSucc]
    refine exists_congr fun i => ⟨?_, fun h => ?_⟩
    · rintro ⟨t, rfl⟩
      show (1 - t : ℝ) * a i + t * b i = _
      simp only [straightArc, ContinuousMap.coe_mk]
      ring
    · refine ⟨⟨((z.1 : ℝ) + 1) / 2, by constructor <;> linarith [z.1.2.1, z.1.2.2]⟩,
        Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
      · simp only [straightArc, ContinuousMap.coe_mk]; ring
      · simp only [straightArc, ContinuousMap.coe_mk]; rw [h]; ring
  -- two strips at one point are neighbours there
  have hmeet : ∀ j k z w, f ⟨j, z⟩ = f ⟨k, w⟩ → j < k → (j : ℕ) + 1 = k ∧ (z.2 : ℝ) = 1 ∧
      (w.2 : ℝ) = -1 := fun j k z w h hjk => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have hx : z.1 = w.1 := h1
    have hval : v j z = v k w := congrArg Subtype.val h2
    have hle : j.succ ≤ k.castSucc := Fin.succ_le_castSucc_iff.2 hjk
    have hmid := (he z.1).monotone hle
    have h3 := (hv k w).1
    rw [← hx] at h3
    have heq : e j.succ z.1 = e k.castSucc z.1 := le_antisymm hmid (by
      linarith [(hv j z).2])
    refine ⟨by simpa [Fin.ext_iff] using (he z.1).injective heq, (htop j z).1 ?_, (hbot k w).1 ?_⟩
    · linarith [(hv j z).2]
    · rw [← hx]; linarith [(hv j z).2]
  have hsame : ∀ k z w, f ⟨k, z⟩ = f ⟨k, w⟩ → z = w := fun k z w h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have hx : z.1 = w.1 := h1
    have hval : v k z = v k w := congrArg Subtype.val h2
    have hlt : e k.castSucc z.1 < e k.succ z.1 := he z.1 Fin.castSucc_lt_succ
    simp only [v, ← hx] at hval
    exact Prod.ext hx (Subtype.ext (by nlinarith))
  have honto : ∀ k (x : Icc (-1 : ℝ) 1) (y : ℝ), e k.castSucc x ≤ y → y ≤ e k.succ x →
      ∃ z : modelSquare, z.1 = x ∧ v k z = y := fun k x y h1 h2 => by
    have hlt : e k.castSucc x < e k.succ x := he x Fin.castSucc_lt_succ
    have hpos := sub_pos.2 hlt
    refine ⟨(x, ⟨(2 * y - e k.castSucc x - e k.succ x) / (e k.succ x - e k.castSucc x), ?_, ?_⟩),
      rfl, ?_⟩
    · rw [le_div_iff₀ hpos]; linarith
    · rw [div_le_one hpos]; linarith
    · simp only [v]; field_simp; ring
  refine ⟨f, ⟨?_, fun r => ?_, fun z hz w hw h => ?_, fun r hr => ?_⟩, fun z => ⟨Iff.rfl, ?_⟩⟩
  · refine continuous_sigma fun k => continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    simp only [v, e]
    fun_prop
  · have hne : (Finset.univ.filter fun k : Fin (n + 1) => e k.castSucc r.1 ≤ r.2).Nonempty :=
      ⟨0, by simp [he0, r.2.2.1]⟩
    set k := Finset.max' _ hne
    have hk : e k.castSucc r.1 ≤ r.2 := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
    have hk' : (r.2 : ℝ) ≤ e k.succ r.1 := by
      by_contra! hlt
      induction hkl : k using Fin.lastCases with
      | last =>
        rw [hkl, Fin.succ_last, hel] at hlt
        linarith [r.2.2.2]
      | cast l =>
        have hle : l.succ ≤ k := Finset.le_max' _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          rw [← Fin.succ_castSucc, ← hkl]; exact hlt.le⟩)
        rw [hkl] at hle
        exact absurd hle (not_le.2 Fin.castSucc_lt_succ)
    obtain ⟨z, hz, hzv⟩ := honto k r.1 r.2 hk hk'
    exact ⟨⟨k, z⟩, Prod.ext hz (Subtype.ext hzv)⟩
  · obtain ⟨j, z⟩ := z
    obtain ⟨k, w⟩ := w
    wlog hjk : j ≤ k generalizing j k z w with H
    · exact (H k w hw j z hz h.symm (le_of_not_ge hjk)).symm
    rcases hjk.eq_or_lt with rfl | hlt
    · rw [hsame j z w h]
    · obtain ⟨hs, hz1, -⟩ := hmeet j k z w h hlt
      refine absurd ((harc _).2 ⟨⟨j, by omega⟩, ?_⟩) hz
      show v j z = e _ z.1
      rw [(htop j z).2 hz1]
      congr 1
  · obtain ⟨i, hi⟩ := (harc r).1 hr
    obtain ⟨z₀, hz₀, hv₀⟩ := honto i.castSucc r.1 r.2
      (hi ▸ ((he r.1) Fin.castSucc_lt_succ).le) hi.le
    obtain ⟨z₁, hz₁, hv₁⟩ := honto i.succ r.1 r.2
      (by rw [← Fin.succ_castSucc]; exact hi.ge)
      (hi ▸ by rw [Fin.succ_castSucc]; exact ((he r.1) Fin.castSucc_lt_succ).le)
    have e₀ : f ⟨i.castSucc, z₀⟩ = r := Prod.ext hz₀ (Subtype.ext hv₀)
    have e₁ : f ⟨i.succ, z₁⟩ = r := Prod.ext hz₁ (Subtype.ext hv₁)
    refine ⟨⟨i.castSucc, z₀⟩, ⟨i.succ, z₁⟩, fun h => ?_, Subset.antisymm (fun w hw => ?_) ?_⟩
    · exact absurd (congrArg Sigma.fst h) Fin.castSucc_lt_succ.ne
    · obtain ⟨k, w⟩ := w
      rcases lt_trichotomy k i.castSucc with hk | rfl | hk
      · obtain ⟨-, -, hb⟩ := hmeet k i.castSucc w z₀ (hw.trans e₀.symm) hk
        have := (hbot i.castSucc z₀).2 hb
        rw [hv₀, hz₀, hi] at this
        exact absurd ((he r.1).injective this) Fin.castSucc_lt_succ.ne'
      · exact Or.inl (by rw [hsame _ w z₀ (hw.trans e₀.symm)])
      · rcases (Fin.castSucc_lt_iff_succ_le.1 hk).eq_or_lt with rfl | hk'
        · exact Or.inr (by rw [hsame _ w z₁ (hw.trans e₁.symm)]; rfl)
        · obtain ⟨hs, -, -⟩ := hmeet i.castSucc k z₀ w (e₀.trans hw.symm) hk
          simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hk' hs
          omega
    · rintro w (rfl | rfl)
      exacts [e₀, e₁]
  · obtain ⟨k, w⟩ := z
    rw [harc]
    show ((|(w.1 : ℝ)| = 1 ∨ |v k w| = 1) ∨ ∃ i : Fin n, v k w = e i.castSucc.succ w.1) ↔
      |(w.1 : ℝ)| = 1 ∨ |(w.2 : ℝ)| = 1
    have hend : ∀ i : Fin (n + 2), v k w = e i w.1 → |(w.2 : ℝ)| = 1 := fun i h => by
      rcases lt_or_ge k.castSucc i with hlt | hle
      · have := (he w.1).monotone (Fin.castSucc_lt_iff_succ_le.1 hlt)
        rw [(htop k w).1 (le_antisymm (hv k w).2 (h ▸ this))]
        norm_num
      · have := (he w.1).monotone hle
        rw [(hbot k w).1 (le_antisymm (h ▸ this) (hv k w).1)]
        norm_num
    constructor
    · rintro ((h | h) | ⟨i, h⟩)
      · exact Or.inl h
      · rcases (abs_eq zero_le_one).1 h with h | h
        · exact Or.inr (hend _ (h.trans (hel w.1).symm))
        · exact Or.inr (hend _ (h.trans (he0 w.1).symm))
      · exact Or.inr (hend _ h)
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      rcases (abs_eq zero_le_one).1 h with h | h
      · have h' := (htop k w).2 h
        induction k using Fin.lastCases with
        | last => exact Or.inl (Or.inr (by rw [h', Fin.succ_last, hel]; norm_num))
        | cast l => exact Or.inr ⟨l, h'⟩
      · have h' := (hbot k w).2 h
        induction k using Fin.cases with
        | zero => exact Or.inl (Or.inr (by rw [h', Fin.castSucc_zero, he0]; norm_num))
        | succ l => exact Or.inr ⟨l, by rw [h', Fin.succ_castSucc]⟩

/-- **The model of a square cut along arcs across it.** -/
theorem exists_rectangle_model [Finite ι] (hc : ∀ i, IsSpanArc (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    ∃ (n : ℕ) (f : (Σ _ : Fin (n + 1), modelSquare) → modelSquare),
      IsCutMap f (⋃ i, range (c i)) ∧
      ∀ z, (|((f z).1 : ℝ)| = 1 ↔ |(z.2.1 : ℝ)| = 1) ∧
        ((f z ∈ squareRim ∨ f z ∈ ⋃ i, range (c i)) ↔ z.2 ∈ squareRim) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hinj : Injective fun i => (c i 0).2 := fun i j h => by
    by_contra hij
    exact disjoint_left.1 (hd hij) (mem_range_self 0)
      ⟨0, Prod.ext (Subtype.ext ((hc j).left.trans (hc i).left.symm)) h.symm⟩
  let _ : LinearOrder ι := LinearOrder.lift' _ hinj
  obtain ⟨ord⟩ : Nonempty (Fin (Fintype.card ι) ≃o ι) := ⟨monoEquivOfFin ι rfl⟩
  have ha : StrictMono fun k => (c (ord k) 0).2 := fun j k hjk => ord.strictMono hjk
  have hb : StrictMono fun k => (c (ord k) 1).2 := fun j k hjk =>
    (hc (ord j)).right_lt (hc (ord k)) (hd (ord.strictMono hjk).ne) (ha hjk)
  obtain ⟨f, hf, hfb⟩ := exists_strips_model ha hb (fun k => (hc (ord k)).abs_left_lt)
    fun k => (hc (ord k)).abs_right_lt
  obtain ⟨θ, hθ, hθc⟩ := exists_straightened hc hd
  have himg : θ '' (⋃ k, range (straightArc (c (ord k) 0).2 (c (ord k) 1).2)) = ⋃ i, range (c i) := by
    simp only [image_iUnion, hθc]
    exact ord.surjective.iUnion_comp fun i => range (c i)
  refine ⟨_, θ ∘ f, ⟨θ.continuous.comp hf.continuous, θ.surjective.comp hf.surjective,
    fun z hz w hw h => hf.injOn (fun h' => hz (himg.le (mem_image_of_mem θ h')))
      (fun h' => hw (himg.le (mem_image_of_mem θ h'))) (θ.injective h), fun r hr => ?_⟩,
    fun z => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := himg.ge hr
    obtain ⟨a, b, hab, hfib⟩ := hf.pair s hs
    refine ⟨a, b, hab, ?_⟩
    rw [preimage_comp, ← hfib]
    congr 1
    ext x
    exact θ.injective.eq_iff
  · have hrim : θ (f z) ∈ squareRim ↔ f z ∈ squareRim :=
      ⟨fun h => (θ.injective (hθ _ h)).symm ▸ h, fun h => (hθ _ h).symm ▸ h⟩
    refine ⟨?_, ?_⟩
    · rw [← (hfb z).1, comp_apply]
      exact ⟨fun h => by rwa [θ.injective (hθ _ (Or.inl h))] at h,
        fun h => by rwa [hθ _ (Or.inl h)]⟩
    · rw [← (hfb z).2, comp_apply, hrim, ← himg, θ.injective.mem_set_image]

end Manifold3.Hyperbolisation
