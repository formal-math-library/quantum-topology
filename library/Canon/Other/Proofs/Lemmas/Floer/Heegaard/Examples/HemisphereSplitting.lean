import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.DiscSystem
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.SphereDiagram
import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody

/-!
# The two-pointed diagram of the three-sphere

The hemispheres of `S³` are balls, and the great circles of the equatorial sphere bound flat discs
in them, whose thickenings leave two balls each.
-/

noncomputable section

open Metric Set Function Module
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.Examples

/-- A closed hemisphere of the three-sphere. -/
def hemi (s : Bool) : Set SphereThree := {x | 0 ≤ sign' s * x.1 3}

theorem norm_sq_three (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

/-- A closed hemisphere is a ball, by forgetting the last coordinate. -/
def hemiHomeomorph (s : Bool) : hemi s ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toFun x := ⟨!₂[x.1.1 0, x.1.1 1, x.1.1 2], by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), norm_sq_three]
    have := SphereThree.sq_sum_eq_one x.1
    simp
    nlinarith [sq_nonneg (x.1.1 3)]⟩
  invFun u := ⟨SphereThree.mk' !₂[u.1 0, u.1 1, u.1 2, sign' s * √(1 - ‖u.1‖ ^ 2)] (by
      have h : ‖u.1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 u.2)
      have h2 := norm_sq_three u.1
      simp only [Matrix.cons_val]
      rw [mul_pow, Real.sq_sqrt (by linarith), sq (sign' s), sign'_mul_self]
      linarith), by
    show 0 ≤ sign' s * _
    simp [SphereThree.mk', ← mul_assoc, sign'_mul_self]⟩
  left_inv x := by
    have hx : 0 ≤ sign' s * x.1.1 3 := x.2
    have h := SphereThree.sq_sum_eq_one x.1
    refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
    fin_cases i <;> simp [SphereThree.mk']
    rw [norm_sq_three]
    simp
    have : √(1 - (x.1.1 0 ^ 2 + x.1.1 1 ^ 2 + x.1.1 2 ^ 2)) = sign' s * x.1.1 3 := by
      rw [← Real.sqrt_sq hx, mul_pow, sq (sign' s), sign'_mul_self, one_mul]
      congr 1
      linarith
    rw [this, ← mul_assoc, sign'_mul_self, one_mul]
  right_inv u := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [SphereThree.mk']
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _) _
    fin_cases i <;> simp <;> fun_prop

theorem hemiHomeomorph_apply (s : Bool) (x : hemi s) :
    (hemiHomeomorph s x).1 = !₂[x.1.1 0, x.1.1 1, x.1.1 2] :=
  rfl

theorem hemi_inter : hemi true ∩ hemi false = {x : SphereThree | x.1 3 = 0} := by
  ext x
  simp [hemi, sign']
  exact ⟨fun ⟨a, b⟩ => le_antisymm b a, fun h => by simp [h]⟩

theorem norm_hemiHomeomorph_eq_one_iff (s : Bool) (x : hemi s) :
    ‖(hemiHomeomorph s x).1‖ = 1 ↔ x.1.1 3 = 0 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_three, hemiHomeomorph_apply]
  have := SphereThree.sq_sum_eq_one x.1
  simp
  constructor
  · intro h; nlinarith [sq_nonneg (x.1.1 3)]
  · intro h; rw [h] at this; linarith

theorem image_manifoldBoundary_hemi (s : Bool) :
    Subtype.val '' manifoldBoundary 3 (hemi s) = hemi true ∩ hemi false := by
  rw [hemi_inter]
  ext x
  have key : ∀ y : hemi s, y ∈ manifoldBoundary 3 (hemi s) ↔ y.1.1 3 = 0 := fun y => by
    rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff (hemiHomeomorph s).toOpenPartialHomeomorph
      (mem_univ y)]
    exact mem_manifoldBoundary_closedBall_iff.trans (norm_hemiHomeomorph_eq_one_iff s y)
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (key y).1 hy
  · intro hx
    have hx : x.1 3 = 0 := hx
    exact ⟨⟨x, by simp [hemi, hx]⟩, (key _).2 hx, rfl⟩

theorem isHandlebody_hemi (s : Bool) : IsHandlebody 0 (hemi s) := by
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u => (⟨u 0, u 1⟩, u 2)
      invFun := fun p => !₂[p.1.re, p.1.im, p.2]
      left_inv := fun u => by ext i; fin_cases i <;> simp
      right_inv := fun p => by simp
      map_add' := fun u v => by simp [Complex.ext_iff]
      map_smul' := fun c u => by simp [Complex.ext_iff] }
  have hS : standardHandlebody 0 = closedBall (0 : ℂ) 2 ×ˢ Icc (0 : ℝ) 1 := by
    simp [standardHandlebody, discWithHoles]
  have hcl : IsClosed (standardHandlebody 0) := hS ▸ isClosed_closedBall.prod isClosed_Icc
  have hint : ((0 : ℂ), (1 / 2 : ℝ)) ∈ interior (standardHandlebody 0) := by
    rw [hS, interior_prod_eq, interior_closedBall _ two_ne_zero, interior_Icc]
    norm_num
  have hbd : Bornology.IsBounded (L ⁻¹' standardHandlebody 0) := by
    rw [← L.image_symm_eq_preimage]
    exact ((hS ▸ (isCompact_closedBall _ _).prod isCompact_Icc :
      IsCompact (standardHandlebody 0)).image L.symm.continuous).isBounded
  obtain ⟨φ, -⟩ := exists_homeomorph_closedBall_of_convex
    ((hS ▸ (convex_closedBall _ _).prod (convex_Icc _ _) :
      Convex ℝ (standardHandlebody 0)).linear_preimage L.toLinearEquiv.toLinearMap)
    (hcl.preimage L.continuous)
    ⟨L.symm ((0 : ℂ), (1 / 2 : ℝ)), preimage_interior_subset_interior_preimage L.continuous
      (by simpa using hint)⟩ hbd
  exact ⟨(hemiHomeomorph s).trans (φ.symm.trans (L.toHomeomorph.subtype fun _ => Iff.rfl))⟩

theorem isHeegaardSplitting_hemi : IsHeegaardSplitting 0 (hemi true) (hemi false) where
  isClosed_left := isClosed_le continuous_const (continuous_const.mul (by fun_prop))
  isClosed_right := isClosed_le continuous_const (continuous_const.mul (by fun_prop))
  union_eq_univ := eq_univ_of_forall fun x => by
    rcases le_total 0 (x.1 3) with h | h <;> simp [hemi, sign', h]
  isHandlebody_left := isHandlebody_hemi true
  isHandlebody_right := isHandlebody_hemi false
  inter_eq_boundary_left := image_manifoldBoundary_hemi true
  inter_eq_boundary_right := image_manifoldBoundary_hemi false

/-- The equatorial embedding of the sphere in the three-sphere. -/
def equatorEmbedding (z : S2) : SphereThree :=
  SphereThree.mk' !₂[z.1 0, z.1 1, z.1 2, 0] (by simpa using sum_sq z)

theorem isEmbedding_equatorEmbedding : Topology.IsEmbedding equatorEmbedding := by
  have hc : Continuous equatorEmbedding := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop
  refine (hc.isClosedEmbedding fun z w h => Subtype.ext (PiLp.ext fun i => ?_)).isEmbedding
  have := congrArg (fun x : SphereThree => x.1 i.castSucc) h
  fin_cases i <;> simpa [equatorEmbedding, SphereThree.mk'] using this

theorem range_equatorEmbedding : range equatorEmbedding = hemi true ∩ hemi false := by
  rw [hemi_inter]
  refine Set.ext fun x => ⟨fun ⟨z, hz⟩ => hz ▸ by simp [equatorEmbedding, SphereThree.mk'],
    fun hx => ?_⟩
  have hx : x.1 3 = 0 := hx
  have h := SphereThree.sq_sum_eq_one x
  rw [hx] at h
  refine ⟨⟨!₂[x.1 0, x.1 1, x.1 2], mem_sphere_zero_iff_norm.2 ?_⟩,
    Subtype.ext (PiLp.ext fun i => ?_)⟩
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
    simp
    linarith
  · fin_cases i <;> simp [equatorEmbedding, SphereThree.mk', hx]

/-- The coordinate of the great circle: `2` for the equator, `0` for the meridian. -/
def flatIndex (b : Bool) : Fin 3 := if b then 2 else 0

/-- The point of the ball at height `t` over the point `v` of the flat disc, shrunk to the size of
the disc at that height. -/
def slabPoint (b : Bool) (v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if b then !₂[√(1 - t ^ 2) * v 0, √(1 - t ^ 2) * v 1, t]
  else !₂[t, √(1 - t ^ 2) * v 0, √(1 - t ^ 2) * v 1]

theorem slabPoint_index (b : Bool) (v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    slabPoint b v t (flatIndex b) = t := by
  cases b <;> simp [slabPoint, flatIndex]

theorem continuous_slabPoint (b : Bool) :
    Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ => slabPoint b p.1 p.2 := by
  cases b <;>
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)

theorem norm_slabPoint_sq (b : Bool) (v : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : t ^ 2 ≤ 1) :
    ‖slabPoint b v t‖ ^ 2 = (1 - t ^ 2) * ‖v‖ ^ 2 + t ^ 2 := by
  rw [norm_sq_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  cases b <;> simp [slabPoint, mul_pow, Real.sq_sqrt (sub_nonneg.2 ht)] <;> ring

theorem norm_slabPoint_eq_one_iff (b : Bool) (v : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht : t ^ 2 < 1) : ‖slabPoint b v t‖ = 1 ↔ ‖v‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_slabPoint_sq b v ht.le,
    ← pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero]
  constructor <;> intro h <;> nlinarith

theorem norm_slabPoint_le (b : Bool) {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ ≤ 1) {t : ℝ}
    (ht : t ^ 2 ≤ 1) : ‖slabPoint b v t‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_slabPoint_sq b v ht]
  nlinarith [pow_le_one₀ (n := 2) (norm_nonneg v) hv]

theorem slabPoint_injective (b : Bool) {v v' : EuclideanSpace ℝ (Fin 2)} {t t' : ℝ}
    (ht : t ^ 2 < 1) (h : slabPoint b v t = slabPoint b v' t') : v = v' ∧ t = t' := by
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w (flatIndex b)) h
  simp only [slabPoint_index] at h0
  subst h0
  have hr : √(1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 ht)).ne'
  refine ⟨PiLp.ext fun i => ?_, rfl⟩
  have h1 := fun j : Fin 3 => congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w j) h
  have := h1 0
  have := h1 1
  have := h1 2
  cases b <;> fin_cases i <;> simp_all [slabPoint]

theorem exists_slabPoint_eq (b : Bool) {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ ≤ 1)
    (hi : w (flatIndex b) ^ 2 < 1) :
    ∃ v, ‖v‖ ≤ 1 ∧ slabPoint b v (w (flatIndex b)) = w := by
  set r := √(1 - w (flatIndex b) ^ 2) with hr
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hi)).ne'
  obtain ⟨v, hv⟩ : ∃ v, slabPoint b v (w (flatIndex b)) = w := by
    cases b
    · refine ⟨!₂[w 1 / r, w 2 / r], PiLp.ext fun i => ?_⟩
      fin_cases i <;> simp [slabPoint, flatIndex, hr] at hr0 ⊢ <;> field_simp
    · refine ⟨!₂[w 0 / r, w 1 / r], PiLp.ext fun i => ?_⟩
      fin_cases i <;> simp [slabPoint, flatIndex, hr] at hr0 ⊢ <;> field_simp
  refine ⟨v, ?_, hv⟩
  have h := norm_slabPoint_sq b v hi.le
  rw [hv] at h
  rw [← sq_le_one_iff₀ (norm_nonneg _)]
  nlinarith [pow_le_one₀ (n := 2) (norm_nonneg w) hw]

/-- The part of the ball beyond half the radius on one side of a flat disc. -/
def cap (b t : Bool) : Set (EuclideanSpace ℝ (Fin 3)) :=
  closedBall 0 1 ∩ {w | 1 / 2 ≤ sign' t * w (flatIndex b)}

theorem isClosed_cap (b t : Bool) : IsClosed (cap b t) :=
  isClosed_closedBall.inter
    (isClosed_le continuous_const (continuous_const.mul (PiLp.continuous_apply 2 _ _)))

theorem nonempty_cap_homeomorph_closedBall (b t : Bool) :
    Nonempty (cap b t ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hconv : Convex ℝ (cap b t) := by
    refine (convex_closedBall _ _).inter fun v hv w hw a c ha hc hac => ?_
    simp only [mem_ofPred_eq] at hv hw ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hv ha, mul_le_mul_of_nonneg_left hw hc]
  have hin : EuclideanSpace.single (flatIndex b) (sign' t * (3 / 4)) ∈ interior (cap b t) := by
    refine mem_interior.2 ⟨ball 0 1 ∩ {w | 1 / 2 < sign' t * w (flatIndex b)}, fun w hw =>
      ⟨ball_subset_closedBall hw.1, (hw.2.le : (1 / 2 : ℝ) ≤ sign' t * w (flatIndex b))⟩,
          isOpen_ball.inter
      (isOpen_lt continuous_const (continuous_const.mul (PiLp.continuous_apply 2 _ _))), ?_, ?_⟩
    · cases t <;> norm_num [sign']
    · cases t <;> norm_num [sign']
  obtain ⟨φ, -⟩ := exists_homeomorph_closedBall_of_convex hconv (isClosed_cap b t) ⟨_, hin⟩
    (isBounded_closedBall.subset inter_subset_left)
  exact ⟨φ⟩

theorem boundsDiscSystem_hemi (s b : Bool) (m : ℕ) (hm : m = 1) (c : Fin m → Set SphereThree)
    (hc : ∀ i, c i = equatorEmbedding '' {z : S2 | z.1 (flatIndex b) = 0}) :
    BoundsDiscSystem (hemi s) (hemi true ∩ hemi false) c := by
  subst hm
  have hF : ∀ x : hemi s, x.1 ∈ hemi true ∩ hemi false ↔ ‖(hemiHomeomorph s x).1‖ = 1 :=
    fun x => by rw [hemi_inter, norm_hemiHomeomorph_eq_one_iff]; rfl
  let f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → SphereThree :=
    fun u => ((hemiHomeomorph s).symm u).1
  have hf : Topology.IsEmbedding f :=
    Topology.IsEmbedding.subtypeVal.comp (hemiHomeomorph s).symm.isEmbedding
  have hrange : range f = hemi s := by
    show range (Subtype.val ∘ (hemiHomeomorph s).symm) = hemi s
    rw [range_comp, (hemiHomeomorph s).symm.surjective.range_eq, image_univ, Subtype.range_coe]
  have hfF : ∀ u, f u ∈ hemi true ∩ hemi false ↔ ‖u.1‖ = 1 := fun u => by
    rw [hF ((hemiHomeomorph s).symm u), Homeomorph.apply_symm_apply]
  have hsq : ∀ w : Icc (-1 : ℝ) 1, ((w : ℝ) / 2) ^ 2 < 1 := fun w => by
    nlinarith [w.2.1, w.2.2]
  let e : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun w =>
    ⟨slabPoint b w.1.1 (w.2.1 / 2), mem_closedBall_zero_iff.2
      (norm_slabPoint_le b (mem_closedBall_zero_iff.1 w.1.2) (hsq w.2).le)⟩
  have he : Topology.IsEmbedding e := by
    refine (Continuous.isClosedEmbedding (((continuous_slabPoint b).comp
      (by fun_prop : Continuous fun w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        Icc (-1 : ℝ) 1 => (w.1.1, w.2.1 / 2))).subtype_mk _) fun w w' h => ?_).isEmbedding
    obtain ⟨h1, h2⟩ := slabPoint_injective b (hsq w.2) (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext h1) (Subtype.ext (by linarith))
  let z₀ : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have hlevel : ∀ u : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      |u.1 (flatIndex b)| ≤ 1 / 2 → ∃ w, e w = u ∧ (w.2 : ℝ) = 2 * u.1 (flatIndex b) := by
    intro u hu
    have hu' := abs_le.1 hu
    obtain ⟨v, hv, hvu⟩ := exists_slabPoint_eq b (mem_closedBall_zero_iff.1 u.2)
      (by nlinarith)
    refine ⟨(⟨v, mem_closedBall_zero_iff.2 hv⟩, ⟨2 * u.1 (flatIndex b), by
      constructor <;> linarith⟩), Subtype.ext ?_, rfl⟩
    simp only [e]
    rwa [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  refine boundsDiscSystem_of_pieces (fun _ => f ∘ e)
    (fun i => ⟨hf.comp he, (range_comp_subset_range _ _).trans hrange.subset,
      fun w => (hfF (e w)).trans (norm_slabPoint_eq_one_iff b _ (hsq w.2)), ?_⟩)
    (fun i j h => absurd (Subsingleton.elim i j) h) (fun t => f '' {u | u.1 ∈ cap b t}) ?_
    (fun t => (((isClosed_cap b t).preimage continuous_subtype_val).isCompact.image
      hf.continuous).isClosed)
    (fun t t' htt => (disjoint_image_iff hf.injective).2 (disjoint_left.2 fun u hu hu' => ?_))
    fun t => ?_
  · rw [hc i]
    refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨w, ⟨hw, ht⟩, rfl⟩
      obtain ⟨z, hz⟩ : f (e w) ∈ range equatorEmbedding := by
        rw [range_equatorEmbedding]
        exact (hfF _).2 ((norm_slabPoint_eq_one_iff b _ (hsq w.2)).2 hw)
      refine ⟨z, ?_, hz⟩
      have h := congrArg (fun u : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        u.1 (flatIndex b)) ((hemiHomeomorph s).apply_symm_apply (e w))
      simp only [hemiHomeomorph_apply] at h
      rw [show ((hemiHomeomorph s).symm (e w)).1 = equatorEmbedding z from hz.symm] at h
      simp only [e, slabPoint_index, ht, zero_div] at h
      show z.1 (flatIndex b) = 0
      cases b <;> simpa [flatIndex, equatorEmbedding, SphereThree.mk'] using h
    · rintro ⟨z, hz, rfl⟩
      have hz : z.1 (flatIndex b) = 0 := hz
      have hF' : equatorEmbedding z ∈ hemi true ∩ hemi false :=
        range_equatorEmbedding ▸ mem_range_self z
      obtain ⟨u, hu⟩ : equatorEmbedding z ∈ range f := by
        rw [hrange]
        cases s
        · exact hF'.2
        · exact hF'.1
      have h0 : u.1 (flatIndex b) = 0 := by
        have h := congrArg (fun v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          v.1 (flatIndex b)) ((hemiHomeomorph s).apply_symm_apply u)
        simp only [hemiHomeomorph_apply] at h
        rw [show ((hemiHomeomorph s).symm u).1 = equatorEmbedding z from hu] at h
        rw [← h]
        cases b <;> simpa [flatIndex, equatorEmbedding, SphereThree.mk'] using hz
      obtain ⟨w, hw, hw2⟩ := hlevel u (by rw [h0]; norm_num)
      rw [h0, mul_zero] at hw2
      refine ⟨w, ⟨(norm_slabPoint_eq_one_iff b _ (hsq w.2)).1 ?_, hw2⟩, ?_⟩
      · show ‖(e w).1‖ = 1
        rw [hw]
        exact (hfF u).1 (hu ▸ hF')
      · show f (e w) = _
        rw [hw, hu]
  · rw [iUnion_const, ← hrange, ← image_iUnion, image_comp, ← image_univ,
      ← image_sdiff hf.injective]
    congr 1
    ext u
    simp only [mem_sdiff, mem_univ, true_and, mem_iUnion, mem_image, mem_ofPred_eq, cap,
      mem_inter_iff]
    constructor
    · intro hno
      by_contra hc'
      simp only [not_exists, not_and, not_le] at hc'
      have h1 := hc' true u.2
      have h2 := hc' false u.2
      simp [sign'] at h1 h2
      obtain ⟨w, hw, hw2⟩ := hlevel u (abs_le.2 ⟨by linarith, by linarith⟩)
      exact hno ⟨w, by rw [abs_lt, hw2]; constructor <;> linarith, hw⟩
    · rintro ⟨t, -, ht⟩ ⟨w, hw, rfl⟩
      simp only [e, slabPoint_index] at ht
      rw [abs_lt] at hw
      cases t <;> simp [sign'] at ht <;> linarith
  · have h1 : 1 / 2 ≤ sign' t * u.1 (flatIndex b) := hu.2
    have h2 : 1 / 2 ≤ sign' t' * u.1 (flatIndex b) := hu'.2
    cases t <;> cases t' <;> simp [sign'] at htt h1 h2 <;> linarith
  · obtain ⟨φ⟩ := nonempty_cap_homeomorph_closedBall b t
    exact ⟨((hf.homeomorphImage _).symm.trans ((Topology.IsEmbedding.subtypeVal.homeomorphImage
      {u : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 | u.1 ∈ cap b t}).trans
        (Homeomorph.setCongr (by
          rw [show {u : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 | u.1 ∈ cap b t} =
            Subtype.val ⁻¹' cap b t from rfl, Subtype.image_preimage_coe]
          exact inter_eq_right.2 inter_subset_left)))).trans φ⟩

/-- The two great circles with two base points are a diagram of the three-sphere. -/
theorem definesManifold_bigonDiagram : bigonDiagram.DefinesManifold SphereThree :=
  ⟨equatorEmbedding, hemi true, hemi false, isEmbedding_equatorEmbedding,
    isHeegaardSplitting_hemi, range_equatorEmbedding,
    boundsDiscSystem_hemi true true _ rfl _ fun _ => rfl,
    boundsDiscSystem_hemi false false _ rfl _ fun _ => rfl⟩

end Canon.Floer.Heegaard.Examples

end
