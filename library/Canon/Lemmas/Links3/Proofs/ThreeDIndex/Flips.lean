import Canon.Lemmas.Links3.Proofs.ThreeDIndex.FiniteFlips
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Flips

/-!
# Flips of regular triangulations

The proofs on the 3D index describe a triangulation by a finite set `R` of finite sets of points,
and write out the vertices of the simplices that a flip exchanges.  The official flips are those on
a circuit of a configuration of labelled points.  On a regular triangulation, whose points are their
own labels, the two notions agree.

## Main results

* `Published3.Links.RegularFlip.isDiagonalFlip_iff`: the 2–2 flip in a plane.
* `Published3.Links.RegularFlip.isTwoThreeFlip_iff`: the 2–3 flip in space.
* `Published3.Links.RegularFlip.isTwoTwoFlip_iff`: the 2–2 flip in space.
-/

open Finset SpineCalculus.Regular
open scoped Classical

namespace Published3.Links.RegularFlip

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A P N : Finset E} {h w : E → ℝ}

/-- The hulls of the two parts of an affine dependence have a common point, with weights
proportional to the dependence. -/
theorem exists_weights (hw : IsDependence (P ∪ N) w) (hP : ∀ x ∈ P, 0 < w x)
    (hN : ∀ x ∈ N, w x < 0) (hne : P.Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∑ p ∈ P, c * w p = 1 ∧ ∑ p ∈ N, -(c * w p) = 1 ∧
      ∑ p ∈ N, -(c * w p) • p = ∑ p ∈ P, (c * w p) • p := by
  have hd : Disjoint P N := disjoint_left.2 fun x h₁ h₂ => lt_asymm (hP x h₁) (hN x h₂)
  have hpos : 0 < ∑ p ∈ P, w p := sum_pos hP hne
  obtain ⟨-, h₁, h₂⟩ := hw
  rw [sum_union hd] at h₁ h₂
  refine ⟨(∑ p ∈ P, w p)⁻¹, inv_pos.2 hpos, ?_, ?_, ?_⟩
  · rw [← mul_sum, inv_mul_cancel₀ hpos.ne']
  · rw [sum_neg_distrib, ← mul_sum, eq_neg_of_add_eq_zero_right h₁, mul_neg, neg_neg,
      inv_mul_cancel₀ hpos.ne']
  · simp only [neg_smul, mul_smul]
    rw [sum_neg_distrib, ← smul_sum, ← smul_sum, eq_neg_of_add_eq_zero_right h₂, smul_neg, neg_neg]

/-- An affine dependence that is, up to a factor, the only one gives a circuit. -/
theorem isCircuit_of_isDependence (hw : IsDependence (P ∪ N) w) (hP : ∀ x ∈ P, 0 < w x)
    (hN : ∀ x ∈ N, w x < 0) (hne : P.Nonempty) {x : E} (hx : x ∈ P ∪ N)
    (hi : AffineIndependent ℝ ((↑) : (P ∪ N).erase x → E)) :
    PointConfiguration.IsCircuit (id : E → E) (P : Set E) N := by
  have hne0 (y : E) (hy : y ∈ P ∪ N) : w y ≠ 0 :=
    (mem_union.1 hy).elim (fun h => (hP y h).ne') fun h => (hN y h).ne
  refine ⟨disjoint_coe.2 (disjoint_left.2 fun x h₁ h₂ => lt_asymm (hP x h₁) (hN x h₂)), ?_, ?_⟩
  · obtain ⟨c, hc, h₁, h₂, h₃⟩ := exists_weights hw hP hN hne
    rw [Set.image_id, Set.image_id]
    exact ⟨_, mem_convexHull'.2 ⟨_, fun p hp => (mul_pos hc (hP p hp)).le, h₁, rfl⟩,
      mem_convexHull'.2 ⟨_, fun p hp => neg_nonneg.2 (mul_neg_of_pos_of_neg hc (hN p hp)).le,
        h₂, h₃⟩⟩
  · intro y hy
    replace hy : y ∈ P ∪ N := by simpa using hy
    have key : AffineIndependent ℝ ((↑) : (P ∪ N).erase y → E) := by
      refine affineIndependent_iff_dependence.2 fun v hv => ?_
      have hv' := hv.mono (erase_subset y (P ∪ N))
      have h₀ := affineIndependent_iff_dependence.1 hi _
        ((hv'.smul_sub_smul hw (w x) (v x)).restrict (erase_subset x _) fun p hp hpx => by
          obtain rfl : p = x := by simpa [hp] using hpx
          simp [mul_comm])
      have h₁ := congrFun h₀ y
      have hvy : v y = 0 := hv.1 y (notMem_erase y _)
      have hvx : v x = 0 := by simpa [hvy, hne0 y hy] using h₁
      rw [hvx, zero_smul, sub_zero] at h₀
      exact (smul_eq_zero.1 h₀).resolve_left (hne0 x hx)
    refine key.mono (s := ((P : Set E) ∪ N) \ {y}) (t := ((P ∪ N).erase y : Finset E)) ?_
    simp

/-- The parts of a circuit carry an affine dependence with positive and negative coefficients. -/
theorem exists_isDependence (hc : PointConfiguration.IsCircuit (id : E → E) (P : Set E) N) :
    ∃ w, IsDependence (P ∪ N) w ∧ (∀ x ∈ P, 0 < w x) ∧ ∀ x ∈ N, w x < 0 := by
  obtain ⟨x, hxP, hxN⟩ := hc.nonempty_inter
  have hd : Disjoint P N := disjoint_coe.1 hc.disjoint
  rw [Set.image_id] at hxP hxN
  obtain ⟨a, ha, ha1, hax⟩ := mem_convexHull'.1 hxP
  obtain ⟨b, hb, hb1, hbx⟩ := mem_convexHull'.1 hxN
  set v : E → ℝ := fun y => if y ∈ P then a y else if y ∈ N then -b y else 0 with hv
  have hvP (y : E) (hy : y ∈ P) : v y = a y := if_pos hy
  have hvN (y : E) (hy : y ∈ N) : v y = -b y := by
    rw [hv]
    exact (if_neg (disjoint_right.1 hd hy)).trans (if_pos hy)
  have hdep : IsDependence (P ∪ N) v := by
    refine ⟨fun y hy => ?_, ?_, ?_⟩
    · rw [mem_union, not_or] at hy
      exact (if_neg hy.1).trans (if_neg hy.2)
    · rw [sum_union hd, sum_congr rfl hvP, sum_congr rfl hvN, sum_neg_distrib, ha1, hb1,
        add_neg_cancel]
    · have h₁ : ∑ y ∈ P, v y • y = x := by
        rw [← hax]
        exact sum_congr rfl fun y hy => by rw [hvP y hy]
      have h₂ : ∑ y ∈ N, v y • y = -x := by
        rw [← hbx, ← sum_neg_distrib]
        exact sum_congr rfl fun y hy => by rw [hvN y hy, neg_smul]
      rw [sum_union hd, h₁, h₂, add_neg_cancel]
  have hne (y : E) (hy : y ∈ P ∪ N) : v y ≠ 0 := by
    intro h0
    have hi : AffineIndependent ℝ ((↑) : (P ∪ N).erase y → E) := by
      refine (hc.affineIndependent y (by simpa using hy)).mono (s := ((P ∪ N).erase y : Finset E))
        (t := ((P : Set E) ∪ N) \ {y}) ?_
      simp
    have hz := affineIndependent_iff_dependence.1 hi v (hdep.restrict (erase_subset y _)
      fun p hp hpy => by
        obtain rfl : p = y := by simpa [hp] using hpy
        exact h0)
    rw [← sum_congr rfl hvP, hz] at ha1
    simp at ha1
  refine ⟨v, hdep, fun y hy => ?_, fun y hy => ?_⟩
  · have := hne y (mem_union_left _ hy)
    rw [hvP y hy] at this ⊢
    exact (ha y hy).lt_of_ne' this
  · have := hne y (mem_union_right _ hy)
    rw [hvN y hy] at this ⊢
    exact neg_neg_of_pos ((hb y hy).lt_of_ne' (neg_ne_zero.1 this))

/-- If one facet contains the part `P` of a circuit, and another one the part `N`, the second one
contains `P` as well. -/
theorem subset_of_isFacet (hc : PointConfiguration.IsCircuit (id : E → E) (P : Set E) N)
    {F F' : Finset E} (hF : IsFacet A h F) (hF' : IsFacet A h F') (hP : P ⊆ F) (hN : N ⊆ F') :
    P ⊆ F' := by
  intro p hp
  by_contra hpF'
  obtain ⟨w, hw, hwP, hwN⟩ := exists_isDependence hc
  obtain ⟨c, hc0, h₁, h₂, h₃⟩ := exists_weights hw hwP hwN ⟨p, hp⟩
  have h0 := hF.weight_eq_zero hF' (x := ∑ p ∈ P, (c * w p) • p)
    (u := fun y => if y ∈ P then c * w y else 0) (v := fun y => if y ∈ N then -(c * w y) else 0)
    (fun y _ => ?_) ?_ ?_ (fun y _ => ?_) ?_ ?_ (hP hp) hpF'
  · exact (mul_pos hc0 (hwP p hp)).ne' (by simpa [hp] using h0)
  · split_ifs with hy
    exacts [(mul_pos hc0 (hwP y hy)).le, le_rfl]
  · rw [sum_ite_mem, inter_eq_right.2 hP, h₁]
  · simp only [ite_smul, zero_smul]
    rw [sum_ite_mem, inter_eq_right.2 hP]
  · split_ifs with hy
    exacts [neg_nonneg.2 (mul_neg_of_pos_of_neg hc0 (hwN y hy)).le, le_rfl]
  · rw [sum_ite_mem, inter_eq_right.2 hN, h₂]
  · simp only [ite_smul, zero_smul]
    rw [sum_ite_mem, inter_eq_right.2 hN, h₃]

/-- **Flips of regular triangulations** in terms of finite sets: the simplices that a flip on the
circuit with the parts `P` and `N` exchanges, and those that it keeps. -/
theorem isFlip_iff {R' : Finset (Finset E)} :
    PointConfiguration.IsFlip (id : E → E) (P : Set E) N ((↑) '' (simplices A h : Set (Finset E)))
        ((↑) '' (R' : Set (Finset E))) ↔
      PointConfiguration.IsCircuit (id : E → E) (P : Set E) N ∧
      ∃ L S : Finset (Finset E), L.Nonempty ∧ (∀ τ ∈ L, Disjoint τ (P ∪ N)) ∧
        (∀ σ ∈ S, ∀ x ∈ P, ¬(P ∪ N).erase x ⊆ σ) ∧
        simplices A h = S ∪ P.biUnion (fun x => L.image ((P ∪ N).erase x ∪ ·)) ∧
        R' = S ∪ N.biUnion (fun x => L.image ((P ∪ N).erase x ∪ ·)) ∧
        Disjoint S (N.biUnion fun x => L.image ((P ∪ N).erase x ∪ ·)) := by
  rw [FiniteFlip.isFlip_iff]
  refine and_congr_right fun hc => ⟨fun ⟨L, S, hL, hd, hS, e, e'⟩ => ⟨L, S, hL, hd, hS, e, e',
    disjoint_left.2 fun σ hσ hσ' => ?_⟩, fun ⟨L, S, hL, hd, hS, e, e', _⟩ =>
      ⟨L, S, hL, hd, hS, e, e'⟩⟩
  have hPN : Disjoint P N := disjoint_coe.1 hc.disjoint
  obtain ⟨x₀, hx₀⟩ : P.Nonempty := by
    have := hc.nonempty_inter.mono Set.inter_subset_left
    rwa [convexHull_nonempty_iff, Set.image_id, coe_nonempty] at this
  simp only [mem_biUnion, mem_image] at hσ'
  obtain ⟨y, hy, t, ht, rfl⟩ := hσ'
  have h₀ : (P ∪ N).erase y ∪ t ∈ simplices A h := e ▸ mem_union_left _ hσ
  have h₁ : (P ∪ N).erase x₀ ∪ t ∈ simplices A h :=
    e ▸ mem_union_right _ (mem_biUnion.2 ⟨x₀, hx₀, mem_image_of_mem _ ht⟩)
  have h₂ := subset_of_isFacet hc (mem_simplices.1 h₀).1 (mem_simplices.1 h₁).1
    (fun p hp => mem_union_left _ (mem_erase.2 ⟨fun e => disjoint_left.1 hPN hp (e ▸ hy),
      mem_union_left _ hp⟩))
    (fun p hp => mem_union_left _ (mem_erase.2 ⟨fun e => disjoint_left.1 hPN hx₀ (e ▸ hp),
      mem_union_right _ hp⟩)) hx₀
  rcases mem_union.1 h₂ with h₂ | h₂
  · exact notMem_erase x₀ _ h₂
  · exact disjoint_left.1 (hd t ht) h₂ (mem_union_left _ hx₀)

/-- Flips on circuits with one point more than a simplex of the triangulation. -/
theorem isFlip_iff_of_card (hcard : ∀ σ ∈ simplices A h, σ.card + 1 = (P ∪ N).card)
    {R' : Finset (Finset E)} :
    PointConfiguration.IsFlip (id : E → E) (P : Set E) N ((↑) '' (simplices A h : Set (Finset E)))
        ((↑) '' (R' : Set (Finset E))) ↔
      P.Nonempty ∧ ∃ (w : E → ℝ) (S : Finset (Finset E)), IsDependence (P ∪ N) w ∧
        (∀ x ∈ P, 0 < w x) ∧ (∀ x ∈ N, w x < 0) ∧
        simplices A h = S ∪ P.image (P ∪ N).erase ∧ R' = S ∪ N.image (P ∪ N).erase ∧
        Disjoint S (P.image (P ∪ N).erase) ∧ Disjoint S (N.image (P ∪ N).erase) := by
  have hone (Q : Finset E) : (Q.biUnion fun x => ({∅} : Finset (Finset E)).image
      ((P ∪ N).erase x ∪ ·)) = Q.image (P ∪ N).erase := by
    ext σ
    simp [eq_comm]
  rw [isFlip_iff]
  constructor
  · rintro ⟨hc, L, S, hL, hd, hS, hR, rfl, hSN⟩
    have hne : P.Nonempty := by
      have := hc.nonempty_inter.mono Set.inter_subset_left
      rwa [convexHull_nonempty_iff, Set.image_id, coe_nonempty] at this
    obtain ⟨w, hw, hwP, hwN⟩ := exists_isDependence hc
    obtain rfl : L = {∅} := by
      refine eq_singleton_iff_nonempty_unique_mem.2 ⟨hL, fun τ hτ => ?_⟩
      obtain ⟨x, hx⟩ := hne
      have h₁ := hcard ((P ∪ N).erase x ∪ τ) (hR ▸ mem_union_right _
        (mem_biUnion.2 ⟨x, hx, mem_image_of_mem _ hτ⟩))
      rw [card_union_of_disjoint ((hd τ hτ).symm.mono_left (erase_subset _ _))] at h₁
      have := card_erase_add_one (mem_union_left N hx)
      exact card_eq_zero.1 (by omega)
    rw [hone] at hR hSN ⊢
    refine ⟨hne, w, S, hw, hwP, hwN, hR, rfl, disjoint_left.2 fun σ hσ hσ' => ?_, hSN⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hσ'
    exact hS _ hσ x hx Subset.rfl
  · rintro ⟨⟨x, hx⟩, w, S, hw, hwP, hwN, hR, rfl, hSP, hSN⟩
    have hmem (x : E) (hx : x ∈ P) : (P ∪ N).erase x ∈ simplices A h :=
      hR ▸ mem_union_right _ (mem_image_of_mem _ hx)
    refine ⟨isCircuit_of_isDependence hw hwP hwN ⟨x, hx⟩ (mem_union_left N hx)
      (mem_simplices.1 (hmem x hx)).2, {∅}, S, singleton_nonempty _, by simp,
      fun σ hσ y hy hs => ?_, by rw [hone, hR], by rw [hone], by rwa [hone]⟩
    have h₁ := hcard _ (hmem y hy)
    have h₂ := hcard σ (hR ▸ mem_union_left _ hσ)
    exact disjoint_left.1 hSP hσ (eq_of_subset_of_card_le hs (by omega) ▸ mem_image_of_mem _ hy)

/-- A regular triangulation consists of the simplices for some heights. -/
theorem exists_eq_simplices {R : Finset (Finset E)}
    (hR : Geometry.IsRegularTriangulation (A : Set E) ((↑) '' (R : Set (Finset E)))) :
    ∃ h, IsSimplicial A h ∧ R = simplices A h := by
  obtain ⟨h, hh, e⟩ := exists_isSimplicial_of_isRegularTriangulation hR
  refine ⟨h, hh, Finset.ext fun G => ?_⟩
  rw [hh.mem_simplices, ← mem_coe, coe_injective.image_injective e, Set.mem_ofPred_eq]

omit [AddCommGroup E] [Module ℝ E] in
/-- The sides of a tetrahedron. -/
theorem erase_eq {a b c d : E} (hnd : [a, b, c, d].Nodup) :
    ({a, b, c, d} : Finset E).erase a = {b, c, d} ∧ ({a, b, c, d} : Finset E).erase b = {a, c, d} ∧
      ({a, b, c, d} : Finset E).erase c = {a, b, d} ∧
        ({a, b, c, d} : Finset E).erase d = {a, b, c} := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp <;> grind

omit [AddCommGroup E] [Module ℝ E] in
/-- The vertices of a quadrilateral with the diagonals `b d` and `a c`. -/
theorem union_eq (a b c d : E) : ({b, d} : Finset E) ∪ {a, c} = {a, b, c, d} := by
  ext
  simp
  tauto

/-- **The exchange of the diagonal of a quadrilateral**: for a regular triangulation of a plane
configuration this is the official 2–2 flip. -/
theorem isDiagonalFlip_iff {R R' : Finset (Finset E)}
    (hR : Geometry.IsRegularTriangulation (A : Set E) ((↑) '' (R : Set (Finset E))))
    (hcard : ∀ σ ∈ R, σ.card = 3) :
    IsDiagonalFlip R R' ↔ PointConfiguration.IsTwoTwoFlip (id : E → E)
      ((↑) '' (R : Set (Finset E))) ((↑) '' (R' : Set (Finset E))) := by
  obtain ⟨h, -, rfl⟩ := exists_eq_simplices hR
  have key {a b c d : E} (hnd : [a, b, c, d].Nodup) : ({a, b, c, d} : Finset E).card = 4 ∧
      ({b, d} : Finset E).image ({a, b, c, d} : Finset E).erase = {{a, b, c}, {a, c, d}} ∧
      ({a, c} : Finset E).image ({a, b, c, d} : Finset E).erase = {{b, c, d}, {a, b, d}} := by
    obtain ⟨k₁, k₂, k₃, k₄⟩ := erase_eq hnd
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      simp [hnd]
    · rw [image_insert, image_singleton, k₂, k₄, pair_comm]
    · rw [image_insert, image_singleton, k₁, k₃]
  constructor
  · rintro ⟨a, b, c, d, w, S, hnd, hw, ha, hb, hc, hd, e, e', h₁, h₂⟩
    obtain ⟨k₂, k₃, k₄⟩ := key hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    refine ⟨{b, d}, {a, c}, Set.ncard_pair hnd.2.1.2, Set.ncard_pair hnd.1.2.1, ?_⟩
    rw [← coe_pair, ← coe_pair]
    refine (isFlip_iff_of_card fun σ hσ => by rw [hcard σ hσ, union_eq, k₂]).2 ⟨by simp, -w, S, ?_⟩
    rw [union_eq, k₃, k₄]
    exact ⟨hw.neg, by simp [hb, hd], by simp [ha, hc], e, e', h₁, h₂⟩
  · rintro ⟨P, N, hP, hN, hflip⟩
    obtain ⟨b, d, hbd, rfl⟩ := Set.ncard_eq_two.1 hP
    obtain ⟨a, c, hac, rfl⟩ := Set.ncard_eq_two.1 hN
    have hd : Disjoint ({b, d} : Set E) {a, c} := hflip.1.disjoint
    have hnd : [a, b, c, d].Nodup := by
      simp only [Set.disjoint_insert_left, Set.disjoint_singleton_left, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hd
      simp [hac, hbd, Ne.symm hd.1.1, Ne.symm hd.2.1, hd.1.2, Ne.symm hd.2.2]
    obtain ⟨k₂, k₃, k₄⟩ := key hnd
    rw [← coe_pair, ← coe_pair] at hflip
    obtain ⟨-, w, S, hw, hP, hN, e, e', h₁, h₂⟩ :=
      (isFlip_iff_of_card fun σ hσ => by rw [hcard σ hσ, union_eq, k₂]).1 hflip
    rw [union_eq] at hw e e' h₁ h₂
    rw [k₃] at e h₁
    rw [k₄] at e' h₂
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hP hN
    exact ⟨a, b, c, d, -w, S, hnd, hw.neg, neg_pos.2 hN.1, neg_neg_iff_pos.2 hP.1, neg_pos.2 hN.2,
      neg_neg_iff_pos.2 hP.2, e, e', h₁, h₂⟩

/-- **The 2–3 flip**: for a regular triangulation of a configuration in space this is the official
one. -/
theorem isTwoThreeFlip_iff {R R' : Finset (Finset E)}
    (hR : Geometry.IsRegularTriangulation (A : Set E) ((↑) '' (R : Set (Finset E))))
    (hcard : ∀ σ ∈ R, σ.card = 4) :
    IsTwoThreeFlip R R' ↔ PointConfiguration.IsTwoThreeFlip (id : E → E)
      ((↑) '' (R : Set (Finset E))) ((↑) '' (R' : Set (Finset E))) := by
  obtain ⟨h, -, rfl⟩ := exists_eq_simplices hR
  have key {a b c₀ c₁ c₂ : E} (hnd : [a, b, c₀, c₁, c₂].Nodup) :
      ({a, b} : Finset E) ∪ {c₀, c₁, c₂} = {a, b, c₀, c₁, c₂} ∧
      ({a, b, c₀, c₁, c₂} : Finset E).card = 5 ∧
      ({a, b} : Finset E).image ({a, b, c₀, c₁, c₂} : Finset E).erase =
        {{a, c₀, c₁, c₂}, {b, c₀, c₁, c₂}} ∧
      ({c₀, c₁, c₂} : Finset E).image ({a, b, c₀, c₁, c₂} : Finset E).erase =
        {{a, b, c₁, c₂}, {a, b, c₀, c₂}, {a, b, c₀, c₁}} := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext; simp; tauto
    · simp [hnd]
    · rw [image_insert, image_singleton, pair_comm]
      congr 1
      · ext; simp; grind
      · congr 1; ext; simp; grind
    · rw [image_insert, image_insert, image_singleton]
      congr 1
      · ext; simp; grind
      · congr 1
        · ext; simp; grind
        · congr 1; ext; simp; grind
  constructor
  · rintro ⟨a, b, c₀, c₁, c₂, w, S, hnd, hw, ha, hb, h0, h1, h2, e, e', h₁, h₂⟩
    obtain ⟨k₁, k₂, k₃, k₄⟩ := key hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    refine ⟨({a, b} : Finset E), ({c₀, c₁, c₂} : Finset E), ?_, ?_, ?_⟩
    · rw [Set.ncard_coe_finset, card_pair hnd.1.1]
    · rw [Set.ncard_coe_finset, card_eq_three]
      exact ⟨c₀, c₁, c₂, hnd.2.2.1.1, hnd.2.2.1.2, hnd.2.2.2.1, rfl⟩
    refine (isFlip_iff_of_card fun σ hσ => by rw [hcard σ hσ, k₁, k₂]).2 ⟨by simp, w, S, ?_⟩
    rw [k₁, k₃, k₄]
    exact ⟨hw, by simp [ha, hb], by simp [h0, h1, h2], e, e', h₁, h₂⟩
  · rintro ⟨P, N, hP, hN, hflip⟩
    obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.1 hP
    obtain ⟨c₀, c₁, c₂, h01, h02, h12, rfl⟩ := Set.ncard_eq_three.1 hN
    have hd : Disjoint ({a, b} : Set E) {c₀, c₁, c₂} := hflip.1.disjoint
    have hnd : [a, b, c₀, c₁, c₂].Nodup := by
      simp only [Set.disjoint_insert_left, Set.disjoint_singleton_left, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hd
      simp [hab, h01, h02, h12, hd]
    obtain ⟨k₁, k₂, k₃, k₄⟩ := key hnd
    rw [← coe_pair, show ({c₀, c₁, c₂} : Set E) = ({c₀, c₁, c₂} : Finset E) by simp] at hflip
    obtain ⟨-, w, S, hw, hP, hN, e, e', h₁, h₂⟩ :=
      (isFlip_iff_of_card fun σ hσ => by rw [hcard σ hσ, k₁, k₂]).1 hflip
    rw [k₁] at hw e e' h₁ h₂
    rw [k₃] at e h₁
    rw [k₄] at e' h₂
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hP hN
    exact ⟨a, b, c₀, c₁, c₂, w, S, hnd, hw, hP.1, hP.2, hN.1, hN.2.1, hN.2.2, e, e', h₁, h₂⟩

/-- An independent subset `G` with one point less than a simplex spans the configuration together
with any point off it. -/
theorem affineSpan_insert_eq {G σ : Finset E} (hσ : IsBasisIn A σ) (hG : G ⊆ A)
    (hi : AffineIndependent ℝ ((↑) : G → E)) (hcard : σ.card = G.card + 1) {g : E →ᵃ[ℝ] ℝ}
    (hg : ∀ p ∈ G, g p = 0) {q : E} (hq : q ∈ A) (hgq : g q ≠ 0) :
    affineSpan ℝ ((insert q G : Finset E) : Set E) = affineSpan ℝ (A : Set E) := by
  have hqG : q ∉ G := fun h => hgq (hg q h)
  have hi' : AffineIndependent ℝ ((↑) : ↥(insert q G) → E) := by
    refine affineIndependent_iff_dependence.2 fun v hv => ?_
    have h₀ := hv.sum_mul_affine g
    rw [sum_insert hqG, sum_eq_zero fun p hp => by rw [hg p hp, mul_zero], add_zero] at h₀
    refine affineIndependent_iff_dependence.1 hi v
      (hv.restrict (subset_insert q G) fun p hp hpG => ?_)
    rw [(mem_insert.1 hp).resolve_right hpG]
    exact (mul_eq_zero.1 h₀).resolve_right hgq
  have : FiniteDimensional ℝ (affineSpan ℝ (A : Set E)).direction := by
    rw [direction_affineSpan]
    exact finiteDimensional_vectorSpan_of_finite ℝ A.finite_toSet
  have h₁ := hi'.affineSpan_eq_of_le_of_card_eq_finrank_add_one (sp := affineSpan ℝ (A : Set E))
    (affineSpan_mono ℝ (by
      rw [Subtype.range_coe_subtype]
      exact coe_subset.2 (insert_subset hq hG))) (by
      rw [← hσ.span, direction_affineSpan]
      have := hσ.indep.finrank_vectorSpan (n := G.card) (by rw [Fintype.card_coe, hcard])
      rw [Subtype.range_coe_subtype] at this
      rw [Fintype.card_coe, card_insert_of_notMem hqG]
      exact congrArg (· + 1) this.symm)
  rwa [Subtype.range_coe_subtype] at h₁

/-- Two facets with a common side and further points on the same side of it are equal. -/
theorem eq_of_mul_pos {C C' G : Finset E} (hC : IsFacet A h C) (hC' : IsFacet A h C')
    (hG : G ⊆ C) (hG' : G ⊆ C') {g : E →ᵃ[ℝ] ℝ} (hg : ∀ p ∈ G, g p = 0)
    (hspan : ∀ q ∈ A, g q ≠ 0 →
      affineSpan ℝ ((insert q G : Finset E) : Set E) = affineSpan ℝ (A : Set E))
    {q q' : E} (hq : q ∈ C) (hq' : q' ∈ C') (hgg : 0 < g q * g q') : C = C' := by
  rcases mul_pos_iff.1 hgg with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact hC.eq_of_same_side hC' hG hG' (g := -g) (fun p hp => by simp [hg p hp])
      (fun r hr h => hspan r hr (by simpa using h)) hq hq' (by simpa) (by simpa)
  · exact hC.eq_of_same_side hC' hG hG' hg hspan hq hq' h₁ h₂

/-- A simplex with the side `G` has one further vertex.  There an affine function that vanishes on
`G`, but not on the configuration, is not zero. -/
theorem exists_apex {G σ : Finset E} (hσ : σ ∈ simplices A h) (hG : G ⊆ σ)
    (hcard : σ.card = G.card + 1) {g : E →ᵃ[ℝ] ℝ} (hg : ∀ p ∈ G, g p = 0) {q₀ : E}
    (hq₀ : q₀ ∈ A) (hgq₀ : g q₀ ≠ 0) :
    ∃ q ∈ A, g q ≠ 0 ∧ σ = insert q G := by
  obtain ⟨hF, -⟩ := mem_simplices.1 hσ
  obtain ⟨q, hq⟩ : (σ \ G).Nonempty := card_pos.1 (by rw [card_sdiff_of_subset hG]; omega)
  obtain ⟨hqσ, hqG⟩ := mem_sdiff.1 hq
  have e : insert q G = σ := eq_of_subset_of_card_le (insert_subset hqσ hG)
    (by rw [card_insert_of_notMem hqG, hcard])
  refine ⟨q, hF.subset hqσ, fun h0 => hgq₀ ?_, e.symm⟩
  have h₁ := eqOn_affineSpan (f := g) (g := AffineMap.const ℝ E (0 : ℝ)) (s := (σ : Set E))
    (fun r hr => ?_) (hF.span ▸ subset_affineSpan ℝ _ (mem_coe.2 hq₀))
  · simpa using h₁
  · rw [← e, coe_insert] at hr
    rcases hr with rfl | hr
    · simpa using h0
    · simpa using hg r hr

/-- **The 2–2 flip in space**: for a regular triangulation of a configuration this is the official
one. -/
theorem isTwoTwoFlip_iff {R R' : Finset (Finset E)}
    (hR : Geometry.IsRegularTriangulation (A : Set E) ((↑) '' (R : Set (Finset E))))
    (hcard : ∀ σ ∈ R, σ.card = 4) :
    IsTwoTwoFlip A R R' ↔ PointConfiguration.IsTwoTwoFlip (id : E → E)
      ((↑) '' (R : Set (Finset E))) ((↑) '' (R' : Set (Finset E))) := by
  obtain ⟨h, hh, rfl⟩ := exists_eq_simplices hR
  have hsets {a b c d : E} (hnd : [a, b, c, d].Nodup) (Q : Finset E) :
      (({b, d} : Finset E).biUnion fun x => (Q.image singleton).image
        (({a, b, c, d} : Finset E).erase x ∪ ·)) =
          Q.biUnion (fun q => {{a, b, c, q}, {a, c, d, q}}) ∧
      (({a, c} : Finset E).biUnion fun x => (Q.image singleton).image
        (({a, b, c, d} : Finset E).erase x ∪ ·)) =
          Q.biUnion (fun q => {{b, c, d, q}, {a, b, d, q}}) := by
    obtain ⟨k₁, k₂, k₃, k₄⟩ := erase_eq hnd
    constructor
    · ext σ
      simp only [mem_biUnion, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, k₂, k₄,
        image_image, mem_image, Function.comp_apply, ← exists_or, ← and_or_left]
      refine exists_congr fun q => and_congr_right fun _ => ?_
      rw [or_comm]
      simp [insert_union, eq_comm]
    · ext σ
      simp only [mem_biUnion, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, k₁, k₃,
        image_image, mem_image, Function.comp_apply, ← exists_or, ← and_or_left]
      refine exists_congr fun q => and_congr_right fun _ => ?_
      simp [insert_union, eq_comm]
  constructor
  · rintro ⟨a, b, c, d, w, g, Q, S, hnd, hw, ha, hb, hc, hd, ga, gb, gc, gd, hQA, hcase, e, e',
      h₁, h₂⟩
    obtain ⟨s₁, s₂⟩ := hsets hnd Q
    have hgZ : ∀ p ∈ ({a, b, c, d} : Finset E), g p = 0 := by simp [ga, gb, gc, gd]
    have hgQ : ∀ q ∈ Q, g q ≠ 0 := by
      rcases hcase with ⟨q, rfl, hq, -⟩ | ⟨q, q', rfl, hq, hq'⟩
      · simp [hq.ne']
      · simp [hq.ne', hq'.ne]
    obtain ⟨q₀, hq₀⟩ : Q.Nonempty := by
      rcases hcase with ⟨q, rfl, -⟩ | ⟨q, q', rfl, -⟩ <;> simp
    rw [← s₁] at e h₁
    rw [← s₂] at e' h₂
    have hZ : ({a, b, c, d} : Finset E).card = 4 := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      simp [hnd]
    have hmem (x : E) (hx : x ∈ ({b, d} : Finset E)) (q : E) (hq : q ∈ Q) :
        ({a, b, c, d} : Finset E).erase x ∪ {q} ∈ simplices A h := by
      rw [e]
      exact mem_union_right _ (mem_biUnion.2 ⟨x, hx, mem_image_of_mem _ (mem_image_of_mem _ hq)⟩)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    refine ⟨{b, d}, {a, c}, Set.ncard_pair hnd.2.1.2, Set.ncard_pair hnd.1.2.1, ?_⟩
    rw [← coe_pair, ← coe_pair]
    have hcirc : PointConfiguration.IsCircuit (id : E → E) (({b, d} : Finset E) : Set E)
        ({a, c} : Finset E) := by
      refine isCircuit_of_isDependence (w := -w) (by rw [union_eq]; exact hw.neg) (by simp [hb, hd])
        (by simp [ha, hc]) (by simp) (x := b) (by simp) ?_
      rw [union_eq]
      exact (mem_simplices.1 (hmem b (by simp) q₀ hq₀)).2.mono (coe_subset.2 subset_union_left)
    rw [isFlip_iff, union_eq]
    refine ⟨hcirc, Q.image singleton, S, ⟨{q₀}, mem_image_of_mem _ hq₀⟩, fun τ hτ => ?_,
      fun σ hσ x hx hs => ?_, e, e', h₂⟩
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hτ
      exact disjoint_singleton_left.2 fun h => hgQ q hq (hgZ q h)
    · have hxZ : x ∈ ({a, b, c, d} : Finset E) := by
        simp only [mem_insert, mem_singleton] at hx ⊢
        tauto
      have hZx := card_erase_add_one hxZ
      have hσ' : σ ∈ simplices A h := e ▸ mem_union_left _ hσ
      have hgx : ∀ p ∈ ({a, b, c, d} : Finset E).erase x, g p = 0 := fun p hp =>
        hgZ p (mem_of_mem_erase hp)
      have hcσ : σ.card = (({a, b, c, d} : Finset E).erase x).card + 1 := by rw [hcard σ hσ']; omega
      obtain ⟨q', hq'A, hgq', rfl⟩ := exists_apex hσ' hs hcσ hgx (hQA hq₀) (hgQ q₀ hq₀)
      obtain ⟨q, hq, hqq'⟩ : ∃ q ∈ Q, 0 < g q * g q' := by
        rcases hcase with ⟨q, rfl, hq, hA⟩ | ⟨q, r, rfl, hq, hr⟩
        · exact ⟨q, by simp, mul_pos hq ((hA q' hq'A).lt_of_ne' hgq')⟩
        · rcases hgq'.lt_or_gt with h | h
          · exact ⟨r, by simp, mul_pos_of_neg_of_neg hr h⟩
          · exact ⟨q, by simp, mul_pos hq h⟩
      have hF := mem_simplices.1 hσ'
      have := eq_of_mul_pos (mem_simplices.1 (hmem x hx q hq)).1 hF.1 subset_union_left hs hgx
        (fun r hr hgr => affineSpan_insert_eq (hF.1.isBasisIn hF.2) (hs.trans hF.1.subset)
          (hF.2.mono (coe_subset.2 hs)) hcσ hgx hr hgr) (q := q) (q' := q') (by simp) (by simp) hqq'
      refine disjoint_left.1 h₁ hσ (this ▸ ?_)
      exact mem_biUnion.2 ⟨x, hx, mem_image_of_mem _ (mem_image_of_mem _ hq)⟩
  · rintro ⟨P, N, hP, hN, hflip⟩
    obtain ⟨b, d, hbd, rfl⟩ := Set.ncard_eq_two.1 hP
    obtain ⟨a, c, hac, rfl⟩ := Set.ncard_eq_two.1 hN
    have hd : Disjoint ({b, d} : Set E) {a, c} := hflip.1.disjoint
    have hnd : [a, b, c, d].Nodup := by
      simp only [Set.disjoint_insert_left, Set.disjoint_singleton_left, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hd
      simp [hac, hbd, Ne.symm hd.1.1, Ne.symm hd.2.1, hd.1.2, Ne.symm hd.2.2]
    rw [← coe_pair, ← coe_pair, isFlip_iff, union_eq] at hflip
    obtain ⟨hcirc, L, S, hL, hLd, hS, e, e', h₂⟩ := hflip
    obtain ⟨w, hw, hwP, hwN⟩ := exists_isDependence hcirc
    rw [union_eq] at hw
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hwP hwN
    have hZ : (({a, b, c, d} : Finset E).erase b).card = 3 := by
      rw [(erase_eq hnd).2.1]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      simp [hnd]
    have hmem (τ : Finset E) (hτ : τ ∈ L) : ({a, b, c, d} : Finset E).erase b ∪ τ ∈ simplices A h :=
      e ▸ mem_union_right _ (mem_biUnion.2 ⟨b, by simp, mem_image_of_mem _ hτ⟩)
    -- the members of the link are points
    have hpoint (τ : Finset E) (hτ : τ ∈ L) : ∃ q, τ = {q} := by
      have h₁ := hcard _ (hmem τ hτ)
      rw [card_union_of_disjoint ((hLd τ hτ).symm.mono_left (erase_subset _ _)), hZ] at h₁
      exact card_eq_one.1 (by omega)
    obtain ⟨Q, rfl⟩ : ∃ Q : Finset E, L = Q.image singleton := by
      refine ⟨A.filter fun q => {q} ∈ L, Finset.ext fun τ => ⟨fun hτ => ?_, fun hτ => ?_⟩⟩
      · obtain ⟨q, rfl⟩ := hpoint τ hτ
        exact mem_image_of_mem _ (mem_filter.2
          ⟨(mem_simplices.1 (hmem _ hτ)).1.subset (by simp), hτ⟩)
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 hτ
        exact (mem_filter.1 hq).2
    obtain ⟨q₀, hq₀⟩ := image_nonempty.1 hL
    have hmem' (q : E) (hq : q ∈ Q) := mem_simplices.1 (hmem {q} (mem_image_of_mem _ hq))
    have hQA : Q ⊆ A := fun q hq => (hmem' q hq).1.subset (by simp)
    have hQZ (q : E) (hq : q ∈ Q) : q ∉ ({a, b, c, d} : Finset E) :=
      disjoint_singleton_left.1 (hLd {q} (mem_image_of_mem _ hq))
    -- an affine function that vanishes on the plane of the quadrilateral
    obtain ⟨g, hg⟩ : ∃ g : E →ᵃ[ℝ] ℝ, ∀ p ∈ ({a, b, c, d} : Finset E).erase b ∪ {q₀},
        g p = if p = q₀ then 1 else 0 := exists_affine_eqOn (hmem' q₀ hq₀).2 _
    have hgq₀ : g q₀ = 1 := by rw [hg q₀ (by simp), if_pos rfl]
    have hgG (p : E) (hp : p ∈ ({a, b, c, d} : Finset E).erase b) : g p = 0 := by
      rw [hg p (mem_union_left _ hp), if_neg]
      rintro rfl
      exact hQZ p hq₀ (mem_of_mem_erase hp)
    have hgZ (p : E) (hp : p ∈ ({a, b, c, d} : Finset E)) : g p = 0 := by
      by_cases hpb : p = b
      · have h₁ := hw.sum_mul_affine g
        rw [← add_sum_erase _ _ hp, hpb, sum_eq_zero fun p hp => by rw [hgG p hp, mul_zero],
          add_zero] at h₁
        exact hpb ▸ (mul_eq_zero.1 h₁).resolve_left hwP.1.ne'
      · exact hgG p (mem_erase.2 ⟨hpb, hp⟩)
    have hcσ (q : E) (hq : q ∈ Q) : (({a, b, c, d} : Finset E).erase b ∪ {q}).card =
        (({a, b, c, d} : Finset E).erase b).card + 1 := by
      rw [hcard _ (hmem {q} (mem_image_of_mem _ hq)), hZ]
    have hgQ (q : E) (hq : q ∈ Q) : g q ≠ 0 := by
      obtain ⟨r, -, hr, he⟩ := exists_apex (hmem {q} (mem_image_of_mem _ hq)) subset_union_left
        (hcσ q hq) hgG (hQA hq₀) (by rw [hgq₀]; exact one_ne_zero)
      have hr' : r ∈ ({a, b, c, d} : Finset E).erase b ∪ {q} := he ▸ mem_insert_self r _
      rcases mem_union.1 hr' with h | h
      · exact absurd (hgG r h) hr
      · rwa [← mem_singleton.1 h]
    have hspan : ∀ q ∈ A, g q ≠ 0 →
        affineSpan ℝ ((insert q (({a, b, c, d} : Finset E).erase b) : Finset E) : Set E) =
          affineSpan ℝ (A : Set E) := fun q hq hgq =>
      affineSpan_insert_eq ((hmem' q₀ hq₀).1.isBasisIn (hmem' q₀ hq₀).2)
        (subset_union_left.trans (hmem' q₀ hq₀).1.subset)
        ((hmem' q₀ hq₀).2.mono (coe_subset.2 subset_union_left)) (hcσ q₀ hq₀) hgG hq hgq
    have huniq (q : E) (hq : q ∈ Q) (r : E) (hr : r ∈ Q) (h : 0 < g q * g r) : q = r := by
      have h₁ := eq_of_mul_pos (hmem' q hq).1 (hmem' r hr).1 subset_union_left subset_union_left hgG
        hspan (q := q) (q' := r) (by simp) (by simp) h
      have h₂ : q ∈ ({a, b, c, d} : Finset E).erase b ∪ {r} := h₁ ▸ by simp
      rcases mem_union.1 h₂ with h | h
      · exact absurd (mem_of_mem_erase h) (hQZ q hq)
      · exact mem_singleton.1 h
    obtain ⟨s₁, s₂⟩ := hsets hnd Q
    refine ⟨a, b, c, d, -w, g, Q, S, hnd, hw.neg, neg_pos.2 hwN.1, neg_neg_iff_pos.2 hwP.1,
      neg_pos.2 hwN.2, neg_neg_iff_pos.2 hwP.2, ?_, hgZ b (by simp), ?_, ?_, hQA, ?_, by rw [e, s₁],
      by rw [e', s₂], ?_, by rwa [← s₂]⟩
    · exact hgZ a (by simp)
    · exact hgZ c (by simp)
    · exact hgZ d (by simp)
    · by_cases hneg : ∃ p ∈ A, g p < 0
      · obtain ⟨C, hC, hGC, q, hqC, hgq⟩ :=
          (hmem' q₀ hq₀).1.exists_neighbour subset_union_left hgG hspan hneg
        have hC' := hh.mem_simplices.2 hC
        rw [e, mem_union] at hC'
        have hqQ : q ∈ Q := by
          rcases hC' with hC' | hC'
          · exact absurd hGC (hS C hC' b (by simp))
          · simp only [mem_biUnion, mem_image] at hC'
            obtain ⟨x, -, _, ⟨r, hr, rfl⟩, rfl⟩ := hC'
            rcases mem_union.1 hqC with h | h
            · exact absurd (hgZ q (mem_of_mem_erase h)) hgq.ne
            · exact mem_singleton.1 h ▸ hr
        refine Or.inr ⟨q₀, q, Finset.ext fun r => ⟨fun hr => ?_, fun hr => ?_⟩, ?_, hgq⟩
        · rcases (hgQ r hr).lt_or_gt with h | h
          · simp [huniq r hr q hqQ (mul_pos_of_neg_of_neg h hgq)]
          · simp [huniq r hr q₀ hq₀ (by rwa [hgq₀, mul_one])]
        · rcases mem_insert.1 hr with rfl | hr
          exacts [hq₀, mem_singleton.1 hr ▸ hqQ]
        · rw [hgq₀]
          exact one_pos
      · push Not at hneg
        refine Or.inl ⟨q₀, eq_singleton_iff_unique_mem.2 ⟨hq₀, fun r hr => ?_⟩, ?_, hneg⟩
        · exact huniq r hr q₀ hq₀ (by
            rw [hgq₀, mul_one]
            exact (hneg r (hQA hr)).lt_of_ne' (hgQ r hr))
        · rw [hgq₀]
          exact one_pos
    · rw [← s₁]
      refine disjoint_left.2 fun σ hσ hσ' => ?_
      simp only [mem_biUnion, mem_image] at hσ'
      obtain ⟨x, hx, τ, -, rfl⟩ := hσ'
      exact hS _ hσ x hx subset_union_left

end Published3.Links.RegularFlip
