import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Rim
import Canon.Other.Proofs.Lemmas.Manifold.PL.Polyhedron
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.SemilocallySimplyConnected
import Canon.Other.Proofs.Lemmas.Topology.InjectiveTrans
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Convex.PathConnected

/-!
# Labels of segments in a fundamental group

Let `ρ` be a map on a subset `R` of a vector space. A segment in `R` gets as label the class of
its image, closed up by fixed paths from a base point. Labels compose along a segment and around
a triangle in `R`, and the product along a simple closed polygon in `R` is non-trivial exactly
when `ρ` is essential on the polygon.
-/

open Set Topology
open scoped unitInterval
open Canon.TriangleSurface

noncomputable section

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Type*} [TopologicalSpace Y]
  {y₀ a b c : Y}

/-- The class of a path between points joined to the base point, closed up by chosen paths. -/
def loopAt (ha : Joined y₀ a) (hb : Joined y₀ b) (q : Path.Homotopic.Quotient a b) :
    FundamentalGroup Y y₀ :=
  FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk ha.somePath).trans
    (q.trans (Path.Homotopic.Quotient.mk hb.somePath).symm))

/-- Closing up respects composition, in the order of the fundamental group. -/
theorem loopAt_trans (ha : Joined y₀ a) (hb : Joined y₀ b) (hc : Joined y₀ c)
    (q : Path.Homotopic.Quotient a b) (q' : Path.Homotopic.Quotient b c) :
    loopAt ha hc (q.trans q') = loopAt hb hc q' * loopAt ha hb q := by
  show _ = ((loopAt ha hb q : Path.Homotopic.Quotient y₀ y₀).trans (loopAt hb hc q') : _)
  simp only [loopAt, FundamentalGroup.fromPath, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk hb.somePath).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- A closed-up constant path is trivial. -/
theorem loopAt_refl (ha : Joined y₀ a) :
    loopAt ha ha (Path.Homotopic.Quotient.refl a) = 1 := by
  simp only [loopAt, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]
  rfl

/-- Closing up is injective. -/
theorem loopAt_eq_one_iff (ha : Joined y₀ a) (q : Path.Homotopic.Quotient a a) :
    loopAt ha ha q = 1 ↔ q = Path.Homotopic.Quotient.refl a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ loopAt_refl ha⟩
  have h' : (Path.Homotopic.Quotient.mk ha.somePath).trans
      (q.trans (Path.Homotopic.Quotient.mk ha.somePath).symm) =
      Path.Homotopic.Quotient.refl y₀ := h
  have := congrArg (fun r ↦ (Path.Homotopic.Quotient.mk ha.somePath).symm.trans
    (r.trans (Path.Homotopic.Quotient.mk ha.somePath))) h'
  simpa [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.mk ha.somePath).symm] using this

variable {R : Set E} {u v w : E}

/-- The straight path between two points of `R` with their segment in `R`. -/
def segPath (h : segment ℝ u v ⊆ R) :
    Path (⟨u, h (left_mem_segment ℝ u v)⟩ : R) ⟨v, h (right_mem_segment ℝ u v)⟩ where
  toFun t := ⟨Path.segment u v t, h (Path.range_segment u v ▸ mem_range_self t)⟩
  continuous_toFun := (Path.segment u v).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment u v).source
  target' := Subtype.ext (Path.segment u v).target

/-- The straight path runs through the segment. -/
theorem range_segPath (h : segment ℝ u v ⊆ R) :
    range (fun t ↦ (segPath h t : E)) = segment ℝ u v :=
  Path.range_segment u v

/-- A straight path between different points is injective. -/
theorem injective_segPath (h : segment ℝ u v ⊆ R) (hne : u ≠ v) :
    Function.Injective (segPath h) := by
  intro s t hst
  have hst' : Path.segment u v s = Path.segment u v t := congrArg Subtype.val hst
  rw [Path.segment_apply, Path.segment_apply] at hst'
  exact Subtype.ext (AffineMap.lineMap_injective ℝ hne hst')

/-- Paths with common ends in a convex part of `R` are homotopic. -/
theorem homotopic_of_convex {C : Set E} (hC : Convex ℝ C) (hCR : C ⊆ R) {x y : R}
    (p q : Path x y) (hp : ∀ t, (p t : E) ∈ C) (hq : ∀ t, (q t : E) ∈ C) : p.Homotopic q :=
  ⟨{  toFun := fun z ↦ ⟨(1 - (z.1 : ℝ)) • (p z.2 : E) + (z.1 : ℝ) • (q z.2 : E),
        hCR (hC (hp z.2) (hq z.2) (sub_nonneg.2 z.1.2.2) z.1.2.1 (sub_add_cancel _ _))⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun t ↦ Subtype.ext (by simp)
      map_one_left := fun t ↦ Subtype.ext (by simp)
      prop' := fun s t ht ↦ Subtype.ext (by
        rcases ht with rfl | rfl <;> simp [← add_smul]) }⟩

variable (ρ : C(R, Y)) (y₀)

open Classical in
/-- The label of the oriented segment from `u` to `v`: the closed-up class of the image of the
straight path from `v` to `u`, so that labels multiply along walks. -/
def rimLabel (u v : E) : FundamentalGroup Y y₀ :=
  if h : ∃ h : segment ℝ v u ⊆ R, Joined y₀ (ρ ⟨v, h (left_mem_segment ℝ v u)⟩) then
    loopAt h.2 (h.2.trans ⟨(segPath h.1).map ρ.continuous⟩)
      (Path.Homotopic.Quotient.mk ((segPath h.1).map ρ.continuous))
  else 1

variable {y₀}

/-- The label of a segment in `R` over the component of the base point. -/
theorem rimLabel_of_subset (h : segment ℝ v u ⊆ R)
    (hv : Joined y₀ (ρ ⟨v, h (left_mem_segment ℝ v u)⟩))
    (hu : Joined y₀ (ρ ⟨u, h (right_mem_segment ℝ v u)⟩)) :
    rimLabel y₀ ρ u v =
      loopAt hv hu (Path.Homotopic.Quotient.mk ((segPath h).map ρ.continuous)) := by
  rw [rimLabel, dif_pos ⟨h, hv⟩]

variable (y₀) in
/-- Reversing a segment inverts its label. -/
theorem rimLabel_symm (u v : E) : rimLabel y₀ ρ v u = (rimLabel y₀ ρ u v)⁻¹ := by
  by_cases h : ∃ h : segment ℝ v u ⊆ R, Joined y₀ (ρ ⟨v, h (left_mem_segment ℝ v u)⟩)
  · obtain ⟨h, hv⟩ := h
    have hu : Joined y₀ (ρ ⟨u, h (right_mem_segment ℝ v u)⟩) :=
      hv.trans ⟨(segPath h).map ρ.continuous⟩
    have h' : segment ℝ u v ⊆ R := segment_symm ℝ v u ▸ h
    have hp : (segPath h').map ρ.continuous = ((segPath h).map ρ.continuous).symm := by
      ext t
      simp only [Path.map_coe, Path.symm_apply, Function.comp_apply]
      exact congrArg ρ (Subtype.ext (by
        show Path.segment u v t = Path.segment v u (σ t)
        simp [Path.segment_apply, AffineMap.lineMap_apply_one_sub]))
    rw [rimLabel_of_subset ρ h' hu hv, rimLabel_of_subset ρ h hv hu, eq_inv_iff_mul_eq_one,
      ← loopAt_trans, hp, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm,
      loopAt_refl]
  · rw [rimLabel, rimLabel, dif_neg h, dif_neg, inv_one]
    rintro ⟨h', hu⟩
    exact h ⟨segment_symm ℝ u v ▸ h', hu.trans ⟨(segPath h').map ρ.continuous⟩⟩

/-- The labels multiply around a triangle in `R`, and so along a segment in `R` split at one of
its points. -/
theorem rimLabel_mul {C : Set E} (hC : Convex ℝ C) (hCR : C ⊆ R) (hu : u ∈ C) (hv : v ∈ C)
    (hw : w ∈ C) :
    rimLabel y₀ ρ u v * rimLabel y₀ ρ v w = rimLabel y₀ ρ u w := by
  have hs : ∀ {p q : E}, p ∈ C → q ∈ C → segment ℝ p q ⊆ C := fun hp hq ↦
    convex_iff_segment_subset.1 hC hp hq
  by_cases hj : Joined y₀ (ρ ⟨u, hCR hu⟩)
  swap
  · have hone : ∀ {p q : E}, p ∈ C → q ∈ C → rimLabel y₀ ρ p q = 1 := fun {p q} hp hq ↦ by
      refine dif_neg ?_
      rintro ⟨h, hqj⟩
      exact hj (hqj.trans ⟨(segPath ((hs hq hu).trans hCR)).map ρ.continuous⟩)
    rw [hone hu hv, hone hv hw, hone hu hw, one_mul]
  have hvu := (hs hv hu).trans hCR
  have hwv := (hs hw hv).trans hCR
  have hwu := (hs hw hu).trans hCR
  have hjv : Joined y₀ (ρ ⟨v, hCR hv⟩) := hj.trans ⟨((segPath hvu).map ρ.continuous).symm⟩
  have hjw : Joined y₀ (ρ ⟨w, hCR hw⟩) := hjv.trans ⟨((segPath hwv).map ρ.continuous).symm⟩
  rw [rimLabel_of_subset ρ hvu hjv hj, rimLabel_of_subset ρ hwv hjw hjv,
    rimLabel_of_subset ρ hwu hjw hj, ← loopAt_trans, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.map_trans]
  refine congrArg _ (Path.Homotopic.Quotient.eq.2 ?_)
  refine (homotopic_of_convex hC hCR _ _ (fun t ↦ ?_) fun t ↦ ?_).map ρ
  · rw [Path.trans_apply]
    split_ifs
    · exact hs hw hv (range_segPath hwv ▸ mem_range_self _)
    · exact hs hv hu (range_segPath hvu ▸ mem_range_self _)
  · exact hs hw hu (range_segPath hwu ▸ mem_range_self _)

/-- Labels which differ by values at the ends of each step give products which differ by values
at the ends of the path. -/
theorem pathProd_conj {β G : Type*} [Group G] (ℓ ℓ' : β → β → G) (d : β → G) :
    ∀ (x : β) (l : List β), (∀ p ∈ (x :: l).zip l, ℓ' p.1 p.2 = (d p.1)⁻¹ * ℓ p.1 p.2 * d p.2) →
      pathProd ℓ' (x :: l) =
        (d x)⁻¹ * pathProd ℓ (x :: l) * d ((x :: l).getLast (List.cons_ne_nil x l))
  | x, [], _ => by simp [pathProd]
  | x, y :: l, h => by
    rw [List.zip_cons_cons] at h
    simp only [pathProd, List.getLast_cons (List.cons_ne_nil y l),
      h (x, y) List.mem_cons_self, pathProd_conj ℓ ℓ' d y l fun p hp ↦ h p (List.mem_cons_of_mem _ hp)]
    group

/-- The steps of a closed list are those of the list and the closing one. -/
theorem zip_append_singleton {β : Type*} (x z : β) : ∀ l : List β,
    (x :: l).zip (l ++ [z]) = (x :: l).zip l ++ [((x :: l).getLast (List.cons_ne_nil x l), z)]
  | [] => rfl
  | y :: l => by
    rw [List.cons_append, List.zip_cons_cons, List.zip_cons_cons, zip_append_singleton y z l,
      List.getLast_cons (List.cons_ne_nil y l), List.cons_append]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The cyclic pairs of a list. -/
theorem cyclicPairs_eq_zip [DecidableEq E] (x : E) (l : List E) :
    cyclicPairs (x :: l) = (x :: l).zip l ++ [((x :: l).getLast (List.cons_ne_nil x l), x)] := by
  rw [cyclicPairs, List.rotate_cons_succ, List.rotate_zero, zip_append_singleton]

omit [NormedSpace ℝ E] in
/-- The points on two joined paths in `R`. -/
theorem range_trans_coe {p q r : R} (P : Path p q) (Q : Path q r) :
    range (fun t ↦ ((P.trans Q) t : E)) =
      range (fun t ↦ (P t : E)) ∪ range fun t ↦ (Q t : E) := by
  have h : ∀ {a b : R} (S : Path a b), range (fun t ↦ (S t : E)) = Subtype.val '' range S :=
    fun S ↦ range_comp Subtype.val S
  rw [h, h, h, Path.trans_range, image_union]

/-- A walk with segments in `R` is traced backwards by a path in `R` whose closed-up class is the
product of its labels; the path is injective when the walk is simple. -/
theorem exists_walk_path : ∀ (x : E) (l : List E) (z : E),
    (x :: l).getLast (List.cons_ne_nil x l) = z → ∀ hx : x ∈ R,
    (∀ p ∈ (x :: l).zip l, segment ℝ p.1 p.2 ⊆ R) → Joined y₀ (ρ ⟨x, hx⟩) →
    ∃ (hz : z ∈ R) (P : Path (⟨z, hz⟩ : R) ⟨x, hx⟩),
      (∀ (h : Joined y₀ (ρ ⟨z, hz⟩)) (h' : Joined y₀ (ρ ⟨x, hx⟩)), pathProd (rimLabel y₀ ρ)
        (x :: l) = loopAt h h' (Path.Homotopic.Quotient.mk (P.map ρ.continuous))) ∧
      range (fun t ↦ (P t : E)) = {x} ∪ (⋃ p ∈ (x :: l).zip l, segment ℝ p.1 p.2) ∧
      (l ≠ [] → (x :: l).Nodup → (∀ p ∈ (x :: l).zip l, ∀ q ∈ (x :: l).zip l, p ≠ q →
        segment ℝ p.1 p.2 ∩ segment ℝ q.1 q.2 ⊆ ({p.1, p.2} ∩ {q.1, q.2} : Set E)) →
          Function.Injective P)
  | x, [], z, hz, hx, _, _ => by
    obtain rfl : x = z := hz
    refine ⟨hx, Path.refl _, fun h h' ↦ ?_, ?_, fun h ↦ absurd rfl h⟩
    · simp only [pathProd]
      rw [show (Path.refl (⟨x, hx⟩ : R)).map ρ.continuous = Path.refl _ from Path.ext rfl,
        Path.Homotopic.Quotient.mk_refl, loopAt_refl]
    · simp
  | x, [y], z, hz, hx, hseg, hj => by
    obtain rfl : y = z := hz
    have hyx : segment ℝ y x ⊆ R := segment_symm ℝ x y ▸ hseg (x, y) List.mem_cons_self
    refine ⟨hyx (left_mem_segment ℝ y x), segPath hyx, fun h h' ↦ ?_, ?_, fun _ hnd _ ↦ ?_⟩
    · simp only [pathProd, mul_one]
      exact rimLabel_of_subset ρ hyx h h'
    · simp [range_segPath, segment_symm ℝ y x, left_mem_segment ℝ x y]
    · exact injective_segPath hyx fun e ↦ (List.nodup_cons.1 hnd).1 (by simp [e])
  | x, y :: y' :: l, z, hz, hx, hseg, hj => by
    rw [List.zip_cons_cons] at hseg
    have hyx : segment ℝ y x ⊆ R := segment_symm ℝ x y ▸ hseg (x, y) List.mem_cons_self
    have hy : y ∈ R := hyx (left_mem_segment ℝ y x)
    have hjy : Joined y₀ (ρ ⟨y, hy⟩) := hj.trans ⟨((segPath hyx).map ρ.continuous).symm⟩
    obtain ⟨hzR, P, hP, hrange, hinj⟩ := exists_walk_path y (y' :: l) z
      ((List.getLast_cons (List.cons_ne_nil _ _)).symm.trans hz) hy
      (fun p hp ↦ hseg p (List.mem_cons_of_mem _ hp)) hjy
    refine ⟨hzR, P.trans (segPath hyx), fun h h' ↦ ?_, ?_, fun _ hnd hsimple ↦ ?_⟩
    · rw [pathProd, hP h hjy, rimLabel_of_subset ρ hyx hjy h', ← loopAt_trans,
        ← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans]
    · rw [range_trans_coe, hrange, range_segPath, List.zip_cons_cons (a := x)]
      simp only [List.mem_cons, iUnion_or, iUnion_union_distrib, iUnion_iUnion_eq_left,
        segment_symm ℝ y x]
      have hxs : x ∈ segment ℝ x y := left_mem_segment ℝ x y
      have hys : y ∈ segment ℝ x y := right_mem_segment ℝ x y
      ext w
      simp only [mem_union, mem_singleton_iff, mem_iUnion]
      constructor
      · rintro ((rfl | h) | h)
        exacts [.inr (.inl hys), .inr (.inr h), .inr (.inl h)]
      · rintro (rfl | h | h)
        exacts [.inr hxs, .inr h, .inl (.inr h)]
    · rw [List.zip_cons_cons] at hsimple
      obtain ⟨hxn, hnd'⟩ := List.nodup_cons.1 hnd
      refine injective_trans (hinj (List.cons_ne_nil _ _) hnd' fun p hp q hq ↦
        hsimple p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq))
        (injective_segPath hyx fun e ↦ hxn (by simp [e])) ?_
      rintro w ⟨⟨s, rfl⟩, t, ht⟩
      have hs : (P s : E) ∈ range fun t ↦ (P t : E) := ⟨s, rfl⟩
      have ht' : (P s : E) ∈ segment ℝ x y := by
        rw [← ht, segment_symm, ← range_segPath hyx]
        exact ⟨t, rfl⟩
      rw [hrange] at hs
      refine Subtype.ext ?_
      rcases hs with h | h
      · exact h
      obtain ⟨p, hp, hwp⟩ := mem_iUnion₂.1 h
      have hp' := List.of_mem_zip hp
      have hne : (x, y) ≠ p := fun e ↦ hxn (by rw [← e] at hp'; exact hp'.1)
      obtain ⟨h₁, h₂⟩ := hsimple (x, y) List.mem_cons_self p (List.mem_cons_of_mem _ hp) hne
        ⟨ht', hwp⟩
      rcases h₁ with h₁ | h₁
      · exfalso
        apply hxn
        have h₁' : (P s : E) = x := h₁
        rw [h₁'] at h₂
        rcases h₂ with h₂ | h₂ <;> rw [h₂]
        exacts [hp'.1, List.mem_cons_of_mem _ hp'.2]
      · exact h₁

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Consecutive members of a longer simple cycle are never the ends of its closing step. -/
theorem ne_closing_of_mem_zip {x z : E} {l : List E} (hnd : (x :: l).Nodup) (hlen : 2 ≤ l.length)
    (hz : (x :: l).getLast (List.cons_ne_nil x l) = z) {p : E × E} (hp : p ∈ (x :: l).zip l) :
    p ≠ (z, x) ∧ ({z, x} ∩ {p.1, p.2} : Set E).Subsingleton := by
  match l, hlen with
  | y :: y' :: l, _ =>
    rw [List.getLast_cons (List.cons_ne_nil _ _)] at hz
    have hzl : z ∈ y :: y' :: l := hz ▸ List.getLast_mem _
    obtain ⟨hxn, hnd'⟩ := List.nodup_cons.1 hnd
    have hxz : x ≠ z := fun e ↦ hxn (e ▸ hzl)
    have hzy : z ≠ y := fun e ↦ (List.nodup_cons.1 hnd').1 (e ▸ hz ▸ by
      rw [List.getLast_cons (List.cons_ne_nil _ _)]; exact List.getLast_mem _)
    refine ⟨fun e ↦ hxn ?_, ?_⟩
    · subst e; exact (List.of_mem_zip hp).2
    rw [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · refine subsingleton_of_subset_singleton (a := x) fun w ↦ ?_
      rintro ⟨rfl | rfl, h | h⟩
      exacts [absurd h hxz.symm, absurd h hzy, rfl, rfl]
    · have h1 := (List.of_mem_zip hp).1
      have h2 := List.mem_cons_of_mem y (List.of_mem_zip hp).2
      refine subsingleton_of_subset_singleton (a := z) fun w ↦ ?_
      rintro ⟨rfl | rfl, h | h⟩
      exacts [rfl, rfl, absurd (h ▸ h1) hxn, absurd (h ▸ h2) hxn]

/-- For a simple closed polygon in `R`, the product of the labels is non-trivial exactly when the
map is essential on the polygon. -/
theorem rimProd_ne_one_iff_isEssential [DecidableEq E] {x : E} {l : List E}
    (hnd : (x :: l).Nodup) (hlen : 2 ≤ l.length)
    (hseg : ∀ p ∈ cyclicPairs (x :: l), segment ℝ p.1 p.2 ⊆ R)
    (hsimple : ∀ p ∈ cyclicPairs (x :: l), ∀ q ∈ cyclicPairs (x :: l), p ≠ q →
      segment ℝ p.1 p.2 ∩ segment ℝ q.1 q.2 ⊆ ({p.1, p.2} ∩ {q.1, q.2} : Set E))
    (hx : x ∈ R) (hj : Joined y₀ (ρ ⟨x, hx⟩)) :
    rimProd (rimLabel y₀ ρ) (x :: l) ≠ 1 ↔
      IsEssential R ρ (⋃ p ∈ cyclicPairs (x :: l), segment ℝ p.1 p.2) := by
  set z := (x :: l).getLast (List.cons_ne_nil x l) with hz
  simp only [cyclicPairs_eq_zip, ← hz, List.mem_append, List.mem_singleton] at hseg hsimple ⊢
  obtain ⟨hzR, P, hP, hrange, hinj⟩ :=
    exists_walk_path ρ x l z hz.symm hx (fun p hp ↦ hseg p (.inl hp)) hj
  have hzx : segment ℝ z x ⊆ R := hseg (z, x) (.inr rfl)
  have hxz : segment ℝ x z ⊆ R := segment_symm ℝ z x ▸ hzx
  have hjz : Joined y₀ (ρ ⟨z, hzR⟩) := hj.trans ⟨(segPath hxz).map ρ.continuous⟩
  have hne : x ≠ z := fun e ↦ by
    have : z ∈ l := by
      rw [hz, List.getLast_cons (List.length_pos_iff.1 (by omega))]
      exact List.getLast_mem _
    exact (List.nodup_cons.1 hnd).1 (e ▸ this)
  set Q := (segPath hxz).trans P with hQ
  set S := ⋃ p ∈ {p | p ∈ (x :: l).zip l ∨ p = (z, x)}, segment ℝ p.1 p.2
  have hQrange : range (fun t ↦ (Q t : E)) = S := by
    rw [hQ, range_trans_coe, range_segPath, hrange]
    ext w
    have hxs : x ∈ segment ℝ x z := left_mem_segment ℝ x z
    simp only [S, mem_union, mem_singleton_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro (h | rfl | ⟨p, hp, h⟩)
      exacts [⟨_, .inr rfl, segment_symm ℝ x z ▸ h⟩, ⟨_, .inr rfl, right_mem_segment ℝ z w⟩,
        ⟨p, .inl hp, h⟩]
    · rintro ⟨p, hp | rfl, h⟩
      exacts [.inr (.inr ⟨p, hp, h⟩), .inl (segment_symm ℝ z x ▸ h)]
  have hprod : rimProd (rimLabel y₀ ρ) (x :: l) =
      loopAt hj hj (Path.Homotopic.Quotient.mk (Q.map ρ.continuous)) := by
    rw [rimProd_cons, show x :: l ++ [x] = x :: (l ++ [x]) from rfl,
      show x :: (l ++ [x]) = (x :: l).dropLast ++ z :: [x] by
        conv_lhs => rw [← List.cons_append, ← List.dropLast_append_getLast (List.cons_ne_nil x l)]
        simp [hz],
      pathProd_append, show (x :: l).dropLast ++ [z] = x :: l by
        rw [hz]; exact List.dropLast_append_getLast _]
    simp only [pathProd, mul_one]
    rw [hP hjz hj, rimLabel_of_subset ρ hxz hj hjz, ← loopAt_trans,
      ← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans]
  have hQinj : ∀ s t : I, Q s = Q t → s = t ∨ ((s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) := by
    have hPinj := hinj (List.length_pos_iff.1 (by omega)) hnd
      fun p hp q hq ↦ hsimple p (.inl hp) q (.inl hq)
    have hsinj := injective_segPath hxz hne
    have hmeet : ∀ {s t : I}, segPath hxz s = P t →
        ((s : ℝ) = 0 ∧ (t : ℝ) = 1) ∨ ((s : ℝ) = 1 ∧ (t : ℝ) = 0) := fun {s t} he ↦ by
      have hs : (segPath hxz s : E) ∈ segment ℝ z x := by
        rw [segment_symm, ← range_segPath hxz]
        exact ⟨s, rfl⟩
      have ht : (P t : E) ∈ range fun t ↦ (P t : E) := ⟨t, rfl⟩
      rw [hrange] at ht
      have hends : (segPath hxz s : E) = x ∨ (segPath hxz s : E) = z := by
        rcases ht with h | h
        · exact .inl ((congrArg Subtype.val he).trans h)
        obtain ⟨p, hp, hwp⟩ := mem_iUnion₂.1 h
        rw [← he] at hwp
        obtain ⟨hp₁, -⟩ := ne_closing_of_mem_zip hnd hlen hz.symm hp
        rcases (hsimple (z, x) (.inr rfl) p (.inl hp) hp₁.symm ⟨hs, hwp⟩).1 with h' | h'
        exacts [.inr h', .inl h']
      rcases hends with h | h
      · have h' : segPath hxz s = ⟨x, hx⟩ := Subtype.ext h
        exact .inl ⟨congrArg Subtype.val (hsinj (h'.trans (segPath hxz).source.symm)),
          congrArg Subtype.val (hPinj ((he.symm.trans h').trans P.target.symm))⟩
      · have h' : segPath hxz s = ⟨z, hzR⟩ := Subtype.ext h
        exact .inr ⟨congrArg Subtype.val (hsinj (h'.trans (segPath hxz).target.symm)),
          congrArg Subtype.val (hPinj ((he.symm.trans h').trans P.source.symm))⟩
    intro s t hst
    rw [hQ, Path.trans_apply, Path.trans_apply] at hst
    split_ifs at hst with hs ht ht
    · exact .inl (Subtype.ext (by simpa using congrArg Subtype.val (hsinj hst)))
    · rcases hmeet hst with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp only at h₁ h₂
      · exact .inr ⟨.inl (Subtype.ext (show (s : ℝ) = 0 by linarith)),
          .inr (Subtype.ext (show (t : ℝ) = 1 by linarith))⟩
      · exact absurd (by linarith) ht
    · rcases hmeet hst.symm with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp only at h₁ h₂
      · exact .inr ⟨.inr (Subtype.ext (show (s : ℝ) = 1 by linarith)),
          .inl (Subtype.ext (show (t : ℝ) = 0 by linarith))⟩
      · exact absurd (by linarith) hs
    · exact .inl (Subtype.ext (by simpa using congrArg Subtype.val (hPinj hst)))
  have hSR : S ⊆ R := hQrange ▸ range_subset_iff.2 fun t ↦ (Q t).2
  show rimProd _ _ ≠ 1 ↔ IsEssential R ρ S
  rw [hprod, Ne, loopAt_eq_one_iff, IsEssential]
  simp only [hSR, exists_true_left]
  refine not_congr ?_
  let G : C(I, S) := ⟨fun t ↦ ⟨Q t, hQrange ▸ mem_range_self t⟩,
    (continuous_subtype_val.comp Q.continuous).subtype_mk _⟩
  set f : C(S, Y) := ρ.comp ⟨Set.inclusion hSR, continuous_inclusion hSR⟩
  have hsurj : Function.Surjective G := by
    rintro ⟨w, hw⟩
    rw [← hQrange] at hw
    obtain ⟨t, rfl⟩ := hw
    exact ⟨t, rfl⟩
  constructor
  · intro h
    obtain ⟨H⟩ := Path.Homotopic.Quotient.exact
      (h.trans (Path.Homotopic.Quotient.mk_refl _).symm)
    have hq : IsQuotientMap (Prod.map (id : I → I) G) :=
      (continuous_id.prodMap G.continuous).isClosedMap.isQuotientMap
        (continuous_id.prodMap G.continuous) (Function.surjective_id.prodMap hsurj)
    have hfac : Function.FactorsThrough H.toContinuousMap
        (⟨_, continuous_id.prodMap G.continuous⟩ : C(I × I, I × S)) := by
        rintro ⟨a, s⟩ ⟨b, t⟩ hab
        obtain ⟨rfl, hst⟩ : a = b ∧ G s = G t := Prod.ext_iff.1 hab
        rcases hQinj s t (Subtype.ext (show (Q s : E) = Q t from congrArg (fun p : S ↦ (p : E)) hst)) with rfl | ⟨hs, ht⟩
        · rfl
        · show H (a, s) = H (a, t)
          rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
    let F : C(I × S, Y) := hq.lift (f := ⟨_, continuous_id.prodMap G.continuous⟩) H.toContinuousMap hfac
    have hF : ∀ a s, F (a, G s) = H (a, s) := fun a s ↦
      ContinuousMap.congr_fun (hq.lift_comp H.toContinuousMap hfac) (a, s)
    refine ⟨ρ ⟨x, hx⟩, ⟨{ toContinuousMap := F, map_zero_left := ?_, map_one_left := ?_ }⟩⟩
    · intro p
      obtain ⟨t, rfl⟩ := hsurj p
      exact (hF 0 t).trans (by simp [f, G])
    · intro p
      obtain ⟨t, rfl⟩ := hsurj p
      exact (hF 1 t).trans (by simp)
  · intro h
    have hmem : ∀ t, (Q t : E) ∈ S := fun t ↦ hQrange ▸ mem_range_self t
    let QS : Path (⟨x, by simpa using hmem 0⟩ : S) ⟨x, by simpa using hmem 0⟩ :=
      { toContinuousMap := G
        source' := Subtype.ext (show (Q 0 : E) = x by rw [Q.source])
        target' := Subtype.ext (show (Q 1 : E) = x by rw [Q.target]) }
    have := Path.Homotopic.Quotient.eq.2 (h.path_map_homotopic QS (Path.refl _))
    rw [show QS.map f.continuous = Q.map ρ.continuous from Path.ext rfl] at this
    exact this.trans (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl))

end Canon
