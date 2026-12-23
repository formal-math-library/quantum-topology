import Canon.Other.Proofs.Lemmas.Knot.Tangle.FramedMotion
import Canon.Other.Proofs.Lemmas.Knot.Tangle.PictureUniqueness
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ProjectionExistence
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ProjectionReversal

/-!
# The picture of a projection code

In the coordinates in which the eye looks from above the code of a generic projection of a tangle
has a picture in the points of the tangle: the edges run along the components, the circles without
double points are left beside it. So another code with a picture on these points, with the same
ends, is the same unoriented code.

## Main results

* `Canon.VirtualTangleDiagram.IsProjectionOf.exists_picture`
* `Canon.VirtualTangleDiagram.IsProjectionOf.isIso_of_picture`
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The points of a set over which lies another point of the set. -/
def branchPoints (K : Set E) : Set E :=
  {q | q ∈ K ∧ ∃ q' ∈ K, q' ≠ q ∧ q' 0 = q 0 ∧ q' 1 = q 1}

lemma frontToVertical_injective : Injective frontToVertical := fun v w h => by
  have h0 := congrArg (fun q : E => q 0) h
  have h1 := congrArg (fun q : E => q 1) h
  have h2 := congrArg (fun q : E => q 2) h
  simp at h0 h1 h2
  ext j
  fin_cases j <;> assumption

namespace Tangle

variable {n m : ℕ} (T : Tangle n m)

/-- The points of the tangle in coordinates with the eye above. -/
def frontImage : Set E := frontToVertical '' T.image

/-- The point of a parameter in coordinates with the eye above. -/
def frontPoint (p : T.Component × ℝ) : E := frontToVertical (T.curve p.1 p.2)

variable {T}

lemma frontPoint_add_period {c : T.Component} {k : ℤ} (hk : T.IsPeriod c k) (t : ℝ) :
    T.frontPoint (c, t + k) = T.frontPoint (c, t) := by
  simp only [frontPoint, T.curve_add_period hk]

lemma meets_iff_frontPoint {p q : T.Component × ℝ} :
    T.Meets p q ↔ T.frontPoint p 0 = T.frontPoint q 0 ∧ T.frontPoint p 1 = T.frontPoint q 1 := by
  simp [Meets, shadow, frontPoint, Prod.ext_iff]

lemma frontPoint_mem {p : T.Component × ℝ} (hp : p.2 ∈ T.paramSet p.1) :
    T.frontPoint p ∈ T.frontImage := by
  obtain ⟨j, hj, e⟩ := exists_reduce_eq_add p.1 p.2
  refine mem_image_of_mem _ (mem_iUnion.2 ⟨p.1, _, reduce_mem_domain hp, ?_⟩)
  rw [e, T.curve_add_period hj]

lemma exists_frontPoint_eq {q : E} (hq : q ∈ T.frontImage) :
    ∃ p : T.Component × ℝ, p.2 ∈ T.domain p.1 ∧ T.frontPoint p = q := by
  obtain ⟨_, h, rfl⟩ := hq
  obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 h
  exact ⟨(c, t), ht, rfl⟩

/-- Parameters of one point differ by a period. -/
lemma frontPoint_eq_imp {c d : T.Component} {s t : ℝ} (hs : s ∈ T.paramSet c)
    (ht : t ∈ T.paramSet d) (h : T.frontPoint (c, s) = T.frontPoint (d, t)) :
    c = d ∧ ∃ k : ℤ, T.IsPeriod c k ∧ t = s + k := by
  obtain ⟨i, hi, ei⟩ := exists_reduce_eq_add c s
  obtain ⟨j, hj, ej⟩ := exists_reduce_eq_add d t
  obtain ⟨rfl, hst⟩ := Prod.ext_iff.1 (T.injOn (x₁ := (c, reduce c s)) (x₂ := (d, reduce d t))
    (reduce_mem_domain hs) (reduce_mem_domain ht) (by
      show T.curve c _ = T.curve d _
      rw [ei, ej, T.curve_add_period hi, T.curve_add_period hj]
      exact frontToVertical_injective h))
  refine ⟨rfl, i + -j, hi.add hj.neg, ?_⟩
  simp only at hst
  push_cast
  linarith

lemma frontPoint_injOn {p q : T.Component × ℝ} (hp : p.2 ∈ T.domain p.1) (hq : q.2 ∈ T.domain q.1)
    (h : T.frontPoint p = T.frontPoint q) : p = q :=
  T.injOn hp hq (frontToVertical_injective h)

lemma frontPoint_mem_branchPoints_iff {p : T.Component × ℝ} (hp : p.2 ∈ T.paramSet p.1) :
    T.frontPoint p ∈ branchPoints T.frontImage ↔ T.IsDoublePoint p := by
  have key : ∀ p : T.Component × ℝ, p.2 ∈ T.domain p.1 →
      (T.frontPoint p ∈ branchPoints T.frontImage ↔ T.IsDoublePoint p) := by
    intro p hp
    rw [isDoublePoint_iff_exists_ne hp]
    constructor
    · rintro ⟨-, q', hq', hne, h0, h1⟩
      obtain ⟨r, hr, rfl⟩ := exists_frontPoint_eq hq'
      exact ⟨r, hr, fun e => hne (congrArg _ e), meets_iff_frontPoint.2 ⟨h0, h1⟩⟩
    · rintro ⟨r, hr, hne, hm⟩
      exact ⟨frontPoint_mem (domain_subset_paramSet T _ hp), _,
        frontPoint_mem (domain_subset_paramSet T _ hr), fun e => hne (frontPoint_injOn hr hp e),
        meets_iff_frontPoint.1 hm⟩
  obtain ⟨c, t⟩ := p
  obtain ⟨j, hj, e⟩ := exists_reduce_eq_add c t
  have := key (c, reduce c t) (reduce_mem_domain hp)
  rwa [e, frontPoint_add_period hj, isDoublePoint_add_period hj] at this

lemma hasDerivAt_frontPoint (c : T.Component) (t : ℝ) :
    HasDerivAt (fun u => T.frontPoint (c, u)) (frontToVertical (deriv (T.curve c) t)) t :=
  frontToVertical.hasFDerivAt.comp_hasDerivAt t
    ((T.contDiff_curve c).differentiable (by simp) t).hasDerivAt

lemma continuous_frontPoint (c : T.Component) : Continuous fun u => T.frontPoint (c, u) :=
  frontToVertical.continuous.comp (T.contDiff_curve c).continuous

lemma deriv_curve_add_period {c : T.Component} {k : ℤ} (hk : T.IsPeriod c k) (t : ℝ) :
    deriv (T.curve c) (t + k) = deriv (T.curve c) t := by
  rw [← deriv_comp_add_const]
  simp only [T.curve_add_period hk]

end Tangle

namespace VirtualTangleDiagram

open Tangle

variable {n m : ℕ} {D : VirtualTangleDiagram (n + m)} {T : Tangle n m}

/-- **The picture of a projection code.** The code has a picture, with embedded arcs, in the
points of the tangle that are not on free circles, the ends at the standard boundary points. -/
theorem IsProjectionOf.exists_picture (hD : D.IsProjectionOf T) :
    ∃ (A : Set E) (P : D.toUnorientedVirtualTangleDiagram.Picture A (branchPoints T.frontImage))
      (f : Fin D.numFreeCircles → Set E),
      P.IsEmbedded ∧ IsLoopFamily A (branchPoints T.frontImage) f ∧
      A ∪ (⋃ i, f i) = T.frontImage ∧
      ∀ i, P.pos (.inr i) =
        frontToVertical (tangleBoundaryPoint ((stripBoundaryEquiv n m).symm i)) := by
  classical
  obtain ⟨hg, strand, hinj, hrange, hcr, hinw, hnext, hcount⟩ := hD
  set pp : D.Place → T.Component × ℝ := D.placeParam T strand with hppdef
  have hstrand : ∀ y, (strand y).2 ∈ T.domain (strand y).1 ∧ T.IsDoublePoint (strand y) :=
    fun y => (hrange _).1 ⟨y, rfl⟩
  have hppdom : ∀ x, (pp x).2 ∈ T.domain (pp x).1 := by
    rintro (y | i)
    exacts [(hstrand _).1, T.boundaryParam_mem_domain i]
  have hdp : ∀ y, T.IsDoublePoint (pp (.inl y)) := fun y => (hstrand _).2
  have hnot : ∀ i, ¬ T.IsDoublePoint (pp (.inr i)) := T.not_isDoublePoint_boundaryParam
  have hnext' : ∀ x, D.isOutgoing x = true → ∃ (δ : ℝ) (k : ℤ), 0 < δ ∧ δ ≤ 1 ∧
      (pp (D.edge x)).1 = (pp x).1 ∧ (pp x).2 + δ = (pp (D.edge x)).2 + k ∧
      T.IsPeriod (pp x).1 k ∧
      ∀ u ∈ Ioo (pp x).2 ((pp x).2 + δ), ¬ T.IsDoublePoint ((pp x).1, u) := fun x hx => by
    obtain ⟨hc, δ, k, h1, h2, h3, h4, h5⟩ := hnext x hx
    refine ⟨δ, k, h1, h2, hc, h3, ?_, h5⟩
    show T.IsPeriod (pp x).1 k
    rcases hcx : (pp x).1 with a | a
    · exact h4 a hcx
    · trivial
  choose δ k hδ hδ1 hcomp hsum hper hfree using hnext'
  have hparam : ∀ x hx, ∀ u ∈ Icc (pp x).2 ((pp x).2 + δ x hx), u ∈ T.paramSet (pp x).1 := by
    intro x hx u hu
    rcases hc : (pp x).1 with a | a
    · have hk0 : k x hx = 0 := by
        have := hper x hx
        rw [hc] at this
        exact this
      have h0 := hppdom x
      have h1 := hppdom (D.edge x)
      rw [hc] at h0
      rw [hcomp x hx, hc] at h1
      have he := hsum x hx
      rw [hk0, Int.cast_zero, add_zero] at he
      exact ⟨h0.1.trans hu.1, hu.2.trans (he.le.trans h1.2)⟩
    · exact mem_univ _
  -- the piece from an outgoing place
  let go : ∀ x, D.isOutgoing x = true → ℝ → E := fun x hx s =>
    T.frontPoint ((pp x).1, (pp x).2 + s * δ x hx)
  have hgo0 : ∀ x hx, go x hx 0 = T.frontPoint (pp x) := fun x hx => by simp [go]
  have hgo1 : ∀ x hx, go x hx 1 = T.frontPoint (pp (D.edge x)) := fun x hx => by
    show T.frontPoint ((pp x).1, (pp x).2 + 1 * δ x hx) = _
    rw [one_mul, hsum x hx, frontPoint_add_period (hper x hx)]
    exact congrArg T.frontPoint (Prod.ext (hcomp x hx).symm rfl)
  have hmid : ∀ x hx, ∀ s ∈ Icc (0 : ℝ) 1,
      (pp x).2 + s * δ x hx ∈ Icc (pp x).2 ((pp x).2 + δ x hx) := fun x hx s hs =>
    ⟨by nlinarith [hδ x hx, hs.1], by nlinarith [hδ x hx, hs.2]⟩
  have hgofree : ∀ x hx, ∀ s ∈ Ioo (0 : ℝ) 1, go x hx s ∉ branchPoints T.frontImage :=
    fun x hx s hs h => hfree x hx ((pp x).2 + s * δ x hx)
      ⟨by nlinarith [hδ x hx, hs.1], by nlinarith [hδ x hx, hs.2]⟩
      ((frontPoint_mem_branchPoints_iff (p := ((pp x).1, (pp x).2 + s * δ x hx))
        (hparam x hx _ (hmid x hx s (Ioo_subset_Icc_self hs)))).1 h)
  -- no piece passes the parameter of a place
  have hskip : ∀ z hz x, (pp x).1 = (pp z).1 → ∀ j : ℤ, T.IsPeriod (pp z).1 j →
      (pp x).2 + j ∉ Ioo (pp z).2 ((pp z).2 + δ z hz) := by
    intro z hz x hc j hj hu
    rcases x with y | i
    · refine hfree z hz _ hu ((isDoublePoint_add_period hj _).2 ?_)
      rw [← hc]
      exact hdp y
    · have hp : (pp (.inr i)).2 = 0 ∨ (pp (.inr i)).2 = 1 := by
        show ((((T.endpoint.symm ((stripBoundaryEquiv n m).symm i)).2 : ℕ) : ℝ) = 0) ∨
          ((((T.endpoint.symm ((stripBoundaryEquiv n m).symm i)).2 : ℕ) : ℝ) = 1)
        generalize (T.endpoint.symm _).2 = e
        fin_cases e <;> simp
      have harc : ∃ a, (pp z).1 = .inl a := ⟨_, hc.symm⟩
      obtain ⟨a, ha⟩ := harc
      have h0 := hppdom z
      have h1 := hparam z hz ((pp z).2 + δ z hz) ⟨by linarith [hδ z hz], le_rfl⟩
      rw [ha] at h0 h1 hj
      rw [show j = 0 from hj, Int.cast_zero, add_zero] at hu
      rcases hp with hp | hp <;> rw [hp] at hu
      · linarith [hu.1, h0.1]
      · linarith [hu.2, h1.2]
  let arc : D.Place → ℝ → E := fun x s =>
    if hx : D.isOutgoing x = true then go x hx s
    else go (D.edge x) (by rw [VirtualTangleDiagram.isOutgoing_edge]; simpa using hx) (1 - s)
  have hout : ∀ x (hx : D.isOutgoing x = true) s, arc x s = go x hx s := fun x hx s => dif_pos hx
  have hin : ∀ x, ¬ D.isOutgoing x = true → ∃ hx : D.isOutgoing (D.edge x) = true,
      ∀ s, arc x s = go (D.edge x) hx (1 - s) := fun x hx => ⟨_, fun s => dif_neg hx⟩
  -- every path is part of a piece
  have hrun : ∀ x, ∃ z hz, (x = z ∨ x = D.edge z) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, arc x s = go z hz u ∧
        (s ∈ Ioo (0 : ℝ) 1 → u ∈ Ioo (0 : ℝ) 1) := by
    intro x
    by_cases hx : D.isOutgoing x = true
    · exact ⟨x, hx, .inl rfl, fun s hs => ⟨s, hs, hout x hx s, id⟩⟩
    · obtain ⟨hx', he⟩ := hin x hx
      exact ⟨_, hx', .inr (D.edge_edge x).symm, fun s hs =>
        ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, he s,
          fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩⟩
  let vel : Fin D.numCrossings × Fin 4 → E := fun y =>
    (if D.isOutgoing (.inl y) = true then (1 : ℝ) else -1) •
      frontToVertical (deriv (T.curve (pp (.inl y)).1) (pp (.inl y)).2)
  let A : Set E := {q | ∃ x, ∃ s ∈ Icc (0 : ℝ) 1, arc x s = q}
  let P : D.toUnorientedVirtualTangleDiagram.Picture A (branchPoints T.frontImage) :=
  { pos := fun x => T.frontPoint (pp x)
    vel := vel
    arc := arc
    pos_add_two := fun c s => congrArg (fun b : Bool => T.frontPoint (strand (c, b)))
      ((by decide : ∀ s : Fin 4,
        decide (((s + 2 : Fin 4) : ℕ) % 2 = 1) = decide ((s : ℕ) % 2 = 1)) s)
    shadow_eq := fun c => by
      obtain ⟨h0, h1⟩ := meets_iff_frontPoint.1 (hcr c).1
      exact Prod.ext h0 h1
    height_lt := fun c => by
      have := (hcr c).2.1
      simpa [pp, placeParam, Tangle.frontPoint, Tangle.IsOver] using this
    cross_pos := fun c s => by
      have h := (hcr c).2.2
      rw [T.deriv_shadow_eq, T.deriv_shadow_eq] at h
      set a := deriv (T.curve (strand (c, true)).1) (strand (c, true)).2 with ha
      set b := deriv (T.curve (strand (c, false)).1) (strand (c, false)).2 with hb
      simp only [Link.planeCross, frontProjection_apply] at h ⊢
      cases hp : D.isPositive c
      · have hle : ¬ 0 < a 0 * b 2 - a 2 * b 0 := fun hh => by simpa [hp] using h.2 hh
        have hne : a 0 * b 2 - a 2 * b 0 ≠ 0 := by
          have := hg.transverse _ _ (hstrand (c, true)).1 (hstrand (c, false)).1
            (fun e => by simpa using hinj e) (hcr c).1
          rw [T.deriv_shadow_eq, T.deriv_shadow_eq] at this
          simpa [frontProjection_apply] using this
        have hlt : a 0 * b 2 - a 2 * b 0 < 0 := lt_of_le_of_ne (not_lt.1 hle) hne
        fin_cases s <;>
          simp [vel, pp, placeParam, VirtualTangleDiagram.isOutgoing, hp, ← ha, ← hb] <;> linarith
      · have hlt := h.1 hp
        fin_cases s <;>
          simp [vel, pp, placeParam, VirtualTangleDiagram.isOutgoing, hp, ← ha, ← hb] <;> linarith
    pos_inj := fun x y h =>
      (Prod.ext_iff.1 (hinj (frontPoint_injOn (hstrand _).1 (hstrand _).1 h))).1
    pos_mem := fun y =>
      (frontPoint_mem_branchPoints_iff (domain_subset_paramSet T _ (hppdom _))).2 (hdp y)
    end_notMem := fun i h =>
      hnot i ((frontPoint_mem_branchPoints_iff (domain_subset_paramSet T _ (hppdom _))).1 h)
    arc_edge := fun x t _ => by
      show arc (D.edge x) t = arc x (1 - t)
      by_cases hx : D.isOutgoing x = true
      · have hx' : ¬ D.isOutgoing (D.edge x) = true := by
          rw [VirtualTangleDiagram.isOutgoing_edge, hx]; simp
        obtain ⟨hh, he⟩ := hin _ hx'
        rw [he, hout x hx]
        congr 2 <;> exact D.edge_edge x
      · obtain ⟨hh, he⟩ := hin x hx
        rw [he, hout _ hh, sub_sub_cancel]
    arc_zero := fun x => by
      by_cases hx : D.isOutgoing x = true
      · rw [hout x hx, hgo0]
      · obtain ⟨hh, he⟩ := hin x hx
        rw [he, sub_zero, hgo1, D.edge_edge]
    continuousOn_arc := fun x => by
      by_cases hx : D.isOutgoing x = true
      · exact ((continuous_frontPoint _).comp (by fun_prop)).continuousOn.congr
          fun s _ => hout x hx s
      · obtain ⟨hh, he⟩ := hin x hx
        exact ((continuous_frontPoint _).comp
          (by fun_prop : Continuous fun s : ℝ =>
            (pp (D.edge x)).2 + (1 - s) * δ _ hh)).continuousOn.congr fun s _ => he s
    arc_notMem := fun x s hs => by
      obtain ⟨z, hz, -, h⟩ := hrun x
      obtain ⟨u, -, e, hu⟩ := h s (Ioo_subset_Icc_self hs)
      rw [e]
      exact hgofree z hz u (hu hs)
    germ := fun y => by
      by_cases hy : D.isOutgoing (.inl y) = true
      · refine ⟨δ _ hy, hδ _ hy, ?_⟩
        have := ((hasDerivAt_frontPoint (pp (.inl y)).1 (pp (.inl y)).2).scomp_of_eq (0 : ℝ)
          (((hasDerivAt_id (0 : ℝ)).mul_const (δ _ hy)).const_add (pp (.inl y)).2)
          (by simp)).hasDerivWithinAt (s := Ici 0)
        refine (this.congr_of_eventuallyEq (.of_forall fun s => hout _ hy s)
          (hout _ hy 0)).congr_deriv ?_
        simp [vel, hy]
      · obtain ⟨hh, he⟩ := hin _ hy
        set z := D.edge (.inl y)
        have hzy : D.edge z = .inl y := D.edge_edge _
        refine ⟨δ z hh, hδ z hh, ?_⟩
        have := ((hasDerivAt_frontPoint (pp z).1 ((pp z).2 + δ z hh)).scomp_of_eq (0 : ℝ)
          ((((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const (δ z hh)).const_add (pp z).2)
          (by simp)).hasDerivWithinAt (s := Ici 0)
        refine (this.congr_of_eventuallyEq (.of_forall fun s => he s) (he 0)).congr_deriv ?_
        rw [hsum z hh, Tangle.deriv_curve_add_period (hper z hh), ← hcomp z hh, hzy]
        simp [vel, hy]
    cover := fun q => Iff.rfl }
  have hA : A ⊆ T.frontImage := by
    rintro q ⟨x, s, hs, rfl⟩
    obtain ⟨z, hz, -, h⟩ := hrun x
    obtain ⟨u, hu, e, -⟩ := h s hs
    exact e ▸ frontPoint_mem (hparam z hz _ (hmid z hz u hu))
  -- the free circles
  set free := {i : Fin T.numCircles // ∀ x, (strand x).1 ≠ .inr i}
  let e : Fin D.numFreeCircles ≃ free := (Finite.equivFinOfCardEq hcount.symm).symm
  let f : Fin D.numFreeCircles → Set E := fun i =>
    range fun u => T.frontPoint (.inr (e i).1, u)
  have hfreecirc : ∀ (i : free) u, ¬ T.IsDoublePoint (.inr i.1, u) := fun i u h => by
    have h' := (isDoublePoint_add_period (T := T) (c := .inr i.1) (k := -⌊u⌋) trivial u).2 h
    rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor] at h'
    obtain ⟨x, hx⟩ := (hrange (.inr i.1, Int.fract u)).2
      ⟨⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, h'⟩
    exact i.2 x (congrArg Prod.fst hx)
  have hAfree : ∀ i, Disjoint (f i) A := fun i => disjoint_left.2 <| by
    rintro _ ⟨u, rfl⟩ ⟨x, s, hs, e'⟩
    obtain ⟨z, hz, -, h⟩ := hrun x
    obtain ⟨v, hv, e'', -⟩ := h s hs
    obtain ⟨hc, -⟩ := frontPoint_eq_imp (hparam z hz _ (hmid z hz v hv)) (mem_univ u)
      (e''.symm.trans e')
    rcases z with y | j
    exacts [(e i).2 _ hc, Sum.inl_ne_inr hc]
  refine ⟨A, P, f, ⟨fun x i s hs hh => ?_, fun x y => ?_, fun i j h => ?_, fun c c' h => ?_⟩,
    ⟨fun i => isConnected_range (continuous_frontPoint _), fun i => ?_, fun i j hij => ?_, hAfree,
      fun i => ?_⟩, subset_antisymm ?_ ?_, fun i => ?_⟩
  · obtain ⟨z, hz, -, h⟩ := hrun x
    obtain ⟨u, -, e', hu⟩ := h s (Ioo_subset_Icc_self hs)
    have hu' := hu hs
    obtain ⟨hc, l, hl, hl'⟩ := frontPoint_eq_imp
      (hparam z hz _ (hmid z hz u (Ioo_subset_Icc_self hu')))
      (domain_subset_paramSet T _ (hppdom (.inr i))) (e'.symm.trans hh)
    refine hskip z hz (.inr i) hc.symm (-l) hl.neg ?_
    rw [Int.cast_neg, hl', add_neg_cancel_right]
    exact ⟨by nlinarith [hδ z hz, hu'.1], by nlinarith [hδ z hz, hu'.2]⟩
  · rintro ⟨q, ⟨s, hs, hsq⟩, t, ht, htq⟩
    obtain ⟨z, hz, hxz, h⟩ := hrun x
    obtain ⟨w, hw, hyw, h'⟩ := hrun y
    obtain ⟨u, -, e₁, hu⟩ := h s (Ioo_subset_Icc_self hs)
    obtain ⟨v, -, e₂, hv⟩ := h' t (Ioo_subset_Icc_self ht)
    have hu' := hu hs
    have hv' := hv ht
    obtain ⟨hc, l, hl, hl'⟩ := frontPoint_eq_imp
      (hparam z hz _ (hmid z hz u (Ioo_subset_Icc_self hu')))
      (hparam w hw _ (hmid w hw v (Ioo_subset_Icc_self hv')))
      (e₁.symm.trans ((hsq.trans htq.symm).trans e₂))
    obtain rfl : z = w := by
      rcases lt_trichotomy ((pp z).2 + l) (pp w).2 with hlt | heq | hgt
      · refine absurd ?_ (hskip z hz w hc.symm (-l) hl.neg)
        push_cast
        exact ⟨by linarith, by nlinarith [hδ z hz, hu'.2, hδ w hw, hv'.1]⟩
      · refine place_ext hinj (fun x => (hstrand x).2) (Prod.ext hc ?_) (hz.trans hw.symm)
        refine (eq_of_mem_domain (hppdom z) (hc ▸ hppdom w) (k := -l)
          (by push_cast; linarith) fun a ha => ?_)
        have := hl.neg
        rw [ha] at this
        exact this
      · refine absurd ?_ (hskip w hw z hc l (hc ▸ hl))
        exact ⟨hgt, by nlinarith [hδ z hz, hu'.1, hδ w hw, hv'.2]⟩
    rcases hxz with rfl | rfl <;> rcases hyw with rfl | rfl
    exacts [.inl rfl, .inr rfl, .inr (D.edge_edge _).symm, .inl rfl]
  · exact T.boundaryParam_injective
      (frontPoint_injOn (T.boundaryParam_mem_domain i) (T.boundaryParam_mem_domain j) h)
  · obtain ⟨h0, h1⟩ := Prod.ext_iff.1 h
    have hm : T.Meets (strand (c, false)) (strand (c', false)) := meets_iff_frontPoint.2 ⟨h0, h1⟩
    rcases hg.double _ _ _ (hstrand (c, false)).1 (hstrand (c, true)).1 (hstrand (c', false)).1
      (hcr c).1.symm hm with h | h | h <;> simpa using hinj h
  · refine ((Function.Periodic.compact_of_continuous (c := 1) (fun u => ?_) one_ne_zero
      (continuous_frontPoint _))).isClosed
    simpa using frontPoint_add_period (T := T) (c := .inr (e i).1) (k := 1) trivial u
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    obtain ⟨hc, -⟩ := frontPoint_eq_imp (mem_univ v) (mem_univ u) hv
    exact hij (e.injective (Subtype.ext (Sum.inr_injective hc.symm)))
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ hu
    exact hfreecirc (e i) u ((frontPoint_mem_branchPoints_iff
      (p := ((.inr (e i).1 : T.Component), u)) (mem_univ u)).1 hu)
  · refine union_subset hA (iUnion_subset fun i => ?_)
    rintro _ ⟨u, rfl⟩
    exact frontPoint_mem (mem_univ u)
  · intro q hq
    obtain ⟨⟨c, t⟩, ht, rfl⟩ := exists_frontPoint_eq hq
    by_cases hc : ∃ i, c = .inr i ∧ ∀ x, (strand x).1 ≠ .inr i
    · obtain ⟨i, rfl, hi⟩ := hc
      exact .inr (mem_iUnion.2 ⟨e.symm ⟨i, hi⟩, t, by simp⟩)
    left
    have hbinw : ∀ a, ∃ i, D.isOutgoing (.inr i) = true ∧ pp (.inr i) = (.inl a, (0 : ℝ)) := by
      intro a
      refine ⟨stripBoundaryEquiv n m (T.endpoint (a, 0)), (hinw _).2 ?_, ?_⟩ <;>
        simp [pp, placeParam, Tangle.boundaryParam]
    -- the last start of a piece not after `t`
    let lift : ℝ → ℤ := fun p => c.elim (fun _ => 0) fun _ => ⌊t - p⌋
    have hliftper : ∀ p, T.IsPeriod c (lift p) := fun p => by
      rcases c with a | a
      exacts [rfl, trivial]
    have hbest : ∀ (p : ℝ) (i : ℤ), T.IsPeriod c i → p + i ≤ t → i ≤ lift p := fun p i hi h => by
      rcases c with a | a
      · exact le_of_eq hi
      · exact Int.le_floor.2 (by linarith)
    let S : Finset D.Place := Finset.univ.filter fun x =>
      D.isOutgoing x = true ∧ (pp x).1 = c ∧ (pp x).2 + lift (pp x).2 ≤ t
    have hne : S.Nonempty := by
      rcases c with a | a
      · obtain ⟨i, h1, h2⟩ := hbinw a
        exact ⟨.inr i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, by rw [h2],
          by rw [h2]; simpa [lift] using ht.1⟩⟩
      · push Not at hc
        obtain ⟨⟨d, b⟩, hd⟩ := hc a rfl
        obtain ⟨s, hs1, hs2⟩ : ∃ s : Fin 4, D.isOutgoing (.inl (d, s)) = true ∧
            decide ((s : ℕ) % 2 = 1) = b := by
          simp only [VirtualTangleDiagram.isOutgoing, Sum.elim_inl]
          cases b <;> cases D.isPositive d <;> decide
        have hps : (pp (.inl (d, s))).1 = .inr a := by
          show (strand (d, _)).1 = _
          rw [hs2]; exact hd
        refine ⟨.inl (d, s), Finset.mem_filter.2 ⟨Finset.mem_univ _, hs1, hps, ?_⟩⟩
        simp only [lift, Sum.elim_inr]
        linarith [Int.floor_le (t - (pp (.inl (d, s))).2)]
    obtain ⟨x, hxS, hmax⟩ := S.exists_max_image (fun x => (pp x).2 + lift (pp x).2) hne
    obtain ⟨-, hx, hxc, hu⟩ := Finset.mem_filter.1 hxS
    set j := lift (pp x).2 with hjdef
    have hj : T.IsPeriod c j := hliftper _
    have hgt : ∀ z, D.isOutgoing z = true → (pp z).1 = c → ∀ i : ℤ, T.IsPeriod c i →
        (pp z).2 + i ≤ t → (pp z).2 + i ≤ (pp x).2 + j := by
      intro z hz hzc i hi hit
      have hl : (i : ℝ) ≤ lift (pp z).2 := by exact_mod_cast hbest _ i hi hit
      have hle : (pp z).2 + lift (pp z).2 ≤ t := by
        rcases c with a | a
        · simpa [lift, show i = 0 from hi] using hit
        · simp only [lift, Sum.elim_inr]
          linarith [Int.floor_le (t - (pp z).2)]
      linarith [hmax z (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz, hzc, hle⟩)]
    have hlt : t ≤ (pp x).2 + j + δ x hx := by
      by_contra hcon
      push Not at hcon
      set y := D.edge x
      have hyc : (pp y).1 = c := (hcomp x hx).trans hxc
      have hval : (pp y).2 + (j + k x hx : ℤ) = (pp x).2 + j + δ x hx := by
        push_cast; linarith [hsum x hx]
      have hper' : T.IsPeriod c (j + k x hx) := hj.add (hxc ▸ hper x hx)
      rcases hy : y with ⟨d, s⟩ | i
      · have hin' : D.isOutgoing (.inl (d, s)) = false := by
          rw [← hy]; simp [y, VirtualTangleDiagram.isOutgoing_edge, hx]
        have hout2 : D.isOutgoing (.inl (d, s + 2)) = true := by
          revert hin'
          simp only [VirtualTangleDiagram.isOutgoing, Sum.elim_inl]
          cases D.isPositive d <;> fin_cases s <;> simp
        have hpp : pp (.inl (d, s + 2)) = pp y := by
          rw [hy]
          exact congrArg (fun b : Bool => strand (d, b)) ((by decide : ∀ s : Fin 4,
            decide (((s + 2 : Fin 4) : ℕ) % 2 = 1) = decide ((s : ℕ) % 2 = 1)) s)
        have := hgt _ hout2 (by rw [hpp, hyc]) _ hper' (by rw [hpp, hval]; linarith)
        rw [hpp, hval] at this
        linarith [hδ x hx]
      · -- a piece that ends at an end ends at the parameter one
        obtain ⟨a, rfl⟩ : ∃ a, c = .inl a := ⟨_, (hy ▸ hyc).symm⟩
        have h1 : (pp y).2 = 1 := by
          rw [hy]
          have h0 : ¬ (T.boundaryParam i).2 = 0 := fun h => by
            have := (hinw i).2 h
            have h' : D.isOutgoing (.inr i) = false := by
              rw [← hy]; simp [y, VirtualTangleDiagram.isOutgoing_edge, hx]
            exact Bool.false_ne_true (h'.symm.trans this)
          revert h0
          show ¬ (((T.endpoint.symm _).2 : ℕ) : ℝ) = 0 → (((T.endpoint.symm _).2 : ℕ) : ℝ) = 1
          generalize (T.endpoint.symm _).2 = b
          fin_cases b <;> simp
        rw [h1, show j + k x hx = 0 from hper', Int.cast_zero, add_zero] at hval
        linarith [ht.2]
    refine ⟨x, (t - ((pp x).2 + j)) / δ x hx, ⟨div_nonneg (by linarith) (hδ x hx).le,
      (div_le_one (hδ x hx)).2 (by linarith)⟩, ?_⟩
    rw [hout x hx]
    show T.frontPoint ((pp x).1, (pp x).2 + _ * δ x hx) = _
    rw [div_mul_cancel₀ _ (hδ x hx).ne', hxc,
      show (pp x).2 + (t - ((pp x).2 + j)) = t + ((-j : ℤ) : ℝ) by push_cast; ring,
      frontPoint_add_period hj.neg]
  · show frontToVertical (T.arc _ ((((T.endpoint.symm _).2 : Fin 2) : ℕ) : ℝ)) = _
    rw [T.arc_endpoint, Prod.mk.eta, Equiv.apply_symm_apply]

/-- A code with a picture in the points of a tangle, circles beside it and the ends at the standard
boundary points is the unoriented code of the projection. -/
theorem IsProjectionOf.isIso_of_picture (hD : D.IsProjectionOf T)
    {U : UnorientedVirtualTangleDiagram (n + m)} {A : Set E}
    (Q : U.Picture A (branchPoints T.frontImage))
    {g : Fin U.numFreeCircles → Set E} (hg : IsLoopFamily A (branchPoints T.frontImage) g)
    (hA : A ∪ (⋃ i, g i) = T.frontImage)
    (hend : ∀ i, Q.pos (.inr i) =
      frontToVertical (tangleBoundaryPoint ((stripBoundaryEquiv n m).symm i)))
    (hQ : ∀ x i, ∀ t ∈ Ioo (0 : ℝ) 1, Q.arc x t ≠
      frontToVertical (tangleBoundaryPoint ((stripBoundaryEquiv n m).symm i))) :
    U.IsIso D.toUnorientedVirtualTangleDiagram := by
  obtain ⟨B, P, f, hP, hf, hB, hpos⟩ := hD.exists_picture
  exact UnorientedVirtualTangleDiagram.Picture.isIso_of_isEmbedded hP
    (fun i => (hend i).trans (hpos i).symm) (fun x i t ht => by rw [hpos]; exact hQ x i t ht)
    hf hg (hB.trans hA.symm)

end VirtualTangleDiagram

end Canon

end
