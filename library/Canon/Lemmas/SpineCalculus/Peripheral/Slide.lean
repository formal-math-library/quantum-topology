/-
Sliding a small path on the truncation surface onto its segments to a centre, midpoint or corner.
-/
import Canon.Lemmas.SpineCalculus.Peripheral.Segment
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Maps.Basic
import Mathlib.Analysis.Convex.PathConnected

/-!
# Slides of truncation triangles

A point of a truncation triangle is near the centre when all its coordinates are positive, near
the midpoint of a side when the coordinate of that side is strictly least, and near a corner when
the coordinate of the corner is strictly larger than the other one that is free.  These three
conditions are open, cover the surface and agree on glued sides, and the straight slide of a
point to the dot it is near is continuous on the surface.

## Main definitions

* `SpineCalculus.IsTarget`: the dot that a point is near, for each of the three kinds.
* `SpineCalculus.slide`: the straight slide onto that dot.

## Main results

* `SpineCalculus.exists_isTarget`: every point is near some dot.
* `SpineCalculus.chainClass_eq_segmentClass_sub`: a path near the dots of one kind is, modulo
  boundaries on the surface, the difference of the segments from its ends to their dots.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra AlgebraicTopology
open CategoryTheory Opposite Finset Equiv Topology
open scoped unitInterval

universe u

namespace SpineCalculus

/-- The point `x` of the triangle at `a` is near the dot `q` of the kind `k`: the centre, the
midpoint of a side or a corner. -/
def IsTarget (k : Fin 3) (a : Fin 4) (x q : trianglePoints a) : Prop :=
  ![(∀ d, 0 < x.1 d) ∧ q = centreDot a,
    ∃ b, (b ≠ a ∧ ∀ d, d ≠ b → x.1 b < x.1 d) ∧ q = midDot a b,
    ∃ c, (c ≠ a ∧ ∀ d, d ≠ a → d ≠ c → x.1 d < x.1 c) ∧ q = cornerDot a c] k

/-- Near a midpoint. -/
theorem isTarget_one {a : Fin 4} {x q : trianglePoints a} :
    IsTarget 1 a x q ↔ ∃ b, (b ≠ a ∧ ∀ d, d ≠ b → x.1 b < x.1 d) ∧ q = midDot a b :=
  Iff.rfl

/-- Near a corner. -/
theorem isTarget_two {a : Fin 4} {x q : trianglePoints a} :
    IsTarget 2 a x q ↔
      ∃ c, (c ≠ a ∧ ∀ d, d ≠ a → d ≠ c → x.1 d < x.1 c) ∧ q = cornerDot a c :=
  Iff.rfl

/-- The dot of a kind that a point is near is unique. -/
theorem IsTarget.unique {k : Fin 3} {a : Fin 4} {x q q' : trianglePoints a}
    (h : IsTarget k a x q) (h' : IsTarget k a x q') : q = q' := by
  fin_cases k
  · exact h.2.trans h'.2.symm
  · obtain ⟨b, ⟨-, hb⟩, rfl⟩ := h
    obtain ⟨b', ⟨-, hb'⟩, rfl⟩ := h'
    by_contra hne
    have hbb : b ≠ b' := fun e => hne (by rw [e])
    exact lt_asymm (hb b' hbb.symm) (hb' b hbb)
  · obtain ⟨c, ⟨hc, hl⟩, rfl⟩ := h
    obtain ⟨c', ⟨hc', hl'⟩, rfl⟩ := h'
    by_contra hne
    have hcc : c ≠ c' := fun e => hne (by rw [e])
    exact lt_asymm (hl c' hc' hcc.symm) (hl' c hc hcc)

/-- **Every point is near a dot.** -/
theorem exists_isTarget (a : Fin 4) (x : trianglePoints a) : ∃ k q, IsTarget k a x q := by
  by_cases hpos : ∀ d, 0 < x.1 d
  · exact ⟨0, _, hpos, rfl⟩
  push Not at hpos
  obtain ⟨b, hb⟩ := hpos
  have hb0 : x.1 b = 0 := le_antisymm hb (x.2.1.1 b)
  have hba : b ≠ a := fun e => by
    rw [e, x.2.2] at hb0
    norm_num at hb0
  by_cases hone : ∀ d, d ≠ b → 0 < x.1 d
  · exact ⟨1, _, b, ⟨hba, fun d hd => by rw [hb0]; exact hone d hd⟩, rfl⟩
  push Not at hone
  obtain ⟨d, hd, hd'⟩ := hone
  have hd0 : x.1 d = 0 := le_antisymm hd' (x.2.1.1 d)
  have hda : d ≠ a := fun e => by
    rw [e, x.2.2] at hd0
    norm_num at hd0
  obtain ⟨c, hca, hcb, hcd⟩ : ∃ c, c ≠ a ∧ c ≠ b ∧ c ≠ d := by
    revert hba hd hda
    clear * -
    revert a b d
    decide
  refine ⟨2, _, c, ⟨hca, fun e hea hec => ?_⟩, rfl⟩
  have he : e = b ∨ e = d := by
    revert hba hd hda hca hcb hcd hea hec
    clear * -
    revert a b c d e
    decide
  have hc0 : 0 < x.1 c := by
    have hall : ({a, b, c, d} : Finset (Fin 4)) = univ := by
      revert hba hd hda hca hcb hcd
      clear * -
      revert a b c d
      decide
    have hs := x.2.1.2
    rw [← hall, sum_insert (by simp [hba.symm, hca.symm, hda.symm]),
      sum_insert (by simp [hcb.symm, hd.symm]), sum_pair hcd, x.2.2, hb0, hd0] at hs
    linarith
  rcases he with rfl | rfl <;> simp [hb0, hd0, hc0]

/-- The points near a given dot are open in the triangle. -/
theorem isOpen_isTarget (k : Fin 3) (a : Fin 4) (q : trianglePoints a) :
    IsOpen {x : trianglePoints a | IsTarget k a x q} := by
  have hc : ∀ d, Continuous fun x : trianglePoints a => x.1 d := fun d =>
    (continuous_apply d).comp continuous_subtype_val
  fin_cases k
  · show IsOpen {x : trianglePoints a | (∀ d, 0 < x.1 d) ∧ q = centreDot a}
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun d => isOpen_lt continuous_const (hc d)).inter isOpen_const
  · have he : {x : trianglePoints a | IsTarget 1 a x q} =
        ⋃ b : {b // b ≠ a ∧ q = midDot a b}, ⋂ d : {d // d ≠ b.1}, {x | x.1 b.1 < x.1 d.1} := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, isTarget_one, Subtype.forall,
        Subtype.exists]
      exact ⟨fun ⟨b, ⟨hb, hl⟩, hq⟩ => ⟨b, ⟨hb, hq⟩, hl⟩,
        fun ⟨b, ⟨hb, hq⟩, hl⟩ => ⟨b, ⟨hb, hl⟩, hq⟩⟩
    exact he ▸ isOpen_iUnion fun b => isOpen_iInter_of_finite fun d => isOpen_lt (hc _) (hc _)
  · have he : {x : trianglePoints a | IsTarget 2 a x q} =
        ⋃ c : {c // c ≠ a ∧ q = cornerDot a c},
          ⋂ d : {d // d ≠ a ∧ d ≠ c.1}, {x | x.1 d.1 < x.1 c.1} := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, isTarget_two, Subtype.forall,
        Subtype.exists, and_imp]
      exact ⟨fun ⟨c, ⟨hc, hl⟩, hq⟩ => ⟨c, ⟨hc, hq⟩, hl⟩,
        fun ⟨c, ⟨hc, hq⟩, hl⟩ => ⟨c, ⟨hc, hl⟩, hq⟩⟩
    exact he ▸ isOpen_iUnion fun c => isOpen_iInter_of_finite fun d => isOpen_lt (hc _) (hc _)

/-- On glued sides the nearness to dots is the same and the dots are glued. -/
theorem IsTarget.map {k : Fin 3} {a i : Fin 4} {x q : trianglePoints a}
    (h : IsTarget k a x q) (g : Perm (Fin 4)) (y : trianglePoints (g a)) (h0 : x.1 i = 0)
    (hy : y.1 = x.1 ∘ g.symm) :
    q.1 i = 0 ∧ ∃ q' : trianglePoints (g a), q'.1 = q.1 ∘ g.symm ∧ IsTarget k (g a) y q' := by
  have hia : i ≠ a := fun e => by
    rw [e, x.2.2] at h0
    norm_num at h0
  have hy' : ∀ d, y.1 (g d) = x.1 d := fun d => by simp [hy]
  fin_cases k
  · exact absurd h0 (h.1 i).ne'
  · obtain ⟨b, ⟨hb, hl⟩, rfl⟩ := h
    obtain rfl : b = i := by
      by_contra hne
      have := hl i (Ne.symm hne)
      rw [h0] at this
      exact absurd (x.2.1.1 b) (not_le.2 this)
    refine ⟨midDot_apply_apex hb, midDot (g a) (g b), midDot_map g a b, g b,
      ⟨g.injective.ne hb, fun d hd => ?_⟩, rfl⟩
    obtain ⟨d, rfl⟩ := g.surjective d
    rw [hy', hy']
    exact hl d fun e => hd (by rw [e])
  · obtain ⟨c, ⟨hc, hl⟩, rfl⟩ := h
    have hci : c ≠ i := by
      rintro rfl
      obtain ⟨d, hda, hdc⟩ : ∃ d, d ≠ a ∧ d ≠ c := by
        revert hc
        clear * -
        revert a c
        decide
      have := hl d hda hdc
      rw [h0] at this
      exact absurd (x.2.1.1 d) (not_le.2 this)
    refine ⟨cornerDot_apply_other hc hia hci.symm, cornerDot (g a) (g c), cornerDot_map g a c,
      g c, ⟨g.injective.ne hc, fun d hda hdc => ?_⟩, rfl⟩
    obtain ⟨d, rfl⟩ := g.surjective d
    rw [hy', hy']
    exact hl d (fun e => hda (by rw [e])) fun e => hdc (by rw [e])

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The points of the triangles near a dot of the kind `k`. -/
def nearSet (T : GluedTetrahedra M) (k : Fin 3) : Set (SurfacePoint T) :=
  {p | ∃ q, IsTarget k p.1.2 p.2 q}

open Classical in
/-- The dot of the kind `k` that a point is near; the point itself where there is none. -/
def target (k : Fin 3) (p : SurfacePoint T) : trianglePoints p.1.2 :=
  if h : ∃ q, IsTarget k p.1.2 p.2 q then h.choose else p.2

/-- The dot of a point near one. -/
theorem target_eq {k : Fin 3} {p : SurfacePoint T} {q : trianglePoints p.1.2}
    (h : IsTarget k p.1.2 p.2 q) : target k p = q := by
  have he : ∃ q, IsTarget k p.1.2 p.2 q := ⟨q, h⟩
  rw [target, dif_pos he]
  exact he.choose_spec.unique h

/-- The points near the dots of one kind are open. -/
theorem isOpen_nearSet (k : Fin 3) : IsOpen (nearSet T k) := by
  refine isOpen_sigma_iff.2 fun z => ?_
  show IsOpen {x : trianglePoints z.2 | ∃ q, IsTarget k z.2 x q}
  rw [Set.ofPred_exists]
  exact isOpen_iUnion fun q => isOpen_isTarget k z.2 q

/-- The straight slide of a point towards its dot, read in the space. -/
def slide (k : Fin 3) (p : SurfacePoint T) (u : I) : M :=
  triangleMap T p.1.1 p.1.2
    (affineIn ![p.2, target k p] (stdSimplexHomeomorphUnitInterval.symm u))

/-- The coordinates of a segment. -/
theorem affineIn_pair (a : Fin 4) (x y : trianglePoints a) (u : I) :
    (affineIn ![x, y] (stdSimplexHomeomorphUnitInterval.symm u)).1 =
      (1 - (u : ℝ)) • x.1 + (u : ℝ) • y.1 := by
  have hz : stdSimplexHomeomorphUnitInterval (stdSimplexHomeomorphUnitInterval.symm u) = u :=
    Homeomorph.apply_symm_apply _ u
  have h1 : (stdSimplexHomeomorphUnitInterval.symm u) 1 = (u : ℝ) := congrArg Subtype.val hz
  have h0 : (stdSimplexHomeomorphUnitInterval.symm u) 0 = 1 - (u : ℝ) := by
    have := stdSimplex.add_eq_one (stdSimplexHomeomorphUnitInterval.symm u)
    linarith
  show SingularSimplex.affine (fun i => (![x, y] i).1) _ = _
  simp [SingularSimplex.affine_apply, Fin.sum_univ_two, h0, h1]

/-- The slide begins at the point. -/
theorem slide_zero (k : Fin 3) (p : SurfacePoint T) : slide k p 0 = surfaceMap T p := by
  refine congrArg (fun x => surfaceMap T ⟨p.1, x⟩) (Subtype.ext ?_)
  rw [affineIn_pair]
  simp

/-- The slide ends at the dot. -/
theorem slide_one (k : Fin 3) (p : SurfacePoint T) :
    slide k p 1 = surfaceMap T ⟨p.1, target k p⟩ := by
  refine congrArg (fun x => surfaceMap T ⟨p.1, x⟩) (Subtype.ext ?_)
  rw [affineIn_pair]
  simp

/-- Nearness and the slide do not depend on the triangle in which a point is read. -/
theorem slide_eq_of_surfaceMap_eq (k : Fin 3) {p p' : SurfacePoint T}
    (h : surfaceMap T p = surfaceMap T p') :
    (p ∈ nearSet T k ↔ p' ∈ nearSet T k) ∧ (p ∈ nearSet T k → slide k p = slide k p') := by
  classical
  let F : SurfacePoint T → Option (I → M) := fun s =>
    if s ∈ nearSet T k then some (slide k s) else none
  suffices hF : F p = F p' by
    simp only [F] at hF
    split_ifs at hF with h1 h2
    · exact ⟨iff_of_true h1 h2, fun _ => Option.some.inj hF⟩
    · exact ⟨iff_of_false h1 (by assumption), fun hn => absurd hn h1⟩
  refine eq_of_surfaceMap_eq F ?_ h
  intro f a x y ha h0 hy
  by_cases hx : (⟨((T.side (f, false)).1, a), x⟩ : SurfacePoint T) ∈ nearSet T k
  · obtain ⟨q, hq⟩ := hx
    obtain ⟨hq0, q', hq', hq'T⟩ := hq.map (T.perm f) y h0 hy
    simp only [F]
    rw [if_pos ⟨q, hq⟩, if_pos ⟨q', hq'T⟩]
    refine congrArg some (funext fun u => ?_)
    rw [slide, slide, target_eq (p := ⟨((T.side (f, false)).1, a), x⟩) hq,
      target_eq (p := ⟨((T.side (f, true)).1, T.perm f a), y⟩) hq'T]
    refine surfaceMap_glue f a _ _ ?_ ?_
    · rw [affineIn_pair]
      simp [h0, hq0]
    · rw [affineIn_pair, affineIn_pair, hy, hq']
      rfl
  · have hy' : (⟨((T.side (f, true)).1, T.perm f a), y⟩ : SurfacePoint T) ∉ nearSet T k := by
      rintro ⟨q, hq⟩
      have hx' : x.1 = y.1 ∘ ((T.perm f).symm).symm := by
        rw [hy, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      have key : ∀ (b : Fin 4) (z : trianglePoints b), (T.perm f).symm (T.perm f a) = b →
          z.1 = x.1 → ∃ q, IsTarget k b z q := by
        rintro b z rfl hz
        obtain ⟨-, q', -, hq'⟩ := hq.map (T.perm f).symm z (i := (T.side (f, true)).2)
          (by rw [hy, Function.comp_apply, ← T.perm_apex, Equiv.symm_apply_apply]; exact h0)
          (by rw [hz, hx'])
        exact ⟨q', hq'⟩
      exact hx (key a x (Equiv.symm_apply_apply _ a) rfl)
    simp only [F]
    rw [if_neg hx, if_neg hy']

/-- The coordinates of the points of the triangles depend continuously on them. -/
theorem continuous_coord : Continuous fun p : SurfacePoint T => p.2.1 :=
  continuous_sigma fun _ => continuous_subtype_val

/-- The slide is continuous at the points near a dot. -/
theorem continuous_slide (k : Fin 3) :
    Continuous fun w : nearSet T k × I => slide k w.1.1 w.2 := by
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨⟨⟨z, x⟩, q, hq⟩, u⟩
  let W : Set (nearSet T k × I) :=
    {w | w.1.1.1 = z} ∩ {w | ∀ hz : w.1.1.1 = z,
      IsTarget k z.2 (cast (congrArg (fun e : T.Tet × Fin 4 => (trianglePoints e.2 : Type)) hz)
        w.1.1.2) q}
  have hWeq : W = (fun w : nearSet T k × I => w.1.1) ⁻¹'
      (Sigma.mk z '' {x : trianglePoints z.2 | IsTarget k z.2 x q}) := by
    ext ⟨⟨⟨z', x'⟩, h'⟩, u'⟩
    constructor
    · rintro ⟨h1, h2⟩
      obtain rfl : z' = z := h1
      exact ⟨x', h2 rfl, rfl⟩
    · rintro ⟨x'', hx'', he⟩
      obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
      obtain rfl := eq_of_heq he
      exact ⟨rfl, fun _ => hx''⟩
  have hW : IsOpen W := by
    rw [hWeq]
    have hmk : IsOpenMap (@Sigma.mk (T.Tet × Fin 4) (fun e => trianglePoints e.2) z) :=
      isOpenMap_sigmaMk
    exact (hmk _ (isOpen_isTarget k z.2 q)).preimage (continuous_subtype_val.comp continuous_fst)
  refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt
    (hW.mem_nhds ⟨rfl, fun _ => hq⟩)
  have hmem : ∀ w : W, (1 - (w.1.2 : ℝ)) • w.1.1.1.2.1 + (w.1.2 : ℝ) • q.1 ∈
      trianglePoints z.2 := fun w => by
    have hx : w.1.1.1.2.1 ∈ trianglePoints z.2 := by
      have h := w.2.1
      rw [← show w.1.1.1.1 = z from h]
      exact w.1.1.1.2.2
    exact convex_trianglePoints _ hx q.2 (sub_nonneg.2 w.1.2.2.2) w.1.2.2.1 (by ring)
  have hcont : Continuous fun w : W => (⟨(1 - (w.1.2 : ℝ)) • w.1.1.1.2.1 + (w.1.2 : ℝ) • q.1,
      hmem w⟩ : trianglePoints z.2) := by
    refine Continuous.subtype_mk ?_ _
    have hu : Continuous fun w : W => (w.1.2 : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    exact ((continuous_const.sub hu).smul (continuous_coord.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val)))).add (hu.smul continuous_const)
  refine ((triangleMap T z.1 z.2).continuous.comp hcont).congr ?_
  rintro ⟨⟨⟨⟨z', x'⟩, h'⟩, u'⟩, h1, h2⟩
  obtain rfl : z' = z := h1
  show triangleMap T z'.1 z'.2 _ = slide k ⟨z', x'⟩ u'
  rw [slide, target_eq (p := ⟨z', x'⟩) (h2 rfl)]
  exact congrArg (triangleMap T z'.1 z'.2) (Subtype.ext (affineIn_pair _ x' q u').symm)

open Simplicial in
/-- **A path near the dots of one kind** is, modulo boundaries on the surface, the difference of
the segments from its ends to their dots. -/
theorem chainClass_eq_segmentClass_sub [T2Space M] (hI : ∀ t a, T.ideal t a) (k : Fin 3)
    (c : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌)
    (hs : ∀ s, ∃ p ∈ nearSet T k, surfaceMap T p = SingularSimplex.toMap c s)
    {p p' : SurfacePoint T}
    (hp : surfaceMap T p = SingularSimplex.toMap c (stdSimplex.vertex 0))
    (hp' : surfaceMap T p' = SingularSimplex.toMap c (stdSimplex.vertex 1)) :
    chainClass T.truncationSurface (Finsupp.single c 1) =
      segmentClass T p.1.1 p.1.2 p.2 (target k p) -
        segmentClass T p'.1.1 p'.1.2 p'.2 (target k p') := by
  classical
  let path : C(stdSimplex ℝ (Fin 2), M) := SingularSimplex.toMap c
  have hc : ∀ (s : stdSimplex ℝ (Fin 2)) (r : SurfacePoint T), surfaceMap T r = path s →
      r ∈ nearSet T k := fun s r hr => by
    obtain ⟨r₀, h0, h1⟩ := hs s
    exact (slide_eq_of_surfaceMap_eq k (h1.trans hr.symm)).1.1 h0
  let K : Set (stdSimplex ℝ (Fin 2) × SurfacePoint T) := {w | surfaceMap T w.2 = path w.1}
  have hK : IsCompact K :=
    (isClosed_eq ((surfaceMap T).continuous.comp continuous_snd)
      (path.continuous.comp continuous_fst)).isCompact
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  choose rep hrepn hrep using hs
  let Ψ : stdSimplex ℝ (Fin 2) × I → M := fun w => slide k (rep w.1) w.2
  have hπ : IsQuotientMap fun w : K × I => (w.1.1.1, w.2) := by
    have hc : Continuous fun w : K × I => (w.1.1.1, w.2) := by fun_prop
    exact hc.isClosedMap.isQuotientMap hc fun ⟨s, u⟩ => ⟨(⟨(s, rep s), hrep s⟩, u), rfl⟩
  have hΨ : Continuous Ψ := by
    rw [hπ.continuous_iff]
    have hnear : ∀ w : K, w.1.2 ∈ nearSet T k := fun w => hc w.1.1 w.1.2 w.2
    have hlift : Continuous fun w : K × I => ((⟨w.1.1.2, hnear w.1⟩ : nearSet T k), w.2) :=
      (Continuous.subtype_mk (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
        _).prodMk continuous_snd
    refine ((continuous_slide k).comp hlift).congr fun w => ?_
    show slide k w.1.1.2 w.2 = slide k (rep w.1.1.1) w.2
    exact congrFun ((slide_eq_of_surfaceMap_eq k (w.1.2.trans (hrep _).symm)).2 (hnear w.1)) w.2
  let clamp : ℝ × ℝ → stdSimplex ℝ (Fin 2) × I := fun w =>
    (stdSimplexHomeomorphUnitInterval.symm (Set.projIcc 0 1 zero_le_one w.1),
      Set.projIcc 0 1 zero_le_one w.2)
  let g : C(ℝ × ℝ, M) := ⟨Ψ ∘ clamp, hΨ.comp (by fun_prop)⟩
  have hS : ∀ w, g w ∈ T.truncationSurface := fun w => surfaceMap_mem _ (hI _ _)
  have htri : ∀ A B C : ℝ × ℝ,
      chainClass T.truncationSurface (Finsupp.single (SingularSimplex.seg g B C) 1) +
        chainClass T.truncationSurface (Finsupp.single (SingularSimplex.seg g A B) 1) =
      chainClass T.truncationSurface (Finsupp.single (SingularSimplex.seg g A C) 1) := by
    intro A B C
    have h := chainClass_faces (SingularSimplex.tri g A B C) fun z => by
      rw [SingularSimplex.tri, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
      exact hS _
    rwa [SingularSimplex.δ_zero_tri, SingularSimplex.δ_two_tri, SingularSimplex.δ_one_tri] at h
  have hvalue : ∀ (A B : ℝ × ℝ) (z : stdSimplex ℝ (Fin 2)),
      SingularSimplex.toMap (SingularSimplex.seg g A B) z =
        Ψ (clamp ((1 - z 1) • A + z 1 • B)) := fun A B z => by
    rw [SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
    exact congrArg g (SingularSimplex.affine_pair A B z)
  have hproj : ∀ z : stdSimplex ℝ (Fin 2), stdSimplexHomeomorphUnitInterval.symm
      (Set.projIcc 0 1 zero_le_one (z 1)) = z := fun z => by
    rw [show Set.projIcc (0 : ℝ) 1 zero_le_one (z 1) = stdSimplexHomeomorphUnitInterval z from
      Set.projIcc_of_mem _ (SingularSimplex.coord_one_mem z), Homeomorph.symm_apply_apply]
  have hproj' : ∀ z : stdSimplex ℝ (Fin 2), Set.projIcc (0 : ℝ) 1 zero_le_one (z 1) =
      stdSimplexHomeomorphUnitInterval z := fun z =>
    Set.projIcc_of_mem _ (SingularSimplex.coord_one_mem z)
  have hv0 : stdSimplexHomeomorphUnitInterval.symm (0 : I) = stdSimplex.vertex 0 := by
    rw [Homeomorph.symm_apply_eq]; exact stdSimplexHomeomorphUnitInterval_zero.symm
  have hv1 : stdSimplexHomeomorphUnitInterval.symm (1 : I) = stdSimplex.vertex 1 := by
    rw [Homeomorph.symm_apply_eq]; exact stdSimplexHomeomorphUnitInterval_one.symm
  have hside : ∀ (e : I) (r : SurfacePoint T),
      surfaceMap T r = path (stdSimplexHomeomorphUnitInterval.symm e) →
      chainClass T.truncationSurface
          (Finsupp.single (SingularSimplex.seg g ((e : ℝ), 0) ((e : ℝ), 1)) 1) =
        segmentClass T r.1.1 r.1.2 r.2 (target k r) := by
    intro e r hr
    refine congrArg (fun τ => chainClass _ (Finsupp.single τ 1))
      (SingularSimplex.ext_toMap fun z => ?_)
    rw [hvalue, triangleSimplex, SingularSimplex.toMap_ofMap]
    have he : ((1 - z 1) • ((e : ℝ), (0 : ℝ)) + z 1 • ((e : ℝ), (1 : ℝ))) = ((e : ℝ), z 1) := by
      ext <;> simp; ring
    rw [he]
    show slide k (rep (stdSimplexHomeomorphUnitInterval.symm
      (Set.projIcc 0 1 zero_le_one (e : ℝ)))) (Set.projIcc 0 1 zero_le_one (z 1)) = _
    rw [Set.projIcc_val, hproj', congrFun ((slide_eq_of_surfaceMap_eq k
      ((hrep _).trans hr.symm)).2 (hrepn _)) _, slide, Homeomorph.symm_apply_apply]
    rfl
  have hbot : SingularSimplex.seg g ((0 : ℝ), 0) (1, 0) = c := by
    refine SingularSimplex.ext_toMap fun z => ?_
    rw [hvalue]
    have he : ((1 - z 1) • ((0 : ℝ), (0 : ℝ)) + z 1 • ((1 : ℝ), (0 : ℝ))) = (z 1, (0 : ℝ)) := by
      ext <;> simp
    rw [he]
    show slide k (rep (stdSimplexHomeomorphUnitInterval.symm
      (Set.projIcc 0 1 zero_le_one (z 1)))) (Set.projIcc 0 1 zero_le_one 0) = _
    rw [hproj, Set.projIcc_left, show (⟨0, _⟩ : I) = 0 from rfl, slide_zero]
    exact hrep z
  -- the far side is constant
  have hfin : (Set.range fun s : stdSimplex ℝ (Fin 2) => Ψ (s, 1)).Finite := by
    have hsub : (Set.range fun s : stdSimplex ℝ (Fin 2) => Ψ (s, 1)) ⊆
        ⋃ z : T.Tet × Fin 4, (fun q => surfaceMap T ⟨z, q⟩) ''
          ({centreDot z.2} ∪ Set.range (midDot z.2) ∪ Set.range (cornerDot z.2)) := by
      rintro _ ⟨s, rfl⟩
      refine Set.mem_iUnion.2 ⟨(rep s).1, target k (rep s), ?_, (slide_one k _).symm⟩
      obtain ⟨q, hq⟩ := hrepn s
      rw [target_eq hq]
      fin_cases k
      · exact Or.inl (Or.inl hq.2)
      · obtain ⟨b, -, rfl⟩ := hq
        exact Or.inl (Or.inr ⟨b, rfl⟩)
      · obtain ⟨c, -, rfl⟩ := hq
        exact Or.inr ⟨c, rfl⟩
    refine (Set.finite_iUnion fun z => Set.Finite.image _ ?_).subset hsub
    exact ((Set.finite_singleton _).union (Set.finite_range _)).union (Set.finite_range _)
  have hconst : ∀ s s' : stdSimplex ℝ (Fin 2), Ψ (s, 1) = Ψ (s', 1) := by
    intro s s'
    have hpre : IsPreconnected (Set.range fun s : stdSimplex ℝ (Fin 2) => Ψ (s, 1)) := by
      have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
        Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
      exact isPreconnected_range (hΨ.comp (by fun_prop))
    by_contra hne
    exact (hpre.infinite_of_nontrivial ⟨_, ⟨s, rfl⟩, _, ⟨s', rfl⟩, hne⟩) hfin
  have htop : chainClass T.truncationSurface
      (Finsupp.single (SingularSimplex.seg g ((0 : ℝ), 1) (1, 1)) 1) = 0 := by
    have he : SingularSimplex.seg g ((0 : ℝ), 1) (1, 1) =
        triangleSimplex T p.1.1 p.1.2 ![target k p, target k p] := by
      refine SingularSimplex.ext_toMap fun z => ?_
      rw [hvalue, triangleSimplex, SingularSimplex.toMap_ofMap]
      have he : ((1 - z 1) • ((0 : ℝ), (1 : ℝ)) + z 1 • ((1 : ℝ), (1 : ℝ))) = (z 1, (1 : ℝ)) := by
        ext <;> simp
      rw [he]
      show Ψ (_, Set.projIcc 0 1 zero_le_one 1) = surfaceMap T ⟨p.1, affineIn _ z⟩
      rw [Set.projIcc_right, show (⟨1, _⟩ : I) = 1 from rfl, hconst _ (stdSimplex.vertex 0)]
      show slide k (rep _) 1 = _
      rw [congrFun ((slide_eq_of_surfaceMap_eq k ((hrep _).trans hp.symm)).2 (hrepn _)) 1,
        slide_one]
      refine congrArg (fun x => surfaceMap T ⟨p.1, x⟩) (Subtype.ext ?_)
      show _ = SingularSimplex.affine (fun i => (![target k p, target k p] i).1) z
      rw [SingularSimplex.affine_apply, Fin.sum_univ_two]
      simp [← add_smul, stdSimplex.add_eq_one z]
    rw [he]
    exact segmentClass_self hI _ _ _
  have h1 := htri ((0 : ℝ), 0) (1, 0) (1, 1)
  have h2 := htri ((0 : ℝ), 0) (0, 1) (1, 1)
  have hleft := hside 0 p (by rw [hv0]; exact hp)
  have hright := hside 1 p' (by rw [hv1]; exact hp')
  rw [Set.Icc.coe_zero] at hleft
  rw [Set.Icc.coe_one] at hright
  rw [hbot, hright] at h1
  rw [htop, hleft, zero_add] at h2
  rw [← h2] at h1
  exact eq_sub_of_add_eq' h1

end SpineCalculus

end
