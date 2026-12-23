/-
Charts of a developed triangulation with one cusp.
-/
import Canon.Lemmas.KnotResurgence.IdealDeveloping.CuspUniformisation
import Canon.Lemmas.SpineCalculus.TruncatedSpace
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Charts of a developed triangulation with one cusp

The interior of a developed ideal triangulation has charts from the covering by hyperbolic space.
The collar of the cusp torus is the product of the torus with an interval, by the retraction and
the largest coordinate, and the torus is locally the plane.  So the space has charts in the half
space in which exactly the points of the torus are boundary points.

## Main results

* `TuraevViro.IdealDeveloping.exists_chartedSpace`: the charts.
-/

noncomputable section

open Set Topology
open scoped Manifold
open Hyperbolic

namespace TuraevViro.IdealDeveloping

open GluedTetrahedra

/-- The plane times the line as Euclidean space, the last coordinate first. -/
def heightFirst : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![x.2, x.1.re, x.1.im]
  invFun y := (⟨y 1, y 2⟩, y 0)
  left_inv x := by simp
  right_inv y := by ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun :=
    (Complex.equivRealProdCLM.symm.continuous.comp
      (show Continuous fun y : EuclideanSpace ℝ (Fin 3) => (y 1, y 2) by fun_prop)).prodMk
      (by fun_prop)

/-- An embedding onto an open part of the closed upper half gives an open embedding in the half
space. -/
theorem isOpenEmbedding_halfSpace {X : Type*} [TopologicalSpace X] {f : X → ℂ × ℝ}
    (hf : IsEmbedding f) {W : Set (ℂ × ℝ)} (hW : IsOpen W)
    (hr : range f = W ∩ {x | 0 ≤ x.2}) :
    ∃ g : X → EuclideanHalfSpace 3, IsOpenEmbedding g ∧
      ∀ x, (g x).1 = heightFirst (f x) := by
  have hmem : ∀ x, 0 ≤ heightFirst (f x) 0 := fun x =>
    show 0 ≤ (f x).2 from ((hr ▸ mem_range_self x : f x ∈ W ∩ _)).2
  refine ⟨fun x => ⟨heightFirst (f x), hmem x⟩, ⟨?_, ?_⟩, fun _ => rfl⟩
  · exact IsEmbedding.of_comp ((heightFirst.continuous.comp hf.continuous).subtype_mk _)
      continuous_subtype_val (heightFirst.isEmbedding.comp hf)
  · have e : range (fun x => (⟨heightFirst (f x), hmem x⟩ : EuclideanHalfSpace 3)) =
        Subtype.val ⁻¹' (heightFirst '' W) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨f x, (hr ▸ mem_range_self x : f x ∈ W ∩ _).1, rfl⟩
      · rintro ⟨w, hw, e⟩
        obtain ⟨x, rfl⟩ : w ∈ range f := hr.symm ▸ ⟨hw, by
          have := y.2
          rw [← e] at this
          exact this⟩
        exact ⟨x, Subtype.ext e⟩
    rw [e]
    exact (heightFirst.isOpenMap W hW).preimage continuous_subtype_val

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The largest coordinate of a point, two thirds on the cusp tori. -/
def collarHeight (T : GluedTetrahedra M) (y : M) : ℝ :=
  Quot.lift (fun p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t) =>
      Finset.univ.sup' Finset.univ_nonempty (p.2 : Fin 4 → ℝ))
    (fun p q ⟨f, _, _, _, h⟩ => by
      refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) (Finset.sup'_le _ _ fun a _ => ?_)
      · refine le_of_eq_of_le ?_ (Finset.le_sup' _ (Finset.mem_univ (T.perm f a)))
        simp [h]
      · exact le_of_eq_of_le (congrFun h a) (Finset.le_sup' (p.2 : Fin 4 → ℝ) (Finset.mem_univ _)))
    (T.homeo.symm y)

theorem collarHeight_mk (p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) :
    collarHeight T (T.homeo (Quot.mk _ p)) =
      Finset.univ.sup' Finset.univ_nonempty (p.2 : Fin 4 → ℝ) := by
  show Quot.lift _ _ (T.homeo.symm (T.homeo _)) = _
  exact congrArg (Quot.lift _ _) (T.homeo.symm_apply_apply _)

theorem continuous_collarHeight : Continuous (collarHeight T) := by
  refine (isQuotientMap_homeo_mk T).continuous_iff.2 ?_
  simp only [Function.comp_def, collarHeight_mk]
  exact continuous_sigma fun t => Continuous.finset_sup'_apply _ fun a _ =>
    (continuous_apply a).comp continuous_subtype_val

/-- The coordinate above one half is the largest. -/
theorem collarHeight_eq {t : T.Tet} {p : truncatedTetrahedron (T.ideal t)} {a : Fin 4}
    (ha : 1 / 2 < (p : Fin 4 → ℝ) a) :
    collarHeight T (T.homeo (Quot.mk _ ⟨t, p⟩)) = (p : Fin 4 → ℝ) a := by
  rw [collarHeight_mk]
  refine le_antisymm (Finset.sup'_le _ _ fun b _ => ?_)
    (Finset.le_sup' (p : Fin 4 → ℝ) (Finset.mem_univ a))
  rcases eq_or_ne b a with rfl | hb
  · exact le_rfl
  · exact le_trans (le_of_not_gt ((sum_collar_rest p.2.1 ha).2 b hb)) ha.le

/-- A point of height above one half has such a coordinate. -/
theorem exists_half_lt {t : T.Tet} {p : truncatedTetrahedron (T.ideal t)}
    (h : 1 / 2 < collarHeight T (T.homeo (Quot.mk _ ⟨t, p⟩))) :
    ∃ a, 1 / 2 < (p : Fin 4 → ℝ) a := by
  obtain ⟨a, -, ha⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (p : Fin 4 → ℝ)
  exact ⟨a, by rwa [collarHeight_mk, ha] at h⟩

theorem mem_collar_of_height {y : M} (h : 3 / 5 ≤ collarHeight T y) : y ∈ collar T := by
  obtain ⟨⟨t, p⟩, rfl⟩ := (isQuotientMap_homeo_mk T).surjective y
  exact ⟨t, p, exists_half_lt (lt_of_lt_of_le (by norm_num) h), rfl⟩

/-- The point over a point of a truncation triangle at height `s`. -/
def spread (s : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun b => if x b = 2 / 3 then s else x b * (3 * (1 - s))

theorem spread_collarPoint {I : Fin 4 → Prop} {x : Fin 4 → ℝ} (hx : x ∈ truncatedTetrahedron I)
    {a : Fin 4} (ha : 1 / 2 < x a) (hle : x a ≤ 2 / 3) : spread (x a) (collarPoint x) = x := by
  obtain ⟨hs, hb⟩ := sum_collar_rest hx.1 ha
  have hpos : 0 < 3 * (1 - x a) := by linarith
  funext b
  rcases eq_or_ne b a with rfl | h
  · simp only [spread, collarPoint, if_pos ha, if_true]
  · have h1 : x b ≤ 1 - x a := by
      rw [← hx.1.2, ← Finset.sum_erase_eq_sub (Finset.mem_univ a)]
      exact Finset.single_le_sum (fun c _ => hx.1.1 c)
        (Finset.mem_erase.2 ⟨h, Finset.mem_univ b⟩)
    have h2 : collarPoint x b = x b / (3 * (1 - x a)) := by
      simp only [collarPoint, hs, if_neg (hb b h)]
    have h3 : collarPoint x b ≠ 2 / 3 := by
      rw [h2, Ne, div_eq_iff hpos.ne']
      linarith
    rw [spread, if_neg h3, h2, div_mul_cancel₀ _ hpos.ne']

variable (hI : ∀ t a, T.ideal t a)

/-- The point over a point of a triangle is in the tetrahedron, at the same vertex. -/
theorem spread_mem {s : ℝ} (hs : 1 / 2 < s) (hs' : s ≤ 2 / 3) {t : T.Tet} {x : Fin 4 → ℝ}
    (hx : x ∈ truncatedTetrahedron (T.ideal t)) {a : Fin 4} (ha : x a = 2 / 3) :
    spread s x ∈ truncatedTetrahedron (T.ideal t) ∧ spread s x a = s ∧
      collarPoint (spread s x) = x := by
  have hle : ∀ b ≠ a, x b ≤ 1 / 3 := fun b hb => triangle_le ⟨hx, ha⟩ hb
  have hne : ∀ b ≠ a, spread s x b = x b * (3 * (1 - s)) := fun b hb =>
    if_neg (by have := hle b hb; linarith)
  have hself : spread s x a = s := if_pos ha
  have hle' : ∀ b ≠ a, spread s x b ≤ 1 - s := fun b hb => by
    rw [hne b hb]
    nlinarith [hle b hb]
  have hmem : spread s x ∈ stdSimplex ℝ (Fin 4) := by
    refine ⟨fun b => ?_, ?_⟩
    · rcases eq_or_ne b a with rfl | hb
      · rw [hself]; linarith
      · rw [hne b hb]; exact mul_nonneg (hx.1.1 b) (by linarith)
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hself,
        Finset.sum_congr rfl fun b hb => hne b (Finset.ne_of_mem_erase hb), ← Finset.sum_mul,
        triangle_sum ⟨hx, ha⟩]
      ring
  refine ⟨⟨hmem, fun b _ => ?_⟩, hself, funext fun b => ?_⟩
  · rcases eq_or_ne b a with rfl | hb
    · rw [hself]; exact hs'
    · linarith [hle' b hb]
  · have hb' : 1 / 2 < spread s x a := by rw [hself]; exact hs
    obtain ⟨hsum, hrest⟩ := sum_collar_rest hmem hb'
    rcases eq_or_ne b a with rfl | hb
    · simp only [collarPoint, if_pos hb', ha]
    · simp only [collarPoint, if_neg (hrest b hb)]
      rw [hsum, hne b hb, hself]
      exact mul_div_cancel_right₀ _ (by linarith)

include hI in
/-- Glued points of the triangles stay glued at height `s`. -/
theorem spread_glued {s : ℝ} (hs : 1 / 2 < s) (hs' : s ≤ 2 / 3)
    {p q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)}
    (h : Relation.EqvGen (GlueStep T.side T.perm T.ideal) p q)
    {p' : truncatedTetrahedron (T.ideal p.1)} {q' : truncatedTetrahedron (T.ideal q.1)}
    (hp : ∃ a, (p.2 : Fin 4 → ℝ) a = 2 / 3) (hp' : (p' : Fin 4 → ℝ) = spread s p.2)
    (hq' : (q' : Fin 4 → ℝ) = spread s q.2) :
    T.homeo (Quot.mk _ ⟨p.1, p'⟩) = T.homeo (Quot.mk _ ⟨q.1, q'⟩) := by
  classical
  let g : (Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) → M := fun r =>
    if hr : ∃ a, (r.2 : Fin 4 → ℝ) a = 2 / 3 then
      T.homeo (Quot.mk _ ⟨r.1, ⟨spread s r.2,
        let ⟨a, ha⟩ := hr; (spread_mem hs hs' r.2.2 ha).1⟩⟩)
    else T.homeo (Quot.mk _ r)
  have hg : ∀ r r', GlueStep T.side T.perm T.ideal r r' → g r = g r' := fun r r' hst => by
    obtain ⟨f, h1, h2, h3, h4⟩ := hst
    by_cases hr : ∃ a, (r.2 : Fin 4 → ℝ) a = 2 / 3
    · obtain ⟨a, ha⟩ := hr
      have hr' : ∃ a, (r'.2 : Fin 4 → ℝ) a = 2 / 3 := ⟨T.perm f a, by simp [h4, ha]⟩
      simp only [g, dif_pos (⟨a, ha⟩ : ∃ a, (r.2 : Fin 4 → ℝ) a = 2 / 3), dif_pos hr']
      refine congrArg T.homeo (Quot.sound ⟨f, h1, ?_, h3, ?_⟩)
      · show spread s _ _ = 0
        simp only [spread]
        rw [if_neg (by rw [h2]; norm_num), h2, zero_mul]
      · show spread s (r'.2 : Fin 4 → ℝ) = _
        rw [h4]
        rfl
    · have hr' : ¬∃ a, (r'.2 : Fin 4 → ℝ) a = 2 / 3 := fun ⟨a, ha⟩ => hr ⟨_, by
        rw [h4] at ha
        exact ha⟩
      simp only [g, dif_neg hr, dif_neg hr']
      exact congrArg T.homeo (Quot.sound ⟨f, h1, h2, h3, h4⟩)
  have hgl : ∀ r r', Relation.EqvGen (GlueStep T.side T.perm T.ideal) r r' → g r = g r' := by
    intro r r' hrr
    induction hrr with
    | rel r r' hst => exact hg r r' hst
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hq : ∃ a, (q.2 : Fin 4 → ℝ) a = 2 / 3 := by
    by_contra hne
    push Not at hne
    obtain ⟨a, ha⟩ := hp
    exact ((glueStep_lt_iff h).2 (fun b => (q.2.2.2 b (hI _ b)).lt_of_ne (hne b)) a).ne ha
  have e := hgl p q h
  simp only [g, dif_pos hp, dif_pos hq] at e
  have hP : ∀ (r : Σ t : T.Tet, truncatedTetrahedron (T.ideal t))
      (r' : truncatedTetrahedron (T.ideal r.1)) (hm : spread s r.2 ∈ truncatedTetrahedron (T.ideal r.1)),
      (r' : Fin 4 → ℝ) = spread s r.2 → r' = ⟨_, hm⟩ := fun r r' hm e => Subtype.ext e
  rw [hP p p' _ hp', hP q q' _ hq']
  exact e

include hI in
/-- **The collar of a single cusp torus is its product with an interval.** -/
theorem exists_collarHomeomorph [Subsingleton T.Cusp] (h₀ : T.Cusp) :
    ∃ Θ : {y : M // 3 / 5 ≤ collarHeight T y} ≃ₜ ↥(T.cuspTorus h₀) × Icc (3 / 5 : ℝ) (2 / 3),
      ∀ y, (Θ y).2.1 = collarHeight T y.1 := by
  classical
  have hU : ⋃ h, T.cuspTorus h = T.cuspTorus h₀ := by
    ext y
    simp only [mem_iUnion]
    exact ⟨fun ⟨h, hy⟩ => Subsingleton.elim h h₀ ▸ hy, fun hy => ⟨h₀, hy⟩⟩
  obtain ⟨r, hr⟩ := exists_collarRetraction (T := T) hI
  have hT2 : T2Space M := SpineCalculus.t2Space T
  have hle : ∀ y, collarHeight T y ≤ 2 / 3 := fun y => by
    obtain ⟨⟨t, p⟩, rfl⟩ := (isQuotientMap_homeo_mk T).surjective y
    rw [collarHeight_mk]
    exact Finset.sup'_le _ _ fun a _ => p.2.2 a (hI t a)
  have hcompact : CompactSpace M := by
    have : ∀ t : T.Tet, CompactSpace (truncatedTetrahedron (T.ideal t)) := fun t =>
      isCompact_iff_compactSpace.1 <| (isCompact_stdSimplex ℝ (Fin 4)).inter_right
        (show IsClosed {p : Fin 4 → ℝ | ∀ a, T.ideal t a → p a ≤ 2 / 3} by
          simp only [Set.ofPred_forall]
          exact isClosed_iInter fun a => isClosed_iInter fun _ =>
            isClosed_le (continuous_apply a) continuous_const)
    exact (isQuotientMap_homeo_mk T).surjective.compactSpace (isQuotientMap_homeo_mk T).continuous
  have : CompactSpace {y : M // 3 / 5 ≤ collarHeight T y} :=
    isCompact_iff_compactSpace.1 (isClosed_le continuous_const continuous_collarHeight).isCompact
  let Θ : {y : M // 3 / 5 ≤ collarHeight T y} → ↥(T.cuspTorus h₀) × Icc (3 / 5 : ℝ) (2 / 3) :=
    fun y => (⟨(r ⟨y.1, mem_collar_of_height y.2⟩).1,
      hU ▸ (r ⟨y.1, mem_collar_of_height y.2⟩).2⟩, ⟨collarHeight T y.1, y.2, hle _⟩)
  have hΘc : Continuous Θ :=
    ((continuous_subtype_val.comp (r.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _).prodMk
      ((continuous_collarHeight.comp continuous_subtype_val).subtype_mk _)
  -- the retraction of a point in coordinates
  have hrep : ∀ (t : T.Tet) (p : truncatedTetrahedron (T.ideal t)) (a : Fin 4)
      (ha : 1 / 2 < (p : Fin 4 → ℝ) a) (hy : 3 / 5 ≤ collarHeight T (T.homeo (Quot.mk _ ⟨t, p⟩))),
      (Θ ⟨_, hy⟩).1.1 = T.homeo (Quot.mk _
        ⟨t, ⟨collarPoint p, (collarPoint_mem p.2 ha (p.2.2 a (hI t a))).1⟩⟩) :=
    fun t p a ha hy => hr _ t p rfl _ rfl
  have hinj : Function.Injective Θ := by
    rintro ⟨y, hy⟩ ⟨y', hy'⟩ e
    obtain ⟨⟨t, p⟩, rfl⟩ := (isQuotientMap_homeo_mk T).surjective y
    obtain ⟨⟨t', p'⟩, rfl⟩ := (isQuotientMap_homeo_mk T).surjective y'
    obtain ⟨a, ha⟩ := exists_half_lt (lt_of_lt_of_le (by norm_num) hy)
    obtain ⟨a', ha'⟩ := exists_half_lt (lt_of_lt_of_le (by norm_num) hy')
    have e1 := congrArg (fun x => x.1.1) e
    have e2 : collarHeight T _ = collarHeight T _ := congrArg (fun x => x.2.1) e
    rw [collarHeight_eq ha, collarHeight_eq ha'] at e2
    simp only [hrep t p a ha hy, hrep t' p' a' ha' hy'] at e1
    have h1 : spread ((p : Fin 4 → ℝ) a) (collarPoint p) = p :=
      spread_collarPoint p.2 ha (p.2.2 a (hI t a))
    have h2 : spread ((p : Fin 4 → ℝ) a) (collarPoint p') = p' := by
      rw [e2]
      exact spread_collarPoint p'.2 ha' (p'.2.2 a' (hI t' a'))
    exact Subtype.ext (spread_glued hI ha (p.2.2 a (hI t a))
      (Quot.eq.1 (T.homeo.injective e1))
      ⟨a, (collarPoint_mem p.2 ha (p.2.2 a (hI t a))).2⟩ (p' := p) (q' := p') h1.symm h2.symm)
  have hsurj : Function.Surjective Θ := by
    rintro ⟨⟨z, hz⟩, s, hs⟩
    obtain ⟨⟨t, q⟩, rfl⟩ := (isQuotientMap_homeo_mk T).surjective z
    obtain ⟨a, ha⟩ := (mk_mem_iUnion_cuspTorus_iff hI t q).1 (hU.symm ▸ hz)
    have hs1 : (1 : ℝ) / 2 < s := lt_of_lt_of_le (by norm_num) hs.1
    obtain ⟨hm, hsa, hcp⟩ := spread_mem hs1 hs.2 q.2 ha
    have ha' : 1 / 2 < spread s q a := by rw [hsa]; exact hs1
    have hh : collarHeight T (T.homeo (Quot.mk _ ⟨t, ⟨_, hm⟩⟩)) = s :=
      (collarHeight_eq (p := ⟨_, hm⟩) ha').trans hsa
    refine ⟨⟨_, hs.1.trans_eq hh.symm⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext hh)⟩
    rw [hrep t ⟨_, hm⟩ a ha']
    exact congrArg (fun x => T.homeo (Quot.mk _ ⟨t, x⟩)) (Subtype.ext hcp)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Θ ⟨hinj, hsurj⟩) hΘc,
    fun y => rfl⟩

variable {z : T.Tet → ℂ} {F : FittedDecoration T z} {S : CompleteStructure (InteriorSpace T)}
  {G : T.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}

/-- **A developed triangulation with one cusp has charts in the half space** in which exactly the
points of the cusp torus are boundary points. -/
theorem exists_chartedSpace (hD : IsDevelopment hI F S G) (hT : T.IsOrientedIdeal)
    [Subsingleton T.Cusp] (h₀ : T.Cusp) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 3) M,
      (𝓡∂ 3).interior M = (⋃ h, T.cuspTorus h)ᶜ := by
  classical
  set Z := ⋃ h, T.cuspTorus h
  have hU : Z = T.cuspTorus h₀ := by
    ext y
    simp only [Z, mem_iUnion]
    exact ⟨fun ⟨h, hy⟩ => Subsingleton.elim h h₀ ▸ hy, fun hy => ⟨h₀, hy⟩⟩
  -- the charts of the interior
  have hint : ∀ y ∈ Zᶜ, ∃ e : OpenPartialHomeomorph M (EuclideanHalfSpace 3),
      y ∈ e.source ∧ 0 < (e y).1 0 := by
    intro y hy
    obtain ⟨p, hp⟩ : ∃ p, S.proj p = (⟨y, hy⟩ : InteriorSpace T) :=
      S.proj_isQuotientCoveringMap.surjective _
    obtain ⟨e, hpe, he⟩ := S.proj_isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph p
    have hUp : IsEmbedding fun p : Hyperbolic.UpperHalfSpace => (p.1 : ℂ × ℝ) :=
      IsEmbedding.subtypeVal
    obtain ⟨g, hg, hgv⟩ := isOpenEmbedding_halfSpace hUp
      (W := {x : ℂ × ℝ | 0 < x.2}) (isOpen_lt continuous_const continuous_snd) (by
        ext x
        exact ⟨fun ⟨p, hpx⟩ => hpx ▸ ⟨p.2, p.2.le⟩, fun hx => ⟨⟨x, hx.1⟩, rfl⟩⟩)
    have : Nonempty Hyperbolic.UpperHalfSpace := ⟨p⟩
    have : Nonempty (InteriorSpace T) := ⟨⟨y, hy⟩⟩
    have hV : IsOpen Zᶜ := (isClosed_iUnion_cuspTorus hI).isOpen_compl
    let v : OpenPartialHomeomorph (InteriorSpace T) M :=
      hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
    let c := (v.symm.trans e.symm).trans (hg.toOpenPartialHomeomorph g)
    have hvy : v.symm y = ⟨y, hy⟩ :=
      hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv Subtype.val (x := ⟨y, hy⟩)
    have hey : e.symm ⟨y, hy⟩ = p := by
      rw [← hp, he]
      exact e.left_inv hpe
    refine ⟨c, ?_, ?_⟩
    · have hs : (⟨y, hy⟩ : InteriorSpace T) ∈ e.target := by
        rw [← hp, he]
        exact e.map_source hpe
      simp only [c, v, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        IsOpenEmbedding.toOpenPartialHomeomorph_target,
        IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ, mem_inter_iff,
        mem_preimage]
      exact ⟨⟨⟨y, hy⟩, rfl⟩, hvy.symm ▸ hs⟩
    · show 0 < (g (e.symm (v.symm y))).1 0
      rw [hvy, hey, hgv]
      exact p.2
  -- the charts at the torus
  obtain ⟨Θ, hΘ⟩ := exists_collarHomeomorph hI h₀
  obtain ⟨Λ, q, -, -, -, hq, hqs, -, -, -⟩ := hD.exists_cuspUniformisation hT h₀
  have hbd : ∀ y ∈ Z, ∃ e : OpenPartialHomeomorph M (EuclideanHalfSpace 3),
      y ∈ e.source ∧ (e y).1 0 = 0 := by
    intro y hy
    have hy1 : collarHeight T y = 2 / 3 := by
      obtain ⟨⟨t, p⟩, rfl⟩ := (isQuotientMap_homeo_mk T).surjective y
      obtain ⟨a, ha⟩ := (mk_mem_iUnion_cuspTorus_iff hI t p).1 hy
      rw [collarHeight_eq (a := a) (by rw [ha]; norm_num), ha]
    have hyK : 3 / 5 ≤ collarHeight T y := by rw [hy1]; norm_num
    obtain ⟨w, hw⟩ := hqs (Θ ⟨y, hyK⟩).1
    obtain ⟨e, hwe, he⟩ := hq.isLocalHomeomorph w
    let N : Type := e.source × {s : Icc (3 / 5 : ℝ) (2 / 3) // 3 / 5 < s.1}
    have hN : IsOpen {s : Icc (3 / 5 : ℝ) (2 / 3) | 3 / 5 < s.1} :=
      isOpen_lt continuous_const continuous_subtype_val
    let a : N → M := fun x => (Θ.symm (e.source.domRestrict e x.1, x.2.1)).1
    have hpr : IsOpenEmbedding fun x : N => Θ.symm (e.source.domRestrict e x.1, x.2.1) :=
      Θ.symm.isOpenEmbedding.comp (e.isOpenEmbedding_restrict.prodMap hN.isOpenEmbedding_subtypeVal)
    have hgt : ∀ x : N, 3 / 5 < collarHeight T (a x) := fun x => by
      rw [← hΘ, Homeomorph.apply_symm_apply]
      exact x.2.2
    have ha : IsOpenEmbedding a := by
      refine ⟨IsEmbedding.subtypeVal.comp hpr.isEmbedding, ?_⟩
      obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1 hpr.isOpen_range
      have er : range a = W ∩ {y | 3 / 5 < collarHeight T y} := by
        ext v
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨(hWe ▸ mem_range_self x : Θ.symm _ ∈ Subtype.val ⁻¹' W), hgt x⟩
        · rintro ⟨hv, hv'⟩
          have h' : (⟨v, hv'.le⟩ : {y : M // 3 / 5 ≤ collarHeight T y}) ∈ Subtype.val ⁻¹' W := hv
          rw [hWe] at h'
          obtain ⟨x, hx⟩ := h'
          exact ⟨x, congrArg Subtype.val hx⟩
      rw [er]
      exact hW.inter (isOpen_lt continuous_const continuous_collarHeight)
    let f : N → ℂ × ℝ := fun x => (x.1.1, 2 / 3 - x.2.1.1)
    have hf : IsEmbedding f :=
      IsEmbedding.subtypeVal.prodMap (((Homeomorph.subLeft (2 / 3 : ℝ)).isEmbedding.comp
        IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal)
    obtain ⟨g, hg, hgv⟩ := isOpenEmbedding_halfSpace hf
      (W := e.source ×ˢ Iio (1 / 15)) (e.open_source.prod isOpen_Iio) (by
        ext x
        constructor
        · rintro ⟨⟨w, s⟩, rfl⟩
          exact ⟨⟨w.2, by show _ - _ < (1 / 15 : ℝ); linarith [s.2]⟩,
            by show (0 : ℝ) ≤ _ - _; linarith [s.1.2.2]⟩
        · rintro ⟨⟨hx1, hx2⟩, hx3⟩
          simp only [mem_Iio, mem_ofPred_eq] at hx2 hx3
          exact ⟨(⟨x.1, hx1⟩, ⟨⟨2 / 3 - x.2, by linarith, by linarith⟩,
            by show (3 / 5 : ℝ) < _; linarith⟩), Prod.ext rfl (sub_sub_cancel _ _)⟩)
    let x₀ : N := (⟨w, hwe⟩, ⟨⟨2 / 3, by norm_num, le_rfl⟩, by norm_num⟩)
    have : Nonempty N := ⟨x₀⟩
    have hax : a x₀ = y := by
      have e1 : (e.source.domRestrict e x₀.1, x₀.2.1) = Θ ⟨y, hyK⟩ :=
        Prod.ext ((congrFun he w).symm.trans hw) (Subtype.ext ((hΘ ⟨y, hyK⟩).trans hy1).symm)
      show (Θ.symm _).1 = y
      rw [e1, Homeomorph.symm_apply_apply]
    refine ⟨(ha.toOpenPartialHomeomorph a).symm.trans (hg.toOpenPartialHomeomorph g), ?_, ?_⟩
    · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        IsOpenEmbedding.toOpenPartialHomeomorph_target,
        IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
      exact ⟨x₀, hax⟩
    · show (g ((ha.toOpenPartialHomeomorph a).symm y)).1 0 = 0
      rw [← hax, ha.toOpenPartialHomeomorph_left_inv a, hgv]
      exact sub_self (2 / 3 : ℝ)
  have hch : ∀ y : M, ∃ e : OpenPartialHomeomorph M (EuclideanHalfSpace 3),
      y ∈ e.source ∧ (0 < (e y).1 0 ↔ y ∉ Z) := fun y => by
    by_cases hy : y ∈ Z
    · obtain ⟨e, he, h⟩ := hbd y hy
      exact ⟨e, he, by simp [h, hy]⟩
    · obtain ⟨e, he, h⟩ := hint y hy
      exact ⟨e, he, iff_of_true h hy⟩
  choose c hc hc' using hch
  let cs : ChartedSpace (EuclideanHalfSpace 3) M :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hc
      chart_mem_atlas := fun y => mem_range_self y }
  refine ⟨cs, ?_⟩
  ext y
  show extChartAt (𝓡∂ 3) y y ∈ interior (range (𝓡∂ 3)) ↔ y ∉ Z
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  exact hc' y

end TuraevViro.IdealDeveloping

end
