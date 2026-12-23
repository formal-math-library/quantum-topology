/-
Arc systems of closed one-manifolds: refinement, and existence on closed oriented one-manifolds.
-/
import Canon.Lemmas.Bordism.Genus
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.FiniteGeneration.TruncCut

/-!
# Arc systems of closed one-manifolds

An arc system (`Skein.ArcSystem`) cuts a one-manifold at finitely many feet into arcs, each given
by a chart of the line.  The cut systems of two-dimensional bordisms are built from products of
intervals with the arcs of the end circles, and at a seam the feet of the two sides have to be
put together.  This file provides the two facts about arc systems which that construction uses:
an arc system can be refined by any finite set of further feet, and every closed oriented
one-manifold has an arc system.

## Main results

* `Skein.ArcSystem.exists_refine`: an arc system with feet `Q` and a finite set `Q'` give an arc
  system with feet `Q ∪ Q'`.
* `Skein.ArcSystem.map`: the transport of an arc system along a diffeomorphism.
* `BordismB.ClosedOrientedManifold.exists_arcSystem`: every closed oriented one-manifold has an
  arc system: every component is a circle, cut at two points into two arcs.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

/-- A smooth function on the line whose derivative vanishes nowhere is a local diffeomorphism. -/
theorem Manifold.isLocalDiffeomorph_of_deriv_ne_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ t, deriv f t ≠ 0) : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f := by
  intro t
  have hb : Bijective (fderiv ℝ f t) := by
    constructor
    · intro v w hvw
      rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv, smul_eq_mul, smul_eq_mul] at hvw
      exact mul_right_cancel₀ (hd t) hvw
    · intro y
      refine ⟨y / deriv f t, ?_⟩
      rw [fderiv_eq_smul_deriv, smul_eq_mul, div_mul_cancel₀ y (hd t)]
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun s => hf.contMDiff s) ?_
  rw [mfderiv_eq_fderiv]
  exact hb

namespace Skein

/-! ### Affine reparametrisations of the line -/

/-- The increasing affine map of the line which sends `-1` to `u` and `1` to `v`. -/
def arcAffine (u v x : ℝ) : ℝ :=
  (v - u) / 2 * x + (u + v) / 2

/-- The affine map `arcAffine u v` sends `-1` to `u`. -/
@[simp]
theorem arcAffine_neg_one (u v : ℝ) : arcAffine u v (-1) = u := by
  simp only [arcAffine]
  ring

/-- The affine map `arcAffine u v` sends `1` to `v`. -/
@[simp]
theorem arcAffine_one (u v : ℝ) : arcAffine u v 1 = v := by
  simp only [arcAffine]
  ring

/-- For `u < v` the affine map `arcAffine u v` is strictly increasing. -/
theorem strictMono_arcAffine {u v : ℝ} (h : u < v) : StrictMono (arcAffine u v) := by
  intro x y hxy
  have h2 : 0 < (v - u) / 2 := by linarith
  simp only [arcAffine]
  nlinarith

/-- For `u < v` the affine map `arcAffine u v` sends the interval `(-1, 1)` onto `(u, v)`. -/
theorem image_arcAffine_Ioo {u v : ℝ} (h : u < v) : arcAffine u v '' Ioo (-1) 1 = Ioo u v := by
  have hm := strictMono_arcAffine h
  ext y
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    have h1 := hm hx1
    have h2 := hm hx2
    rw [arcAffine_neg_one] at h1
    rw [arcAffine_one] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨hy1, hy2⟩
    have hne : v - u ≠ 0 := by linarith
    refine ⟨(2 * y - (u + v)) / (v - u), ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ (by linarith)]
      linarith
    · rw [div_lt_iff₀ (by linarith)]
      linarith
    · simp only [arcAffine]
      field_simp
      ring

/-- For `u < v` the affine map `arcAffine u v` is a local diffeomorphism of the line. -/
theorem isLocalDiffeomorph_arcAffine {u v : ℝ} (h : u < v) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (arcAffine u v) := by
  have hne : v - u ≠ 0 := by linarith
  let Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    { toFun := arcAffine u v
      invFun := fun y => (2 * y - (u + v)) / (v - u)
      left_inv := fun x => by
        simp only [arcAffine]
        field_simp
        ring
      right_inv := fun y => by
        simp only [arcAffine]
        field_simp
        ring
      contMDiff_toFun := by
        change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun x : ℝ => (v - u) / 2 * x + (u + v) / 2
        exact ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
      contMDiff_invFun := by
        change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun y : ℝ => (2 * y - (u + v)) / (v - u)
        exact (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _).contMDiff }
  exact Φ.isLocalDiffeomorph

namespace ArcSystem

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
  {Q : Set N}

/-- An arc system has finitely many arcs. -/
instance instFiniteArc (A : ArcSystem N Q) : Finite A.Arc :=
  A.finiteArc

/-- An arc system with feet `Q`, read as an arc system with feet `Q'` for an equal set `Q'`. -/
def copy (A : ArcSystem N Q) {Q' : Set N} (h : Q = Q') : ArcSystem N Q' :=
  h ▸ A

/-- The **transport of an arc system along a diffeomorphism** `f`: the feet are the images of
the feet, and the charts of the arcs are composed with `f`. -/
def map {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N']
    (A : ArcSystem N Q) (f : N ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N') : ArcSystem N' (f '' Q) where
  Arc := A.Arc
  arc a := f ∘ A.arc a
  injective_arc a := f.injective.comp (A.injective_arc a)
  isLocalDiffeomorph_arc a t :=
    IsLocalDiffeomorphAt.comp (𝓡 1) N' (A.isLocalDiffeomorph_arc a t) (f.isLocalDiffeomorph _)
  disjoint_arc a b hab := by
    rw [image_comp, image_comp]
    exact (disjoint_image_iff f.injective).2 (A.disjoint_arc a b hab)
  disjoint_feet a := by
    rw [image_comp]
    exact (disjoint_image_iff f.injective).2 (A.disjoint_feet a)
  arc_neg_one_mem a := mem_image_of_mem f (A.arc_neg_one_mem a)
  arc_one_mem a := mem_image_of_mem f (A.arc_one_mem a)
  union_iUnion_arc := by
    simp_rw [image_comp]
    rw [← image_iUnion, ← image_union, A.union_iUnion_arc, image_univ]
    exact f.surjective.range_eq
  existsUnique_arc_one := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨a, ha, hau⟩ := A.existsUnique_arc_one q hq
    exact ⟨a, congrArg f ha, fun b hb => hau b (f.injective hb)⟩

/-- An arc system has finitely many feet: every foot is the second end point of an arc. -/
theorem finite_feet (A : ArcSystem N Q) : Q.Finite := by
  refine (finite_range fun a => A.arc a 1).subset fun q hq => ?_
  obtain ⟨a, ha, -⟩ := A.existsUnique_arc_one q hq
  exact ⟨a, ha⟩

/-- A point which is not a foot lies on an arc. -/
theorem exists_arc_eq (A : ArcSystem N Q) {x : N} (hx : x ∉ Q) :
    ∃ a, ∃ t ∈ Ioo (-1 : ℝ) 1, A.arc a t = x := by
  have h : x ∈ Q ∪ ⋃ a, A.arc a '' Ioo (-1) 1 := by
    rw [A.union_iUnion_arc]
    exact mem_univ x
  rcases h with h | h
  · exact absurd h hx
  · obtain ⟨a, t, ht, rfl⟩ := mem_iUnion.1 h
    exact ⟨a, t, ht, rfl⟩

/-- A chart of an arc composed with an increasing affine change of the parameter is
injective. -/
theorem injective_arc_comp_arcAffine (A : ArcSystem N Q) (a : A.Arc) {u v : ℝ} (h : u < v) :
    Injective (A.arc a ∘ arcAffine u v) :=
  (A.injective_arc a).comp (strictMono_arcAffine h).injective

/-- A chart of an arc composed with an increasing affine change of the parameter is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_arc_comp_arcAffine (A : ArcSystem N Q) (a : A.Arc) {u v : ℝ}
    (h : u < v) : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (A.arc a ∘ arcAffine u v) := fun x =>
  IsLocalDiffeomorphAt.comp (𝓡 1) N (isLocalDiffeomorph_arcAffine h x)
    (A.isLocalDiffeomorph_arc a (arcAffine u v x))

/-- The arc of a chart composed with the affine change of the parameter onto `[u, v]` is the
image of `(u, v)` under the chart. -/
theorem arc_comp_arcAffine_image (A : ArcSystem N Q) (a : A.Arc) {u v : ℝ} (h : u < v) :
    (A.arc a ∘ arcAffine u v) '' Ioo (-1) 1 = A.arc a '' Ioo u v := by
  rw [image_comp, image_arcAffine_Ioo h]

/-- **Cutting an arc system at one more point**: an arc system with feet `Q` gives an arc system
with feet `insert q Q`.  If `q` is not a foot, the arc through `q` is cut at `q` into two arcs,
with charts which are affine reparametrisations of the old chart. -/
theorem exists_insert (A : ArcSystem N Q) (q : N) : Nonempty (ArcSystem N (insert q Q)) := by
  classical
  by_cases hq : q ∈ Q
  · exact ⟨A.copy (insert_eq_of_mem hq).symm⟩
  obtain ⟨a₀, t₀, ⟨ht₀, ht₀'⟩, rfl⟩ := A.exists_arc_eq hq
  -- the lower end of the new arc with the old index `a`
  set lo : A.Arc → ℝ := fun a => if a = a₀ then t₀ else -1 with hlo
  have hlo_lt : ∀ a, lo a < 1 := by
    intro a
    simp only [hlo]
    split_ifs
    · exact ht₀'
    · norm_num
  have hlo_ge : ∀ a, -1 ≤ lo a := by
    intro a
    simp only [hlo]
    split_ifs
    · exact ht₀.le
    · exact le_rfl
  -- the new arcs inside the old ones
  have hsub : ∀ a, A.arc a '' Ioo (lo a) 1 ⊆ A.arc a '' Ioo (-1) 1 := fun a =>
    image_mono (Ioo_subset_Ioo_left (hlo_ge a))
  have hsub₀ : A.arc a₀ '' Ioo (-1) t₀ ⊆ A.arc a₀ '' Ioo (-1) 1 :=
    image_mono (Ioo_subset_Ioo_right ht₀'.le)
  -- the new arc below `t₀` is disjoint from the new arcs with an old index
  have hdisj₀ : ∀ a, Disjoint (A.arc a₀ '' Ioo (-1) t₀) (A.arc a '' Ioo (lo a) 1) := by
    intro a
    by_cases ha : a = a₀
    · subst ha
      rw [disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', hss'⟩
      have h1 : s' = s := A.injective_arc a hss'
      have h2 : lo a = t₀ := by simp [hlo]
      rw [h1, h2] at hs'
      exact lt_irrefl _ (hs'.1.trans hs.2)
    · exact ((A.disjoint_arc a₀ a (Ne.symm ha)).mono hsub₀ (hsub a))
  -- the point `q` is on no new arc
  have hq₀ : A.arc a₀ t₀ ∉ A.arc a₀ '' Ioo (-1) t₀ := by
    rintro ⟨s, hs, hss⟩
    have h1 : s = t₀ := A.injective_arc a₀ hss
    rw [h1] at hs
    exact lt_irrefl _ hs.2
  have hq₁ : ∀ a, A.arc a₀ t₀ ∉ A.arc a '' Ioo (lo a) 1 := by
    intro a
    by_cases ha : a = a₀
    · subst ha
      rintro ⟨s, hs, hss⟩
      have h1 : s = t₀ := A.injective_arc a hss
      have h2 : lo a = t₀ := by simp [hlo]
      rw [h1, h2] at hs
      exact lt_irrefl _ hs.1
    · intro h
      exact (disjoint_left.1 (A.disjoint_arc a₀ a (Ne.symm ha))) ⟨t₀, ⟨ht₀, ht₀'⟩, rfl⟩ (hsub a h)
  have hlo_arc : ∀ a, A.arc a (lo a) ∈ insert (A.arc a₀ t₀) Q := by
    intro a
    by_cases ha : a = a₀
    · subst ha
      have h2 : lo a = t₀ := by simp [hlo]
      rw [h2]
      exact mem_insert _ _
    · have h2 : lo a = -1 := by simp [hlo, ha]
      rw [h2]
      exact mem_insert_of_mem _ (A.arc_neg_one_mem a)
  refine ⟨
    { Arc := Option A.Arc
      arc := fun b => b.elim (A.arc a₀ ∘ arcAffine (-1) t₀) fun a => A.arc a ∘ arcAffine (lo a) 1
      injective_arc := ?_
      isLocalDiffeomorph_arc := ?_
      disjoint_arc := ?_
      disjoint_feet := ?_
      arc_neg_one_mem := ?_
      arc_one_mem := ?_
      union_iUnion_arc := ?_
      existsUnique_arc_one := ?_ }⟩
  · rintro (_ | a)
    · exact A.injective_arc_comp_arcAffine a₀ ht₀
    · exact A.injective_arc_comp_arcAffine a (hlo_lt a)
  · rintro (_ | a)
    · exact A.isLocalDiffeomorph_arc_comp_arcAffine a₀ ht₀
    · exact A.isLocalDiffeomorph_arc_comp_arcAffine a (hlo_lt a)
  · rintro (_ | a) (_ | b) hab
    · exact absurd rfl hab
    · simp only [Option.elim]
      rw [A.arc_comp_arcAffine_image a₀ ht₀, A.arc_comp_arcAffine_image b (hlo_lt b)]
      exact hdisj₀ b
    · simp only [Option.elim]
      rw [A.arc_comp_arcAffine_image a₀ ht₀, A.arc_comp_arcAffine_image a (hlo_lt a)]
      exact (hdisj₀ a).symm
    · simp only [Option.elim]
      rw [A.arc_comp_arcAffine_image a (hlo_lt a), A.arc_comp_arcAffine_image b (hlo_lt b)]
      have hab' : a ≠ b := fun h => hab (congrArg some h)
      exact (A.disjoint_arc a b hab').mono (hsub a) (hsub b)
  · rintro (_ | a)
    · simp only [Option.elim]
      rw [A.arc_comp_arcAffine_image a₀ ht₀, disjoint_insert_right]
      exact ⟨hq₀, (A.disjoint_feet a₀).mono_left hsub₀⟩
    · simp only [Option.elim]
      rw [A.arc_comp_arcAffine_image a (hlo_lt a), disjoint_insert_right]
      exact ⟨hq₁ a, (A.disjoint_feet a).mono_left (hsub a)⟩
  · rintro (_ | a)
    · simp only [Option.elim, comp_apply, arcAffine_neg_one]
      exact mem_insert_of_mem _ (A.arc_neg_one_mem a₀)
    · simp only [Option.elim, comp_apply, arcAffine_neg_one]
      exact hlo_arc a
  · rintro (_ | a)
    · simp only [Option.elim, comp_apply, arcAffine_one]
      exact mem_insert _ _
    · simp only [Option.elim, comp_apply, arcAffine_one]
      exact mem_insert_of_mem _ (A.arc_one_mem a)
  · rw [eq_univ_iff_forall]
    intro x
    by_cases hx : x ∈ Q
    · exact Or.inl (mem_insert_of_mem _ hx)
    obtain ⟨a, t, ht, rfl⟩ := A.exists_arc_eq hx
    by_cases ha : a = a₀
    · subst ha
      rcases lt_trichotomy t t₀ with h | h | h
      · refine Or.inr (mem_iUnion.2 ⟨none, ?_⟩)
        simp only [Option.elim]
        rw [A.arc_comp_arcAffine_image a ht₀]
        exact ⟨t, ⟨ht.1, h⟩, rfl⟩
      · rw [h]
        exact Or.inl (mem_insert _ _)
      · refine Or.inr (mem_iUnion.2 ⟨some a, ?_⟩)
        simp only [Option.elim]
        rw [A.arc_comp_arcAffine_image a (hlo_lt a)]
        have h2 : lo a = t₀ := by simp [hlo]
        exact ⟨t, ⟨by rw [h2]; exact h, ht.2⟩, rfl⟩
    · refine Or.inr (mem_iUnion.2 ⟨some a, ?_⟩)
      simp only [Option.elim]
      rw [A.arc_comp_arcAffine_image a (hlo_lt a)]
      have h2 : lo a = -1 := by simp [hlo, ha]
      exact ⟨t, ⟨by rw [h2]; exact ht.1, ht.2⟩, rfl⟩
  · intro x hx
    rcases hx with rfl | hx
    · refine ⟨none, ?_, ?_⟩
      · simp only [Option.elim, comp_apply, arcAffine_one]
      · rintro (_ | a) ha
        · rfl
        · simp only [Option.elim, comp_apply, arcAffine_one] at ha
          exact absurd (ha ▸ A.arc_one_mem a) hq
    · obtain ⟨a, ha, hau⟩ := A.existsUnique_arc_one x hx
      refine ⟨some a, ?_, ?_⟩
      · simp only [Option.elim, comp_apply, arcAffine_one]
        exact ha
      · rintro (_ | b) hb
        · simp only [Option.elim, comp_apply, arcAffine_one] at hb
          exact absurd (hb ▸ hx) hq
        · simp only [Option.elim, comp_apply, arcAffine_one] at hb
          exact congrArg some (hau b hb)

/-- **Refinement of an arc system**: an arc system with feet `Q` and a finite set `Q'` of
further points give an arc system with feet `Q ∪ Q'`: the arcs are cut at the points of `Q'`. -/
theorem exists_refine (A : ArcSystem N Q) {Q' : Set N} (hQ' : Q'.Finite) :
    Nonempty (ArcSystem N (Q ∪ Q')) := by
  induction Q', hQ' using Set.Finite.induction_on with
  | empty => exact ⟨A.copy (union_empty Q).symm⟩
  | @insert q s _ _ ih =>
    obtain ⟨B⟩ := ih
    obtain ⟨C⟩ := B.exists_insert q
    exact ⟨C.copy (union_insert ..).symm⟩

end ArcSystem

/-! ### Charts of the line around the two halves of a circle -/

open Real

/-- The increasing diffeomorphism of the line onto the interval `(α - π / 2, α + 3 π / 2)` which
sends `-1` to `α` and `1` to `α + π`. -/
def arcAngle (α t : ℝ) : ℝ :=
  α + π / 2 + 2 * arctan t

/-- The angle `arcAngle α t` at `t = -1` is `α`. -/
theorem arcAngle_neg_one (α : ℝ) : arcAngle α (-1) = α := by
  simp only [arcAngle, arctan_neg, arctan_one]
  ring

/-- The angle `arcAngle α t` at `t = 1` is `α + π`. -/
theorem arcAngle_one (α : ℝ) : arcAngle α 1 = α + π := by
  simp only [arcAngle, arctan_one]
  ring

/-- The angle `arcAngle α t` is strictly increasing in `t`. -/
theorem strictMono_arcAngle (α : ℝ) : StrictMono (arcAngle α) := by
  intro s t h
  have h1 := arctan_strictMono h
  simp only [arcAngle]
  linarith

/-- The angles `arcAngle α t` lie in an open interval of length `2 π`. -/
theorem arcAngle_mem_Ioo (α t : ℝ) : arcAngle α t ∈ Ioo (α - π / 2) (α - π / 2 + 2 * π) := by
  have h1 := neg_pi_div_two_lt_arctan t
  have h2 := arctan_lt_pi_div_two t
  constructor <;> simp only [arcAngle] <;> linarith

/-- The angle `arcAngle α t` is a smooth function of `t`. -/
theorem contDiff_arcAngle (α : ℝ) : ContDiff ℝ ∞ (arcAngle α) :=
  contDiff_const.add (contDiff_const.mul contDiff_arctan)

/-- The angles `arcAngle α t` for `t` in `(-1, 1)` are the angles between `α` and `α + π`. -/
theorem image_arcAngle_Ioo (α : ℝ) : arcAngle α '' Ioo (-1) 1 = Ioo α (α + π) := by
  apply Subset.antisymm
  · rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩
    have h3 := strictMono_arcAngle α h1
    have h4 := strictMono_arcAngle α h2
    rw [arcAngle_neg_one] at h3
    rw [arcAngle_one] at h4
    exact ⟨h3, h4⟩
  · have h := intermediate_value_Ioo (a := (-1 : ℝ)) (b := 1) (by norm_num)
      (contDiff_arcAngle α).continuous.continuousOn
    rwa [arcAngle_neg_one, arcAngle_one] at h

/-- The function `arcAngle α` is a local diffeomorphism of the line. -/
theorem isLocalDiffeomorph_arcAngle (α : ℝ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (arcAngle α) := by
  refine Manifold.isLocalDiffeomorph_of_deriv_ne_zero (contDiff_arcAngle α) fun t => ?_
  have h : HasDerivAt (arcAngle α) (0 + 2 * (1 / (1 + t ^ 2))) t :=
    (hasDerivAt_const t (α + π / 2)).add ((hasDerivAt_arctan t).const_mul 2)
  rw [h.deriv]
  have h2 : 0 < 1 + t ^ 2 := by positivity
  have h3 : 0 < 0 + 2 * (1 / (1 + t ^ 2)) := by positivity
  exact h3.ne'

/-- The chart of the line around the half of the circle between the angles `α` and `α + π`:
the point `t` goes to the point of the circle with the angle `arcAngle α t`. -/
def circleArc (α t : ℝ) : Circle :=
  Circle.exp (arcAngle α t)

/-- The chart `circleArc α` is injective. -/
theorem injective_circleArc (α : ℝ) : Injective (circleArc α) := by
  intro s t h
  have hinj : InjOn Circle.exp (Ioc (α - π / 2) (α - π / 2 + 2 * π)) :=
    Circle.exp_injOn_Ioc (by linarith)
  exact (strictMono_arcAngle α).injective
    (hinj (Ioo_subset_Ioc_self (arcAngle_mem_Ioo α s)) (Ioo_subset_Ioc_self (arcAngle_mem_Ioo α t))
      h)

/-- The chart `circleArc α` is a local diffeomorphism from the line to the circle. -/
theorem isLocalDiffeomorph_circleArc (α : ℝ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (circleArc α) := fun t =>
  IsLocalDiffeomorphAt.comp (𝓡 1) Circle (isLocalDiffeomorph_arcAngle α t)
    (Manifold.isLocalDiffeomorph_circleExp (arcAngle α t))

/-- The chart `circleArc α` sends the interval `(-1, 1)` onto the points of the circle with an
angle between `α` and `α + π`. -/
theorem image_circleArc_Ioo (α : ℝ) :
    circleArc α '' Ioo (-1) 1 = Circle.exp '' Ioo α (α + π) := by
  rw [← image_arcAngle_Ioo α, image_image]
  rfl

/-- **Arcs of a disjoint union of circles**: a one-manifold which is the disjoint union of the
images of finitely many circles under injective local diffeomorphisms has an arc system: every
circle is cut at the two points with the angles `0` and `π` into its two halves. -/
theorem ArcSystem.exists_of_circles {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] {ι : Type} [Finite ι] (φ : ι → Circle → N)
    (hφ : ∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (φ i))
    (hbij : Bijective fun p : ι × Circle => φ p.1 p.2) :
    ∃ Q : Set N, Nonempty (ArcSystem N Q) := by
  -- the angle at which the half circle with the index `b` begins
  set α : Bool → ℝ := fun b => bif b then -π else 0 with hα
  have hπ := pi_pos
  have hinj : InjOn Circle.exp (Ioc (-π) π) := Circle.exp_injOn_Ioc (by linarith)
  have hφinj : ∀ {i j : ι} {z w : Circle}, φ i z = φ j w → i = j ∧ z = w := by
    intro i j z w h
    have h2 : (i, z) = (j, w) := hbij.1 h
    exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  have hA1 : ∀ b, Ioo (α b) (α b + π) ⊆ Ioc (-π) π := by
    rintro (_ | _) x ⟨h1, h2⟩ <;> simp only [hα, cond_false, cond_true] at h1 h2 <;>
      constructor <;> linarith
  have hA2 : ∀ b, α b + π ∈ Ioc (-π) π := by
    rintro (_ | _) <;> simp only [hα, cond_false, cond_true] <;> constructor <;> linarith
  have hA3 : ∀ b, Circle.exp (α b) = Circle.exp (α (!b) + π) := by
    rintro (_ | _)
    · simp [hα]
    · refine Circle.exp_eq_exp.2 ⟨-1, ?_⟩
      simp only [hα, cond_true, cond_false, Bool.not_true]
      push_cast
      ring
  have hA4 : ∀ b b', b ≠ b' → ∀ x, x ∈ Ioo (α b) (α b + π) → x ∉ Ioo (α b') (α b' + π) := by
    rintro (_ | _) (_ | _) hbb x ⟨h1, h2⟩ ⟨h3, h4⟩ <;>
      simp only [hα, cond_false, cond_true] at h1 h2 h3 h4 <;>
      first | exact hbb rfl | linarith
  have hA5 : ∀ b b', α b' + π ∉ Ioo (α b) (α b + π) := by
    rintro (_ | _) (_ | _) ⟨h1, h2⟩ <;> simp only [hα, cond_false, cond_true] at h1 h2 <;>
      linarith
  have hA6 : ∀ b b', α b + π = α b' + π → b = b' := by
    rintro (_ | _) (_ | _) h <;> simp only [hα, cond_false, cond_true] at h <;>
      first | rfl | linarith
  have hA7 : ∀ x ∈ Ioc (-π) π, (∃ b, x = α b + π) ∨ ∃ b, x ∈ Ioo (α b) (α b + π) := by
    rintro x ⟨h1, h2⟩
    rcases lt_trichotomy x 0 with h | h | h
    · exact Or.inr ⟨true, by simp only [hα, cond_true]; constructor <;> linarith⟩
    · exact Or.inl ⟨true, by simp only [hα, cond_true]; linarith⟩
    · rcases h2.lt_or_eq with h3 | h3
      · exact Or.inr ⟨false, by simp only [hα, cond_false]; constructor <;> linarith⟩
      · exact Or.inl ⟨false, by simp only [hα, cond_false]; linarith⟩
  have himage : ∀ p : ι × Bool, (fun t => φ p.1 (circleArc (α p.2) t)) '' Ioo (-1) 1 =
      φ p.1 '' (Circle.exp '' Ioo (α p.2) (α p.2 + π)) := by
    intro p
    rw [← image_circleArc_Ioo, image_image]
  refine ⟨range fun p : ι × Bool => φ p.1 (Circle.exp (α p.2 + π)), ⟨
    { Arc := ι × Bool
      arc := fun p t => φ p.1 (circleArc (α p.2) t)
      injective_arc := ?_
      isLocalDiffeomorph_arc := ?_
      disjoint_arc := ?_
      disjoint_feet := ?_
      arc_neg_one_mem := ?_
      arc_one_mem := ?_
      union_iUnion_arc := ?_
      existsUnique_arc_one := ?_ }⟩⟩
  · intro p s t h
    exact injective_circleArc _ (hφinj h).2
  · intro p t
    exact IsLocalDiffeomorphAt.comp (𝓡 1) N (isLocalDiffeomorph_circleArc (α p.2) t)
      (hφ p.1 (circleArc (α p.2) t))
  · intro p q hpq
    rw [himage, himage, disjoint_left]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨_, ⟨t, ht, rfl⟩, h⟩
    obtain ⟨h1, h2⟩ := hφinj h
    have h3 : t = s := hinj (hA1 _ ht) (hA1 _ hs) h2
    subst h3
    by_cases hb : p.2 = q.2
    · exact hpq (Prod.ext h1.symm hb)
    · exact hA4 _ _ hb t hs ht
  · intro p
    rw [himage, disjoint_left]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨q, h⟩
    obtain ⟨-, h2⟩ := hφinj h
    have h3 : α q.2 + π = s := hinj (hA2 _) (hA1 _ hs) h2
    exact hA5 p.2 q.2 (h3 ▸ hs)
  · intro p
    refine ⟨(p.1, !p.2), ?_⟩
    change φ p.1 (Circle.exp (α (!p.2) + π)) = φ p.1 (Circle.exp (arcAngle (α p.2) (-1)))
    rw [arcAngle_neg_one, hA3]
  · intro p
    refine ⟨p, ?_⟩
    change φ p.1 (Circle.exp (α p.2 + π)) = φ p.1 (Circle.exp (arcAngle (α p.2) 1))
    rw [arcAngle_one]
  · rw [eq_univ_iff_forall]
    intro x
    obtain ⟨⟨i, z⟩, rfl⟩ := hbij.2 x
    have hz : Circle.exp (Complex.arg z) = z := Circle.exp_arg z
    rcases hA7 (Complex.arg z) (Complex.arg_mem_Ioc z) with ⟨b, hb⟩ | ⟨b, hb⟩
    · refine Or.inl ⟨(i, b), ?_⟩
      change φ i (Circle.exp (α b + π)) = φ i z
      rw [← hb, hz]
    · refine Or.inr (mem_iUnion.2 ⟨(i, b), ?_⟩)
      rw [himage]
      exact ⟨z, ⟨Complex.arg z, hb, hz⟩, rfl⟩
  · rintro _ ⟨p, rfl⟩
    refine ⟨p, ?_, ?_⟩
    · change φ p.1 (Circle.exp (arcAngle (α p.2) 1)) = φ p.1 (Circle.exp (α p.2 + π))
      rw [arcAngle_one]
    · intro q hq
      change φ q.1 (Circle.exp (arcAngle (α q.2) 1)) = φ p.1 (Circle.exp (α p.2 + π)) at hq
      rw [arcAngle_one] at hq
      obtain ⟨h1, h2⟩ := hφinj hq
      exact Prod.ext h1 (hA6 _ _ (hinj (hA2 _) (hA2 _) h2))

end Skein

namespace BordismB.ClosedOrientedManifold

/-- **Every closed oriented one-manifold has an arc system**: its components are circles, and
every circle is cut at two points into two arcs. -/
theorem exists_arcSystem (M : ClosedOrientedManifold 1) :
    ∃ Q : Set M.carrier, Nonempty (Skein.ArcSystem M.carrier Q) :=
  Skein.ArcSystem.exists_of_circles (fun c => M.param c)
    (fun c => (M.isParam_param c).isLocalDiffeomorph) M.bijective_param

end BordismB.ClosedOrientedManifold
