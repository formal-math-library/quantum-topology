import Canon.Other.Proofs.Lemmas.Manifold.Double.Existence
import Canon.Other.Proofs.Lemmas.Manifold.ParametrisationSign
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.Barycentric
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.OfComplex

/-!
# Signs of the tetrahedra of a gluing in an orientable manifold

A gluing whose glued space maps continuously and injectively to an orientable 3-manifold is
signed: the sign of an order of the vertices of a tetrahedron is that of the affine
parametrisation which it gives, and across a face two tetrahedra unfold to a parametrised
neighbourhood of the centre of the face. So a triangulation of an oriented manifold is signed, by
its double.

## Main results

* `Canon.TetrahedralGluing.exists_isSigned_of_injective`
* `Canon.GluedTriangulation.exists_isSigned`
-/

noncomputable section

open Set Function Topology
open Equiv (Perm)
open scoped Manifold ContDiff

namespace Canon

namespace TetrahedralGluing

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The barycentric coordinates of a point near the centre of a tetrahedron whose last three are
displaced by `v`. -/
private def weight (v : E) : Fin 4 → ℝ :=
  ![1 / 4 - (v 0 + v 1 + v 2), 1 / 4 + v 0, 1 / 4 + v 1, 1 / 4 + v 2]

private theorem sum_weight (v : E) : ∑ j, weight v j = 1 := by
  simp [weight, Fin.sum_univ_four]
  ring

private theorem continuous_weight : Continuous weight := by
  refine continuous_pi fun j => ?_
  fin_cases j <;> simp [weight] <;> fun_prop

private theorem weight_injective : Injective weight := fun v w h => PiLp.ext fun j => by
  have := congrFun h j.succ
  fin_cases j <;> simpa [weight] using this

/-- The displacements that stay in the closed truncated tetrahedron. -/
private def closedRegion : Set E := {v | ∀ j, 0 ≤ weight v j ∧ weight v j ≤ 2 / 3}

/-- The displacements that stay in the open truncated tetrahedron. -/
private def openRegion : Set E := {v | ∀ j, 0 < weight v j ∧ weight v j < 2 / 3}

private theorem openRegion_subset : openRegion ⊆ closedRegion := fun _ h j =>
  ⟨(h j).1.le, (h j).2.le⟩

private theorem isOpen_openRegion : IsOpen openRegion := by
  simp only [openRegion, ofPred_forall, ofPred_and]
  exact isOpen_iInter_of_finite fun j =>
    (isOpen_lt continuous_const ((continuous_apply j).comp continuous_weight)).inter
      (isOpen_lt ((continuous_apply j).comp continuous_weight) continuous_const)

private theorem isPreconnected_openRegion : IsPreconnected openRegion := by
  refine (convex_iff_forall_pos.2 fun v hv w hw a b ha hb hab =>
    (?_ : _ ∈ openRegion)).isPreconnected
  intro j
  have h : weight (a • v + b • w) j = a * weight v j + b * weight w j := by
    obtain rfl : b = 1 - a := by linarith
    fin_cases j <;> simp [weight] <;> ring
  rw [h]
  constructor <;> nlinarith [(hv j).1, (hv j).2, (hw j).1, (hw j).2]

private theorem zero_mem_openRegion : (0 : E) ∈ openRegion := fun j => by
  fin_cases j <;> norm_num [weight]

variable (T : TetrahedralGluing)

/-- The point of a flag at a displacement, as a point of its tetrahedron. -/
private def flagPiece (x : T.Flag) {v : E} (hv : v ∈ closedRegion) : T.TruncatedPieces :=
  ⟨⟨x.1, ⟨weight v ∘ x.2.symm, fun _ => (hv _).1,
    (x.2.symm.sum_comp (weight v)).trans (sum_weight v)⟩⟩, fun _ _ => (hv _).2⟩

open scoped Classical in
/-- The parametrisation of a tetrahedron given by an order of its vertices. -/
private def flagMap (x : T.Flag) (v : E) : T.GluedSpace :=
  Quot.mk _ (if hv : v ∈ closedRegion then T.flagPiece x hv
    else T.flagPiece x (openRegion_subset zero_mem_openRegion))

private theorem flagMap_of_mem (x : T.Flag) {v : E} (hv : v ∈ closedRegion) :
    T.flagMap x v = Quot.mk _ (T.flagPiece x hv) :=
  congrArg (Quot.mk _) (dif_pos hv)

private theorem continuousOn_flagMap (x : T.Flag) : ContinuousOn (T.flagMap x) closedRegion := by
  rw [continuousOn_iff_continuous_domRestrict]
  rw [show closedRegion.domRestrict (T.flagMap x) = fun v => Quot.mk _ (T.flagPiece x v.2) from
    funext fun v => T.flagMap_of_mem x v.2]
  refine continuous_quot_mk.comp (Continuous.subtype_mk (continuous_sigmaMk.comp
    (Continuous.subtype_mk (continuous_pi fun k => ?_) _)) _)
  exact (continuous_apply (x.2.symm k)).comp (continuous_weight.comp continuous_subtype_val)

/-- An inner point of a tetrahedron is glued to no other. -/
theorem eq_of_mk_eq_of_forall_ne_zero {p q : T.TruncatedPieces}
    (hp : ∀ v, (p.1.2 : Fin 4 → ℝ) v ≠ 0)
    (h : Quot.mk T.PointRel p = Quot.mk T.PointRel q) :
    q = p := by
  refine (show p = p ↔ q = p from ?_).1 rfl
  have key : ∀ a b, Relation.EqvGen T.PointRel a b → (a = p ↔ b = p) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      constructor
      · rintro rfl
        obtain ⟨i, h0, -⟩ := hab
        exact absurd h0 (hp i)
      · rintro rfl
        obtain ⟨i, h0, -⟩ := T.pointRel_symm hab
        exact absurd h0 (hp i)
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  exact key p q (Quot.eqvGen_exact h)

/-- A point inside a face is glued only to its image on the partner face. -/
theorem eq_or_of_mk_eq {p q : T.TruncatedPieces} {i : Fin 4}
    (hp : ∀ v, v ≠ i → (p.1.2 : Fin 4 → ℝ) v ≠ 0)
    (h : Quot.mk T.PointRel p = Quot.mk T.PointRel q) :
    q = p ∨ q.1.1 = (T.partner (p.1.1, i)).1 ∧
      ∀ v, (q.1.2 : Fin 4 → ℝ) (T.vertexMap (p.1.1, i) v) = (p.1.2 : Fin 4 → ℝ) v := by
  let Q : T.TruncatedPieces → Prop := fun a => a = p ∨ a.1.1 = (T.partner (p.1.1, i)).1 ∧
    ∀ v, (a.1.2 : Fin 4 → ℝ) (T.vertexMap (p.1.1, i) v) = (p.1.2 : Fin 4 → ℝ) v
  have hstep : ∀ a b, T.PointRel a b → Q a → Q b := by
    rintro a b ⟨k, h0, h1, h2⟩ (rfl | ⟨ha, hv⟩)
    · obtain rfl : k = i := by_contra fun hk => hp k hk h0
      exact Or.inr ⟨h1, h2⟩
    · obtain ⟨c, rfl⟩ := (T.vertexMap (p.1.1, i)).surjective k
      obtain rfl : c = i := by_contra fun hc => hp c hc ((hv c).symm.trans h0)
      have hf : (a.1.1, T.vertexMap (p.1.1, c) c) = T.partner (p.1.1, c) :=
        Prod.ext ha (T.vertexMap_opposite (p.1.1, c))
      rw [hf, T.partner_partner] at h1
      have hw : ∀ v, (b.1.2 : Fin 4 → ℝ) v = (p.1.2 : Fin 4 → ℝ) v := fun v => by
        have := h2 (T.vertexMap (p.1.1, c) v)
        rwa [hf, T.vertexMap_partner, Equiv.symm_apply_apply, hv] at this
      obtain ⟨⟨u, y⟩, hb⟩ := b
      obtain ⟨⟨u', y'⟩, hp'⟩ := p
      change u = u' at h1
      subst h1
      obtain rfl : y = y' := Subtype.ext (funext hw)
      exact Or.inl rfl
  have key : ∀ a b, Relation.EqvGen T.PointRel a b → (Q a ↔ Q b) := by
    intro a b hab
    induction hab with
    | rel a b hab => exact ⟨hstep a b hab, hstep b a (T.pointRel_symm hab)⟩
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  exact (key p q (Quot.eqvGen_exact h)).1 (Or.inl rfl)

private theorem eq_of_flagMap_eq (x : T.Flag) {v w : E} (hv : v ∈ openRegion)
    (hw : w ∈ openRegion)
    (h : T.flagMap x v = T.flagMap x w) : v = w := by
  rw [T.flagMap_of_mem x (openRegion_subset hv), T.flagMap_of_mem x (openRegion_subset hw)] at h
  have h' := T.eq_of_mk_eq_of_forall_ne_zero (fun k => ((hv _).1).ne') h
  refine (weight_injective (funext fun j => ?_)).symm
  have := congrArg (fun p : T.TruncatedPieces => (p.1.2 : Fin 4 → ℝ) (x.2 j)) h'
  change weight w (x.2.symm (x.2 j)) = weight v (x.2.symm (x.2 j)) at this
  rwa [Equiv.symm_apply_apply] at this

/-- The change of displacements under a change of order of the vertices, as a matrix. -/
private def orderMatrix (τ : Perm (Fin 4)) : Matrix (Fin 3) (Fin 3) ℤ := fun k l =>
  (if τ.symm k.succ = l.succ then 1 else 0) - if τ.symm k.succ = 0 then 1 else 0

private theorem det_orderMatrix : ∀ τ : Perm (Fin 4),
    (orderMatrix τ).det = (Perm.sign τ : ℤ) := by
  intro τ
  rw [Matrix.det_fin_three]
  revert τ
  decide +kernel

private theorem weight_orderMatrix (τ : Perm (Fin 4)) (v : E) :
    weight (Matrix.toEuclideanLin ((orderMatrix τ).map Int.cast) v) = weight v ∘ τ.symm := by
  funext j
  have hs : ∀ k : Fin 3, weight (Matrix.toEuclideanLin ((orderMatrix τ).map Int.cast) v) k.succ =
      weight v (τ.symm k.succ) := fun k => by
    have hk : weight (Matrix.toEuclideanLin ((orderMatrix τ).map Int.cast) v) k.succ =
        1 / 4 + Matrix.toEuclideanLin ((orderMatrix τ).map Int.cast) v k := by
      fin_cases k <;> rfl
    rw [hk]
    obtain h | ⟨l, h⟩ := Fin.eq_zero_or_eq_succ (τ.symm k.succ)
    · simp [weight, orderMatrix, h, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
      ring
    · fin_cases l <;>
        simp [weight, orderMatrix, h, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
  cases j using Fin.cases with
  | succ k => exact hs k
  | zero =>
    have h := (sum_weight (Matrix.toEuclideanLin ((orderMatrix τ).map Int.cast) v)).trans
      ((τ.symm.sum_comp (weight v)).trans (sum_weight v)).symm
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [hs] at h
    exact add_right_cancel h

/-- The displacement from the centre of a tetrahedron of a point near the centre of its last
face. -/
private def hinge (u : E) : E := WithLp.toLp 2 ![u 0 + 1 / 12, u 1 + 1 / 12, |u 2| - 1 / 4]

private theorem continuous_hinge : Continuous hinge := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j <;> simp <;> fun_prop

private theorem weight_hinge (u : E) :
    weight (hinge u) = ![1 / 3 - (u 0 + u 1 + |u 2|), 1 / 3 + u 0, 1 / 3 + u 1, |u 2|] := by
  funext j
  fin_cases j <;> simp [weight, hinge] <;> ring

/-- Near the centre of the face the first three coordinates are large and the last is small. -/
private theorem weight_hinge_bounds {u : E} (hu : u ∈ Metric.ball (0 : E) (1 / 16)) :
    hinge u ∈ closedRegion ∧ weight (hinge u) 3 = |u 2| ∧ |u 2| < 1 / 16 ∧
      ∀ j, j ≠ 3 → 1 / 16 < weight (hinge u) j ∧ weight (hinge u) j < 2 / 3 := by
  have hc : ∀ j, |u j| < 1 / 16 := fun j => by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le u j).trans_lt (mem_ball_zero_iff.1 hu)
  have h3 : weight (hinge u) 3 = |u 2| := by rw [weight_hinge]; rfl
  have hb : ∀ j, j ≠ 3 → 1 / 16 < weight (hinge u) j ∧ weight (hinge u) j < 2 / 3 := by
    intro j hj
    obtain ⟨h0, h0'⟩ := abs_lt.1 (hc 0)
    obtain ⟨h1, h1'⟩ := abs_lt.1 (hc 1)
    have h2 := hc 2
    have := abs_nonneg (u 2)
    fin_cases j <;> simp [weight_hinge] at hj ⊢ <;> constructor <;> linarith
  refine ⟨fun j => ?_, h3, hc 2, hb⟩
  by_cases hj : j = 3
  · subst hj
    rw [h3]
    exact ⟨abs_nonneg _, by linarith [hc 2]⟩
  · exact ⟨by linarith [(hb j hj).1], (hb j hj).2.le⟩

/-- Two flags at a face unfold to a parametrisation of a neighbourhood of the centre of the
face. -/
private def unfold (x : T.Flag) (u : E) : T.GluedSpace :=
  if 0 ≤ u 2 then T.flagMap x (hinge u) else T.flagMap (T.move 3 x) (hinge u)

private theorem continuousOn_unfold (x : T.Flag) :
    ContinuousOn (T.unfold x) (Metric.ball (0 : E) (1 / 16)) := by
  have hc : ∀ y : T.Flag, ContinuousOn (fun u => T.flagMap y (hinge u))
      (Metric.ball (0 : E) (1 / 16)) := fun y =>
    (T.continuousOn_flagMap y).comp continuous_hinge.continuousOn
      fun u hu => (weight_hinge_bounds hu).1
  refine ContinuousOn.if (fun u hu => ?_) ((hc x).mono inter_subset_left)
    ((hc _).mono inter_subset_left)
  obtain ⟨hu, hf⟩ := hu
  have h0 : (0 : ℝ) = u 2 := frontier_le_subset_eq (f := fun _ : E => (0 : ℝ))
    (g := fun z : E => z 2)
    continuous_const (by fun_prop) hf
  obtain ⟨hr, h3, -⟩ := weight_hinge_bounds hu
  rw [T.flagMap_of_mem x hr, T.flagMap_of_mem _ hr]
  refine Quot.sound ⟨x.2 3, ?_, by rw [T.move_three]; rfl, fun v => ?_⟩
  · show weight (hinge u) (x.2.symm (x.2 3)) = 0
    rw [Equiv.symm_apply_apply, h3, ← h0, abs_zero]
  · show weight (hinge u) ((T.move 3 x).2.symm (T.vertexMap (x.1, x.2 3) v)) = _
    rw [T.move_three, show (T.vertexMap (x.1, x.2 3) * x.2).symm (T.vertexMap (x.1, x.2 3) v) =
      x.2.symm v by rw [Equiv.symm_apply_eq]; simp [Perm.mul_apply]]
    rfl

private theorem injOn_unfold (x : T.Flag) :
    InjOn (T.unfold x) (Metric.ball (0 : E) (1 / 16)) := by
  -- the two opposite vertices, each with its tetrahedron
  have hne : (T.move 3 x).1 = x.1 → (T.move 3 x).2 3 ≠ x.2 3 := fun h1 h2 =>
    T.partner_ne (x.1, x.2 3) ((T.partner_move_three x).symm.trans (Prod.ext h1 h2))
  let side : E → T.Flag := fun u => if 0 ≤ u 2 then x else T.move 3 x
  have hval : ∀ u, ∀ hu : u ∈ Metric.ball (0 : E) (1 / 16),
      T.unfold x u = Quot.mk _ (T.flagPiece (side u) (weight_hinge_bounds hu).1) := fun u hu => by
    simp only [unfold, side]
    split_ifs <;> exact T.flagMap_of_mem _ (weight_hinge_bounds hu).1
  -- equal points of one tetrahedron come from one displacement
  have same : ∀ u hu u' hu', T.flagPiece (side u') (weight_hinge_bounds (u := u') hu').1 =
      T.flagPiece (side u) (weight_hinge_bounds (u := u) hu).1 → u = u' := by
    intro u hu u' hu' e
    have e1 : (side u').1 = (side u).1 := congrArg (fun p : T.TruncatedPieces => p.1.1) e
    have e2 : ∀ k, weight (hinge u') ((side u').2.symm k) =
        weight (hinge u) ((side u).2.symm k) :=
      fun k => congrArg (fun p : T.TruncatedPieces => (p.1.2 : Fin 4 → ℝ) k) e
    have ht : (side u).2 3 = (side u').2 3 := by
      by_contra hk
      have h := e2 ((side u).2 3)
      rw [Equiv.symm_apply_apply, (weight_hinge_bounds hu).2.1] at h
      have := ((weight_hinge_bounds hu').2.2.2 _ fun h' =>
        hk ((Equiv.symm_apply_eq _).1 h')).1
      linarith [(weight_hinge_bounds hu).2.2.1]
    have hs : (0 ≤ u 2) ↔ (0 ≤ u' 2) := by
      by_cases h : 0 ≤ u 2 <;> by_cases h' : 0 ≤ u' 2 <;> simp [h, h'] <;>
        simp [side, h, h'] at e1 ht
      · exact hne e1 ht.symm
      · exact hne e1.symm ht
    have hside : side u' = side u := by simp [side, hs]
    have hw : hinge u' = hinge u := weight_injective (funext fun j => by
      have := e2 ((side u).2 j)
      rwa [hside, Equiv.symm_apply_apply] at this)
    have hj := fun j => congrArg (fun z : E => z j) hw
    have h0 := hj 0
    have h1 := hj 1
    have h2 := hj 2
    simp [hinge] at h0 h1 h2
    ext j
    fin_cases j
    · simp; linarith
    · simp; linarith
    · simp only [Fin.reduceFinMk]
      by_cases h : 0 ≤ u 2
      · rw [abs_of_nonneg h, abs_of_nonneg (hs.1 h)] at h2
        exact h2.symm
      · rw [abs_of_neg (not_le.1 h), abs_of_neg (not_le.1 (mt hs.2 h))] at h2
        exact (neg_inj.1 h2).symm
  have inner : ∀ u hu, u 2 ≠ 0 → ∀ k,
      ((T.flagPiece (side u) (weight_hinge_bounds (u := u) hu).1).1.2 : Fin 4 → ℝ) k ≠ 0 := by
    intro u hu h k
    show weight (hinge u) ((side u).2.symm k) ≠ 0
    by_cases hk : (side u).2.symm k = 3
    · rw [hk, (weight_hinge_bounds hu).2.1]
      exact abs_ne_zero.2 h
    · linarith [((weight_hinge_bounds hu).2.2.2 _ hk).1]
  intro u hu u' hu' e
  rw [hval u hu, hval u' hu'] at e
  by_cases h : u 2 ≠ 0
  · exact same u hu u' hu' (T.eq_of_mk_eq_of_forall_ne_zero (inner u hu h) e)
  by_cases h' : u' 2 ≠ 0
  · exact (same u' hu' u hu (T.eq_of_mk_eq_of_forall_ne_zero (inner u' hu' h') e.symm)).symm
  rw [not_not] at h h'
  have hp : ∀ k, k ≠ (side u).2 3 →
      ((T.flagPiece (side u) (weight_hinge_bounds hu).1).1.2 : Fin 4 → ℝ) k ≠ 0 := by
    intro k hk
    show weight (hinge u) ((side u).2.symm k) ≠ 0
    linarith [((weight_hinge_bounds hu).2.2.2 _ fun h' => hk ((Equiv.symm_apply_eq _).1 h')).1]
  rcases T.eq_or_of_mk_eq hp e with e | ⟨e1, e2⟩
  · exact same u hu u' hu' e
  · refine absurd ?_ (T.partner_ne (x.1, x.2 3))
    have hsu : side u = x := if_pos h.ge
    have hsu' : side u' = x := if_pos h'.ge
    replace e1 : x.1 = (T.partner (x.1, x.2 3)).1 := by simpa [flagPiece, hsu, hsu'] using e1
    refine Prod.ext e1.symm (by_contra fun hk => ?_)
    have h2 : weight (hinge u') ((side u').2.symm
        (T.vertexMap ((side u).1, (side u).2 3) ((side u).2 3))) =
        weight (hinge u) ((side u).2.symm ((side u).2 3)) := e2 _
    rw [Equiv.symm_apply_apply, (weight_hinge_bounds hu).2.1, h, abs_zero, hsu, hsu',
      T.vertexMap_opposite (x.1, x.2 3)] at h2
    have := ((weight_hinge_bounds hu').2.2.2 _ fun h' =>
      hk ((Equiv.symm_apply_eq _).1 h')).1
    linarith

/-- A gluing whose glued space maps continuously and injectively to an orientable 3-manifold is
signed. -/
theorem exists_isSigned_of_injective {X : Type*} [TopologicalSpace X]
    (hX : IsOrientableManifold 3 X) {g : T.GluedSpace → X} (hg : Continuous g)
    (hi : Injective g) :
    ∃ σ, T.IsSigned σ := by
  classical
  obtain ⟨Pos, hcongr, hconst, haffine⟩ := exists_parametrisationSign hX
  let s : T.Flag → ℤˣ := fun x => if Pos (g ∘ T.flagMap x) 0 then 1 else -1
  have hs : ∀ x y, s x = -s y ↔
      (Pos (g ∘ T.flagMap x) 0 ↔ ¬ Pos (g ∘ T.flagMap y) 0) := by
    intro x y
    by_cases h : Pos (g ∘ T.flagMap x) 0 <;> by_cases h' : Pos (g ∘ T.flagMap y) 0 <;>
      simp [s, h, h']
  have hc : ∀ x, ContinuousOn (g ∘ T.flagMap x) openRegion := fun x =>
    hg.comp_continuousOn ((T.continuousOn_flagMap x).mono openRegion_subset)
  have hI : ∀ x, InjOn (g ∘ T.flagMap x) openRegion := fun x v hv w hw e =>
    T.eq_of_flagMap_eq x hv hw (hi e)
  -- a change of order
  have horder : ∀ t π (τ : Perm (Fin 4)), s (t, π * τ) = Perm.sign τ * s (t, π) := by
    intro t π τ
    let A : Matrix (Fin 3) (Fin 3) ℝ := (orderMatrix τ).map Int.cast
    have hdet : LinearMap.det (Matrix.toEuclideanLin A) = ((Perm.sign τ : ℤ) : ℝ) := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
      exact ((Int.castRingHom ℝ).map_det (orderMatrix τ)).symm.trans
        (congrArg Int.cast (det_orderMatrix τ))
    let L := (LinearMap.equivOfDetNeZero (Matrix.toEuclideanLin A)
      (by rw [hdet]; exact_mod_cast Units.ne_zero _)).toContinuousLinearEquiv
    have hdetL : (L : E →L[ℝ] E).det = ((Perm.sign τ : ℤ) : ℝ) := hdet
    have hw : ∀ v, weight (L v + 0) = weight v ∘ τ.symm := fun v => by
      rw [add_zero]; exact weight_orderMatrix τ v
    have h := haffine isOpen_openRegion (hc (t, π)) (hI (t, π)) L 0 0
      (show L 0 + 0 ∈ openRegion by simpa using zero_mem_openRegion)
    have he : (fun v => (g ∘ T.flagMap (t, π)) (L v + 0))
        =ᶠ[𝓝 0] g ∘ T.flagMap (t, π * τ) := by
      filter_upwards [isOpen_openRegion.mem_nhds zero_mem_openRegion] with v hv
      have hv' : L v + 0 ∈ closedRegion := fun j => by rw [hw]; exact openRegion_subset hv _
      simp only [comp_apply]
      rw [T.flagMap_of_mem _ hv', T.flagMap_of_mem _ (openRegion_subset hv)]
      refine congrArg g (congrArg (Quot.mk _) (Subtype.ext (Sigma.ext rfl (heq_of_eq
        (Subtype.ext (funext fun k => ?_))))))
      show weight (L v + 0) (π.symm k) = weight v ((π * τ).symm k)
      rw [hw]
      rfl
    rw [hcongr he, map_zero, zero_add, hdetL] at h
    rcases Int.units_eq_one_or (Perm.sign τ) with e | e <;> rw [e] at h ⊢
    · simp only [Units.val_one, Int.cast_one, zero_lt_one, true_iff] at h
      simp [s, h]
    · norm_num at h
      rw [neg_one_mul, hs]
      exact h
  -- across a face
  have hface : ∀ x, s (T.move 3 x) = -s x := by
    intro x
    set B : Set E := Metric.ball 0 (1 / 16)
    let c : E := WithLp.toLp 2 ![1 / 12, 1 / 12, -(1 / 4)]
    let F : E →ₗ[ℝ] E := Matrix.toEuclideanLin !![1, 0, 0; 0, 1, 0; 0, 0, -1]
    have hF : LinearMap.det F = -1 := by
      simp only [F]
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
      simp [Matrix.det_fin_three]
    let R := (LinearMap.equivOfDetNeZero F (by rw [hF]; norm_num)).toContinuousLinearEquiv
    have hR : (R : E →L[ℝ] E).det = -1 := hF
    have hcB : ContinuousOn (g ∘ T.unfold x) B := hg.comp_continuousOn (T.continuousOn_unfold x)
    have hiB : InjOn (g ∘ T.unfold x) B := fun u hu u' hu' e => T.injOn_unfold x hu hu' (hi e)
    let up : E := WithLp.toLp 2 ![0, 0, 1 / 32]
    let down : E := WithLp.toLp 2 ![0, 0, -(1 / 32)]
    have hmem : up ∈ B ∧ down ∈ B := by
      constructor <;> rw [mem_ball_zero_iff, EuclideanSpace.norm_eq] <;>
        simp [Fin.sum_univ_three, up, down] <;> norm_num [Real.sqrt_lt']
    have heq : Pos (g ∘ T.unfold x) up ↔ Pos (g ∘ T.unfold x) down :=
      hconst Metric.isOpen_ball (convex_ball _ _).isPreconnected hcB hiB up hmem.1 down hmem.2
    -- each half is an affine change of the parametrisation of its tetrahedron
    have half : ∀ (u : E) (y : T.Flag) (L : E ≃L[ℝ] E), u ∈ B →
        (∀ᶠ z in 𝓝 u, T.unfold x z = T.flagMap y (hinge z) ∧ hinge z = L z + c) →
        L u + c ∈ openRegion → (Pos (g ∘ T.unfold x) u ↔
          (0 < (L : E →L[ℝ] E).det ↔ Pos (g ∘ T.flagMap y) 0)) := by
      intro u y L _ hev hu
      rw [← hconst isOpen_openRegion isPreconnected_openRegion (hc y) (hI y) _ hu 0
        zero_mem_openRegion, ← haffine isOpen_openRegion (hc y) (hI y) L c u hu]
      refine hcongr (hev.mono fun z hz => ?_)
      simp [hz.1, hz.2]
    have hin : (WithLp.toLp 2 ![1 / 12, 1 / 12, -(7 / 32)] : E) ∈ openRegion := fun j => by
      fin_cases j <;> norm_num [weight, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    have h1 := half up x (ContinuousLinearEquiv.refl ℝ E) hmem.1 (by
      filter_upwards [(isOpen_lt continuous_const
        (show Continuous fun z : E => z 2 by fun_prop)).mem_nhds
          (show (0 : ℝ) < up 2 by simp [up])] with z hz
      refine ⟨if_pos hz.le, PiLp.ext fun j => ?_⟩
      fin_cases j <;> simp [hinge, c, abs_of_pos hz]
      ring) (by
      convert hin using 1
      ext j
      fin_cases j <;> simp [up, c]
      norm_num)
    have h2 := half down (T.move 3 x) R hmem.2 (by
      filter_upwards [(isOpen_lt (show Continuous fun z : E => z 2 by fun_prop)
        continuous_const).mem_nhds (show down 2 < (0 : ℝ) by simp [down])] with z hz
      refine ⟨if_neg (not_le.2 hz), PiLp.ext fun j => ?_⟩
      change _ = (F z + c) j
      fin_cases j <;> simp [hinge, c, F, abs_of_neg hz, Matrix.toLpLin_apply, Matrix.vecHead,
        Matrix.vecTail]
      ring) (by
      convert hin using 1
      ext j
      change (F down + c) j = _
      fin_cases j <;> simp [down, c, F, Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail]
      norm_num)
    rw [h1, h2, hR] at heq
    have hone : 0 < ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E).det := by
      simp [ContinuousLinearMap.det]
    simp only [hone, true_iff, show ¬ (0 : ℝ) < -1 by norm_num, false_iff] at heq
    rw [hs]
    tauto
  refine ⟨fun t => s (t, 1), fun f => ?_⟩
  obtain ⟨t, i⟩ := f
  have hπ : (Equiv.swap i 3) 3 = i := Equiv.swap_apply_right i 3
  have h := hface (t, Equiv.swap i 3)
  rw [T.move_three] at h
  dsimp only at h
  rw [hπ] at h
  rw [← one_mul (T.vertexMap (t, i) * Equiv.swap i 3), horder, map_mul] at h
  have h' := horder t 1 (Equiv.swap i 3)
  rw [one_mul] at h'
  rw [h'] at h
  show s ((T.partner (t, i)).1, 1) = -s (t, 1) * Perm.sign (T.vertexMap (t, i))
  rcases Int.units_eq_one_or (Perm.sign (T.vertexMap (t, i))) with e | e <;>
    rcases Int.units_eq_one_or (Perm.sign (Equiv.swap i 3)) with e' | e' <;>
      simp only [e, e', one_mul, mul_one, neg_mul, mul_neg, neg_neg, neg_inj] at h ⊢ <;>
        first | exact h | rw [h, neg_neg] | exact neg_eq_iff_eq_neg.1 h

end TetrahedralGluing

/-- A triangulation of an oriented manifold is signed. -/
theorem GluedTriangulation.exists_isSigned {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : ManifoldOrientation (𝓡∂ 3) M) (T : GluedTriangulation M) :
    ∃ σ, T.IsSigned σ := by
  obtain ⟨D, i, j, h⟩ := exists_isDouble M o
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.carrier
  exact T.exists_isSigned_of_injective (isOrientableManifold_of_manifoldOrientation D.orientation)
    (g := i ∘ T.homeomorph) (h.isClosedEmbedding_left.continuous.comp T.homeomorph.continuous)
    (h.isClosedEmbedding_left.injective.comp T.homeomorph.injective)

end Canon

end
