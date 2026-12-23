/-
Little boxes from the new coordinates of a framed flow category.
-/
import Canon.Lemmas.Burnside.CubeWeightSets
import Canon.Lemmas.Burnside.IsoOver
import Canon.Lemmas.StatementNotions.KhovanovFlow.Extend
import Canon.Lemmas.StatementNotions.KhovanovFlow.PermutohedralBoxes
import Canon.Lemmas.StatementNotions.KhovanovFlow.Pullback

/-!
# Little boxes from a framing of a flow category

The flow category of a diagram `F` on the cube is immersed by the pull-back of an immersion of the
cube flow category and by further coordinates `κ`.  At a point of a permutohedron the tubes of the
sheets of `F` are the same in the old coordinates, so they are separated by the new ones: there they
are little boxes around the points `κ`.

## Main definitions

* `StatementNotions.KhovanovFlow.boxes`: the collections of little boxes.

## Main results

* `StatementNotions.KhovanovFlow.exists_spatialRefinement`: the spatial refinement of these boxes.
-/

universe u

open CategoryTheory Bicategory Burnside

namespace StatementNotions.KhovanovFlow

variable {n N b : ℕ} {d e : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}
  {v w x : Burnside.Cube n}

/-- The morphism of the flow category given by an element of a correspondence of `F` and a point of
a permutohedron. -/
def sheetHom (f : v ⟶ w) (a : (F.map f.toLoc).carrier) (p : permutohedron (dropped v w)) :
    FlowCategory.mk v ((F.map f.toLoc).source a) ⟶
      FlowCategory.mk w ((F.map f.toLoc).target a) :=
  (⟨f, a, rfl, rfl⟩, p)

/-- Every morphism of the flow category is given by an element and a point. -/
theorem hom_induction {P : ∀ ⦃x y : FlowCategory F⦄, (x ⟶ y) → Prop}
    (h : ∀ ⦃v w : Cube n⦄ (f : v ⟶ w) (a : (F.map f.toLoc).carrier)
      (p : permutohedron (dropped v w)), P (sheetHom f a p)) {x y : FlowCategory F} (m : x ⟶ y) :
    P m := by
  have key : ∀ (v w : Cube n) (f : v ⟶ w) (a : (F.map f.toLoc).carrier)
      (p : permutohedron (dropped v w)) (x : (F.obj ⟨v⟩).carrier) (y : (F.obj ⟨w⟩).carrier)
      (hs : (F.map f.toLoc).source a = x) (ht : (F.map f.toLoc).target a = y),
      P (show FlowCategory.mk v x ⟶ FlowCategory.mk w y from (⟨f, a, hs, ht⟩, p)) := by
    rintro v w f a p _ _ rfl rfl
    exact h f a p
  exact key x.vertex y.vertex m.1.1 m.1.2.1 m.2 x.element y.element m.1.2.2.1 m.1.2.2.2

/-- The numbers of a morphism depend only on the element and on the point. -/
theorem shift_eq_shift_sheetHom (κ : Shift (FlowCategory F) (FlowCategory.level b) e)
    {x y : FlowCategory F} (m : x ⟶ y) :
    κ.shift m = κ.shift (sheetHom m.1.1 m.1.2.1 m.2) :=
  hom_induction (P := fun _ _ m => κ.shift m = κ.shift (sheetHom m.1.1 m.1.2.1 m.2))
    (fun _ _ _ _ _ => rfl) m

/-- The coordinates of the little boxes: the coordinates `rᵢ` for `i < b`, and the old and the new
coordinates of the spaces `ℝ^{dᵢ}` and `ℝ^{eᵢ}`. -/
abbrev SphereCoordinate (b : ℕ) (d e : Fin N → ℕ) : Type :=
  {i : Fin N // (i : ℕ) < b} ⊕ (Σ i : Fin N, Fin (d i)) ⊕ Σ i : Fin N, Fin (e i)

/-- The dimension of the little boxes. -/
abbrev sphereDimension (b : ℕ) (d e : Fin N → ℕ) : ℕ :=
  Fintype.card (SphereCoordinate b d e)

/-- The position of the point with the coordinate `t` in a little box: the interval of a new
coordinate between the levels `a` and `c` has the centre `κ` and the radius `ε`, in the interval
from `-R` to `R`, and the other intervals are full. -/
noncomputable def place (ε R : ℝ) (κ : (Σ i : Fin N, Fin (e i)) → ℝ) (a c : ℕ) :
    SphereCoordinate b d e → ℝ → ℝ
  | .inr (.inr l), t => if a ≤ l.1 ∧ l.1 < c then ((κ l + ε * (2 * t - 1)) / R + 1) / 2 else t
  | _, t => t

/-- The position is an affine function. -/
theorem place_eq (ε R : ℝ) (κ : (Σ i : Fin N, Fin (e i)) → ℝ) (a c : ℕ)
    (j : SphereCoordinate b d e) (t : ℝ) : place ε R κ a c j t =
      place ε R κ a c j 0 + (place ε R κ a c j 1 - place ε R κ a c j 0) * t := by
  rcases j with j | j | l
  · simp [place]
  · simp [place]
  · simp only [place]
    split_ifs
    · ring
    · ring

/-- The positions in a little box in a little box. -/
theorem place_place {ε R : ℝ} {κ κ' : (Σ i : Fin N, Fin (e i)) → ℝ} {a₀ a₁ a₂ : ℕ} (h₁ : a₀ ≤ a₁)
    (h₂ : a₁ ≤ a₂) (hκ : ∀ l, ¬ (a₁ ≤ l.1 ∧ l.1 < a₂) → κ l = 0)
    (hκ' : ∀ l, ¬ (a₀ ≤ l.1 ∧ l.1 < a₁) → κ' l = 0) (j : SphereCoordinate b d e) (t : ℝ) :
    place ε R κ a₁ a₂ j (place ε R κ' a₀ a₁ j t) = place ε R (κ + κ') a₀ a₂ j t := by
  rcases j with j | j | l
  · rfl
  · rfl
  · simp only [place, Pi.add_apply]
    by_cases h : a₁ ≤ l.1
    · have h' : ¬ (a₀ ≤ l.1 ∧ l.1 < a₁) := fun h' => absurd h'.2 (not_lt.2 h)
      rw [if_neg h', hκ' l h', add_zero]
      exact if_congr ⟨fun h' => ⟨h₁.trans h, h'.2⟩, fun h' => ⟨h, h'.2⟩⟩ rfl rfl
    · have h' : ¬ (a₁ ≤ l.1 ∧ l.1 < a₂) := fun h' => h h'.1
      rw [if_neg h', hκ l h', zero_add]
      exact if_congr ⟨fun h' => ⟨h'.1, h'.2.trans_le h₂⟩, fun h' => ⟨h'.1, not_le.1 h⟩⟩ rfl rfl

section Boxes

variable {J : FlowFraming (CubeFlowCategory n) (FlowCategory.level b) d}
  {κ : Shift (FlowCategory F) (FlowCategory.level b) e}
  (T : ((J.pullback F).extend κ).Thickening)

include T in
/-- The new coordinates of the points of the tube are smaller than the bound. -/
theorem abs_shift_add_lt {x y : FlowCategory F} (m : x ⟶ y) {l : Σ i : Fin N, Fin (e i)}
    (hl : y.level b ≤ l.1 ∧ l.1 < x.level b) {t : ℝ} (ht : |t| ≤ T.radius) :
    |κ.shift m l + t| < T.bound := by
  have h := T.tube_lt m (fun _ => t) (hl.1.trans_lt hl.2) (fun _ => ht)
    (.inr ⟨l.1, Fin.natAdd _ l.2⟩)
  rw [FlowFraming.tube_extend, join_natAdd, if_pos hl] at h
  exact h

include T in
/-- Sheets over one arrow are separated by the new coordinates. -/
theorem eq_of_shift_add_eq {f : v ⟶ w} (hvw : w.weight < v.weight)
    {a a' : (F.map f.toLoc).carrier} {p : permutohedron (dropped v w)}
    {t t' : (Σ i : Fin N, Fin (e i)) → ℝ} (ht : ∀ l, |t l| ≤ T.radius)
    (ht' : ∀ l, |t' l| ≤ T.radius)
    (h : ∀ l : Σ i : Fin N, Fin (e i), b + w.weight ≤ l.1 → l.1 < b + v.weight →
      κ.shift (sheetHom f a p) l + t l = κ.shift (sheetHom f a' p) l + t' l) : a = a' := by
  have hc : ∀ (s : (Σ i : Fin N, Fin (e i)) → ℝ), (∀ l, |s l| ≤ T.radius) →
      ∀ k, |both (0 : (Σ i : Fin N, Fin (d i)) → ℝ) s k| ≤ T.radius := fun s hs => by
    refine forall_coordinates.2 ⟨fun k => ?_, fun k => ?_⟩
    · have h' := congrFun (old_both (0 : (Σ i : Fin N, Fin (d i)) → ℝ) s) k
      rw [old] at h'
      rw [h', Pi.zero_apply, abs_zero]
      exact T.radius_pos.le
    · have h' := congrFun (new_both (0 : (Σ i : Fin N, Fin (d i)) → ℝ) s) k
      rw [new] at h'
      rw [h']
      exact hs k
  have h₁ := (T.tube_injective (sheetHom f a p) (sheetHom f a' p) (both 0 t) (both 0 t') rfl rfl
    (Nat.add_lt_add_left hvw b) (hc t ht) (hc t' ht') (by
      rw [FlowFraming.tube_extend, FlowFraming.tube_extend, old_both, old_both, new_both, new_both]
      refine congrArg (join ((J.pullback F).tube (sheetHom f a p) 0)) (funext fun l => ?_)
      change κ.shift _ l + (if b + w.weight ≤ l.1 ∧ l.1 < b + v.weight then t l else 0) =
        κ.shift _ l + if b + w.weight ≤ l.1 ∧ l.1 < b + v.weight then t' l else 0
      split_ifs with hl
      · exact h l hl.1 hl.2
      · rw [κ.shift_eq_zero (sheetHom f a p) l hl, κ.shift_eq_zero (sheetHom f a' p) l hl])).1
  have h₂ := congrArg (fun m : Σ x y : FlowCategory F, x ⟶ y =>
    (⟨m.1.vertex, m.2.1.vertex, m.2.2.1.1, m.2.2.1.2.1⟩ :
      Σ (v w : Cube n) (f : v ⟶ w), (F.map f.toLoc).carrier)) h₁
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h₂).2)).2)).2

/-- A coordinate of a little box in terms of the coordinate of the tube. -/
theorem place_mem {κ : (Σ i : Fin N, Fin (e i)) → ℝ} {ε R : ℝ} (hR : 0 < R) {a c : ℕ}
    (h : ∀ l : Σ i : Fin N, Fin (e i), a ≤ l.1 ∧ l.1 < c → ∀ t : ℝ, |t| ≤ ε → |κ l + t| < R)
    (j : SphereCoordinate b d e) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε) :
    place ε R κ a c j t ∈ Set.Icc (0 : ℝ) 1 := by
  rcases j with j | j | l
  · exact ht
  · exact ht
  · simp only [place]
    split_ifs with hl
    · have h' := abs_lt.1 (h l hl (ε * (2 * t - 1)) (by
        rw [abs_mul, abs_of_pos hε]
        exact mul_le_of_le_one_right hε.le (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)))
      have h₁ : -1 < (κ l + ε * (2 * t - 1)) / R := by
        rw [lt_div_iff₀ hR]
        linarith
      have h₂ : (κ l + ε * (2 * t - 1)) / R < 1 := by
        rw [div_lt_one hR]
        exact h'.2
      constructor <;> linarith
    · exact ht

/-- The sides of a little box have positive length. -/
theorem place_lt {κ : (Σ i : Fin N, Fin (e i)) → ℝ} {ε R : ℝ} (hR : 0 < R) (hε : 0 < ε) (a c : ℕ)
    (j : SphereCoordinate b d e) {t t' : ℝ} (ht : t < t') :
    place ε R κ a c j t < place ε R κ a c j t' := by
  rcases j with j | j | l
  · exact ht
  · exact ht
  · simp only [place]
    split_ifs with hl
    · have : κ l + ε * (2 * t - 1) < κ l + ε * (2 * t' - 1) := by
        have := mul_lt_mul_of_pos_left ht hε
        linarith
      have := div_lt_div_of_pos_right this hR
      linarith
    · exact ht

/-- The centres of two little boxes that are not separated in a coordinate. -/
theorem sub_le_of_place_le {κ κ' : (Σ i : Fin N, Fin (e i)) → ℝ} {ε R : ℝ} (hR : 0 < R) {a c : ℕ}
    {l : Σ i : Fin N, Fin (e i)} (hl : a ≤ l.1 ∧ l.1 < c)
    (h : place ε R κ a c (.inr (.inr l) : SphereCoordinate b d e) 0 ≤
      place ε R κ' a c (.inr (.inr l) : SphereCoordinate b d e) 1) :
    κ l - κ' l ≤ 2 * ε := by
  simp only [place, if_pos hl] at h
  have h' : (κ l + ε * (2 * 0 - 1)) / R ≤ (κ' l + ε * (2 * 1 - 1)) / R := by linarith
  rw [div_le_div_iff_of_pos_right hR] at h'
  linarith

/-- **The little boxes** of an arrow of the cube at a point of the permutohedron. -/
noncomputable def boxes (f : v ⟶ w) (p : permutohedron (dropped v w)) :
    BoxMap.Config (sphereDimension b d e) (F.map f.toLoc).source :=
  BoxMap.Config.ofCoord _
    (fun a j => place T.radius T.bound (κ.shift (sheetHom f a p)) (b + w.weight) (b + v.weight)
      ((Fintype.equivFin (SphereCoordinate b d e)).symm j) 0)
    (fun a j => place T.radius T.bound (κ.shift (sheetHom f a p)) (b + w.weight) (b + v.weight)
      ((Fintype.equivFin (SphereCoordinate b d e)).symm j) 1)
    (fun a j => (place_mem T.bound_pos (fun _ hl _ => abs_shift_add_lt T (sheetHom f a p) hl) _
      (Set.left_mem_Icc.2 zero_le_one) T.radius_pos).1)
    (fun a j => place_lt T.bound_pos T.radius_pos _ _ _ zero_lt_one)
    (fun a j => (place_mem T.bound_pos (fun _ hl _ => abs_shift_add_lt T (sheetHom f a p) hl) _
      (Set.right_mem_Icc.2 zero_le_one) T.radius_pos).2)
    (fun a a' haa hs => by
      by_contra hcon
      have hcon' := fun j => not_or.1 (not_exists.1 hcon j)
      refine haa ?_
      rcases lt_or_ge w.weight v.weight with hvw | hvw
      · have key : ∀ l, |κ.shift (sheetHom f a' p) l - κ.shift (sheetHom f a p) l| ≤
            2 * T.radius := fun l => by
          by_cases hl : b + w.weight ≤ l.1 ∧ l.1 < b + v.weight
          · have h := hcon' (Fintype.equivFin (SphereCoordinate b d e) (.inr (.inr l)))
            rw [Equiv.symm_apply_apply, not_lt, not_lt] at h
            have h₁ := sub_le_of_place_le T.bound_pos hl h.1
            have h₂ := sub_le_of_place_le T.bound_pos hl h.2
            exact abs_le.2 ⟨by linarith, h₁⟩
          · rw [κ.shift_eq_zero (sheetHom f a p) l hl, κ.shift_eq_zero (sheetHom f a' p) l hl,
              sub_zero, abs_zero]
            exact mul_nonneg zero_le_two T.radius_pos.le
        refine eq_of_shift_add_eq T hvw
          (t := fun l => (κ.shift (sheetHom f a' p) l - κ.shift (sheetHom f a p) l) / 2)
          (t' := fun l => -((κ.shift (sheetHom f a' p) l - κ.shift (sheetHom f a p) l) / 2))
          (fun l => ?_) (fun l => ?_) fun l _ _ => by ring
        · rw [abs_div, abs_two]
          linarith [key l]
        · rw [abs_neg, abs_div, abs_two]
          linarith [key l]
      · obtain rfl := Cube.eq_of_hom_of_weight_le f hvw
        obtain rfl : f = 𝟙 v := ULift.ext _ _ (PLift.down_injective (Subsingleton.elim _ _))
        rw [← mapId_source F v a, hs, mapId_source])

/-- The little boxes are continuous in the point of the permutohedron. -/
theorem continuous_boxes (f : v ⟶ w) : Continuous (boxes T f) := by
  have key : ∀ t : ℝ, Continuous fun (p : permutohedron (dropped v w))
      (a : (F.map f.toLoc).carrier) (j : Fin (sphereDimension b d e)) =>
      place T.radius T.bound (κ.shift (sheetHom f a p)) (b + w.weight) (b + v.weight)
        ((Fintype.equivFin (SphereCoordinate b d e)).symm j) t := fun t => by
    refine continuous_pi fun a => continuous_pi fun j => ?_
    rcases (Fintype.equivFin (SphereCoordinate b d e)).symm j with j | j | l
    · exact continuous_const
    · exact continuous_const
    · simp only [place]
      split_ifs
      · have h : Continuous fun p : permutohedron (dropped v w) => sheetHom f a p :=
          continuous_const.prodMk continuous_id
        have h' : Continuous fun p : permutohedron (dropped v w) => κ.shift (sheetHom f a p) l :=
          (continuous_apply l).comp ((κ.continuous_shift _ _).comp h)
        exact (((h'.add continuous_const).div_const _).add continuous_const).div_const _
      · exact continuous_const
  exact BoxMap.Config.continuous_iff.2 ⟨key 0, key 1⟩

/-- **The little boxes of a composite.** -/
theorem boxes_comp (f : v ⟶ w) (g : w ⟶ x) (p : permutohedron (dropped v w))
    (q : permutohedron (dropped w x)) (c : permutohedron (dropped v x))
    (hc : c.1 = glue (dropped v w) (dropped w x) p q) :
    boxes T (f ≫ g) c =
      relabel (F.mapComp f.toLoc g.toLoc) (boxComp (boxes T g q) (boxes T f p)) := by
  have key : ∀ (a : (F.map f.toLoc ≫ F.map g.toLoc).carrier),
      κ.shift (sheetHom (f ≫ g) ((F.mapComp f.toLoc g.toLoc).toEquiv a) c) =
        κ.shift (sheetHom f a.1.2 p) + κ.shift (sheetHom g a.1.1 q) := by
    rintro ⟨⟨a₂, a₁⟩, h⟩
    let m : FlowCategory.mk w ((F.map f.toLoc).target a₁) ⟶
        FlowCategory.mk x ((F.map g.toLoc).target a₂) :=
      (⟨g, a₂, h.symm, rfl⟩, q)
    have h₁ := κ.shift_comp (sheetHom f a₁ p) m
    rw [shift_eq_shift_sheetHom κ m, shift_eq_shift_sheetHom κ (sheetHom f a₁ p ≫ m)] at h₁
    rw [← h₁]
    exact congrArg (fun c => κ.shift (sheetHom (f ≫ g) _ c)) (Subtype.ext hc)
  have h₁ : ∀ (a : (F.map f.toLoc ≫ F.map g.toLoc).carrier) (j : SphereCoordinate b d e) (t : ℝ),
      place T.radius T.bound (κ.shift (sheetHom (f ≫ g) ((F.mapComp f.toLoc g.toLoc).toEquiv a) c))
        (b + x.weight) (b + v.weight) j t =
      place T.radius T.bound (κ.shift (sheetHom f a.1.2 p)) (b + w.weight) (b + v.weight) j 0 +
        (place T.radius T.bound (κ.shift (sheetHom f a.1.2 p)) (b + w.weight) (b + v.weight) j 1 -
        place T.radius T.bound (κ.shift (sheetHom f a.1.2 p)) (b + w.weight) (b + v.weight) j 0) *
        place T.radius T.bound (κ.shift (sheetHom g a.1.1 q)) (b + x.weight) (b + w.weight) j t :=
    fun a j t => by
      rw [← place_eq, place_place (Nat.add_le_add_left (Cube.weight_le_of_hom g) b)
        (Nat.add_le_add_left (Cube.weight_le_of_hom f) b) (κ.shift_eq_zero (sheetHom f a.1.2 p))
        (κ.shift_eq_zero (sheetHom g a.1.1 q)), key]
  refine config_ext_of_hom (F.mapComp f.toLoc g.toLoc) (fun a => ?_) fun a => ?_
  · rw [relabel_lower]
    exact funext fun j => h₁ a _ 0
  · rw [relabel_upper]
    exact funext fun j => h₁ a _ 1

/-- **The spatial refinement** whose little boxes come from the framing. -/
theorem exists_spatialRefinement :
    ∃ R : SpatialRefinement F (sphereDimension b d e), ∀ ⦃v w : Cube n⦄
      (p : Quiver.Path v w), NoIdentity p → 0 < p.length →
      ∀ t : ℕ → unitInterval, R.boxes p (fun j => t j) =
        boxes T (composePath p) ⟨chainPoint p t, chainPoint_mem_permutohedron p t⟩ :=
  exists_spatialRefinement_of_permutohedra (fun _ _ f => ⟨boxes T f, continuous_boxes T f⟩)
    fun _ _ _ f g _ _ a b c hc => boxes_comp T f g a b c hc

end Boxes

end StatementNotions.KhovanovFlow
