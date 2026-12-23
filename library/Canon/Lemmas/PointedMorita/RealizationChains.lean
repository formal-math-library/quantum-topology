import Canon.Lemmas.PointedMorita.Realization
import Canon.Lemmas.FurtherNotions.GluedExcision.LiftChains
import Canon.Lemmas.FurtherNotions.GluedExcision.ConvexPreorder

/-!
# Boxes for chains of families of cells

The boxes that realize a chain of families of cells are given by finitely many real numbers with
linear inequalities between them, so they form a convex set, and all boxes can be made a little
smaller.  Hence they form a preorder with weakly contractible nerve.

## Main results

* `FactorizationHomology.CellFamily.Realization.isContractible_nerve_chainLift`
-/

universe u

open CategoryTheory SSet Simplicial Topology
open InfinityCat FurtherNotions.GluedExcision

noncomputable section

namespace FactorizationHomology.CellFamily.Realization

variable {n : ℕ} {K : Fin n → SimplexCategory} (s : ∀ d, Fin (K d).len → ℝ)
  (P : ObjectProperty (CellFamily.{u} K))

/-- The functor that forgets the boxes, for the families of cells with a property. -/
def forgetFull : (P.inverseImage (forget s)).FullSubcategory ⥤ P.FullSubcategory :=
  P.lift ((P.inverseImage (forget s)).ι ⋙ forget s) fun x => x.property

/-- The functor that forgets the boxes, with the morphisms in a large universe. -/
def liftedForget : ULiftHom.{u} (P.inverseImage (forget s)).FullSubcategory ⥤
    ULiftHom.{u} P.FullSubcategory :=
  ULiftHom.down ⋙ forgetFull s P ⋙ ULiftHom.up

instance : (liftedForget.{u} s P).Faithful :=
  ⟨fun h => ULift.ext _ _ (ObjectProperty.hom_ext _ (Subtype.ext
    (congrArg (fun f => f.down.hom) h)))⟩

variable {P} {N : ℕ} (τ : ComposableArrows (ULiftHom.{u} P.FullSubcategory) N)

/-- The family of cells at a time. -/
def familyAt (i : Fin (N + 1)) : CellFamily.{u} K :=
  (ULiftHom.objDown (τ.obj i)).obj

/-- The map from a family of cells to a later one. -/
def mapAt {i j : Fin (N + 1)} (h : i ⟶ j) : familyAt τ i ⟶ familyAt τ j :=
  (τ.map h).down.hom

/-- The start of an interval can be moved a little to the right without changing its label. -/
theorem eventually_startLabel_eq {m : ℕ} (s : Fin m → ℝ) (x : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), startLabel s (x + ε) = startLabel s x := by
  have h (i : Fin m) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), s i ≤ x + ε ↔ s i ≤ x := by
    rcases le_or_gt (s i) x with hi | hi
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact iff_of_true (by linarith) hi
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hi)] with ε hε
      exact iff_of_false (by linarith [hε.2]) hi.not_ge
  filter_upwards [Filter.eventually_all.2 h] with ε hε
  simp only [startLabel, hε]

/-- The end of an interval can be moved a little to the left without changing its label. -/
theorem eventually_stopLabel_eq {m : ℕ} (s : Fin m → ℝ) (x : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), stopLabel s (x - ε) = stopLabel s x := by
  have h (i : Fin m) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), s i < x - ε ↔ s i < x := by
    rcases lt_or_ge (s i) x with hi | hi
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hi)] with ε hε
      exact iff_of_true (by linarith [hε.2]) hi
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact iff_of_false (by linarith) hi.not_gt
  filter_upwards [Filter.eventually_all.2 h] with ε hε
  simp only [stopLabel, hε]

/-- Nested boxes for a chain of families of cells. -/
structure NestedBoxes where
  lo : ∀ i, Fin (familyAt τ i).card → Fin n → ℝ
  hi : ∀ i, Fin (familyAt τ i).card → Fin n → ℝ
  lo_lt_hi : ∀ i a d, lo i a d < hi i a d
  startLabel_eq : ∀ i a d, startLabel (s d) (lo i a d) = (familyAt τ i).lo a d
  stopLabel_eq : ∀ i a d, stopLabel (s d) (hi i a d) = (familyAt τ i).hi a d
  ends_eq : ∀ i a b d, (familyAt τ i).row a d = (familyAt τ i).row b d →
    lo i a d = lo i b d ∧ hi i a d = hi i b d
  hi_le_lo : ∀ i a b d, (familyAt τ i).row a d < (familyAt τ i).row b d → hi i a d ≤ lo i b d
  nested : ∀ ⦃i j⦄ (h : i ⟶ j) a b, (mapAt τ h).1 a = some b → ∀ d,
    lo j b d ≤ lo i a d ∧ hi i a d ≤ hi j b d

namespace NestedBoxes

variable {s τ} (z : NestedBoxes s τ)

/-- The boxes at a time. -/
def realization (i : Fin (N + 1)) : Realization.{u} s :=
  ⟨familyAt τ i, z.lo i, z.hi i, z.lo_lt_hi i, z.startLabel_eq i, z.stopLabel_eq i, z.ends_eq i,
    z.hi_le_lo i⟩

/-- The chain of realized families. -/
def chain : ComposableArrows (ULiftHom.{u} (P.inverseImage (forget s)).FullSubcategory) N where
  obj i := ULiftHom.objUp ⟨z.realization i, (ULiftHom.objDown (τ.obj i)).property⟩
  map h := ULift.up (ObjectProperty.homMk ⟨mapAt τ h, z.nested h⟩)
  map_id i := ULift.ext _ _ (ObjectProperty.hom_ext _ (Subtype.ext
    (congrArg (fun f => f.down.hom) (τ.map_id i))))
  map_comp f g := ULift.ext _ _ (ObjectProperty.hom_ext _ (Subtype.ext
    (congrArg (fun f => f.down.hom) (τ.map_comp f g))))

/-- The lift of a chain. -/
def lift : ChainLift (liftedForget s P) τ :=
  ⟨z.chain, rfl⟩

/-- Every lift of a chain consists of nested boxes. -/
theorem lift_surjective : Function.Surjective (lift (s := s) (τ := τ)) := by
  rintro ⟨c, rfl⟩
  let x i := (ULiftHom.objDown (c.obj i)).obj
  exact ⟨⟨fun i => (x i).lo, fun i => (x i).hi, fun i => (x i).lo_lt_hi,
    fun i => (x i).startLabel_eq, fun i => (x i).stopLabel_eq, fun i => (x i).ends_eq,
    fun i => (x i).hi_le_lo, fun i j h => (c.map h).down.hom.2⟩, rfl⟩

/-- The lifts are ordered by inclusion of their boxes. -/
theorem lift_le_lift_iff {z z' : NestedBoxes s τ} : z.lift ≤ z'.lift ↔
    ∀ i a d, z'.lo i a d ≤ z.lo i a d ∧ z.hi i a d ≤ z'.hi i a d := by
  constructor
  · intro h i a d
    obtain ⟨f, e, he⟩ := h i
    have hf : f.down.hom.1 = 𝟙 (familyAt τ i) := congrArg (fun g => g.down.hom) he
    exact f.down.hom.2 a a (congrFun (congrArg Subtype.val hf) a) d
  · intro h i
    refine ⟨ULift.up (ObjectProperty.homMk ⟨𝟙 (familyAt τ i), fun a b hab d => ?_⟩), rfl, rfl⟩
    obtain rfl := Option.some_injective _ hab
    exact h i a d

/-- The negatives of the starts, and the ends. -/
def coordinates : (Σ i, Fin (familyAt τ i).card × Fin n) ⊕
    (Σ i, Fin (familyAt τ i).card × Fin n) → ℝ :=
  Sum.elim (fun x => -z.lo x.1 x.2.1 x.2.2) fun x => z.hi x.1 x.2.1 x.2.2

/-- The coordinates are monotone and detect inclusions. -/
theorem coordinates_le_iff {z z' : NestedBoxes s τ} :
    z.coordinates ≤ z'.coordinates ↔ z.lift ≤ z'.lift := by
  rw [lift_le_lift_iff]
  refine ⟨fun h i a d => ⟨neg_le_neg_iff.1 (h (.inl ⟨i, a, d⟩)), h (.inr ⟨i, a, d⟩)⟩, ?_⟩
  rintro h (x | x)
  exacts [neg_le_neg (h _ _ _).1, (h _ _ _).2]

/-- Nested boxes form a convex set. -/
theorem convex_range_coordinates : Convex ℝ (Set.range (coordinates (s := s) (τ := τ))) := by
  rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ r t hr ht hrt
  have hle : ∀ {x y x' y' : ℝ}, x ≤ y → x' ≤ y' → r * x + t * x' ≤ r * y + t * y' := fun h h' =>
    add_le_add (mul_le_mul_of_nonneg_left h hr) (mul_le_mul_of_nonneg_left h' ht)
  have hlt : ∀ {x y x' y' : ℝ}, x < y → x' < y' → r * x + t * x' < r * y + t * y' := fun h h' => by
    rcases hr.eq_or_lt with rfl | hr
    · obtain rfl : t = 1 := by linarith
      linarith
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h hr)
        (mul_le_mul_of_nonneg_left h'.le ht)
  have hlabel : ∀ {m : ℕ} {f : ℝ → Fin (m + 1)}, Monotone f → ∀ {x x' : ℝ} {k}, f x = k → f x' = k →
      f (r * x + t * x') = k := fun hf x x' k h h' =>
    (Set.ordConnected_singleton.preimage_mono hf).convex h h' hr ht hrt
  refine ⟨⟨fun i a d => r * z.lo i a d + t * z'.lo i a d,
    fun i a d => r * z.hi i a d + t * z'.hi i a d,
    fun i a d => hlt (z.lo_lt_hi i a d) (z'.lo_lt_hi i a d),
    fun i a d => hlabel (startLabel_mono _) (z.startLabel_eq i a d) (z'.startLabel_eq i a d),
    fun i a d => hlabel (stopLabel_mono _) (z.stopLabel_eq i a d) (z'.stopLabel_eq i a d),
    fun i a b d h => ?_, fun i a b d h => hle (z.hi_le_lo i a b d h) (z'.hi_le_lo i a b d h),
    fun i j h a b hab d => ⟨hle (z.nested h a b hab d).1 (z'.nested h a b hab d).1,
      hle (z.nested h a b hab d).2 (z'.nested h a b hab d).2⟩⟩, ?_⟩
  · obtain ⟨h₁, h₂⟩ := z.ends_eq i a b d h
    obtain ⟨h₃, h₄⟩ := z'.ends_eq i a b d h
    rw [h₁, h₂, h₃, h₄]
    exact ⟨rfl, rfl⟩
  · ext (x | x)
    · simp only [coordinates, Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rfl

/-- All boxes can be made a little smaller. -/
theorem exists_smaller : ∃ ε > 0, z.coordinates - Function.const _ ε ∈
    Set.range (coordinates (s := s) (τ := τ)) := by
  have small : ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ := fun δ hδ => by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε h using h.2
  obtain ⟨ε, h, hε⟩ := ((Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun a =>
    Filter.eventually_all.2 fun d => (small _ (half_pos (sub_pos.2 (z.lo_lt_hi i a d)))).and
      ((eventually_startLabel_eq (s d) (z.lo i a d)).and
        (eventually_stopLabel_eq (s d) (z.hi i a d)))).and self_mem_nhdsWithin).exists
  replace hε : 0 < ε := hε
  refine ⟨ε, hε, ⟨fun i a d => z.lo i a d + ε, fun i a d => z.hi i a d - ε,
    fun i a d => by linarith [(h i a d).1],
    fun i a d => (h i a d).2.1.trans (z.startLabel_eq i a d),
    fun i a d => (h i a d).2.2.trans (z.stopLabel_eq i a d), fun i a b d hab => ?_,
    fun i a b d hab => by linarith [z.hi_le_lo i a b d hab],
    fun i j hij a b hab d => ⟨add_le_add_left (z.nested hij a b hab d).1 ε,
      sub_le_sub_right (z.nested hij a b hab d).2 ε⟩⟩, ?_⟩
  · rw [(z.ends_eq i a b d hab).1, (z.ends_eq i a b d hab).2]
    exact ⟨rfl, rfl⟩
  · ext (x | x)
    · simp only [coordinates, Sum.elim_inl, Pi.sub_apply, Function.const_apply]
      ring
    · rfl

end NestedBoxes

variable {s} in
/-- **The boxes for a chain of families of cells form a preorder with weakly contractible
nerve.** -/
theorem isContractible_nerve_chainLift (hs : ∀ d, StrictMono (s d)) :
    Nonempty (ChainLift (liftedForget s P) τ) ∧
      IsContractible (nerve (ChainLift (liftedForget s P) τ)) := by
  have hne : Nonempty (ChainLift (liftedForget s P) τ) := by
    refine nonempty_chainLift (fun b => ?_) (fun a b f => ?_) τ
    · obtain ⟨T, hT⟩ := b
      let y : Realization.{u} s := ⟨⟨0, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩,
        nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
      obtain ⟨x, rfl, -⟩ := exists_lift hs y (T := T) ⟨fun _ => none, nofun, nofun⟩
      exact ⟨ULiftHom.objUp ⟨x, hT⟩, rfl⟩
    · obtain ⟨y, hy⟩ := a
      obtain ⟨T, hT⟩ := b
      obtain ⟨x, rfl, g, hg⟩ := exists_lift hs y (T := T) f.down.hom
      exact ⟨ULiftHom.objUp ⟨x, hT⟩, rfl, ULift.up (ObjectProperty.homMk g),
        ULift.ext _ _ (ObjectProperty.hom_ext _ hg)⟩
  refine ⟨hne, ?_⟩
  choose z hz using NestedBoxes.lift_surjective (s := s) (τ := τ)
  have hrange : Set.range (fun x => (z x).coordinates) =
      Set.range (NestedBoxes.coordinates (s := s) (τ := τ)) := by
    refine subset_antisymm (fun _ ⟨x, hx⟩ => ⟨z x, hx⟩) fun _ ⟨x, hx⟩ => ⟨x.lift, ?_⟩
    rw [← hx]
    exact le_antisymm (NestedBoxes.coordinates_le_iff.2 (hz _).le)
      (NestedBoxes.coordinates_le_iff.2 (hz _).ge)
  refine isContractible_nerve_of_convex (fun x => (z x).coordinates)
    (fun x y => ?_) (hrange ▸ NestedBoxes.convex_range_coordinates)
    fun x => hrange ▸ (z x).exists_smaller
  rw [NestedBoxes.coordinates_le_iff, hz, hz]

end FactorizationHomology.CellFamily.Realization
