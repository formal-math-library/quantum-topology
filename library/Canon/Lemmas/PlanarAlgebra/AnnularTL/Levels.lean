/-
The maps of annular Temperley–Lieb tangles between the levels of a planar algebra are well
defined and functorial.
-/
import Canon.PlanarAlgebra.AnnularTL.SubfactorAction
import Canon.Lemmas.PlanarAlgebra.TraceBasics
import Canon.Lemmas.PlanarAlgebra.PresentationOfHom

/-!
# Annular Temperley–Lieb tangles on the levels of a planar algebra

Every level is read inside a level `P (padOffset b + b.weight)`: the tangles of the boundary `b`
are moved `padOffset b` strings to the right.  So an annular Temperley–Lieb tangle whose inner
region is unshaded is an annular tangle of the planar algebra, and one whose inner boundary is
`0⁻` acts on the networks behind a straight string as an annular tangle with a hole of size one.

## Main results

* `Presentation.levelMap_insert_congr`: the maps are well defined.
* `Presentation.annularMap_levelMap`, `Presentation.isLinearMap_annularMap`.
* `Presentation.annularMap_id`, `Presentation.annularMap_comp`.
* `Presentation.IsPlanar.annularMap_circleRemoval`: a contractible circle is the factor of a loop.
* `Presentation.annularMap_eq_of_isotopic`: isotopy does not change the maps.
-/

universe u v w

namespace PlanarAlgebraB

open AnnularTL

variable {L : ℕ → Type u}

/-- The number of straight strings on the left of a boundary inside its level: one for the empty
boundary with shaded region, none otherwise. -/
def padOffset : ShadedObj → ℕ
  | .empty true => 1
  | _ => 0

/-- The level of a boundary has the strings of the boundary and those on its left. -/
theorem padOffset_add_weight (b : ShadedObj) : padOffset b + b.weight = levelIndex b := by
  rcases b with (_ | _) | k
  · rfl
  · rfl
  · exact Nat.zero_add _

/-- The strings on the left give the boundary its shading. -/
theorem shade_padOffset (b : ShadedObj) : shade false (padOffset b) = markShade b := by
  rcases b with (_ | _) | k <;> rfl

/-- A list of slices at a boundary, moved behind the strings on its left, is valid at its
level. -/
theorem valid_map_shift_padOffset (b : ShadedObj) {w : List (Slice L)}
    (hw : Valid (markShade b) b.weight w b.weight) :
    Valid false (levelIndex b) (w.map (Slice.shift (padOffset b))) (levelIndex b) := by
  rw [← shade_padOffset b] at hw
  exact (hw.shift 0).cast (padOffset_add_weight b) (padOffset_add_weight b)

/-- A list of slices that only acts on a boundary, moved behind the strings on its left. -/
theorem valid_map_shift_padOffset' (b : ShadedObj) {a a' c : ℕ} {w : List (Slice L)}
    (hw : Valid (markShade b) a w a') (hc : c = padOffset b) :
    Valid false (c + a) (w.map (Slice.shift (padOffset b))) (c + a') := by
  subst hc
  rw [← shade_padOffset b] at hw
  exact hw.shift 0

/-- Nested caps of a plain list are nested caps. -/
theorem plainWord_plainCaps (i n : ℕ) :
    (plainWord (plainCaps i n) : List (Slice L)) =
      ((List.range n).map Slice.cap).map (Slice.shift i) := by
  simp [plainWord, plainCaps, plainSlice, Slice.shift, Slice.cap, Function.comp_def]

/-- Nested cups of a plain list are nested cups. -/
theorem plainWord_plainCups (i n : ℕ) :
    (plainWord (plainCups i n) : List (Slice L)) =
      ((List.range n).reverse.map Slice.cup).map (Slice.shift i) := by
  simp [plainWord, plainCups, plainSlice, Slice.shift, Slice.cup, Function.comp_def]

/-- The reflection of a plain list is the reflection of its list of slices. -/
theorem plainWord_plainStar [∀ k, Star (L k)] (w : List (ℕ × Bool)) :
    (plainWord (plainStar w) : List (Slice L)) = starWord (plainWord w) := by
  simp [plainWord, plainStar, starWord, plainSlice, Slice.star, Function.comp_def]

namespace AnnularTLTangle

variable {a b c : ShadedObj}

/-- Inserting into the radial tangle changes nothing. -/
theorem insert_id (X : TangleB L (markShade a) a.weight a.weight) :
    (AnnularTLTangle.id a).insert X = X := by
  obtain ⟨x, hx, rfl⟩ := X.exists_ofWord
  rw [AnnularTLTangle.insert_ofWord]
  refine TangleB.ofWord_congr ?_ _ _
  show [] ++ x.map (Slice.shift 0) ++ [] = x
  rw [List.nil_append, List.append_nil, map_shift_zero]

/-- Inserting into a glued tangle is inserting twice. -/
theorem insert_comp (S : AnnularTLTangle b c) (T : AnnularTLTangle a b)
    (X : TangleB L (markShade a) a.weight a.weight) :
    (S.comp T).insert X = S.insert (T.insert X) := by
  obtain ⟨x, hx, rfl⟩ := X.exists_ofWord
  simp only [AnnularTLTangle.insert_ofWord]
  refine TangleB.ofWord_congr ?_ _ _
  show plainWord (S.above ++ plainShift S.left T.above) ++ x.map (Slice.shift (S.left + T.left)) ++
    plainWord (plainShift S.left T.below ++ S.below) = _
  simp only [plainWord_append, plainWord_plainShift, List.map_append, map_shift_map_shift,
    List.append_assoc]

end AnnularTLTangle

namespace Presentation

section CommRing

variable {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The element presented at a boundary is the image of the list of slices at its level. -/
theorem levelMap_ofWord (Φ : Presentation K L P incl) (b : ShadedObj) (w : List (Slice L))
    (hw : Valid (markShade b) b.weight w b.weight) :
    Φ.levelMap b (MonoidAlgebra.of K _ (TangleB.ofWord w hw)) =
      Φ.toFun (levelIndex b) (MonoidAlgebra.of K _
        (TangleB.ofWord (w.map (Slice.shift (padOffset b))) (valid_map_shift_padOffset b hw))) := by
  rcases b with (_ | _) | k
  · exact congrArg (fun T => Φ.toFun 0 (MonoidAlgebra.of K _ T))
      (TangleB.ofWord_congr (map_shift_zero w).symm _ _)
  · show Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft
      (MonoidAlgebra.single (TangleB.ofWord w hw) (1 : K))) = _
    exact (congrArg (Φ.toFun 1) MonoidAlgebra.mapDomain_single).trans rfl
  · exact congrArg (fun T => Φ.toFun k (MonoidAlgebra.of K _ T))
      (TangleB.ofWord_congr (map_shift_zero w).symm _ _)

variable {a b c : ShadedObj}

/-- An annular Temperley–Lieb tangle with unshaded inner region acts as an annular tangle. -/
theorem exists_levelMap_insert_eq_act (Φ : Presentation K L P incl) (T : AnnularTLTangle a b)
    (ha : markShade a = false) :
    ∃ A : AnnularTangle L a.weight (levelIndex b),
      ∀ (x : List (Slice L)) (hx : Valid (markShade a) a.weight x a.weight),
        Φ.levelMap b (MonoidAlgebra.of K _ (T.insert (TangleB.ofWord x hx))) =
          Φ.toFun (levelIndex b) (MonoidAlgebra.of K _ (A.act (TangleB.ofWord x (ha ▸ hx)))) := by
  set p := padOffset b with hp
  have hshade : shade false (p + T.left) = false := by
    rw [shade_add, hp, shade_padOffset, T.shade_left, ha]
  have hu := valid_map_shift_padOffset' b (T.above_valid.valid (L := L) (markShade b)) hp
  have hv := valid_map_shift_padOffset' b (T.below_valid.valid (L := L) (markShade b)) hp
  rw [padOffset_add_weight] at hu hv
  have hh : Valid false (levelIndex b)
      (((plainWord (L := L) T.above).map (Slice.shift p)).map Slice.unholed ++
        (p + T.left, Sum.inr ⟨a.weight, none⟩) ::
          ((plainWord T.below).map (Slice.shift p)).map Slice.unholed) (levelIndex b) ∧
      holes (((plainWord (L := L) T.above).map (Slice.shift p)).map Slice.unholed ++
        (p + T.left, Sum.inr ⟨a.weight, none⟩) ::
          ((plainWord T.below).map (Slice.shift p)).map Slice.unholed) = [a.weight] := by
    constructor
    · refine hu.map_unholed.append ⟨⟨?_, hshade⟩, ?_⟩
      · show p + T.left + a.weight ≤ p + (T.left + a.weight + T.right)
        omega
      · refine (hv.map_unholed).cast ?_ rfl
        show _ = p + (T.left + a.weight + T.right) - a.weight + a.weight
        omega
    · rw [holes_append, holes_cons, holes_map_unholed, holes_map_unholed]
      rfl
  refine ⟨AnnularTangle.ofWord _ hh, fun x hx => ?_⟩
  rw [AnnularTLTangle.insert_ofWord, levelMap_ofWord, AnnularTangle.act_ofWord]
  refine congrArg (fun T => Φ.toFun (levelIndex b) (MonoidAlgebra.of K _ T))
    (TangleB.ofWord_congr ?_ _ _)
  rw [fill_append, fill_cons, fill_map_unholed, fill_map_unholed, List.map_append, List.map_append,
    map_shift_map_shift, List.append_assoc]
  rfl

/-- An annular Temperley–Lieb tangle with shaded empty inner boundary acts on the networks behind
a straight string as an annular tangle whose hole takes in the string on the left of the hole. -/
theorem exists_levelMap_insert_eq_act_shaded (Φ : Presentation K L P incl)
    (T : AnnularTLTangle (.empty true) b) :
    ∃ A : AnnularTangle L 1 (levelIndex b), ∀ X : TangleB L true 0 0,
      Φ.levelMap b (MonoidAlgebra.of K _ (T.insert X)) =
        Φ.toFun (levelIndex b) (MonoidAlgebra.of K _ (A.act X.addStrandLeft)) := by
  set p := padOffset b with hp
  have hshade : shade false (p + T.left) = true := by
    rw [shade_add, hp, shade_padOffset, T.shade_left]
    rfl
  obtain ⟨q, hq⟩ : ∃ q, p + T.left = q + 1 := by
    cases h : p + T.left with
    | zero => rw [h] at hshade; simp [shade] at hshade
    | succ q => exact ⟨q, rfl⟩
  have hq' : shade false q = false := by
    rw [hq] at hshade
    simpa [shade] using hshade
  have hu := valid_map_shift_padOffset' b (T.above_valid.valid (L := L) (markShade b)) hp
  have hv := valid_map_shift_padOffset' b (T.below_valid.valid (L := L) (markShade b)) hp
  rw [padOffset_add_weight] at hu hv
  have hh : Valid false (levelIndex b)
      (((plainWord (L := L) T.above).map (Slice.shift p)).map Slice.unholed ++
        (q, Sum.inr ⟨1, none⟩) ::
          ((plainWord T.below).map (Slice.shift p)).map Slice.unholed) (levelIndex b) ∧
      holes (((plainWord (L := L) T.above).map (Slice.shift p)).map Slice.unholed ++
        (q, Sum.inr ⟨1, none⟩) ::
          ((plainWord T.below).map (Slice.shift p)).map Slice.unholed) = [1] := by
    constructor
    · refine hu.map_unholed.append ⟨⟨?_, hq'⟩, ?_⟩
      · show q + 1 ≤ p + (T.left + 0 + T.right)
        omega
      · refine (hv.map_unholed).cast ?_ rfl
        show p + (T.left + 0 + T.right) = p + (T.left + 0 + T.right) - 1 + 1
        omega
    · rw [holes_append, holes_cons, holes_map_unholed, holes_map_unholed]
      rfl
  refine ⟨AnnularTangle.ofWord _ hh, fun X => ?_⟩
  obtain ⟨x, hx, rfl⟩ := X.exists_ofWord
  refine (levelMap_ofWord Φ b _ _).trans ?_
  refine (congrArg (fun T => Φ.toFun (levelIndex b) (MonoidAlgebra.of K _ T)) ?_).trans
    (congrArg (fun T => Φ.toFun (levelIndex b) (MonoidAlgebra.of K _ T))
      (AnnularTangle.act_ofWord _ hh (x.map (Slice.shift 1)) (hx.shift_left 1)).symm)
  refine TangleB.ofWord_congr ?_ _ _
  rw [fill_append, fill_cons, fill_map_unholed, fill_map_unholed, List.map_append, List.map_append,
    map_shift_map_shift, List.append_assoc, hq]
  show _ = _ ++ ((x.map (Slice.shift 1)).map (Slice.shift q) ++ _)
  rw [map_shift_map_shift]

/-- An annular Temperley–Lieb tangle with unshaded inner region takes combinations that present
zero to combinations that present zero. -/
theorem levelMap_insert_eq_zero_of_toFun (Φ : Presentation K L P incl) (T : AnnularTLTangle a b)
    (ha : markShade a = false)
    (y : MonoidAlgebra K (TangleB L (markShade a) a.weight a.weight))
    (h : Φ.toFun a.weight (ha ▸ y) = 0) :
    Φ.levelMap b (MonoidAlgebra.mapDomain T.insert y) = 0 := by
  obtain ⟨A, hA⟩ := exists_levelMap_insert_eq_act Φ T ha
  have key : ∀ (s : Bool) (hs : s = false)
      (f : TangleB L s a.weight a.weight → TangleB L (markShade b) b.weight b.weight),
      (∀ (x : List (Slice L)) (hx : Valid s a.weight x a.weight),
        Φ.levelMap b (MonoidAlgebra.of K _ (f (TangleB.ofWord x hx))) =
          Φ.toFun (levelIndex b) (MonoidAlgebra.of K _ (A.act (TangleB.ofWord x (hs ▸ hx))))) →
      ∀ z : MonoidAlgebra K (TangleB L s a.weight a.weight), Φ.toFun a.weight (hs ▸ z) = 0 →
        Φ.levelMap b (MonoidAlgebra.mapDomain f z) = 0 := by
    intro s hs f hf z hz
    subst hs
    have e : Φ.levelMap b (MonoidAlgebra.mapDomain f z) =
        Φ.toFun (levelIndex b) (MonoidAlgebra.mapDomain A.act z) := by
      clear hz
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp only [MonoidAlgebra.mapDomain_zero, map_zero]
      | add f g hf hg => simp only [MonoidAlgebra.mapDomain_add, map_add, hf, hg]
      | single X d =>
        obtain ⟨x, hx, rfl⟩ := X.exists_ofWord
        have e' : ∀ {G : Type u} [MulOneClass G] (g : G),
            MonoidAlgebra.single g d = d • MonoidAlgebra.of K G g := fun g => by
          rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single]
        have h1 : MonoidAlgebra.single (f (TangleB.ofWord x hx)) d =
            d • MonoidAlgebra.single (f (TangleB.ofWord x hx)) (1 : K) := by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [h1, e' (A.act (TangleB.ofWord x hx)), map_smul, map_smul]
        exact congrArg (d • ·) (hf x hx)
    rw [e]
    exact Φ.annular _ _ A z hz
  exact key _ ha T.insert hA y h

/-- The maps of annular Temperley–Lieb tangles do not depend on the presenting combination. -/
theorem levelMap_insert_congr (Φ : Presentation K L P incl) (T : AnnularTLTangle a b)
    {y y' : MonoidAlgebra K (TangleB L (markShade a) a.weight a.weight)}
    (h : Φ.levelMap a y = Φ.levelMap a y') :
    Φ.levelMap b (MonoidAlgebra.mapDomain T.insert y) =
      Φ.levelMap b (MonoidAlgebra.mapDomain T.insert y') := by
  suffices H : ∀ z, Φ.levelMap a z = 0 → Φ.levelMap b (MonoidAlgebra.mapDomain T.insert z) = 0 by
    have h' : Φ.levelMap b (MonoidAlgebra.mapDomainLinearMap K K T.insert (y - y')) = 0 :=
      H (y - y') (by rw [map_sub, h, sub_self])
    rw [map_sub, map_sub, sub_eq_zero] at h'
    exact h'
  intro z hz
  rcases a with (_ | _) | k
  · exact levelMap_insert_eq_zero_of_toFun Φ T rfl z hz
  · obtain ⟨A, hA⟩ := exists_levelMap_insert_eq_act_shaded Φ T
    have e : ∀ (f : TangleB L true 0 0 → TangleB L (markShade b) b.weight b.weight),
        (∀ X, Φ.levelMap b (MonoidAlgebra.of K _ (f X)) =
          Φ.toFun (levelIndex b) (MonoidAlgebra.of K _ (A.act X.addStrandLeft))) →
        ∀ z : MonoidAlgebra K (TangleB L true 0 0),
          Φ.levelMap b (MonoidAlgebra.mapDomain f z) = Φ.toFun (levelIndex b)
            (MonoidAlgebra.mapDomain A.act (MonoidAlgebra.mapDomain TangleB.addStrandLeft z)) := by
      intro f hf z
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp only [MonoidAlgebra.mapDomain_zero, map_zero]
      | add g g' hg hg' => simp only [MonoidAlgebra.mapDomain_add, map_add, hg, hg']
      | single X d =>
        rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single,
          MonoidAlgebra.mapDomain_single,
          show MonoidAlgebra.single (f X) d = d • MonoidAlgebra.of K _ (f X) by
            rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
          show MonoidAlgebra.single (A.act X.addStrandLeft) d =
            d • MonoidAlgebra.of K _ (A.act X.addStrandLeft) by
            rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
          map_smul, map_smul, hf X]
    refine (e T.insert hA z).trans ?_
    exact Φ.annular _ _ A _ hz
  · exact levelMap_insert_eq_zero_of_toFun Φ T rfl z hz

/-- The map of an annular Temperley–Lieb tangle is computed from any presenting combination. -/
theorem annularMap_levelMap (Φ : Presentation K L P incl) (T : AnnularTLTangle a b)
    (y : MonoidAlgebra K (TangleB L (markShade a) a.weight a.weight)) :
    Φ.annularMap T ⟨Φ.levelMap a y, Φ.levelMap_mem a y⟩ =
      ⟨Φ.levelMap b (MonoidAlgebra.mapDomain T.insert y), Φ.levelMap_mem b _⟩ :=
  Subtype.ext (levelMap_insert_congr Φ T (Φ.levelMap_levelLift _))

/-- Every element of a level is presented by a combination. -/
theorem exists_levelMap_eq (Φ : Presentation K L P incl) (x : Φ.levelSpace a) :
    ∃ y, x = ⟨Φ.levelMap a y, Φ.levelMap_mem a y⟩ :=
  ⟨Φ.levelLift x, Subtype.ext (Φ.levelMap_levelLift x).symm⟩

/-- The maps of annular Temperley–Lieb tangles are linear. -/
theorem isLinearMap_annularMap (Φ : Presentation K L P incl) (T : AnnularTLTangle a b) :
    IsLinearMap K (Φ.annularMap T) := by
  constructor
  · intro x y
    obtain ⟨f, rfl⟩ := Φ.exists_levelMap_eq x
    obtain ⟨g, rfl⟩ := Φ.exists_levelMap_eq y
    have e : (⟨Φ.levelMap a f, Φ.levelMap_mem a f⟩ + ⟨Φ.levelMap a g, Φ.levelMap_mem a g⟩ :
        Φ.levelSpace a) = ⟨Φ.levelMap a (f + g), Φ.levelMap_mem a _⟩ :=
      Subtype.ext (map_add _ _ _).symm
    rw [e, Φ.annularMap_levelMap, Φ.annularMap_levelMap,
      Φ.annularMap_levelMap]
    refine Subtype.ext ?_
    show Φ.levelMap b (MonoidAlgebra.mapDomain T.insert (f + g)) = _
    rw [MonoidAlgebra.mapDomain_add, map_add]
    rfl
  · intro d x
    obtain ⟨f, rfl⟩ := Φ.exists_levelMap_eq x
    have e : (d • ⟨Φ.levelMap a f, Φ.levelMap_mem a f⟩ : Φ.levelSpace a) =
        ⟨Φ.levelMap a (d • f), Φ.levelMap_mem a _⟩ := Subtype.ext (map_smul _ _ _).symm
    rw [e, Φ.annularMap_levelMap, Φ.annularMap_levelMap]
    refine Subtype.ext ?_
    show Φ.levelMap b (MonoidAlgebra.mapDomain T.insert (d • f)) = _
    rw [MonoidAlgebra.mapDomain_smul, map_smul]
    rfl

/-- The radial tangles act as identities. -/
theorem annularMap_id (Φ : Presentation K L P incl) (x : Φ.levelSpace a) :
    Φ.annularMap (AnnularTLTangle.id a) x = x := by
  obtain ⟨f, rfl⟩ := Φ.exists_levelMap_eq x
  rw [Φ.annularMap_levelMap]
  refine Subtype.ext (congrArg (Φ.levelMap a) ?_)
  rw [show ((AnnularTLTangle.id a).insert : TangleB L _ _ _ → _) = id from
    funext AnnularTLTangle.insert_id]
  ext
  simp

/-- Gluing acts as composition. -/
theorem annularMap_comp (Φ : Presentation K L P incl) (S : AnnularTLTangle b c)
    (T : AnnularTLTangle a b) (x : Φ.levelSpace a) :
    Φ.annularMap (S.comp T) x = Φ.annularMap S (Φ.annularMap T x) := by
  obtain ⟨f, rfl⟩ := Φ.exists_levelMap_eq x
  rw [Φ.annularMap_levelMap, Φ.annularMap_levelMap,
    Φ.annularMap_levelMap]
  refine Subtype.ext (congrArg (Φ.levelMap c) ?_)
  rw [show ((S.comp T).insert : TangleB L _ _ _ → _) = S.insert ∘ T.insert from
    funext (AnnularTLTangle.insert_comp S T)]
  ext
  simp [Finsupp.mapDomain_comp]

end CommRing

end Presentation

/-! ### Isotopy of annular Temperley–Lieb tangles -/

/-- A slice without labels, seen over the labels `L`: a hole stays a hole. -/
def relabelHole : Slice (Holed fun _ => Empty) → Slice (Holed L)
  | (i, Sum.inl c) => (i, Sum.inl c)
  | (i, Sum.inr ⟨k, none⟩) => (i, Sum.inr ⟨k, none⟩)
  | (_, Sum.inr ⟨_, some x⟩) => x.elim

/-- Seeing slices over other labels keeps their position and numbers of end points. -/
theorem relabelHole_data (g : Slice (Holed fun _ => Empty)) :
    (relabelHole g : Slice (Holed L)).pos = g.pos ∧
      (relabelHole g : Slice (Holed L)).top = g.top ∧
        (relabelHole g : Slice (Holed L)).bot = g.bot := by
  rcases g with ⟨i, (_ | _) | ⟨k, _ | x⟩⟩
  all_goals first | exact x.elim | exact ⟨rfl, rfl, rfl⟩

/-- An isotopy move of slices without labels is one over the labels `L`. -/
theorem Step.map_relabelHole {w w' : List (Slice (Holed fun _ => Empty))}
    (h : Step (fun x => x.2.isSome) w w') :
    Step (fun x => x.2.isSome) (w.map (relabelHole (L := L))) (w'.map relabelHole) := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  refine ⟨u.map relabelHole, v.map relabelHole, l.map relabelHole, l'.map relabelHole,
    by simp, by simp, ?_⟩
  rcases h with ⟨⟨i, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ | ⟨i, k, x, hx, -⟩
  · exact Or.inl ⟨⟨i, Or.inl rfl⟩, rfl⟩
  · exact Or.inl ⟨⟨i, Or.inr rfl⟩, rfl⟩
  · obtain ⟨hp, ht, hb⟩ := relabelHole_data (L := L) g
    refine Or.inr (Or.inl ⟨relabelHole g, (relabelHole (L := L) (0, t)).2, d, ?_, ?_⟩)
    · rw [hp, hb]
      rcases t with c | ⟨k, _ | x⟩
      all_goals first | exact x.elim | rfl
    · rw [hp, ht]
      rcases t with c | ⟨k, _ | x⟩
      all_goals first | exact x.elim | rfl
  · cases x with
    | none => cases hx
    | some x => exact x.elim

/-- Filling the hole with slices of any left shading is compatible with a height exchange in which
at most one of the two slices is the hole. -/
theorem IsotopicB.fill_exchange_of_valid {t : List (Slice L)} {j : ℕ} {s' : Bool}
    (ht : Valid s' j t j) {l l' : List (Slice (Holed L))} (h : Exchange l l')
    (hj : ∀ n ∈ holes l, n = j) (hone : (holes l).length ≤ 1) {s : Bool} {a b : ℕ}
    (u v : List (Slice L)) (hw : Valid s a (u ++ fill t l ++ v) b) :
    IsotopicB s a b (u ++ fill t l ++ v) (u ++ fill t l' ++ v) := by
  obtain ⟨g, κ, d, rfl, rfl⟩ := h
  simp only [fill_pair] at hw ⊢
  rcases g with ⟨p, (_ | _) | ⟨n, _ | x⟩⟩ <;> rcases κ with c | ⟨m, _ | y⟩
  all_goals first
    | exact IsotopicB.of_exchange ⟨(p, _), _, d, rfl, rfl⟩ hw
    | (obtain rfl : m = j := hj m (by simp [holes, Slice.hole])
       exact IsotopicB.block_down t (p, _) d u v hw)
    | (obtain rfl : n = j := hj n (by simp [holes, Slice.hole])
       exact IsotopicB.block_up t p d _ ht u v hw)
    | simp [holes, Slice.hole] at hone

namespace AnnularTLTangle

variable {a b : ShadedObj}

/-- The slices of a tangle over the labels `L`. -/
theorem map_relabelHole_word (T : AnnularTLTangle a b) :
    T.word.map (relabelHole (L := L)) = (plainWord T.above).map Slice.unholed ++
      (T.left, Sum.inr ⟨a.weight, none⟩) :: (plainWord T.below).map Slice.unholed := by
  simp [word, plainWord, plainSlice, relabelHole, Slice.unholed, Function.comp_def]

/-- Filling the slices of a tangle gives the slices of the inserted tangle. -/
theorem fill_map_relabelHole_word (T : AnnularTLTangle a b) (x : List (Slice L)) :
    fill x (T.word.map (relabelHole (L := L))) =
      plainWord T.above ++ x.map (Slice.shift T.left) ++ plainWord T.below := by
  rw [map_relabelHole_word, fill_append, fill_cons, fill_map_unholed, fill_map_unholed,
    List.append_assoc]
  rfl

/-- Tangles that differ by an isotopy move insert every tangle alike. -/
theorem insert_eq_of_step (T T' : AnnularTLTangle a b)
    (h : Step (fun x => x.2.isSome) T.word T'.word)
    (X : TangleB L (markShade a) a.weight a.weight) : T.insert X = T'.insert X := by
  obtain ⟨x, hx, rfl⟩ := X.exists_ofWord
  have hh : ∀ S : AnnularTLTangle a b,
      holes (S.word.map (relabelHole (L := L))) = [a.weight] := by
    intro S
    rw [map_relabelHole_word, holes_append, holes_cons, holes_map_unholed, holes_map_unholed]
    rfl
  have key : ∀ w w' : List (Slice (Holed L)), holes w = [a.weight] →
      Step (fun x => x.2.isSome) w w' →
      Valid (markShade b) b.weight (fill x w) b.weight →
      Valid (markShade b) b.weight (fill x w') b.weight →
        IsotopicB (markShade b) b.weight b.weight (fill x w) (fill x w') := by
    intro w w' hj hst hv hv'
    obtain ⟨u, v, l, l', rfl, rfl, hst⟩ := hst
    simp only [fill_append] at hv hv' ⊢
    rcases hst with ⟨⟨i, rfl | rfl⟩, rfl⟩ | hex | ⟨i, n, y, hp, rfl, rfl | rfl⟩
    · exact Relation.EqvGen.rel _ _ ⟨hv, hv', fill x u, fill x v, _, _, rfl, rfl,
        Or.inl ⟨⟨i, Or.inl rfl⟩, rfl⟩⟩
    · exact Relation.EqvGen.rel _ _ ⟨hv, hv', fill x u, fill x v, _, _, rfl, rfl,
        Or.inl ⟨⟨i, Or.inr rfl⟩, rfl⟩⟩
    · have hl : holes l <+: holes l ++ holes v := List.prefix_append _ _
      have hsub : (holes l ++ holes v) <:+ [a.weight] := by
        rw [← hj, holes_append, holes_append, List.append_assoc]
        exact List.suffix_append _ _
      have hl' : (holes l).Sublist [a.weight] := hl.sublist.trans hsub.sublist
      exact IsotopicB.fill_exchange_of_valid hx hex
        (fun n hn => List.mem_singleton.1 (hl'.subset hn)) hl'.length_le _ _ hv
    all_goals cases y with
      | none => cases hp
      | some y =>
        refine Relation.EqvGen.rel _ _ ⟨hv, hv', fill x u, fill x v, _, _, rfl, rfl,
          Or.inr (Or.inr ⟨i, n, y, trivial, rfl, ?_⟩)⟩
        rw [fill_append, fill_cons, fill_map_cap, fill_map_cup]
        first | exact Or.inl rfl | exact Or.inr rfl
  have hv : ∀ S : AnnularTLTangle a b,
      Valid (markShade b) b.weight (fill x (S.word.map (relabelHole (L := L)))) b.weight := by
    intro S
    rw [fill_map_relabelHole_word]
    exact ((S.above_valid.valid _).append (Valid.shift (S.shade_left.symm ▸ hx) S.right)).append
      (S.below_valid.valid _)
  have hi := key _ _ (hh T) h.map_relabelHole (hv T) (hv T')
  exact (TangleB.ofWord_congr (fill_map_relabelHole_word T x).symm _ (hv T)).trans
    ((hi.ofWord_eq (hv T) (hv T')).trans
      (TangleB.ofWord_congr (fill_map_relabelHole_word T' x) (hv T') _))

/-- Isotopic tangles insert every tangle alike. -/
theorem insert_eq_of_isotopic {T T' : AnnularTLTangle a b} (h : T.IsIsotopic T')
    (X : TangleB L (markShade a) a.weight a.weight) : T.insert X = T'.insert X :=
  Relation.EqvGen.rec (fun _ _ h => insert_eq_of_step _ _ h X) (fun _ => rfl)
    (fun _ _ _ h => h.symm) (fun _ _ _ _ _ h h' => h.trans h') h

end AnnularTLTangle

namespace Presentation

section Isotopy

variable {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)} {a b : ShadedObj}

/-- Isotopic tangles give the same map, for every presentation. -/
theorem annularMap_eq_of_isotopic (Φ : Presentation K L P incl) {T T' : AnnularTLTangle a b}
    (h : T.IsIsotopic T') : Φ.annularMap T = Φ.annularMap T' := by
  have e : (T.insert : TangleB L _ _ _ → _) = T'.insert :=
    funext (AnnularTLTangle.insert_eq_of_isotopic h)
  funext x
  unfold annularMap
  simp only [e]

end Isotopy

section Circle

variable {K : Type w} [Field K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)} {Φ : Presentation K L P incl} {a b : ShadedObj}

/-- In a planar algebra with one loop parameter for both shadings a contractible circle, in
whatever region, acts as that factor. -/
theorem IsPlanar.annularMap_circleRemoval (hΦ : Φ.IsPlanar) {T T' : AnnularTLTangle a b}
    (h : T.IsCircleRemoval T') {c : K} (hloop : ∀ s, Φ.loopParameter s = c)
    (x : Φ.levelSpace a) : Φ.annularMap T x = c • Φ.annularMap T' x := by
  obtain ⟨u, v, p, hT, hT'⟩ := h
  obtain ⟨f, rfl⟩ := Φ.exists_levelMap_eq x
  rw [Φ.annularMap_levelMap, Φ.annularMap_levelMap]
  refine Subtype.ext ?_
  show Φ.levelMap b (MonoidAlgebra.mapDomain T.insert f) =
    c • Φ.levelMap b (MonoidAlgebra.mapDomain T'.insert f)
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp only [MonoidAlgebra.mapDomain_zero, map_zero, smul_zero]
  | add f g hf hg => simp only [MonoidAlgebra.mapDomain_add, map_add, smul_add, hf, hg]
  | single X d =>
    have e : ∀ S : TangleB L (markShade b) b.weight b.weight,
        MonoidAlgebra.single S d = d • MonoidAlgebra.of K _ S := fun S => by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, e, e, map_smul, map_smul,
      smul_comm]
    refine congrArg (d • ·) ?_
    obtain ⟨w, hw, rfl⟩ := X.exists_ofWord
    rw [AnnularTLTangle.insert_ofWord, AnnularTLTangle.insert_ofWord, levelMap_ofWord,
      levelMap_ofWord]
    let U := (fill w (u.map (relabelHole (L := L)))).map (Slice.shift (padOffset b))
    let V := (fill w (v.map (relabelHole (L := L)))).map (Slice.shift (padOffset b))
    have e₁ : (plainWord T.above ++ w.map (Slice.shift T.left) ++ plainWord T.below).map
          (Slice.shift (padOffset b)) =
        U ++ [Slice.cap (padOffset b + p), Slice.cup (padOffset b + p)] ++ V := by
      rw [← AnnularTLTangle.fill_map_relabelHole_word, hT]
      simp [U, V, fill_append, fill_cons, relabelHole, Slice.fill, Slice.cap, Slice.cup,
        Slice.shift]
    have e₂ : (plainWord T'.above ++ w.map (Slice.shift T'.left) ++ plainWord T'.below).map
          (Slice.shift (padOffset b)) = U ++ V := by
      rw [← AnnularTLTangle.fill_map_relabelHole_word, hT']
      simp [U, V, fill_append]
    have hv := valid_map_shift_padOffset b (L := L)
      (((T.above_valid.valid _).append (Valid.shift (T.shade_left.symm ▸ hw) T.right)).append
        (T.below_valid.valid _))
    obtain ⟨h', h⟩ := IsPlanar.exists_toFun_ofWord_loop hΦ (e₁ ▸ hv)
    refine (congrArg (fun S => Φ.toFun (levelIndex b) (MonoidAlgebra.of K _ S))
      (TangleB.ofWord_congr e₁ _ (e₁ ▸ hv))).trans (h.trans ?_)
    rw [hloop]
    exact congrArg (fun S => c • Φ.toFun (levelIndex b) (MonoidAlgebra.of K _ S))
      (TangleB.ofWord_congr e₂.symm _ _)

end Circle

end Presentation

end PlanarAlgebraB
