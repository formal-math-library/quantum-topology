import Canon.FactorizationHomology.LocallyConstant
import Canon.HigherCat.RowsAmbient
import Canon.Lemmas.Checks.PointedMorita.FlagConstructible
import Canon.Lemmas.Checks.PointedMorita.LineFaces
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Euclidean space with hyperplanes, and collapse maps

A stratification of `ℝⁿ` consists of finitely many hyperplanes perpendicular to the coordinate axes.
A collapse map is, in every direction, a monotone surjection of the extended line, along which every
hyperplane goes to a hyperplane or to infinity.  So a collapse map shrinks closed intervals between
hyperplanes to points, pushes the outer parts of space to infinity, and rescales the rest.  The
stratifications of `ℝⁿ` and the collapse maps form a category, which lies over the opposite of the
`n`-fold product of the simplex category: a collapse map that removes a hyperplane, or joins two of
them, lies over a face, and a stratification with one more hyperplane lies over a degeneracy.

## Main definitions

* `FactorizationHomology.Stratification n m`: the category of stratifications of `ℝⁿ`.
* `FactorizationHomology.Stratification.toIndex`: the functor to multi-indices.
* `FactorizationHomology.Stratification.preimage`: preimages of open subsets of several copies of
  `ℝⁿ`.
* `FactorizationHomology.Stratification.MeetSameFlats`: two subsets meet the same flats.
* `FactorizationHomology.Stratification.opens`: the operads of open subsets.

## Main results

* `FactorizationHomology.Stratification.isOpenBox_comap`: preimages of open boxes are open boxes.
* `FactorizationHomology.Stratification.MeetSameFlats.comap`: if two open subsets meet the same
  flats, so do their preimages.
-/

universe u

open CategoryTheory HigherCat Opposite TopologicalSpace SSet InfinityCat Simplicial

noncomputable section

namespace FactorizationHomology

/-- A *stratification* of `ℝⁿ` by hyperplanes perpendicular to the axes, together with a multi-index
of length `n + 1 + m`.  In the direction `d < n` there are as many hyperplanes as the entry `d` of
the multi-index says; the other entries do not belong to directions of space. -/
structure Stratification (n m : ℕ) where
  /-- The multi-index. -/
  index : Fin (n + 1 + m) → SimplexCategory
  /-- The coordinates of the hyperplanes perpendicular to the axis `d`. -/
  cut : ∀ d : Fin n, Fin (index (Fin.castAdd m d.castSucc)).len → ℝ
  strictMono_cut : ∀ d, StrictMono (cut d)

namespace Stratification

variable {n m : ℕ}

/-- The open intervals into which the hyperplanes cut the axis `d`, from left to right. -/
def region (X : Stratification n m) (d : Fin n)
    (j : Fin ((X.index (Fin.castAdd m d.castSucc)).len + 1)) : Set ℝ :=
  {x | ∀ i, (i.castSucc < j → X.cut d i < x) ∧ (j ≤ i.castSucc → x < X.cut d i)}

/-- A *collapse map* from the stratification `X` to `Y` is in every direction a monotone surjection
of the extended line to itself.  It comes with a map between the multi-indices, which says in which
interval between hyperplanes of `X` the preimage of an interval between hyperplanes of `Y` lies. -/
structure Hom (X Y : Stratification n m) where
  /-- The map between the multi-indices. -/
  index : Y.index ⟶ X.index
  /-- The monotone surjections. -/
  collapse : Fin n → EReal →o EReal
  surjective : ∀ d, Function.Surjective (collapse d)
  mem_region : ∀ d (x y : ℝ) j, collapse d x = y → y ∈ Y.region d j →
    x ∈ X.region d ((index _).toOrderHom j)

section EReal

variable {f : EReal →o EReal} (hf : Function.Surjective f)

include hf

theorem map_top : f ⊤ = ⊤ := by
  obtain ⟨x, hx⟩ := hf ⊤
  exact top_le_iff.1 (hx.symm.le.trans (f.monotone le_top))

theorem map_bot : f ⊥ = ⊥ := by
  obtain ⟨x, hx⟩ := hf ⊥
  exact le_bot_iff.1 ((f.monotone bot_le).trans hx.le)

theorem exists_real {x : EReal} {y : ℝ} (h : f x = y) : ∃ z : ℝ, x = z := by
  induction x with
  | bot => exact absurd (h.symm.trans (map_bot hf)) (EReal.coe_ne_bot y)
  | top => exact absurd (h.symm.trans (map_top hf)) (EReal.coe_ne_top y)
  | coe z => exact ⟨z, rfl⟩

/-- A monotone surjection of the extended line has a largest point over every real number. -/
theorem exists_le_iff (b : ℝ) : ∃ a : ℝ, f a = b ∧ ∀ x, f x ≤ b ↔ x ≤ a := by
  have hc := f.monotone.continuous_of_surjective hf
  obtain ⟨z, hz⟩ := hf b
  have h₁ : f (sSup {x | f x ≤ b}) ≤ b := by
    rw [Monotone.map_sSup_of_continuousAt hc.continuousAt f.monotone (map_bot hf)]
    exact sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hx)
  have h₂ : f (sSup {x | f x ≤ b}) = b :=
    h₁.antisymm (hz.symm.le.trans (f.monotone (le_sSup hz.le)))
  obtain ⟨a, ha⟩ := exists_real hf h₂
  exact ⟨a, ha ▸ h₂, fun x => ⟨fun h => ha ▸ le_sSup h, fun h => (f.monotone (ha ▸ h)).trans h₁⟩⟩

/-- A monotone surjection of the extended line has a smallest point over every real number. -/
theorem exists_ge_iff (b : ℝ) : ∃ a : ℝ, f a = b ∧ ∀ x, b ≤ f x ↔ a ≤ x := by
  have hc := f.monotone.continuous_of_surjective hf
  obtain ⟨z, hz⟩ := hf b
  have h₁ : b ≤ f (sInf {x | b ≤ f x}) := by
    rw [Monotone.map_sInf_of_continuousAt hc.continuousAt f.monotone (map_top hf)]
    exact le_sInf (by rintro _ ⟨x, hx, rfl⟩; exact hx)
  have h₂ : f (sInf {x | b ≤ f x}) = b := ((f.monotone
    (sInf_le (show z ∈ {x | (b : EReal) ≤ f x} from hz.ge))).trans hz.le).antisymm h₁
  obtain ⟨a, ha⟩ := exists_real hf h₂
  exact ⟨a, ha ▸ h₂, fun x => ⟨fun h => ha ▸ sInf_le h, fun h => h₁.trans (f.monotone (ha ▸ h))⟩⟩

end EReal

/-- The category of stratifications of `ℝⁿ` and collapse maps. -/
instance : Category (Stratification n m) where
  Hom := Hom
  id X := ⟨𝟙 _, fun _ => OrderHom.id, fun _ => Function.surjective_id, fun d x y j h hy => by
    obtain rfl : x = y := EReal.coe_injective h
    exact hy⟩
  comp {X Y Z} f g := ⟨g.index ≫ f.index, fun d => (g.collapse d).comp (f.collapse d),
    fun d => (g.surjective d).comp (f.surjective d), fun d x z j h hz => by
      obtain ⟨y, hy⟩ := exists_real (g.surjective d) h
      exact f.mem_region d x y _ hy (g.mem_region d y z j (hy ▸ h) hz)⟩

/-- The multi-index of a stratification. -/
def toIndex (n m : ℕ) : Stratification n m ⥤ (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ where
  obj X := op X.index
  map f := f.index.op

variable {X Y Z : Stratification n m}

theorem continuous_collapse (f : X ⟶ Y) (d : Fin n) : Continuous (f.collapse d) :=
  (f.collapse d).monotone.continuous_of_surjective (f.surjective d)

/-- The collapse map `f` sends the point `x` of `ℝⁿ` to the point `y` of `ℝⁿ`. -/
def Sends (f : X ⟶ Y) (x y : ULift.{u} (Fin n → ℝ)) : Prop :=
  ∀ d, f.collapse d (x.down d) = (y.down d : EReal)

theorem Sends.unique {f : X ⟶ Y} {x y y' : ULift.{u} (Fin n → ℝ)} (h : Sends f x y)
    (h' : Sends f x y') : y = y' :=
  ULift.ext _ _ (funext fun d => EReal.coe_injective ((h d).symm.trans (h' d)))

theorem sends_id_iff {x y : ULift.{u} (Fin n → ℝ)} : Sends (𝟙 X) x y ↔ x = y :=
  ⟨fun h => ULift.ext _ _ (funext fun d => EReal.coe_injective (h d)), fun h _ => h ▸ rfl⟩

theorem sends_comp_iff {f : X ⟶ Y} {g : Y ⟶ Z} {x z : ULift.{u} (Fin n → ℝ)} :
    Sends (f ≫ g) x z ↔ ∃ y, Sends f x y ∧ Sends g y z := by
  constructor
  · intro h
    choose y hy using fun d => exists_real (g.surjective d) (h d)
    exact ⟨⟨y⟩, hy, fun d => (congrArg (g.collapse d) (hy d)).symm.trans (h d)⟩
  · exact fun ⟨y, h, h'⟩ d => (congrArg (g.collapse d) (h d)).trans (h' d)

theorem isOpen_sends (f : X ⟶ Y) {U : Set (ULift.{u} (Fin n → ℝ))} (hU : IsOpen U) :
    IsOpen {x | ∃ y ∈ U, Sends f x y} := by
  have h : IsOpen ((fun x : ULift.{u} (Fin n → ℝ) => Pi.map (fun d => f.collapse d)
      (Pi.map (fun _ => ((↑) : ℝ → EReal)) x.down)) ⁻¹'
        (Pi.map (fun _ => ((↑) : ℝ → EReal)) '' (ULift.up ⁻¹' U))) := by
    refine IsOpen.preimage ?_ ((Topology.IsOpenEmbedding.piMap fun _ =>
      EReal.isOpenEmbedding_coe).isOpenMap _ (hU.preimage continuous_uliftUp))
    exact (Continuous.piMap fun d => continuous_collapse f d).comp
      ((Continuous.piMap fun _ => continuous_coe_real_ereal).comp continuous_uliftDown)
  convert h using 1
  ext x
  exact ⟨fun ⟨y, hy, h⟩ => ⟨y.down, hy, funext fun d => (h d).symm⟩,
    fun ⟨y, hy, h⟩ => ⟨⟨y⟩, hy, fun d => (congrFun h d).symm⟩⟩

/-- The preimage of an open subset of `ℝⁿ` under a collapse map. -/
def comap (f : X ⟶ Y) : Opens (ULift.{u} (Fin n → ℝ)) →o Opens (ULift.{u} (Fin n → ℝ)) where
  toFun U := ⟨{x | ∃ y ∈ U, Sends f x y}, isOpen_sends f U.isOpen⟩
  monotone' _ _ h _ := fun ⟨y, hy, h'⟩ => ⟨y, h hy, h'⟩

/-- The preimage of an open box is an open box. -/
theorem isOpenBox_comap (f : X ⟶ Y) {U : Opens (ULift.{u} (Fin n → ℝ))} (hU : IsOpenBox U) :
    IsOpenBox (comap f U) := by
  obtain ⟨lo, hi, hlt, hU⟩ := hU
  choose lo' h₁ h₂ using fun d => exists_le_iff (f.surjective d) (lo d)
  choose hi' h₃ h₄ using fun d => exists_ge_iff (f.surjective d) (hi d)
  refine ⟨lo', hi', fun d => ?_, Set.ext fun x => ?_⟩
  · rw [← EReal.coe_lt_coe_iff, ← not_le, ← h₂, h₃, not_le, EReal.coe_lt_coe_iff]
    exact hlt d
  have key : ∀ d, (x.down d ∈ Set.Ioo (lo' d) (hi' d) ↔
      f.collapse d (x.down d) ∈ Set.Ioo (lo d : EReal) (hi d)) := fun d => by
    rw [Set.mem_Ioo, Set.mem_Ioo, ← EReal.coe_lt_coe_iff, ← EReal.coe_lt_coe_iff, ← not_le, ← h₂,
      ← not_le, ← h₄, not_le, not_le]
  constructor
  · rintro ⟨y, hy, h⟩ d -
    have hy' : y.down d ∈ Set.Ioo (lo d) (hi d) := (Set.ext_iff.1 hU y).1 hy d trivial
    rw [key, h d]
    exact ⟨EReal.coe_lt_coe_iff.2 hy'.1, EReal.coe_lt_coe_iff.2 hy'.2⟩
  · intro h
    have h' := fun d => (key d).1 (h d trivial)
    have e := fun d => EReal.coe_toReal ((h' d).2.trans (EReal.coe_lt_top _)).ne
      ((EReal.bot_lt_coe _).trans (h' d).1).ne'
    refine ⟨⟨fun d => (f.collapse d (x.down d)).toReal⟩, ?_, fun d => (e d).symm⟩
    rw [← SetLike.mem_coe, hU]
    exact fun d _ =>
      ⟨EReal.coe_lt_coe_iff.1 (e d ▸ (h' d).1), EReal.coe_lt_coe_iff.1 (e d ▸ (h' d).2)⟩

section Flats

theorem cut_notMem_region (X : Stratification n m) (d : Fin n)
    (i : Fin (X.index (Fin.castAdd m d.castSucc)).len)
    (j : Fin ((X.index (Fin.castAdd m d.castSucc)).len + 1)) : X.cut d i ∉ X.region d j := fun h =>
  (lt_or_ge i.castSucc j).elim (fun h' => ((h i).1 h').false) fun h' => ((h i).2 h').false

theorem exists_mem_region (X : Stratification n m) (d : Fin n) {t : ℝ}
    (ht : t ∉ Set.range (X.cut d)) : ∃ j, t ∈ X.region d j := by
  refine ⟨(Finset.univ.filter fun i => X.cut d i < t).sup Fin.succ, fun i => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · obtain ⟨i', hi', h'⟩ := Finset.lt_sup_iff.1 h
    exact ((X.strictMono_cut d).monotone (Fin.castSucc_lt_succ_iff.1 h')).trans_lt
      (Finset.mem_filter.1 hi').2
  · refine lt_of_le_of_ne (not_lt.1 fun h' => ?_) fun h' => ht ⟨i, h'.symm⟩
    exact (Fin.castSucc_lt_succ.trans_le ((Finset.le_sup (f := Fin.succ)
      (Finset.mem_filter.2 ⟨Finset.mem_univ i, h'⟩)).trans h)).false

/-- A collapse map sends hyperplanes to hyperplanes or to infinity. -/
theorem Sends.mem_range_cut {f : X ⟶ Y} {x y : ULift.{u} (Fin n → ℝ)} (h : Sends f x y) {d : Fin n}
    (hx : x.down d ∈ Set.range (X.cut d)) : y.down d ∈ Set.range (Y.cut d) := by
  by_contra hy
  obtain ⟨j, hj⟩ := Y.exists_mem_region d hy
  obtain ⟨i, hi⟩ := hx
  exact X.cut_notMem_region d i _ (hi ▸ f.mem_region d _ _ j (h d) hj)

/-- For a set `𝒯` of sets of directions, the flats of a stratification are the intersections of
hyperplanes, one in each of the directions that belong to a member `T` of `𝒯`.  Two subsets of `ℝⁿ`
*meet the same flats* if each flat that contains a point of one of them contains a point of the
other. -/
def MeetSameFlats (𝒯 : Set (Set (Fin n))) (X : Stratification n m)
    (U W : Set (ULift.{u} (Fin n → ℝ))) : Prop :=
  ∀ T ∈ 𝒯, ∀ x : ULift.{u} (Fin n → ℝ), (∀ d ∈ T, x.down d ∈ Set.range (X.cut d)) →
    ((∃ y ∈ U, ∀ d ∈ T, y.down d = x.down d) ↔ ∃ y ∈ W, ∀ d ∈ T, y.down d = x.down d)

/-- If two open subsets meet the same flats, so do their preimages under a collapse map. -/
theorem MeetSameFlats.comap {𝒯 : Set (Set (Fin n))} {U W : Opens (ULift.{u} (Fin n → ℝ))}
    (h : Y.MeetSameFlats 𝒯 U W) (f : X ⟶ Y) :
    X.MeetSameFlats 𝒯 (comap f U) (Stratification.comap f W) := by
  have key : ∀ {U W : Opens (ULift.{u} (Fin n → ℝ))} {T : Set (Fin n)} {x : ULift.{u} (Fin n → ℝ)},
      (∀ z : ULift.{u} (Fin n → ℝ), (∀ d ∈ T, z.down d ∈ Set.range (Y.cut d)) →
        (∃ y ∈ U, ∀ d ∈ T, y.down d = z.down d) → ∃ y ∈ W, ∀ d ∈ T, y.down d = z.down d) →
      (∀ d ∈ T, x.down d ∈ Set.range (X.cut d)) →
      (∃ y ∈ Stratification.comap f U, ∀ d ∈ T, y.down d = x.down d) →
        ∃ y ∈ Stratification.comap f W, ∀ d ∈ T, y.down d = x.down d := by
    intro U W T x h hx ⟨y, ⟨z, hz, hyz⟩, hy⟩
    obtain ⟨z', hz', e⟩ := h z (fun d hd => hyz.mem_range_cut (hy d hd ▸ hx d hd))
      ⟨z, hz, fun _ _ => rfl⟩
    choose w hw using fun d => f.surjective d (z'.down d)
    choose w' hw' using fun d => exists_real (f.surjective d) (hw d)
    classical
    refine ⟨⟨fun d => if d ∈ T then y.down d else w' d⟩, ⟨z', hz', fun d => ?_⟩, fun d hd => ?_⟩
    · by_cases hd : d ∈ T
      · simp only [hd, if_true]
        rw [hyz d, e d hd]
      · simp only [hd, if_false]
        rw [← hw' d, hw d]
    · simp only [hd, if_true]
      exact hy d hd
  exact fun T hT x hx =>
    ⟨key (fun z hz => (h T hT z hz).1) hx, key (fun z hz => (h T hT z hz).2) hx⟩

end Flats

/-- The disjoint union of `r` copies of `ℝⁿ`. -/
abbrev Copies (n : ℕ) (r : SegalGamma) : Type u := Fin r × ULift.{u} (Fin n → ℝ)

variable {r r' r'' : SegalGamma}

/-- The part of an open subset of `ℝⁿ` in the copies that belong to `a`. -/
def copies (a : Set (Fin r)) : Opens (ULift.{u} (Fin n → ℝ)) →o Opens (Copies.{u} n r) where
  toFun U := ⟨a ×ˢ (U : Set (ULift.{u} (Fin n → ℝ))), (isOpen_discrete a).prod U.isOpen⟩
  monotone' _ _ h := Set.prod_mono_right h

/-- The preimage of an open subset of `r'` copies of `ℝⁿ` under a pointed map from `r` copies to
`r'` copies and a collapse map.  Copies that go to the base point have no part in it. -/
def preimage (φ : r ⟶ r') (f : X ⟶ Y) : Opens (Copies.{u} n r') →o Opens (Copies.{u} n r) where
  toFun U :=
    { carrier := {p | ∃ q ∈ U, (FinPtd.ofGamma.{u}.map φ : Fin r → Option (Fin r')) p.1 = some q.1 ∧
        Sends f p.2 q.2}
      is_open' := by
        convert isOpen_iUnion fun i : Fin r => isOpen_iUnion fun i' : Fin r' => isOpen_iUnion fun
          (_ : (FinPtd.ofGamma.{u}.map φ : Fin r → Option (Fin r')) i = some i') =>
            (isOpen_discrete ({i} : Set (Fin r))).prod
              (isOpen_sends f (U.isOpen.preimage (Continuous.prodMk_right i')))
        ext ⟨i, x⟩
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
        exact ⟨fun ⟨⟨i', u⟩, hu, h₁, h₂⟩ => ⟨i, i', h₁, rfl, u, hu, h₂⟩,
          fun ⟨_, i', h₁, h, u, hu, h₂⟩ => ⟨(i', u), hu, h ▸ h₁, h₂⟩⟩ }
  monotone' U V h p := fun ⟨q, hq, h'⟩ => ⟨q, h hq, h'⟩

theorem preimage_copies (φ : r ⟶ r') (f : X ⟶ Y) (a : Set (Fin r'))
    (U : Opens (ULift.{u} (Fin n → ℝ))) :
    preimage φ f (copies a U) = copies {i | ∃ i' ∈ a,
      (FinPtd.ofGamma.{u}.map φ : Fin r → Option (Fin r')) i = some i'} (comap f U) := by
  ext ⟨i, x⟩
  exact ⟨fun ⟨q, hq, h₁, h₂⟩ => ⟨⟨q.1, hq.1, h₁⟩, q.2, hq.2, h₂⟩,
    fun ⟨⟨i', h, h₁⟩, y, hy, h₂⟩ => ⟨(i', y), ⟨h, hy⟩, h₁, h₂⟩⟩

theorem disjoint_preimage (φ : r ⟶ r') (f : X ⟶ Y) (U V : Opens (Copies.{u} n r'))
    (h : Disjoint (U : Set (Copies.{u} n r')) V) :
    Disjoint (preimage φ f U : Set (Copies.{u} n r)) (preimage φ f V) :=
  Set.disjoint_left.2 fun p ⟨q, hq, h₁, h₂⟩ ⟨q', hq', h₁', h₂'⟩ => by
    obtain rfl : q = q' := Prod.ext (Option.some_injective _ (h₁.symm.trans h₁')) (h₂.unique h₂')
    exact Set.disjoint_left.1 h hq hq'

theorem preimage_id (U : Opens (Copies.{u} n r)) : preimage (𝟙 r) (𝟙 X) U = U := by
  ext p
  refine ⟨?_, fun hp => ⟨p, hp, congrFun (FinPtd.ofGamma.{u}.map_id r) p.1, sends_id_iff.2 rfl⟩⟩
  rintro ⟨q, hq, h₁, h₂⟩
  obtain rfl : p = q := Prod.ext (Option.some_injective _ ((congrFun
    (FinPtd.ofGamma.{u}.map_id r) p.1).symm.trans h₁)) (sends_id_iff.1 h₂)
  exact hq

theorem preimage_comp (φ : r ⟶ r') (ψ : r' ⟶ r'') (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : Opens (Copies.{u} n r'')) :
    preimage (φ ≫ ψ) (f ≫ g) U = preimage φ f (preimage ψ g U) := by
  ext p
  constructor
  · rintro ⟨q, hq, h₁, h₂⟩
    rw [FinPtd.ofGamma.{u}.map_comp] at h₁
    obtain ⟨i, hi, hi'⟩ := Option.bind_eq_some_iff.1 h₁
    obtain ⟨y, h₂, h₃⟩ := sends_comp_iff.1 h₂
    exact ⟨(i, y), ⟨q, hq, hi', h₃⟩, hi, h₂⟩
  · rintro ⟨q', ⟨q, hq, h₁, h₂⟩, h₁', h₂'⟩
    refine ⟨q, hq, ?_, sends_comp_iff.2 ⟨q'.2, h₂', h₂⟩⟩
    rw [FinPtd.ofGamma.{u}.map_comp]
    exact Option.bind_eq_some_iff.2 ⟨q'.1, h₁', h₁⟩

theorem nerveMap_mapOpens_congr {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {P Q : Opens A →o Opens B} (h : P = Q)
    (hP : ∀ U V : Opens A, Disjoint (U : Set A) V → Disjoint (P U : Set B) (P V))
    (hQ : ∀ U V : Opens A, Disjoint (U : Set A) V → Disjoint (Q U : Set B) (Q V)) :
    nerveMap (OpenFam.mapOpens P hP) = nerveMap (OpenFam.mapOpens Q hQ) := by
  subst h
  rfl

/-- The operads of open subsets of several copies of `ℝⁿ`.  Pointed maps between sets of copies and
collapse maps act by preimages. -/
def opens (n m : ℕ) : (SegalGamma × Stratification n m)ᵒᵖ ⥤ SSet.{u} where
  obj x := nerve (OpenFam (Copies.{u} n x.unop.1))
  map f := nerveMap (OpenFam.mapOpens (preimage f.unop.1 f.unop.2)
    (disjoint_preimage f.unop.1 f.unop.2))
  map_id x := by
    have h : preimage.{u} (𝟙 x.unop.1) (𝟙 x.unop.2) = OrderHom.id :=
      OrderHom.ext _ _ (funext preimage_id)
    exact (nerveMap_mapOpens_congr h _ fun _ _ h => h).trans rfl
  map_comp f g := by
    have h : preimage.{u} (g.unop.1 ≫ f.unop.1) (g.unop.2 ≫ f.unop.2) =
        (preimage g.unop.1 g.unop.2).comp (preimage f.unop.1 f.unop.2) :=
      OrderHom.ext _ _ (funext (preimage_comp _ _ _ _))
    exact (nerveMap_mapOpens_congr h _ fun _ _ h => disjoint_preimage _ _ _ _
      (disjoint_preimage _ _ _ _ h)).trans rfl

end Stratification

end FactorizationHomology
