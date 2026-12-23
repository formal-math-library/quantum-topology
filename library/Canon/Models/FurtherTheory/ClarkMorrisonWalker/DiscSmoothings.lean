/-
Disoriented smoothings in the disc, and the cobordisms that respect the disc.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CircleClassification
import Canon.Lemmas.ClarkMorrisonWalker.CircleMorphisms
import Canon.Lemmas.ClarkMorrisonWalker.ColouredSurfaces
import Canon.Lemmas.ClarkMorrisonWalker.DisorientationNumber
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.TightNonzero

/-!
# Disoriented cobordisms in the disc

The circles of a smoothing in the disc have directions: the outermost run counterclockwise, and at
each step inwards the direction changes.  A surface in the disc times an interval has an orientation
that runs in these directions along its two ends, as the boundary of one of the two parts into which
it cuts the space.  Abstract surfaces need not have one: they can turn a circle over.  Those that do
form a category, in which two disoriented circles are isomorphic exactly if the numbers of their
marks that face counterclockwise, less those of the others, agree: this is Lemma 4.4 of Clark,
Morrison and Walker.  Between the smoothings of link diagrams, whose circles have disorientation
number zero, every morphism is a combination of such surfaces.

## Main definitions and results

* `FurtherTheory.DiscSmoothing`, `DiscSmoothing.disorientationNumber`.
* `FurtherTheory.DiscCob`, `DiscCob.forget`: the category and its functor to `DisCob`.
* `FurtherTheory.DiscCob.nonempty_iso_iff`: the classification of circles.
* `FurtherTheory.DiscCob.map_forget_bijective`: nothing is lost between smoothings of links.
-/

noncomputable section

open scoped Classical

namespace FurtherTheory

open CategoryTheory Sum Function Relation ClarkMorrisonWalker

/-- A **disoriented smoothing in the disc**, as far as cobordisms see how it lies there: a smoothing
and the directions of the disc along it, counterclockwise on the outermost circles and changing at
each step inwards. -/
structure DiscSmoothing where
  /-- The circles, marks and intervals. -/
  smoothing : DisorientedSmoothing
  /-- Whether the smoothing runs in the direction of the disc: on each circle without marks, and at
  each side of a mark, on the interval that ends there. -/
  along : smoothing.Circle ⊕ smoothing.Mark × Bool → Bool
  /-- This changes at each mark. -/
  along_mark : ∀ m, along (inr (m, false)) = !along (inr (m, true))
  /-- It does not change along an interval. -/
  along_interval : ∀ x, along (inr (inl x.1, x.2)) =
    along (inr (inr (smoothing.interval x).1, (smoothing.interval x).2))

namespace DiscSmoothing

variable (P : DiscSmoothing)

theorem isColouring : DisorientationNumber.IsColouring fun q => P.along (inr q) :=
  ⟨P.along_mark, P.along_interval⟩

/-- Whether the fringe of a mark faces in the direction of the disc, which is counterclockwise on a
single circle: that of a source into an interval that leaves it in this direction, that of a sink
into one that arrives at it against this direction. -/
def faces : P.smoothing.Mark → Bool :=
  Sum.elim (fun s => P.along (inr (inl s, true))) fun t => !P.along (inr (inr t, true))

/-- The disorientation number: the marks whose fringe faces in the direction of the disc, less those
whose fringe faces the other way. -/
def disorientationNumber : ℤ :=
  Nat.card {m // P.faces m = true} - Nat.card {m // P.faces m = false}

end DiscSmoothing

/-! ### Surfaces that respect directions -/

section surfaces

open DisorientedSurface

variable {S T : DisorientedSmoothing}

/-- The product respects every direction. -/
theorem isColouredBy_product {a : S.Circle ⊕ S.Mark × Bool → Bool}
    (ha : DisorientationNumber.IsColouring fun q => a (inr q)) : (product S).IsColouredBy a a := by
  let col : (product S).Region → Bool :=
    Sum.elim (fun c => a (inl c)) fun x => a (inr (inl x.1, x.2))
  have hc : ∀ m b, col (productRegionOf S (inr (inr (m, b)))) = a (inr (m, b)) := by
    rintro (s | t) b
    · rfl
    · show a (inr (inl (S.interval.symm (t, b)).1, (S.interval.symm (t, b)).2)) = _
      exact (ha.2 _).trans (by rw [Equiv.apply_symm_apply])
  exact ⟨⟨col, fun m => (hc m false).trans ((ha.1 m).trans (congrArg not (hc m true).symm))⟩,
    ⟨fun _ => rfl, hc⟩, fun _ => rfl, hc⟩

/-- **The disorientation number is conserved**: along a surface that respects directions each seam
joins marks that face one way. -/
theorem windingDifference_eq_of_isColouredBy {Y : DisorientedSurface S T}
    {a : S.Circle ⊕ S.Mark × Bool → Bool} {b : T.Circle ⊕ T.Mark × Bool → Bool}
    (h : Y.IsColouredBy a b) :
    DisorientationNumber.windingDifference (fun q => a (inr q)) =
      DisorientationNumber.windingDifference fun q => b (inr q) := by
  obtain ⟨col, ⟨-, hlow⟩, -, hup⟩ := h
  let F : EndMark S T → Bool := Sum.elim (fun m => a (inr (m, true))) fun m => b (inr (m, true))
  have hF : ∀ m, F m = col.1 (Y.regionOf (inr (inr (Y.seamOf m, true)))) := by
    rintro (m | m)
    exacts [(hlow m true).symm, (hup m true).symm]
  have hcard : Nat.card {m : EndMark S T // m.isEntry = true ∧ F m = true} =
      Nat.card {m : EndMark S T // m.isEntry = false ∧ F m = true} := by
    have hex := fun m : EndMark S T => Y.exists_mark (m := m) false
    refine Nat.card_eq_of_bijective (fun m => ⟨(hex m.1).choose, (hex m.1).choose_spec.2, by
      rw [hF, (hex m.1).choose_spec.1, ← hF, m.2.2]⟩) ⟨fun m m' e => ?_, fun m => ?_⟩
    · have e' : (hex m.1).choose = (hex m'.1).choose := congrArg Subtype.val e
      exact Subtype.ext (Y.eq_of_seamOf_eq ((hex m.1).choose_spec.1.symm.trans
        ((congrArg Y.seamOf e').trans (hex m'.1).choose_spec.1)) (m.2.1.trans m'.2.1.symm))
    · obtain ⟨m', hz, he⟩ := Y.exists_mark (m := m.1) true
      refine ⟨⟨m', he, by rw [hF, hz, ← hF, m.2.2]⟩, Subtype.ext (Y.eq_of_seamOf_eq
        ((hex m').choose_spec.1.trans hz) ((hex m').choose_spec.2.trans m.2.1.symm))⟩
  have hin : Nat.card {m : EndMark S T // m.isEntry = true ∧ F m = true} =
      Nat.card {t : S.Sink // a (inr (inr t, true)) = true} +
        Nat.card {s : T.Source // b (inr (inl s, true)) = true} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr
      { toFun := fun m => match m with
          | ⟨inl (inr t), h⟩ => inl ⟨t, h.2⟩
          | ⟨inr (inl s), h⟩ => inr ⟨s, h.2⟩
          | ⟨inl (inl _), h⟩ => absurd h.1 Bool.false_ne_true
          | ⟨inr (inr _), h⟩ => absurd h.1 Bool.false_ne_true
        invFun := Sum.elim (fun t => ⟨inl (inr t.1), rfl, t.2⟩) fun s => ⟨inr (inl s.1), rfl, s.2⟩
        left_inv := by
          rintro ⟨(m | m) | (m | m), h⟩ <;> first | rfl | exact absurd h.1 Bool.false_ne_true
        right_inv := by rintro (t | s) <;> rfl }
  have hout : Nat.card {m : EndMark S T // m.isEntry = false ∧ F m = true} =
      Nat.card {s : S.Source // a (inr (inl s, true)) = true} +
        Nat.card {t : T.Sink // b (inr (inr t, true)) = true} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr
      { toFun := fun m => match m with
          | ⟨inl (inl s), h⟩ => inl ⟨s, h.2⟩
          | ⟨inr (inr t), h⟩ => inr ⟨t, h.2⟩
          | ⟨inl (inr _), h⟩ => absurd h.1.symm Bool.false_ne_true
          | ⟨inr (inl _), h⟩ => absurd h.1.symm Bool.false_ne_true
        invFun := Sum.elim (fun s => ⟨inl (inl s.1), rfl, s.2⟩) fun t => ⟨inr (inr t.1), rfl, t.2⟩
        left_inv := by
          rintro ⟨(m | m) | (m | m), h⟩ <;> first | rfl | exact absurd h.1.symm Bool.false_ne_true
        right_inv := by rintro (t | s) <;> rfl }
  have := hin.symm.trans (hcard.trans hout)
  simp only [DisorientationNumber.windingDifference]
  omega

/-- A surface carried along renamings of its ends respects the directions carried along. -/
theorem isColouredBy_carry {S' T' : DisorientedSmoothing} {Y : DisorientedSurface S T}
    {a : S.Circle ⊕ S.Mark × Bool → Bool} {b : T.Circle ⊕ T.Mark × Bool → Bool}
    (h : Y.IsColouredBy a b) (σ : SmoothingIso S S') (τ : SmoothingIso T T') :
    (Y.carry σ τ).IsColouredBy
      (a ∘ Sum.map σ.circle.symm (Prod.map σ.mark.symm id))
      (b ∘ Sum.map τ.circle.symm (Prod.map τ.mark.symm id)) := by
  obtain ⟨col, ⟨h₁, h₂⟩, h₃, h₄⟩ := h
  exact ⟨col, ⟨fun c => h₁ _, fun m i => h₂ _ i⟩, fun c => h₃ _, fun m i => h₄ _ i⟩

end surfaces

section pairs

open SeamTurn PairCancel

variable {S : DisorientedSmoothing} (x : S.Source × Bool) (hx : (S.interval x).2 = x.2)

/-- The directions along a smoothing, read on the one without a pair of marks. -/
def restAlong (a : S.Circle ⊕ S.Mark × Bool → Bool) :
    (cancel x hx).Circle ⊕ (cancel x hx).Mark × Bool → Bool
  | inl (inl c) => a (inl c)
  | inl (inr _) => a (inr (inl x.1, !x.2))
  | inr (m, i) => a (inr (markOf x hx m, i))

variable {a : S.Circle ⊕ S.Mark × Bool → Bool}

/-- The direction at a side of a mark is that along its merged interval. -/
theorem along_merge (hx : (S.interval x).2 = x.2)
    (ha : DisorientationNumber.IsColouring fun q => a (inr q)) (m : S.Mark) (i : Bool) :
    a (inr (inl (merge x (stripOf m i)).1.1, (merge x (stripOf m i)).1.2)) = a (inr (m, i)) := by
  obtain ⟨hm, hi⟩ := ha
  have hflip : ∀ m i, a (inr (m, !i)) = !a (inr (m, i)) := fun m i => by
    cases i
    · exact (by simpa using (congrArg not (hm m)).symm)
    · exact hm m
  have key : ∀ y : S.Source × Bool,
      a (inr (inl (merge x y).1.1, (merge x y).1.2)) = a (inr (inl y.1, y.2)) := fun y => by
    by_cases h : y = sinkSide x
    · subst h
      have h₁ := hi (sinkSide x)
      have h₂ := hi x
      rw [Equiv.apply_symm_apply] at h₁
      rw [hx] at h₂
      rw [merge, dif_pos rfl]
      exact (hflip _ _).trans ((congrArg not h₂).trans ((hflip _ _).symm.trans h₁.symm))
    · rw [merge, dif_neg h]
  rcases m with s | t
  · exact key (s, i)
  · refine (key (S.interval.symm (t, i))).trans ((hi _).trans ?_)
    rw [Equiv.apply_symm_apply]

/-- The directions of the regions of half a turn. -/
def halfAlong (a : S.Circle ⊕ S.Mark × Bool → Bool) : S.Circle ⊕ Merged x → Bool :=
  Sum.elim (fun c => a (inl c)) fun y => a (inr (inl y.1.1, y.1.2))

/-- **The cap that cancels two marks respects directions.** -/
theorem isColouredBy_cap (ha : DisorientationNumber.IsColouring fun q => a (inr q)) :
    (cap x hx).IsColouredBy a (restAlong x hx a) := by
  have hm : ∀ m i, halfAlong x a (inr (merge x (stripOf m i))) = a (inr (m, i)) :=
    along_merge x hx ha
  refine ⟨⟨halfAlong x a, fun z => ?_⟩, ⟨fun _ => rfl, fun m i => ?_⟩, ?_, fun m i => hm _ i⟩
  · exact (hm z.1 false).trans ((ha.1 z.1).trans (congrArg not (hm z.1 true).symm))
  · exact (congrArg (halfAlong x a ∘ inr) (merge_lowerSeam x hx m i)).trans (hm m i)
  · rintro (c | u)
    exacts [rfl, hm (inl x.1) (!x.2)]

/-- The cup respects directions. -/
theorem isColouredBy_cup (ha : DisorientationNumber.IsColouring fun q => a (inr q)) :
    (cup x hx).IsColouredBy (restAlong x hx a) a := by
  have hm : ∀ m i, halfAlong x a (inr (merge x (stripOf m i))) = a (inr (m, i)) :=
    along_merge x hx ha
  refine ⟨⟨halfAlong x a, fun z => ?_⟩, ⟨?_, fun m i => hm _ i⟩, fun _ => rfl, fun m i => ?_⟩
  · exact (hm z.1 false).trans ((ha.1 z.1).trans (congrArg not (hm z.1 true).symm))
  · rintro (c | u)
    exacts [rfl, hm (inl x.1) (!x.2)]
  · exact (congrArg (halfAlong x a ∘ inr) (merge_upperSeam x hx m i)).trans (hm m i)

end pairs

/-! ### The category -/

namespace DiscSmoothing

variable (P Q U : DiscSmoothing) (R : Type) [CommRing R] (ω : Rˣ)

/-- The combinations of **surfaces that respect the disc**: they have an orientation that runs in
the direction of the disc along both ends.  On each region it agrees with the orientation of the
disoriented surface there or is opposite to it, and this changes across each seam. -/
def homs : Submodule R ((DisCob.of P.smoothing : DisCob R ω) ⟶ DisCob.of Q.smoothing) :=
  Submodule.span R {f | ∃ (Y : DisorientedSurface P.smoothing Q.smoothing)
    (agrees : Y.Region → Bool),
    (∀ z, agrees (Y.regionOf (inr (inr (z, false)))) =
      !agrees (Y.regionOf (inr (inr (z, true))))) ∧
    (∀ c, agrees (Y.regionOf (inl c)) = P.along (inl c)) ∧
    (∀ m i, agrees (Y.regionOf (inr (inr (Y.seamOf (inl m), i)))) = P.along (inr (m, i))) ∧
    (∀ c, agrees (Y.regionOf (inr (inl c))) = Q.along (inl c)) ∧
    (∀ m i, agrees (Y.regionOf (inr (inr (Y.seamOf (inr m), i)))) = Q.along (inr (m, i))) ∧
    f = DisCob.ofSurface Y}

variable {P Q R ω} in
/-- The surfaces that respect the disc are those with a colouring by the directions. -/
theorem ofSurface_mem_homs {Y : DisorientedSurface P.smoothing Q.smoothing}
    (h : Y.IsColouredBy P.along Q.along) : DisCob.ofSurface Y ∈ P.homs Q R ω :=
  let ⟨col, ⟨h₁, h₂⟩, h₃, h₄⟩ := h
  Submodule.subset_span ⟨Y, col.1, col.2, h₁, h₂, h₃, h₄, rfl⟩

/-- The identity respects the disc. -/
theorem id_mem_homs : 𝟙 (DisCob.of P.smoothing : DisCob R ω) ∈ P.homs P R ω :=
  DisCob.ofSurface_product (R := R) (ω := ω) ▸
    ofSurface_mem_homs (isColouredBy_product P.isColouring)

variable {P Q U R ω}

/-- Composites respect the disc. -/
theorem comp_mem_homs {f : (DisCob.of P.smoothing : DisCob R ω) ⟶ DisCob.of Q.smoothing}
    {g : (DisCob.of Q.smoothing : DisCob R ω) ⟶ DisCob.of U.smoothing}
    (hf : f ∈ P.homs Q R ω) (hg : g ∈ Q.homs U R ω) : f ≫ g ∈ P.homs U R ω := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨Y, col, hc, h₁, h₂, h₃, h₄, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨Z, col', hc', h₁', h₂', h₃', h₄', rfl⟩ := hg
      rw [show DisCob.ofSurface Y ≫ DisCob.ofSurface Z = DisCob.ofSurface (Y.comp Z) from
        DisCob.ofCobordism_comp _ _]
      exact ofSurface_mem_homs
        (.comp ⟨⟨col, hc⟩, ⟨h₁, h₂⟩, h₃, h₄⟩ ⟨⟨col', hc'⟩, ⟨h₁', h₂'⟩, h₃', h₄'⟩)
    | zero => rw [Limits.comp_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [Preadditive.comp_add]; exact add_mem ha hb
    | smul c a _ ha => rw [Linear.comp_smul]; exact Submodule.smul_mem _ c ha
  | zero => rw [Limits.zero_comp]; exact zero_mem _
  | add a b _ _ ha hb => rw [Preadditive.add_comp]; exact add_mem ha hb
  | smul c a _ ha => rw [Linear.smul_comp]; exact Submodule.smul_mem _ c ha

/-- Between circles without marks every morphism respects the disc: it is a combination of discs. -/
theorem homs_eq_top_of_isEmpty [IsEmpty P.smoothing.Source] [IsEmpty P.smoothing.Sink]
    [IsEmpty Q.smoothing.Source] [IsEmpty Q.smoothing.Sink] : P.homs Q R ω = ⊤ := by
  let _ : Fintype P.smoothing.Circle := Fintype.ofFinite _
  let _ : Fintype Q.smoothing.Circle := Fintype.ofFinite _
  refine eq_top_iff.2 fun x _ => ?_
  rw [← Category.id_comp x, DisCob.id_eq_sum_caps_cups (S := P.smoothing), Preadditive.sum_comp]
  refine Submodule.sum_mem _ fun d _ => ?_
  obtain ⟨a, ha⟩ := DisCob.exists_eq_sum_smul_cups (S := Q.smoothing)
    ((DisCob.ofSurface (DottedDiscs.cups (DisCob.dotsOf d)) :
      (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ DisCob.of P.smoothing) ≫ x)
  rw [Category.assoc, ha, Preadditive.comp_sum]
  refine Submodule.sum_mem _ fun e _ => ?_
  rw [Linear.comp_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [show DisCob.ofSurface (DottedDiscs.caps _) ≫ DisCob.ofSurface (DottedDiscs.cups _) =
    DisCob.ofSurface (.comp _ _) from DisCob.ofCobordism_comp _ _]
  exact ofSurface_mem_homs ((DottedDiscs.isColouredBy_caps _ P.along).comp
    (DottedDiscs.isColouredBy_cups _ Q.along))

end DiscSmoothing

/-- The **disoriented cobordism category of the disc**: the objects are disoriented smoothings in
the disc, the morphisms combinations of surfaces that respect the disc. -/
structure DiscCob (R : Type) [CommRing R] (ω : Rˣ) where
  /-- The smoothing of an object. -/
  smoothing : DiscSmoothing

namespace DiscCob

open DiscSmoothing DisorientationNumber

variable {R : Type} [CommRing R] {ω : Rˣ}

instance : Category (DiscCob R ω) where
  Hom X Y := X.smoothing.homs Y.smoothing R ω
  id X := ⟨𝟙 _, X.smoothing.id_mem_homs R ω⟩
  comp f g := ⟨f.1 ≫ g.1, comp_mem_homs f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable (R ω) in
/-- A smoothing in the disc as an object. -/
abbrev of (P : DiscSmoothing) : DiscCob R ω := ⟨P⟩

variable (R ω) in
/-- Forgetting the disc. -/
def forget : DiscCob R ω ⥤ DisCob R ω where
  obj X := DisCob.of X.smoothing.smoothing
  map f := f.1

instance : (forget R ω).Faithful := ⟨fun h => Subtype.ext h⟩

variable {P Q : DiscSmoothing}

/-- An isomorphism that respects the disc in both directions. -/
def isoOfMem (e : (DisCob.of P.smoothing : DisCob R ω) ≅ DisCob.of Q.smoothing)
    (h : e.hom ∈ P.homs Q R ω) (h' : e.inv ∈ Q.homs P R ω) : of R ω P ≅ of R ω Q where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, h'⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

/-- A smoothing in the disc without a pair of neighbouring marks with opposite fringes. -/
def cancel (P : DiscSmoothing) (x : P.smoothing.Source × Bool)
    (hx : (P.smoothing.interval x).2 = x.2) : DiscSmoothing :=
  ⟨PairCancel.cancel x hx, restAlong x hx P.along,
    (isColouring_cancel x hx P.isColouring).1.1, (isColouring_cancel x hx P.isColouring).1.2⟩

/-- **Neighbouring marks with opposite fringes cancel in the disc.** -/
def cancelIso (P : DiscSmoothing) (x : P.smoothing.Source × Bool)
    (hx : (P.smoothing.interval x).2 = x.2) : of R ω P ≅ of R ω (cancel P x hx) :=
  isoOfMem (PairCancel.cancelIso x hx)
    (ofSurface_mem_homs (isColouredBy_cap x hx P.isColouring))
    (Submodule.smul_mem _ _ (ofSurface_mem_homs (isColouredBy_cup x hx P.isColouring)))

/-- The smoothing without the pair has fewer sources. -/
theorem natCard_cancel_lt (P : DiscSmoothing) (x : P.smoothing.Source × Bool)
    (hx : (P.smoothing.interval x).2 = x.2) :
    Nat.card (cancel P x hx).smoothing.Source < Nat.card P.smoothing.Source :=
  Finite.card_subtype_lt (x := x.1) (p := fun s => s ≠ x.1) fun h => h rfl

/-! ### Circles -/

/-- Every circle in the disc is isomorphic there to one whose fringes all face one way. -/
theorem exists_reduced (n : ℕ) : ∀ P : DiscSmoothing, Nat.card P.smoothing.Source = n →
    IsCircle P.smoothing → ∃ Q : DiscSmoothing, IsReduced Q.smoothing ∧ IsCircle Q.smoothing ∧
      windingDifference (fun q => Q.along (inr q)) = windingDifference (fun q => P.along (inr q)) ∧
        Nonempty (of R ω P ≅ of R ω Q) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hn hC
    by_cases h : ∃ x, (P.smoothing.interval x).2 = x.2
    · obtain ⟨x, hx⟩ := h
      obtain ⟨Q, hQ, hQC, hw, ⟨e⟩⟩ := ih _ (hn ▸ natCard_cancel_lt P x hx) (cancel P x hx) rfl
        (isCircle_cancel x hx hC)
      exact ⟨Q, hQ, hQC, hw.trans
        (windingDifference_eq_of_isColouredBy (isColouredBy_cap x hx P.isColouring)).symm,
        ⟨(cancelIso P x hx).trans e⟩⟩
    · exact ⟨P, fun x => Bool.eq_not.2 fun e => h ⟨x, e⟩, hC, rfl, ⟨Iso.refl _⟩⟩

/-- Circles in the disc whose fringes all face one way are isomorphic there if they have one
number. -/
theorem nonempty_iso_of_reduced (hP : IsReduced P.smoothing) (hQ : IsReduced Q.smoothing)
    (hPC : IsCircle P.smoothing) (hQC : IsCircle Q.smoothing)
    (h : windingDifference (fun q => P.along (inr q)) =
      windingDifference (fun q => Q.along (inr q))) : Nonempty (of R ω P ≅ of R ω Q) := by
  have hp := natAbs_windingDifference hP hPC P.isColouring
  have hq := natAbs_windingDifference hQ hQC Q.isColouring
  obtain ⟨σ⟩ := nonempty_smoothingIso hP hQ hPC hQC (by rw [← hp, ← hq, h])
  by_cases hm : IsEmpty P.smoothing.Mark
  · have : IsEmpty P.smoothing.Source := ⟨fun s => hm.false (inl s)⟩
    have : IsEmpty P.smoothing.Sink := ⟨fun s => hm.false (inr s)⟩
    have : IsEmpty Q.smoothing.Source := σ.source.symm.isEmpty
    have : IsEmpty Q.smoothing.Sink := σ.sink.symm.isEmpty
    exact ⟨isoOfMem (DisCob.smoothingIso σ) (by rw [homs_eq_top_of_isEmpty]; trivial)
      (by rw [homs_eq_top_of_isEmpty]; trivial)⟩
  have hcP : IsEmpty P.smoothing.Circle := by
    obtain ⟨h, -⟩ | ⟨h, -⟩ := hPC
    exacts [absurd h hm, h]
  have hcQ : IsEmpty Q.smoothing.Circle := σ.circle.symm.isEmpty
  let b : Q.smoothing.Circle ⊕ Q.smoothing.Mark × Bool → Bool :=
    P.along ∘ Sum.map σ.circle.symm (Prod.map σ.mark.symm id)
  have hrefl : P.along ∘ Sum.map (SmoothingIso.refl P.smoothing).circle.symm
      (Prod.map (SmoothingIso.refl P.smoothing).mark.symm id) = P.along := by
    funext q
    rcases q with c | ⟨s | t, i⟩ <;> rfl
  have h₁ := isColouredBy_carry (isColouredBy_product P.isColouring) (.refl _) σ
  have h₂ := isColouredBy_carry (isColouredBy_product P.isColouring) σ (.refl _)
  rw [hrefl] at h₁ h₂
  have hbc : IsColouring fun q => b (inr q) := by
    refine ⟨fun m => P.isColouring.1 _, fun x => ?_⟩
    have hx := σ.interval_source (σ.source.symm x.1) x.2
    rw [Equiv.apply_symm_apply] at hx
    refine (P.isColouring.2 (σ.source.symm x.1, x.2)).trans ?_
    show _ = P.along (inr (inr (σ.sink.symm (Q.smoothing.interval (x.1, x.2)).1), _))
    rw [hx]
    exact congrArg (fun t => P.along (inr (inr t, _))) (σ.sink.symm_apply_apply _).symm
  have hb : b = Q.along := by
    funext q
    rcases q with c | q
    · exact hcQ.elim c
    rcases eq_or_eq_flip hQC Q.isColouring hbc with e | e
    · exact congrFun e q
    · have h₀ : windingDifference (fun q => b (inr q)) =
          windingDifference (fun q => P.along (inr q)) :=
        (windingDifference_eq_of_isColouredBy h₁).symm
      rw [show (fun q => b (inr q)) = _ from e, windingDifference_flip] at h₀
      have hs : Nat.card P.smoothing.Source = 0 := by omega
      have ht := P.smoothing.natCard_source
      exact absurd ⟨fun m => by
        have := Finite.card_eq_zero_iff.1 hs
        have := Finite.card_eq_zero_iff.1 (ht.symm.trans hs)
        exact m.elim isEmptyElim isEmptyElim⟩ hm
  exact ⟨isoOfMem (DisCob.smoothingIso σ) (ofSurface_mem_homs (hb ▸ h₁))
    (ofSurface_mem_homs (hb ▸ h₂))⟩

/-- Disorientation numbers agree exactly if the differences of positive marks do. -/
theorem disorientationNumber_eq_iff : P.disorientationNumber = Q.disorientationNumber ↔
    windingDifference (fun q => P.along (inr q)) =
      windingDifference (fun q => Q.along (inr q)) := by
  have h : ∀ P : DiscSmoothing,
      P.disorientationNumber = 2 * windingDifference (fun q => P.along (inr q)) :=
    fun P => facingCount_eq fun q => P.along (inr q)
  rw [h, h]
  omega

/-- Circles in the disc with one disorientation number are isomorphic there, over every ring and
for every unit `ω`. -/
theorem nonempty_iso_of_eq (hP : IsCircle P.smoothing) (hQ : IsCircle Q.smoothing)
    (h : P.disorientationNumber = Q.disorientationNumber) :
    Nonempty (of R ω P ≅ of R ω Q) := by
  obtain ⟨P₀, hP₀, hPC, hp, ⟨e⟩⟩ := exists_reduced (R := R) (ω := ω) _ P rfl hP
  obtain ⟨Q₀, hQ₀, hQC, hq, ⟨e'⟩⟩ := exists_reduced (R := R) (ω := ω) _ Q rfl hQ
  obtain ⟨f⟩ := nonempty_iso_of_reduced (R := R) (ω := ω) hP₀ hQ₀ hPC hQC
    (hp.trans ((disorientationNumber_eq_iff.1 h).trans hq.symm))
  exact ⟨e.trans (f.trans e'.symm)⟩

/-- The identity of a disoriented circle is not zero over the Gaussian integers at `ω = i`. -/
theorem id_ne_zero_of_isCircle {S : DisorientedSmoothing} (hS : IsCircle S) :
    𝟙 (DisCob.of S : DisCob GaussianInt gaussianI) ≠ 0 := by
  intro h
  obtain ⟨β, hβ⟩ := exists_isColouring hS
  let F := DisCob.classFunctor GaussianInt gaussianI
  have hz : 𝟙 (Free.of GaussianInt S) - 0 ∈
      relationSpan (localRelations GaussianInt gaussianI) _ _ :=
    (CategoryTheory.Quotient.functor_map_eq_iff (relationRel gaussianI) _ _).1
      ((F.map_id (Free.of GaussianInt S)).trans (h.trans (F.map_zero _ _).symm))
  have hz' := besideMap_mem_relationSpan S.mirror hz
  rw [map_sub, besideMap_id, map_zero] at hz'
  have hid : 𝟙 (DisCob.of (S.disjointUnion S.mirror) : DisCob GaussianInt gaussianI) = 0 :=
    (F.map_id _).symm.trans (((CategoryTheory.Quotient.functor_map_eq_iff
      (relationRel gaussianI) _ _).2 hz').trans (F.map_zero _ _))
  let Y := (DisorientedSurface.bentUp S).comp (DisorientedSurface.bentDown S)
  have hY : (DisCob.ofSurface Y : (DisCob.of DisorientedSmoothing.empty :
      DisCob GaussianInt gaussianI) ⟶ _) = 0 := by
    refine (DisCob.ofCobordism_comp (DisorientedCobordism.mk (DisorientedSurface.bentUp S))
      (DisorientedCobordism.mk (DisorientedSurface.bentDown S))).symm.trans ?_
    rw [← Category.comp_id (DisCob.ofCobordism (DisorientedCobordism.mk
      (DisorientedSurface.bentUp S))), hid, Limits.comp_zero, Limits.zero_comp]
  obtain ⟨hsub, hne⟩ := DisorientedSurface.subsingleton_component_bent hS
  exact one_ne_zero ((DisCob.smul_ofSurface_closed_eq_zero_iff Y
    (DisorientedSurface.degree_bent_comp S) (DisorientedSurface.bentColouring hβ) 1).1
      (by rw [one_smul, hY]))

/-- Between smoothings with other disorientation numbers no morphism but zero respects the disc. -/
theorem hom_eq_zero_of_ne (h : P.disorientationNumber ≠ Q.disorientationNumber)
    (f : of R ω P ⟶ of R ω Q) : f.1 = 0 := by
  have h0 : P.homs Q R ω = ⊥ := Submodule.span_eq_bot.2 fun z ⟨Y, col, hc, h₁, h₂, h₃, h₄, _⟩ =>
    absurd (disorientationNumber_eq_iff.2 (windingDifference_eq_of_isColouredBy
      ⟨⟨col, hc⟩, ⟨h₁, h₂⟩, h₃, h₄⟩)) h
  exact (Submodule.mem_bot R).1 (h0 ▸ f.2)

/-- **The classification of disoriented circles in the disc**: over the Gaussian integers at `ω = i`
two of them are isomorphic there exactly if their disorientation numbers agree. -/
theorem nonempty_iso_iff (hP : IsCircle P.smoothing) (hQ : IsCircle Q.smoothing) :
    Nonempty (of GaussianInt gaussianI P ≅ of GaussianInt gaussianI Q) ↔
      P.disorientationNumber = Q.disorientationNumber := by
  refine ⟨fun ⟨e⟩ => by_contra fun h => id_ne_zero_of_isCircle hP ?_, nonempty_iso_of_eq hP hQ⟩
  have he : e.hom.1 ≫ e.inv.1 = 𝟙 _ := congrArg Subtype.val e.hom_inv_id
  rw [← he, hom_eq_zero_of_ne h, Limits.zero_comp]

/-! ### Smoothings of link diagrams -/

/-- If every morphism between two smoothings respects the disc, so does every one between smoothings
isomorphic to them there. -/
theorem homs_eq_top_of_iso {P' Q' : DiscSmoothing} (e : of R ω P ≅ of R ω P')
    (e' : of R ω Q ≅ of R ω Q') (h : P'.homs Q' R ω = ⊤) : P.homs Q R ω = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have h₁ : e.hom.1 ≫ e.inv.1 = 𝟙 _ := congrArg Subtype.val e.hom_inv_id
  have h₂ : e'.hom.1 ≫ e'.inv.1 = 𝟙 _ := congrArg Subtype.val e'.hom_inv_id
  have hx : x = e.hom.1 ≫ (e.inv.1 ≫ x ≫ e'.hom.1) ≫ e'.inv.1 := by
    simp only [Category.assoc, h₂, Category.comp_id]
    rw [← Category.assoc, h₁, Category.id_comp]
  rw [hx]
  exact comp_mem_homs e.hom.2 (comp_mem_homs (h ▸ Submodule.mem_top) e'.inv.2)

/-- A smoothing in the disc with a potential is isomorphic there to circles without marks. -/
theorem exists_iso_isEmpty (n : ℕ) : ∀ P : DiscSmoothing, Nat.card P.smoothing.Source = n →
    PairCancel.HasPotential P.smoothing → ∃ Q : DiscSmoothing, IsEmpty Q.smoothing.Source ∧
      IsEmpty Q.smoothing.Sink ∧ Nonempty (of R ω P ≅ of R ω Q) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hn hP
    rcases isEmpty_or_nonempty P.smoothing.Source with hS | hS
    · have ht := P.smoothing.natCard_source
      rw [Nat.card_of_isEmpty] at ht
      exact ⟨P, hS, Finite.card_eq_zero_iff.1 ht.symm, ⟨Iso.refl _⟩⟩
    · obtain ⟨x, hx⟩ := hP.exists_interval
      obtain ⟨Q, h₁, h₂, ⟨e⟩⟩ := ih _ (hn ▸ natCard_cancel_lt P x hx) (cancel P x hx) rfl
        (hP.cancel x hx)
      exact ⟨Q, h₁, h₂, ⟨(cancelIso P x hx).trans e⟩⟩

/-- **Between smoothings of link diagrams every morphism respects the disc**, so there the two
categories agree. -/
theorem map_forget_bijective {D D' : Diagram.PD} {o : D.Orientation} {o' : D'.Orientation}
    {s : D.State} {s' : D'.State} (hP : P.smoothing = D.disorientedSmoothing o s)
    (hQ : Q.smoothing = D'.disorientedSmoothing o' s') :
    Function.Bijective fun f : of R ω P ⟶ of R ω Q => (forget R ω).map f := by
  have hp : PairCancel.HasPotential P.smoothing := hP ▸ FurtherTheory.exists_markPotential D o s
  have hq : PairCancel.HasPotential Q.smoothing := hQ ▸ FurtherTheory.exists_markPotential D' o' s'
  obtain ⟨P', h₁, h₂, ⟨e⟩⟩ := exists_iso_isEmpty (R := R) (ω := ω) _ P rfl hp
  obtain ⟨Q', h₃, h₄, ⟨e'⟩⟩ := exists_iso_isEmpty (R := R) (ω := ω) _ Q rfl hq
  have h := homs_eq_top_of_iso e e' homs_eq_top_of_isEmpty
  exact ⟨fun f g => Subtype.ext, fun f => ⟨⟨f, h ▸ Submodule.mem_top⟩, rfl⟩⟩

/-- Every smoothing lies in the disc. -/
theorem exists_smoothing_eq (S : DisorientedSmoothing) : ∃ P : DiscSmoothing, P.smoothing = S := by
  obtain ⟨n, hn⟩ : ∃ n, Nat.card S.Source = n := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : S.Mark × Bool → Bool, IsColouring β := by
    induction n using Nat.strong_induction_on generalizing S with
    | _ n ih =>
      by_cases h : ∃ x, (S.interval x).2 = x.2
      · obtain ⟨x, hx⟩ := h
        obtain ⟨β, hβ⟩ := ih _ (hn ▸ Finite.card_subtype_lt (x := x.1) (p := fun s => s ≠ x.1)
          fun h => h rfl) (PairCancel.cancel x hx) rfl
        exact exists_isColouring_of_cancel x hx hβ
      · exact exists_isColouring_of_reduced fun x => Bool.eq_not.2 fun e => h ⟨x, e⟩
  exact ⟨⟨S, Sum.elim (fun _ => true) β, hβ.1, hβ.2⟩, rfl⟩

end DiscCob

end FurtherTheory

end
