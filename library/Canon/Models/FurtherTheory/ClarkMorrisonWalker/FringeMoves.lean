/-
Fringe moves between disoriented cobordisms, and the heights that they keep.
-/
import Canon.ClarkMorrisonWalker.Category
import Canon.Lemmas.ClarkMorrisonWalker.Components

/-!
# Fringe moves

A fringe move exchanges two pictures in a ball: a small closed seam and the disc without it, or two
seams with fringes facing each other and their reconnection.  Two cobordisms are related if a
sequence of such exchanges leads from one to the other.

A height on a surface is a function on its regions that is one more on the side of the fringe of
each seam; so the seams are where it jumps, and the cocycle that they define is its coboundary.
Fringe moves keep the values that heights can have along the ends, and the Euler characteristic.

## Main definitions and results

* `FurtherTheory.Fringe.Pair`, `Fringe.Move`, `Fringe.Related`: the moves.
* `FurtherTheory.Fringe.IsHeight`, `Fringe.HasHeight`: heights.
* `FurtherTheory.Fringe.cobordismHasHeight_iff`, `Fringe.cobordismEuler_eq`: what the moves keep.
* `FurtherTheory.Fringe.Pair.related`: surfaces that differ by the pictures of a move.
-/

noncomputable section

open CategoryTheory Sum Relation ClarkMorrisonWalker LocalPicture

namespace FurtherTheory.Fringe

variable {S T U M : DisorientedSmoothing}

/-! ### Fringe moves -/

/-- The pictures that a fringe move exchanges in a ball: a small closed seam and the disc without
it, or two seams with fringes facing each other and their reconnection. -/
inductive Pair : ∀ {M : DisorientedSmoothing},
    DisorientedSurface M DisorientedSmoothing.empty →
      DisorientedSurface M DisorientedSmoothing.empty → Prop
  | seamDisc (inward : Bool) : Pair (seamDisc inward) disc
  | turn : Pair facingSeams turnedSeams

/-- A **fringe move**: one picture of a pair replaced by the other, beside further curves and
between any two cobordisms. -/
def Move (f g : DisorientedCobordism S T) : Prop :=
  ∃ (U M : DisorientedSmoothing) (P Q : DisorientedSurface M DisorientedSmoothing.empty)
    (a : DisorientedCobordism S (U.disjointUnion M)) (b : DisorientedCobordism U T),
    Pair P Q ∧ f = a.comp ((DisorientedCobordism.mk (P.insertPicture U)).comp b) ∧
      g = a.comp ((DisorientedCobordism.mk (Q.insertPicture U)).comp b)

/-- Two cobordisms are **related by fringe moves** if a sequence of them, forwards or backwards,
leads from one to the other. -/
def Related : DisorientedCobordism S T → DisorientedCobordism S T → Prop :=
  EqvGen Move

/-- Gluing cobordisms is associative. -/
theorem cobordism_comp_assoc {V : DisorientedSmoothing} (f : DisorientedCobordism S T)
    (g : DisorientedCobordism T U) (h : DisorientedCobordism U V) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  DisorientedCobordism.category.assoc f g h

/-- Related cobordisms stay so if a third is glued below. -/
theorem Related.comp_left (a : DisorientedCobordism S T) {f g : DisorientedCobordism T U}
    (h : Related f g) : Related (a.comp f) (a.comp g) := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  | rel f g h =>
    obtain ⟨V, M, P, Q, x, y, hPQ, rfl, rfl⟩ := h
    exact .rel _ _ ⟨V, M, P, Q, a.comp x, y, hPQ, (cobordism_comp_assoc _ _ _).symm,
      (cobordism_comp_assoc _ _ _).symm⟩

/-- Related cobordisms stay so if a third is glued on top. -/
theorem Related.comp_right {f g : DisorientedCobordism S T} (h : Related f g)
    (a : DisorientedCobordism T U) : Related (f.comp a) (g.comp a) := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  | rel f g h =>
    obtain ⟨V, M, P, Q, x, y, hPQ, rfl, rfl⟩ := h
    refine .rel _ _ ⟨V, M, P, Q, x, y.comp a, hPQ, ?_, ?_⟩ <;>
      rw [cobordism_comp_assoc, cobordism_comp_assoc]

/-! ### Heights -/

variable {A : Type} [AddCommGroupWithOne A]

/-- A **height** on a surface: a function on the regions that is one more on the side of the fringe
of each seam. -/
def IsHeight (Y : DisorientedSurface S T) (h : Y.Region → A) : Prop :=
  ∀ z, h (Y.regionOf (inr (inr (z, true)))) = h (Y.regionOf (inr (inr (z, false)))) + 1

/-- A surface has a height with the given values along its ends. -/
def HasHeight (Y : DisorientedSurface S T) (a : S.Circle ⊕ S.Mark × Bool → A)
    (b : T.Circle ⊕ T.Mark × Bool → A) : Prop :=
  ∃ h : Y.Region → A, IsHeight Y h ∧
    ((∀ c, h (Y.regionOf (inl c)) = a (inl c)) ∧
      ∀ m i, h (Y.regionOf (sidePiece Y.seamOf (inl m) i)) = a (inr (m, i))) ∧
    (∀ c, h (Y.regionOf (inr (inl c))) = b (inl c)) ∧
      ∀ m i, h (Y.regionOf (sidePiece Y.seamOf (inr m) i)) = b (inr (m, i))

/-- Homeomorphic surfaces have the same heights. -/
theorem HasHeight.congr {Y Y' : DisorientedSurface S T} (h : Y.IsHomeomorphic Y')
    {a : S.Circle ⊕ S.Mark × Bool → A} {b : T.Circle ⊕ T.Mark × Bool → A}
    (hY : HasHeight Y a b) : HasHeight Y' a b := by
  obtain ⟨eZ, eR, hz, hp, -, -⟩ := h.symm
  obtain ⟨h, h₁, ⟨h₂, h₃⟩, h₄, h₅⟩ := hY
  refine ⟨fun r => h (eR r), fun z => ?_, ⟨fun c => ?_, fun m i => ?_⟩, fun c => ?_, fun m i => ?_⟩
  · exact (congrArg h (hp _)).trans
      ((h₁ _).trans (congrArg (h · + 1) (hp (inr (inr (z, false))))).symm)
  · exact (congrArg h (hp _)).trans (h₂ c)
  · refine (congrArg h (hp _)).trans (Eq.trans ?_ (h₃ m i))
    simp [sidePiece, hz]
  · exact (congrArg h (hp _)).trans (h₄ c)
  · refine (congrArg h (hp _)).trans (Eq.trans ?_ (h₅ m i))
    simp [sidePiece, hz]

/-- Heights of a glued surface are heights of the pieces that agree where they meet. -/
theorem hasHeight_comp_iff {f : DisorientedSurface S T} {g : DisorientedSurface T U}
    {a : S.Circle ⊕ S.Mark × Bool → A} {c : U.Circle ⊕ U.Mark × Bool → A} :
    HasHeight (f.comp g) a c ↔ ∃ b, HasHeight f a b ∧ HasHeight g b c := by
  constructor
  · rintro ⟨h, h₁, ⟨h₂, h₃⟩, h₄, h₅⟩
    refine ⟨Sum.elim (fun x => h (Quot.mk _ (inl (f.regionOf (inr (inl x))))))
      fun x => h (Quot.mk _ (inl (f.regionOf (sidePiece f.seamOf (inr x.1) x.2)))),
      ⟨fun r => h (Quot.mk _ (inl r)), fun z => h₁ (Quot.mk _ (inl z)), ⟨h₂, h₃⟩, fun _ => rfl,
        fun _ _ => rfl⟩, fun r => h (Quot.mk _ (inr r)), fun z => h₁ (Quot.mk _ (inr z)),
        ⟨fun x => ?_, fun m i => ?_⟩, h₄, h₅⟩
    · exact congrArg h (Quot.sound (.inl ⟨x, rfl, rfl⟩)).symm
    · exact congrArg h (Quot.sound (.inr ⟨m, i, rfl, rfl⟩)).symm
  · rintro ⟨b, ⟨h, h₁, ⟨h₂, h₃⟩, h₄, h₅⟩, h', h₁', ⟨h₂', h₃'⟩, h₄', h₅'⟩
    let k : Quot (f.RegionJoined g) → A := Quot.lift (Sum.elim h h') (by
      rintro _ _ (⟨x, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
      exacts [(h₄ x).trans (h₂' x).symm, (h₅ m i).trans (h₃' m i).symm])
    exact ⟨k, fun z => by
      induction z using Quot.ind with
      | _ z => rcases z with z | z; exacts [h₁ z, h₁' z], ⟨h₂, h₃⟩, h₄', h₅'⟩

/-- Heights of a picture beside a product are heights of both. -/
theorem hasHeight_insertPicture_iff (P : DisorientedSurface M DisorientedSmoothing.empty)
    {a : (U.disjointUnion M).Circle ⊕ (U.disjointUnion M).Mark × Bool → A}
    {b : U.Circle ⊕ U.Mark × Bool → A} :
    HasHeight (P.insertPicture U) a b ↔
      HasHeight (DisorientedSurface.product U)
        (a ∘ Sum.map inl (Prod.map (Sum.map inl inl) id)) b ∧
      HasHeight P (a ∘ Sum.map inr (Prod.map (Sum.map inr inr) id))
        (Sum.elim PEmpty.elim fun x => x.1.elim PEmpty.elim PEmpty.elim) := by
  constructor
  · rintro ⟨h, h₁, ⟨h₂, h₃⟩, h₄, h₅⟩
    refine ⟨⟨fun r => h (inl r), fun z => h₁ (inl z), ⟨fun c => h₂ (inl c), fun m i => ?_⟩,
      h₄, h₅⟩, fun r => h (inr r), fun z => h₁ (inr z), ⟨fun c => h₂ (inr c), fun m i => ?_⟩,
      fun c => c.elim, fun m => m.elim PEmpty.elim PEmpty.elim⟩
    · rcases m with m | m
      exacts [h₃ (inl (inl m)) i, h₃ (inr (inl m)) i]
    · rcases m with m | m
      exacts [h₃ (inl (inr m)) i, h₃ (inr (inr m)) i]
  · rintro ⟨⟨h, h₁, ⟨h₂, h₃⟩, h₄, h₅⟩, h', h₁', ⟨h₂', h₃'⟩, -, -⟩
    refine ⟨Sum.elim h h', ?_, ⟨?_, ?_⟩, h₄, h₅⟩
    · rintro (z | z)
      exacts [h₁ z, h₁' z]
    · rintro (c | c)
      exacts [h₂ c, h₂' c]
    · rintro ((m | m) | (m | m)) i
      exacts [h₃ (inl m) i, h₃' (inl m) i, h₃ (inr m) i, h₃' (inr m) i]

/-- The pictures of a fringe move have the same heights. -/
theorem hasHeight_iff_of_pair {P Q : DisorientedSurface M DisorientedSmoothing.empty}
    (h : Pair P Q) {a : M.Circle ⊕ M.Mark × Bool → A}
    {b : DisorientedSmoothing.empty.Circle ⊕ DisorientedSmoothing.empty.Mark × Bool → A} :
    HasHeight P a b ↔ HasHeight Q a b := by
  cases h with
  | seamDisc inward =>
    refine iff_of_true ⟨fun r : Bool => a (inl ()) + bif r then (bif inward then 1 else -1) else 0,
      fun z => ?_, ⟨fun c => ?_, fun m => ?_⟩, fun c => c.elim, fun m => ?_⟩
        ⟨fun _ => a (inl ()), fun z => z.elim, ⟨fun c => rfl, fun m => ?_⟩, fun c => c.elim,
          fun m => ?_⟩
    · cases inward <;> simp [seamDisc, seamDiscPiece]
    · exact add_zero (a (inl ()))
    all_goals exact m.elim PEmpty.elim PEmpty.elim
  | turn =>
    constructor
    · rintro ⟨h, h₁, ⟨-, h₃⟩, -, -⟩
      have hz : ∀ z, h (some z) = h none - 1 := fun z => eq_sub_of_add_eq (h₁ z).symm
      refine ⟨fun r => r.elim (h none - 1) fun _ => h none, fun z => ?_, ⟨fun c => c.elim,
        fun m i => (h₃ m i).symm.trans ?_ |>.symm⟩, fun c => c.elim,
        fun m => m.elim PEmpty.elim PEmpty.elim⟩
      · exact (sub_add_cancel _ _).symm
      · cases i
        exacts [hz _, rfl]
    · rintro ⟨h, h₁, ⟨-, h₃⟩, -, -⟩
      have hz : ∀ z, h (some z) = h none + 1 := h₁
      refine ⟨fun r => r.elim (h none + 1) fun _ => h none, fun z => rfl, ⟨fun c => c.elim,
        fun m i => (h₃ m i).symm.trans ?_ |>.symm⟩, fun c => c.elim,
        fun m => m.elim PEmpty.elim PEmpty.elim⟩
      cases i
      exacts [rfl, hz _]

/-- Heights do not depend on the surface that represents a cobordism. -/
theorem hasHeight_congr_iff {Y Y' : DisorientedSurface S T} (h : Y.IsHomeomorphic Y')
    {a : S.Circle ⊕ S.Mark × Bool → A} {b : T.Circle ⊕ T.Mark × Bool → A} :
    HasHeight Y a b ↔ HasHeight Y' a b :=
  ⟨.congr h, .congr h.symm⟩

/-- A cobordism has heights with the given values along its ends if its surfaces do. -/
def CobordismHasHeight (f : DisorientedCobordism S T) (a : S.Circle ⊕ S.Mark × Bool → A)
    (b : T.Circle ⊕ T.Mark × Bool → A) : Prop :=
  Quotient.lift (fun Y => HasHeight Y a b) (fun _ _ h => propext (hasHeight_congr_iff h)) f

/-- Heights of a composite are heights of the parts that agree where they meet. -/
theorem cobordismHasHeight_comp_iff {f : DisorientedCobordism S T} {g : DisorientedCobordism T U}
    {a : S.Circle ⊕ S.Mark × Bool → A} {c : U.Circle ⊕ U.Mark × Bool → A} :
    CobordismHasHeight (f.comp g) a c ↔
      ∃ b, CobordismHasHeight f a b ∧ CobordismHasHeight g b c :=
  Quotient.inductionOn₂ f g fun _ _ => hasHeight_comp_iff

/-- **Fringe moves keep heights**, and so the class of the seams in the cohomology of the surface
relative to its boundary. -/
theorem cobordismHasHeight_iff {f g : DisorientedCobordism S T} (h : Related f g)
    {a : S.Circle ⊕ S.Mark × Bool → A} {b : T.Circle ⊕ T.Mark × Bool → A} :
    CobordismHasHeight f a b ↔ CobordismHasHeight g a b := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel f g h =>
    obtain ⟨U, M, P, Q, x, y, hPQ, rfl, rfl⟩ := h
    have key : ∀ b c, HasHeight (A := A) (P.insertPicture U) b c ↔
        HasHeight (Q.insertPicture U) b c := fun b c =>
      (hasHeight_insertPicture_iff P).trans ((and_congr_right fun _ =>
        hasHeight_iff_of_pair hPQ).trans (hasHeight_insertPicture_iff Q).symm)
    replace key : ∀ b c, CobordismHasHeight (DisorientedCobordism.mk (P.insertPicture U)) b c ↔
        CobordismHasHeight (DisorientedCobordism.mk (Q.insertPicture U)) b c := key
    simp only [cobordismHasHeight_comp_iff, key]

/-- A picture beside further curves, glued on a surface, as a composite. -/
theorem mk_eq_comp {P : DisorientedSurface M DisorientedSmoothing.empty}
    {Y : DisorientedSurface S T} {X : DisorientedSurface S (T.disjointUnion M)}
    (hY : (X.comp (P.insertPicture T)).IsHomeomorphic Y) :
    DisorientedCobordism.mk Y = (DisorientedCobordism.mk X).comp
      ((DisorientedCobordism.mk (P.insertPicture T)).comp
        (DisorientedCobordism.mk (DisorientedSurface.product T))) := by
  have h : (DisorientedCobordism.mk (P.insertPicture T)).comp
      (DisorientedCobordism.mk (DisorientedSurface.product T)) =
        DisorientedCobordism.mk (P.insertPicture T) := Quotient.sound (surface_comp_product _)
  rw [h]
  exact (Quotient.sound hY).symm

/-- Surfaces that differ by the pictures of a fringe move are related. -/
theorem Pair.related {P Q : DisorientedSurface M DisorientedSmoothing.empty}
    (h : Pair P Q) {Y Y' : DisorientedSurface S T}
    {X : DisorientedSurface S (T.disjointUnion M)}
    (hY : (X.comp (P.insertPicture T)).IsHomeomorphic Y)
    (hY' : (X.comp (Q.insertPicture T)).IsHomeomorphic Y') :
    Related (DisorientedCobordism.mk Y) (DisorientedCobordism.mk Y') :=
  .rel _ _ ⟨T, M, P, Q, _, _, h, mk_eq_comp hY, mk_eq_comp hY'⟩

/-- The pictures of a fringe move have the same Euler characteristic. -/
theorem Pair.eulerChar_eq {P Q : DisorientedSurface M DisorientedSmoothing.empty}
    (h : Pair P Q) : P.eulerChar = Q.eulerChar := by
  cases h with
  | seamDisc inward =>
    refine congrArg (· - _) ?_
    show ∑ᶠ r : Bool, (if r then (1 : ℤ) else 0) = ∑ᶠ _ : Unit, 1
    simp [finsum_eq_sum_of_fintype]
  | turn => rfl

/-- The Euler characteristic of a cobordism. -/
def cobordismEuler (f : DisorientedCobordism S T) : ℤ :=
  Quotient.lift DisorientedSurface.eulerChar
    (fun _ _ h => DisorientedSurface.IsHomeomorphic.eulerChar_eq h) f

/-- **Fringe moves keep the Euler characteristic.** -/
theorem cobordismEuler_eq {f g : DisorientedCobordism S T} (h : Related f g) :
    cobordismEuler f = cobordismEuler g := by
  have hc : ∀ {S T U : DisorientedSmoothing} (f : DisorientedCobordism S T)
      (g : DisorientedCobordism T U), cobordismEuler (f.comp g) =
        cobordismEuler f + cobordismEuler g := fun f g =>
    Quotient.inductionOn₂ f g fun f g => f.eulerChar_comp g
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel f g h =>
    obtain ⟨U, M, P, Q, x, y, hPQ, rfl, rfl⟩ := h
    rw [hc, hc, hc, hc]
    refine congrArg (fun n : ℤ => _ + (n + _)) ?_
    show (P.insertPicture U).eulerChar = (Q.insertPicture U).eulerChar
    rw [DisorientedSurface.eulerChar_insertPicture, DisorientedSurface.eulerChar_insertPicture,
      hPQ.eulerChar_eq]

end FurtherTheory.Fringe
