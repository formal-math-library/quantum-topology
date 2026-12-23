/-
The unit laws of a system of pieces with idempotent units.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.Coherence

/-!
# Unit laws from idempotent units

When the spaces of the identity sentences are spanned by their vectors, gluing the vector at an end
is onto.  If the action respects gluing and regrouping and the vector is idempotent, gluing it,
followed by the unit symbol of composition, is moreover idempotent, hence the identity.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.PieceSystem.rightUnitComp_of_idempotent`,
  `PieceSystem.leftUnitComp_of_idempotent`: **the unit laws.**
-/

universe v u

open CategoryTheory Bicategory TensorProduct

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {I : Type u} {k : Type*} [CommRing k]
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}

namespace PieceSystem

variable {S : PieceSystem.{v} I k G₂} (hspan : S.IsSpanned) {a b : FreeMonoidalCategory G₀}
  (f : BinarySentence G₁ a b) (X : WordColour I a) (Y : WordColour I b)

include hspan

/-- Gluing the vector of the source identity reaches every vector. -/
theorem exists_glue_id_right_eq (w : S.space (f.comp (BinarySentence.id a)) X Y) :
    ∃ v, S.glue f (BinarySentence.id a) X X Y (S.symVec (.id a) X) v = w := by
  classical
  obtain ⟨x, rfl⟩ := (S.bijective_glue f (BinarySentence.id a) X Y).2 w
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, by simp⟩
  | of z t =>
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul p q =>
      rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof, TensorProduct.lift.tmul]
      rcases eq_or_ne (symbolPerm (.id a) X) z with rfl | hne
      · obtain ⟨c, rfl⟩ := hspan.sym_eq_smul (.id a) X p
        exact ⟨c • q,
          (map_smul (S.glue f (BinarySentence.id a) X X Y (S.symVec (.id a) X)) c q).trans
            (LinearMap.congr_fun (map_smul (S.glue f (BinarySentence.id a) X X Y) c
              (S.symVec (.id a) X)).symm q)⟩
      · exact ⟨0, by rw [hspan.sym_eq_zero (.id a) X z p hne]; simp⟩
    | add t t' ht ht' =>
      obtain ⟨v, hv⟩ := ht
      obtain ⟨v', hv'⟩ := ht'
      exact ⟨v + v', by rw [map_add, hv, hv', map_add, map_add]⟩
  | add x y hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨v', hv'⟩ := hy
    exact ⟨v + v', by rw [map_add, hv, hv', map_add]⟩

/-- Gluing the vector of the target identity reaches every vector. -/
theorem exists_glue_id_left_eq (w : S.space ((BinarySentence.id b).comp f) X Y) :
    ∃ v, S.glue (BinarySentence.id b) f X Y Y v (S.symVec (.id b) Y) = w := by
  classical
  obtain ⟨x, rfl⟩ := (S.bijective_glue (BinarySentence.id b) f X Y).2 w
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, by simp only [map_zero]; rfl⟩
  | of z t =>
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp only [map_zero]; rfl⟩
    | tmul p q =>
      rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof, TensorProduct.lift.tmul]
      rcases eq_or_ne (symbolPerm (.id b) z) Y with rfl | hne
      · obtain ⟨c, rfl⟩ := hspan.sym_eq_smul (.id b) z q
        exact ⟨c • p,
          (LinearMap.congr_fun (map_smul (S.glue (BinarySentence.id b) f X z z) c p)
            (S.symVec (.id b) z)).trans
            (map_smul (S.glue (BinarySentence.id b) f X z z p) c (S.symVec (.id b) z)).symm⟩
      · exact ⟨0, by rw [hspan.sym_eq_zero (.id b) z Y q hne]; simp only [map_zero]; rfl⟩
    | add t t' ht ht' =>
      obtain ⟨v, hv⟩ := ht
      obtain ⟨v', hv'⟩ := ht'
      exact ⟨v + v', by rw [map_add]; exact (congrArg₂ (· + ·) hv hv').trans (by simp [map_add])⟩
  | add x y hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨v', hv'⟩ := hy
    exact ⟨v + v', by rw [map_add]; exact (congrArg₂ (· + ·) hv hv').trans (by simp [map_add])⟩

variable
  (hinv : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) (X : WordColour I a) (Y : WordColour I b)
    (v : S.space g X Y), S.act (.ofSym x) X Y (S.act (.ofSymInv x) X Y v) = v)
  (hid : ∀ {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b) (X : WordColour I a)
    (Y : WordColour I b) (v : S.space f X Y), S.act (.ofSym (.id f)) X Y v = v)
  (hhcomp : ∀ {a b c : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ b c}
    {f' g' : BinarySentence G₁ a b} (p : Paragraph G₂ f g) (p' : Paragraph G₂ f' g')
    (X : WordColour I a) (z : WordColour I b) (Y : WordColour I c) (v : S.space f' X z)
    (w : S.space f z Y),
    S.act (p.hcomp p') X Y (S.glue f f' X z Y v w) =
      S.glue g g' X z Y (S.act p' X z v) (S.act p z Y w))
  (hassoc : ∀ {a b c d : FreeMonoidalCategory G₀} (f : BinarySentence G₁ c d)
    (f' : BinarySentence G₁ b c) (f'' : BinarySentence G₁ a b) (X : WordColour I a)
    (y : WordColour I b) (z : WordColour I c) (Y : WordColour I d) (r : S.space f'' X y)
    (v : S.space f' y z) (w : S.space f z Y),
    S.act (.ofSym (.assocComp f f' f'')) X Y
        (S.glue (f.comp f') f'' X y Y r (S.glue f f' y z Y v w)) =
      S.glue f (f'.comp f'') X z Y (S.glue f' f'' X y z r v) w)

include hinv hid hhcomp hassoc

/-- **The right unit law**: from the triangle of the action and an idempotent unit. -/
theorem rightUnitComp_of_idempotent
    (htri : ∀ v, S.act ((Paragraph.ofSym (.rightUnitComp f)).hcomp
        (Paragraph.idCell (BinarySentence.id a))) X Y v =
      S.act ((Paragraph.idCell f).hcomp (Paragraph.ofSym
        (.leftUnitComp (BinarySentence.id a)))) X Y
        (S.act (.ofSym (.assocComp f (BinarySentence.id a) (BinarySentence.id a))) X Y v))
    (hunit : S.act (.ofSym (.leftUnitComp (BinarySentence.id a))) X X
        (S.glue (BinarySentence.id a) (BinarySentence.id a) X X X (S.symVec (.id a) X)
          (S.symVec (.id a) X)) = S.symVec (.id a) X)
    (v : S.space f X Y) :
    S.act (.ofSym (.rightUnitComp f)) X Y
      (S.glue f (BinarySentence.id a) X X Y (S.symVec (.id a) X) v) = v := by
  obtain ⟨t, ht⟩ := exists_glue_id_right_eq hspan f X Y
    (S.act (.ofSymInv (.rightUnitComp f)) X Y v)
  obtain rfl : S.act (.ofSym (.rightUnitComp f)) X Y
      (S.glue f (BinarySentence.id a) X X Y (S.symVec (.id a) X) t) = v := by
    rw [ht, hinv]
  refine congrArg (S.act (.ofSym (.rightUnitComp f)) X Y) ?_
  have h := hhcomp (Paragraph.ofSym (.rightUnitComp f)) (Paragraph.idCell (BinarySentence.id a))
    X X Y (S.symVec (.id a) X) (S.glue f (BinarySentence.id a) X X Y (S.symVec (.id a) X) t)
  refine Eq.trans (congrArg (fun p : S.space (BinarySentence.id a) X X =>
    S.glue f (BinarySentence.id a) X X Y p _) (hid _ X X (S.symVec (.id a) X)).symm) ?_
  refine h.symm.trans ((htri _).trans ?_)
  refine (congrArg (S.act _ X Y) (hassoc f (BinarySentence.id a) (BinarySentence.id a) X X X Y
    (S.symVec (.id a) X) (S.symVec (.id a) X) t)).trans ?_
  exact (hhcomp _ _ X X Y _ t).trans
    (congrArg₂ (fun p q => S.glue f (BinarySentence.id a) X X Y p q) hunit (hid f X Y t))

/-- **The left unit law**: from the triangle of the action and an idempotent unit. -/
theorem leftUnitComp_of_idempotent
    (htri : ∀ v, S.act ((Paragraph.idCell (BinarySentence.id b)).hcomp
        (Paragraph.ofSym (.leftUnitComp f))) X Y
        (S.act (.ofSym (.assocComp (BinarySentence.id b) (BinarySentence.id b) f)) X Y v) =
      S.act ((Paragraph.ofSym (.rightUnitComp (BinarySentence.id b))).hcomp
        (Paragraph.idCell f)) X Y v)
    (hunit : S.act (.ofSym (.rightUnitComp (BinarySentence.id b))) Y Y
        (S.glue (BinarySentence.id b) (BinarySentence.id b) Y Y Y (S.symVec (.id b) Y)
          (S.symVec (.id b) Y)) = S.symVec (.id b) Y)
    (v : S.space f X Y) :
    S.act (.ofSym (.leftUnitComp f)) X Y
      (S.glue (BinarySentence.id b) f X Y Y v (S.symVec (.id b) Y)) = v := by
  obtain ⟨t, ht⟩ := exists_glue_id_left_eq hspan f X Y
    (S.act (.ofSymInv (.leftUnitComp f)) X Y v)
  obtain rfl : S.act (.ofSym (.leftUnitComp f)) X Y
      (S.glue (BinarySentence.id b) f X Y Y t (S.symVec (.id b) Y)) = v := by
    rw [ht, hinv]
  refine congrArg (S.act (.ofSym (.leftUnitComp f)) X Y) ?_
  have h := htri (S.glue ((BinarySentence.id b).comp (BinarySentence.id b)) f X Y Y t
    (S.glue (BinarySentence.id b) (BinarySentence.id b) Y Y Y (S.symVec (.id b) Y)
      (S.symVec (.id b) Y)))
  have hl := (congrArg (S.act _ X Y) (hassoc (BinarySentence.id b) (BinarySentence.id b) f
    X Y Y Y t (S.symVec (.id b) Y) (S.symVec (.id b) Y))).trans
    (hhcomp (Paragraph.idCell (BinarySentence.id b)) (Paragraph.ofSym (.leftUnitComp f)) X Y Y
      (S.glue (BinarySentence.id b) f X Y Y t (S.symVec (.id b) Y)) (S.symVec (.id b) Y))
  refine Eq.trans (congrArg (fun p : S.space (BinarySentence.id b) Y Y =>
    S.glue (BinarySentence.id b) f X Y Y _ p) (hid _ Y Y (S.symVec (.id b) Y)).symm) ?_
  refine hl.symm.trans (h.trans ((hhcomp _ _ X Y Y t _).trans ?_))
  exact congrArg₂ (fun p q => S.glue (BinarySentence.id b) f X Y Y p q) (hid f X Y t) hunit

end PieceSystem

end ShortProofs.TuraevViroExtended.Pieces

end
