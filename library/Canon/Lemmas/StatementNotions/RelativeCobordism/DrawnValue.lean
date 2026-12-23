/-
The framed tangles that a diagram of a Kirby tangle draws are the arrows of its value.
-/
import Canon.Lemmas.StatementNotions.RelativeCobordism.BraidedQuotient
import Canon.Lemmas.StatementNotions.RelativeCobordism.DirectedStrands
import Canon.Lemmas.Tangle.Ribbon.FTRibbon
import Canon.Lemmas.Tangle.Ribbon.Realisation
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawsClass

/-!
# Drawn classes as values

The ribbon category presented by crossings, cups and caps and its quotients are categories of words
in the two directions of a strand.  So a diagram of a Kirby tangle has a value in the category of
families of arrows of each of them, and the arrows of this value are the classes of the framed
tangles that the diagram draws.

## Main definitions

* `StatementNotions.quotientClass`: the class of a framed tangle in a quotient.

## Main results

* `StatementNotions.DrawsClass.mem_value`, `StatementNotions.drawsValue`: the arrows of the value are the
  drawn classes.
-/

open CategoryTheory MonoidalCategory Pivotal

noncomputable section

namespace TangleB.RibbonCat

variable (r : HomRel RibbonCat)

/-- The quotients of the presented ribbon category are categories of words. -/
instance : WordCategory (MonoidalQuotient r) where
  length X := List.length (α := Bool) X
  length_unit := rfl
  length_tensor X Y := List.length_append (as := (X : List Bool))
  eq_unit h := List.eq_nil_of_length_eq_zero h
  exists_tensor {X m n} h :=
    have h' : ∀ {l : List Bool}, l.length = m + n → (l.take m).length = m ∧ (l.drop m).length = n :=
      fun h => by simp [h]
    ⟨List.take (α := Bool) m X, List.drop (α := Bool) m X, (h' h).1, (h' h).2,
      List.take_append_drop (α := Bool) m X⟩
  tensor_injective h e := List.append_inj e h
  isIdentity_associator X Y Z := ⟨List.append_assoc (α := Bool) X Y Z,
    (congrArg (MonoidalQuotient.functor r).map (associator_hom_eq X.as Y.as Z.as)).trans
      (eqToHom_map (MonoidalQuotient.functor r) _)⟩
  isIdentity_leftUnitor X := ⟨rfl,
    (congrArg (MonoidalQuotient.functor r).map (leftUnitor_hom_eq X.as)).trans
      (CategoryTheory.Functor.map_id _ _)⟩
  isIdentity_rightUnitor X := ⟨List.append_nil (α := Bool) X,
    (congrArg (MonoidalQuotient.functor r).map (rightUnitor_hom_eq X.as)).trans
      (eqToHom_map (MonoidalQuotient.functor r) _)⟩

open StrandCategory

/-- The letters of these words are the directions of a strand. -/
instance : StrandCategory (MonoidalQuotient r) where
  strand s := (MonoidalQuotient.functor r).obj (pt s)
  length_strand _ := rfl
  exists_strand h := (List.length_eq_one_iff (α := Bool).1 h).imp fun _ h => h.symm
  strand_injective _ _ h := List.head_eq_of_cons_eq h
  pairing s := @MonoidalQuotient.exactPairing _ _ _ r (pt s) (pt !s) (pairing s)

theorem rightPartialTrace_strand {V W : RibbonCat} (s : Bool) (f : V ⊗ pt s ⟶ W ⊗ pt s) :
    rightPartialTrace (strand s : MonoidalQuotient r) (strand !s)
      ((MonoidalQuotient.functor r).map f) = (MonoidalQuotient.functor r).map
        (@rightPartialTrace _ _ _ (pt s) (pt !s) (pairing s) (pairing' s) _ _ f) := by
  cases s <;> rfl

/-- The twist of a strand is its curl. -/
theorem twist_strand (s : Bool) : (MonoidalQuotient.twist r twist).hom.app (strand s) =
    rightPartialTrace (strand s : MonoidalQuotient r) (strand !s) (β_ _ _).hom := by
  refine Eq.trans ?_ (rightPartialTrace_strand r s (β_ (pt s) (pt s)).hom).symm
  rw [← curlR_true]
  exact congrArg (MonoidalQuotient.functor r).map ((twist_hom_app (pt s)).trans (twistApp_pt s))

/-- The curls of a strand on its two sides agree. -/
theorem curl_strand (s : Bool) :
    rightPartialTrace (strand s : MonoidalQuotient r) (strand !s) (β_ _ _).hom =
      leftPartialTrace (strand s : MonoidalQuotient r) (strand !s) (β_ _ _).hom := by
  have h := congrArg (MonoidalQuotient.functor r).map (curlL_pos s)
  rw [curlR_true, curlL_true] at h
  cases s <;> exact h.symm

end TangleB.RibbonCat

namespace TangleB.FT

theorem wordFunctor_map_tensorHom {v w v' w' : FT} (F : v ⟶ w) (G : v' ⟶ w') :
    wordFunctor.map (F ⊗ₘ G) = (wordFunctor.map F ⊗ₘ wordFunctor.map G) :=
  (wordFunctor_map_eq_iff _ _).2 ((classFunctor_map_tensorHom _ _).trans
    (congrArg₂ (· ⊗ₘ ·) (classFunctor_map_wordFunctor_map F) (classFunctor_map_wordFunctor_map G)))

theorem wordFunctor_mapIso_braiding (v w : List Bool) : wordFunctor.mapIso (β_ (of v) (of w)) =
    β_ (RibbonCat.ofList v) (RibbonCat.ofList w) :=
  Iso.ext ((wordFunctor_map_eq_iff _ _).2 (classFunctor_map_braiding_hom v w))

end TangleB.FT

namespace StatementNotions

open TangleB Kirby WordCategory

variable (r : HomRel RibbonCat)

/-- The class of a framed tangle in a quotient of the presented ribbon category. -/
def quotientClass {v w : FT} (F : v ⟶ w) : Arrow (MonoidalQuotient r) :=
  Arrow.mk ((MonoidalQuotient.functor r).map (FT.wordFunctor.map F))

variable {r}

theorem quotientClass_eq_mk {v w : FT} {F : v ⟶ w}
    {G : FT.wordFunctor.obj v ⟶ FT.wordFunctor.obj w} (h : FT.wordFunctor.map F = G) :
    quotientClass r F = Arrow.mk ((MonoidalQuotient.functor r).map G) :=
  congrArg (fun f => Arrow.mk ((MonoidalQuotient.functor r).map f)) h

/-- The classes that a diagram draws are arrows of its value. -/
theorem DrawsClass.mem_value {a b : ℕ} {D : KirbyDiagram a b} {v w : FT} {F : v ⟶ w}
    (h : DrawsClass D F) :
    quotientClass r F ∈ Ends.val (Ends.value (MonoidalQuotient r) D) := by
  induction h with
  | id v => exact ⟨v, rfl, (quotientClass_eq_mk (FT.wordFunctor.map_id _)).symm⟩
  | comp _ _ ih ih' =>
    exact ⟨_, _, _, _, _, ih, ih', (quotientClass_eq_mk (FT.wordFunctor.map_comp _ _)).symm⟩
  | tensor _ _ ih ih' =>
    exact ⟨_, _, _, _, _, _, ih, ih', (quotientClass_eq_mk (FT.wordFunctor_map_tensorHom _ _)).symm⟩
  | crossing v w => exact ⟨v, w, rfl, rfl,
      (quotientClass_eq_mk (congrArg Iso.hom (FT.wordFunctor_mapIso_braiding v w))).symm⟩
  | crossingInv v w => exact ⟨v, w, rfl, rfl,
      (quotientClass_eq_mk (congrArg Iso.inv (FT.wordFunctor_mapIso_braiding v w))).symm⟩
  | cup s => exact ⟨s,
      (quotientClass_eq_mk ((FT.wordFunctor_map_eq_iff _ _).2 (FT.classFunctor_map_cup s))).symm⟩
  | cap s => exact ⟨s,
      (quotientClass_eq_mk ((FT.wordFunctor_map_eq_iff _ _).2 (FT.classFunctor_map_cap s))).symm⟩
  | ring _ ih => rwa [Ends.value_meridianCircle] at ih

variable (r) in
/-- The diagram draws all arrows of its value. -/
def DrawsValue {a b : ℕ} (D : KirbyDiagram a b) : Prop :=
  ∀ c ∈ Ends.val (Ends.value (MonoidalQuotient r) D),
    ∃ (v w : FT) (F : v ⟶ w), DrawsClass D F ∧ quotientClass r F = c

theorem DrawsValue.comp {a b c : ℕ} {D : KirbyDiagram a b} {E : KirbyDiagram b c}
    (hD : DrawsValue r D) (hE : DrawsValue r E) : DrawsValue r (D.comp E) := by
  rintro _ ⟨X, Y, Z, f, g, hf, hg, rfl⟩
  obtain ⟨u, v, F, hF, e⟩ := hD _ hf
  obtain ⟨v', w, G, hG, e'⟩ := hE _ hg
  obtain rfl : v = v' := (congrArg Comma.right e).trans (congrArg Comma.left e').symm
  cases e
  cases e'
  exact ⟨_, _, _, hF.comp hG, quotientClass_eq_mk (FT.wordFunctor.map_comp _ _)⟩

theorem DrawsValue.tensor {a b c d : ℕ} {D : KirbyDiagram a b} {E : KirbyDiagram c d}
    (hD : DrawsValue r D) (hE : DrawsValue r E) : DrawsValue r (D.tensor E) := by
  rintro _ ⟨X, Y, X', Y', f, g, hf, hg, rfl⟩
  obtain ⟨v, w, F, hF, e⟩ := hD _ hf
  obtain ⟨v', w', G, hG, e'⟩ := hE _ hg
  cases e
  cases e'
  exact ⟨_, _, _, hF.tensor hG, quotientClass_eq_mk (FT.wordFunctor_map_tensorHom _ _)⟩

theorem drawsValue {a b : ℕ} (D : KirbyDiagram a b) : DrawsValue r D := by
  have hid : ∀ n, DrawsValue r (.id n) := fun n => by
    rintro _ ⟨X, rfl, rfl⟩
    exact ⟨_, _, _, DrawsClass.id X, quotientClass_eq_mk (FT.wordFunctor.map_id _)⟩
  have hcross : ∀ m n, DrawsValue r (.crossing m n) := fun m n => by
    rintro _ ⟨X, Y, rfl, rfl, rfl⟩
    exact ⟨_, _, _, DrawsClass.crossing X Y,
      quotientClass_eq_mk (congrArg Iso.hom (FT.wordFunctor_mapIso_braiding X Y))⟩
  have hcup : DrawsValue r .cup := by
    rintro _ ⟨s, rfl⟩
    exact ⟨_, _, _, DrawsClass.cup s,
      quotientClass_eq_mk ((FT.wordFunctor_map_eq_iff _ _).2 (FT.classFunctor_map_cup s))⟩
  have hcap : DrawsValue r .cap := by
    rintro _ ⟨s, rfl⟩
    exact ⟨_, _, _, DrawsClass.cap s,
      quotientClass_eq_mk ((FT.wordFunctor_map_eq_iff _ _).2 (FT.classFunctor_map_cap s))⟩
  induction D with
  | id n => exact hid n
  | comp _ _ ih ih' => exact ih.comp ih'
  | tensor _ _ ih ih' => exact ih.tensor ih'
  | crossing m n => exact hcross m n
  | crossingInv m n =>
    rintro _ ⟨X, Y, rfl, rfl, rfl⟩
    exact ⟨_, _, _, DrawsClass.crossingInv X Y,
      quotientClass_eq_mk (congrArg Iso.inv (FT.wordFunctor_mapIso_braiding X Y))⟩
  | cup => exact hcup
  | cap => exact hcap
  | ring n =>
    intro c hc
    have hs : ∀ {a b : ℕ} (h : a = b), DrawsValue r (KirbyDiagram.strands h) := by
      rintro a _ rfl
      exact hid a
    have h : DrawsValue r (KirbyDiagram.meridianCircle n) :=
      ((((hs _).comp (hcup.tensor (hid n))).comp (hs _)).comp
        (((hid 1).tensor ((hcross 1 n).comp (hcross n 1))).comp (hs _))).comp
          ((hcap.tensor (hid n)).comp (hs _))
    obtain ⟨v, w, F, hF, e⟩ := h c (by rwa [Ends.value_meridianCircle])
    exact ⟨v, w, F, hF.ring, e⟩

end StatementNotions

end
