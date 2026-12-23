/-
Diagrams of 2-handlebodies that draw framed tangles between words of pairs of signs.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PositionWords
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Fullness.Absorbed
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawsClass

/-!
# Drawing the handles

Every morphism of 2-handlebodies is the class of a diagram which draws a framed tangle whose ends
have the signs `+-` on every pair: this holds for the handles, and stacking and juxtaposition keep
it.

## Main definitions and results

* `StatementNotions.DrawsBetween D v w`: the diagram `D` draws a class from the word `v` to `w`.
* `StatementNotions.pairsOf`: the word of pairs of opposite signs.
* `StatementNotions.containsHandles_drawn`: the drawn morphisms contain the handles.
-/

open CategoryTheory MonoidalCategory TangleB Kirby
open Kirby.KirbyTangleCat
open FiniteTypeFoundations (pairSigns)

noncomputable section

namespace StatementNotions

variable {a b c d : ℕ} {u v w v' w' : List Bool}

/-- The diagram `D` draws a class of framed tangles from the word `v` to the word `w`. -/
def DrawsBetween (D : KirbyDiagram a b) (v w : List Bool) : Prop :=
  ∃ F : FT.of v ⟶ FT.of w, DrawsClass D F

namespace DrawsBetween

theorem id (h : v.length = a) : DrawsBetween (KirbyDiagram.id a) v v := by
  subst h
  exact ⟨𝟙 _, .id v⟩

theorem comp {D : KirbyDiagram a b} {E : KirbyDiagram b c} (h : DrawsBetween D u v)
    (h' : DrawsBetween E v w) : DrawsBetween (D.comp E) u w :=
  h.elim fun _ h => h'.elim fun _ h' => ⟨_, h.comp h'⟩

theorem tensor {D : KirbyDiagram a b} {E : KirbyDiagram c d} (h : DrawsBetween D v w)
    (h' : DrawsBetween E v' w') : DrawsBetween (D.tensor E) (v ++ v') (w ++ w') :=
  h.elim fun _ h => h'.elim fun _ h' => ⟨_, h.tensor h'⟩

theorem strands (h : a = b) (hv : v.length = a) :
    DrawsBetween (KirbyDiagram.strands h) v v := by
  subst h
  exact .id hv

theorem crossing (hv : v.length = a) (hw : w.length = b) :
    DrawsBetween (KirbyDiagram.crossing a b) (v ++ w) (w ++ v) := by
  subst hv hw
  exact ⟨_, .crossing v w⟩

theorem crossingInv (hv : v.length = a) (hw : w.length = b) :
    DrawsBetween (KirbyDiagram.crossingInv a b) (w ++ v) (v ++ w) := by
  subst hv hw
  exact ⟨_, .crossingInv v w⟩

theorem bundleCrossing (s : Bool) (hv : v.length = a) (hw : w.length = b) :
    DrawsBetween (KirbyDiagram.bundleCrossing s a b) (v ++ w) (w ++ v) := by
  cases s
  · exact crossingInv hw hv
  · exact crossing hv hw

theorem cup (s : Bool) : DrawsBetween KirbyDiagram.cup [] [s, !s] :=
  ⟨_, .cup s⟩

theorem cap (s : Bool) : DrawsBetween KirbyDiagram.cap [s, !s] [] := by
  have h : DrawsBetween KirbyDiagram.cap [!!s, !s] [] := ⟨_, .cap (!s)⟩
  rwa [Bool.not_not] at h

/-- An undotted circle round strands of any directions. -/
theorem meridianCircle (hv : v.length = a) : DrawsBetween (KirbyDiagram.meridianCircle a) v v := by
  refine ((((strands _ hv).comp (v := v) ?_).comp (strands _ (v := [true, false] ++ v) ?_)).comp
    (((id (v := [true]) rfl).tensor ((crossing (v := [false]) (w := v) rfl hv).comp
      (crossing hv rfl))).comp (strands _ ?_))).comp (v := [true, false] ++ v) ?_
  · exact (cup true).tensor (id hv)
  · simp [hv]; omega
  · simp [hv]; omega
  · exact ((cap true).tensor (id hv)).comp (strands _ (by simp [hv]))

theorem ring (hv : v.length = a) : DrawsBetween (KirbyDiagram.ring a) v v :=
  (meridianCircle hv).elim fun _ h => ⟨_, h.ring⟩

/-- The signs of nested arcs. -/
def nestedSigns (v : List Bool) : List Bool :=
  v ++ (v.map not).reverse

theorem nestedSigns_concat (v : List Bool) (s : Bool) :
    nestedSigns (v ++ [s]) = v ++ [s, !s] ++ (v.map not).reverse := by
  simp [nestedSigns]

/-- Nested minima join opposite signs. -/
theorem nestedCup : ∀ {n : ℕ} {v : List Bool}, v.length = n →
    DrawsBetween (KirbyDiagram.nestedCup n) [] (nestedSigns v)
  | 0, v, h => by
    obtain rfl := List.eq_nil_of_length_eq_zero h
    exact id rfl
  | n + 1, v, h => by
    rcases v.eq_nil_or_concat with rfl | ⟨v, s, rfl⟩
    · simp at h
    rw [List.concat_eq_append, List.length_append, List.length_singleton,
      Nat.add_right_cancel_iff] at h
    rw [List.concat_eq_append, nestedSigns_concat]
    refine ((nestedCup h).comp ?_).comp (strands _ (by simp [h]; omega))
    have := ((id h).tensor (cup s)).tensor (id (a := n) (v := (v.map not).reverse) (by simp [h]))
    rwa [List.append_nil] at this

/-- Nested maxima join opposite signs. -/
theorem nestedCap : ∀ {n : ℕ} {v : List Bool}, v.length = n →
    DrawsBetween (KirbyDiagram.nestedCap n) (nestedSigns v) []
  | 0, v, h => by
    obtain rfl := List.eq_nil_of_length_eq_zero h
    exact id rfl
  | n + 1, v, h => by
    rcases v.eq_nil_or_concat with rfl | ⟨v, s, rfl⟩
    · simp at h
    rw [List.concat_eq_append, List.length_append, List.length_singleton,
      Nat.add_right_cancel_iff] at h
    rw [List.concat_eq_append, nestedSigns_concat]
    refine (strands _ (by simp [h]; omega)).comp (comp ?_ (nestedCap h))
    have := ((id h).tensor (cap s)).tensor (id (a := n) (v := (v.map not).reverse) (by simp [h]))
    rwa [List.append_nil] at this

/-- A curl of a band keeps the directions. -/
theorem bundleKink (s : Bool) (hv : v.length = a) :
    DrawsBetween (KirbyDiagram.bundleKink s a) v v := by
  have h := (id hv).tensor (nestedCup hv)
  have h' := (id hv).tensor (nestedCap hv)
  rw [List.append_nil] at h h'
  have hr : (v.map not).reverse.length = a := by simp [hv]
  rw [nestedSigns, ← List.append_assoc] at h h'
  exact (h.comp (strands _ (by simp [hv]))).comp
    (((bundleCrossing s hv hv).tensor (id hr)).comp ((strands _ (by simp [hv]; omega)).comp h'))

end DrawsBetween

/-- The word of the pairs of opposite signs that begin with the given ones. -/
def pairsOf (l : List Bool) : List Bool :=
  l.flatMap fun s => [s, !s]

theorem drawsBetween_idDiagramOne (s t : Bool) :
    DrawsBetween idDiagramOne [s, !s] [t, !t] := by
  refine .comp (v := [s, !s] ++ [t, !t]) (.tensor (v := [s, !s]) (.id rfl) (.cup t)) ?_
  refine .tensor (v := [s, !s, t]) (w := [t]) (.comp (v := [s] ++ [!s, t]) ?_ ?_) (.id rfl)
  · exact .tensor (v := [s]) (v' := [!s, t]) (.id rfl) (.ring rfl)
  · exact .tensor (v := [s, !s]) (v' := [t]) (.cap s) (.id rfl)

/-- The identity diagram draws classes between any words of pairs of opposite signs. -/
theorem drawsBetween_idDiagram : ∀ {n : ℕ} {l l' : List Bool}, l.length = n → l'.length = n →
    DrawsBetween (idDiagram n) (pairsOf l) (pairsOf l')
  | 0, l, l', h, h' => by
    obtain rfl := List.eq_nil_of_length_eq_zero h
    obtain rfl := List.eq_nil_of_length_eq_zero h'
    exact .id rfl
  | n + 1, l, l', h, h' => by
    rcases l.eq_nil_or_concat with rfl | ⟨l, s, rfl⟩
    · simp at h
    rcases l'.eq_nil_or_concat with rfl | ⟨l', t, rfl⟩
    · simp at h'
    rw [List.concat_eq_append, List.length_append, List.length_singleton,
      Nat.add_right_cancel_iff] at h h'
    have hp : ∀ (m : List Bool) (r : Bool), pairsOf (m.concat r) = pairsOf m ++ [r, !r] :=
      fun m r => by simp [pairsOf]
    rw [hp, hp]
    exact (drawsBetween_idDiagram h h').tensor (drawsBetween_idDiagramOne s t)

theorem pairsOf_replicate (n : ℕ) : pairsOf (List.replicate n true) = pairSigns n := by
  simp [pairsOf, pairSigns, List.flatMap_replicate]

theorem length_pairSigns (n : ℕ) : (pairSigns n).length = 2 * n := by
  simp [pairSigns, Nat.mul_comm]

theorem pairSigns_add (m n : ℕ) : pairSigns (m + n) = pairSigns m ++ pairSigns n := by
  rw [pairSigns, List.replicate_add, List.flatten_append]
  rfl

/-- The morphisms of 2-handlebodies which a diagram draws between the words of pairs `+-`. -/
def drawnHandlebodies : MorphismProperty HandlebodyCat := fun X Y f =>
  ∃ D : KirbyDiagram (2 * X.genus) (2 * Y.genus),
    homMk D = HandlebodyCat.tangle f ∧ DrawsBetween D (pairSigns X.genus) (pairSigns Y.genus)

/-- A diagram between words of pairs, closed off by identity diagrams. -/
theorem drawnHandlebodies_of_closedOff {g h : ℕ} {f : (HandlebodyCat.mk g) ⟶ ⟨h⟩}
    {T : KirbyDiagram (2 * g) (2 * h)}
    (e : HandlebodyCat.tangle f = idClass g ≫ homMk T ≫ idClass h)
    {l l' : List Bool} (hl : l.length = g) (hl' : l'.length = h)
    (hT : DrawsBetween T (pairsOf l) (pairsOf l')) : drawnHandlebodies f := by
  refine ⟨(idDiagram g).comp (T.comp (idDiagram h)), e.symm, ?_⟩
  have h₁ := drawsBetween_idDiagram (l := List.replicate g true) List.length_replicate hl
  have h₂ := drawsBetween_idDiagram (l' := List.replicate h true) hl' List.length_replicate
  rw [pairsOf_replicate] at h₁ h₂
  exact h₁.comp (hT.comp h₂)

/-- **The drawn morphisms contain the handles.** -/
theorem containsHandles_drawn : HandleCalculus.Strands.ContainsHandles drawnHandlebodies where
  comp := by
    rintro X Y Z f g ⟨D, hD, h⟩ ⟨E, hE, h'⟩
    exact ⟨D.comp E, by rw [homMk_comp, hD, hE]; rfl, h.comp h'⟩
  tensor := by
    rintro X Y X' Y' f g ⟨D, hD, h⟩ ⟨E, hE, h'⟩
    refine ⟨(KirbyDiagram.strands (Nat.mul_add 2 X.genus X'.genus)).comp ((D.tensor E).comp
      (KirbyDiagram.strands (Nat.mul_add 2 Y.genus Y'.genus).symm)), ?_, ?_⟩
    · rw [homMk_comp, homMk_comp, homMk_strands, homMk_strands, ← tensorHom_homMk, hD, hE]
      rfl
    · have := h.tensor h'
      rw [← pairSigns_add, ← pairSigns_add] at this
      exact (DrawsBetween.strands _ (length_pairSigns _)).comp
        (this.comp (.strands _ ((length_pairSigns _).trans (Nat.mul_add _ _ _))))
  of_eq := by
    rintro X _ rfl
    have := drawsBetween_idDiagram (l := List.replicate X.genus true)
      (l' := List.replicate X.genus true) List.length_replicate List.length_replicate
    rw [pairsOf_replicate] at this
    exact ⟨idDiagram X.genus, (HandlebodyCat.tangle_id X).symm, this⟩
  braiding X Y := by
    have h := drawsBetween_idDiagram (l := List.replicate (X.genus + Y.genus) true)
      (l' := List.replicate (X.genus + Y.genus) true) List.length_replicate List.length_replicate
    have h' := DrawsBetween.crossing (length_pairSigns X.genus) (length_pairSigns Y.genus)
    rw [pairsOf_replicate] at h
    rw [← pairSigns_add, ← pairSigns_add] at h'
    exact ⟨(idDiagram (X.genus + Y.genus)).comp
      ((KirbyDiagram.strands (Nat.mul_add 2 X.genus Y.genus)).comp
        ((KirbyDiagram.crossing (2 * X.genus) (2 * Y.genus)).comp
          (KirbyDiagram.strands (Nat.mul_add 2 Y.genus X.genus).symm))),
      by rw [homMk_comp, homMk_comp, homMk_comp, homMk_strands, homMk_strands]; rfl,
      h.comp ((DrawsBetween.strands _ (length_pairSigns _)).comp
        (h'.comp (.strands _ ((length_pairSigns _).trans (Nat.mul_add _ _ _)))))⟩
  braidingInv X Y := by
    have h := drawsBetween_idDiagram (l := List.replicate (Y.genus + X.genus) true)
      (l' := List.replicate (Y.genus + X.genus) true) List.length_replicate List.length_replicate
    have h' := DrawsBetween.crossingInv (length_pairSigns X.genus) (length_pairSigns Y.genus)
    rw [pairsOf_replicate] at h
    rw [← pairSigns_add, ← pairSigns_add] at h'
    exact ⟨(idDiagram (Y.genus + X.genus)).comp
      ((KirbyDiagram.strands (Nat.mul_add 2 Y.genus X.genus)).comp
        ((KirbyDiagram.crossingInv (2 * X.genus) (2 * Y.genus)).comp
          (KirbyDiagram.strands (Nat.mul_add 2 X.genus Y.genus).symm))),
      by rw [homMk_comp, homMk_comp, homMk_comp, homMk_strands, homMk_strands]; rfl,
      h.comp ((DrawsBetween.strands _ (length_pairSigns _)).comp
        (h'.comp (.strands _ ((length_pairSigns _).trans (Nat.mul_add _ _ _)))))⟩
  mul := drawnHandlebodies_of_closedOff (g := 2) (h := 1) rfl (l := [true, true]) (l' := [true])
    rfl rfl (.tensor (v := [true, false, true]) (w := [true]) (v' := [false]) (w' := [false])
      (.tensor (v := [true]) (w := [true]) (v' := [false, true]) (w' := []) (.id rfl) (.cap false))
      (.id rfl))
  unit := drawnHandlebodies_of_closedOff (g := 0) (h := 1) rfl (l := []) (l' := [true]) rfl rfl
    (.cup true)
  comul := by
    refine drawnHandlebodies_of_closedOff (g := 1) (h := 2) rfl (l := [true]) (l' := [true, true])
      rfl rfl (.comp (v := [true] ++ ([true, false] ++ [false])) (.comp
        (v := [true, false] ++ [true, true, false, false]) ?_ ?_) ?_)
    · exact .tensor (v := [true, false]) (v' := []) (.id rfl) (.nestedCup (v := [true, true]) rfl)
    · refine .tensor (v := [true, false, true, true]) (w := [true, true]) (v' := [false, false])
        (.comp (v := [true] ++ [false, true, true]) ?_ ?_) (.id rfl)
      · exact .tensor (v := [true]) (v' := [false, true, true]) (.id rfl) (.ring rfl)
      · exact .tensor (v := [true, false]) (v' := [true, true]) (.cap true) (.id rfl)
    · exact .tensor (v := [true]) (w := [true]) (.id rfl)
        (.crossing (v := [true, false]) (w := [false]) rfl rfl)
  counit := drawnHandlebodies_of_closedOff (g := 1) (h := 0) rfl (l := [true]) (l' := []) rfl rfl
    (.comp (v := [true] ++ [false]) (.tensor (v := [true]) (v' := [false]) (.id rfl) (.ring rfl))
      (.cap true))
  antipode := drawnHandlebodies_of_closedOff (g := 1) (h := 1) rfl (l := [true]) (l' := [false])
    rfl rfl (.comp (.crossing (v := [true]) (w := [false]) rfl rfl)
      (.tensor (v := [false]) (w := [false]) (v' := [true]) (w' := [true]) (.bundleKink true rfl)
        (.id rfl)))
  antipodeInv := by
    refine drawnHandlebodies_of_closedOff (g := 1) (h := 1)
      (T := ((KirbyDiagram.bundleKink false 1).tensor (KirbyDiagram.id 1)).comp
        (KirbyDiagram.crossingInv 1 1)) ?_ (l := [true]) (l' := [false]) rfl rfl
      (.comp (v := [true] ++ [false]) (.tensor (v := [true]) (v' := [false]) (.bundleKink false rfl)
        (.id rfl)) (.crossingInv (v := [false]) (w := [true]) rfl rfl))
    rw [← HandlebodyCat.idClass_comp_tangle]
    change idClass 1 ≫ HandlebodyCat.antipodeInvTangle ≫ KirbyTangleCat.proj = _
    rw [← HandlebodyCat.idClass_one]
    rfl
  ribbon s := by
    refine drawnHandlebodies_of_closedOff (g := 1) (h := 1)
      (T := (KirbyDiagram.bundleKink s 1).tensor (KirbyDiagram.id 1)) ?_ (l := [true])
      (l' := [true]) rfl rfl (.tensor (v := [true]) (w := [true]) (v' := [false]) (w' := [false])
        (.bundleKink s rfl) (.id rfl))
    rw [← HandlebodyCat.tangle_comp_idClass]
    change KirbyTangleCat.ribbonTangle s ≫ idClass 1 = _
    rw [KirbyTangleCat.ribbonTangle, ← HandlebodyCat.idClass_one, Category.assoc]
    rfl
  integral := drawnHandlebodies_of_closedOff (g := 1) (h := 0) rfl (l := [true]) (l' := []) rfl rfl
    (.cap true)
  cointegral := drawnHandlebodies_of_closedOff (g := 0) (h := 1) rfl (l := []) (l' := [true]) rfl
    rfl (.comp (.cup true) (.tensor (v := [true]) (w := [true]) (v' := [false]) (w' := [false])
      (.id rfl) (.ring rfl)))

end StatementNotions
