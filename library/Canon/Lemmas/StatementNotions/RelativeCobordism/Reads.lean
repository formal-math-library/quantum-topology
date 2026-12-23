/-
The class of Kirby diagrams read from a framed tangle.
-/
import Canon.Lemmas.StatementNotions.RelativeCobordism.Reading
import Canon.Lemmas.Tangle.FramedReverse
import Canon.Lemmas.Tangle.Ribbon.FTFunctor
import Canon.Lemmas.Tangle.Ribbon.WordReverse

/-!
# The class of Kirby diagrams read from a framed tangle

A framed tangle is a member of the class of exactly one morphism of the presented ribbon category;
the reading of this morphism is a class of Kirby diagrams.  It depends on the isotopy class of the
framed tangle only, and not on the directions of its components: the diagrams of a tangle and of
the tangle with some components reversed are the same but for the directions.

## Main definitions

* `StatementNotions.KirbyReading.IsReadAs`: a framed tangle is read as a class of Kirby diagrams.

## Main results

* `StatementNotions.KirbyReading.IsReadAs.eq`: the reading is unique.
* `StatementNotions.KirbyReading.exists_isReadAs`: every framed tangle has a reading.
* `StatementNotions.KirbyReading.IsReadAs.of_freeEndIsotopic`: isotopic framed tangles have the same
  reading.
* `StatementNotions.KirbyReading.IsReadAs.reverse`: reversing components keeps the reading.
-/

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
open TangleB (RibbonCat FramedHom)
open TangleB.RibbonCat (sig ofList ofWord)
open Kirby Kirby.KirbyTangleCat

noncomputable section

namespace StatementNotions.KirbyReading

/-! ### Words with the same picture -/

/-- Two generators with the same picture are read alike. -/
theorem reading_gen_heq {g g' : Gen sig}
    (e : Skein.Biangle.ofGen true g = Skein.Biangle.ofGen true g') :
    g.dom.length = g'.dom.length ∧ g.cod.length = g'.cod.length ∧
      HEq (reading.map (RibbonCat.proj.map (genHom g)))
        (reading.map (RibbonCat.proj.map (genHom g'))) := by
  have hcross : ∀ p s t : Bool, HEq (reading.map (RibbonCat.proj.map (genHom (S := sig)
      (.box (p, s, t))))) (homMk (KirbyDiagram.bundleCrossing p 1 1)) := by
    intro p s t
    cases p
    · exact heq_of_eq (reading_X_inv t s)
    · exact heq_of_eq (reading_X_hom s t)
  rcases g with ⟨p, s, t⟩ | s | s <;> rcases g' with ⟨p', s', t'⟩ | s' | s'
  · obtain rfl : p = p' := by
      cases p <;> cases p' <;> simp [Skein.Biangle.ofGen] at e ⊢
    exact ⟨rfl, rfl, (hcross p s t).trans (hcross p s' t').symm⟩
  · exfalso
    cases p <;> simp [Skein.Biangle.ofGen] at e
  · exfalso
    cases p <;> simp [Skein.Biangle.ofGen] at e
  · exfalso
    cases p' <;> simp [Skein.Biangle.ofGen] at e
  · exact ⟨rfl, rfl, heq_of_eq ((reading_cup s).trans (reading_cup s').symm)⟩
  · simp [Skein.Biangle.ofGen] at e
  · exfalso
    cases p' <;> simp [Skein.Biangle.ofGen] at e
  · simp [Skein.Biangle.ofGen] at e
  · exact ⟨rfl, rfl, heq_of_eq ((reading_cap s).trans (reading_cap s').symm)⟩

/-- The reading of a generator between passive strands. -/
theorem reading_slab_heq (L : List Bool) (g : Gen sig) (R : List Bool)
    (h : IsPath (L ++ (g.dom ++ R)) [⟨L, g, R⟩] (L ++ (g.cod ++ R))) :
    HEq (reading.map (ofWord [⟨L, g, R⟩] h))
      (KirbyTangleCat.mk L.length ◁ (reading.map (RibbonCat.proj.map (genHom g)) ▷
        KirbyTangleCat.mk R.length)) := by
  rw [RibbonCat.ofWord_singleton]
  exact (reading_whiskerLeft (ofList L) _).trans (whiskerLeft_heq rfl (reading_obj_tensor _ _)
    (reading_obj_tensor _ _) (reading_whiskerRight _ (ofList R)))

/-- Words with the same picture are read alike. -/
theorem reading_ofWord_heq : ∀ (W W' : List (Slab sig)) {v w v' w' : List Bool}
    (h : IsPath v W w) (h' : IsPath v' W' w'), v.length = v'.length →
    Skein.Biangle.ofSlabs true W = Skein.Biangle.ofSlabs true W' →
    w.length = w'.length ∧ HEq (reading.map (ofWord W h)) (reading.map (ofWord W' h'))
  | [], [], v, w, v', w', h, h', hl, _ => by
    obtain rfl : v = w := h
    obtain rfl : v' = w' := h'
    exact ⟨hl, (heq_of_eq (reading.map_id (ofList v))).trans ((id_heq (congrArg _ hl)).trans
      (heq_of_eq (reading.map_id (ofList v')).symm))⟩
  | [], _ :: _, _, _, _, _, _, _, _, e => by simp at e
  | _ :: _, [], _, _, _, _, _, _, _, e => by simp at e
  | ⟨L, g, R⟩ :: W, ⟨L', g', R'⟩ :: W', v, w, v', w', h, h', hl, e => by
    obtain ⟨rfl, h2⟩ := h
    obtain ⟨rfl, h2'⟩ := h'
    rw [Skein.Biangle.ofSlabs_cons, Skein.Biangle.ofSlabs_cons, List.cons.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have eL : L.length = L'.length := congrArg Skein.Biangle.Slice.below e1
    obtain ⟨d1, d2, d3⟩ := reading_gen_heq (g := g) (g' := g')
      (congrArg Skein.Biangle.Slice.piece e1)
    have eR : R.length = R'.length := by
      simp only [Slab.src, List.length_append] at hl
      omega
    have ht : (Slab.mk L g R).tgt.length = (Slab.mk L' g' R').tgt.length := by
      simp only [Slab.tgt, List.length_append]
      omega
    obtain ⟨hw, ih⟩ := reading_ofWord_heq W W' h2 h2' ht e2
    refine ⟨hw, ?_⟩
    have hc : ∀ (x : Slab sig) (V : List (Slab sig)) {u : List Bool} (h : IsPath x.tgt V u),
        reading.map (ofWord (x :: V) (⟨rfl, h⟩ : IsPath x.src (x :: V) u)) =
          reading.map (ofWord [x] (⟨rfl, rfl⟩ : IsPath x.src [x] x.tgt)) ≫
            reading.map (ofWord V h) := fun x V u h =>
      reading.map_comp (ofWord [x] (⟨rfl, rfl⟩ : IsPath x.src [x] x.tgt)) (ofWord V h)
    refine (heq_of_eq (hc _ W h2)).trans (HEq.trans ?_ (heq_of_eq (hc _ W' h2').symm))
    refine comp_heq_comp (congrArg KirbyTangleCat.mk hl) (congrArg KirbyTangleCat.mk ht)
      (congrArg KirbyTangleCat.mk hw) ?_ ih
    refine (reading_slab_heq L g R _).trans (HEq.trans ?_ (reading_slab_heq L' g' R' _).symm)
    refine whiskerLeft_heq (congrArg KirbyTangleCat.mk eL) ?_ ?_ (whiskerRight_heq
      (congrArg KirbyTangleCat.mk eR) (congrArg KirbyTangleCat.mk d1)
      (congrArg KirbyTangleCat.mk d2) d3)
    · exact congrArg₂ (· ⊗ ·) (congrArg KirbyTangleCat.mk d1) (congrArg KirbyTangleCat.mk eR)
    · exact congrArg₂ (· ⊗ ·) (congrArg KirbyTangleCat.mk d2) (congrArg KirbyTangleCat.mk eR)

/-! ### Framed tangles -/

/-- The framed tangle `S` is read as the class `x` of Kirby diagrams: it is a member of the class
of framed tangles of a morphism of the presented ribbon category whose reading is `x`. -/
def IsReadAs {a c s t : ℕ} (S : FramedTangleB a c)
    (x : KirbyTangleCat.mk s ⟶ KirbyTangleCat.mk t) : Prop :=
  ∃ (v w : List Bool) (f : ofList v ⟶ ofList w), v.length = s ∧ w.length = t ∧
    (FramedHom.stacking.real f).IsClassOf S ∧ HEq (reading.map f) x

variable {a c s t : ℕ} {S S' : FramedTangleB a c} {x y : KirbyTangleCat.mk s ⟶ KirbyTangleCat.mk t}

/-- The reading of a framed tangle is that of the morphism of its class. -/
theorem IsReadAs.heq (hx : IsReadAs S x) {v w : List Bool} {f : ofList v ⟶ ofList w}
    (hf : (FramedHom.stacking.real f).IsClassOf S) :
    v.length = s ∧ w.length = t ∧ HEq (reading.map f) x := by
  obtain ⟨v', w', g, hs, ht, hg, ex⟩ := hx
  obtain rfl : v = v' := hf.1.1.symm.trans hg.1.1
  obtain rfl : w = w' := hf.1.2.symm.trans hg.1.2
  obtain rfl : f = g := TangleB.FT.classFunctor_map_injective (hf.eq hg)
  exact ⟨hs, ht, ex⟩

/-- A framed tangle has one reading. -/
theorem IsReadAs.eq (hx : IsReadAs S x) (hy : IsReadAs S y) : x = y := by
  obtain ⟨v, w, f, hs, ht, hf, ex⟩ := hx
  exact eq_of_heq (ex.symm.trans (hy.heq hf).2.2)

/-- The reading of a framed tangle depends on its isotopy class only. -/
theorem IsReadAs.of_freeEndIsotopic (hx : IsReadAs S x) (h : S.FreeEndIsotopic S') :
    IsReadAs S' x := by
  obtain ⟨v, w, f, hs, ht, hf, ex⟩ := hx
  exact ⟨v, w, f, hs, ht, hf.of_freeEndIsotopic h, ex⟩

/-- Every framed tangle has a reading. -/
theorem exists_isReadAs (S : FramedTangleB a c) (hs : S.botWord.length = s)
    (ht : S.topWord.length = t) :
    ∃ x : KirbyTangleCat.mk s ⟶ KirbyTangleCat.mk t, IsReadAs S x := by
  subst hs ht
  obtain ⟨f, hf⟩ := TangleB.FT.exists_classFunctor_map_eq (v := ofList S.botWord)
    (w := ofList S.topWord) (FramedHom.mk S ⟨rfl, rfl⟩)
  have hf' : FramedHom.stacking.real f = FramedHom.mk S ⟨rfl, rfl⟩ := hf
  exact ⟨reading.map f, _, _, f, rfl, rfl, hf' ▸ FramedHom.isClassOf_mk S ⟨rfl, rfl⟩, HEq.rfl⟩

/-- **The reading forgets the directions of the components.** -/
theorem IsReadAs.reverse (hx : IsReadAs S x) (σ : Fin a → Bool) (ρ : Fin c → Bool) :
    IsReadAs (S.reverse σ ρ) x := by
  obtain ⟨v, w, f, hs, ht, hf, ex⟩ := hx
  have hword : ∃ (W : List (Slab sig)) (h : IsPath (S := sig) v W w), f = ofWord W h := by
    clear hf ex
    induction f using MonoidalQuotient.hom_induction with | _ f =>
    induction f using Autonomous.WordCat.hom_induction with | _ a =>
    exact ⟨a.slabs, a.isPath, rfl⟩
  obtain ⟨W, h, rfl⟩ := hword
  obtain ⟨a', c', T, hbb, hv, hT, hW⟩ := TangleB.exists_isMorseWord_of_isPath W h
  obtain ⟨rfl, rfl⟩ := hT
  have hT' : (FramedHom.stacking.real (ofWord W h)).IsClassOf T := by
    rw [FramedHom.stacking.real_ofWord]
    exact FramedHom.stacking.isClassOf_wordClass_of_isBlackboard hbb hv hW
  obtain ⟨rfl, rfl⟩ := hf.components hT'
  obtain ⟨σ', ρ', hiso⟩ := (hf.freeEndIsotopic hT').exists_reverse σ ρ
  obtain ⟨W', hW', e⟩ := hW.exists_reverse σ' ρ'
  have hbb' : (T.reverse σ' ρ').IsBlackboard :=
    ⟨fun i t ht => hbb.1 i _ (TangleB.revParam_mem_Icc _ ht), fun j t => hbb.2 j _⟩
  have hcl := FramedHom.stacking.isClassOf_wordClass_of_isBlackboard hbb' (hv.reverse σ' ρ') hW'
  obtain ⟨h1, h2⟩ := reading_ofWord_heq W' W hW'.isPath h (hW.length_botWord_reverse σ' ρ') (e true)
  refine ⟨_, _, ofWord W' hW'.isPath, (hW.length_botWord_reverse σ' ρ').trans hs, h1.trans ht, ?_,
    h2.trans ex⟩
  rw [FramedHom.stacking.real_ofWord]
  exact hcl.of_freeEndIsotopic hiso.symm

end StatementNotions.KirbyReading

end
