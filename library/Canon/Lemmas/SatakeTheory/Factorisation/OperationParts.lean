import Canon.Lemmas.SatakeTheory.Factorisation.InputParts
import Mathlib.Data.Fintype.EquivFin

/-!
# Every Hecke input has a part

An operation factors through one colour for every position of its source: that of the labels that
the position reaches when it is a Hecke input of the output, with their clusters in the output,
and the colour of the position otherwise.  So every Hecke input is singled out by a part.

## Main results

* `SatakeTheory.Factorisation.exists_isInputPart`
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.FactorisationOperation

namespace SatakeTheory.Factorisation

/-- A map of labels to a colour factors as a surjection on a colour followed by an inclusion of
labels that keeps clusters. -/
theorem exists_imageColour {c t : FactorisationColour.{w}} (l : c.Label → t.Label)
    (hl : ∀ i i', t.cluster (l i) (l i') → c.cluster i i') :
    ∃ (d : FactorisationColour.{w}) (p : c.Label → d.Label) (q : d.Label → t.Label),
      d.isHecke = c.isHecke ∧ Function.Surjective p ∧
        (∀ i i', d.cluster (p i) (p i') → c.cluster i i') ∧ (∀ i, q (p i) = l i) ∧
          Function.Injective q ∧ ∀ i i', d.cluster i i' ↔ t.cluster (q i) (q i') := by
  classical
  let s : Finset t.Label := Finset.univ.image l
  have hpos : 0 < s.card :=
    Finset.card_pos.2 ⟨l 0, Finset.mem_image_of_mem l (Finset.mem_univ _)⟩
  let e : s ≃ Fin (s.card - 1 + 1) := s.equivFin.trans (finCongr (by omega))
  let p : c.Label → Fin (s.card - 1 + 1) := fun i =>
    e ⟨l i, Finset.mem_image_of_mem l (Finset.mem_univ i)⟩
  have hp : ∀ i, (e.symm (p i)).1 = l i := fun i => congrArg Subtype.val (e.symm_apply_apply _)
  refine ⟨⟨s.card - 1, t.cluster.comap fun i => (e.symm i).1, c.isHecke⟩, p,
    fun i => (e.symm i).1, rfl, fun j => ?_, fun i i' h => hl i i' ?_, hp,
    Subtype.val_injective.comp e.symm.injective, fun i i' => Iff.rfl⟩
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (e.symm j).2
    exact ⟨i, e.symm.injective (Subtype.ext ((hp i).trans hi))⟩
  · rwa [← hp i, ← hp i']

variable (ρ : FactorisationOperation.{w})

/-- The intermediate colour at a position of the source. -/
theorem exists_partColour (b : Fin ρ.src.index.card) :
    ∃ (c : FactorisationColour.{w}) (p : (ρ.src.colour b).Label → c.Label)
      (q : ∀ t, ρ.hom.index b = some t → c.Label → (ρ.tgt.colour t).Label),
      c.isHecke = (ρ.src.colour b).isHecke ∧ Function.Surjective p ∧
        (∀ i i', c.cluster (p i) (p i') → (ρ.src.colour b).cluster i i') ∧
          (∀ t h i, q t h (p i) = ρ.hom.label b t h i) ∧
            (∀ t h i i', (ρ.tgt.colour t).cluster (q t h i) (q t h i') → c.cluster i i') ∧
              ∀ hb : b ∈ heckeInputs ρ, Function.Injective (q ρ.root hb.2) ∧
                ∀ i i', c.cluster i i' →
                  (colour ρ).cluster (q ρ.root hb.2 i) (q ρ.root hb.2 i') := by
  by_cases hb : b ∈ heckeInputs ρ
  swap
  · exact ⟨ρ.src.colour b, id, fun t h => ρ.hom.label b t h, rfl, Function.surjective_id,
      fun _ _ h => h, fun _ _ _ => rfl, fun t h => ρ.hom.reflects b t h, fun h => absurd h hb⟩
  obtain ⟨d, p, q, hk, hp, hpc, hqp, hq, hqc⟩ :=
    exists_imageColour (ρ.hom.label b ρ.root hb.2) (ρ.hom.reflects b ρ.root hb.2)
  have hroot : ∀ {t}, ρ.hom.index b = some t → ρ.root = t := fun h =>
    Option.some_injective _ (hb.2.symm.trans h)
  refine ⟨d, p, fun t h => hroot h ▸ q, hk, hp, hpc, fun t h i => ?_, fun t h i i' => ?_,
    fun _ => ⟨hq, fun i i' => (hqc i i').1⟩⟩
  · obtain rfl := hroot h
    exact hqp i
  · obtain rfl := hroot h
    exact (hqc i i').2

/-- **Every Hecke input has a part that singles it out.** -/
theorem exists_isInputPart (a : heckeInputs ρ) :
    ∃ (ρ' : FactorisationOperation.{w}) (f : ρ ⟶ ρ'), IsInputPart f a.1 := by
  choose c p q hk hp hpc hqp hqc hq using exists_partColour ρ
  let Y : FactorisationOperad.{w} := ⟨ρ.src.index, c⟩
  let g : FactorisationOperad.Hom ρ.src Y :=
    { index := 𝟙 _
      label := fun b b' h i => Option.some_injective _ h ▸ p b i
      reflects := fun b b' h i i' hi => by
        obtain rfl : b = b' := Option.some_injective _ h
        exact hpc b i i' hi
      isHecke_eq_false := fun b b' h hf => by
        obtain rfl : b = b' := Option.some_injective _ h
        exact (hk b).symm.trans hf
      exists_eq_label := fun b hb j => by
        obtain ⟨i, rfl⟩ := hp b j
        exact ⟨b, rfl, i, (hk b).symm.trans hb, rfl⟩
      before := fun _ _ _ _ => False
      before_congr := fun _ _ _ _ => rfl
      meets_of_before := fun _ _ _ _ h => h.elim
      acyclic := fun b h => (Relation.TransGen.head'_iff.1 h).elim
        fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
      before_trans := fun _ _ _ _ _ h => h.elim
      before_total := fun b j b₁ b₂ h₁ h₂ hne => by
        obtain ⟨-, e₁, -⟩ := h₁
        obtain ⟨-, e₂, -⟩ := h₂
        exact absurd ((Option.some_injective _ e₁).trans (Option.some_injective _ e₂).symm) hne }
  have hmeets : ∀ t j b, FactorisationOperad.Meets (X := Y) ρ.hom.index q t j b ↔
      FactorisationOperad.Meets ρ.hom.index ρ.hom.label t j b := fun t j b => by
    refine and_congr (by rw [show (Y.colour b).isHecke = (ρ.src.colour b).isHecke from hk b])
      ⟨fun ⟨h, i, hi⟩ => ?_, fun ⟨h, i, hi⟩ => ⟨h, p b i, by rwa [hqp b t h i]⟩⟩
    obtain ⟨i, rfl⟩ := hp b i
    exact ⟨h, i, by rwa [← hqp b t h i]⟩
  let g' : FactorisationOperad.Hom Y ρ.tgt :=
    { index := ρ.hom.index
      label := q
      reflects := hqc
      isHecke_eq_false := fun b t h hf => (hk b).trans (ρ.hom.isHecke_eq_false b t h hf)
      exists_eq_label := fun t ht j => by
        obtain ⟨b, h, i, hb, rfl⟩ := ρ.hom.exists_eq_label t ht j
        exact ⟨b, h, p b i, (hk b).trans hb, hqp b t h i⟩
      before := ρ.hom.before
      before_congr := ρ.hom.before_congr
      meets_of_before := fun t j b b' h =>
        ⟨(hmeets t j b).2 (ρ.hom.meets_of_before t j b b' h).1,
          (hmeets t j b').2 (ρ.hom.meets_of_before t j b b' h).2⟩
      acyclic := ρ.hom.acyclic
      before_trans := ρ.hom.before_trans
      before_total := fun t j b b' h h' =>
        ρ.hom.before_total t j b b' ((hmeets t j b).1 h) ((hmeets t j b').1 h') }
  have hfac : g.comp g' = ρ.hom := by
    refine FactorisationOperad.Hom.ext_of (Category.id_comp _) (fun b t h h' i => ?_)
      fun t j b b' => ⟨?_, fun h => ?_⟩
    · exact (FactorisationOperad.compLabel_eq g g' (a := b) rfl h' i).trans (hqp b t h' i)
    · rintro ⟨-, -, ⟨d, -, i, -, -, -, h⟩ | ⟨d, d', hd, hd', h⟩⟩
      · exact h.elim
      · obtain rfl : b = d := Option.some_injective _ hd
        obtain rfl : b' = d' := Option.some_injective _ hd'
        exact h
    · obtain ⟨⟨hb, hbt, i, hi⟩, ⟨hb', hbt', i', hi'⟩⟩ := ρ.hom.meets_of_before t j b b' h
      exact ⟨(FactorisationOperad.meets_comp_iff g g').2
          ⟨hb, b, rfl, hbt, i, by rwa [show g'.label b t hbt (g.label b b rfl i) =
            ρ.hom.label b t hbt i from hqp b t hbt i]⟩,
        (FactorisationOperad.meets_comp_iff g g').2
          ⟨hb', b', rfl, hbt', i', by rwa [show g'.label b' t hbt' (g.label b' b' rfl i') =
            ρ.hom.label b' t hbt' i' from hqp b' t hbt' i']⟩,
        Or.inr ⟨b, b', rfl, rfl, h⟩⟩
  let f : ρ ⟶ ⟨ρ.src, Y, g, a.1⟩ := ⟨𝟙 _, g', (Category.id_comp _).trans hfac, a.2.2⟩
  refine ⟨_, f, Set.ext fun b => ?_, fun i i' h => (hq a.1 a.2).1 h, 
    fun {i i'} h => (hq a.1 a.2).2 i i' h⟩
  constructor
  · rintro ⟨-, b', -, hb, hb'⟩
    obtain rfl : b = b' := Option.some_injective _ hb
    exact Option.some_injective _ hb'
  · rintro (rfl : b = a.1)
    exact ⟨a.2.1, a.1, trivial, rfl, rfl⟩

end SatakeTheory.Factorisation
