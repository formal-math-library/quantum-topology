import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.FinitePlaces
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.PlacedProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Windows.LevelFunctor
import Canon.Lemmas.SatakeTheory.Existence.StepClasses

/-!
# Pairs over steps from products of values

Let the arrows over the join of all steps between some objects be the arrows between their values.
Then every map from the product of two values is that of a pair, maps that commute with products of
values commute with products of pairs, and pairs are associative when their values are.

## Main definitions and results

* `SatakeTheory.PlacedValues.DetectsArrows`: arrows are arrows between values.
* `SatakeTheory.PlacedValues.exists_product_eq`: pairs from products of values.
* `SatakeTheory.PlacedValues.induces_of_product`, `SatakeTheory.PlacedValues.associates_of_product`:
  maps and associativity.
-/

noncomputable section

universe w u₁ v₁ u₂ v₂ u₃ v₃

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.Operators LanglandsStatement
open InfinityCat.SymmetricMonoidalInfinityCategory (IsSymmetricMonoidalFunctor)
open LanglandsTheory.UnitAssociative (steps stepsMap joinFirst joinLast surjective_joinFirst
  surjective_joinLast)
open SatakeTheory.PlacedSteps (toOperad toFirst toLast toWhole toJoinFirst toJoinLast
  subsingleton_hom)

namespace SatakeTheory

variable {ℬ : Type u₁} [Category.{v₁} ℬ] {T : ℬ → SymmetricMonoidalInfinityCategory.{w}}
  {F : ∀ {X Y : ℬ}, (X ⟶ Y) → ((T Y).total ⟶ (T X).total)}
  {hF : ∀ {X Y : ℬ} (f : X ⟶ Y), IsSymmetricMonoidalFunctor (T Y) (T X) (F f)}
  {Q : ℕ → ℬ} {face : ∀ {n m : ℕ}, (Fin (m + 2) ↪o Fin (n + 2)) → (Q n ⟶ Q m)}
  {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}

namespace PlacedValues

variable (E : PlacedValues hF face P) (𝒬 : ObjectProperty 𝒳)

/-- Arrows over the join of all steps between some objects are arrows between their values. -/
structure DetectsArrows : Prop where
  existsUnique {n : ℕ} {e : Fin 2 ↪o Fin (n + 2)} (h₀ : e 0 = 0) (h₁ : e 1 = Fin.last _) {x y : 𝒳}
    (hx : P.obj x = steps (n + 1)) (hy : P.obj y = steps 1) (hx' : 𝒬 x) (hy' : 𝒬 y)
    {g : (E.functor n).obj ⟨⟨n + 1, (OrderIso.refl _).toOrderEmbedding⟩, x, hx⟩ ⟶
      (E.functor n).obj ⟨⟨1, e⟩, y, hy⟩}
    (hg : (homotopyIndex (T (Q n)).proj).IsHomLift
      (FactorisationOperad.toFinPtd.map (convolveSteps n)) g) :
    ∃! φ : x ⟶ y, ∃ h : P.IsHomLift (convolveSteps n) φ,
      (E.functor n).map (placedJoin hx hy h₀ h₁ φ h) = g

variable {E 𝒬} (hE : E.DetectsArrows 𝒬) (h𝒬 : IsTupleClass P 𝒬) (hP : HasStepTuples P)

include hE in
/-- Arrows over the join of all steps with the same value. -/
theorem DetectsArrows.hom_ext {n : ℕ} {e : Fin 2 ↪o Fin (n + 2)} (h₀ : e 0 = 0)
    (h₁ : e 1 = Fin.last _) {x y : 𝒳} {hx : P.obj x = steps (n + 1)} {hy : P.obj y = steps 1}
    (hx' : 𝒬 x) (hy' : 𝒬 y) {a b : (⟨⟨n + 1, (OrderIso.refl _).toOrderEmbedding⟩, x, hx⟩ :
      Placed (toOperad.{w} (n + 1)) P) ⟶ ⟨⟨1, e⟩, y, hy⟩}
    (h : (E.functor n).map a = (E.functor n).map b) : a.hom = b.hom := by
  have key (c : (⟨⟨n + 1, (OrderIso.refl _).toOrderEmbedding⟩, x, hx⟩ :
      Placed (toOperad.{w} (n + 1)) P) ⟶ ⟨⟨1, e⟩, y, hy⟩) :
      ∃ h : P.IsHomLift (convolveSteps n) c.hom, placedJoin hx hy h₀ h₁ c.hom h = c := by
    have hc : c.place = toWhole h₀ h₁ := Subsingleton.elim _ _
    exact ⟨(congrArg (fun f => P.IsHomLift f.1 c.hom) hc).mp c.isHomLift,
      Placed.Hom.ext hc.symm rfl⟩
  obtain ⟨ha, ha'⟩ := key a
  obtain ⟨hb, hb'⟩ := key b
  exact (hE.existsUnique h₀ h₁ hx hy hx' hy' (E.isHomLift (placedJoin hx hy h₀ h₁ a.hom ha))).unique
    ⟨ha, rfl⟩ ⟨hb, (congrArg _ hb').trans (h.symm.trans (congrArg _ ha'.symm))⟩

section Pairs

variable {x y z : 𝒳} (hx : P.obj x = steps 1) (hy : P.obj y = steps 1) (hz : P.obj z = steps 1)
  (hx' : 𝒬 x) (hy' : 𝒬 y) (hz' : 𝒬 z) {e₁ e₂ e₃ : Fin 2 ↪o Fin 3}
  (ht : IsTriangle (OrderIso.refl (Fin 3)).toOrderEmbedding e₁ e₂ e₃)

include hE h𝒬 hx' hy' hz'

include hP in
/-- **Every product of values** is that of a pair. -/
theorem exists_product_eq (r : E.colour e₁ hx ⊗ E.colour e₂ hy ⟶ E.colour e₃ hz) :
    ∃ p : StepPair P x y z, E.product p hx hy hz ht = r := by
  obtain ⟨Z, a, b, ha, hb⟩ := hP.exists_pair hx hy
  obtain ⟨z₀, m₀, hm₀⟩ := hP.exists_lift (convolveSteps 1) (IsHomLift.domain_eq P (firstSteps 1) a)
  let p₀ : StepPair P x y z₀ := ⟨Z, a, b, m₀, ha, hb, hm₀.toIsHomLift⟩
  obtain ⟨m, ⟨hm, rfl⟩, -⟩ := (E.isColourPair p₀ hx hy ht).existsUnique_desc_eq r
  obtain ⟨φ, ⟨h, rfl⟩, -⟩ := hE.existsUnique ht.start ht.stop p₀.obj_pair hz
    (h𝒬.pair ha hb hx' hy') hz' (isHomLift_of_selection (x := E.colour e₃ hz) _ (E.index_obj _)
      (hm.trans (E.union_selection p₀ hx hy ht)))
  exact ⟨⟨Z, a, b, φ, ha, hb, h⟩, rfl⟩

/-- A product is known from its value. -/
theorem mul_eq_of_product_eq {p : StepPair P x y z} {m : p.pair ⟶ z}
    (hm : P.IsHomLift (convolveSteps 1) m) (h : E.product ⟨p.pair, p.fst, p.snd, m,
      p.isStronglyCocartesian_fst, p.isStronglyCocartesian_snd, hm⟩ hx hy hz ht =
        E.product p hx hy hz ht) : m = p.mul := by
  refine hE.hom_ext ht.start ht.stop
    (h𝒬.pair p.isStronglyCocartesian_fst p.isStronglyCocartesian_snd hx' hy') hz'
      (a := placedJoin p.obj_pair hz ht.start ht.stop m hm) (b := placedMul p hz ht) ?_
  have h' := (E.isColourPair p hx hy ht).join_desc (E.isUnion p hx hy hz ht)
  exact ((E.isColourPair p hx hy ht).join_desc _).symm.trans
    ((congrArg (fun f => _ ≫ f.1) h).trans h')

omit hz' in
include hP in
/-- **Maps between products of values** are maps between products. -/
theorem induces_of_product {x' y' z' : 𝒳} (hx₁ : P.obj x' = steps 1) (hy₁ : P.obj y' = steps 1)
    (hz₁ : P.obj z' = steps 1) (hz₁' : 𝒬 z') {p : StepPair P x y z} {p' : StepPair P x' y' z'}
    {f : x ⟶ x'} {g : y ⟶ y'} {d : z ⟶ z'} (hf : P.IsHomLift (𝟙 (steps 1)) f)
    (hg : P.IsHomLift (𝟙 (steps 1)) g) (hd : P.IsHomLift (𝟙 (steps 1)) d)
    (h : (E.colourHom e₁ hx hx₁ f hf ⊗ₘ E.colourHom e₂ hy hy₁ g hg) ≫ E.product p' hx₁ hy₁ hz₁ ht =
      E.product p hx hy hz ht ≫ E.colourHom e₃ hz hz₁ d hd) : p.Induces p' f g d := by
  have := p.isStronglyCocartesian_fst
  have := p.isStronglyCocartesian_snd
  have := p'.isStronglyCocartesian_fst
  have := p'.isStronglyCocartesian_snd
  obtain ⟨i, ⟨hi, i₁, i₂⟩, -⟩ := hP.existsUnique_pair p'.fst p'.snd (𝟙 (steps 2)) (p.fst ≫ f)
    (p.snd ≫ g)
  have hm := isHomLift_comp hi p'.isHomLift_mul (Category.id_comp _).symm
  refine ⟨i, hi, i₁, i₂, mul_eq_of_product_eq hE h𝒬 hx hy hz₁ hx' hy' hz₁' ht
    (p := p.comp d hd) hm ?_⟩
  have hid := E.colourHom_comp_product p hx hy hz ht hx hy hz₁ (IsHomLift.id hx) (IsHomLift.id hy)
    hd (StepPair.induces_comp (p := p) hd)
  have hi' := E.colourHom_comp_product ⟨p.pair, p.fst, p.snd, i ≫ p'.mul, ‹_›, ‹_›, hm⟩ hx hy hz₁
    ht hx₁ hy₁ hz₁ hf hg (IsHomLift.id hz₁) (p' := p')
      ⟨i, hi, i₁, i₂, (Category.comp_id _).symm⟩
  rw [colourHom_id, colourHom_id, id_tensorHom_id, Category.id_comp] at hid
  rw [colourHom_id, Category.comp_id] at hi'
  exact hi'.symm.trans (h.trans hid.symm)

end Pairs

/-- The places of four triangles. -/
theorem places_of_triangles {a a' b b' : Fin 3 ↪o Fin 4} {e₀₁ e₁₂ e₂₃ e₀₂ e₁₃ e₀₃ : Fin 2 ↪o Fin 4}
    (h₀₁₂ : IsTriangle a e₀₁ e₁₂ e₀₂) (h₁₂₃ : IsTriangle a' e₁₂ e₂₃ e₁₃)
    (h₀₂₃ : IsTriangle b e₀₂ e₂₃ e₀₃) (h₀₁₃ : IsTriangle b' e₀₁ e₁₃ e₀₃) :
    (∀ i, a i = i.castSucc) ∧ (∀ i, a' i = i.succ) ∧ (b 0 = 0 ∧ b 1 = 2 ∧ b 2 = 3) ∧
      b' 0 = 0 ∧ b' 1 = 1 ∧ b' 2 = 3 := by
  have key (c : Fin 3 ↪o Fin 4) : c 0 < c 1 ∧ c 1 < c 2 :=
    ⟨c.lt_iff_lt.2 (by decide), c.lt_iff_lt.2 (by decide)⟩
  have h₁ : a' 0 = a 1 := (h₁₂₃.first 0).symm.trans (h₀₁₂.last 0)
  have h₂ : a' 1 = a 2 := (h₁₂₃.first 1).symm.trans (h₀₁₂.last 1)
  have h₃ : b 0 = a 0 := (h₀₂₃.first 0).symm.trans h₀₁₂.start
  have h₄ : b 1 = a 2 := (h₀₂₃.first 1).symm.trans h₀₁₂.stop
  have h₅ : b 2 = a' 2 := (h₀₂₃.last 1).symm.trans (h₁₂₃.last 1)
  have h₆ : b' 0 = a 0 := (h₀₁₃.first 0).symm.trans (h₀₁₂.first 0)
  have h₇ : b' 1 = a 1 := (h₀₁₃.first 1).symm.trans (h₀₁₂.first 1)
  have h₈ : b' 2 = a' 2 := (h₀₁₃.last 1).symm.trans h₁₂₃.stop
  have h₀ := key a
  have h₀' := key a'
  have h₉ : (a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 2) ∧ a' 2 = 3 := by omega
  rw [h₉.1.2.1] at h₁
  rw [h₉.1.2.2] at h₂
  refine ⟨?_, ?_, by omega⟩ <;> intro i <;> fin_cases i
  exacts [h₉.1.1, h₉.1.2.1, h₉.1.2.2, h₁, h₂, h₉.2]

section Triples

variable {x y z u v s : 𝒳} (hx : P.obj x = steps 1) (hy : P.obj y = steps 1)
  (hz : P.obj z = steps 1) (hu : P.obj u = steps 1) (hv : P.obj v = steps 1)
  (hs : P.obj s = steps 1) (hx' : 𝒬 x) (hy' : 𝒬 y) (hz' : 𝒬 z) (hs' : 𝒬 s)
  {a a' b b' : Fin 3 ↪o Fin 4} {e₀₁ e₁₂ e₂₃ e₀₂ e₁₃ e₀₃ : Fin 2 ↪o Fin 4}
  (h₀₁₂ : IsTriangle a e₀₁ e₁₂ e₀₂) (h₁₂₃ : IsTriangle a' e₁₂ e₂₃ e₁₃)
  (h₀₂₃ : IsTriangle b e₀₂ e₂₃ e₀₃) (h₀₁₃ : IsTriangle b' e₀₁ e₁₃ e₀₃)

include hE h𝒬 hP hx' hy' hz' hs'

/-- **Products are associative when their values are.** -/
theorem associates_of_product {p : StepPair P x y u} {q : StepPair P u z s} {p' : StepPair P y z v}
    {q' : StepPair P x v s} (h : E.product p hx hy hu h₀₁₂ ▷ _ ≫ E.product q hu hz hs h₀₂₃ =
      (α_ _ _ _).hom ≫ _ ◁ E.product p' hy hz hv h₁₂₃ ≫ E.product q' hx hv hs h₀₁₃) :
    p.Associates q p' q' (𝟙 s) := by
  obtain ⟨ha, ha', ⟨b₀, b₁, b₂⟩, b₀', b₁', b₂'⟩ := places_of_triangles h₀₁₂ h₁₂₃ h₀₂₃ h₀₁₃
  have := p.isStronglyCocartesian_fst
  have := p.isStronglyCocartesian_snd
  have := p'.isStronglyCocartesian_fst
  have := p'.isStronglyCocartesian_snd
  have := q.isStronglyCocartesian_fst
  have := q.isStronglyCocartesian_snd
  have := q'.isStronglyCocartesian_fst
  have := q'.isStronglyCocartesian_snd
  have := p.isHomLift_mul
  have := p'.isHomLift_mul
  obtain ⟨T, A, B, hA, hB, hAB⟩ := hP.exists_triple p.fst p.snd p'.fst p'.snd
  have hq₁ : P.IsHomLift (stepsMap joinFirst surjective_joinFirst ≫ firstSteps 1) (A ≫ p.mul) :=
    isHomLift_comp hA.toIsHomLift p.isHomLift_mul joinFirst_firstSteps
  have hq₂ : P.IsHomLift (stepsMap joinFirst surjective_joinFirst ≫ lastSteps 1) (B ≫ p'.snd) :=
    isHomLift_comp hB.toIsHomLift inferInstance joinFirst_lastSteps
  have hq₁' : P.IsHomLift (stepsMap joinLast surjective_joinLast ≫ firstSteps 1) (A ≫ p.fst) :=
    isHomLift_comp hA.toIsHomLift inferInstance joinLast_firstSteps
  have hq₂' : P.IsHomLift (stepsMap joinLast surjective_joinLast ≫ lastSteps 1) (B ≫ p'.mul) :=
    isHomLift_comp hB.toIsHomLift p'.isHomLift_mul joinLast_lastSteps
  obtain ⟨l, ⟨hl, l₁, l₂⟩, -⟩ := hP.existsUnique_pair q.fst q.snd
    (stepsMap joinFirst surjective_joinFirst) (A ≫ p.mul) (B ≫ p'.snd)
  obtain ⟨r, ⟨hr, r₁, r₂⟩, -⟩ := hP.existsUnique_pair q'.fst q'.snd
    (stepsMap joinLast surjective_joinLast) (A ≫ p.fst) (B ≫ p'.mul)
  have hT : P.obj T = steps 3 := IsHomLift.domain_eq P (firstSteps 2) A
  let t : Placed (toOperad.{w} 3) P := ⟨⟨3, (OrderIso.refl _).toOrderEmbedding⟩, T, hT⟩
  let A' : t ⟶ ⟨⟨2, a⟩, p.pair, p.obj_pair⟩ := ⟨toFirst ha, A, hA.toIsHomLift⟩
  let B' : t ⟶ ⟨⟨2, a'⟩, p'.pair, p'.obj_pair⟩ := ⟨toLast ha', B, hB.toIsHomLift⟩
  let l' : t ⟶ ⟨⟨2, b⟩, q.pair, q.obj_pair⟩ := ⟨toJoinFirst b₀ b₁ b₂, l, hl⟩
  let r' : t ⟶ ⟨⟨2, b'⟩, q'.pair, q'.obj_pair⟩ := ⟨toJoinLast b₀' b₁' b₂', r, hr⟩
  have key {c d d' : Placed (toOperad.{w} 3) P} {f : t ⟶ d} {g : d ⟶ c} {f' : t ⟶ d'} {g' : d' ⟶ c}
      (h : f.hom ≫ g.hom = f'.hom ≫ g'.hom) : (E.functor 2).map f ≫ (E.functor 2).map g =
        (E.functor 2).map f' ≫ (E.functor 2).map g' := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (Placed.Hom.ext (subsingleton_hom.allEq _ _) h)
  have hd : Operators.Disjoint (selection (x := E.colour e₀₁ hx)
      ((E.functor 2).map A' ≫ (E.functor 2).map (placedFst p hx h₀₁₂)))
        (selection (x := E.colour e₂₃ hz)
          ((E.functor 2).map B' ≫ (E.functor 2).map (placedSnd p' hz h₁₂₃))) := by
    refine (congrArg₂ Operators.Disjoint ((congrArg (selection (x := E.colour e₀₁ hx))
      ((E.functor 2).map_comp A' _).symm).trans (E.selection_map hx _))
        ((congrArg (selection (x := E.colour e₂₃ hz)) ((E.functor 2).map_comp B' _).symm).trans
          (E.selection_map hz _))).mpr (Disjoint.comp ?_ _)
    change Operators.Disjoint (FactorisationOperad.toFinPtd.map (firstSteps.{w} 2 ≫ firstSteps 1))
      (FactorisationOperad.toFinPtd.map (lastSteps 2 ≫ lastSteps 1))
    have e₀ : firstSteps.{w} 2 ≫ firstSteps 1 = singleStep 0 :=
      firstSteps_one ▸ selectSteps_singleStep _ 0
    have e₂ : lastSteps.{w} 2 ≫ lastSteps 1 = singleStep 2 :=
      lastSteps_one ▸ selectSteps_singleStep _ 1
    rw [e₀, e₂]
    exact disjoint_singleStep (by decide)
  have main := (IsColourPair.desc_assoc_iff (E.isColourPair p hx hy h₀₁₂)
    (E.isUnion p hx hy hu h₀₁₂) (E.isColourPair p' hy hz h₁₂₃) (E.isUnion p' hy hz hv h₁₂₃)
    (E.isColourPair q hu hz h₀₂₃) (E.isUnion q hu hz hs h₀₂₃) (E.isColourPair q' hx hv h₀₁₃)
    (E.isUnion q' hx hv hs h₀₁₃) (p := (E.functor 2).map A') (q := (E.functor 2).map B')
    (l := (E.functor 2).map l') (r := (E.functor 2).map r')
    (E.isUniversalArrow hA (existsUnique_selectSteps.{w} Fin.castSuccEmb))
    (E.isUniversalArrow hB (existsUnique_selectSteps.{w} (Fin.succEmb 2))) (key hAB) hd (key l₁)
    (key l₂) (key r₁) (key r₂)).1 h
  refine StepPair.associates_of_triple hP hA hB hl hr hAB l₁ l₂ r₁ r₂ ?_
  rw [Category.comp_id]
  exact hE.hom_ext (h₀₂₃.start.trans b₀) (h₀₂₃.stop.trans b₂)
    (h𝒬.triple (fun f _ hD => hP.exists_lift f hD) hA hB
      (h𝒬.pair p.isStronglyCocartesian_fst p.isStronglyCocartesian_snd hx' hy')
      (h𝒬.pair p'.isStronglyCocartesian_fst p'.isStronglyCocartesian_snd hy' hz')) hs'
    (a := l' ≫ placedMul q hs h₀₂₃) (b := r' ≫ placedMul q' hs h₀₁₃)
    (((E.functor 2).map_comp _ _).trans (main.trans ((E.functor 2).map_comp _ _).symm))

end Triples

end PlacedValues

end SatakeTheory

end
