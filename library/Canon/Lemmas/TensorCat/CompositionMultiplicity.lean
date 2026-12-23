/-
Jordan–Hölder series of subobjects and the weighted series of the Jordan–Hölder lemmas.
-/
import Canon.CategoryTheory.Abelian.CompositionMultiplicity
import Canon.Lemmas.TensorCat.JordanHolder

/-!
# Composition multiplicities and weighted Jordan–Hölder series

The Jordan–Hölder series of `Canon.CategoryTheory.Abelian.CompositionMultiplicity` are chains
of subobjects; those of `Canon.Lemmas.TensorCat.JordanHolder` are built step by step and carry
a weight. This file passes from one form to the other and transfers the Jordan–Hölder theorem
and the additivity of weights to `CategoryTheory.Abelian.compositionMultiplicity`.

## Main results

* `CategoryTheory.Abelian.IsJordanHolderSeries.compositionValue`: a series of subobjects of
  `X` is a weighted series of `X`, the weight being the sum over its steps.
* `CategoryTheory.Abelian.exists_isJordanHolderSeries_iff`: an object has a Jordan–Hölder
  series of subobjects exactly when it has a weighted series.
* `CategoryTheory.Abelian.IsJordanHolderSeries.seriesMultiplicity_eq`,
  `CategoryTheory.Abelian.IsJordanHolderSeries.length_eq`: the Jordan–Hölder theorem for
  series of subobjects.
* `CategoryTheory.Abelian.compositionMultiplicity_eq_of_compositionValue`: `[X : Y]` is the
  weight of any weighted series of `X` for the indicator of the isomorphism class of `Y`.
* `CategoryTheory.Abelian.eq_of_additive_of_compositionValue`: an additive function with the
  values of `[· : Y]` on zero objects and on simple objects has its values on every object
  with a series.
-/

namespace CategoryTheory.Abelian

open Limits TensorCat

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] {M : Type w} [AddCommMonoid M]

open Classical in
/-- The weight of a pair of subobjects `A`, `B` of `X` for a function `φ` on objects: the
value of `φ` at the quotient `B / A` when `A` is contained in `B`, and zero otherwise. -/
noncomputable def stepWeight (φ : C → M) {X : C} (A B : Subobject X) : M :=
  if h : A ≤ B then φ (cokernel (Subobject.ofLE A B h)) else 0

/-- For subobjects `A ≤ B` of `X`, the weight `stepWeight φ A B` is the value of `φ` at the quotient
of `B` by `A`. -/
theorem stepWeight_of_le (φ : C → M) {X : C} {A B : Subobject X} (h : A ≤ B) :
    stepWeight φ A B = φ (cokernel (Subobject.ofLE A B h)) :=
  dif_pos h

/-- The zero subobject is a zero object. -/
theorem isZero_bot (X : C) : IsZero ((⊥ : Subobject X) : C) :=
  (isZero_zero C).of_iso Subobject.botCoeIsoZero

/-- A chain of subobjects of `X` that starts at zero and whose quotients are simple, given as
a function on `Fin (n + 1)`, is a weighted Jordan–Hölder series of its last term; its weight
is the sum of the weights of its steps. -/
theorem compositionValue_of_chain (φ : C → M) {X : C} (n : ℕ) (f : Fin (n + 1) → Subobject X)
    (h0 : f 0 = ⊥) (hstep : ∀ i : Fin n, (f i.castSucc, f i.succ) ∈ simpleQuotient X) :
    CompositionValue φ ((f (Fin.last n) : Subobject X) : C)
      (∑ i : Fin n, stepWeight φ (f i.castSucc) (f i.succ)) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero, show Fin.last 0 = 0 from rfl, h0]
    exact CompositionValue.zero _ (isZero_bot X)
  | succ n ih =>
    have ih' := ih (fun i => f i.castSucc) h0 fun i => by
      have := hstep i.castSucc
      rwa [Fin.succ_castSucc] at this
    obtain ⟨hle, hsimple⟩ :
        ∃ h : f (Fin.last n).castSucc ≤ f (Fin.last n).succ,
          Simple (cokernel (Subobject.ofLE _ _ h)) := hstep (Fin.last n)
    have hstep' := CompositionValue.step (φ := φ) (Subobject.ofLE _ _ hle)
      (cokernel.π (Subobject.ofLE _ _ hle)) (cokernel.condition _) inferInstance
      ⟨cokernelIsCokernel _⟩ ih' hsimple
    rw [Fin.sum_univ_castSucc, stepWeight_of_le φ hle, ← Fin.succ_last]
    simp_rw [Fin.succ_castSucc]
    exact hstep'

/-- A Jordan–Hölder series of subobjects of `X` is a weighted Jordan–Hölder series of `X`;
its weight is the sum of the weights of its steps. -/
theorem IsJordanHolderSeries.compositionValue (φ : C → M) {X : C}
    {s : RelSeries (simpleQuotient X)} (hs : IsJordanHolderSeries s) :
    CompositionValue φ X (∑ i : Fin s.length, stepWeight φ (s i.castSucc) (s i.succ)) := by
  have h := compositionValue_of_chain φ s.length s.toFun hs.1 s.step
  have hlast : s.toFun (Fin.last s.length) = ⊤ := hs.2
  rw [hlast] at h
  exact h.of_iso (asIso (⊤ : Subobject X).arrow)

open Classical in
/-- The indicator function of the isomorphism class of `Y`: it is `1` at the objects isomorphic
to `Y` and `0` at the others. -/
noncomputable def isoIndicator (Y Z : C) : ℕ :=
  if Nonempty (Z ≅ Y) then 1 else 0

omit [Abelian C] in
/-- The indicator function of the isomorphism class of `Y` takes the same value on isomorphic
objects. -/
theorem isoIndicator_congr (Y : C) {S T : C} (e : S ≅ T) :
    isoIndicator Y S = isoIndicator Y T := by
  classical
  exact if_congr ⟨fun ⟨f⟩ => ⟨e.symm ≪≫ f⟩, fun ⟨f⟩ => ⟨e ≪≫ f⟩⟩ rfl rfl

open Classical in
/-- For the indicator function of the isomorphism class of `Y`, the weight of a pair of
subobjects is `1` when their quotient is isomorphic to `Y` and `0` otherwise. -/
theorem stepWeight_isoIndicator (Y : C) {X : C} (A B : Subobject X) :
    stepWeight (isoIndicator Y) A B = if IsQuotientIso A B Y then 1 else 0 := by
  by_cases h : A ≤ B
  · rw [stepWeight_of_le _ h]
    exact if_congr ⟨fun e => ⟨h, e⟩, fun ⟨_, e⟩ => e⟩ rfl rfl
  · rw [stepWeight, dif_neg h, if_neg fun ⟨h', _⟩ => h h']

open Classical in
/-- The multiplicity of `Y` in a chain of subobjects as a sum over the steps of the chain. -/
theorem seriesMultiplicity_eq_sum {X : C} (s : RelSeries (simpleQuotient X)) (Y : C) :
    seriesMultiplicity s Y =
      ∑ i : Fin s.length, if IsQuotientIso (s i.castSucc) (s i.succ) Y then 1 else 0 := by
  rw [seriesMultiplicity, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

/-- A Jordan–Hölder series of subobjects of `X` is a weighted series of `X` for the indicator
function of the isomorphism class of `Y`, of weight the multiplicity of `Y` in it. -/
theorem IsJordanHolderSeries.compositionValue_seriesMultiplicity {X : C}
    {s : RelSeries (simpleQuotient X)} (hs : IsJordanHolderSeries s) (Y : C) :
    CompositionValue (isoIndicator Y) X (seriesMultiplicity s Y) := by
  classical
  rw [seriesMultiplicity_eq_sum]
  simp_rw [← stepWeight_isoIndicator]
  exact hs.compositionValue _

/-- A Jordan–Hölder series of subobjects of `X` is a weighted series of `X` for the constant
function `1`, of weight its number of steps. -/
theorem IsJordanHolderSeries.compositionValue_length {X : C}
    {s : RelSeries (simpleQuotient X)} (hs : IsJordanHolderSeries s) :
    CompositionValue (fun _ : C => (1 : ℕ)) X s.length := by
  have h := hs.compositionValue (fun _ : C => (1 : ℕ))
  have hone : ∀ i : Fin s.length,
      stepWeight (fun _ : C => (1 : ℕ)) (s i.castSucc) (s i.succ) = 1 := by
    intro i
    obtain ⟨hle, -⟩ : ∃ h : s i.castSucc ≤ s i.succ,
      Simple (cokernel (Subobject.ofLE _ _ h)) := s.step i
    exact stepWeight_of_le _ hle
  simp_rw [hone] at h
  simpa using h

/-- **The Jordan–Hölder theorem** for series of subobjects: any two Jordan–Hölder series of
`X` contain `Y` with the same multiplicity. -/
theorem IsJordanHolderSeries.seriesMultiplicity_eq {X : C} {s t : RelSeries (simpleQuotient X)}
    (hs : IsJordanHolderSeries s) (ht : IsJordanHolderSeries t) (Y : C) :
    seriesMultiplicity s Y = seriesMultiplicity t Y :=
  CompositionValue.unique (fun _ _ e => isoIndicator_congr Y e)
    (hs.compositionValue_seriesMultiplicity Y) (ht.compositionValue_seriesMultiplicity Y)

/-- Any two Jordan–Hölder series of `X` have the same number of steps. -/
theorem IsJordanHolderSeries.length_eq {X : C} {s t : RelSeries (simpleQuotient X)}
    (hs : IsJordanHolderSeries s) (ht : IsJordanHolderSeries t) : s.length = t.length :=
  CompositionValue.length_unique hs.compositionValue_length ht.compositionValue_length

/-- The zero subobject of a zero object is the whole object. -/
theorem bot_eq_top_of_isZero {X : C} (hX : IsZero X) : (⊥ : Subobject X) = ⊤ :=
  le_antisymm bot_le (Subobject.le_of_comm 0 (hX.eq_of_tgt _ _))

/-- The image of a subobject `A` of `X` under a monomorphism `i : X ⟶ Y` has the same
underlying object as `A`. -/
noncomputable def mapObjIso {X Y : C} (i : X ⟶ Y) [Mono i] (A : Subobject X) :
    (((Subobject.map i).obj A : Subobject Y) : C) ≅ (A : C) :=
  Subobject.isoOfEqMk _ (A.arrow ≫ i) (by
    conv_lhs => rw [← Subobject.mk_arrow A]
    exact Subobject.map_mk A.arrow i)

omit [Abelian C] in
/-- The isomorphism `mapObjIso i A` is compatible with the inclusions: followed by `A.arrow ≫ i` it
is the inclusion of the image of `A` under `i`. -/
@[reassoc]
theorem mapObjIso_hom_arrow {X Y : C} (i : X ⟶ Y) [Mono i] (A : Subobject X) :
    (mapObjIso i A).hom ≫ A.arrow ≫ i = ((Subobject.map i).obj A).arrow :=
  Subobject.ofLEMk_comp _

/-- Pushing two subobjects `A ≤ B` of `X` forward along a monomorphism `X ⟶ Y` does not
change their quotient. -/
noncomputable def cokernelMapIso {X Y : C} (i : X ⟶ Y) [Mono i] {A B : Subobject X}
    (h : A ≤ B) :
    cokernel (Subobject.ofLE ((Subobject.map i).obj A) ((Subobject.map i).obj B)
      ((Subobject.map i).monotone h)) ≅ cokernel (Subobject.ofLE A B h) :=
  cokernel.mapIso _ _ (mapObjIso i A) (mapObjIso i B) (by
    rw [← cancel_mono (B.arrow ≫ i), Category.assoc, Category.assoc, mapObjIso_hom_arrow,
      Subobject.ofLE_arrow, Subobject.ofLE_arrow_assoc, mapObjIso_hom_arrow])

/-- Pushing subobjects forward along a monomorphism keeps the relation "contained with simple
quotient". -/
theorem map_mem_simpleQuotient {X Y : C} (i : X ⟶ Y) [Mono i] {A B : Subobject X}
    (h : (A, B) ∈ simpleQuotient X) :
    ((Subobject.map i).obj A, (Subobject.map i).obj B) ∈ simpleQuotient Y := by
  obtain ⟨hle, hsimple⟩ : ∃ h : A ≤ B, Simple (cokernel (Subobject.ofLE A B h)) := h
  exact ⟨(Subobject.map i).monotone hle, Simple.of_iso (cokernelMapIso i hle)⟩

/-- The subobject of `Y` given by a monomorphism `i : X ⟶ Y` with a simple cokernel is
contained in `Y` with simple quotient. -/
theorem mk_top_mem_simpleQuotient {X Y Z : C} (i : X ⟶ Y) [Mono i] (p : Y ⟶ Z) (w : i ≫ p = 0)
    (hp : IsColimit (CokernelCofork.ofπ p w)) [Simple Z] :
    (Subobject.mk i, ⊤) ∈ simpleQuotient Y := by
  refine ⟨le_top, ?_⟩
  have e : cokernel (Subobject.ofLE (Subobject.mk i) ⊤ le_top) ≅ Z :=
    cokernel.mapIso _ i (Subobject.underlyingIso i) (asIso (⊤ : Subobject Y).arrow) (by
      rw [asIso_hom, Subobject.ofLE_arrow, Subobject.underlyingIso_hom_comp_eq_mk]) ≪≫
      (cokernelIsCokernel i).coconePointUniqueUpToIso hp
  exact Simple.of_iso e

/-- An object with a weighted Jordan–Hölder series has a Jordan–Hölder series of
subobjects. -/
theorem exists_isJordanHolderSeries_of_compositionValue {φ : C → M} {X : C} {a : M}
    (h : CompositionValue φ X a) :
    ∃ s : RelSeries (simpleQuotient X), IsJordanHolderSeries s := by
  refine h.induction
    (P := fun X => ∃ s : RelSeries (simpleQuotient X), IsJordanHolderSeries s)
    (fun X hX => ?_) ?_
  · exact ⟨RelSeries.singleton _ ⊥, RelSeries.head_singleton _,
      (RelSeries.last_singleton _).trans (bot_eq_top_of_isZero hX)⟩
  · rintro X Y Z i p w hi ⟨hp⟩ ⟨s, hs⟩ hZ
    let f : (simpleQuotient X).Hom (simpleQuotient Y) :=
      ⟨(Subobject.map i).obj, fun h => map_mem_simpleQuotient i h⟩
    have hlast : ((s.map f).last, ⊤) ∈ simpleQuotient Y := by
      have h1 : (s.map f).last = Subobject.mk i := by
        rw [RelSeries.last_map, hs.2]
        exact Subobject.map_top i
      rw [h1]
      exact mk_top_mem_simpleQuotient i p w hp
    refine ⟨(s.map f).snoc ⊤ hlast, ?_, RelSeries.last_snoc _ _ _⟩
    rw [RelSeries.head_snoc, RelSeries.head_map, hs.1]
    exact Subobject.map_bot i

/-- An object has a Jordan–Hölder series of subobjects exactly when it has a weighted
Jordan–Hölder series. -/
theorem exists_isJordanHolderSeries_iff {X : C} :
    (∃ s : RelSeries (simpleQuotient X), IsJordanHolderSeries s) ↔
      ∃ n : ℕ, CompositionValue (fun _ : C => (1 : ℕ)) X n :=
  ⟨fun ⟨_, hs⟩ => ⟨_, hs.compositionValue_length⟩, fun ⟨_, h⟩ =>
    exists_isJordanHolderSeries_of_compositionValue h⟩

/-- `[X : Y]` is the multiplicity of `Y` in every Jordan–Hölder series of `X`. -/
theorem compositionMultiplicity_eq {X : C} {s : RelSeries (simpleQuotient X)}
    (hs : IsJordanHolderSeries s) (Y : C) :
    compositionMultiplicity X Y = seriesMultiplicity s Y := by
  have h : ∃ s : RelSeries (simpleQuotient X), IsJordanHolderSeries s := ⟨s, hs⟩
  rw [compositionMultiplicity, dif_pos h]
  exact h.choose_spec.seriesMultiplicity_eq hs Y

/-- `[X : Y] = 0` when `X` has no Jordan–Hölder series. -/
theorem compositionMultiplicity_of_not_exists {X : C}
    (h : ¬ ∃ s : RelSeries (simpleQuotient X), IsJordanHolderSeries s) (Y : C) :
    compositionMultiplicity X Y = 0 := by
  rw [compositionMultiplicity, dif_neg h]

/-- `[X : Y]` is the weight of every weighted Jordan–Hölder series of `X` for the indicator
function of the isomorphism class of `Y`. -/
theorem compositionMultiplicity_eq_of_compositionValue {X Y : C} {n : ℕ}
    (h : CompositionValue (isoIndicator Y) X n) : compositionMultiplicity X Y = n := by
  obtain ⟨s, hs⟩ := exists_isJordanHolderSeries_of_compositionValue h
  rw [compositionMultiplicity_eq hs]
  exact CompositionValue.unique (fun _ _ e => isoIndicator_congr Y e)
    (hs.compositionValue_seriesMultiplicity Y) h

/-- For an object `X` with a Jordan–Hölder series, `[X : Y]` is the weight of a weighted
Jordan–Hölder series of `X` for the indicator function of the isomorphism class of `Y`. -/
theorem compositionValue_compositionMultiplicity {X : C}
    (h : ∃ s : RelSeries (simpleQuotient X), IsJordanHolderSeries s) (Y : C) :
    CompositionValue (isoIndicator Y) X (compositionMultiplicity X Y) := by
  obtain ⟨s, hs⟩ := h
  rw [compositionMultiplicity_eq hs]
  exact hs.compositionValue_seriesMultiplicity Y

/-- A function on objects that vanishes on zero objects, is additive on short exact sequences
and is the indicator function of the isomorphism class of `Y` on simple objects takes the
value `n` on every object with a weighted Jordan–Hölder series of weight `n` for that
indicator function. -/
theorem eq_of_additive_of_compositionValue (Y : C) (m : C → ℕ) (h0 : ∀ X : C, IsZero X → m X = 0)
    (hadd : ∀ S : ShortComplex C, S.ShortExact → m S.X₂ = m S.X₁ + m S.X₃)
    (hsimple : ∀ S : C, Simple S → m S = isoIndicator Y S) {X : C} {n : ℕ}
    (h : CompositionValue (isoIndicator Y) X n) : m X = n := by
  induction h with
  | zero X hX => exact h0 X hX
  | @step X Y' Z a i p w hi hp _ hZ ih =>
    have hepi : Epi p := epi_of_step i p w hp
    obtain ⟨hp⟩ := hp
    have hS : (ShortComplex.mk i p w).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ hp) hi hepi
    rw [hadd _ hS, ih, hsimple Z hZ]

end CategoryTheory.Abelian
