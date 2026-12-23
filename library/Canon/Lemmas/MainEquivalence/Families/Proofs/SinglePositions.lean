import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadArrows
import Canon.Lemmas.MainEquivalence.Families.Proofs.SheafValues

/-!
# Comparisons at single positions

An operation that factors through a tuple maps to the identity of the tuple at each position that
goes to the output.  So a comparison of two objects over a tuple is a family of maps of their
readings at the operations over these identities, with one position each.

## Main definitions and results

* `SatakeTheory.MainEquivalence.RootTuple.single`: a tuple with one position.
* `SatakeTheory.MainEquivalence.ImagedReadings.isOperatorTuple_select`: the readings at the chosen
  positions are the components of a reading.
* `SatakeTheory.MainEquivalence.Comparison.existsUnique_of_single`: comparisons are given by single
  positions.
-/

universe u w

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The tuple with one position has one. -/
theorem PartTuple.card_ofSet_singleton {D : Type w} [Category.{0} D] {F : D ⥤ FinPtd.{w}} {X : D}
    (i : Fin (F.obj X).card) : (PartTuple.ofSet X {i} : PartTuple F).part.card = 1 := by
  classical
  exact Finset.card_eq_one.2 ⟨i, Finset.ext fun j => Set.mem_toFinset.trans
    (Finset.mem_singleton (a := i)).symm⟩

namespace RootTuple

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {ρ : Operation π} {t : O}
  {i : Fin (π.obj t).card}

/-- **A tuple with one of its positions**, through which an operation factors. -/
def single (u : ρ ⟶ Operation.identity t i) : RootTuple ρ where
  tuple := PartTuple.ofSet t {i}
  pre := u.pre
  post := u.post
  fac := (congrArg (u.pre ≫ ·) (Category.id_comp u.post).symm).trans u.fac
  positionMap_eq s := (congrArg _ (PartTuple.position_mem_ofSet s)).trans u.map_root

variable (Y : RootTuple ρ) (j : Fin Y.tuple.part.card)

/-- A chosen position. -/
def toPosition : ρ ⟶ Operation.identity Y.tuple.whole (Y.tuple.position j) where
  pre := Y.pre
  post := Y.post
  fac := (congrArg (Y.pre ≫ ·) (Category.id_comp Y.post)).trans Y.fac
  map_root := Y.positionMap_eq j

variable {Y} in
/-- Every tuple with a position that is selected from another one is one of these. -/
theorem exists_toPosition_eq {i : Fin (π.obj Y.tuple.whole).card}
    {u : ρ ⟶ Operation.identity Y.tuple.whole i} (s : Y ⟶ single u)
    (hs : (operator ρ).map s = 𝟙 _) : ∃ j, ∃ h : Y.tuple.position j = i,
      u = h ▸ Y.toPosition j := by
  let l : Fin (single u).tuple.part.card :=
    ⟨0, (PartTuple.card_ofSet_singleton i).symm ▸ Nat.one_pos⟩
  obtain ⟨j, hj, -⟩ := ((PartTuple.positions π).map_eq_some (Hom.map s) i l).1
    ((congrArg (positionMap π · i) hs).trans ((congrFun (positionMap_id π _) _).trans
      (congrArg some (PartTuple.position_mem_ofSet (s := {i}) l).symm)))
  refine ⟨j, hj, ?_⟩
  subst hj
  exact Operation.Hom.ext ((Hom.pre_map s).symm.trans ((congrArg (Y.pre ≫ ·) hs).trans
    (Category.comp_id _))) ((Category.id_comp _).symm.trans ((congrArg (· ≫ _) hs).symm.trans
      (Hom.map_post s)))

/-- The other positions are forgotten. -/
def select : Y ⟶ single (Y.toPosition j) where
  map := PartTuple.homMk (𝟙 _) fun i hi => by
    refine (congrArg (Option.bind · _) (congrFun (positionMap_id π _) i)).trans
      (PartTuple.select_ofSet.2 ?_)
    rintro rfl
    exact absurd ((Y.tuple.select_eq_some.2 rfl).symm.trans hi) (Option.some_ne_none j)
  pre_map := Category.comp_id _
  map_post := Category.id_comp _

/-- The other positions are those that are forgotten. -/
theorem part_select (l : Fin Y.tuple.part.card) :
    (part ρ).map (Y.select j) l = none ↔ l ≠ j := by
  refine Iff.trans (iff_of_eq (congrArg (· = none) (congrArg (Option.bind · _)
    (congrFun (positionMap_id π _) _)))) (PartTuple.select_ofSet.trans ?_)
  exact not_congr Y.tuple.strictMono.injective.eq_iff

end RootTuple

/-- Arrows over a map that keeps one position are the projections of tuples. -/
theorem isStronglyCocartesian_rho {E : Type*} [Category* E] {P : E ⥤ FinPtd.{w}} {m n : FinPtd.{w}}
    (hn : n.card = 1) {f : m ⟶ n} {j : Fin m.card} (hf : ∀ l, f l = none ↔ l ≠ j) {a b : E}
    {φ : a ⟶ b} (h : P.IsStronglyCocartesian f φ) :
    P.IsStronglyCocartesian (FinPtd.rho.{w} m.card j) φ := by
  obtain ⟨n⟩ := n
  obtain rfl : n = 1 := hn
  have : f = FinPtd.rho.{w} m.card j := funext fun l => by
    by_cases hl : l = j
    · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 fun h => (hf l).1 h hl
      exact hi.trans ((congrArg some (Subsingleton.elim _ _)).trans (if_pos hl).symm)
    · exact ((hf l).2 hl).trans (if_neg hl).symm
  exact this ▸ h

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O}
  {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)} {x₁ y₁ z₁ : 𝒴₁} {x₂ : 𝒴₂} {t : O}

omit [CharZero k] in
/-- Identities lie over identities. -/
theorem eq_id_of_isHomLift {f : t ⟶ t} (h : P₁.IsHomLift f (𝟙 x₁)) : f = 𝟙 t := by
  have e := IsHomLift.fac P₁ f (𝟙 x₁)
  rwa [P₁.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl] at e

namespace ImagedReadings

omit [CharZero k] in
variable (R₁) in
/-- Readings of composites. -/
theorem map_comp_map {ρ : Operation π} {Y Y' Y'' : RootTuple ρ} {f : Y ⟶ Y'} {g : Y' ⟶ Y''}
    {a : x₁ ⟶ y₁} {b : y₁ ⟶ z₁} {h h' h''} (e : P₁.IsHomLift ((RootTuple.operator ρ).map f) a)
    (e' : P₁.IsHomLift ((RootTuple.operator ρ).map g) b) {f' : Y ⟶ Y''} (hf : f ≫ g = f')
    {c : x₁ ⟶ z₁} (hc : a ≫ b = c) (e'' : P₁.IsHomLift ((RootTuple.operator ρ).map f') c) :
    (R₁.read ρ).map (⟨f, a, e⟩ : (⟨Y, x₁, h⟩ : BaseChange _ P₁) ⟶ ⟨Y', y₁, h'⟩) ≫
      (R₁.read ρ).map (⟨g, b, e'⟩ : (⟨Y', y₁, h'⟩ : BaseChange _ P₁) ⟶ ⟨Y'', z₁, h''⟩) =
    (R₁.read ρ).map (⟨f', c, e''⟩ : (⟨Y, x₁, h⟩ : BaseChange _ P₁) ⟶ ⟨Y'', z₁, h''⟩) :=
  ((R₁.read ρ).map_comp _ _).symm.trans (congrArg _ (BaseChange.Hom.ext hf hc))

variable (R₁) in
/-- The reading of an object at one of the chosen positions. -/
@[reducible] def select {ρ : Operation π} (Y : RootTuple ρ) (h : P₁.obj x₁ = Y.tuple.whole)
    (j : Fin Y.tuple.part.card) :
    (R₁.read ρ).obj ⟨Y, x₁, h⟩ ⟶ (R₁.read ρ).obj ⟨RootTuple.single (Y.toPosition j), x₁, h⟩ :=
  (R₁.read ρ).map ⟨Y.select j, 𝟙 x₁, IsHomLift.id h⟩

omit [CharZero k] in
/-- **The readings at the chosen positions** are the components of the reading. -/
theorem isOperatorTuple_select (hR₁ : R₁.KeepsSelections) {ρ : Operation π} (Y : RootTuple ρ)
    (h : P₁.obj x₁ = Y.tuple.whole) :
    IsOperatorTuple (imagedIndex hlift hfac ρ) (R₁.select Y h) := fun j =>
  isStronglyCocartesian_rho (PartTuple.card_ofSet_singleton _) (Y.part_select j)
    (hR₁ (Y.select j) h h (IsHomLift.id h))

/-- Maps to a reading are equal if their components are. -/
theorem hom_ext (hR₁ : R₁.KeepsSelections) {ρ : Operation π} {Y : RootTuple ρ}
    {h : P₁.obj x₁ = Y.tuple.whole} {a} {f g : a ⟶ (R₁.read ρ).obj ⟨Y, x₁, h⟩}
    (e : ∀ j, f ≫ R₁.select Y h j = g ≫ R₁.select Y h j) : f = g :=
  (isOperatorTuple_select hR₁ Y h).hom_ext (Operators.isOperatorCategory_homotopyIndex
    (valueTensor (imagedPrestack q hlift hfac ρ).deRham))
      (Functor.congr_obj (R₁.read_index ρ) ⟨Y, x₁, h⟩) e

end ImagedReadings

namespace Comparison

omit [CharZero k] in
/-- Comparisons with the same maps are equal. -/
theorem ext {c d : Comparison R₁ R₂ Z x₁ x₂} (h : ∀ {ρ : Operation π} (hρ : Z ρ) Y k₁ k₂,
    c.app hρ Y k₁ k₂ = d.app hρ Y k₁ k₂) : c = d := by
  obtain ⟨_, a, _, _, _⟩ := c
  obtain ⟨_, b, _, _, _⟩ := d
  obtain rfl : @a = @b := by
    funext ρ hρ Y k₁ k₂
    exact h hρ Y k₁ k₂
  rfl

variable {h₁ : P₁.obj x₁ = t} {h₂ : P₂.obj x₂ = t}
  (m : ∀ {ρ : Operation π} (_ : Z ρ) {i : Fin (π.obj t).card} (u : ρ ⟶ Operation.identity t i),
    (R₁.read ρ).obj ⟨RootTuple.single u, x₁, h₁⟩ ⟶ (R₂.read ρ).obj ⟨RootTuple.single u, x₂, h₂⟩)
  (hm : ∀ {ρ : Operation π} (hρ : Z ρ) {i : Fin (π.obj t).card} (u : ρ ⟶ Operation.identity t i),
    (imagedIndex hlift hfac ρ).IsHomLift (𝟙 ((RootTuple.part ρ).obj (RootTuple.single u))) (m hρ u))
  (ha : ∀ {ρ σ : Operation π} (hρ : Z ρ) (hσ : Z σ) (v : ρ ⟶ σ) {i : Fin (π.obj t).card}
    (u : σ ⟶ Operation.identity t i), HEq (m hρ (v ≫ u)) ((pullImaged v).map (m hσ u)))

include hm in
/-- The map of readings that is given at single positions. -/
theorem existsUnique_app (hR₁ : R₁.KeepsSelections) (hR₂ : R₂.KeepsSelections) {ρ : Operation π}
    (hρ : Z ρ) (Y : RootTuple ρ) (h₁' : P₁.obj x₁ = Y.tuple.whole)
    (h₂' : P₂.obj x₂ = Y.tuple.whole) :
    ∃! g : (R₁.read ρ).obj ⟨Y, x₁, h₁'⟩ ⟶ (R₂.read ρ).obj ⟨Y, x₂, h₂'⟩,
      (imagedIndex hlift hfac ρ).IsHomLift (𝟙 ((RootTuple.part ρ).obj Y)) g ∧
      ∀ {i} (u : ρ ⟶ Operation.identity t i) (s : Y ⟶ RootTuple.single u)
        (e₁ : P₁.IsHomLift ((RootTuple.operator ρ).map s) (𝟙 x₁))
        (e₂ : P₂.IsHomLift ((RootTuple.operator ρ).map s) (𝟙 x₂)),
        g ≫ (R₂.read ρ).map (⟨s, 𝟙 x₂, e₂⟩ : (⟨Y, x₂, h₂'⟩ : BaseChange _ P₂) ⟶ ⟨_, x₂, h₂⟩) =
          (R₁.read ρ).map (⟨s, 𝟙 x₁, e₁⟩ : (⟨Y, x₁, h₁'⟩ : BaseChange _ P₁) ⟶ ⟨_, x₁, h₁⟩) ≫
            m hρ u := by
  obtain rfl : t = Y.tuple.whole := h₁.symm.trans h₁'
  have hT := ImagedReadings.isOperatorTuple_select hR₂ Y h₂'
  have hO : Operators.IsOperatorCategory (imagedIndex hlift hfac ρ) :=
    Operators.isOperatorCategory_homotopyIndex
      (valueTensor (imagedPrestack q hlift hfac ρ).deRham)
  have hm' : ∀ j, (imagedIndex hlift hfac ρ).IsHomLift (𝟙 (FinPtd.of 1))
      (m hρ (Y.toPosition j)) := fun j =>
    (ULift.ext _ _ (PartTuple.card_ofSet_singleton (F := π) (Y.tuple.position j)) :
      (RootTuple.part ρ).obj (RootTuple.single (Y.toPosition j)) = FinPtd.of 1) ▸ hm hρ _
  have hY₁ : (imagedIndex hlift hfac ρ).obj ((R₁.read ρ).obj ⟨Y, x₁, h₁'⟩) =
    FinPtd.of Y.tuple.part.card := Functor.congr_obj (R₁.read_index ρ) ⟨Y, x₁, h₁'⟩
  obtain ⟨g, ⟨hg, eg⟩, ug⟩ := hO.existsUnique_components (R₂.select Y h₂')
    (Functor.congr_obj (R₂.read_index ρ) ⟨Y, x₂, h₂'⟩) hT _ (eqToHom hY₁)
    (fun j => R₁.select Y h₁' j ≫ m hρ (Y.toPosition j)) fun j => by
      have := (ImagedReadings.isOperatorTuple_select hR₁ Y h₁' j).toIsHomLift
      have := hm' j
      infer_instance
  have hl : ∀ g' : (R₁.read ρ).obj ⟨Y, x₁, h₁'⟩ ⟶ (R₂.read ρ).obj ⟨Y, x₂, h₂'⟩,
      (imagedIndex hlift hfac ρ).IsHomLift (eqToHom hY₁) g' ↔
        (imagedIndex hlift hfac ρ).IsHomLift (𝟙 ((RootTuple.part ρ).obj Y)) g' := fun g' =>
    (iff_of_eq (congrArg (fun f => (imagedIndex hlift hfac ρ).IsHomLift f g')
      (Category.comp_id (eqToHom hY₁)).symm)).trans (IsHomLift.lift_eqToHom_comp_iff _ _ _ hY₁)
  refine ⟨g, ⟨(hl g).1 hg, fun {i} u s e₁ e₂ => ?_⟩,
    fun g' hg' => ug g' ⟨(hl g').2 hg'.1, fun j => hg'.2 (Y.toPosition j) (Y.select j) _ _⟩⟩
  have hs' : (RootTuple.operator ρ).map s = 𝟙 _ := eq_id_of_isHomLift e₁
  obtain ⟨j, rfl, rfl⟩ := RootTuple.exists_toPosition_eq s hs'
  obtain rfl : s = Y.select j := RootTuple.hom_ext hs'
  exact eg j

include hm ha in
/-- **Comparisons are given by single positions.** -/
theorem existsUnique_of_single (hR₁ : R₁.KeepsSelections) (hR₂ : R₂.KeepsSelections) :
    ∃! c : Comparison R₁ R₂ Z x₁ x₂, ∀ {ρ : Operation π} (hρ : Z ρ) {i : Fin (π.obj t).card}
      (u : ρ ⟶ Operation.identity t i), c.app hρ (RootTuple.single u) h₁ h₂ = m hρ u := by
  have key := fun {ρ : Operation π} (hρ : Z ρ) Y h₁' h₂' =>
    (existsUnique_app m hm hR₁ hR₂ hρ Y h₁' h₂').choose_spec
  refine ⟨{ obj_eq := h₁.trans h₂.symm
            app hρ Y h₁' h₂' := (existsUnique_app m hm hR₁ hR₂ hρ Y h₁' h₂').choose
            isHomLift hρ Y h₁' h₂' := (key hρ Y h₁' h₂').1.1
            naturality {ρ} hρ Y Y' f k₁ k₂ k₁' k₂' e₁ e₂ := ?_
            along {ρ σ} hρ hσ v Y k₁ k₂ := ?_ }, fun {ρ} hρ {i} u => ?_, fun c hc => ?_⟩
  · obtain rfl : t = Y'.tuple.whole := h₁.symm.trans k₁'
    refine ImagedReadings.hom_ext hR₂ fun j => ?_
    have e₁' : P₁.IsHomLift ((RootTuple.operator ρ).map (Y'.select j)) (𝟙 x₁) := IsHomLift.id k₁'
    have e₂' : P₂.IsHomLift ((RootTuple.operator ρ).map (Y'.select j)) (𝟙 x₂) := IsHomLift.id k₂'
    have i₁ : P₁.IsHomLift ((RootTuple.operator ρ).map (f ≫ Y'.select j)) (𝟙 x₁) :=
      inferInstanceAs (P₁.IsHomLift ((RootTuple.operator ρ).map f ≫ 𝟙 _) (𝟙 x₁))
    have i₂ : P₂.IsHomLift ((RootTuple.operator ρ).map (f ≫ Y'.select j)) (𝟙 x₂) :=
      inferInstanceAs (P₂.IsHomLift ((RootTuple.operator ρ).map f ≫ 𝟙 _) (𝟙 x₂))
    have r := (key hρ Y k₁ k₂).1.2 (Y'.toPosition j) (f ≫ Y'.select j) i₁ i₂
    have r' := (key hρ Y' k₁' k₂').1.2 (Y'.toPosition j) (Y'.select j) e₁' e₂'
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) r').trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (R₁.map_comp_map e₁ e₁' rfl
        (Category.comp_id _) i₁)).trans (r.symm.trans ((congrArg (_ ≫ ·) (R₂.map_comp_map e₂ e₂' rfl
          (Category.comp_id _) i₂).symm).trans (Category.assoc _ _ _).symm)))))
  · obtain rfl : t = Y.tuple.whole := h₁.symm.trans k₁
    have E₁ := Functor.congr_obj (R₁.moveBase_read v) ⟨Y, x₁, k₁⟩
    have E₂ := Functor.congr_obj (R₂.moveBase_read v) ⟨Y, x₂, k₂⟩
    refine (conj_eqToHom_iff_heq _ _ E₁ E₂).1 ?_
    refine ImagedReadings.hom_ext hR₂ fun j => ?_
    have r := (key hσ Y k₁ k₂).1.2 (Y.toPosition j) (Y.select j) (IsHomLift.id k₁)
      (IsHomLift.id k₂)
    have r' := (key hρ ((RootTuple.along v).obj Y) k₁ k₂).1.2 (v ≫ Y.toPosition j)
      (((RootTuple.along v).obj Y).select j) (IsHomLift.id k₁) (IsHomLift.id k₂)
    have r₁ := Functor.hcongr_hom (R₁.moveBase_read v) (⟨Y.select j, 𝟙 x₁, IsHomLift.id k₁⟩ :
      (⟨Y, x₁, k₁⟩ : BaseChange _ P₁) ⟶ ⟨RootTuple.single (Y.toPosition j), x₁, k₁⟩)
    have r₂ := Functor.hcongr_hom (R₂.moveBase_read v) (⟨Y.select j, 𝟙 x₂, IsHomLift.id k₂⟩ :
      (⟨Y, x₂, k₂⟩ : BaseChange _ P₂) ⟶ ⟨RootTuple.single (Y.toPosition j), x₂, k₂⟩)
    have E₁' := Functor.congr_obj (R₁.moveBase_read v)
      ⟨RootTuple.single (Y.toPosition j), x₁, k₁⟩
    have E₂' := Functor.congr_obj (R₂.moveBase_read v)
      ⟨RootTuple.single (Y.toPosition j), x₂, k₂⟩
    refine r'.trans (eq_of_heq ((heq_comp E₁ E₁' E₂' r₁ (ha hρ hσ v _)).trans ?_))
    refine (heq_of_eq (((pullImaged v).map_comp _ _).symm.trans ((congrArg (pullImaged v).map
      r.symm).trans ((pullImaged v).map_comp _ _)))).trans ?_
    exact (heq_comp E₁ E₂ E₂' ((conj_eqToHom_iff_heq _ _ E₁ E₂).1 rfl) r₂).symm
  · have r := (key hρ (RootTuple.single u) h₁ h₂).1.2 u (𝟙 _) (IsHomLift.id h₁) (IsHomLift.id h₂)
    exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) ((R₂.read ρ).map_id _).symm).trans
      (r.trans ((congrArg (· ≫ _) ((R₁.read ρ).map_id _)).trans (Category.id_comp _))))
  · refine Comparison.ext fun {ρ} hρ Y k₁ k₂ => (key hρ Y k₁ k₂).2 _ ⟨c.isHomLift hρ Y k₁ k₂,
      fun u s e₁ e₂ => (c.naturality hρ s k₁ k₂ h₁ h₂ e₁ e₂).symm.trans
        (congrArg (_ ≫ ·) (hc hρ u))⟩

end Comparison

end SatakeTheory.MainEquivalence

end
