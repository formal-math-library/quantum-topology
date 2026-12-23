import Canon.Lemmas.MainEquivalence.ChainPoles.ChainMoves
import Canon.Lemmas.MainEquivalence.StandardChains.ImagePoles
import Canon.Lemmas.MainEquivalence.StandardChains.UnitMaps

/-!
# Modifications by a cocharacter

The last bundle of a chain may be the first one modified by a cocharacter `κ` at an equation of the
labels.  Maps of chains that keep the parameters, all labels and all inputs do not change this.

## Main definitions and results

* `MainEquivalence.IsCocharacterMove`: two bundles of a chain that differ by a cocharacter.
* `MainEquivalence.IsCocharacterStep`: the last bundle of a chain and the first one.
* `MainEquivalence.IsCocharacterStep.image`, `MainEquivalence.IsCocharacterStep.of_image`
* `MainEquivalence.isCocharacterStep_of_units`: steps of a chain glued by a cocharacter.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra ClassicalLanglands
  LanglandsStatement LanglandsSpectral FactorisationOperation
open LanglandsTheory (cocharacterPoint_comp)
open LanglandsTheory.ChainMoves
open LanglandsTheory.LoopFamilies
open LanglandsStatement.ChainPoint (startNode endNode)
open LanglandsStatement.GrassmannianPoint (cocharacterPoint)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory (LabelFunctions NodeFunctions mapUnit setMultiplicity unitOrOne val_unitOrOne)

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ)
  (κ : Λ →+ ℤ)

/-- On the disc of `N` the bundles at two nodes **differ by `κ`**: sections of them differ by the
value of `κ` at an equation of the labels of the first node. -/
def IsCocharacterMove (C : ChainPoint.{u, u + 1} X (hopfGroup k H))
    {n₀ n₁ N : ChainNode C.operation} (h₀ : n₀ ≤ N) (h₁ : n₁ ≤ N) : Prop :=
  ∃ (s₀ : Disc C n₀ ⟶ (C.torsor n₀).tot) (hs₀ : s₀ ≫ (C.torsor n₀).proj = 𝟙 _)
    (s₁ : Disc C n₁ ⟶ (C.torsor n₁).tot) (hs₁ : s₁ ≫ (C.torsor n₁).proj = 𝟙 _)
    (f : NodeFunctions C.points n₀) (u : (NodeFunctions C.points N)ˣ),
    graphsFunctionsIdeal (n₀.disc C.points) = Ideal.span {f} ∧
      (functionsFunctor.map (ChainNode.discHom C.disjoint h₀)).hom f = u ∧
        IsMove h₀ h₁ hs₀ hs₁ (cocharacterPoint T κ u)

/-- The last bundle of a chain **is the first one modified by `κ`** at an equation of the labels,
which lie in `V`. -/
def IsCocharacterStep (V : X.left.Opens) (C : ChainPoint.{u, u + 1} X (hopfGroup k H)) : Prop :=
  (∀ i, ⊤ ≤ (C.points i).left ⁻¹ᵁ V) ∧ ∃ h : (colour C.operation).isHecke = true,
    IsCocharacterMove T κ C (start_le_off h) ((endNode h).around_le_offPoints Set.univ)

variable {T κ} {V : X.left.Opens} {B C : ChainPoint.{u, u + 1} X (hopfGroup k H)}

/-- Bundles that differ by `κ` on a disc do so on smaller ones. -/
theorem IsCocharacterMove.restrict {n₀ n₁ N N' : ChainNode C.operation} {h₀ : n₀ ≤ N} {h₁ : n₁ ≤ N}
    (h : IsCocharacterMove T κ C h₀ h₁) (h' : N ≤ N') :
    IsCocharacterMove T κ C (h₀.trans h') (h₁.trans h') := by
  obtain ⟨s₀, hs₀, s₁, hs₁, f, u, hf, hu, hb⟩ := h
  have e : ChainNode.discHom C.disjoint h₀ ≫ ChainNode.discHom C.disjoint h' =
      ChainNode.discHom C.disjoint (h₀.trans h') := PuncturedDiscData.Hom.ext (Category.id_comp _)
  have e' := (functionsFunctor.map_comp _ _).symm.trans (congrArg functionsFunctor.map e)
  have e'' : (functionsFunctor.map (ChainNode.discHom C.disjoint h')).hom
      ((functionsFunctor.map (ChainNode.discHom C.disjoint h₀)).hom f) =
        (functionsFunctor.map (ChainNode.discHom C.disjoint (h₀.trans h'))).hom f :=
    congr(($e').hom f)
  refine ⟨s₀, hs₀, s₁, hs₁, f, mapUnit (ChainNode.discHom C.disjoint h') u, hf,
    e''.symm.trans (congrArg _ hu), ?_⟩
  exact (congrArg (IsMove (h₀.trans h') (h₁.trans h') hs₀ hs₁) (cocharacterPoint_comp (P := T) κ u
    (functionsFunctor.map (ChainNode.discHom C.disjoint h')))).mp (hb.restrict h')

/-- The same at equal nodes. -/
theorem IsCocharacterMove.congr {n₀ n₁ n₀' n₁' N : ChainNode C.operation} {h₀ : n₀ ≤ N}
    {h₁ : n₁ ≤ N} (h : IsCocharacterMove T κ C h₀ h₁) (e₀ : n₀ = n₀') (e₁ : n₁ = n₁')
    {h₀' : n₀' ≤ N} {h₁' : n₁' ≤ N} : IsCocharacterMove T κ C h₀' h₁' := by
  subst e₀ e₁
  exact h

variable (m : ChainPoint.Hom B C) [IsIso m.map]

/-- Bundles of an image differ by `κ` if those that they come from do. -/
theorem IsCocharacterMove.image {n₀ n₁ N : ChainNode C.operation} {h₀ : n₀ ≤ N} {h₁ : n₁ ≤ N}
    (h : IsCocharacterMove T κ B (ChainNode.lift_monotone m.operation h₀)
      (ChainNode.lift_monotone m.operation h₁)) : IsCocharacterMove T κ C h₀ h₁ := by
  obtain ⟨s₀, hs₀, s₁, hs₁, f, u, hf, hu, hb⟩ := h
  let L (n : ChainNode C.operation) := imageHom m (le_refl (n.lift m.operation))
  have hL (n) : IsIso (L n) := isIso_imageHom m n
  refine ⟨_, imageSection_proj m (hs := hs₀) (h := le_rfl), _,
    imageSection_proj m (hs := hs₁) (h := le_rfl), (functionsFunctor.map (L n₀)).hom f,
    mapUnit (L N) u, ?_, ?_, ?_⟩
  · rw [← map_graphsFunctionsIdeal_of_isIso (L n₀), hf, Ideal.map_span, Set.image_singleton]
    rfl
  · refine (map_map_functions (g₂ := L N) (f₂ := ChainNode.discHom B.disjoint
      (ChainNode.lift_monotone m.operation h₀))
        ((Category.comp_id _).trans (Category.id_comp _).symm) f).trans ?_
    exact congrArg (functionsFunctor.map (L N)).hom hu
  · exact (congrArg (IsMove h₀ h₁ (imageSection_proj m) (imageSection_proj m))
      (cocharacterPoint_comp (P := T) κ u (functionsFunctor.map (L N)))).mp
        (isMove_image m le_rfl le_rfl le_rfl hb)

/-- If bundles of an image differ by `κ`, so do those that they come from. -/
theorem IsCocharacterMove.of_image {n₀ n₁ N : ChainNode C.operation} {h₀ : n₀ ≤ N} {h₁ : n₁ ≤ N}
    (h : IsCocharacterMove T κ C h₀ h₁) :
    IsCocharacterMove T κ B (ChainNode.lift_monotone m.operation h₀)
      (ChainNode.lift_monotone m.operation h₁) := by
  obtain ⟨s₀, hs₀, s₁, hs₁, f, u, hf, hu, hb⟩ := h
  let L (n : ChainNode C.operation) := imageHom m (le_refl (n.lift m.operation))
  have hL (n) : IsIso (L n) := isIso_imageHom m n
  obtain ⟨σ₀, hσ₀, rfl⟩ := exists_imageSection_eq m rfl s₀ hs₀
  obtain ⟨σ₁, hσ₁, rfl⟩ := exists_imageSection_eq m rfl s₁ hs₁
  obtain ⟨b, hb', -⟩ := existsUnique_isMove (ChainNode.lift_monotone m.operation h₀)
    (ChainNode.lift_monotone m.operation h₁) hσ₀ hσ₁
  have e : mapUnit (L N) (mapUnit (inv (L N)) u) = u := Units.ext (map_inv_functions (L N) u.1)
  refine ⟨σ₀, hσ₀, σ₁, hσ₁, (functionsFunctor.map (inv (L n₀))).hom f, mapUnit (inv (L N)) u,
    ?_, ?_, ?_⟩
  · rw [← map_graphsFunctionsIdeal_of_isIso (inv (L n₀)), hf, Ideal.map_span, Set.image_singleton]
    rfl
  · have hi : Function.Injective (functionsFunctor.map (L N)).hom :=
      Function.LeftInverse.injective (g := (inv (functionsFunctor.map (L N))).hom) fun a =>
        congr(($(IsIso.hom_inv_id (functionsFunctor.map (L N)))).hom a)
    refine hi ((map_map_functions (g₂ := ChainNode.discHom C.disjoint h₀) (f₂ := L n₀)
      ((Category.id_comp _).trans (Category.comp_id _).symm) _).trans ?_)
    exact (congrArg _ (map_inv_functions (L n₀) f)).trans (hu.trans (congrArg Units.val e).symm)
  · have := isIso_imageMap m (n := N.lift m.operation) rfl
    obtain rfl : b = cocharacterPoint T κ (mapUnit (inv (L N)) u) := by
      refine (cancel_epi (imageMap m (le_refl (N.lift m.operation)))).1 ?_
      refine ((isMove_image m le_rfl le_rfl le_rfl hb').unique hb).trans ?_
      exact (congrArg (cocharacterPoint T κ) e).symm.trans
        (cocharacterPoint_comp (P := T) κ _ (functionsFunctor.map (L N))).symm
    exact hb'

variable (hm : inputsBelow m.operation = heckeInputs B.operation)
  (hl : Function.Surjective (labelMap m.operation)) (hB : (colour B.operation).isHecke = true)
  (hC : (colour C.operation).isHecke = true)

include hm hl in
omit [IsAlgClosed k] [IsIso m.map] in
/-- The cuts of the image lift to the cuts of the chain. -/
theorem lift_around_eq : ((startNode hC).around Set.univ).lift m.operation =
      (startNode hB).around Set.univ ∧
    ((endNode hC).around Set.univ).lift m.operation = (endNode hB).around Set.univ := by
  have l₀ := lift_inputs_eq_empty m hm hl (n := (startNode hC).around Set.univ) ⟨rfl, rfl, rfl⟩
  have l₁ := lift_inputs_eq_heckeInputs m hm hl (n := (endNode hC).around Set.univ) ⟨rfl, rfl, rfl⟩
  exact ⟨ChainNode.ext l₀.1 l₀.2.1 l₀.2.2, ChainNode.ext l₁.1 l₁.2.1 l₁.2.2⟩

include hl in
omit [IsAlgClosed k] [IsIso m.map] in
/-- So does the node off the labels. -/
theorem lift_offPoints_equiv : (endNode hB).offPoints Set.univ ≤
      ((endNode hC).offPoints Set.univ).lift m.operation ∧
    ((endNode hC).offPoints Set.univ).lift m.operation ≤ (endNode hB).offPoints Set.univ := by
  have h : (((endNode hC).offPoints Set.univ).lift m.operation).punctured = Set.univ :=
    Set.image_univ.trans hl.range_eq
  exact ⟨⟨Set.subset_univ _, fun j _ _ => h ▸ Set.mem_univ j, fun _ _ j _ _ => h ▸ Set.mem_univ j⟩,
    ⟨(Set.subset_univ _).trans (h.ge.trans (ChainNode.punctured_subset _)),
      fun j _ _ => Set.mem_univ j, fun _ _ j _ _ => Set.mem_univ j⟩⟩

include hm hl in
/-- **Modifications by a cocharacter go to such modifications** along maps with the same labels and
inputs. -/
theorem IsCocharacterStep.image (hC : (colour C.operation).isHecke = true)
    (h : IsCocharacterStep T κ V B) : IsCocharacterStep T κ V C := by
  obtain ⟨hV, hB, h⟩ := h
  obtain ⟨e₀, e₁⟩ := lift_around_eq m hm hl hB hC
  refine ⟨fun i => ?_, hC, IsCocharacterMove.image m
    ((h.restrict (lift_offPoints_equiv m hl hB hC).1).congr e₀.symm e₁.symm)⟩
  rw [m.points_eq]
  exact (testHom m.map).left.preimage_mono (hV _)

include hm hl in
/-- **Modifications by a cocharacter come from such modifications** along maps with the same labels
and inputs. -/
theorem IsCocharacterStep.of_image (h : IsCocharacterStep T κ V C) : IsCocharacterStep T κ V B := by
  obtain ⟨hV, hC, h⟩ := h
  have hB : (colour B.operation).isHecke = true :=
    m.operation.post.hecke_of_meets m.operation.map_root hC
  obtain ⟨e₀, e₁⟩ := lift_around_eq m hm hl hB hC
  refine ⟨fun i => ?_, hB, ((IsCocharacterMove.of_image m h).restrict
    (lift_offPoints_equiv m hl hB hC).2).congr e₀ e₁⟩
  obtain ⟨i, rfl⟩ := hl i
  have e : B.points (labelMap m.operation i) = testHom (inv m.map) ≫ C.points i := by
    rw [m.points_eq, ← Category.assoc, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id,
      PuncturedDiscData.testHom_id, Category.id_comp]
  rw [e]
  exact (testHom (inv m.map)).left.preimage_mono (hV _)

section Units

variable {ρ : FactorisationOperation.{u + 1}} {R : CommAlgCat.{u} k}
  {x : Label ρ → (testScheme R ⟶ X)} {hx : IsClusterDisjoint X (colour ρ) x} (z : LabelFunctions hx)
  (hz : ∀ i (n : ChainNode ρ), n.support = {i} → n.punctured = ∅ →
    graphsFunctionsIdeal (n.disc x) = Ideal.span {z.fn i n})
  (e : Fin ρ.src.index.card → Label ρ → ℤ) (he : ∀ a j, e a j ≠ 0 → Reaches ρ a j)
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

open Classical in
include hz in
/-- **A step of the chain of a cocharacter** is a modification by the cocharacter. -/
theorem isCocharacterStep_of_units (hV : ∀ i, ⊤ ≤ (x i).left ⁻¹ᵁ V)
    (t : ChainPoint.Hom ((z.units e he).chain T κ) C) [IsIso t.map] {σ : FactorisationOperation}
    (hσ : (colour σ).isHecke = true) {o : ρ ⟶ σ} (hC : σ = C.operation)
    (ht : t.operation = o ≫ eqToHom hC) {a : Fin σ.src.index.card} (ha : heckeInputs σ = {a})
    {j : Label σ} (hj : ∀ i, i = j)
    (hm : ∀ i, setMultiplicity e (inputsOver o {a}) i = if i = labelMap o j then 1 else 0) :
    IsCocharacterStep T κ V C := by
  subst hC
  obtain rfl : t.operation = o := ht.trans (Category.comp_id o)
  let n₀ := ((startNode hσ).around Set.univ).lift t.operation
  let N := ((endNode hσ).offPoints Set.univ).lift t.operation
  have hs : n₀.support = {labelMap t.operation j} := Set.eq_singleton_iff_unique_mem.2
    ⟨⟨j, trivial, rfl⟩, by rintro _ ⟨i, -, rfl⟩; rw [hj i]⟩
  have hi : IsUnit (z.fn (labelMap t.operation j) N) := z.isUnit_fn _ N fun _ => ⟨j, trivial, rfl⟩
  have key := prod_zpow_setMultiplicity (o := t.operation) (e := e) (j := fun _ => j)
    (fun l => unitOrOne (z.fn l N)) (fun b hb l => by
      obtain rfl : b = a := ha.subset hb
      exact hm l)
    (c := (endNode hσ).around Set.univ) (c₀ := (startNode hσ).around Set.univ) rfl
  have ha' : ((endNode hσ).around Set.univ).inputs = {a} := ha
  rw [ha', finprod_mem_singleton] at key
  refine ⟨fun i => ?_, hσ, IsCocharacterMove.image t ⟨unitAt _, lift_fst _ _, unitAt _,
    lift_fst _ _, z.fn _ n₀, unitOrOne (z.fn _ N), hz _ n₀ hs (Set.image_empty _),
      (z.map_fn _ _).trans (val_unitOrOne hi).symm, isMove_units z e he _ _ key⟩⟩
  rw [t.points_eq]
  exact (testHom t.map).left.preimage_mono (hV _)

end Units

end MainEquivalence

end
