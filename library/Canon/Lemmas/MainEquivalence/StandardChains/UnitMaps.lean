import Canon.Lemmas.LanglandsTheory.Translations.LoopMoves
import Canon.Lemmas.MainEquivalence.StandardChains.FactoredMaps
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.SpacedSteps

/-!
# Maps from standard chains

The standard chain of a cocharacter `κ` is glued from trivial bundles by the values of `κ` at the
products of the equations of the labels of the steps.  The moves between its unit sections are these
values.  So maps of chains from it to the outer part of a chain with small poles over a field come
from maps to the chain.

## Main results

* `MainEquivalence.isMove_unitAt`: moves between unit sections.
* `MainEquivalence.partFunctions`: equations of the labels of a part.
* `MainEquivalence.graphsFunctionsIdeal_coordinateFunctions`: coordinates as equations.
* `MainEquivalence.exists_chainHom_of_units`
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  ClassicalLanglands LanglandsStatement LanglandsSpectral FactorisationOperation
open LanglandsTheory (aroundAll cocharacterPoint_comp cocharacterPoint_mul map_graphsFunctionsIdeal)
open LanglandsTheory.ChainMoves
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsStatement.GrassmannianPoint (cocharacterPoint)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory
open scoped MonObj

namespace MainEquivalence

section Sections

section

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {ρ : FactorisationOperation.{v}} {R : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
  {hx : IsClusterDisjoint X (colour ρ) x} (t : Transitions hx G) {n m N : ChainNode ρ}

/-- The unit section of the bundle at a node of a chain of trivial bundles. -/
@[reducible]
def unitAt (n : ChainNode ρ) : nodeScheme x n ⟶ (SchemeTorsor.trivial G (nodeScheme x n)).tot :=
  lift (𝟙 _) 1

/-- A section of a bundle of a chain of trivial bundles goes to one of another bundle. -/
theorem lift_comp_restrictMap (h : n ≤ N) {c : nodeScheme x N ⟶ G} {d : nodeScheme x n ⟶ G}
    (e : t.elt n N * c = functionsTestHom X (ChainNode.discHom hx h) ≫ d) :
    lift (𝟙 _) c ≫ (t.restrictMap h).hom =
      functionsTestHom X (ChainNode.discHom hx h) ≫ lift (𝟙 _) d := by
  have hm := LanglandsTheory.Translations.lift_comp_translate e
  unfold Transitions.restrictMap
  with_reducible exact hm

/-- The unit section on a smaller disc. -/
theorem eq_sectionAt_unitAt (hn : n ≤ N)
    (hs : unitAt (G := G) (x := x) n ≫ (t.chain.torsor n).proj = 𝟙 _) :
    lift (𝟙 _) (t.elt n N)⁻¹ = sectionAt (C := t.chain) hn (unitAt n) hs := by
  refine eq_sectionAt (C := t.chain) hn _ hs (lift_fst _ _) ?_
  refine lift_comp_restrictMap t hn (d := 1) ?_
  rw [mul_inv_cancel, MonObj.comp_one]

/-- **The moves between the unit sections** of a chain of trivial bundles. -/
theorem isMove_unitAt (hn : n ≤ N) (hm : m ≤ N)
    (hs : unitAt (G := G) (x := x) n ≫ (t.chain.torsor n).proj = 𝟙 _)
    (hs' : unitAt (G := G) (x := x) m ≫ (t.chain.torsor m).proj = 𝟙 _) :
    IsMove (C := t.chain) hn hm hs hs' (t.elt n N * (t.elt m N)⁻¹) :=
  ((congrArg (fun z => lift z (t.elt n N * (t.elt m N)⁻¹) ≫ (t.chain.torsor N).act)
      (eq_sectionAt_unitAt t hn hs).symm).trans
    ((LanglandsTheory.Translations.lift_lift_act _ _).trans
      (congrArg (lift (𝟙 _)) (inv_mul_cancel_left _ _)))).trans (eq_sectionAt_unitAt t hm hs')

end

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {ρ σ : FactorisationOperation.{v}} {R S : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
  {y : Label σ → (testScheme S ⟶ X)} {hx : IsClusterDisjoint X (colour ρ) x}
  {hy : IsClusterDisjoint X (colour σ) y} (z : LabelFunctions hx) (o : ρ ⟶ σ) (g : R ⟶ S)
  (hp : ∀ i, y i = testHom g ≫ x (labelMap o i))

variable (hy) in
omit [IsAlgClosed k] in
/-- The functions of the labels of a part. -/
def partFunctions : LabelFunctions hy where
  fn i n := (functionsFunctor.map (nodeLift o g hp n)).hom (z.fn (labelMap o i) (n.lift o))
  map_fn i n n' h := by
    rw [← z.map_fn (labelMap o i) (ChainNode.lift_monotone o h)]
    exact map_map_functions ((Category.comp_id _).trans (Category.id_comp _).symm) _
  isUnit_fn i n h := (z.isUnit_fn (labelMap o i) (n.lift o) fun hn => by
    obtain ⟨_, ⟨l, hl, rfl⟩, hj⟩ := hn
    exact ⟨i, h ⟨l, hl, o.post.reflects _ _ o.map_root i l hj⟩, rfl⟩).map _

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The disc around one label has one point. -/
theorem card_points_disc_eq_one {n : ChainNode ρ} {i : Label ρ} (hn : n.support = {i}) :
    (n.disc x).points.card = 1 :=
  Finset.card_eq_one.2 ⟨x i, Finset.ext fun q => by
    rw [Finset.mem_singleton]
    refine (ChainNode.mem_pointsAt _).trans ?_
    rw [hn]
    simp [eq_comm]⟩

/-- They are equations of the labels. -/
theorem graphsFunctionsIdeal_partFunctions (hz : ∀ i (n : ChainNode ρ), n.support = {i} →
      n.punctured = ∅ → graphsFunctionsIdeal (n.disc x) = Ideal.span {z.fn i n})
    (i : Label σ) (n : ChainNode σ) (hn : n.support = {i}) (hn' : n.punctured = ∅) :
    graphsFunctionsIdeal (n.disc y) = Ideal.span {(partFunctions hy z o g hp).fn i n} := by
  have h : (n.lift o).support = {labelMap o i} :=
    (congrArg (labelMap o '' ·) hn).trans Set.image_singleton
  rw [← map_graphsFunctionsIdeal (nodeLift o g hp n) (card_points_disc_eq_one h)
      (card_points_disc_eq_one hn),
    hz _ _ h ((congrArg (labelMap o '' ·) hn').trans (Set.image_empty _)), Ideal.map_span,
    Set.image_singleton]
  rfl

end Sections

section Coordinates

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ρ : FactorisationOperation.{v}} {R : CommAlgCat.{u} k}
  {x : Label ρ → (testScheme R ⟶ X)} (hx : IsClusterDisjoint X (colour ρ) x) {V : X.left.Opens}

/-- **A coordinate less its values** at the labels is an equation of the labels. -/
theorem graphsFunctionsIdeal_coordinateFunctions (hVa : IsAffineOpen V)
    (hV : ∀ j, ⊤ ≤ (x j).left ⁻¹ᵁ V) {t : Γ(X.left, V)} (ht : IsCoordinate X.hom t)
    (hsep : IsSeparatedBy hV t) {i : Label ρ} {n : ChainNode ρ} (hn : n.support = {i})
    (hn' : n.punctured = ∅) : graphsFunctionsIdeal (n.disc x) =
      Ideal.span {(coordinateFunctions hx hVa hV ht hsep).fn i n} :=
  graphsFunctionsIdeal_eq_span_coordinate (by simp [hn', ChainNode.pointsAt])
    (card_points_disc_eq_one hn) ((ChainNode.mem_pointsAt _).2 ⟨i, hn ▸ rfl, rfl⟩) hVa _ _ ht

end Coordinates

/-- Products of powers counted by the values of a function. -/
theorem prod_zpow_finsum_mem {L α G : Type*} [Fintype L] [DecidableEq L] [CommGroup G] (v : L → G)
    (p : α → L) {s : Set α} (hs : s.Finite) :
    ∏ i, v i ^ (∑ᶠ a ∈ s, if i = p a then (1 : ℤ) else 0) = ∏ᶠ a ∈ s, v (p a) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert a s ha hs ih =>
    rw [finprod_mem_insert _ ha hs, ← ih]
    simp_rw [finsum_mem_insert _ ha hs, zpow_add, Finset.prod_mul_distrib]
    congr 1
    simp

section

variable {ρ σ : FactorisationOperation.{v}} {o : ρ ⟶ σ} {e : Fin ρ.src.index.card → Label ρ → ℤ}
  {j : Fin σ.src.index.card → Label σ}

open Classical in
/-- The units between two cuts of a part. -/
theorem prod_zpow_setMultiplicity {G : Type*} [CommGroup G] (v : Label ρ → G)
    (he : ∀ a ∈ heckeInputs σ, ∀ i, setMultiplicity e (inputsOver o {a}) i =
      if i = labelMap o (j a) then 1 else 0) {c c₀ : ChainNode σ} (hc₀ : c₀.inputs = ∅) :
    ∏ i, v i ^ (setMultiplicity e (c.lift o).inputs i - setMultiplicity e (c₀.lift o).inputs i) =
      ∏ᶠ a ∈ c.inputs, v (labelMap o (j a)) := by
  refine Eq.trans ?_ (prod_zpow_finsum_mem (v ∘ labelMap o) j (Set.toFinite c.inputs))
  rw [← Finset.prod_fiberwise Finset.univ (labelMap o)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [setMultiplicity_lift_sub (e' := fun a l => if l = j a then 1 else 0) (fun a ha i => ?_) c₀ c]
  · refine Eq.trans ?_ (Finset.prod_congr rfl fun l hl => congrArg (fun w => v w ^ _)
      (Finset.mem_filter.1 hl).2).symm
    refine Eq.trans ?_ (map_prod (zpowersHom G (v i)) (fun l => Multiplicative.ofAdd
      (∑ᶠ a ∈ c.inputs, if l = j a then (1 : ℤ) else 0)) _)
    rw [← ofAdd_sum, zpowersHom_apply, toAdd_ofAdd]
    refine congrArg (v i ^ ·) (Finset.sum_congr rfl fun l _ => ?_)
    rw [setMultiplicity, setMultiplicity, hc₀, finsum_mem_empty, sub_zero]
  · rw [he a ha, Finset.sum_ite_eq' (Finset.univ.filter _) (j a)]
    simp [eq_comm]

end

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {κ : Λ →+ ℤ}

section

variable {ρ : FactorisationOperation.{v}} {R : CommAlgCat.{u} k}
  {x : Label ρ → (testScheme R ⟶ X)} {hx : IsClusterDisjoint X (colour ρ) x} (z : LabelFunctions hx)
  (e : Fin ρ.src.index.card → Label ρ → ℤ) (he : ∀ a j, e a j ≠ 0 → Reaches ρ a j)

omit [CharZero k] [IsAlgClosed k] in
/-- The units between two nodes, on the disc of a third. -/
theorem units_mul_inv (n m N : ChainNode ρ) :
    (z.units e he).unit n N * ((z.units e he).unit m N)⁻¹ =
      ∏ i, unitOrOne (z.fn i N) ^
        (setMultiplicity e m.inputs i - setMultiplicity e n.inputs i) := by
  refine (congrArg _ (Finset.prod_inv_distrib _).symm).trans ?_
  refine Finset.prod_mul_distrib.symm.trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [← zpow_neg, ← zpow_add]
  congr 1
  ring

variable [LocallyOfFinitePresentation (hopfGroup k H).hom]

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The moves between the unit sections of the chain of a cocharacter. -/
theorem isMove_units {n m N : ChainNode ρ} (hn : n ≤ N) (hm : m ≤ N) {u : (NodeFunctions x N)ˣ}
    (hu : ∏ i, unitOrOne (z.fn i N) ^
      (setMultiplicity e m.inputs i - setMultiplicity e n.inputs i) = u) :
    IsMove (C := ((z.units e he).transitions T κ).chain) hn hm
      (lift_fst (𝟙 (nodeScheme x n)) (1 : _ ⟶ hopfGroup k H))
      (lift_fst (𝟙 (nodeScheme x m)) (1 : _ ⟶ hopfGroup k H)) (cocharacterPoint T κ u) := by
  have e₁ : cocharacterPoint T κ ((z.units e he).unit n N) *
      (cocharacterPoint T κ ((z.units e he).unit m N))⁻¹ = cocharacterPoint T κ u := by
    rw [← hu, ← units_mul_inv, mul_inv_eq_iff_eq_mul, ← cocharacterPoint_mul, inv_mul_cancel_right]
  exact e₁ ▸ isMove_unitAt ((z.units e he).transitions T κ) hn hm (lift_fst _ _) (lift_fst _ _)

end

variable [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (hH : IsReductive k H) {B : ChainPoint.{u, v} X (hopfGroup k H)} [IsArtinianRing B.algebra]
  (hB : (colour B.operation).isHecke = true)
  (hP : ∀ a ∈ heckeInputs B.operation, ∃ (C : ChainPoint.{u, v} X (hopfGroup k H))
    (m : ChainPoint.Hom B C), IsIso m.map ∧ inputsBelow m.operation = {a} ∧
      (colour C.operation).isHecke = true ∧ HasSmallPoles T κ C)
  {j : Fin B.operation.src.index.card → Label B.operation}
  (hj : ∀ a ∈ heckeInputs B.operation, ∀ i, Reaches B.operation a i → i = j a)
  (hS : ∀ c : ChainNode B.operation,
    ∃ s : Disc B (aroundAll c ∅) ⟶ (B.torsor (aroundAll c ∅)).tot,
      s ≫ (B.torsor (aroundAll c ∅)).proj = 𝟙 _)
  {ρ : FactorisationOperation.{v}} {R : CommAlgCat.{u} k}
  {x : Label ρ → (testScheme R ⟶ X)} {hx : IsClusterDisjoint X (colour ρ) x} (z : LabelFunctions hx)
  (hz : ∀ i (n : ChainNode ρ), n.support = {i} → n.punctured = ∅ →
    graphsFunctionsIdeal (n.disc x) = Ideal.span {z.fn i n})
  (e : Fin ρ.src.index.card → Label ρ → ℤ) (he : ∀ a j, e a j ≠ 0 → Reaches ρ a j)
  {o : ρ ⟶ B.operation} {g : R ⟶ B.algebra}
  (hp : ∀ i, B.points i = testHom g ≫ x (labelMap o i))
  {B' : ChainPoint.{u, v} X (hopfGroup k H)} (q : ChainPoint.Hom B B') [IsIso q.map]
  (t : ChainPoint.Hom ((z.units e he).chain T κ) B')
  (hto : t.operation = o ≫ q.operation) (htm : t.map = g ≫ q.map)
  (hq : inputsBelow q.operation = heckeInputs B.operation)
  (hq' : Function.Surjective (labelMap q.operation)) (hB' : (colour B'.operation).isHecke = true)

open Classical in
include hH hB hP hj hS hz hp hto htm hq hq' hB' in
/-- **Maps from a standard chain to the outer part of a chain with small poles** come from maps of
chains. -/
theorem exists_chainHom_of_units (hm : ∀ a ∈ heckeInputs B.operation, ∀ i,
      setMultiplicity e (inputsOver o {a}) i = if i = labelMap o (j a) then 1 else 0) :
    ∃ f : ChainPoint.Hom ((z.units e he).chain T κ) B,
      f.operation = o ∧ f.map = g ∧ ChainPoint.Hom.comp f q = t := by
  let c₀ : ChainNode B.operation :=
    { support := Set.univ
      punctured := ∅
      inputs := ∅
      isHecke := hB
      punctured_subset := Set.empty_subset _
      inputs_subset := Set.empty_subset _
      mem_of_precedes := fun _ _ _ h => h.elim }
  have hu (i : Label B.operation) : IsUnit (z.fn (labelMap o i) ((topNode hB).lift o)) :=
    z.isUnit_fn _ _ fun _ => ⟨i, Set.mem_univ i, rfl⟩
  have hc (c : ChainNode B.operation) := prod_zpow_setMultiplicity
    (fun i => unitOrOne (z.fn i ((topNode hB).lift o))) hm
    (c := aroundAll c ∅) (c₀ := aroundAll c₀ ∅) rfl
  exact exists_chainHom_comp_eq (A := ((z.units e he).transitions T κ).chain) (o := o) (g := g)
    hH hB hP (partFunctions B.disjoint z o g hp) hj (graphsFunctionsIdeal_partFunctions z o g hp hz)
    (fun i => (val_unitOrOne ((hu i).map _)).symm) hS hp q t hto htm hq hq' hB' (c₀ := c₀) rfl
    (s₀ := unitAt _) (hs₀ := lift_fst _ _)
    (fun c => ⟨unitAt _, lift_fst _ _, isMove_units z e he _ _ (hc c)⟩)
    (fun a _ => map_unitOrOne _ (hu _))

end MainEquivalence

end
