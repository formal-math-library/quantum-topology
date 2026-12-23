import Canon.Lemmas.LanglandsTheory.LoopFamilies.SectionImages
import Canon.Lemmas.LanglandsTheory.Tori.OnePointDisc
import Canon.Lemmas.LanglandsSpectral.HK.Segal.DiscLifts
import Canon.Lemmas.MainEquivalence.HighestParts.LeviArcs
import Canon.Lemmas.MainEquivalence.StandardChains.GluedFunctions
import Canon.Lemmas.MainEquivalence.StandardChains.SmallPoles
import Canon.Lemmas.MainEquivalence.StandardChains.StepCuts
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.LabelUnits

/-!
# Poles of the steps of a chain

Let the parts of a chain at its inputs have small poles.  Then so have the moves between two bundles
of the chain: the powers of the equations of the labels of the steps between them make their
coefficients regular on the disc of the chain, also where labels meet.

## Main results

* `MainEquivalence.HasSmallPoles.exists_restrict_eq`: one step.
* `MainEquivalence.exists_restrict_eq_of_subset`: several steps.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
  LanglandsSpectral PositiveGradedBialgebra FactorisationOperation
open LanglandsTheory (aroundAll aroundAll_mono aroundAll_empty_le map_graphsFunctionsIdeal)
open LanglandsTheory.ChainMoves
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsTheory.LoopFamilies
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory (LabelFunctions NodeFunctions mapUnit)
open scoped MonObj

namespace MainEquivalence

section Step

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {κ : Λ →+ ℤ} {B C : ChainPoint.{u, v} X (hopfGroup k H)} (m : ChainPoint.Hom B C) [IsIso m.map]
  {a : Fin B.operation.src.index.card} (hm : inputsBelow m.operation = {a})
  {c c' : ChainNode B.operation} (ha : a ∉ c'.inputs) (hc : c.inputs = insert a c'.inputs)
  (hB : (colour B.operation).isHecke = true) (hC : (colour C.operation).isHecke = true)

omit [IsAlgClosed k] in
/-- Functions go along maps of discs with the same map of algebras to the same functions. -/
theorem map_map_functions {D D₁ D₂ D' : PuncturedDiscData X} {f₁ : D ⟶ D₁} {g₁ : D₁ ⟶ D'}
    {f₂ : D ⟶ D₂} {g₂ : D₂ ⟶ D'} (h : f₁.map ≫ g₁.map = f₂.map ≫ g₂.map)
    (a : functionsFunctor.obj D) :
    (functionsFunctor.map g₁).hom ((functionsFunctor.map f₁).hom a) =
      (functionsFunctor.map g₂).hom ((functionsFunctor.map f₂).hom a) := by
  have e : f₁ ≫ g₁ = f₂ ≫ g₂ := PuncturedDiscData.Hom.ext h
  have := (functionsFunctor.map_comp f₁ g₁).symm.trans
    ((congrArg functionsFunctor.map e).trans (functionsFunctor.map_comp f₂ g₂))
  exact congr(($this).hom a)

variable (z : LabelFunctions B.disjoint) {j : Label B.operation}
  (hj : ∀ i, Reaches B.operation a i → i = j)
  (hz : ∀ n : ChainNode B.operation, n.support = {j} → n.punctured = ∅ →
    graphsFunctionsIdeal (n.disc B.points) = Ideal.span {z.fn j n})

include m hm ha hc hC hj hz in
/-- **A step with small poles** has them in the whole chain. -/
theorem HasSmallPoles.exists_restrict_eq (h : HasSmallPoles T κ C)
    {s : Disc B (aroundAll c ∅) ⟶ (B.torsor (aroundAll c ∅)).tot}
    {hs : s ≫ (B.torsor (aroundAll c ∅)).proj = 𝟙 _}
    {s' : Disc B (aroundAll c' ∅) ⟶ (B.torsor (aroundAll c' ∅)).tot}
    {hs' : s' ≫ (B.torsor (aroundAll c' ∅)).proj = 𝟙 _} {b : Disc B (topNode hB) ⟶ hopfGroup k H}
    (hb : IsMove (le_topNode hB c ∅) (le_topNode hB c' ∅) hs hs' b)
    {u : (NodeFunctions B.points (topNode hB))ˣ} (hu : z.fn j (topNode hB) = u)
    {V : FDComod.{u, u} k H} {χ : Λ} (hV : Simple V) (hχ : T.IsHighestWeight V χ)
    (ξ : V →ₗ[k] k) (v : V) : ∃ x, (u ^ κ χ : (NodeFunctions B.points (topNode hB))ˣ) *
        pointHom (pointMap (AlgHom.id k _) b) (FDComod.coeffMap V ξ v) =
      (functionsFunctor.map (ChainNode.discHom B.disjoint (le_topNode hB c' ∅))).hom x := by
  let n₀ : ChainNode C.operation := aroundAll (topNode hC) ∅
  let n₁ : ChainNode C.operation :=
    { support := Set.univ
      punctured := ∅
      inputs := heckeInputs C.operation
      isHecke := hC
      punctured_subset := Set.empty_subset _
      inputs_subset := subset_rfl
      mem_of_precedes := fun _ _ h _ => (mem_heckeInputs_of_precedes h).1 }
  have hl (l) : labelMap m.operation l = j := hj _ (reaches_labelMap hm hC l)
  have hQ : (n₀.lift m.operation).support = {j} :=
    Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨⟨_, (0 : Fin _), trivial, rfl⟩, by
      rintro _ ⟨l, -, rfl⟩
      exact hl l⟩
  have i₁ : aroundAll c' ∅ ≤ n₀.lift m.operation :=
    aroundAll_le_lift_of_inputs_eq_empty hm ha hc rfl (Set.empty_subset _)
  have i₂ : aroundAll c ∅ ≤ n₁.lift m.operation :=
    aroundAll_le_lift_of_inputs_eq hm ha hc rfl (Set.empty_subset _)
  let P := aroundAll c' (∅ ∪ (n₀.lift m.operation).support)
  have i₃ : P ≤ (topNode hC).lift m.operation :=
    aroundAll_le_lift_of_inputs_eq_empty hm ha hc rfl (Set.empty_union _).subset
  have i₄ : aroundAll c ∅ ≤ P := aroundAll_empty_le c fun i ⟨b, hb, hi⟩ => by
    obtain rfl : b = a := by_contra fun h => hb (by
      rw [hc]
      exact Set.mem_insert_iff.trans (or_iff_right h))
    obtain ⟨l, rfl⟩ := mem_range_labelMap hm hi
    exact .inr ⟨l, trivial, rfl⟩
  have i₅ : aroundAll c' ∅ ≤ P := aroundAll_mono c' (Set.empty_subset _)
  have i₆ : P ≤ topNode hB := le_topNode hB c' _
  obtain ⟨b₁, hb₁, -⟩ := existsUnique_isMove i₄ i₅ hs hs'
  obtain rfl := hb.unique (hb₁.restrict i₆)
  obtain ⟨w, hw⟩ := z.isUnit_fn j P fun _ => .inr (hQ ▸ rfl)
  let L (n : ChainNode C.operation) := functionsFunctor.map
    (ChainPoint.liftDiscHom m.operation m.map m.points_eq n)
  have hL (n) : IsIso (L n) := by
    have := isIso_liftDiscHom m.operation m.map m.points_eq n
    infer_instance
  have hI : graphsFunctionsIdeal (n₀.disc C.points) =
      Ideal.span {(L n₀).hom (z.fn j (n₀.lift m.operation))} := by
    have h₁ : ((n₀.lift m.operation).disc B.points).points.card = 1 :=
      Finset.card_eq_one.2 ⟨B.points j, Finset.ext fun q => by
        rw [Finset.mem_singleton]
        refine (ChainNode.mem_pointsAt _).trans ?_
        rw [hQ]
        simp [eq_comm]⟩
    have h₂ : (n₀.disc C.points).points.card = 1 :=
      Finset.card_eq_one.2 ⟨testHom m.map ≫ B.points j, Finset.ext fun q => by
        rw [Finset.mem_singleton]
        refine (ChainNode.mem_pointsAt _).trans
          ⟨fun ⟨l, _, h⟩ => h.symm.trans ((m.points_eq l).trans (by rw [hl])), fun h =>
            ⟨(0 : Fin _), trivial, (m.points_eq _).trans (by rw [hl, h])⟩⟩⟩
    rw [← map_graphsFunctionsIdeal (ChainPoint.liftDiscHom m.operation m.map m.points_eq n₀) h₁ h₂,
      hz _ hQ (Set.image_empty _), Ideal.map_span, Set.image_singleton]
    rfl
  have e₁ (z) : (functionsFunctor.map (imageHom m i₃)).hom z = (L (topNode hC)).hom
      ((functionsFunctor.map (ChainNode.discHom B.disjoint i₃)).hom z) :=
    congr(($(functionsFunctor.map_comp (ChainNode.discHom B.disjoint i₃)
      (ChainPoint.liftDiscHom m.operation m.map m.points_eq (topNode hC)))).hom z)
  have e₂ (z) : (functionsFunctor.map (ChainNode.discHom C.disjoint (le_topNode hC n₀ ∅))).hom
      ((L n₀).hom z) = (L (topNode hC)).hom ((functionsFunctor.map (ChainNode.discHom B.disjoint
        (ChainNode.lift_monotone m.operation (le_topNode hC n₀ ∅)))).hom z) :=
    map_map_functions ((Category.comp_id _).trans (Category.id_comp _).symm) z
  obtain ⟨x, hx⟩ := h (le_topNode hC n₀ ∅) (le_topNode hC n₁ ∅) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    ⟨rfl, rfl⟩ (isMove_image m i₂ i₁ i₃ hb₁) (u := mapUnit (imageHom m i₃) w) hI
    (by
      rw [e₂, z.map_fn]
      refine Eq.trans ?_ (e₁ w.1).symm
      rw [hw]
      exact congrArg (L (topNode hC)).hom (z.map_fn j i₃).symm) hV hχ ξ v
  obtain ⟨x', rfl⟩ : ∃ x', (L n₀).hom x' = x :=
    ⟨(inv (L n₀)).hom x, congr(($(IsIso.inv_hom_id (L n₀))).hom x)⟩
  let y := pointHom (pointMap (AlgHom.id k _) b₁) (FDComod.coeffMap V ξ v)
  have key : (functionsFunctor.map (ChainNode.discHom B.disjoint i₃)).hom
      ((w ^ κ χ : (NodeFunctions B.points P)ˣ) * y) = (functionsFunctor.map
        (ChainNode.discHom B.disjoint
          (ChainNode.lift_monotone m.operation (le_topNode hC n₀ ∅)))).hom x' := by
    have hi : Function.Injective (L (topNode hC)).hom :=
      Function.LeftInverse.injective (g := (inv (L (topNode hC))).hom) fun z =>
        congr(($(IsIso.hom_inv_id (L (topNode hC)))).hom z)
    refine hi ((e₁ _).symm.trans (Eq.trans ?_ (hx.trans (e₂ x'))))
    rw [map_mul]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [← map_zpow]
      rfl
    · exact (congrArg (fun g => pointHom g (FDComod.coeffMap V ξ v)) (pointMap_comp_testHom
        (functionsFunctor.map (imageHom m i₃)) (AlgHom.id k _) b₁)).symm
  obtain ⟨x, hx⟩ := exists_function_of_disc B.disjoint (n := c') (m := n₀.lift m.operation)
    (p := (topNode hC).lift m.operation) (J := ∅) (Set.image_empty _) rfl rfl i₁ i₃
    (ChainNode.lift_monotone m.operation (le_topNode hC n₀ ∅)) key
  refine ⟨x, ?_⟩
  have hu' : mapUnit (ChainNode.discHom B.disjoint i₆) w = u := Units.ext
    ((congrArg (functionsFunctor.map _).hom hw).trans ((z.map_fn j i₆).trans hu))
  refine Eq.trans ?_ ((congrArg (functionsFunctor.map (ChainNode.discHom B.disjoint i₆)).hom
    hx).symm.trans ?_)
  · rw [map_mul]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [← hu', ← map_zpow]
      rfl
    · exact (congrArg (fun g => pointHom g (FDComod.coeffMap V ξ v)) (pointMap_comp_testHom
        (functionsFunctor.map (ChainNode.discHom B.disjoint i₆)) (AlgHom.id k _) b₁))
  · exact congr(($(functionsFunctor.map_comp (ChainNode.discHom B.disjoint i₅)
      (ChainNode.discHom B.disjoint i₆))).hom x).symm.trans
        (congrArg (fun g => (functionsFunctor.map g).hom x)
          (PuncturedDiscData.Hom.ext (Category.id_comp _)))

end Step

/-- **Some step can be made last** among those between two cuts. -/
theorem exists_cut_insert {ρ : FactorisationOperation.{v}} {c c' : ChainNode ρ}
    (h : c'.inputs ⊂ c.inputs) : ∃ (a : Fin ρ.src.index.card) (d : ChainNode ρ),
      a ∉ d.inputs ∧ c.inputs = insert a d.inputs ∧ c'.inputs ⊆ d.inputs := by
  let r (x a : Fin ρ.src.index.card) : Prop := Relation.TransGen (Precedes ρ) a x
  have : IsTrans _ r := ⟨fun _ _ _ h h' => h'.trans h⟩
  have : Std.Irrefl r := ⟨fun a h => ρ.hom.acyclic a
    (Relation.TransGen.mono (fun _ _ ⟨j, h⟩ => ⟨_, j, h⟩) _ _ h)⟩
  obtain ⟨a, ⟨ha, ha'⟩, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min
    (c.inputs \ c'.inputs) (Set.nonempty_of_ssubset h)
  refine ⟨a, { c with
    inputs := c.inputs \ {a}
    inputs_subset := Set.sdiff_subset.trans c.inputs_subset
    mem_of_precedes := fun x y hxy hy => ⟨c.mem_of_precedes x y hxy hy.1, ?_⟩ },
    fun h => h.2 rfl, ?_, fun x hx => ⟨h.1 hx, ?_⟩⟩
  · rintro rfl
    exact hmin y ⟨hy.1, fun h => ha' (c'.mem_of_precedes _ y hxy h)⟩ (.single hxy)
  · exact (Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem ha)).symm
  · rintro rfl
    exact ha' hx

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {κ : Λ →+ ℤ} {B : ChainPoint.{u, v} X (hopfGroup k H)}
  (hB : (colour B.operation).isHecke = true)
  (hP : ∀ a ∈ heckeInputs B.operation, ∃ (C : ChainPoint.{u, v} X (hopfGroup k H))
    (m : ChainPoint.Hom B C), IsIso m.map ∧ inputsBelow m.operation = {a} ∧
      (colour C.operation).isHecke = true ∧ HasSmallPoles T κ C)
  (z : LabelFunctions B.disjoint) {j : Fin B.operation.src.index.card → Label B.operation}
  (hj : ∀ a ∈ heckeInputs B.operation, ∀ i, Reaches B.operation a i → i = j a)
  (hz : ∀ i (n : ChainNode B.operation), n.support = {i} → n.punctured = ∅ →
    graphsFunctionsIdeal (n.disc B.points) = Ideal.span {z.fn i n})
  {u : Label B.operation → (NodeFunctions B.points (topNode hB))ˣ}
  (hu : ∀ i, z.fn i (topNode hB) = u i)
  (hS : ∀ c : ChainNode B.operation,
    ∃ s : Disc B (aroundAll c ∅) ⟶ (B.torsor (aroundAll c ∅)).tot,
      s ≫ (B.torsor (aroundAll c ∅)).proj = 𝟙 _)

include hP hj hz hu hS in
/-- **The moves between two cuts have the poles of the steps between them.** -/
theorem exists_restrict_eq_of_subset {c c' : ChainNode B.operation} (h : c'.inputs ⊆ c.inputs)
    {s : Disc B (aroundAll c ∅) ⟶ (B.torsor (aroundAll c ∅)).tot}
    {hs : s ≫ (B.torsor (aroundAll c ∅)).proj = 𝟙 _}
    {s' : Disc B (aroundAll c' ∅) ⟶ (B.torsor (aroundAll c' ∅)).tot}
    {hs' : s' ≫ (B.torsor (aroundAll c' ∅)).proj = 𝟙 _} {b : Disc B (topNode hB) ⟶ hopfGroup k H}
    (hb : IsMove (le_topNode hB c ∅) (le_topNode hB c' ∅) hs hs' b)
    {V : FDComod.{u, u} k H} {χ : Λ} (hV : Simple V) (hχ : T.IsHighestWeight V χ)
    (ξ : V →ₗ[k] k) (v : V) : ∃ x, ((∏ᶠ a ∈ c.inputs \ c'.inputs, u (j a)) ^ κ χ :
        (NodeFunctions B.points (topNode hB))ˣ) *
        pointHom (pointMap (AlgHom.id k _) b) (FDComod.coeffMap V ξ v) =
      (functionsFunctor.map (ChainNode.discHom B.disjoint (le_topNode hB c' ∅))).hom x := by
  induction hn : (c.inputs \ c'.inputs).ncard generalizing c b ξ v with
  | zero =>
    have e : c.inputs \ c'.inputs = ∅ := (Set.ncard_eq_zero).1 hn
    have e' : c.inputs = c'.inputs := (Set.sdiff_eq_empty.1 e).antisymm h
    have i : aroundAll c ∅ ≤ aroundAll c' ∅ :=
      ⟨subset_rfl, fun _ h => absurd h (Set.notMem_empty _), fun a ha => absurd (e' ▸ Iff.rfl) ha⟩
    obtain ⟨b₀, hb₀, -⟩ := existsUnique_isMove i le_rfl hs hs'
    obtain rfl := hb.unique (hb₀.restrict (le_topNode hB c' ∅))
    refine ⟨pointHom (pointMap (AlgHom.id k _) b₀) (FDComod.coeffMap V ξ v), ?_⟩
    rw [e, finprod_mem_empty, one_zpow, Units.val_one, one_mul]
    exact congrArg (fun g => pointHom g (FDComod.coeffMap V ξ v)) (pointMap_comp_testHom
        (functionsFunctor.map (ChainNode.discHom B.disjoint (le_topNode hB c' ∅)))
          (AlgHom.id k _) b₀)
  | succ n ih =>
    obtain ⟨a, d, ha, hc, hd⟩ := exists_cut_insert (h.ssubset_of_ne fun e => by
      rw [e, Set.sdiff_self, Set.ncard_empty] at hn
      omega)
    obtain ⟨t, ht⟩ := hS d
    obtain ⟨b₁, hb₁, -⟩ := existsUnique_isMove (le_topNode hB c ∅) (le_topNode hB d ∅) hs ht
    obtain ⟨b₂, hb₂, -⟩ := existsUnique_isMove (le_topNode hB d ∅) (le_topNode hB c' ∅) ht hs'
    obtain rfl := hb.unique (hb₁.trans hb₂)
    have haH : a ∈ heckeInputs B.operation := c.inputs_subset (hc ▸ Set.mem_insert a _)
    obtain ⟨C, m, hm, hm', hC, hCs⟩ := hP a haH
    have ha' : a ∉ c'.inputs := fun h => ha (hd h)
    have hdiff : c.inputs \ c'.inputs = insert a (d.inputs \ c'.inputs) := by
      rw [hc, Set.insert_sdiff_of_notMem _ ha']
    have had : a ∉ d.inputs \ c'.inputs := fun h => ha h.1
    rw [hdiff, Set.ncard_insert_of_notMem had, Nat.add_right_cancel_iff] at hn
    choose x hx using fun i => HasSmallPoles.exists_restrict_eq m hm' ha hc hB hC z (hj a haH)
      (hz (j a)) hCs hb₁ (hu (j a)) hV hχ ξ (Module.finBasis k V i)
    choose y hy using fun i => ih hd hb₂ ((Module.finBasis k V).coord i) v hn
    refine ⟨∑ i, (x i : functionsFunctor.obj ((aroundAll c' ∅).disc B.points)) * y i, ?_⟩
    rw [map_sum, hdiff, finprod_mem_insert _ had (Set.toFinite _), mul_zpow, map_mul,
      pointHom_mul_coeffMap_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Units.val_mul, mul_mul_mul_comm]
    exact congrArg₂ (· * ·) (hx i) (hy i)

end MainEquivalence

end
