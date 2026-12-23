import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.ConvolvedGenerators
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.StepsParts

/-!
# Chains over the parts of operators between steps

A cocharacter glues chains at steps placed at one point.  Generators of relative determinants at one
step give ones for all parts of operators between steps, which all maps keep.  So the chains with
trivial roots over the parts are a functor.

## Main definitions

* `SatakeTheory.StepsPart.chain`, `SatakeTheory.StepsPart.chainMap`: the chains and their maps.
* `SatakeTheory.StepsPart.rooted`: the functor to chains with roots.

## Main results

* `SatakeTheory.StepsPart.exists_generators`: generators for all parts.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation FactorisationOperad LanglandsTheory LanglandsSpectral
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.RunGenerators

namespace SatakeTheory

/-- Over one label the lifts of nodes along a composite hold the same steps. -/
theorem isExact_of_subsingleton {ρ ρ' ρ'' : FactorisationOperation.{w}} [Subsingleton (Label ρ)]
    (f : ρ ⟶ ρ') (g : ρ' ⟶ ρ'') : IsExact f g := fun n => by
  refine Set.ext fun a => ?_
  by_cases ha : a ∈ heckeInputs ρ
  · exact ChainNode.mem_lift_comp_iff f g n (j := labelMap (f ≫ g) (0 : Label ρ''))
      ⟨ha.2, 0, Subsingleton.elim _ _⟩ ((colour ρ).cluster.refl _)
  · exact iff_of_false (fun h => ha ((n.lift (f ≫ g)).inputs_subset h))
      fun h => ha (((n.lift g).lift f).inputs_subset h)

namespace StepsPart

instance (x : StepsPart.{w}) : Subsingleton (Label x.operation) :=
  inferInstanceAs (Subsingleton (Fin 1))

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {K : CommAlgCat.{u} k}
  (p : ChartedPoint K X) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ) {x y z : StepsPart.{w}}

/-- The chain that a cocharacter glues at the steps of a part. -/
@[reducible] def chain (x : StepsPart.{w}) : ChainPoint.{u, w} X (hopfGroup k H) :=
  (x.placed p.value fun _ => 1).chain p T l

/-- The map of chains to a part. -/
def chainMap (e : x ⟶ y) : ChainPoint.Hom (chain p T l x) (chain p T l y) :=
  (placedMap p.value (m := fun _ => 1) (m' := fun _ => 1) e.operation fun b hb => by
    obtain ⟨a, ha, hu⟩ := e.existsUnique_index hb
    rw [show {a : Fin x.source | e.operation.pre.index a = some b} = {a} from
      Set.ext fun a' => ⟨hu a', fun h => h ▸ ha⟩]
    exact finsum_mem_singleton).chain p T l

theorem chainMap_comp (e : x ⟶ y) (e' : y ⟶ z) :
    ChainPoint.Hom.comp (chainMap p T l e) (chainMap p T l e') = chainMap p T l (e ≫ e') :=
  (SpacedSteps.Hom.comp_chain p T l _ _ (isExact_of_subsingleton (ρ := x.operation) _ _)).trans
    (congrArg (SpacedSteps.Hom.chain p T l)
      (SpacedSteps.Hom.ext rfl (Category.comp_id _)))

theorem chainMap_id (x : StepsPart.{w}) :
    chainMap p T l (𝟙 x) = ChainPoint.Hom.id (chain p T l x) :=
  SpacedSteps.Hom.id_chain p T l (x.placed p.value fun _ => 1)

/-! ### Generators -/

/-- The part at one step. -/
@[reducible] def step {q : ℕ} (a : Fin q) : StepsPart.{w} := ⟨q, q, 𝟙 _, a⟩

/-- One step alone. -/
@[reducible] def single {q : ℕ} (a : Fin q) : StepsPart.{w} := ⟨q, 1, singleStep a, 0⟩

/-- A part goes to each of its steps. -/
@[reducible]
def toStep (x : StepsPart.{w}) {a : Fin x.source} (ha : x.operator.index a = some x.output) :
    x ⟶ step a :=
  toFirst (Category.id_comp x.operator) ha

theorem mem_inputsOver_iff (e : x ⟶ y) {U : Set (Fin y.source)} {a : Fin x.source} :
    a ∈ inputsOver e.operation U ↔
      ∃ b ∈ U, e.operation.pre.index a = some b ∧ y.operator.index b = some y.output :=
  and_iff_right rfl

/-- The run below a run of one input. -/
theorem isComap_inputRun (e : x ⟶ y) {b : Fin y.source} (hb : y.operator.index b = some y.output)
    {a : Fin x.source} (ha : e.operation.pre.index a = some b) :
    RootSet.IsComap e.operation (inputRun (x := a) ⟨rfl, e.index_of_pre ha hb⟩)
      (inputRun (x := b) ⟨rfl, hb⟩) := by
  refine Set.ext fun (a' : Fin x.source) => (Iff.trans ?_ (mem_inputsOver_iff e).symm)
  refine ⟨fun (h : a' = a) => ⟨b, rfl, h ▸ ha, hb⟩, fun ⟨b', (hb' : b' = b), h, _⟩ => ?_⟩
  exact (e.existsUnique_index hb).unique (hb' ▸ h) ha

/-- A map to a part with one input, under which the whole has one, reaches the run of the whole. -/
theorem surjective_comap_of_unique {e : x ⟶ y} {b : Fin y.source}
    (hb : y.operator.index b = some y.output)
    (hx : ∀ a a' : Fin x.source, x.operator.index a = some x.output →
      x.operator.index a' = some x.output → a = a') :
    Function.Surjective (RootSet.comap e.operation) := fun D => by
  obtain ⟨a, ha, -⟩ := e.existsUnique_index hb
  refine ⟨inputRun (x := b) ⟨rfl, hb⟩, ((isComap_inputRun e hb ha).eq_comap.symm.trans ?_)⟩
  obtain ⟨a', ha'⟩ := D.nonempty
  refine RootSet.ext (Set.ext fun c => ⟨fun (hc : c = a) => ?_, fun hc => ?_⟩)
  · exact hc.trans (hx a a' (e.index_of_pre ha hb) (D.subset_heckeInputs ha').2) ▸ ha'
  · exact hx c a (D.subset_heckeInputs hc).2 (e.index_of_pre ha hb)

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)

include hH

variable {p T l}

/-- **Generators are pulled along maps to parts** that share the inputs. -/
theorem exists_isKept_of_cover {ι : Type*} {y : ι → StepsPart.{w}} (e : ∀ i, x ⟶ y i)
    (he : ∀ a, x.operator.index a = some x.output → ∃ i b, (e i).operation.pre.index a = some b ∧
      (y i).operator.index b = some (y i).output)
    (hu : ∀ {a i i' b b'}, (e i).operation.pre.index a = some b →
      (y i).operator.index b = some (y i).output → (e i').operation.pre.index a = some b' →
        (y i').operator.index b' = some (y i').output → i = i')
    (g' : ∀ i, RunGenerators (chain p T l (y i))) :
    ∃ g : RunGenerators (chain p T l x), ∀ i, IsKept g (g' i) (chainMap p T l (e i)) := by
  refine exists_isKept_family hH g' (fun i => chainMap p T l (e i))
    (fun i => inferInstanceAs (IsIso (𝟙 K))) (fun D hD => ?_) (fun {D i i' D' E'} h h' => ?_)
    fun {D i D'} h hD a ha a' ha' => ?_
  · obtain ⟨a, ha, rfl⟩ := exists_eq_inputRun hD
    obtain ⟨i, b, hab, hb⟩ := he a ha.2
    exact ⟨i, _, isComap_inputRun (e i) hb hab⟩
  · have key : ∀ {i} {D' : RootSet (y i).operation}, RootSet.IsComap (e i).operation D D' →
        ∀ {a}, a ∈ D.carrier ↔ ∃ b ∈ D'.carrier, (e i).operation.pre.index a = some b ∧
          (y i).operator.index b = some (y i).output := fun {i D'} h {a} =>
      (Set.ext_iff.1 h a).trans (mem_inputsOver_iff (e i))
    obtain ⟨a, ha⟩ := D.nonempty
    obtain ⟨b, -, h₁, h₂⟩ := (key h).1 ha
    obtain ⟨b', -, h₁', h₂'⟩ := (key h').1 ha
    obtain rfl := hu h₁ h₂ h₁' h₂'
    refine congrArg (Sigma.mk _) (RootSet.ext (Set.ext fun b => ?_))
    have hi : ∀ {D' E' : RootSet (y i).operation}, RootSet.IsComap (e i).operation D D' →
        RootSet.IsComap (e i).operation D E' → b ∈ D'.carrier → b ∈ E'.carrier := by
      intro D' E' h h' hb
      have hb' := (D'.subset_heckeInputs hb).2
      obtain ⟨a, ha, -⟩ := (e i).existsUnique_index hb'
      obtain ⟨b', hb₁, hab, -⟩ := (key h').1 ((key h).2 ⟨b, hb, ha, hb'⟩)
      exact Option.some_injective _ (ha.symm.trans hab) ▸ hb₁
    exact ⟨hi h h', hi h' h⟩
  · obtain ⟨b, hb, hab, hb'⟩ := (mem_inputsOver_iff (e i)).1 (h.le ha)
    obtain ⟨b', hb₁, hab', -⟩ := (mem_inputsOver_iff (e i)).1 (h.le ha')
    obtain rfl := hD hb hb₁
    exact ((e i).existsUnique_index hb').unique hab hab'

/-- **Generators for all parts** that all maps keep. -/
theorem exists_generators (g₁ : RunGenerators (chain p T l (step.{w} (0 : Fin 1)))) :
    ∃ g : ∀ x : StepsPart.{w}, RunGenerators (chain p T l x),
      IsKept (g (step 0)) g₁ (chainMap p T l (𝟙 _)) ∧
        ∀ {x y} (e : x ⟶ y), IsKept (g x) (g y) (chainMap p T l e) := by
  have hs {q : ℕ} {a a' : Fin q} : (singleStep.{w} a).index a' = some (0 : Fin 1) ↔ a' = a :=
    output_selectSteps.trans eq_comm
  have hj : Function.Injective (𝟙 K : K ⟶ K).hom := Function.injective_id
  -- one step alone
  let e₁ {q : ℕ} (a : Fin q) : single.{w} a ⟶ step (0 : Fin 1) :=
    toSecond (Category.comp_id _) 0 fun b _ =>
      ⟨a, (hs.2 rfl).trans (congrArg some (Subsingleton.elim _ _)), fun a' ha' =>
        hs.1 (ha'.trans (congrArg some (Subsingleton.elim _ _)))⟩
  let e₂ {q : ℕ} (a : Fin q) : single.{w} a ⟶ step a := toStep _ (hs.2 rfl)
  have hE {q : ℕ} (a : Fin q) : ∃ g, IsKept g g₁ (chainMap p T l (e₁ a)) := by
    obtain ⟨g, hg⟩ := exists_isKept_of_cover hH (fun _ : PUnit.{1} => e₁ a)
      (fun b hb => ⟨⟨⟩, 0, hb, rfl⟩) (fun {_ _ _ _ _} _ _ _ _ => rfl) fun _ => g₁
    exact ⟨g, hg ⟨⟩⟩
  choose gE hE using @hE
  choose gS hS using fun (q : ℕ) (a : Fin q) => exists_isKept hH (gE a) (chainMap p T l (e₂ a))
  -- all parts
  have hg (x : StepsPart.{w}) : ∃ g : RunGenerators (chain p T l x),
      ∀ a : {a // x.operator.index a = some x.output},
        IsKept g (gS _ a.1) (chainMap p T l (toStep x a.2)) :=
    exists_isKept_of_cover hH (fun a : {a // x.operator.index a = some x.output} => toStep x a.2)
      (fun a ha => ⟨⟨a, ha⟩, a, rfl, rfl⟩)
      (fun {a i i' b b'} h₁ h₂ h₁' h₂' => Subtype.ext ((Option.some_injective _ h₂).symm.trans
        ((Option.some_injective _ (h₁.symm.trans h₁')).trans (Option.some_injective _ h₂'))))
      fun a => gS x.source a.1
  choose g hg using hg
  -- it is enough to see the steps
  have h₀ {x y : StepsPart.{w}} (e : x ⟶ y) (h : ∀ b hb, IsKept (g x) (gS y.source b)
      (chainMap p T l (e ≫ toStep y hb))) : IsKept (g x) (g y) (chainMap p T l e) := by
    refine isKept_of_subsingleton hH fun D hD => ?_
    obtain ⟨b, hb, rfl⟩ := exists_eq_inputRun hD
    have key := (isComap_inputRun (toStep y hb.2) (b := b) rfl rfl).eq_comap
    refine (congrArg (fun D => IsScaledAt (g x) (g y) (chainMap p T l e) D 1) key).mpr ?_
    refine isScaledAt_of_comp hH (hg y ⟨b, hb.2⟩ _) hj ?_
    rw [chainMap_comp, map_one]
    exact h b hb.2 _
  have h₁ {p₀ q r : ℕ} {f : steps.{w} p₀ ⟶ steps q} {f' : steps.{w} q ⟶ steps r}
      {h : steps.{w} p₀ ⟶ steps r} (w : f ≫ f' = h) {b : Fin q} {c : Fin r}
      (hb : f'.index b = some c) : IsKept (g ⟨p₀, r, h, c⟩) (g ⟨p₀, q, f, b⟩)
        (chainMap p T l (toFirst w hb)) := h₀ _ fun a ha => by
    have ha' : h.index a = some c := w ▸ comp_eq_some ha hb
    have e : toFirst w hb ≫ toStep ⟨p₀, q, f, b⟩ ha = toStep ⟨p₀, r, h, c⟩ ha' :=
      Hom.ext (Operation.Hom.ext (Category.comp_id _) w)
    rw [e]
    exact hg ⟨p₀, r, h, c⟩ ⟨a, ha'⟩
  have h₂ {x : StepsPart.{w}} {q : ℕ} {b : Fin q} (e : x ⟶ step b) :
      IsKept (g x) (gS q b) (chainMap p T l e) := by
    obtain ⟨a, ha, hu⟩ := e.existsUnique_index (b := b) rfl
    let f : steps.{w} x.source ⟶ steps q := e.operation.pre
    have w : f ≫ singleStep b = singleStep a := eq_singleStep fun a' =>
      output_comp_singleStep.trans ⟨hu a', fun h => h ▸ ha⟩
    let y : StepsPart.{w} := ⟨x.source, q, f, b⟩
    let e₃ : single a ⟶ y := toFirst w (hs.2 rfl)
    let e₄ : single a ⟶ single b := toSecond w 0 fun b' hb' => ⟨a, hs.1 hb' ▸ ha, fun a' ha' =>
      hu a' (hs.1 hb' ▸ ha')⟩
    let e₅ : y ⟶ step b := toSecond (Category.comp_id f) b fun b' hb' => ⟨a,
      ha.trans hb'.symm, fun a' ha' => hu a' (ha'.trans hb')⟩
    have k₃ : IsKept (gE a) (g y) (chainMap p T l e₃) := by
      refine (hg y ⟨a, ha⟩).of_comp hH hj (surjective_comap_of_unique (b := a) rfl fun a₁ a₂ h h' =>
        (hu a₁ h).trans (hu a₂ h').symm) ?_
      rw [chainMap_comp, show e₃ ≫ toStep y ha = e₂ a from
        Hom.ext (Operation.Hom.ext (Category.comp_id _) w)]
      exact hS _ a
    have k₄ : IsKept (gE a) (gE b) (chainMap p T l e₄) := by
      refine (hE b).of_comp hH hj (surjective_comap_of_unique (b := (0 : Fin 1)) rfl
        fun b₁ b₂ h h' => (hs.1 h).trans (hs.1 h').symm) ?_
      rw [chainMap_comp, show e₄ ≫ e₁ b = e₁ a from
        Hom.ext (Operation.Hom.ext w (Category.comp_id _))]
      exact hE a
    have k₅ : IsKept (g y) (gS q b) (chainMap p T l e₅) := by
      refine (k₃.comp_iff hH).1 ?_
      rw [chainMap_comp, show e₃ ≫ e₅ = e₄ ≫ e₂ b from Hom.ext (Operation.Hom.ext
        ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm)), ← chainMap_comp]
      exact (k₄.comp_iff hH).2 (hS q b)
    have hw : f ≫ e.operation.post = x.operator :=
      (congrArg (f ≫ ·) (Category.id_comp _)).symm.trans e.operation.fac
    rw [show e = toFirst (f := f) hw e.operation.map_root ≫ e₅ from Hom.ext
      (Operation.Hom.ext (Category.id_comp _).symm (Category.id_comp _).symm), ← chainMap_comp]
    exact ((h₁ hw e.operation.map_root).comp_iff hH).2 k₅
  refine ⟨g, ?_, fun e => h₀ e fun b hb => h₂ _⟩
  have e : singleStep.{w} (0 : Fin 1) = 𝟙 (steps 1) :=
    (Category.id_comp _).symm.trans (comp_singleStep_zero (𝟙 (steps 1)))
  have h₃ : IsKept (gS 1 0) g₁ (chainMap p T l (𝟙 (step (0 : Fin 1)))) := by
    refine ((hS 1 0).comp_iff hH).1 ?_
    rw [chainMap_comp, Category.comp_id, show e₂ (0 : Fin 1) = e₁ 0 from
      Hom.ext (Operation.Hom.ext e.symm e)]
    exact hE 0
  rw [show 𝟙 (step (0 : Fin 1)) = toStep (step (0 : Fin 1)) rfl ≫ 𝟙 _ from
    Hom.ext (Operation.Hom.ext (Category.id_comp _).symm (Category.id_comp _).symm),
    ← chainMap_comp]
  exact ((hg (step (0 : Fin 1)) ⟨0, rfl⟩).comp_iff hH).2 h₃

/-- **Generators for all parts** that extend those of a part with one input. -/
theorem exists_generators_of_unique {x : StepsPart.{w}} {a : Fin x.source}
    (ha : ∀ a', x.operator.index a' = some x.output ↔ a' = a) (g₀ : RunGenerators (chain p T l x)) :
    ∃ g : ∀ x : StepsPart.{w}, RunGenerators (chain p T l x),
      IsKept (g x) g₀ (chainMap p T l (𝟙 _)) ∧
        ∀ {x y} (e : x ⟶ y), IsKept (g x) (g y) (chainMap p T l e) := by
  have hs {q : ℕ} {a a' : Fin q} : (singleStep.{w} a).index a' = some (0 : Fin 1) ↔ a' = a :=
    output_selectSteps.trans eq_comm
  have w : x.operator ≫ singleStep x.output = singleStep a := eq_singleStep fun a' =>
    output_comp_singleStep.trans (ha a')
  let e : single.{w} a ⟶ x := toFirst w (hs.2 rfl)
  let e' : single.{w} a ⟶ step (0 : Fin 1) :=
    toSecond (Category.comp_id _) 0 fun b _ =>
      ⟨a, (hs.2 rfl).trans (congrArg some (Subsingleton.elim _ _)), fun a' ha' =>
        hs.1 (ha'.trans (congrArg some (Subsingleton.elim _ _)))⟩
  obtain ⟨gE, hE⟩ := exists_isKept_of_cover hH (fun _ : PUnit.{1} => e)
    (fun b hb => ⟨⟨⟩, b, rfl, (ha b).2 (hs.1 hb)⟩) (fun {_ _ _ _ _} _ _ _ _ => rfl) fun _ => g₀
  obtain ⟨g₁, hg₁⟩ := exists_isKept hH gE (chainMap p T l e')
  obtain ⟨g, hg, hg'⟩ := exists_generators hH g₁
  have h₁ : IsKept (g (single a)) gE (chainMap p T l (𝟙 _)) := by
    refine hg₁.of_comp hH Function.injective_id (surjective_comap_of_unique (b := (0 : Fin 1)) rfl
      fun b₁ b₂ h h' => (hs.1 h).trans (hs.1 h').symm) ?_
    rw [chainMap_comp, Category.id_comp, ← Category.comp_id e', ← chainMap_comp]
    exact ((hg' e').comp_iff hH).2 hg
  refine ⟨g, ((hg' e).comp_iff hH).1 ?_, hg'⟩
  rw [chainMap_comp, Category.comp_id, ← Category.id_comp e, ← chainMap_comp]
  exact (h₁.comp_iff hH).2 (hE ⟨⟩)

omit hH

/-- **The chains of the parts as a functor** to chains with roots. -/
def rooted {g : ∀ x : StepsPart.{w}, RunGenerators (chain p T l x)}
    (hg : ∀ {x y} (e : x ⟶ y), IsKept (g x) (g y) (chainMap p T l e)) :
    StepsPart.{w} ⥤ RootedChainPoint.{u, w} k H X where
  obj x := (g x).rooted hH
  map e := RunGenerators.hom hH (hg e).scalars
  map_id x := (hom_congr hH (chainMap_id p T l x) _ (isKept_id hH (g x)).scalars fun _ => rfl).trans
    (hom_eq_id hH _ fun _ => rfl)
  map_comp e e' := by
    rw [hom_comp_hom]
    refine hom_congr hH (chainMap_comp p T l e e').symm _ _ fun D => ?_
    simp only [Scalars.comp_scalar, scalarsOf_scalar, map_one, mul_one]

end StepsPart

end SatakeTheory
