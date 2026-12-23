import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.RunMaps
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine
import Canon.Lemmas.SatakeTheory.Existence.Idle.Determinant
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.AttachedSteps
import Canon.Lemmas.SatakeTheory.Tori.DetRatio.EqualComposites

/-!
# Composites with an idle run inserted

A chain of one step is read over an operation with more steps, which are idle.  The relative
determinants of the step and of its union with an idle run are both that of the step of the chain,
and composing with the element of an idle run multiplies by its scalar.

## Main results

* `SatakeTheory.pushSections_readMap`: maps read over another operation map sections as the maps do.
* `SatakeTheory.scalar_smul_of_left`, `SatakeTheory.scalar_smul_of_right`: an idle run before or after
  the step.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral LanglandsTheory HopfAlgebra SatakeTheory.LocalHecke
open LanglandsStatement.FactorisationOperation LanglandsStatement.RankedDet
open LanglandsTheory.Hecke (isRunPushed_iff injective_runPush)
open scoped TensorProduct

-- the linter unfolds the relative determinants
set_option linter.unusedSectionVars false

namespace SatakeTheory

section Step

variable {Y Z : FactorisationOperad.{u + 1}} {g h : Y ⟶ Z} {s : Fin Z.index.card}
  {a : Fin Y.index.card} (hg : ∀ x ∈ heckeInputs ⟨Y, Z, g, s⟩, x = a)
  (hl : ∀ j, Reaches ⟨Y, Z, g, s⟩ a j → Reaches ⟨Y, Z, h, s⟩ a j)
  {E : RootSet (⟨Y, Z, g, s⟩ : FactorisationOperation.{u + 1})}
  {L : Set (Label (⟨Y, Z, g, s⟩ : FactorisationOperation.{u + 1}))}
  {n : ChainNode (otherOperation (⟨Y, Z, g, s⟩ : FactorisationOperation.{u + 1}) h)}

include hg in
/-- The run of a step is the step. -/
theorem carrier_of_step : E.carrier = {a} := by
  obtain ⟨x, hx⟩ := E.nonempty
  obtain rfl := hg x (E.subset_heckeInputs hx)
  exact Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => hg y (E.subset_heckeInputs hy)⟩

/-- A node without the step is read as the node before it. -/
theorem node_eq_before (hL : L = E.labels) (ha : a ∉ n.inputs) :
    (stepReading hg hl).node (n.around L) = E.before :=
  ChainNode.ext hL rfl ((Set.eq_empty_of_forall_notMem (s := n.inputs ∩ _) fun x hx =>
    ha (hg x hx.2 ▸ hx.1)).trans (Set.eq_empty_of_forall_notMem fun x hx =>
      hx.1 ((carrier_of_step hg (E := E)).ge (hg x (E.before.inputs_subset hx)))).symm)

/-- A node with the step is read as the node after it. -/
theorem node_eq_after (hL : L = E.labels) (ha : a ∈ n.inputs) :
    (stepReading hg hl).node (n.around L) = E.after := by
  refine ChainNode.ext hL rfl (Set.ext fun x =>
    ⟨fun hx => Or.inr ((carrier_of_step hg (E := E)).ge (hg x hx.2)), fun hx => ?_⟩)
  have hx' := E.after.inputs_subset hx
  exact ⟨hg x hx' ▸ ha, hx'⟩

include hg hl in
/-- Runs with the step reach all labels. -/
theorem labels_eq_of_step
    {D : RootSet (otherOperation (⟨Y, Z, g, s⟩ : FactorisationOperation.{u + 1}) h)}
    (ha : a ∈ D.carrier) : D.labels = E.labels := by
  have h₁ (j : Label (⟨Y, Z, g, s⟩ : FactorisationOperation.{u + 1})) : Reaches ⟨Y, Z, g, s⟩ a j :=
    reaches_of_one_input hg E.isHecke j
  exact Set.ext fun j => ⟨fun _ => ⟨a, (carrier_of_step hg (E := E)).ge rfl, h₁ j⟩,
    fun _ => ⟨a, ha, hl j (h₁ j)⟩⟩

/-- The nodes before and after a run with the step are read as those of the step. -/
theorem node_eq_of_step
    {D : RootSet (otherOperation (⟨Y, Z, g, s⟩ : FactorisationOperation.{u + 1}) h)}
    (ha : a ∈ D.carrier) :
    (stepReading hg hl).node (D.before.around D.labels) = E.before ∧
      (stepReading hg hl).node (D.after.around D.labels) = E.after :=
  ⟨node_eq_before hg hl (labels_eq_of_step hg hl ha) fun h => h.1 ha,
    node_eq_after hg hl (labels_eq_of_step hg hl ha) (Or.inr ha)⟩

end Step

section Push

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- Pullbacks of sections along equal maps of torsors are equal. -/
theorem pullback_congr {D D' : PuncturedDiscData X}
    {P : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
    {P' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
    {f f' : D ⟶ D'} (hf : f = f')
    {e : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P}
    {e' : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f')) P' P}
    (he : e.hom = e'.hom) (s : DiscSections D P) :
    DiscSections.pullback f e s = DiscSections.pullback f' e' s := by
  subst hf
  rw [SchemeTorsor.MapOver.ext he]

/-- Maps read over another operation map sections as the maps do. -/
theorem pushSections_readMap {A B : ChainPoint.{u, w} X (hopfGroup k H)}
    {Y : FactorisationOperad.{w}} {h : Y ⟶ A.operation.tgt} {r : NodeReading A.operation h}
    (g : ChainPoint.Hom A B) {f : otherOperation A.operation h ⟶ B.operation}
    (hf : r.Follows (.self B.operation) f g.operation)
    {L : Set (Label (otherOperation A.operation h))} {L' : Set (Label B.operation)}
    {n : ChainNode (otherOperation A.operation h)} {n' : ChainNode B.operation}
    (hn : n.around L ≤ (n'.around L').lift f)
    (hn' : (r.node (n.around L)).around L ≤ (n'.around L').lift g.operation)
    (v : A.SectionsOn L (r.node (n.around L))) :
    ChainPoint.pushSections (A := readChain A r) (B := B) (readMap g hf) hn v =
      ChainPoint.pushSections g hn' v := by
  have h₁ : (ChainPoint.pushTorsor (A := readChain A r) (B := B) (readMap g hf) hn).hom =
      (ChainPoint.pushTorsor g hn').hom :=
    ChainPoint.comp_restrict (A := A) (n := r.node (n.around L))
      (n' := r.node ((n'.around L').lift f)) (n'' := (n'.around L').lift g.operation)
      (g.torsor (n'.around L')).hom (r.node_mono hn) (hf.node_lift_le (n'.around L'))
  exact pullback_congr rfl h₁ v

end Push

section Maps

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A] {N₀ N₁ : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁]
  [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] {J : Ideal A} {Γ : Submodule A (N₀ × N₁)}
  {R' : Type u} [CommRing R'] {A' : Type u} [CommRing A'] [Algebra R' A'] {N₀' N₁' : Type u}
  [AddCommGroup N₀'] [Module A' N₀'] [Module R' N₀'] [IsScalarTower R' A' N₀'] [AddCommGroup N₁']
  [Module A' N₁'] [Module R' N₁'] [IsScalarTower R' A' N₁'] {J' : Ideal A'}
  {Γ' : Submodule A' (N₀' × N₁')}

variable (R J Γ) in
/-- The maps at all stages, as a type compared by its arguments. -/
private def Maps : Type u :=
  Family R J Γ

/-- The second map is the image of the first one. -/
private def IsPushedMap {σ : R →+* R'} (f₀ : N₀ →ₛₗ[σ] N₀') (f₁ : N₁ →ₛₗ[σ] N₁') (ω : Maps R J Γ)
    (ω' : Maps R' J' Γ') : Prop :=
  IsPushedBy f₀ f₁ ω ω'

/-- The values of two maps agree. -/
private def HaveEqualValues {σ : R →+* R'} (f g : N₀ →ₛₗ[σ] N₀') : Prop :=
  ∀ v, f v = g v

private theorem IsPushedMap.congr {σ : R →+* R'} {f₀ g₀ : N₀ →ₛₗ[σ] N₀'} {f₁ g₁ : N₁ →ₛₗ[σ] N₁'}
    (e₀ : HaveEqualValues f₀ g₀) (e₁ : HaveEqualValues f₁ g₁) {ω : Maps R J Γ} {ω' : Maps R' J' Γ'}
    (h : IsPushedMap f₀ f₁ ω ω') : IsPushedMap g₀ g₁ ω ω' := by
  rwa [← LinearMap.ext e₀, ← LinearMap.ext e₁]

/-- The element of the relative determinant of one lattice has the scalar. -/
private def HasScalar (h : Tori.IsFull Γ) (η : Maps R J Γ) (r : R) : Prop :=
  Tori.equalScalar (R := R) (J := J) h η = r

end Maps

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Extensions

variable {A : ChainPoint.{u, w} X (hopfGroup k H)} {D₁ D₂ D₃ : RootSet A.operation}
  (h₁ : IsIdleRun A D₁) (h₂ : IsIdleRun A D₂) (h : RootSet.IsSplit D₁ D₂ D₃) {a₁ : A.RunDet D₁}
  {a₂ : A.RunDet D₂} {a₃ : A.RunDet D₃}

include hH

/-- Extending the relative determinant of an earlier idle run keeps its scalar. -/
private theorem equalScalar_left {η : rankedDetLine A.algebra (A.graphsSumIdeal D₃.labels)
      (A.agreeing h.agreesOff_before_middle)}
    (e : IsExtensionOf (A.sectionsRestrict (n := D₃.before) (n' := D₁.before) h.labels_left
        h.before_le_left) (A.sectionsRestrict (n := h.middle) (n' := D₁.after) h.labels_left
          h.middle_le_left) η.1 (ChainPoint.RunDet.family a₁)) :
    Tori.equalScalar (isFull_agreeing h.agreesOff_before_middle ((isIdleRun_left_iff h).1 h₁)) η.1 =
      h₁.scalar a₁ :=
  Tori.equalScalar_of_isExtensionOf _ h₁.isFull (RunMul.isStageRestriction_sectionsRestrict hH A
    h.labels_left h.agreesOff_before_middle D₁.agreesOff_before_after h.before_le_left
      h.middle_le_left fun _ ha _ hj => ⟨_, by_contra fun h' =>
        ha ⟨Or.inl, fun h'' => h''.resolve_right h'⟩, hj⟩).restrict_mem e

/-- Extending the relative determinant of a later idle run keeps its scalar. -/
private theorem equalScalar_right {η : rankedDetLine A.algebra (A.graphsSumIdeal D₃.labels)
      (A.agreeing h.agreesOff_middle_after)}
    (e : IsExtensionOf (A.sectionsRestrict (n := h.middle) (n' := D₂.before) h.labels_right
        h.middle_le_right) (A.sectionsRestrict (n := D₃.after) (n' := D₂.after) h.labels_right
          h.after_le_right) η.1 (ChainPoint.RunDet.family a₂)) :
    Tori.equalScalar (isFull_agreeing h.agreesOff_middle_after ((isIdleRun_right_iff h).1 h₂)) η.1 =
      h₂.scalar a₂ :=
  Tori.equalScalar_of_isExtensionOf _ h₂.isFull (RunMul.isStageRestriction_sectionsRestrict hH A
    h.labels_right h.agreesOff_middle_after D₂.agreesOff_before_after h.middle_le_right
      h.after_le_right fun _ ha _ hj => ⟨_, by_contra fun h' =>
        ha ⟨fun h'' => h''.imp id fun h₁ => h.subset_left h₁,
          fun h'' => h''.imp id fun h₃ => (h.mem_or_mem h₃).resolve_right h'⟩, hj⟩).restrict_mem e

variable (hc : A.IsRunComposite h a₁ a₂ a₃)

include hc

/-- The elements of a composite with an earlier idle run as maps at all stages. -/
private theorem exists_maps_left :
    ∃ (η₁ : Maps A.algebra (A.graphsSumIdeal D₃.labels) (A.agreeing h.agreesOff_before_middle))
      (η₂ : Maps A.algebra (A.graphsSumIdeal D₃.labels) (A.agreeing h.agreesOff_middle_after))
      (ζ₂ : Maps A.algebra (A.graphsSumIdeal D₂.labels) (A.agreeing D₂.agreesOff_before_after))
      (ζ₃ : Maps A.algebra (A.graphsSumIdeal D₃.labels) (A.agreeing D₃.agreesOff_before_after)),
      IsCompatible η₁ ∧ IsCompatible η₂ ∧ IsCompatible ζ₂ ∧ IsCompatible ζ₃ ∧
        ζ₂ = ChainPoint.RunDet.family a₂ ∧ ζ₃ = ChainPoint.RunDet.family a₃ ∧
        HasScalar (isFull_agreeing h.agreesOff_before_middle ((isIdleRun_left_iff h).1 h₁)) η₁
          (h₁.scalar a₁) ∧
        IsExtensionOf (A.sectionsRestrict (n := h.middle) (n' := D₂.before) h.labels_right
          h.middle_le_right) (A.sectionsRestrict (n := D₃.after) (n' := D₂.after) h.labels_right
            h.after_le_right) η₂ ζ₂ ∧ IsComposite η₁ η₂ ζ₃ := by
  obtain ⟨η₁, η₂, e₁, e₂, hη⟩ := (RunMul.isRunComposite_iff_family hH h).1 hc
  exact ⟨η₁.1, η₂.1, _, _, η₁.2, η₂.2, isCompatible_family hH A a₂, isCompatible_family hH A a₃, rfl,
    rfl, equalScalar_left hH h₁ h e₁, e₂, hη⟩

/-- The elements of a composite with a later idle run as maps at all stages. -/
private theorem exists_maps_right :
    ∃ (η₁ : Maps A.algebra (A.graphsSumIdeal D₃.labels) (A.agreeing h.agreesOff_before_middle))
      (η₂ : Maps A.algebra (A.graphsSumIdeal D₃.labels) (A.agreeing h.agreesOff_middle_after))
      (ζ₁ : Maps A.algebra (A.graphsSumIdeal D₁.labels) (A.agreeing D₁.agreesOff_before_after))
      (ζ₃ : Maps A.algebra (A.graphsSumIdeal D₃.labels) (A.agreeing D₃.agreesOff_before_after)),
      IsCompatible η₁ ∧ IsCompatible η₂ ∧ IsCompatible ζ₁ ∧ IsCompatible ζ₃ ∧
        ζ₁ = ChainPoint.RunDet.family a₁ ∧ ζ₃ = ChainPoint.RunDet.family a₃ ∧
        HasScalar (isFull_agreeing h.agreesOff_middle_after ((isIdleRun_right_iff h).1 h₂)) η₂
          (h₂.scalar a₂) ∧
        IsExtensionOf (A.sectionsRestrict (n := D₃.before) (n' := D₁.before) h.labels_left
          h.before_le_left) (A.sectionsRestrict (n := h.middle) (n' := D₁.after) h.labels_left
            h.middle_le_left) η₁ ζ₁ ∧ IsComposite η₁ η₂ ζ₃ := by
  obtain ⟨η₁, η₂, e₁, e₂, hη⟩ := (RunMul.isRunComposite_iff_family hH h).1 hc
  exact ⟨η₁.1, η₂.1, _, _, η₁.2, η₂.2, isCompatible_family hH A a₁, isCompatible_family hH A a₃, rfl,
    rfl, equalScalar_right hH h₂ h e₂, e₁, hη⟩

end Extensions

section Nodes

variable {x : ChainPoint.{u, w} X (hopfGroup k H)}

include hH in
/-- Sections at one node agree when they are equal. -/
theorem mem_agreeing_self_iff {L : Set (Label x.operation)} {m : ChainNode x.operation}
    (h : ChainNode.AgreesOff m m L) (p : x.SectionsOn L m × x.SectionsOn L m) :
    p ∈ x.agreeing h ↔ p.1 = p.2 := by
  have hd (v : x.SectionsOn L m) : (v, v) ∈ x.agreeing h := rfl
  refine ⟨fun hp => ?_, fun e => ?_⟩
  · have := (eq_zero_of_mem_agreeing hH x h).2 _ (sub_mem hp (hd p.2)) (sub_self _)
    exact sub_eq_zero.1 (congrArg Prod.fst this)
  · obtain ⟨v, w⟩ := p
    obtain rfl : v = w := e
    exact hd v

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The identity restricts sections identically. -/
theorem sectionsRestrict_self {L : Set (Label x.operation)} {m : ChainNode x.operation}
    (hL : L ⊆ L) (h : m.around L ≤ m.around L) (v : x.SectionsOn L m) :
    x.sectionsRestrict hL h v = v :=
  DiscSections.pullback_id (f := x.discOnHom hL) (x.restrict h) (x.restrict_refl _) v

include hH in
/-- Elements with one image over an isomorphism of algebras are equal. -/
theorem eq_of_isRunPushed {E : RootSet x.operation} {y : ChainPoint.{u, w} X (hopfGroup k H)}
    {u : ChainPoint.Hom x y} (hu : IsIso u.map) {F : RootSet y.operation}
    (hF : RootSet.IsComap u.operation E F) {a b : x.RunDet E} {c : y.RunDet F}
    (ha : ChainPoint.IsRunPushed u hF a c) (hb : ChainPoint.IsRunPushed u hF b c) : a = b := by
  have hpush := fun {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E) => exists_runPushMap hH f h
  exact injective_runPush (invertible_runDet_chainPoint.{u, w} (X := X) hH) hpush hu
    (((isRunPushed_iff hpush u hF).1 ha).symm.trans ((isRunPushed_iff hpush u hF).1 hb))

include hH in
/-- Compatible maps with the image of an element over an isomorphism of algebras are those of the
element. -/
private theorem eq_runFamily {E : RootSet x.operation} {y : ChainPoint.{u, w} X (hopfGroup k H)}
    {u : ChainPoint.Hom x y} (hu : IsIso u.map) {F : RootSet y.operation}
    (hF : RootSet.IsComap u.operation E F) {ω : x.RunDet E} {b : y.RunDet F}
    (hb : ChainPoint.IsRunPushed u hF ω b) {c : Family x.algebra (x.graphsSumIdeal E.labels)
      (x.agreeing E.agreesOff_before_after)} (cc : IsCompatible c)
    (hc : IsPushedBy (ChainPoint.pushBefore u hF) (ChainPoint.pushAfter u hF) c
      (ChainPoint.RunDet.family b)) : c = runFamily x E ω := by
  have key := @exists_rankedFamily_eq _ _ _ _ _ _ _ _ _ _ _ hH x _ _ _ E.agreesOff_before_after
  have hex : ∃ c' : x.RunDet E, ChainPoint.RunDet.family c' = c := key cc
  obtain ⟨c', hc'⟩ := hex
  subst hc'
  exact congrArg (runFamily x E)
    (eq_of_isRunPushed hH hu hF ((isRunPushed_iff_family hH u hF c' b).2 hc) hb)

variable {E : RootSet x.operation} {L L' : Set (Label x.operation)}
  {m₀ m₁ m₂ n₀ n₁ : ChainNode x.operation} {h₀₁ : ChainNode.AgreesOff m₀ m₁ L}
  {h₁₂ : ChainNode.AgreesOff m₁ m₂ L} {h₀₂ : ChainNode.AgreesOff m₀ m₂ L}
  {h' : ChainNode.AgreesOff n₀ n₁ L'} {y y' : ChainPoint.{u, w} X (hopfGroup k H)}
  {u : ChainPoint.Hom x y} (hu : IsIso u.map) {v : ChainPoint.Hom x y'} (hv : IsIso v.map)
  {F : RootSet y.operation} (hF : RootSet.IsComap u.operation E F)
  {F' : RootSet y'.operation} (hF' : RootSet.IsComap v.operation E F') {ω : x.RunDet E}
  {b : y.RunDet F} {b' : y'.RunDet F'} (hb : ChainPoint.IsRunPushed u hF ω b)
  (hb' : ChainPoint.IsRunPushed v hF' ω b') (eL : L = E.labels) (eL' : L' = E.labels)
  (e₀ : m₀ = E.before) (e₂ : m₂ = E.after) (e₀' : n₀ = E.before) (e₁' : n₁ = E.after) (l : L' ⊆ L)
  {J : Ideal (PuncturedDiscData.functionsFunctor.obj (x.discOn L))} (eJ : J = x.graphsSumIdeal L)
  {J' : Ideal (PuncturedDiscData.functionsFunctor.obj (x.discOn L'))}
  (eJ' : J' = x.graphsSumIdeal L')
  {Γ₀₁ : Submodule (PuncturedDiscData.functionsFunctor.obj (x.discOn L))
    (x.SectionsOn L m₀ × x.SectionsOn L m₁)} (e₀₁ : Γ₀₁ = x.agreeing h₀₁)
  {Γ₁₂ : Submodule (PuncturedDiscData.functionsFunctor.obj (x.discOn L))
    (x.SectionsOn L m₁ × x.SectionsOn L m₂)} (e₁₂ : Γ₁₂ = x.agreeing h₁₂)
  {Γ₀₂ : Submodule (PuncturedDiscData.functionsFunctor.obj (x.discOn L))
    (x.SectionsOn L m₀ × x.SectionsOn L m₂)} (e₀₂ : Γ₀₂ = x.agreeing h₀₂)
  {Γ' : Submodule (PuncturedDiscData.functionsFunctor.obj (x.discOn L'))
    (x.SectionsOn L' n₀ × x.SectionsOn L' n₁)} (e' : Γ' = x.agreeing h')
  {η₁ : Maps x.algebra J Γ₀₁} {η₂ : Maps x.algebra J Γ₁₂} {a : Maps x.algebra J' Γ'}
  {c : Maps x.algebra J Γ₀₂} (c₁ : IsCompatible η₁) (c₂ : IsCompatible η₂) (ca : IsCompatible a)
  (cc : IsCompatible c) (hc : IsComposite η₁ η₂ c)
  {f₀ : x.SectionsOn L m₀ →ₛₗ[u.map.hom.toRingHom] y.SectionsOn F.labels F.before}
  {f₁ : x.SectionsOn L m₂ →ₛₗ[u.map.hom.toRingHom] y.SectionsOn F.labels F.after}
  (hpc : IsPushedMap f₀ f₁ c (ChainPoint.RunDet.family b))
  {p₀ : m₀.around L ≤ (F.before.around F.labels).lift u.operation}
  (ep₀ : HaveEqualValues f₀ (ChainPoint.pushSections u p₀))
  {p₁ : m₂.around L ≤ (F.after.around F.labels).lift u.operation}
  (ep₁ : HaveEqualValues f₁ (ChainPoint.pushSections u p₁))
  {g₀ : x.SectionsOn L' n₀ →ₛₗ[v.map.hom.toRingHom] y'.SectionsOn F'.labels F'.before}
  {g₁ : x.SectionsOn L' n₁ →ₛₗ[v.map.hom.toRingHom] y'.SectionsOn F'.labels F'.after}
  (hpa : IsPushedMap g₀ g₁ a (ChainPoint.RunDet.family b'))
  {q₀ : n₀.around L' ≤ (F'.before.around F'.labels).lift v.operation}
  (eq₀ : HaveEqualValues g₀ (ChainPoint.pushSections v q₀))
  {q₁ : n₁.around L' ≤ (F'.after.around F'.labels).lift v.operation}
  (eq₁ : HaveEqualValues g₁ (ChainPoint.pushSections v q₁))

include hH hu hv hb hb' eL eL' e₀ e₂ e₀' e₁' eJ eJ' e₀₁ e₁₂ e₀₂ e' c₁ c₂ ca cc hc hpc ep₀ ep₁ hpa
  eq₀ eq₁

/-- **Composing with an idle run before a run** multiplies by the scalar of the idle run. -/
private theorem smul_of_left (e₁ : m₁ = E.before) {l₀ : m₁.around L ≤ n₀.around L'}
    {l₁ : m₂.around L ≤ n₁.around L'} {π₀ : x.SectionsOn L m₁ →ₗ[x.algebra] x.SectionsOn L' n₀}
    {π₁ : x.SectionsOn L m₂ →ₗ[x.algebra] x.SectionsOn L' n₁} (hext : IsExtensionOf π₀ π₁ η₂ a)
    (hπ₀ : HaveEqualValues π₀ (x.sectionsRestrict l l₀))
    (hπ₁ : HaveEqualValues π₁ (x.sectionsRestrict l l₁))
    {hfull : Tori.IsFull Γ₀₁} {s : x.algebra} (hs : HasScalar hfull η₁ s) : s • ω = ω := by
  subst eL eL' e₀ e₁ e₂ e₀' e₁' eJ eJ' e₀₁ e₁₂ e₀₂ e' hs
  let η₁' : rankedDetLine x.algebra (x.graphsSumIdeal E.labels) (x.agreeing h₀₁) := ⟨η₁, c₁⟩
  let η₂' : rankedDetLine x.algebra (x.graphsSumIdeal E.labels) (x.agreeing h₁₂) := ⟨η₂, c₂⟩
  have e₁ := eq_runFamily hH hu hF hb cc (IsPushedMap.congr ep₀ ep₁ hpc)
  have e₂ := eq_runFamily hH hv hF' hb' ca (IsPushedMap.congr eq₀ eq₁ hpa)
  have e₃ : η₂'.1 = a := Tori.eq_of_isExtensionOf_id
    (fun v => (hπ₀ v).trans (sectionsRestrict_self l l₀ v))
    (fun v => (hπ₁ v).trans (sectionsRestrict_self l l₁ v)) hext
  have e₄ : c = Tori.equalScalar hfull η₁'.1 • η₂'.1 := Tori.eq_smul_of_isComposite_left
    (mem_agreeing_self_iff hH h₀₁) (exists_stage_le_agreeing hH x h₀₁) η₁' hc
  exact (bijective_runFamily hH x E).1 (Subtype.ext ((map_smul (runFamily x E) _ ω).trans
    ((congrArg (Tori.equalScalar hfull η₁'.1 • ·) (e₃.trans e₂)).symm.trans (e₄.symm.trans e₁))))

/-- **Composing with an idle run after a run** multiplies by the scalar of the idle run. -/
private theorem smul_of_right (e₁ : m₁ = E.after) {l₀ : m₀.around L ≤ n₀.around L'}
    {l₁ : m₁.around L ≤ n₁.around L'} {π₀ : x.SectionsOn L m₀ →ₗ[x.algebra] x.SectionsOn L' n₀}
    {π₁ : x.SectionsOn L m₁ →ₗ[x.algebra] x.SectionsOn L' n₁} (hext : IsExtensionOf π₀ π₁ η₁ a)
    (hπ₀ : HaveEqualValues π₀ (x.sectionsRestrict l l₀))
    (hπ₁ : HaveEqualValues π₁ (x.sectionsRestrict l l₁))
    {hfull : Tori.IsFull Γ₁₂} {s : x.algebra} (hs : HasScalar hfull η₂ s) : s • ω = ω := by
  subst eL eL' e₀ e₁ e₂ e₀' e₁' eJ eJ' e₀₁ e₁₂ e₀₂ e' hs
  let η₁' : rankedDetLine x.algebra (x.graphsSumIdeal E.labels) (x.agreeing h₀₁) := ⟨η₁, c₁⟩
  let η₂' : rankedDetLine x.algebra (x.graphsSumIdeal E.labels) (x.agreeing h₁₂) := ⟨η₂, c₂⟩
  have e₁ := eq_runFamily hH hu hF hb cc (IsPushedMap.congr ep₀ ep₁ hpc)
  have e₂ := eq_runFamily hH hv hF' hb' ca (IsPushedMap.congr eq₀ eq₁ hpa)
  have e₃ : η₁'.1 = a := Tori.eq_of_isExtensionOf_id
    (fun v => (hπ₀ v).trans (sectionsRestrict_self l l₀ v))
    (fun v => (hπ₁ v).trans (sectionsRestrict_self l l₁ v)) hext
  have e₄ : c = Tori.equalScalar hfull η₂'.1 • η₁'.1 := Tori.eq_smul_of_isComposite_right
    (mem_agreeing_self_iff hH h₁₂) (exists_stage_le_agreeing hH x h₁₂) η₂' hc
  exact (bijective_runFamily hH x E).1 (Subtype.ext ((map_smul (runFamily x E) _ ω).trans
    ((congrArg (Tori.equalScalar hfull η₂'.1 • ·) (e₃.trans e₂)).symm.trans (e₄.symm.trans e₁))))

end Nodes

section Read

-- compares the instances of a chain that is read with those of the chain by their arguments
set_option backward.isDefEq.lazyProjDelta false

variable {x y y' : ChainPoint.{u, u + 1} X (hopfGroup k H)}
  {h : x.operation.src ⟶ x.operation.tgt} {a : Fin x.operation.src.index.card}
  {hg : ∀ i ∈ heckeInputs x.operation, i = a}
  {hl : ∀ j, Reaches x.operation a j → Reaches (otherOperation x.operation h) a j}

variable (hg hl) in
/-- Nodes that agree off some labels are read as such. -/
theorem agreesOff_stepReading {L : Set (Label x.operation)}
    {n n' : ChainNode (otherOperation x.operation h)} (hn : ChainNode.AgreesOff n n' L) :
    ChainNode.AgreesOff (ρ := x.operation) ((stepReading (h := h) hg hl).node (n.around L))
      ((stepReading (h := h) hg hl).node (n'.around L)) L := fun i hi j hj hj' => by
  by_cases hig : i ∈ heckeInputs x.operation
  · obtain rfl := hg i hig
    exact hn i (fun e => hi (and_congr_left' e)) j (hl j hj) hj'
  · exact absurd (iff_of_false (fun h => hig h.2) fun h => hig h.2) hi

variable (hg hl) in
/-- The pairs of sections that agree are those at the nodes read. -/
theorem agreeing_stepReading {L : Set (Label x.operation)}
    {n n' : ChainNode (otherOperation x.operation h)} (hn : ChainNode.AgreesOff n n' L) :
    (readChain x (stepReading hg hl)).agreeing hn =
      x.agreeing (agreesOff_stepReading hg hl hn) := by
  exact rfl

variable (h hg hl) in
/-- The ideal of the graphs is the same. -/
theorem graphsSumIdeal_stepReading (L : Set (Label x.operation)) :
    (readChain x (stepReading (h := h) hg hl)).graphsSumIdeal L = x.graphsSumIdeal L := by
  exact rfl

/-- Maps read over another operation push the sections before and after a run as the maps do. -/
private theorem haveEqualValues_readMap (u : ChainPoint.Hom x y)
    {f : otherOperation x.operation h ⟶ y.operation}
    (hf : (stepReading (h := h) hg hl).Follows (.self y.operation) f u.operation)
    {D : RootSet (otherOperation x.operation h)} {F : RootSet y.operation}
    (hD : RootSet.IsComap f D F)
    (p₀ : ((stepReading (h := h) hg hl).node (D.before.around D.labels)).around D.labels ≤
      (F.before.around F.labels).lift u.operation)
    (p₁ : ((stepReading (h := h) hg hl).node (D.after.around D.labels)).around D.labels ≤
      (F.after.around F.labels).lift u.operation) :
    HaveEqualValues (σ := u.map.hom.toRingHom) (N₀ := x.SectionsOn D.labels
          ((stepReading (h := h) hg hl).node (D.before.around D.labels)))
        (N₀' := y.SectionsOn F.labels F.before)
        (ChainPoint.pushBefore (A := readChain x (stepReading (h := h) hg hl)) (B := y)
          (readMap u hf) hD)
        (ChainPoint.pushSections u p₀) ∧
      HaveEqualValues (σ := u.map.hom.toRingHom) (N₀ := x.SectionsOn D.labels
          ((stepReading (h := h) hg hl).node (D.after.around D.labels)))
        (N₀' := y.SectionsOn F.labels F.after)
        (ChainPoint.pushAfter (A := readChain x (stepReading (h := h) hg hl)) (B := y)
          (readMap u hf) hD)
        (ChainPoint.pushSections u p₁) :=
  ⟨pushSections_readMap u hf hD.before_le_lift p₀, pushSections_readMap u hf hD.after_le_lift p₁⟩

/-- The restrictions of a chain that is read are those of the chain. -/
private theorem haveEqualValues_sectionsRestrict {L L' : Set (Label x.operation)} (hL : L' ⊆ L)
    {n n' : ChainNode (otherOperation x.operation h)} (hn : n.around L ≤ n'.around L') :
    HaveEqualValues (σ := RingHom.id x.algebra)
      (N₀ := x.SectionsOn L ((stepReading (h := h) hg hl).node (n.around L)))
      (N₀' := x.SectionsOn L' ((stepReading (h := h) hg hl).node (n'.around L')))
      ((readChain x (stepReading (h := h) hg hl)).sectionsRestrict hL hn)
      (x.sectionsRestrict hL ((stepReading (h := h) hg hl).node_mono hn)) :=
  fun _ => rfl

variable {D₁ D₂ D₃ : RootSet (otherOperation x.operation h)} (hD : RootSet.IsSplit D₁ D₂ D₃)
  {E : RootSet x.operation} {F : RootSet y.operation} {F' : RootSet y'.operation}
  {u : ChainPoint.Hom x y} (hu : IsIso u.map) (hF : RootSet.IsComap u.operation E F)
  {v : ChainPoint.Hom x y'} (hv : IsIso v.map) (hF' : RootSet.IsComap v.operation E F')

include hF in
/-- Nodes read as those before and after a run restrict to those of its image. -/
theorem around_le_lift {L : Set (Label x.operation)} (hL : L = E.labels)
    {n n' : ChainNode x.operation} (hn : n = E.before ∧ n' = E.after) :
    n.around L ≤ (F.before.around F.labels).lift u.operation ∧
      n'.around L ≤ (F.after.around F.labels).lift u.operation := by
  obtain ⟨rfl, rfl⟩ := hn
  subst hL
  exact ⟨hF.before_le_lift, hF.after_le_lift⟩

variable {f : otherOperation x.operation h ⟶ y.operation}
  (hf : (stepReading (h := h) hg hl).Follows (.self y.operation) f u.operation)
  {f' : otherOperation x.operation h ⟶ y'.operation}
  (hf' : (stepReading (h := h) hg hl).Follows (.self y'.operation) f' v.operation)
  {ω : x.RunDet E} {b : y.RunDet F} {b' : y'.RunDet F'} (hb : ChainPoint.IsRunPushed u hF ω b)
  (hb' : ChainPoint.IsRunPushed v hF' ω b')
  {ω₁ : (readChain x (stepReading (h := h) hg hl)).RunDet D₁}
  {ω₂ : (readChain x (stepReading (h := h) hg hl)).RunDet D₂}
  {ω₃ : (readChain x (stepReading (h := h) hg hl)).RunDet D₃}
  (hc : (readChain x (stepReading (h := h) hg hl)).IsRunComposite hD ω₁ ω₂ ω₃)
  (hD₃ : RootSet.IsComap f D₃ F) (h₃ : ChainPoint.IsRunPushed
    (A := readChain x (stepReading (h := h) hg hl)) (readMap u hf) hD₃ ω₃ b)

include hH hu hv hb hb' hc h₃

/-- **An idle run inserted before a step**: when its composite with the element of the step is the
element of the step, its scalar fixes this. -/
theorem scalar_smul_of_left (h₁ : IsIdleRun (readChain x (stepReading (h := h) hg hl)) D₁)
    (ha : a ∈ D₂.carrier) (hD₂ : RootSet.IsComap f' D₂ F') (h₂ : ChainPoint.IsRunPushed
      (A := readChain x (stepReading (h := h) hg hl)) (readMap v hf') hD₂ ω₂ b') :
    ∀ s : x.algebra, s = h₁.scalar ω₁ → s • ω = ω := by
  obtain ⟨η₁, η₂, ζ₂, ζ₃, c₁, c₂, c₃, c₄, i₂, i₃, hs, he, hη⟩ := exists_maps_left hH h₁ hD hc
  have ha₃ := hD.subset_right ha
  have hL : D₃.labels = E.labels := labels_eq_of_step hg hl ha₃
  have hL' : D₂.labels = E.labels := labels_eq_of_step hg hl ha
  have n₃ := node_eq_of_step (h := h) (E := E) hg hl ha₃
  have n₂ := node_eq_of_step (h := h) (E := E) hg hl ha
  obtain ⟨p₀, p₁⟩ := around_le_lift hF hL n₃
  obtain ⟨q₀, q₁⟩ := around_le_lift hF' hL' n₂
  have n₁ : (stepReading (h := h) hg hl).node (hD.middle.around D₃.labels) = E.before :=
    node_eq_before hg hl hL fun h => h.elim (fun h => h.1 ha₃) fun h =>
      Set.disjoint_left.1 hD.disjoint h ha
  have h₃' : IsPushedMap (ChainPoint.pushBefore (A := readChain x (stepReading (h := h) hg hl))
      (readMap u hf) hD₃) (ChainPoint.pushAfter (A := readChain x (stepReading (h := h) hg hl))
        (readMap u hf) hD₃) ζ₃ (ChainPoint.RunDet.family b) :=
    i₃ ▸ (isRunPushed_iff_family hH (readMap u hf) hD₃ ω₃ b).1 h₃
  have h₂' : IsPushedMap (ChainPoint.pushBefore (A := readChain x (stepReading (h := h) hg hl))
      (readMap v hf') hD₂) (ChainPoint.pushAfter (A := readChain x (stepReading (h := h) hg hl))
        (readMap v hf') hD₂) ζ₂ (ChainPoint.RunDet.family b') :=
    i₂ ▸ (isRunPushed_iff_family hH (readMap v hf') hD₂ ω₂ b').1 h₂
  rintro _ rfl
  exact smul_of_left (m₁ := (stepReading (h := h) hg hl).node (hD.middle.around D₃.labels)) hH hu hv
    hF hF' hb hb' hL hL' n₃.1 n₃.2 n₂.1 n₂.2 hD.labels_right
    (graphsSumIdeal_stepReading h hg hl D₃.labels)
    (graphsSumIdeal_stepReading h hg hl D₂.labels)
    (agreeing_stepReading (h := h) hg hl hD.agreesOff_before_middle)
    (agreeing_stepReading (h := h) hg hl hD.agreesOff_middle_after)
    (agreeing_stepReading (h := h) hg hl D₃.agreesOff_before_after)
    (agreeing_stepReading (h := h) hg hl D₂.agreesOff_before_after)
    (η₁ := η₁) (η₂ := η₂) (a := ζ₂) (c := ζ₃) c₁ c₂ c₃ c₄ hη h₃'
    (haveEqualValues_readMap u hf hD₃ p₀ p₁).1 (haveEqualValues_readMap u hf hD₃ p₀ p₁).2 h₂'
    (haveEqualValues_readMap v hf' hD₂ q₀ q₁).1 (haveEqualValues_readMap v hf' hD₂ q₀ q₁).2
    n₁
    (l₀ := (stepReading (h := h) hg hl).node_mono hD.middle_le_right)
    (l₁ := (stepReading (h := h) hg hl).node_mono hD.after_le_right) he
    (haveEqualValues_sectionsRestrict hD.labels_right hD.middle_le_right)
    (haveEqualValues_sectionsRestrict hD.labels_right hD.after_le_right) hs

/-- **An idle run inserted after a step**: when its composite with the element of the step is the
element of the step, its scalar fixes this. -/
theorem scalar_smul_of_right (h₂ : IsIdleRun (readChain x (stepReading (h := h) hg hl)) D₂)
    (ha : a ∈ D₁.carrier) (hD₁ : RootSet.IsComap f' D₁ F') (h₁ : ChainPoint.IsRunPushed
      (A := readChain x (stepReading (h := h) hg hl)) (readMap v hf') hD₁ ω₁ b') :
    ∀ s : x.algebra, s = h₂.scalar ω₂ → s • ω = ω := by
  obtain ⟨η₁, η₂, ζ₁, ζ₃, c₁, c₂, c₃, c₄, i₁, i₃, hs, he, hη⟩ := exists_maps_right hH h₂ hD hc
  have ha₃ := hD.subset_left ha
  have hL : D₃.labels = E.labels := labels_eq_of_step hg hl ha₃
  have hL' : D₁.labels = E.labels := labels_eq_of_step hg hl ha
  have n₃ := node_eq_of_step (h := h) (E := E) hg hl ha₃
  have n₂ := node_eq_of_step (h := h) (E := E) hg hl ha
  obtain ⟨p₀, p₁⟩ := around_le_lift hF hL n₃
  obtain ⟨q₀, q₁⟩ := around_le_lift hF' hL' n₂
  have n₁ : (stepReading (h := h) hg hl).node (hD.middle.around D₃.labels) = E.after :=
    node_eq_after hg hl hL (Or.inr ha)
  have h₃' : IsPushedMap (ChainPoint.pushBefore (A := readChain x (stepReading (h := h) hg hl))
      (readMap u hf) hD₃) (ChainPoint.pushAfter (A := readChain x (stepReading (h := h) hg hl))
        (readMap u hf) hD₃) ζ₃ (ChainPoint.RunDet.family b) :=
    i₃ ▸ (isRunPushed_iff_family hH (readMap u hf) hD₃ ω₃ b).1 h₃
  have h₁' : IsPushedMap (ChainPoint.pushBefore (A := readChain x (stepReading (h := h) hg hl))
      (readMap v hf') hD₁) (ChainPoint.pushAfter (A := readChain x (stepReading (h := h) hg hl))
        (readMap v hf') hD₁) ζ₁ (ChainPoint.RunDet.family b') :=
    i₁ ▸ (isRunPushed_iff_family hH (readMap v hf') hD₁ ω₁ b').1 h₁
  rintro _ rfl
  exact smul_of_right (m₁ := (stepReading (h := h) hg hl).node (hD.middle.around D₃.labels)) hH hu
    hv hF hF' hb hb' hL hL' n₃.1 n₃.2 n₂.1 n₂.2 hD.labels_left
    (graphsSumIdeal_stepReading h hg hl D₃.labels)
    (graphsSumIdeal_stepReading h hg hl D₁.labels)
    (agreeing_stepReading (h := h) hg hl hD.agreesOff_before_middle)
    (agreeing_stepReading (h := h) hg hl hD.agreesOff_middle_after)
    (agreeing_stepReading (h := h) hg hl D₃.agreesOff_before_after)
    (agreeing_stepReading (h := h) hg hl D₁.agreesOff_before_after)
    (η₁ := η₁) (η₂ := η₂) (a := ζ₁) (c := ζ₃) c₁ c₂ c₃ c₄ hη h₃'
    (haveEqualValues_readMap u hf hD₃ p₀ p₁).1 (haveEqualValues_readMap u hf hD₃ p₀ p₁).2 h₁'
    (haveEqualValues_readMap v hf' hD₁ q₀ q₁).1 (haveEqualValues_readMap v hf' hD₁ q₀ q₁).2 n₁
    (l₀ := (stepReading (h := h) hg hl).node_mono hD.before_le_left)
    (l₁ := (stepReading (h := h) hg hl).node_mono hD.middle_le_left) he
    (haveEqualValues_sectionsRestrict hD.labels_left hD.before_le_left)
    (haveEqualValues_sectionsRestrict hD.labels_left hD.middle_le_left) hs

end Read

end SatakeTheory

end
