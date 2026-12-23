import Canon.Lemmas.LanglandsSpectral.HK.RootLines.LocalChainFibration
import Canon.Lemmas.SatakeTheory.Factorisation.ChainExists
import Canon.Lemmas.SatakeTheory.Factorisation.FibreTransport
import Canon.Lemmas.SatakeTheory.Factorisation.RootedExists

/-!
# Factorisation of chains with roots on disjoint loci

Over an operation with Hecke output in which no Hecke input precedes another, the chains with
roots over an algebra are, by passing to parts that single out the inputs, the families of chains
with roots over the parts whose points are those of one tuple, disjoint for different clusters.
This is an equivalence of groupoids and it commutes up to isomorphism with changes of algebras.

The relative determinants of runs are assumed invertible, with images along morphisms, and with
composites that are bijective, compatible with images, associative and symmetric.

## Main results

* `SatakeTheory.Factorisation.isEquivalence_partsFunctor`
* `SatakeTheory.Factorisation.partsFunctorMapIso`
* `SatakeTheory.Factorisation.hasLifts_toBase`, `hasFactors_toBase`: what the functor needs.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation
open CategoryTheory.Functor (Fiber)
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.Factorisation

section Base

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- A lift of a part that singles out an input over an isomorphism of algebras is one. -/
theorem isInputPart_of_isHomLift {A B : RootedChainPoint.{u, u + 1} k H X} (m : A ⟶ B)
    {t : OperationWithAlgebra k} (w : (RootedChainPoint.toBase k H X).obj A ⟶ t)
    [(RootedChainPoint.toBase k H X).IsHomLift w m]
    {a : Fin A.chain.operation.src.index.card} (h : IsInputPart w.1 a) :
    IsInputPart (RootedChainPoint.Hom.chain m).operation a := by
  obtain rfl := IsHomLift.codomain_eq (RootedChainPoint.toBase k H X) w m
  obtain rfl := IsHomLift.eq_of_isHomLift (RootedChainPoint.toBase k H X) w m
  exact h

/-- A lift of a map that is an isomorphism on algebras is one on algebras. -/
theorem isIso_map_of_isHomLift {A B : RootedChainPoint.{u, u + 1} k H X} (m : A ⟶ B)
    {t : OperationWithAlgebra k} (w : (RootedChainPoint.toBase k H X).obj A ⟶ t)
    [(RootedChainPoint.toBase k H X).IsHomLift w m] [IsIso w.2] :
    IsIso (RootedChainPoint.Hom.chain m).map := by
  obtain rfl := IsHomLift.codomain_eq (RootedChainPoint.toBase k H X) w m
  obtain rfl := IsHomLift.eq_of_isHomLift (RootedChainPoint.toBase k H X) w m
  assumption

/-- The tuples on the parts are those of one disjoint tuple on the whole. -/
def HasPointsOfTuple {ρ : FactorisationOperation.{u + 1}} (R : CommAlgCat.{u} k)
    {P : heckeInputs ρ → FactorisationOperation.{u + 1}} (f : ∀ a, ρ ⟶ P a)
    (Y : ∀ a, Fiber (RootedChainPoint.toBase k H X) (P a, R)) : Prop :=
  ∃ x : Label ρ → (testScheme R ⟶ X), IsClusterDisjoint X (colour ρ) x ∧
    ∀ a i, (Y a).1.chain.points i = testHom (eqToHom (congrArg Prod.snd (Y a).2).symm) ≫
      x (labelMap (f a ≫ eqToHom (congrArg Prod.fst (Y a).2).symm) i)

variable {ρ : FactorisationOperation.{u + 1}} {P : heckeInputs ρ → FactorisationOperation.{u + 1}}
  (f : ∀ a, ρ ⟶ P a) (hf : ∀ a, IsInputPart (f a) a.1) (R : CommAlgCat.{u} k)

/-- The map of the base to a part over the same algebra. -/
abbrev partMap (a : heckeInputs ρ) : ((ρ, R) : OperationWithAlgebra k) ⟶ (P a, R) :=
  (f a, 𝟙 R)

variable
  (hlift : HasLifts (RootedChainPoint.toBase.{u} k H X))
  (hfac : HasFactors (RootedChainPoint.toBase.{u} k H X))

/-- A chain with roots is sent to one over the part with the points of the whole. -/
theorem hasPointsOfTuple_toProduct (A : Fiber (RootedChainPoint.toBase k H X) (ρ, R)) :
    HasPointsOfTuple R f ((toProduct hlift hfac (partMap f R)).obj A) := by
  obtain ⟨A, hA⟩ := A
  obtain ⟨rfl, rfl⟩ : A.chain.operation = ρ ∧ A.chain.algebra = R :=
    ⟨congrArg Prod.fst hA, congrArg Prod.snd hA⟩
  refine ⟨A.chain.points, A.chain.disjoint, fun a i => ?_⟩
  have := isHomLift_transportMap hlift (partMap f A.chain.algebra a) ⟨A, hA⟩
  have e := IsHomLift.fac' (RootedChainPoint.toBase k H X) (partMap f A.chain.algebra a)
    (transportMap hlift (partMap f A.chain.algebra a) ⟨A, hA⟩)
  have e₁ : (RootedChainPoint.Hom.chain
      (transportMap hlift (partMap f A.chain.algebra a) ⟨A, hA⟩)).operation = f a ≫ eqToHom
        (congrArg Prod.fst (transportObj hlift (partMap f A.chain.algebra a) ⟨A, hA⟩).2).symm :=
    (congrArg Prod.fst e).trans (by simp [prod_comp])
  have e₂ : (RootedChainPoint.Hom.chain
      (transportMap hlift (partMap f A.chain.algebra a) ⟨A, hA⟩)).map = eqToHom
        (congrArg Prod.snd (transportObj hlift (partMap f A.chain.algebra a) ⟨A, hA⟩).2).symm :=
    (congrArg Prod.snd e).trans (by simp [prod_comp])
  have key := ChainPoint.Hom.points_eq (RootedChainPoint.Hom.chain
    (transportMap hlift (partMap f A.chain.algebra a) ⟨A, hA⟩)) i
  rw [e₁, e₂] at key
  exact key

/-- The chains with roots over an operation and an algebra and the families over the parts. -/
abbrev partsFunctor : Fiber (RootedChainPoint.toBase k H X) (ρ, R) ⥤
    ObjectProperty.FullSubcategory (HasPointsOfTuple (k := k) (H := H) (X := X) R f) :=
  ObjectProperty.lift _ (toProduct hlift hfac (partMap f R))
    (hasPointsOfTuple_toProduct f R hlift hfac)

include hf in
/-- The morphisms to the parts single out the inputs over isomorphisms of algebras. -/
theorem isInputPart_transportMap (A : Fiber (RootedChainPoint.toBase k H X) (ρ, R))
    (a : heckeInputs ρ)
    (e : A.1.chain.operation = ρ) :
    IsInputPart (RootedChainPoint.Hom.chain (transportMap hlift (partMap f R a) A)).operation
      (e.symm ▸ a.1) := by
  obtain ⟨A, hA⟩ := A
  obtain ⟨rfl, rfl⟩ : A.chain.operation = ρ ∧ A.chain.algebra = R :=
    ⟨congrArg Prod.fst hA, congrArg Prod.snd hA⟩
  have := isHomLift_transportMap hlift (partMap f A.chain.algebra a) ⟨A, hA⟩
  exact isInputPart_of_isHomLift (transportMap hlift (partMap f A.chain.algebra a) ⟨A, hA⟩)
    (partMap f A.chain.algebra a) (hf a)

/-- The morphisms to the parts are isomorphisms on algebras. -/
theorem isIso_transportMap (A : Fiber (RootedChainPoint.toBase k H X) (ρ, R)) (a : heckeInputs ρ) :
    IsIso (RootedChainPoint.Hom.chain (transportMap hlift (partMap f R a) A)).map := by
  obtain ⟨A, hA⟩ := A
  obtain ⟨rfl, rfl⟩ : A.chain.operation = ρ ∧ A.chain.algebra = R :=
    ⟨congrArg Prod.fst hA, congrArg Prod.snd hA⟩
  have := isHomLift_transportMap hlift (partMap f A.chain.algebra a) ⟨A, hA⟩
  have : IsIso (partMap f A.chain.algebra a).2 := inferInstanceAs (IsIso (𝟙 A.chain.algebra))
  exact isIso_map_of_isHomLift (transportMap hlift (partMap f A.chain.algebra a) ⟨A, hA⟩)
    (partMap f A.chain.algebra a)

/-- The changes of algebras commute with passing to the parts. -/
def partsFunctorMapIso {R' : CommAlgCat.{u} k} (φ : R ⟶ R') (a : heckeInputs ρ) :
    transport hlift (partMap f R a) hfac ⋙
        transport hlift ((𝟙 (P a), φ) : ((P a, R) : OperationWithAlgebra k) ⟶ (P a, R')) hfac ≅
      transport hlift (((𝟙 ρ, φ) : ((ρ, R) : OperationWithAlgebra k) ⟶ (ρ, R'))) hfac ⋙
        transport hlift (partMap f R' a) hfac :=
  (transportCompIso hlift (partMap f R a) hfac _).symm ≪≫
    eqToIso (congrArg (fun w => transport hlift w hfac) (Prod.ext (by simp) (by simp))) ≪≫
      transportCompIso hlift _ hfac (partMap f R' a)

omit [IsProper X.hom] in
/-- A map of tuples over an isomorphism of algebras can be cancelled. -/
theorem points_cancel {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') [IsIso φ]
    {x y : testScheme R ⟶ X} (h : testHom φ ≫ x = testHom φ ≫ y) : x = y := by
  rw [← LanglandsSpectral.testHom_inv_comp φ x, ← LanglandsSpectral.testHom_inv_comp φ y, h]

end Base

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {ρ : FactorisationOperation.{u + 1}} (hρ : ∀ a b, ¬ Precedes ρ a b)
  (hk : (colour ρ).isHecke = true) {P : heckeInputs ρ → FactorisationOperation.{u + 1}}
  (f : ∀ a, ρ ⟶ P a) (hf : ∀ a, IsInputPart (f a) a.1) (R : CommAlgCat.{u} k)
  (hlift : HasLifts (RootedChainPoint.toBase.{u} k H X))
  (hfac : HasFactors (RootedChainPoint.toBase.{u} k H X))

include hρ hf in
/-- The functor to the parts is faithful. -/
theorem faithful_partsFunctor : (partsFunctor f R hlift hfac).Faithful := by
  have : (toProduct hlift hfac (partMap f R)).Faithful := by
    refine faithful_toProduct hlift hfac (partMap f R) fun {A B} g g' h => ?_
    have hg := g.2
    have hg' := g'.2
    have hI := fun a => isInputPart_transportMap f hf R hlift B a (congrArg Prod.fst B.2)
    have := isIso_transportMap f R hlift B
    obtain ⟨B, hB⟩ := B
    obtain ⟨rfl, rfl⟩ : B.chain.operation = ρ ∧ B.chain.algebra = R :=
      ⟨congrArg Prod.fst hB, congrArg Prod.snd hB⟩
    have e := (IsHomLift.fac' (RootedChainPoint.toBase k H X)
        (𝟙 ((B.chain.operation, B.chain.algebra) : OperationWithAlgebra k)) g.1).trans
      (IsHomLift.fac' (RootedChainPoint.toBase k H X)
        (𝟙 ((B.chain.operation, B.chain.algebra) : OperationWithAlgebra k)) g'.1).symm
    exact Fiber.hom_ext (rootedHom_ext hρ
      (fun a => transportMap hlift (partMap f B.chain.algebra a) ⟨B, hB⟩) hI
      (congrArg Prod.fst e) (congrArg Prod.snd e) h)
  infer_instance

variable
  (hinv : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet P.operation),
    Module.Invertible P.algebra (P.RunDet D))
  (hpush : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D : RootSet P.operation} {E : RootSet Q.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
      Submodule.span Q.algebra (Set.range p) = ⊤ ∧
        ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
  (hmul : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
      Function.Bijective c ∧ ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
  (hcomp : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
    ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
      ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
        Q.IsRunComposite h' b₁ b₂ b₃)

include hρ hk hf hinv hpush hmul hcomp in
/-- The functor to the parts is full. -/
theorem full_partsFunctor : (partsFunctor f R hlift hfac).Full := by
  have : (toProduct hlift hfac (partMap f R)).Full := by
    refine full_toProduct hlift hfac (partMap f R) fun {A B} g hg => ?_
    obtain ⟨A, hA⟩ := A
    obtain ⟨B, hB⟩ := B
    obtain ⟨rfl, rfl⟩ : B.chain.operation = ρ ∧ B.chain.algebra = R :=
      ⟨congrArg Prod.fst hB, congrArg Prod.snd hB⟩
    let m := fun a => transportMap hlift (partMap f B.chain.algebra a) ⟨B, hB⟩
    have hI : ∀ a, IsInputPart (RootedChainPoint.Hom.chain (m a)).operation a.1 := fun a =>
      isInputPart_transportMap f hf B.chain.algebra hlift ⟨B, hB⟩ a rfl
    have hiso : ∀ a, IsIso (RootedChainPoint.Hom.chain (m a)).map := fun a =>
      isIso_transportMap f B.chain.algebra hlift ⟨B, hB⟩ a
    have hA' : (RootedChainPoint.toBase k H X).obj A = (RootedChainPoint.toBase k H X).obj B :=
      hA.trans hB.symm
    have e : ∀ a, (RootedChainPoint.toBase k H X).map (g a) =
        eqToHom hA' ≫ (RootedChainPoint.toBase k H X).map (m a) := fun a => by
      have := hg a
      have := isHomLift_transportMap hlift (partMap f B.chain.algebra a) ⟨B, hB⟩
      rw [IsHomLift.fac' (RootedChainPoint.toBase k H X) (partMap f B.chain.algebra a) (g a),
        IsHomLift.fac' (RootedChainPoint.toBase k H X) (partMap f B.chain.algebra a) (m a),
        eqToHom_trans_assoc]
    have hp : ∀ i, B.chain.points i = testHom (eqToHom hA').2 ≫
        A.chain.points (labelMap (eqToHom hA').1 i) := fun i => by
      obtain ⟨a, l, rfl⟩ := exists_mem_range hI hk i
      refine points_cancel (RootedChainPoint.Hom.chain (m a)).map ?_
      refine ((RootedChainPoint.Hom.chain (m a)).points_eq l).symm.trans ?_
      refine ((RootedChainPoint.Hom.chain (g a)).points_eq l).trans ?_
      rw [show (RootedChainPoint.Hom.chain (g a)).map =
          (eqToHom hA').2 ≫ (RootedChainPoint.Hom.chain (m a)).map from congrArg Prod.snd (e a),
        show (RootedChainPoint.Hom.chain (g a)).operation =
          (eqToHom hA').1 ≫ (RootedChainPoint.Hom.chain (m a)).operation from
            congrArg Prod.fst (e a),
        PuncturedDiscData.testHom_comp, Category.assoc, labelMap_comp]
    obtain ⟨h, ⟨ho, hm, hh⟩, -⟩ := existsUnique_rootedHom hρ m hI hinv hpush
      (fun Q _ _ _ e => (hmul Q e).imp fun _ e => e.2) hcomp (eqToHom hA').1 (eqToHom hA').2 hp g
      (fun a => congrArg Prod.fst (e a)) (fun a => congrArg Prod.snd (e a))
    have he : (RootedChainPoint.toBase k H X).map h = eqToHom hA' := Prod.ext ho hm
    exact ⟨⟨h, IsHomLift.of_commsq _ _ _ hA hB (by rw [he, eqToHom_trans, Category.comp_id])⟩, hh⟩
  infer_instance

include hinv hpush hmul hcomp in
omit [IsAlgClosed k] in
/-- Maps out of the operation and algebra of a chain with roots lift. -/
theorem hasLifts_toBase : HasLifts (RootedChainPoint.toBase k H X) := fun A _ w =>
  LanglandsSpectral.rootedChainPoint_exists_lift hinv hpush
    (fun Q _ _ _ e => (hmul Q e).imp fun _ e => e.2) hcomp A w

include hpush in
omit [IsAlgClosed k] in
/-- Every morphism of chains with roots is cocartesian. -/
theorem hasFactors_toBase : HasFactors (RootedChainPoint.toBase k H X) := fun {_ _} m _ g w e =>
  LanglandsSpectral.rootedChainPoint_existsUnique_factor_toBase hpush m g w e

variable
  (hassoc : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H))
    {D₁ D₂ D₃ D₁₂ D₂₃ D : RootSet P.operation} (h₁₂ : RootSet.IsSplit D₁ D₂ D₁₂)
    (h : RootSet.IsSplit D₁₂ D₃ D) (h₂₃ : RootSet.IsSplit D₂ D₃ D₂₃)
    (h' : RootSet.IsSplit D₁ D₂₃ D) {a₁ a₂ a₃ a₁₂ a₂₃ a},
    P.IsRunComposite h₁₂ a₁ a₂ a₁₂ → P.IsRunComposite h a₁₂ a₃ a →
      P.IsRunComposite h₂₃ a₂ a₃ a₂₃ → P.IsRunComposite h' a₁ a₂₃ a)
  (hswap : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) (h' : RootSet.IsSplit D₂ D₁ D₃) {a₁ a₂ a₃},
    P.IsRunComposite h a₁ a₂ a₃ → P.IsRunComposite h' a₂ a₁ a₃)

include hρ hf hinv hpush hmul hassoc hswap in
/-- Every family over the parts with the points of one tuple comes from the whole. -/
theorem essSurj_partsFunctor [Flat (hopfGroup k H).hom]
    [LocallyOfFinitePresentation (hopfGroup k H).hom] :
    (partsFunctor f R hlift hfac).EssSurj := by
  refine ⟨fun ⟨Y, x, hx, hY⟩ => ?_⟩
  let o := fun a => f a ≫ eqToHom (congrArg Prod.fst (Y a).2).symm
  let φ := fun a => eqToHom (congrArg Prod.snd (Y a).2).symm
  have ho : ∀ a, IsInputPart (o a) a.1 := fun a => by
    have key : ∀ {σ} (e : P a = σ), IsInputPart (f a ≫ eqToHom e) a.1 := by
      rintro _ rfl
      rw [eqToHom_refl, Category.comp_id]
      exact hf a
    exact key _
  obtain ⟨T, r, hr, ht, π, hπ⟩ := exists_chain_of_parts hρ hx o ho φ hY
  have : ∀ a, IsIso (ChainPoint.Hom.map (π a)) := fun a => by
    rw [(hπ a).2]
    infer_instance
  obtain ⟨B, e, π', hπ'⟩ := exists_rootedPoint_of_parts hinv hpush hmul hassoc hswap
    (LanglandsSpectral.ChainPoint.ofRestrictions x hx T r hr ht) hρ (A' := fun a => (Y a).1) π
    fun a => (hπ a).1.symm ▸ ho a
  obtain ⟨c, root, inv', sq, sqb, mul, mulb, sqm, mm, ms⟩ := B
  dsimp only at e
  subst e
  have hm : ∀ a, (RootedChainPoint.toBase k H X).IsHomLift (partMap f R a) (π' a) := fun a => by
    refine IsHomLift.of_commsq _ _ _ rfl (Y a).2 ?_
    have he := (hπ' a).trans (Category.id_comp _)
    have e₁ : ((RootedChainPoint.toBase k H X).map (π' a)).1 = o a :=
      (congrArg ChainPoint.Hom.operation he).trans (hπ a).1
    have e₂ : ((RootedChainPoint.toBase k H X).map (π' a)).2 = φ a :=
      (congrArg ChainPoint.Hom.map he).trans (hπ a).2
    refine Prod.ext ?_ ?_
    · simp [prod_comp, e₁, o]
    · simp [prod_comp, e₂, φ]
      rfl
  obtain ⟨A, ⟨i⟩⟩ := mem_essImage_toProduct hlift hfac (partMap f R) (A := ⟨_, rfl⟩) π' hm
  exact ⟨A, ⟨(ObjectProperty.fullyFaithfulι _).preimageIso i⟩⟩

include hρ hk hf hinv hpush hmul hcomp hassoc hswap in
/-- **Chains with roots on disjoint loci factorise.** -/
theorem isEquivalence_partsFunctor [Flat (hopfGroup k H).hom]
    [LocallyOfFinitePresentation (hopfGroup k H).hom] :
    (partsFunctor f R hlift hfac).IsEquivalence where
  faithful := faithful_partsFunctor hρ f hf R hlift hfac
  full := full_partsFunctor hρ hk f hf R hlift hfac hinv hpush hmul hcomp
  essSurj := essSurj_partsFunctor hρ f hf R hlift hfac hinv hpush hmul hassoc hswap

end SatakeTheory.Factorisation
