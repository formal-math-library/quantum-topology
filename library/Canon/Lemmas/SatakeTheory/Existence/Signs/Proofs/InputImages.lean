import Canon.Lemmas.SatakeTheory.Existence.Proofs.ColourTwist
import Canon.Lemmas.SatakeTheory.Existence.Signs.InputRoots

/-!
# The chains over the inputs of an operation

A chain with roots over an operation has an image over each of its inputs, in which this input alone
has a root.  The change of signs at an input changes the sign of the root over it and nothing over
the other inputs.

## Main definitions and results

* `SatakeTheory.inputImage`, `SatakeTheory.toInputImage`: the chains over an input.
* `SatakeTheory.areInputParts_toInputImage`: they have one root each.
* `SatakeTheory.isNegation_inputImage`, `SatakeTheory.inputImage_map_inputCentre`: signs.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation (heckeInputs)
open SatakeTheory.LocalHecke (localFibre localTransport colourIdentity toInputIdentity inputCentre)

namespace SatakeTheory

/-- The map to a chosen image keeps the algebra. -/
theorem isIso_map_transportHom {k : Type u} [CommRing k] {B : Type (u + 1)} [Category* B]
    {C : Type (u + 1)} [Category.{u} C] (p : C ⥤ B × CommAlgCat.{u} k)
    (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
      ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ) {ρ σ : B} (f : ρ ⟶ σ)
    (a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ) :
    IsIso (p.map (transportHom p hlift f a)).2 := by
  rw [map_transportHom]
  exact inferInstanceAs (IsIso (eqToHom (transportObj_snd p hlift f a)))

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ : FactorisationOperation.{u + 1}}

/-- The part of an operation at one of its inputs. -/
@[reducible] def toInputPart (a : heckeInputs ρ) : ρ ⟶ colourIdentity ρ.src a.1 :=
  toInputIdentity (f := ρ.hom) (s := ρ.root) a.2.2

/-- The chains over an input. -/
def inputImage (a : heckeInputs ρ) :
    (localFibre hL ρ).obj ⥤ RootedChainPoint.{u, u + 1} k H X :=
  (localTransport hL (toInputPart a)).toFunctor ⋙ Functor.Fiber.fiberInclusion

/-- The map to the chain over an input. -/
def toInputImage (a : heckeInputs ρ) : Functor.Fiber.fiberInclusion ⟶ inputImage hL a :=
  transportTransformation (RootedChainPoint.toBase k H X)
    (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
    (toInputPart a)

/-- The run over a run of an input is that of the input. -/
theorem eq_of_mem_comap_toInputIdentity {b : Fin ρ.src.index.card}
    (hb : ρ.hom.index b = some ρ.root) {σ τ : FactorisationOperation.{u + 1}}
    (hσ : σ = ρ) (hτ : τ = colourIdentity ρ.src b) {f : σ ⟶ τ}
    (hf : f = eqToHom hσ ≫ toInputIdentity (f := ρ.hom) (s := ρ.root) hb ≫ eqToHom hτ.symm)
    (E : RootSet τ) {x : Fin σ.src.index.card} (hx : x ∈ (RootSet.comap f E).carrier) :
    x.val = b.val := by
  subst hσ hτ
  obtain rfl : f = toInputIdentity hb :=
    hf.trans ((Category.id_comp _).trans (Category.comp_id _))
  obtain ⟨-, x', hx', h, -⟩ := hx
  have h₁ : x = x' := Option.some_injective _ h
  have h₂ : x' = b := Option.some_injective _ (E.subset_heckeInputs hx').2
  rw [h₁, h₂]

/-- **The change of the sign at an input changes nothing over the others.** -/
theorem localTransport_map_inputCentre_eq_id {a b : Fin ρ.src.index.card}
    (ha : (ρ.src.colour a).isHecke = true) (hb : ρ.hom.index b = some ρ.root) (hab : a ≠ b)
    (y : (localFibre hL ρ).obj) : (localTransport hL (toInputIdentity (f := ρ.hom) (s := ρ.root)
      hb)).map ((inputCentre hL ha).1.app y) = 𝟙 _ := by
  have hab : a.val ≠ b.val := fun e => hab (Fin.ext e)
  have hop := ((localTransport hL (toInputIdentity (f := ρ.hom) (s := ρ.root) hb)).obj y).2
  refine Functor.Fiber.hom_ext (transport_map_fibreEnd
    (hfac := existsUnique_factor_of_leftFibrations hL) _ y _ (toBase_map_markNeg y.1 a) _
      ((RootedChainPoint.toBase k H X).map_id _) ?_)
  refine Eq.trans ?_ (markNeg_naturality (transportHom (RootedChainPoint.toBase k H X)
    (exists_isHomLift_of_leftFibrations hL) (toInputIdentity (f := ρ.hom) (s := ρ.root) hb) y)
      (m' := a) fun D => iff_of_false ?_ (not_hasMark_of_hom_eq_id hop hab D)).symm
  · exact congrArg (_ ≫ ·) (markNeg_eq_id (not_hasMark_of_hom_eq_id hop hab)).symm
  · rintro ⟨x, hx, hxa⟩
    exact hab (hxa.symm.trans (eq_of_mem_comap_toInputIdentity hb y.2 hop (congrArg Prod.fst
      (map_transportHom (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL) _
        y)) D hx))

/-- Inputs of equal operations. -/
theorem exists_heckeInput {σ : FactorisationOperation.{u + 1}} (hσ : σ = ρ)
    {x : Fin σ.src.index.card} (hx : x ∈ heckeInputs σ) :
    ∃ a : heckeInputs ρ, a.1.val = x.val := by
  subst hσ
  exact ⟨⟨x, hx⟩, rfl⟩

/-- The operation of the chain over an input. -/
theorem operation_inputImage (a : heckeInputs ρ) (y : (localFibre hL ρ).obj) :
    ((inputImage hL a).obj y).chain.operation = colourIdentity ρ.src a.1 :=
  ((localTransport hL (toInputPart a)).obj y).2

/-- It has one run. -/
theorem subsingleton_rootSet_inputImage (a : heckeInputs ρ) (y : (localFibre hL ρ).obj) :
    Subsingleton (RootSet ((inputImage hL a).obj y).chain.operation) :=
  operation_inputImage hL a y ▸ subsingleton_rootSet_of_hom_eq_id _ _

/-- **The chains over the inputs** have one root each. -/
theorem areInputParts_toInputImage (y : (localFibre hL ρ).obj) :
    AreInputParts (fun a => (toInputImage hL a).app y) fun a : heckeInputs ρ => a.1.val where
  isIso a := isIso_map_transportHom (RootedChainPoint.toBase k H X)
      (exists_isHomLift_of_leftFibrations hL) (toInputPart a) y
  injective a b h := Subtype.ext (Fin.ext h)
  eq_of_mem a E x hx := eq_of_mem_comap_toInputIdentity a.2.2 y.2 (operation_inputImage hL a y)
    (congrArg Prod.fst (map_transportHom (RootedChainPoint.toBase k H X)
      (exists_isHomLift_of_leftFibrations hL) (toInputPart a) y)) E hx
  exists_run {x} hx := by
    obtain ⟨a, ha⟩ := exists_heckeInput y.2 hx
    refine ⟨a, ha, ?_⟩
    rw [operation_inputImage hL a y]
    exact nonempty_rootSet_of_hom_eq_id _ _ a.2.1

/-- The change of the sign at an input is that of the root over it. -/
theorem isNegation_inputImage (a : heckeInputs ρ) (y : (localFibre hL ρ).obj) :
    RootedChainPoint.IsNegation ((inputImage hL a).map ((inputCentre hL a.2.1).1.app y)) := by
  have h : (inputImage hL a).map ((inputCentre hL a.2.1).1.app y) =
      markNeg ((inputImage hL a).obj y) a.1 := congrArg Subtype.val
    (LocalHecke.localTransport_map_inputCentre hL a.2.1 (toInputPart a) a.2.1 rfl y)
  have hop := operation_inputImage hL a y
  have := subsingleton_rootSet_inputImage hL a y
  rw [h]
  exact isNegation_markNeg (hop ▸ nonempty_rootSet_of_hom_eq_id _ _ a.2.1)
    (hasMark_of_hom_eq_id hop)

/-- It changes nothing over the other inputs. -/
theorem inputImage_map_inputCentre {a b : heckeInputs ρ} (h : a ≠ b) (y : (localFibre hL ρ).obj) :
    (inputImage hL b).map ((inputCentre hL a.2.1).1.app y) = 𝟙 _ :=
  congrArg Subtype.val (localTransport_map_inputCentre_eq_id hL a.2.1 b.2.2
    (fun e => h (Subtype.ext e)) y)

/-- The algebras of the chains over an input. -/
def inputAlgebra (a : heckeInputs ρ) : (localFibre hL ρ).p ≅
    inputImage hL a ⋙ RootedChainPoint.toChain k H X ⋙ ChainPoint.toAlgebra :=
  eqToIso (localTransport hL (toInputPart a)).w.symm

end SatakeTheory

end
