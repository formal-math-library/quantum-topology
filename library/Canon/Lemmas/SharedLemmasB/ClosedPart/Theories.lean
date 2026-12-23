/-
The closed part of an open-closed topological quantum field theory.
-/
import Canon.Bordism.OpenClosed.InducedMaps
import Canon.Bordism.TwoDim.CircleAlgebra
import Canon.Lemmas.SharedLemmasB.ClosedPart.Generators
import Canon.Lemmas.OpenClosedTFT.ForgetEquivalence

/-!
# The closed part of an open-closed theory

An open-closed theory takes values on the closed one-manifolds and on the bordisms between them,
which is a two-dimensional theory in the closed sense.  Its states on the circle are the closed
states of the open-closed theory, with the same product, unit and counit.

## Main definitions

* `SharedLemmasB.ClosedPart.closedPart Z`: the closed part.

## Main results

* `SharedLemmasB.ClosedPart.exists_closedPart`: the two sets of structure maps agree.
-/

open BordismB CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe v u

noncomputable section

namespace SharedLemmasB.ClosedPart

section Comparison

variable {C D V : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  [Category* V] [MonoidalCategory V] {E : C ⥤ D} {F : C ⥤ V} {G : D ⥤ V}

/-- A retraction of the comparison with the unit is the comparison read backwards. -/
theorem η_eq_of_comp (F : C ⥤ V) [F.Monoidal] {g : F.obj (𝟙_ C) ⟶ 𝟙_ V} (h : ε F ≫ g = 𝟙 _) :
    η F = g := by
  rw [← cancel_epi (ε F), Functor.Monoidal.ε_η, h]

/-- A monoidal transformation and a morphism of products carry products to products. -/
theorem comparison_mul [E.LaxMonoidal] [F.LaxMonoidal] [G.LaxMonoidal] (θ : F ⟶ E ⋙ G)
    [NatTrans.IsMonoidal θ] {A : C} {p : A ⊗ A ⟶ A} {B : D} {i : E.obj A ⟶ B} {q : B ⊗ B ⟶ B}
    (h : μ E A A ≫ E.map p ≫ i = (i ⊗ₘ i) ≫ q) :
    (μ F A A ≫ F.map p) ≫ θ.app A ≫ G.map i =
      ((θ.app A ≫ G.map i) ⊗ₘ (θ.app A ≫ G.map i)) ≫ μ G B B ≫ G.map q := by
  have h1 := NatTrans.IsMonoidal.tensor (τ := θ) A A
  rw [Category.assoc, θ.naturality_assoc, reassoc_of% h1, comp_μ, ← tensorHom_comp_tensorHom]
  simp only [Category.assoc, Functor.comp_map]
  rw [← G.map_comp, ← G.map_comp, h, G.map_comp, μ_natural_assoc]

/-- A monoidal transformation and a morphism of units carry units to units. -/
theorem comparison_one [E.LaxMonoidal] [F.LaxMonoidal] [G.LaxMonoidal] (θ : F ⟶ E ⋙ G)
    [NatTrans.IsMonoidal θ] {A : C} {p : 𝟙_ C ⟶ A} {B : D} {i : E.obj A ⟶ B} {q : 𝟙_ D ⟶ B}
    (h : ε E ≫ E.map p ≫ i = q) :
    (ε F ≫ F.map p) ≫ θ.app A ≫ G.map i = ε G ≫ G.map q := by
  have h1 := NatTrans.IsMonoidal.unit (τ := θ)
  rw [Category.assoc, θ.naturality_assoc, reassoc_of% h1, comp_ε]
  simp only [Category.assoc, Functor.comp_map]
  rw [← G.map_comp, ← G.map_comp, h]

/-- A monoidal transformation and a morphism of counits carry counits to counits. -/
theorem comparison_counit [E.Monoidal] [F.Monoidal] [G.Monoidal] (θ : F ⟶ E ⋙ G)
    [NatTrans.IsMonoidal θ] {A : C} {p : A ⟶ 𝟙_ C} {B : D} {i : E.obj A ⟶ B} {q : B ⟶ 𝟙_ D}
    (h : E.map p ≫ η E = i ≫ q) :
    F.map p ≫ η F = (θ.app A ≫ G.map i) ≫ G.map q ≫ η G := by
  have h1 := NatTrans.IsMonoidal.unit (τ := θ)
  rw [η_eq_of_comp F (g := θ.app (𝟙_ C) ≫ η (E ⋙ G))
    (by rw [reassoc_of% h1, Functor.Monoidal.ε_η]), θ.naturality_assoc, comp_η]
  simp only [Category.assoc, Functor.comp_map]
  rw [← G.map_comp_assoc, h, G.map_comp, Category.assoc]

end Comparison

section General

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  (Z : BraidedFunctor CompactOrientedCurve V)

/-- **The closed part of an open-closed theory**: its values on closed one-manifolds and on the
bordisms between them. -/
def closedPart : TQFT 1 V :=
  TQFT.ofBraided (inclusion ⋙ Z.toFunctor) inferInstance

/-- The values of the closed part on pairs of pants. -/
theorem closedPart_pants :
    μ (closedPart Z).toFunctor circle circle ≫
        (closedPart Z).map (Hom.mk pants : circle ⊗ circle ⟶ circle) =
      μ Z.toFunctor CompactOrientedCurve.circle CompactOrientedCurve.circle ≫
        Z.map (OpenClosedBordism.Hom.mk OpenClosedBordism.pants) := by
  refine Eq.trans ?_ (congrArg (fun f => μ Z.toFunctor CompactOrientedCurve.circle
    CompactOrientedCurve.circle ≫ Z.map f) map_pants)
  refine Eq.trans (Category.assoc (μ Z.toFunctor (curve circle) (curve circle))
    (Z.map (μ inclusion circle circle)) (Z.map (inclusion.map (Hom.mk pants)))) ?_
  exact congrArg (fun f => μ Z.toFunctor (curve circle) (curve circle) ≫ f)
    (Z.map_comp (μ inclusion circle circle) (inclusion.map (Hom.mk pants))).symm

/-- The value of the closed part on the disc. -/
theorem closedPart_disc :
    ε (closedPart Z).toFunctor ≫ (closedPart Z).map (Hom.mk disc : 𝟙_ _ ⟶ circle) =
      ε Z.toFunctor ≫ Z.map (OpenClosedBordism.Hom.mk OpenClosedBordism.disc) := by
  refine Eq.trans ?_ (congrArg (fun f => ε Z.toFunctor ≫ Z.map f) map_disc)
  refine Eq.trans (Category.assoc (ε Z.toFunctor) (Z.map (ε inclusion))
    (Z.map (inclusion.map (Hom.mk disc)))) ?_
  exact congrArg (fun f => ε Z.toFunctor ≫ f)
    (Z.map_comp (ε inclusion) (inclusion.map (Hom.mk disc))).symm

/-- The comparison of the closed part with the unit, read backwards. -/
theorem closedPart_η :
    η (closedPart Z).toFunctor = Z.map (η inclusion) ≫ η Z.toFunctor :=
  η_eq_of_comp (closedPart Z).toFunctor (Functor.Monoidal.ε_η (inclusion ⋙ Z.toFunctor))

/-- The value of the closed part on the reversed disc. -/
theorem closedPart_cap :
    (closedPart Z).map (Hom.mk cap : circle ⟶ 𝟙_ _) ≫ η (closedPart Z).toFunctor =
      Z.map (OpenClosedBordism.Hom.mk OpenClosedBordism.cap) ≫ η Z.toFunctor := by
  refine Eq.trans ?_ (congrArg (fun f => Z.map f ≫ η Z.toFunctor) map_cap)
  rw [closedPart_η]
  refine Eq.trans (Category.assoc (Z.map (inclusion.map (Hom.mk cap))) (Z.map (η inclusion))
    (η Z.toFunctor)).symm ?_
  exact congrArg (fun f => f ≫ η Z.toFunctor)
    (Z.map_comp (inclusion.map (Hom.mk cap)) (η inclusion)).symm

end General

section Words

open OpenClosedWord (circleIso forget tensorIso pantsHom discHom capHom)

/-- The pair of pants of sequences is the pair of pants. -/
theorem forget_pantsHom :
    μ forget OpenClosedWord.circle OpenClosedWord.circle ≫ forget.map pantsHom ≫ circleIso.hom =
      (circleIso.hom ⊗ₘ circleIso.hom) ≫ OpenClosedBordism.Hom.mk OpenClosedBordism.pants := by
  have h : forget.map pantsHom = _ := OpenClosedWord.fullyFaithfulForget.map_preimage _
  rw [h]
  change (tensorIso OpenClosedWord.circle OpenClosedWord.circle).hom ≫
    ((tensorIso OpenClosedWord.circle OpenClosedWord.circle).inv ≫
      (circleIso.hom ⊗ₘ circleIso.hom) ≫ OpenClosedBordism.Hom.mk OpenClosedBordism.pants ≫
        circleIso.inv) ≫ circleIso.hom = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The disc of sequences is the disc. -/
theorem forget_discHom : ε forget ≫ forget.map discHom ≫ circleIso.hom =
    OpenClosedBordism.Hom.mk OpenClosedBordism.disc := by
  have h : forget.map discHom = _ := OpenClosedWord.fullyFaithfulForget.map_preimage _
  rw [h]
  change 𝟙 CompactOrientedCurve.empty ≫ (OpenClosedBordism.Hom.mk OpenClosedBordism.disc ≫
    circleIso.inv) ≫ circleIso.hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- The reversed disc of sequences is the reversed disc. -/
theorem forget_capHom : forget.map capHom ≫ η forget =
    circleIso.hom ≫ OpenClosedBordism.Hom.mk OpenClosedBordism.cap := by
  have h : forget.map capHom = _ := OpenClosedWord.fullyFaithfulForget.map_preimage _
  rw [h]
  change (circleIso.hom ≫ OpenClosedBordism.Hom.mk OpenClosedBordism.cap) ≫
    𝟙 CompactOrientedCurve.empty = _
  rw [Category.comp_id]

variable {k : Type u} [CommRing k]

/-- **The closed part of an open-closed theory has the closed states.**  Every theory on sequences
comes from a theory on all curves, and the states of its closed part on the circle are the closed
states, with the same product, the same unit and the same counit. -/
theorem exists_closedPart (Z : OpenClosedTQFT (ModuleCat.{u} k)) :
    ∃ (Y : BraidedFunctor CompactOrientedCurve (ModuleCat.{u} k))
      (_ : Z ≅ (BraidedFunctor.precomp (ModuleCat.{u} k) forget).obj Y)
      (φ : Z.obj OpenClosedWord.circle ≃ₗ[k] (closedPart Y).obj circle),
      (∀ x y, φ (Z.closedMul x y) = (closedPart Y).circleMul (φ x ⊗ₜ φ y)) ∧
        φ Z.closedUnit = (closedPart Y).circleUnit 1 ∧
        ∀ x, (closedPart Y).circleCounit (φ x) = Z.closedCounit x := by
  have := OpenClosedWord.isEquivalence_precomp_forget (ModuleCat.{u} k)
  let Y := (BraidedFunctor.precomp (ModuleCat.{u} k) forget).objPreimage Z
  let θ : Z ≅ (BraidedFunctor.precomp (ModuleCat.{u} k) forget).obj Y :=
    ((BraidedFunctor.precomp (ModuleCat.{u} k) forget).objObjPreimageIso Z).symm
  let e : Z.toFunctor ≅ forget ⋙ Y.toFunctor :=
    ⟨θ.hom.hom, θ.inv.hom, congrArg BraidedFunctor.Hom.hom θ.hom_inv_id,
      congrArg BraidedFunctor.Hom.hom θ.inv_hom_id⟩
  have hθ : NatTrans.IsMonoidal (F₁ := Z.toFunctor) (F₂ := forget ⋙ Y.toFunctor) e.hom :=
    θ.hom.isMonoidal
  let a : Z.obj OpenClosedWord.circle ≅ (closedPart Y).obj circle :=
    e.app OpenClosedWord.circle ≪≫ Y.toFunctor.mapIso circleIso
  refine ⟨Y, θ, a.toLinearEquiv, fun x y => ?_, ?_, fun x => ?_⟩
  · have h := (comparison_mul e.hom forget_pantsHom).trans
      (congrArg (fun f => (a.hom ⊗ₘ a.hom) ≫ f) (closedPart_pants Y).symm)
    exact congrArg (fun f => f.hom (x ⊗ₜ y)) h
  · have h := (comparison_one e.hom forget_discHom).trans (closedPart_disc Y).symm
    exact congrArg (fun f => f.hom (1 : k)) h
  · have h := (comparison_counit e.hom forget_capHom).trans
      (congrArg (fun f => a.hom ≫ f) (closedPart_cap Y).symm)
    exact congrArg (fun f => f.hom x) h.symm

end Words

end SharedLemmasB.ClosedPart
