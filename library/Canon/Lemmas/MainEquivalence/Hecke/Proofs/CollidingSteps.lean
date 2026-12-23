import Canon.Lemmas.MainEquivalence.Hecke.Proofs.NearParts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.TransportMaps
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PolynomialChains
import Canon.MainEquivalence.FramedPoint

/-!
# The steps of chains whose labels collide

Let the labels of a chain with one step collide along a map and be disjoint else.  The chain comes
from one over the operation that identifies the labels.  Over an affine space and after an extension
of the coefficients, the latter is joined from steps at the labels that are left, and each step
comes from a chain over the restriction to it.

## Main definitions

* `SatakeTheory.MainEquivalence.CollidingSteps`: the steps of a chain whose labels collide.

## Main results

* `SatakeTheory.MainEquivalence.exists_collidingSteps_of_polynomial`: chains over affine spaces have
  steps after an extension of the coefficients.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
  LanglandsTheory.Hecke LanglandsSpectral SSet HopfAlgebra
open SatakeTheory.LocalHecke
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- The *steps* of a chain whose labels collide along a map and are apart else: a chain over the
operation that identifies the labels, one with the steps at the labels that are left, and each step
as a restriction. -/
structure CollidingSteps {n r : ℕ} {q : Fin (n + 1) → Fin (r + 1)} (hq : Function.Surjective q)
    (v : (localFibre hL (identity (heckeColour.{u} n))).obj) where
  /-- The chain over the operation that identifies the labels. -/
  whole : (localFibre hL (identifyApart hq)).obj
  /-- Before they are identified, the chain is the given one. -/
  toChain : whole.1 ⟶ v.1
  isMapOver_toChain : IsMapOver (RootedChainPoint.toBase k H X) (identifyStep hq) toChain
  /-- The steps at the labels that are left. -/
  apart : (localFibre hL (apartSteps.{u} r)).obj
  /-- They join to the chain with identified labels. -/
  join : apart.1 ⟶ ((localTransport hL (toOutputPart (identifyApart hq))).obj whole).1
  isMapOver_join : IsMapOver (RootedChainPoint.toBase k H X) (toOutputPart (apartSteps.{u} r)) join
  /-- A step as a restriction. -/
  member (j : Fin (r + 1)) : (localFibre hL (memberOperation.{u} r j)).obj
  /-- The restriction is that of the step. -/
  toStep (j : Fin (r + 1)) :
    (member j).1 ⟶ ((localTransport hL (LocalHecke.toStep r j)).obj apart).1
  isMapOver_toStep (j : Fin (r + 1)) :
    IsMapOver (RootedChainPoint.toBase k H X) (memberStep r j) (toStep j)

namespace CollidingSteps

variable {hL} {n r : ℕ} {q : Fin (n + 1) → Fin (r + 1)} {hq : Function.Surjective q}
  {v : (localFibre hL (identity (heckeColour.{u} n))).obj} (K : CollidingSteps hL hq v)

theorem obj_whole : (localFibre hL (identifyApart hq)).p.obj K.whole =
    (localFibre hL (identity (heckeColour.{u} n))).p.obj v :=
  K.isMapOver_toChain.choose_spec.choose_spec.choose

theorem obj_apart : (localFibre hL (apartSteps.{u} r)).p.obj K.apart =
    (localFibre hL (identity (heckeColour.{u} n))).p.obj v :=
  K.isMapOver_join.choose_spec.choose_spec.choose.trans
    (((localTransport hL (toOutputPart (identifyApart hq))).w_obj K.whole).trans K.obj_whole)

theorem obj_member (j : Fin (r + 1)) :
    (localFibre hL (memberOperation.{u} r j)).p.obj (K.member j) =
      (localFibre hL (identity (heckeColour.{u} n))).p.obj v :=
  (K.isMapOver_toStep j).choose_spec.choose_spec.choose.trans
    (((localTransport hL (LocalHecke.toStep r j)).w_obj K.apart).trans K.obj_apart)

end CollidingSteps

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {n r : ℕ} {q : Fin (n + 1) → Fin (r + 1)} {hq : Function.Surjective q}

include hH

/-- **Labels that collide along a map** and are disjoint else: the chain comes from one over the
operation that identifies them. -/
theorem exists_hom_identifyStep {v : (localFibre hL (identity (heckeColour.{u} n))).obj}
    {R : CommAlgCat.{u} k} {φ : R ⟶ (localFibre hL (identity (heckeColour.{u} n))).p.obj v}
    {x : ULift.{u} (Fin (r + 1)) → (testScheme R ⟶ X)} (hx : AreApart x)
    (h : ∀ i : Fin (n + 1), LocalHecke.labelPoint hL i v = testHom φ ≫ x ⟨q i⟩) :
    ∃ (w : (localFibre hL (identifyApart hq)).obj)
      (l : (localTransport hL (identifyStep hq)).obj w ⟶ v),
        (localFibre hL (identity (heckeColour.{u} n))).p.IsHomLift
          (𝟙 ((localFibre hL (identity (heckeColour.{u} n))).p.obj v)) l := by
  refine exists_hom_localTransport hL hH
    ((isUnaryMap_identifyApart hq).reachesSteps_toInputIdentity rfl)
      ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · have hij : q i = q j :=
      (labelMap_identifyStep hq i).symm.trans (hij.trans (labelMap_identifyStep hq j))
    exact (h i).trans ((congrArg (testHom φ ≫ x ⟨·⟩) hij).trans (h j).symm)
  · have hij : q i ≠ q j := fun e => hij
      ((labelMap_identifyStep hq i).trans (e.trans (labelMap_identifyStep hq j).symm))
    exact (congrArg₂ (fun a b : testScheme _ ⟶ X =>
      LiesOffGraphs (fun _ : PUnit.{1} => a.left) (𝟙 _) b.left) (h i) (h j)).mpr
        (LiesOffGraphs.restrict (hx fun e => hij (congrArg ULift.down e)) (testHom φ).left)

/-- **Steps at disjoint labels over an affine space** come, after an extension of the coefficients,
from chains with a step for each label. -/
theorem exists_hom_apartSteps_of_polynomial {S : CommAlgCat.{u} k} [Algebra.Smooth k S]
    [IsDomain S] {I : Type u} [Finite I]
    {y : (localFibre hL (outputPart (apartSteps.{u} r))).obj}
    (e : CommAlgCat.of k (MvPolynomial I S) ≅
      (localFibre hL (outputPart (apartSteps.{u} r))).p.obj y) :
    ∃ (S' : CommAlgCat.{u} k) (_ : Algebra.Smooth k S') (_ : IsDomain S') (q : S ⟶ S')
      (_ : Function.Injective q.hom), ∀ {z : (localFibre hL (outputPart (apartSteps.{u} r))).obj}
        (m : y ⟶ z) (f : S' ⟶ (localFibre hL (outputPart (apartSteps.{u} r))).p.obj z),
        CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _) ≫ e.hom ≫
          (localFibre hL (outputPart (apartSteps.{u} r))).p.map m = q ≫ f →
            ∃ (x : (localFibre hL (apartSteps.{u} r)).obj)
              (l : (localTransport hL (toOutputPart (apartSteps.{u} r))).obj x ⟶ z),
                (localFibre hL (outputPart (apartSteps.{u} r))).p.IsHomLift
                  (𝟙 ((localFibre hL (outputPart (apartSteps.{u} r))).p.obj z)) l := by
  have : Algebra.FinitePresentation k H :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have := subsingleton_rootSet_of_hom_eq_id (apartSteps.{u} r).tgt (apartSteps.{u} r).root
  have := nonempty_rootSet_of_hom_eq_id (apartSteps.{u} r).tgt (apartSteps.{u} r).root rfl
  have hl {τ : FactorisationOperation.{u + 1}} (e : outputPart (apartSteps.{u} r) = τ) :
      Function.Injective (labelMap (toOutputPart (apartSteps.{u} r) ≫ eqToHom e)) ∧
        ∀ {i j}, (colour τ).cluster i j → (colour (apartSteps.{u} r)).cluster
          (labelMap (toOutputPart (apartSteps.{u} r) ≫ eqToHom e) i)
            (labelMap (toOutputPart (apartSteps.{u} r) ≫ eqToHom e) j) := by
    subst e
    rw [eqToHom_refl, Category.comp_id]
    exact ⟨fun _ _ => id, id⟩
  obtain ⟨P, eP, eA, c, hc, hm⟩ := ((joinsApart_toOutputPart (eq_of_meets_apartSteps r)).of_eq rfl
    y.2.symm (Category.id_comp (toOutputPart (apartSteps.{u} r) ≫
      eqToHom y.2.symm)).symm).exists_chain (Y := y.1.chain)
      (fun i j hij => congrArg _ ((hl y.2.symm).1 hij))
      fun i j hij => y.1.chain.disjoint i j fun h' => hij ((hl y.2.symm).2 h')
  exact exists_hom_transport_of_polynomial hH hL (isParallel_apartSteps r).not_precedes e ⟨P, eP⟩
    (c := c) ⟨eP, y.2, eA, Prod.ext hc hm⟩

/-- A step of a tuple is a restriction. -/
theorem exists_memberStep (j : Fin (r + 1))
    (a : (localFibre hL (LocalHecke.colourIdentity (steps (r + 1)) j)).obj) :
    ∃ (b : (localFibre hL (memberOperation.{u} r j)).obj) (m : b.1 ⟶ a.1),
      IsMapOver (RootedChainPoint.toBase k H X) (memberStep r j) m := by
  obtain ⟨b, l, hl⟩ := exists_hom_localTransport hL hH (reachesSteps_memberStep.{u} r j) (a := a)
    ⟨fun i i' _ => congrArg (LocalHecke.labelPoint hL · a) (Subsingleton.elim (α := Fin 1) i i'),
      fun i i' h => (h (by
        obtain rfl := Subsingleton.elim (α := Fin 1) i i'
        exact Setoid.refl' _ _)).elim⟩
  exact ⟨b, exists_isMapOver_of_hom hL l⟩

/-- **Chains over affine spaces whose labels collide** have steps, after an extension of the
coefficients. -/
theorem exists_collidingSteps_of_polynomial
    {v : (localFibre hL (identity (heckeColour.{u} n))).obj} {S : CommAlgCat.{u} k}
    [Algebra.Smooth k S] [IsDomain S] {I : Type u} [Finite I]
    (e : CommAlgCat.of k (MvPolynomial I S) ≅
      (localFibre hL (identity (heckeColour.{u} n))).p.obj v)
    {R : CommAlgCat.{u} k} {φ : R ⟶ (localFibre hL (identity (heckeColour.{u} n))).p.obj v}
    {x : ULift.{u} (Fin (r + 1)) → (testScheme R ⟶ X)} (hx : AreApart x)
    (h : ∀ i : Fin (n + 1), LocalHecke.labelPoint hL i v = testHom φ ≫ x ⟨q i⟩) :
    ∃ (S' : CommAlgCat.{u} k) (_ : Algebra.Smooth k S') (_ : IsDomain S') (p : S ⟶ S')
      (_ : Function.Injective p.hom), ∀ {v' : (localFibre hL (identity (heckeColour.{u} n))).obj}
        (m : v ⟶ v') (f : S' ⟶ (localFibre hL (identity (heckeColour.{u} n))).p.obj v'),
          CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _) ≫ e.hom ≫
            (localFibre hL (identity (heckeColour.{u} n))).p.map m = p ≫ f →
              Nonempty (CollidingSteps hL hq v') := by
  let Z := localFibre hL (identity (heckeColour.{u} n))
  let W := localFibre hL (identifyApart hq)
  let T := localTransport hL (identifyStep hq)
  let T' := localTransport hL (toOutputPart (identifyApart hq))
  obtain ⟨w, l, hl⟩ := exists_hom_identifyStep hL hH (hq := hq) hx h
  have hw : W.p.obj w = Z.p.obj v :=
    (T.w_obj w).symm.trans (IsHomLift.domain_eq Z.p (𝟙 (Z.p.obj v)) l)
  obtain ⟨S', _, _, p, hp, hS⟩ := exists_hom_apartSteps_of_polynomial hL hH (y := T'.obj w)
    (e ≪≫ eqToIso (hw.symm.trans (T'.w_obj w).symm))
  refine ⟨S', inferInstance, inferInstance, p, hp, fun {v'} m f hf => ?_⟩
  obtain ⟨w', μ, hμ⟩ := W.exists_lift w (eqToHom hw ≫ Z.p.map m)
  have hw' : W.p.obj w' = Z.p.obj v' := IsHomLift.codomain_eq W.p (eqToHom hw ≫ Z.p.map m) μ
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := Z.existsUnique_factor (T.map μ) (l ≫ m)
    (eqToHom ((T.w_obj w').trans hw')) (by
      have h₁ := map_p_map T μ
      have h₂ := IsHomLift.fac' W.p (eqToHom hw ≫ Z.p.map m) μ
      have h₃ := IsHomLift.fac' Z.p (𝟙 (Z.p.obj v)) l
      rw [h₁, imageMap, h₂, Z.p.map_comp, h₃]
      simp)
  have hχ' : Z.p.IsHomLift (𝟙 (Z.p.obj v')) χ :=
    IsHomLift.of_fac' _ _ _ ((T.w_obj w').trans hw') rfl (by simp [hχ])
  obtain ⟨m₀, hm₀⟩ := exists_isMapOver_of_hom hL χ
  obtain ⟨x, l', hl'⟩ := hS (T'.map μ) (f ≫ eqToHom (hw'.symm.trans (T'.w_obj w').symm)) (by
    have h₁ := map_p_map T' μ
    have h₂ := IsHomLift.fac' W.p (eqToHom hw ≫ Z.p.map m) μ
    rw [h₁, imageMap, h₂, ← Category.assoc p, ← hf]
    simp [Z])
  obtain ⟨m₁, hm₁⟩ := exists_isMapOver_of_hom hL l'
  choose b n hn using fun j => exists_memberStep hL hH j
    ((localTransport hL (LocalHecke.toStep r j)).obj x)
  exact ⟨⟨w', m₀, hm₀, x, m₁, hm₁, b, n, hn⟩⟩

end SatakeTheory.MainEquivalence

end
