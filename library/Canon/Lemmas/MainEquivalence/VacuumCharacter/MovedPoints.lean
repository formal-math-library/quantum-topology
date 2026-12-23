import Canon.Lemmas.MainEquivalence.VacuumCharacter.LinearForms
import Canon.Lemmas.MainEquivalence.VacuumCharacter.OrbitTransitions

/-!
# Points of `Bun_N` changed by the universal loop of an orbit

Let a point of `Bun_N` with fixed torus bundle be given on two charts, of which only the second
contains a rational point of the curve. The universal loop of the Whittaker orbit of `1` at this
point changes the group bundle into that of another point of `Bun_N`, over the polynomials in the
coordinates of the orbit. The new point maps to the old one. The linear forms of the simple roots
take the sum of the old value and the character of the orbit there.

## Main results

* `LanglandsStatement.FramedPoint.exists_move`: points changed by a loop.
* `LanglandsStatement.FramedPoint.exists_orbitMove`: the universal loop of an orbit.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra HopfAlgebra.BorelTorus PositiveGradedBialgebra
open ClassicalLanglands BunUnipotent BunUnipotent.Cospan
open Multiplicative (ofAdd)
open scoped TensorProduct

namespace LanglandsStatement

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}

section Borel

variable {P : BorelTorus k H Λ}

/-- A point of the radical over an algebra, changed over a larger one by a point that is trivial
over the first one. -/
theorem pointsMap_mul_act {A B : CommAlgCat.{u} k} {f : A ⟶ B} {ε : B ⟶ A} (h : f ≫ ε = 𝟙 A)
    (τ : Multiplicative Λ →* R) (g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A))
    {n : Points k (H ⧸ P.radical) ((chartFunctor R).obj B)}
    (hn : pointsMap k _ ((chartFunctor R).map ε).hom n = 1) :
    pointsMap k _ ((chartFunctor R).map ε).hom (pointsMap k _ ((chartFunctor R).map f).hom g *
      (CharacterAction.conjugation P.isNormalised_radical).act (chartCharacter τ B) n) = g := by
  have e : pointsMap k _ ((chartFunctor R).map ε).hom
      (pointsMap k _ ((chartFunctor R).map f).hom g) = g := by
    have e := (chartFunctor R).map_comp f ε
    rw [h, CategoryTheory.Functor.map_id] at e
    have key {S T : Type u} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T] {φ : S →ₐ[k] T}
      {ψ : T →ₐ[k] S} (h : AlgHom.id k S = ψ.comp φ) (x : Points k (H ⧸ P.radical) S) :
        pointsMap k _ ψ (pointsMap k _ φ x) = x := by
      refine Eq.trans (b := pointsMap k _ (ψ.comp φ) x) rfl ?_
      rw [← h]
      rfl
    exact key (congrArg CommAlgCat.Hom.hom e) g
  let φ := (CharacterAction.conjugation P.isNormalised_radical).act
    (((chartFunctor R).map ε).hom.toRingHom.toMonoidHom.comp (chartCharacter τ B))
  have hφ : φ 1 = 1 :=
    map_one (MonoidHom.mk' φ ((CharacterAction.conjugation P.isNormalised_radical).act_mul _))
  rw [map_mul, e, (CharacterAction.conjugation P.isNormalised_radical).map_act, hn]
  exact (congrArg (g * ·) hφ).trans (mul_one g)

variable [CharZero k] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {c : TwoCharts Λ X F R₀ R₁ R a₀ a₁} {q : PointParameter ht c.chart₀ c.chart₁}
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)

include hG hr in
/-- **A point changed by a loop over a larger algebra**: the bundle of the new point is the old one
changed by the loop, and if the loop is trivial over the first algebra, the new point maps to the
old one. -/
theorem FramedPoint.exists_move (Y : FramedPoint r c) {B : CommAlgCat.{u} k}
    {f : Y.point.borel.algebra ⟶ B} {ε : B ⟶ Y.point.borel.algebra} (hε : f ≫ ε = 𝟙 _)
    (S : PunctureAlgebra c q B) {u : Points k H S.algebra}
    {n : Points k (H ⧸ P.radical) ((chartFunctor R).obj B)}
    (hn : subgroupPoints P.radical n = pointsMap k H S.restrict.hom u)
    (hn₁ : pointsMap k _ ((chartFunctor R).map ε).hom n = 1)
    {g : LoopGroup k H B} (hg : pointsMap k H S.laurent.hom u = g) :
    ∃ (Y' : FramedPoint r c)
      (E : Glueing (((OffPoint.ofFrame Y.point.groupPoint (discFrame q Y.point Y.sect₁)
        (discFrame_proj q Y.isTransition.lift₁_proj)).push f).move (loopSection k H B g)))
      (v : E.toBun ⟶ Y'.point.groupPoint), IsIso v.map ∧
      Y'.transition = pointsMap k _ ((chartFunctor R).map v.map).hom
        (pointsMap k _ ((chartFunctor R).map f).hom Y.transition *
          (CharacterAction.conjugation P.isNormalised_radical).act (chartCharacter c.point B) n) ∧
      ∃ m : Y'.point ⟶ Y.point, Function.Surjective m.borel.map := by
  classical
  obtain ⟨E, v, hv, G, w, hw, e₀, e₁, h'⟩ := exists_bunUnipotentPoint hG hr c B
    (pointsMap k _ ((chartFunctor R).map f).hom Y.transition *
      (CharacterAction.conjugation P.isNormalised_radical).act (chartCharacter c.point B) n)
  subst hg
  let Y' : FramedPoint r c := ⟨⟨⟨B, E⟩, v, hv, G, w, hw⟩, _, e₀, e₁, h'⟩
  obtain ⟨E', v', hv'⟩ := exists_glueing_groupPoint q (A := Y.point) (A' := Y'.point)
    Y.isTransition f S hn h'
  have h : IsIso (𝟙 B) := inferInstance
  refine ⟨Y', E', v', (congrArg (fun m => IsIso m) hv').mpr h, ?_, ?_⟩
  · have e (z : Points k (H ⧸ P.radical) ((chartFunctor R).obj B)) :
        pointsMap k _ ((chartFunctor R).map (𝟙 B)).hom z = z := by
      rw [CategoryTheory.Functor.map_id]
      rfl
    rw [hv']
    exact (e _).symm
  · obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hG
    have hinj := P.productHom_injective (P.injective_torus_radical hG)
    have e : (P.radicalCospan a₀ a₁ c.point).M.map ε Y'.transition = Y.transition :=
      pointsMap_mul_act hε c.point _ hn₁
    have h₁ : (P.radicalCospan a₀ a₁ c.point).Carries Y.transition
        ((P.radicalCospan a₀ a₁ c.point).M.map ε Y'.transition) 1 := by
      rw [e]
      exact carries_one _
    obtain ⟨m, ⟨hm, -⟩, -⟩ := FramedPoint.existsUnique_hom (Y := Y') (Y' := Y) hA hinj hr ε h₁
    refine ⟨m, fun z ↦ ⟨f z, ?_⟩⟩
    rw [hm]
    exact ConcreteCategory.congr_hom hε z

end Borel

variable [CharZero k] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {P : Pinning k H Λ} (hG : IsReductive k H) {ι Z : Type u} [AddCommGroup Z]
  {D : CellDatum k H ι Λ Z} {b : D.P.Base} (hD : D.torus = P.torus)
  (hpos : ∀ i ∈ D.lpos, D.P.root i ∈ P.positiveRoots) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup X} {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {c : TwoCharts Λ X F R₀ R₁ R a₀ a₁} {q : PointParameter ht c.chart₀ c.chart₁}
  {l : P.simpleRoots → Module.Dual k R} {ξ a : P.simpleRoots → H ⧸ P.borel}
  (ha : ∀ β, IsSimpleRootCoordinate P β.1 (ξ β) (a β)) (i : P.simpleRoots ≃ b.support)
  {κ : P.simpleRoots → k} (hκ : ∀ β, D.HasRootValue P (a β) (i β) (κ β))
  (hl : ∀ α o₀ o₁, l α (a₀ o₀ - c.point (ofAdd α.1) * a₁ o₁) = 0)
  (hl₁ : ∀ β, κ β * l β (c.point (ofAdd β.1) * ((c.isUnit_parameter q).unit⁻¹ : Rˣ)) = 1)
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)

include hG hD hpos hlpos ha hκ hl hl₁ hr in
/-- **A point changed by the universal loop of the orbit of `1`** is a point of `Bun_N`. The sum of
the linear forms is the old one plus the character of the orbit. -/
theorem FramedPoint.exists_orbitMove (Y : FramedPoint r c) :
    ∃ (Y' : FramedPoint r c)
      (E : Glueing (((OffPoint.ofFrame Y.point.groupPoint (discFrame q Y.point Y.sect₁)
        (discFrame_proj q Y.isTransition.lift₁_proj)).push (CommAlgCat.ofHom (IsScalarTower.toAlgHom
          k Y.point.borel.algebra (MvPolynomial (D.OrbitIndex b b.height 0)
            Y.point.borel.algebra)))).move (loopSection k H _
              (D.orbitLoop b b.height 0 Y.point.borel.algebra))))
      (v : E.toBun ⟶ Y'.point.groupPoint), IsIso v.map ∧
      (∃ m : Y'.point ⟶ Y.point, Function.Surjective m.borel.map) ∧
      ∀ m : Y.point ⟶ Y'.point, m.borel.map (transitionForm l a Y.transition) =
        v.map (D.orbitCharacter b b.height 0 Y.point.borel.algebra +
          MvPolynomial.C (transitionForm l a Y.transition)) := by
  have : Finite P.simpleRoots := .of_equiv _ i.symm
  let A := Y.point.borel.algebra
  let B : CommAlgCat.{u} k := .of k (MvPolynomial (D.OrbitIndex b b.height 0) A)
  obtain ⟨S⟩ := nonempty_punctureAlgebra c q B
  obtain ⟨u, n, hn, hu, hn₁, hχ⟩ := exists_orbitTransition hG hD hpos ha hlpos i hκ hl₁ S
  let f : A ⟶ B := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A _)
  let ε : B ⟶ A := CommAlgCat.ofHom ((MvPolynomial.aeval fun _ ↦ (0 : A)).restrictScalars k)
  have hε : f ≫ ε = 𝟙 A := CommAlgCat.hom_ext (AlgHom.ext fun z ↦ (MvPolynomial.aeval _).commutes z)
  have hn₀ := hn₁ ε fun p ↦ MvPolynomial.aeval_X _ p
  obtain ⟨Y', E, v, hv, hY', hm⟩ := Y.exists_move hG hr hε S hn hn₀ hu
  refine ⟨Y', E, v, hv, hm, fun m ↦ ?_⟩
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  refine (FramedPoint.map_transitionForm hG ha hinj hr hl m).trans ?_
  rw [hY']
  refine (LanglandsStatement.map_transitionForm v.map _).symm.trans (congrArg v.map ?_)
  refine (transitionForm_mul hG ha _ _).trans ?_
  rw [hχ, add_comm]
  exact congrArg _ (LanglandsStatement.map_transitionForm f _).symm

end LanglandsStatement

end
