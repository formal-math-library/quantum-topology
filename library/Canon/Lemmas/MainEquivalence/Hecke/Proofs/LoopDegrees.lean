import Canon.Lemmas.MainEquivalence.Crystals.Proofs.CarriedCrystals
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LoopSupport
import Canon.Lemmas.MainEquivalence.HighestParts.SchubertPoles
import Canon.Lemmas.MainEquivalence.Parabolic.ChangedDegrees

/-!
# Half-twisted crystals that vanish at bundles changed by loops

Let a crystal be given along loops by the crystal of an orbit and by a half-twisted crystal at the
bundles that the loops make of a given one.  It is zero if the half-twisted crystal vanishes at
these bundles.  Their degrees differ from that of the given one by no more than the poles of the
loops, so it is enough that the half-twisted crystal vanishes at the bundles of such degrees.

## Main definitions and results

* `SatakeTheory.MainEquivalence.isZero_schemeInverse_chartRestriction`: classes of points.
* `SatakeTheory.MainEquivalence.VanishesAtChanges`: crystals that vanish at the changed bundles.
* `SatakeTheory.MainEquivalence.vanishesAtChanges_of_hasBorelDegree`: degrees.
* `SatakeTheory.MainEquivalence.VanishesAtChanges.isZero_of_hasLoopValues`: what loops give.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement ClassicalLanglands LanglandsTheory
  LanglandsSpectral MonoidalCategory SatakeTheory.OneLabel
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)
open _root_.MainEquivalence (HasBorelDegree ofBorelDegree)

namespace SatakeTheory.MainEquivalence

/-- **Crystals that vanish at a class of points** of a prestack are zero at the values of the points
with a map to one of them. -/
theorem isZero_schemeInverse_chartRestriction {k : Type u} [Field k] [CharZero k]
    {B : DerivedGeometry.ClassicalPrestack k} {L : StackLine B}
    {F : StableHomotopy (isStableCategory_halfTwisted L)} {U : ObjectProperty B.obj}
    (hU : ∀ {a b : B.obj}, (a ⟶ b) → U a → U b)
    (hF : ZeroOver {y | U (SquareRootPoint.point y)} ((ofHalfTwisted L).obj F))
    {w : SquareRootPoint L} {b : B.obj} (m : w.point ⟶ b) (hb : U b) {A : CommAlgCat.{u} k}
    (e : B.p.obj b ⟶ A) : IsZero ((schemeInverse (testHom (B.p.map m ≫ e))).obj
      ((chartRestriction (X := squareRootGerbe L) w).obj ((ofHalfTwisted L).obj F))) := by
  obtain ⟨M, hM, sq, hsq, r, rfl⟩ := exists_squareRootPoint_push w m
  let w' : SquareRootPoint L := ⟨b, M, hM, sq, hsq⟩
  have h₀ : IsZero ((chartRestriction (X := squareRootGerbe L) w').obj ((ofHalfTwisted L).obj F)) :=
    isZero_chartRestriction (X := squareRootGerbe L) (U := fun y => U (SquareRootPoint.point y))
      (fun f => hU f.point) hF hb
  obtain ⟨i⟩ := nonempty_chartRestriction_map_iso (X := squareRootGerbe L) r
  rw [PuncturedDiscData.testHom_comp, schemeInverse_comp]
  exact (schemeInverse (testHom e)).map_isZero (h₀.of_iso (i.app _))

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : HopfAlgebra.BorelTorus k H Λ} {ρ : MatrixRealisation k H} {N : ℕ} {l : Λ →+ ℤ}
  (hl : T.IsDominant l) (hb : ρ.IsBounded N (T.loopPoint l))

include hG hl hb in
/-- Loops with the inverse in a Schubert variety at a point have small poles there. -/
theorem coeff_pointHom_map_eq_zero [Algebra.FiniteType k H] {B : CommAlgCat.{u} k}
    {g : LoopGroup k H B} (hg : OneLabel.HasLevel ρ N g⁻¹) {K : Type u} [Field K] [Algebra k K]
    (t : B ⟶ .of k K) (h : (testHom t ≫ loopPointOver hg).left (IsLocalRing.closedPoint K) ∈
      ρ.schubertVariety T N l) {U : FDComod.{u, u} k H} [Simple U] {χ : Λ}
    (hU : T.IsHighestWeight U χ) (ξ : U →ₗ[k] k) (v : U) {i : ℤ} (hi : i < -l χ) :
    (PositiveGradedBialgebra.pointHom ((loopGroupPresheaf k H).map t g :
      LoopGroup k H (CommAlgCat.of k K)) (FDComod.coeffMap U ξ v)).coeff i = 0 := by
  let g' : LoopGroup k H K := HopfAlgebra.pointsMap k H (LaurentSeries.mapCoeffAlgHom t.hom) g⁻¹
  have hw : (ρ.loopPoint N g').left (IsLocalRing.closedPoint K) =
      (testHom t ≫ loopPointOver hg).left (IsLocalRing.closedPoint K) :=
    (congrArg (fun f : Spec (.of K) ⟶ _ => f (IsLocalRing.closedPoint K))
      (windowPoint_eq_loopPoint_of_field (hg.map t.hom))).symm.trans
        (congrArg (fun f : Spec (.of K) ⟶ _ => f (IsLocalRing.closedPoint K))
          (map_windowPoint hg t.hom)).symm
  have h₁ := mem_span_single_iff.1 (pointHom_inv_mem_of_mem_schubertVariety hG hU hl hb
    (hg.map t.hom).isBounded ((congrArg (· ∈ ρ.schubertVariety T N l) hw).mpr h) ξ v) i hi
  rwa [map_inv, inv_inv] at h₁

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [Algebra.FinitePresentation k H] [Algebra.FiniteType k H]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {P : SquareRootPoint L} {x : testScheme P.point.algebra ⟶ X} {σ : PointSection P.point x}
  {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {F : StableHomotopy (isStableCategory_halfTwisted L)}

variable (T l hV hs hx σ F) in
/-- A half-twisted crystal is zero at the bundles that loops make of a given one, at the points over
fields where the matrix coefficients of the loop have poles at most `l`. -/
structure VanishesAtChanges : Prop where
  isZero {w : SquareRootPoint L} [Algebra.FiniteType k w.point.algebra]
    {ψ : P.point.algebra ⟶ w.point.algebra} {g : LoopGroup k H w.point.algebra} :
    IsChangedBy hV hs hx σ ψ g → ∀ {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
      (e : w.point.algebra ⟶ .of k K),
      (∀ {U : FDComod.{u, u} k H} [Simple U] {χ : Λ}, T.IsHighestWeight U χ →
        ∀ (ξ : U →ₗ[k] k) (v : U), ∀ i < -l χ, (PositiveGradedBialgebra.pointHom
          ((loopGroupPresheaf k H).map e g : LoopGroup k H (CommAlgCat.of k K))
            (FDComod.coeffMap U ξ v)).coeff i = 0) →
      IsZero ((schemeInverse (testHom e)).obj
        ((chartRestriction (X := squareRootGerbe L) w).obj ((ofHalfTwisted L).obj F)))

include hG in
/-- **Crystals that vanish at the bundles of some degrees** do so at the bundles changed by loops,
if these have such degrees. -/
theorem vanishesAtChanges_of_hasBorelDegree {d : Λ →+ ℤ} (hP : HasBorelDegree T P.point d)
    {D : Set (Module.Dual ℤ Λ)}
    (hD : ∀ d' : Module.Dual ℤ Λ, (∀ {U : FDComod.{u, u} k H} [Simple U] {χ y : Λ},
      T.IsHighestWeight U χ → FDComod.weightSpace T.torus U y ≠ ⊥ → d' y ≤ d y + l χ) → d' ∈ D)
    (hF : ZeroOver {y | ofBorelDegree T D (SquareRootPoint.point y)} ((ofHalfTwisted L).obj F)) :
    VanishesAtChanges T l σ hV hs hx F where
  isZero {w _ _ _} hc {K _ _ _} e hg := by
    obtain ⟨E, m, e', d', hEf, hm, hE, hle⟩ := hc.exists_hasBorelDegree hG e hP hg
    exact hm ▸ isZero_schemeInverse_chartRestriction (fun f ⟨E₀, d, hd, h, h', ⟨g⟩⟩ =>
      ⟨E₀, d, hd, h, h', ⟨g ≫ f⟩⟩) hF m ⟨E, d'.toIntLinearMap, hD _ hle, hEf, hE, ⟨𝟙 E⟩⟩ e'

variable {J : SchemeCrystals (ρ.latticeAmbient N k)} {A : Type u} [CommRing A] [Algebra k A]
  {E : SchemeCrystals (ρ.latticeAmbient N k ⊗ testScheme P.point.algebra)} {γ : A →ₐ[k] End E}
  {α : A →ₐ[k] End ((ofHalfTwisted L).obj F)}

include hG hl hb in
/-- **A crystal given along loops by the crystal of an orbit** is zero if the half-twisted crystal
vanishes at the bundles changed by such loops. -/
theorem VanishesAtChanges.isZero_of_hasLoopValues [Algebra.FiniteType k P.point.algebra]
    (hF : VanishesAtChanges T l σ hV hs hx F) (hJ : vanishesOff _ (ρ.schubertVariety T N l) J)
    (hE : vanishesOff _ (loopClosed (testScheme P.point.algebra) ρ N) E)
    (hval : HasLoopValues σ hV hs hx J γ α) : IsZero E := by
  have := ρ.smooth_latticeAmbient N k
  have hZ : LocallyOfFiniteType (testScheme P.point.algebra).hom :=
    HasRingHomProperty.Spec_iff.2 (RingHom.finiteType_algebraMap.2 inferInstance)
  have hTZ : LocallyOfFiniteType (ρ.latticeAmbient N k ⊗ testScheme P.point.algebra).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst (ρ.latticeAmbient N k).hom
      (testScheme P.point.algebra).hom ≫ (ρ.latticeAmbient N k).hom))
  suffices h : vanishesOff _ ∅ E from
    isZero_of_forall_fieldBound E fun _ R p hp hR n _ => h R p hp hR (fun _ _ => id) n
  refine vanishesOff_of_loops hG (T := T) hE fun {B} _ _ g hg hg' K _ _ _ t z _ => ?_
  have hp (p q : (testScheme (CommAlgCat.of k K)).left) : p = q :=
    Subsingleton.elim (α := PrimeSpectrum K) p q
  let p : (testScheme (CommAlgCat.of k K)).left := IsLocalRing.closedPoint K
  by_cases h : (testHom t ≫ loopPointOver hg').left p ∈ ρ.schubertVariety T N l
  · refine hval.isZero hg hg' t z (.inr fun w ρ' σ' e ht hz hsm hc => ?_)
    have hw : Algebra.FiniteType k w.point.algebra := by
      let f := Algebra.TensorProduct.productMap ρ'.hom σ'.hom
      let _ := f.toRingHom.toAlgebra
      have : IsScalarTower k (TensorProduct k B P.point.algebra) w.point.algebra :=
        .of_algebraMap_eq fun r => (f.commutes r).symm
      have h₁ : Algebra.FiniteType k (TensorProduct k B P.point.algebra) :=
        .trans (S := B) inferInstance inferInstance
      have h₂ : Algebra.FiniteType (TensorProduct k B P.point.algebra) w.point.algebra :=
        @Algebra.FiniteType.of_finitePresentation _ _ _ _ _ hsm.finitePresentation
      exact h₁.trans h₂
    subst ht
    exact hF.isZero hc e fun hU ξ v i hi =>
      coeff_pointHom_map_eq_zero hG hl hb hg' (ρ' ≫ e) h hU ξ v hi
  · refine hval.isZero hg hg' t z (.inl (isZero_schemeInverse_of_isField isClosed_closure
      (Field.toIsField K) (Set.disjoint_left.2 ?_) hJ))
    rintro _ ⟨q, rfl⟩ hq
    exact h (hp q p ▸ hq)

end SatakeTheory.MainEquivalence

end
