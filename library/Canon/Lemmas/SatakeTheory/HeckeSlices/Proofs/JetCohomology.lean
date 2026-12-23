import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ActionIsomorphisms
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.JetLoops
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LoopCohomology

/-!
# Cohomology along near arcs over jets

The cohomology of a crystal on lattices along near arcs, for the products of a family of loops with
the points of the group, is invariant under the opposite Borel subgroup.  So its inverse image along
the constant term of jets is the cohomology for the products of the family with arcs.

## Main results

* `SatakeTheory.HeckeSlices.actionIso_pull_mul`: the cohomology is invariant.
* `SatakeTheory.HeckeSlices.actionIso_pull_jetCentre`: the cohomology over the jets.
* `SatakeTheory.HeckeSlices.exists_isImmersion_schubertScheme`: embedded families of arcs lie in the
  variety of lattices.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
open SatakeTheory.Transforms
open SatakeTheory.OneLabel (classWindow classWindow_left jetArc windowPoint)
open SatakeTheory.OpenWindow (isLoopClass_loopTorsorClass)
open SatakeTheory.PointFibre (centre)
open PositiveGradedBialgebra (pointHom)
open scoped PowerSeries

namespace SatakeTheory.HeckeSlices

section Loops

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {A Q : CommAlgCat.{u} k}

theorem groupFst_groupPair (s : A ⟶ Q) (p : Points k H Q) : groupFst H A ≫ groupPair s p = s :=
  basePart_groupPair s p

/-- The products of a family of loops with the points of the group, at a point of the group. -/
theorem mapLoop_groupLoops (g : LoopGroup k H A) (s : A ⟶ Q) (p : Points k H Q) :
    mapLoop (groupPair s p) (groupLoops g) =
      mapLoop s g * ArcGroup.toLoopGroup k H _ (constantArc p) := by
  refine (map_mul (pointsMap k H (LaurentSeries.mapCoeffAlgHom (groupPair s p).hom)) _ _).trans
    (congrArg₂ (· * ·) (congrArg (mapLoop · g) (groupFst_groupPair s p))
      ((map_toLoopGroup (groupPair s p) _).trans (congrArg _ ?_)))
  rw [map_constantArc]
  exact congrArg constantArc (groupPart_groupPair s p)

end Loops

section Window

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {ρ : MatrixRealisation k H} {N : ℕ} {l : Λ →+ ℤ}

/-- An embedded family of translates of `t^l` by arcs is embedded in the variety of lattices. -/
theorem exists_isImmersion_schubertScheme {R : CommAlgCat.{u} k} [Algebra.FiniteType k R]
    [_root_.IsReduced R] {a : ArcGroup k H R}
    (h : OneLabel.HasLevel ρ N (arcLoop (P.loopPoint l) a)) (h' : IsImmersion (windowPoint h)) :
    ∃ y : testScheme R ⟶ schubertScheme P ρ N l, IsImmersion y.left ∧
      y ≫ schubertι P ρ N l = classWindow (isLoopClass_loopTorsorClass.2 h) := by
  have : IsReduced (testScheme R).left := inferInstanceAs (IsReduced (Spec (.of R)))
  have hw := classWindow_left (isLoopClass_loopTorsorClass.2 h) h rfl
  obtain ⟨y, hy⟩ := exists_lift_over_of_range_subset (schubertι P ρ N l)
    (classWindow (isLoopClass_loopTorsorClass.2 h)) (by
      rw [hw, range_schubertι]
      exact range_windowPoint_arcLoop_subset P h)
  have : IsImmersion (y.left ≫ (schubertι P ρ N l).left) := by
    rw [← Over.comp_left, hy, hw]
    exact h'
  exact ⟨y, .of_comp _ (schubertι P ρ N l).left, hy⟩

end Window

section Invariance

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  {ρ : MatrixRealisation k H} {M N m : ℕ} {b : BunPoint X (hopfGroup k H)} {A Q : CommAlgCat.{u} k}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P P' : BorelTorus k H Λ}
  [P.radical.IsHopfIdeal k] {l : Λ →+ ℤ} {v : Points k (H ⧸ P.radical) (MvPolynomial (Fin m) k)⟦X⟧}
  (hv : ∀ a, PowerSeries.constantCoeff (pointHom v a) = algebraMap k _ (Coalgebra.counit a))
  (hv' : ∀ (R : CommAlgCat.{u} k) (b : ArcGroup k H R),
    (∀ a ∈ P'.borel, PowerSeries.constantCoeff (pointHom b a) = 0) →
    ∃! f : MvPolynomial (Fin m) k →ₐ[k] R, loopTorsorClass k H R
        (P.arcLoop l (pointsMap k (H ⧸ P.radical) (PowerSeries.mapAlgHom f) v)) =
      loopTorsorClass k H R (ArcGroup.toLoopGroup k H R b *
        pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k R)) (P.loopPoint l)))
  (hl : OneLabel.HasLevel ρ N (P.arcLoop (R := coordinates k m) l v)) {B : Type u} [CommRing B]
  [Algebra k B] {T : Transforms.Crystals (schemePoints (sliceAmbient b ρ (N + M)))}
  (τ : B →ₐ[k] End T)

include hv hv'

/-- **The cohomology along near arcs at a point of the group**: that of the loops which agree with
the products up to an arc with constant term in the opposite Borel subgroup. -/
theorem actionIso_pull_loopCohomology (f : b.algebra ⟶ A) {g : LoopGroup k H A}
    (hg : OneLabel.HasLevel ρ M g) (s : A ⟶ Q) (p : Points k H Q) {a : ArcGroup k H Q}
    (ha : ∀ x ∈ P'.borel, PowerSeries.constantCoeff (pointHom a x) = 0) {δ : LoopGroup k H Q}
    (h : δ = mapLoop s g * ArcGroup.toLoopGroup k H _ (constantArc p * a))
    (hδ : OneLabel.HasLevel ρ M δ) {f' : b.algebra ⟶ Q} (hf : f ≫ s = f') :
    ActionIso (mapAction (Crystals.pull (schemeMap (testHom (groupPair s p))))
      (mapAction (loopCohomology (f ≫ groupFst H A) (hasLevel_groupLoops hg) hl) τ))
        (mapAction (loopCohomology f' hδ hl) τ) := by
  obtain ⟨i⟩ := nonempty_loopCohomology_comp_pull (f ≫ groupFst H A) (hasLevel_groupLoops hg) hl
    (groupPair s p)
  have key {f₁ : b.algebra ⟶ Q} {g₁ : LoopGroup k H Q} (hf₁ : f₁ = f')
      (hg₁ : g₁ = mapLoop s g * ArcGroup.toLoopGroup k H _ (constantArc p))
      (h₁ : OneLabel.HasLevel ρ M g₁) : ActionIso (mapAction (loopCohomology f₁ h₁ hl) τ)
        (mapAction (loopCohomology f' hδ hl) τ) := by
    obtain rfl : δ = g₁ * ArcGroup.toLoopGroup k H _ a := by rw [h, hg₁, mul_assoc, map_mul]
    subst hf₁
    obtain ⟨i⟩ := nonempty_loopCohomology_iso f₁ h₁ hv hv' hl ha
    exact (actionIso_of_iso τ i).symm
  exact (actionIso_of_iso τ i).trans (key (by rw [Category.assoc, groupFst_groupPair, hf])
    (mapLoop_groupLoops g s p) _)

/-- **The cohomology along near arcs is invariant** under the opposite Borel subgroup. -/
theorem actionIso_pull_mul (f : b.algebra ⟶ A) {g : LoopGroup k H A} (hg : OneLabel.HasLevel ρ M g)
    (s : A ⟶ Q) (p q : Points k H Q) (hq : ∀ a ∈ P'.borel, pointHom q a = 0) :
    ActionIso (mapAction (Crystals.pull (schemeMap (testHom (groupPair s (p * q)))))
      (mapAction (loopCohomology (f ≫ groupFst H A) (hasLevel_groupLoops hg) hl) τ))
        (mapAction (Crystals.pull (schemeMap (testHom (groupPair s p))))
          (mapAction (loopCohomology (f ≫ groupFst H A) (hasLevel_groupLoops hg) hl) τ)) := by
  have : P'.borel.IsHopfIdeal k := P'.isBorel.prop.1.1
  have hδ : OneLabel.HasLevel ρ M (mapLoop s g * ArcGroup.toLoopGroup k H _ (constantArc p *
    constantArc q)) := (hg.map s.hom).mul_toLoopGroup _
  have h₁ := actionIso_pull_loopCohomology hv hv' hl τ f hg s (p * q) (a := 1) (fun x hx => by
    change PowerSeries.constantCoeff (algebraMap k _ (Coalgebra.counit x)) = 0
    rw [Submodule.IsCoideal.counit_eq_zero (I := P'.borel.restrictScalars k) hx, map_zero,
      map_zero]) (congrArg (fun a => mapLoop s g * ArcGroup.toLoopGroup k H _ a)
        ((mul_one _).trans (map_mul _ p q)).symm) hδ rfl
  exact h₁.trans (actionIso_pull_loopCohomology hv hv' hl τ f hg s p (a := constantArc q)
    (fun x hx => (PowerSeries.constantCoeff_C (R := Q) (pointHom q x)).trans (hq x hx)) rfl hδ
      rfl).symm

/-- **The cohomology along near arcs over the jets** is that for the products with arcs. -/
theorem actionIso_pull_jetCentre [Algebra.FormallySmooth k H] {D : CommAlgCat.{u} k}
    {g : LoopGroup k H D} (hg : OneLabel.HasLevel ρ M g) (n : ℕ)
    (h : OneLabel.HasLevel ρ M (jetLoops n g)) :
    ActionIso (mapAction (Crystals.pull (schemeMap (testHom (jetCentre H b.algebra D n))))
      (mapAction (loopCohomology (prodFst b.algebra D ≫ groupFst H _)
        (hasLevel_groupLoops (hg.map (prodSnd b.algebra D).hom)) hl) τ))
      (mapAction (loopCohomology (prodFst b.algebra _) (h.map (prodSnd b.algebra _).hom) hl)
        τ) := by
  have : P'.borel.IsHopfIdeal k := P'.isBorel.prop.1.1
  let a : ArcGroup k H (prodAlgebra b.algebra (prodAlgebra D (arcJets k H n))) :=
    jetArc (prodSnd D (arcJets k H n) ≫ prodSnd b.algebra _).hom
  let c : Points k H (prodAlgebra b.algebra (prodAlgebra D (arcJets k H n))) :=
    pointsMap k H (centre _) a
  let s : prodAlgebra b.algebra D ⟶ prodAlgebra b.algebra (prodAlgebra D (arcJets k H n)) :=
    prodLift (prodFst _ _) (prodFst _ _ ≫ prodSnd _ _)
  have hs : prodSnd b.algebra D ≫ s = prodFst D (arcJets k H n) ≫ prodSnd b.algebra _ :=
    prodSnd_prodLift _ _
  have hc : pointsMap k H (centre _) ((constantArc c)⁻¹ * a) = 1 := by
    rw [map_mul, map_inv, centre_constantArc, inv_mul_cancel]
  refine actionIso_pull_loopCohomology hv hv' hl τ (prodFst b.algebra D)
    (hg.map (prodSnd b.algebra D).hom) s c (a := (constantArc c)⁻¹ * a) (fun x hx => ?_) ?_
      (h.map (prodSnd b.algebra _).hom) (prodFst_prodLift _ _)
  · refine (congrArg (fun g => pointHom g x) hc).trans ?_
    change algebraMap k _ (Coalgebra.counit x) = _
    rw [Submodule.IsCoideal.counit_eq_zero (I := P'.borel.restrictScalars k) hx, map_zero]
  · rw [mul_inv_cancel_left, ← mapLoop_comp, hs]
    exact mapLoop_jetLoops (prodSnd b.algebra _) g

end Invariance

end SatakeTheory.HeckeSlices

end
