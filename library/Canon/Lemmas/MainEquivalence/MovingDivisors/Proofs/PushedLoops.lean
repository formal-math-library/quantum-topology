import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PushPairs
import Canon.Lemmas.MainEquivalence.MovingDivisors.PushLoops
import Canon.Lemmas.MainEquivalence.MovingDivisors.RadicalPairs
import Canon.Lemmas.MainEquivalence.Push.CompositeBaseChange
import Canon.Lemmas.MainEquivalence.Push.Frames
import Canon.Lemmas.MainEquivalence.Push.PairClasses

/-!
# The loops between two bundles whose pushes have one push

Let `Z` and `Z₀` be bundles for the Borel subgroup of a reductive group. Let the push of the push of
`Z`, and the push of `Z₀`, be the bundle `E`. Then the induced bundles agree off the zeros of the
section. At the zeros they differ by translations times loops of the unipotent radical.

## Main result

* `SatakeTheory.MainEquivalence.exists_hasLoops_of_pushes`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral HopfAlgebra MainEquivalence
open PartialBundle TensorProduct
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.OneLabel SatakeTheory.OpenWindow
open LanglandsTheory.BunPicard (inducedFunctor)

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {ι : Type u} {D : CellDatum k H ι Λ (Λ →+ ℤ)}
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus)
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {S : CommAlgCat.{u} k}
  {c₁ c c₀ : Contraction P.borelGroup} {c₁' c' c₀' : Contraction P.torusGroup}
  (hc₁' : c₁'.act = snd _ _) (hc₀' : c₀'.act = snd _ _) (hc₀ : c₀.IsCompatible c₀' (groupMap r))
  {ν₁ ν₀ : Λ →+ ℤ} (hcν₁ : c₁.cocharacter =
    groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν₁).comp P.torusRestriction))
  (hcν₀ : c₀.cocharacter =
    groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν₀).comp P.torusRestriction))
  {V V₀ V₁ : BunPoint X P.torusGroup} {t : TypePush c' V V₀} {t₀ : TypePush c₀' V₀ V₁}
  [IsIso t.base] [IsIso t₀.base] {h' : c₁'.IsComposite c' c₀'}
  {l : MapOver (X ◁ (algSpec (.of k)).map t.base.op) t.line t₀.line}
  {hl : l.hom ≫ t₀.sec.toFun = t.sec.toFun}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  (r₁ : (t.trans h' t₀ l hl).SectionMap s) (r₀ : t₀.SectionMap s)

include hev htor hr hc₁' hc₀' hc₀ hcν₁ hcν₀ in
/-- **Pairs of bundles for a reductive group whose pushes have one push.** Let the bundle `Y` be the
push of `Z`, and let `E` be the push of `Y` and of `Z₀`. Bundles `Q` and `Q₀` with an arrow, over
extensions of `Z` and of `Z₀`, differ by translations times loops of the unipotent radical at the
zeros of the section. If these loops are arcs, there is a map from `Y` to `Z₀` over the push. -/
theorem exists_hasLoops_of_pushes [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    {Z : BundlesOfType X (groupMap r) V} {Y Z₀ : BundlesOfType X (groupMap r) V₀}
    {E : BundlesOfType X (groupMap r) V₁} (p : t.Push c Z Y) (q : t₀.Push c₀ Y E)
    (h : c₁.IsComposite c c₀) {p₁ : (t.trans h' t₀ l hl).Push c₁ Z E} (hp : p.trans h q = p₁)
    (p₀ : t₀.Push c₀ Z₀ E) {J : Type u} [Fintype J] (F : J → FramedPoint E.right)
    (hF : AreApart fun i => (F i).point) {n : J → ℕ}
    (hz₁ : (t.sec.pullback (X ◁ (algSpec (.of k)).map
      (inv (t₀.base ≫ t.base) ≫ E.hom.map).op)).HasZeros fun i : Σ i, Fin (n i) => (F i.1).point)
    (hs₁ : ∀ i, (F i).HasOrder (H := H ⧸ P.borel) (AlgHom.id k _) (t.sec.pullback
      (X ◁ (algSpec (.of k)).map (inv (t₀.base ≫ t.base) ≫ E.hom.map).op)) (n i))
    (hz : (t₀.sec.pullback (X ◁ (algSpec (.of k)).map (inv t₀.base ≫ E.hom.map).op)).HasZeros
      fun i : Σ i, Fin (n i) => (F i.1).point)
    (hs : ∀ i, (F i).HasOrder (H := H ⧸ P.borel) (AlgHom.id k _)
      (t₀.sec.pullback (X ◁ (algSpec (.of k)).map (inv t₀.base ≫ E.hom.map).op)) (n i))
    {f : S ⟶ V₁.algebra} (hf₁ : f ≫ (t.trans h' t₀ l hl).base = r₁.base)
    (hf₀ : f ≫ t₀.base = r₀.base) {Q Q₀ : BunPoint X (hopfGroup k H)} {e : S ⟶ Q.algebra}
    {e₀ : S ⟶ Q₀.algebra} {w : (inducedFunctor X P.borelInclusion).obj Z.right ⟶ Q}
    {hw : (r₁.base ≫ Z.hom.map) ≫ w.map = e}
    {w₀ : (inducedFunctor X P.borelInclusion).obj Z₀.right ⟶ Q₀} [IsIso w₀.map]
    {hw₀ : (r₀.base ≫ Z₀.hom.map) ≫ w₀.map = e₀}
    {γ : restriction (p := s.partToBase) s.partToCurve Q e ⟶ restriction s.partToCurve Q₀ e₀}
    [IsIso γ.map] (hγ : (p₁.partArrow r₁ P.borelInclusion hf₁ ≫ restrictionMap s.partToCurve w hw) ≫
      γ = p₀.partArrow r₀ P.borelInclusion hf₀ ≫ restrictionMap s.partToCurve w₀ hw₀) :
    ∃ (K : J → FramedPoint Q) (u : J → LoopGroup k H Q.algebra),
      (∀ j, (K j).point = testHom (p₁.base ≫ w.map) ≫ (F j).point) ∧
      (∀ j, ∀ a ∈ P.radical, (u j).val.ofConv a = 0) ∧
      HasLoops γ K (fun j => (DiscChange.ofUnit γ.map 1).loops H
        ((constantLoop k H Q.algebra (P.loopPoint (n j • (ν₁ - ν₀))))⁻¹ * u j)) ∧
      ((∀ j, u j ∈ (ArcGroup.toLoopGroup k H Q.algebra).range) →
        ∃ m : Y ⟶ Z₀, m.right.map ≫ w₀.map = p.base ≫ w.map ≫ γ.map ∧ q.baseChange m = p₀) := by
  have hinj := P.productHom_injective (P.injective_torus_radical hH)
  have : Algebra.FinitePresentation k (H ⧸ P.borel) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : IsIso (t.trans h' t₀ l hl).base := inferInstanceAs (IsIso (t₀.base ≫ t.base))
  have σ i := nonempty_pointSection_of_push hH hr hc₁' p₁ (F i)
    ((hs₁ i).push (t := t.trans h' t₀ l hl) p₁.map_comp_base)
  have σ₀ i := nonempty_pointSection_of_push hH hr hc₀' p₀ (F i) ((hs i).push p₀.map_comp_base)
  obtain ⟨a, a₀, g, g₀, ha, ha₀, hg, hg₀, hm⟩ := p.exists_hasClass_pair hc₀' hc₀ q h hp p₀ F hF hz₁
    hs₁ hz hs hcν₁ hcν₀ (fun i => (σ i).some) (fun i => (σ₀ i).some)
  have h₁ : HasLoops (p₁.partArrow r₁ P.borelInclusion hf₁)
      (fun i => (F i).induced P.borelInclusion) fun j => Points.comap (borelMap P)
        (ArcGroup.toLoopGroup k (H ⧸ P.borel) Z.right.algebra (g j)) *
          constantLoop k H Z.right.algebra (P.loopPoint (n j • ν₁)) := by
    refine p₁.hasLoops_induced r₁ P.borelInclusion rfl
      (MapOver.lift_hom_fst _ _ _ (familyPullbackMap_toCurve _ _ _)) ha fun i => ?_
    exact hasClass_induced_borel hev htor (hg i)
  have h₀ : HasLoops (p₀.partArrow r₀ P.borelInclusion hf₀)
      (fun i => (F i).induced P.borelInclusion) fun j => Points.comap (borelMap P)
        (ArcGroup.toLoopGroup k (H ⧸ P.borel) Z₀.right.algebra (g₀ j)) *
          constantLoop k H Z₀.right.algebra (P.loopPoint (n j • ν₀)) := by
    refine p₀.hasLoops_induced r₀ P.borelInclusion rfl
      (MapOver.lift_hom_fst _ _ _ (familyPullbackMap_toCurve _ _ _)) ha₀ fun i => ?_
    exact hasClass_induced_borel hev htor (hg₀ i)
  obtain ⟨K, u, hK, hu, hl, hl'⟩ := exists_radical_hasLoops hev htor hinj hr hγ h₁ h₀
  refine ⟨K, u, hK, hu, hl, fun hu' => ?_⟩
  let ι₀ : Z₀.right.algebra ≅ Q₀.algebra := @asIso _ _ _ _ w₀.map ‹IsIso w₀.map›
  let δ : Z.right.algebra ⟶ Q₀.algebra := w.map ≫ γ.map
  have e₁ : p₁.base ≫ δ = p₀.base ≫ ι₀.hom :=
    (Category.assoc _ _ _).symm.trans (congrArg PartialBundle.Hom.map hγ)
  obtain ⟨m, hm, hm'⟩ := hm (δ ≫ ι₀.inv)
    ((Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq ι₀).2 e₁)) fun j =>
      (Functor.map_comp_apply _ δ ι₀.inv _).trans ((congrArg _ (hl' j (hu' j))).trans
        (Functor.map_hom_inv'_apply _ ι₀ _))
  exact ⟨m, (Iso.eq_comp_inv ι₀).1 (hm.trans (Category.assoc _ _ _).symm), hm'⟩

end SatakeTheory.MainEquivalence

end
