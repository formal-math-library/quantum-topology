import Canon.Lemmas.SatakeTheory.Unique.Lines.LineFactors
import Canon.Lemmas.SatakeTheory.Unique.Lines.Proofs.CrystalClasses

/-!
# Monoidal functors to half-twisted sheaves that differ by crystals on the curve

Crystals on the curve act on half-twisted sheaves over one step: the class of the result is the
product with the pullback to the local Hecke space.  So two monoidal functors from a semisimple
category to half-twisted sheaves, each of which takes a simple object to a value of the other one
times such a pullback, differ by invertible crystals on the curve, which multiply.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main definitions and results

* `SatakeTheory.LocalHecke.isAction_iff`: the action of crystals on the curve.
* `SatakeTheory.LocalHecke.exists_baseObjects`: the crystals on the curve as objects.
* `SatakeTheory.OneLabelFunctor.valueClass`: the class of a value.
* `SatakeTheory.OneLabelFunctor.exists_lineClasses`
-/

universe v₁ u₁ u

open CategoryTheory AlgebraicGeometry Opposite Limits DerivedGeometry DerivedGeometry.Prestack
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation (labelMap Label)
open scoped MonoidalCategory

noncomputable section

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))

/-- The points over an operation on colours with one label are those at its output, when at most one
of these colours is of Hecke kind. -/
theorem isBijectivePart_kindsMap {m : ℕ} {ε : Fin m → Bool} {κ : Bool}
    (hu : IsKindsMap ε (fun _ : Fin 1 => κ) fun _ => some 0)
    (hε : ∀ a b, ε a = true → ε b = true → a = b) :
    IsBijectivePart (toOutputPosition (kindsMap.{u + 1} _ hu)
      (alone (FactorisationColour.whole 0 κ))) :=
  Hecke.isBijectivePart_of_inputs (fun ha hb _ _ => hε _ _ ha.1 hb.1) (fun _ _ h => h)
    ⟨fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _,
      fun _ => ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ _⟩⟩ id
    (Set.Subset.antisymm FactorisationOperation.inputsBelow_subset fun _ ha =>
      ⟨ha.1, (0 : Fin 1), trivial, rfl, rfl⟩)

/-- The classes of crystals over a colour with one label. -/
@[reducible] def KindClasses (κ : Bool) : Type _ :=
  SheafClasses (positionPrestack (leftFibrations_localPoints hL) (ComposableArrows.mk₀
    (FactorisationOperad.single (FactorisationColour.whole.{u + 1} 0 κ))) (alone _))

/-- The point of the curve over a colour with one label. -/
@[reducible]
def kindCurve (κ : Bool) : positionPrestack (leftFibrations_localPoints hL) (ComposableArrows.mk₀
    (FactorisationOperad.single (FactorisationColour.whole.{u + 1} 0 κ))) (alone _) ⟶
      LanglandsStatement.schemeDeRham X :=
  toCurve hL (0 : Fin 1)

include hH hA in
/-- **The class of a product over one label** with at most one factor of Hecke kind. -/
theorem exists_isProduct_iff {m : ℕ} {ε : Fin m → Bool} {κ : Bool}
    (hu : IsKindsMap ε (fun _ : Fin 1 => κ) fun _ => some 0)
    (hε : ∀ a b, ε a = true → ε b = true → a = b) :
    ∃ T : ∀ a, KindClasses hL (ε a) → KindClasses hL κ,
      (∀ a s, T a (pullbackClass (kindCurve hL (ε a)) s) = pullbackClass (kindCurve hL κ) s) ∧
      ∀ (A : Fin m → TwistedHo k H X) (y : TwistedHo k H X)
        (hB : ∀ a, (twistedIndex k H X).obj (A a) =
          FactorisationOperad.single (FactorisationColour.whole 0 (ε a)))
        (hy : (twistedIndex k H X).obj y =
          FactorisationOperad.single (FactorisationColour.whole 0 κ)),
        IsProduct (twistedIndex k H X) ε κ A y ↔
          crystalClass hL hy (alone _) = ∏ a, T a (crystalClass hL (hB a) (alone _)) := by
  have ho := isBijectivePart_kindsMap hu hε
  obtain ⟨T, hT, hT'⟩ := exists_imageClass hL hH hA (f := kindsMap.{u + 1} _ hu)
    (κ := FactorisationColour.whole 0 κ) (fun _ => rfl) ho
    fun _ _ => Subsingleton.elim (α := Fin 1) _ _
  let e := MulEquiv.ofBijective _ (bijective_pullbackClass
    (isPointwiseEquivalence_pointTransport hL hH ho))
  have key := fun A y h hB hy => (e.eq_symm_apply.2 (hT A y h hB hy)).trans (map_prod e.symm _ _)
  refine ⟨fun a s => e.symm (T a s), fun a s => e.symm_apply_eq.2 (hT' a _ _ s),
    fun A y hB hy => ⟨fun h => key A y h.2 hB hy, fun h => ?_⟩⟩
  obtain ⟨z, hz⟩ := (hasTuples_automorphicFamily hH hA).exists_isImage (kindsMap _ hu) A hB
  obtain ⟨x, -, φ, -, hφ⟩ := id hz
  have hz' := IsHomLift.codomain_eq (twistedIndex k H X) (kindsMap _ hu) φ
  obtain ⟨i, hi⟩ := exists_iso_of_crystalClass_eq hL (c := alone (FactorisationColour.whole 0 κ))
    (fun _ => Subsingleton.elim (α := Fin 1) _ _) hz' hy ((key A z hz hB hz').trans h.symm)
  exact IsProduct.of_iso ⟨hu, hz⟩ i hi

include hH hA in
/-- An object over the base colour with the class of the structure sheaf is the unit. -/
theorem isBaseUnit_of_crystalClass {A : TwistedHo k H X} (hB : (twistedIndex k H X).obj A =
    FactorisationOperad.single (FactorisationColour.whole 0 false))
    (h : crystalClass hL hB (alone _) = 1) : IsBaseUnit (twistedIndex k H X) A := by
  obtain ⟨T, -, hT⟩ := exists_isProduct_iff hL hH hA (ε := ![]) (κ := false)
    ⟨by decide, by decide⟩ (by decide)
  exact (hT ![] A (fun i => i.elim0) hB).2 h

include hH hA in
/-- **Crystals on the curve act** on half-twisted sheaves over one step by their pullbacks. -/
theorem isAction_iff {A y z : TwistedHo k H X} (hB : (twistedIndex k H X).obj A =
      FactorisationOperad.single (FactorisationColour.whole 0 false))
    {c : SheafClasses (LanglandsStatement.schemeDeRham X)}
    (hc : crystalClass hL hB (alone _) = pullbackClass (kindCurve hL false) c)
    (hy : (twistedIndex k H X).obj y =
      FactorisationOperad.single (FactorisationColour.whole 0 true))
    (hz : (twistedIndex k H X).obj z =
      FactorisationOperad.single (FactorisationColour.whole 0 true)) :
    IsAction (twistedIndex k H X) A y z ↔ crystalClass hL hz (alone _) =
      pullbackClass (kindCurve hL true) c * crystalClass hL hy (alone _) := by
  obtain ⟨T, hT', hT⟩ := exists_isProduct_iff hL hH hA (ε := ![false, true]) (κ := true)
    ⟨by decide, by decide⟩ (by decide)
  have key : ∀ {A} c z hB hz, crystalClass hL hB (alone _) = pullbackClass (kindCurve hL false) c →
      (IsAction (twistedIndex k H X) A y z ↔ crystalClass hL hz (alone _) =
        pullbackClass (kindCurve hL true) c * T 1 (crystalClass hL hy (alone _))) :=
      fun {A} c z hB hz hc => by
    refine (hT ![A, y] z (Fin.forall_fin_two.2 ⟨hB, hy⟩) hz).trans (Eq.congr_right
      ((Fin.prod_univ_two _).trans ?_))
    exact congrArg (· * _) ((congrArg (T 0) hc).trans (hT' 0 c))
  obtain ⟨u, hu, huc⟩ := exists_crystalClass_eq (k := k) (H := H) (X := X) hL
    (κ := FactorisationColour.whole 0 false) rfl 1
  have h := (key 1 y hu hy (huc.trans (map_one _).symm)).1
    ((isBaseUnit_of_crystalClass hL hH hA hu huc).isAction (hasTuples_automorphicFamily hH hA) hy)
  rw [map_one, one_mul] at h
  rw [key c z hB hz hc, ← h]

include hH hA in
/-- There are objects over the base colour with one label for the classes on the curve, which
multiply as these classes. -/
theorem exists_baseObjects :
    ∃ a : SheafClasses (LanglandsStatement.schemeDeRham X) → TwistedHo k H X,
      IsBaseUnit (twistedIndex k H X) (a 1) ∧
      (∀ c d, IsBaseProduct (twistedIndex k H X) (a c) (a d) (a (c * d))) ∧
      ∀ c y z (hy : (twistedIndex k H X).obj y =
          FactorisationOperad.single (FactorisationColour.whole 0 true))
        (hz : (twistedIndex k H X).obj z =
          FactorisationOperad.single (FactorisationColour.whole 0 true)),
        IsAction (twistedIndex k H X) (a c) y z ↔
          crystalClass hL hz (alone _) =
            pullbackClass (kindCurve hL true) c * crystalClass hL hy (alone _) := by
  choose a ha hac using fun c => exists_crystalClass_eq (k := k) (H := H) (X := X) hL
    (κ := FactorisationColour.whole 0 false) rfl (pullbackClass (kindCurve hL false) c)
  refine ⟨a, isBaseUnit_of_crystalClass hL hH hA (ha 1) ((hac 1).trans (map_one _)),
    fun c d => ?_, fun c y z => isAction_iff hL hH hA (ha c) (hac c)⟩
  obtain ⟨T, hT', hT⟩ := exists_isProduct_iff hL hH hA (ε := ![false, false]) (κ := false)
    ⟨by decide, by decide⟩ (by decide)
  refine (hT ![a c, a d] (a (c * d)) (Fin.forall_fin_two.2 ⟨ha c, ha d⟩) (ha _)).2
    ((hac _).trans ((map_mul _ c d).trans ((Fin.prod_univ_two _).trans ?_).symm))
  exact congrArg₂ (· * ·) ((congrArg (T 0) (hac c)).trans (hT' 0 c))
    ((congrArg (T 1) (hac d)).trans (hT' 1 d))

end SatakeTheory.LocalHecke

namespace SatakeTheory.OneLabelFunctor

open LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {F G : OneLabelFunctor C (twistedIndex k H X)}

/-- The class of the crystal of a value. -/
@[reducible]
def valueClass (F : OneLabelFunctor C (twistedIndex k H X)) (V : C) : KindClasses hL true :=
  crystalClass hL (F.obj_eq V) (alone (FactorisationColour.whole.{u + 1} 0 true))

include hH hA in
/-- **Monoidal functors that differ by crystals on the curve on simple objects** differ by
invertible ones, which multiply. -/
theorem exists_lineClasses [Abelian C] (hG : G.IsFullyFaithful)
    (hsplit : ∀ {V W : C} (i : V ⟶ W) [Mono i], IsSplitMono i)
    (hsimple : ∀ V : C, ¬ IsZero V → ∃ (U : C) (i : U ⟶ V), Simple U ∧ Mono i)
    (K : Submonoid (SheafClasses (LanglandsStatement.schemeDeRham X)))
    (hFG : ∀ V : C, Simple V → ∃ c ∈ K, F.valueClass hL V =
      pullbackClass (kindCurve hL true) c * G.valueClass hL V)
    (hGF : ∀ V : C, Simple V → ∃ c ∈ K, G.valueClass hL V =
      pullbackClass (kindCurve hL true) c * F.valueClass hL V)
    (hu : ∀ V W : C, Simple V → Simple W → ∀ c ∈ K, G.valueClass hL W =
      pullbackClass (kindCurve hL true) c * G.valueClass hL V → c = 1) :
    ∃ l : C → SheafClasses (LanglandsStatement.schemeDeRham X),
      (∀ V : C, Simple V → l V ∈ K ∧ (∃ d ∈ K, l V * d = 1) ∧ F.valueClass hL V =
        pullbackClass (kindCurve hL true) (l V) * G.valueClass hL V) ∧
      ∀ U V W : C, Simple U → Simple V → Simple W → ∀ f : U ⟶ V ⊗ W, f ≠ 0 →
        l U = l V * l W := by
  obtain ⟨a, hone, hmul, ha⟩ := exists_baseObjects hL hH hA
  obtain ⟨l, hl, hl'⟩ := exists_lineFactors (F := F) (hasTuples_automorphicFamily hH hA) hG hsplit
    hsimple hone hmul K
    (fun V hV => (hFG V hV).imp fun c h => ⟨h.1, (ha c _ _ (G.obj_eq V) (F.obj_eq V)).2 h.2⟩)
    (fun V hV => (hGF V hV).imp fun c h => ⟨h.1, (ha c _ _ (F.obj_eq V) (G.obj_eq V)).2 h.2⟩)
    fun V W hV hW c hc h => hu V W hV hW c hc ((ha c _ _ (G.obj_eq V) (G.obj_eq W)).1 h)
  exact ⟨l, fun V hV => ⟨(hl V hV).1, (hl V hV).2.1, (ha _ _ _ (G.obj_eq V) (F.obj_eq V)).1
    (hl V hV).2.2⟩, hl'⟩

end SatakeTheory.OneLabelFunctor

end
