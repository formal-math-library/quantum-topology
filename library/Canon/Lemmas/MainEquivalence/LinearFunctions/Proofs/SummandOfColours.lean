import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.LinearCoordinates
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.LocalSystems
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.PowersOverPoints
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.SumOfValues
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.SymmetricFunctions
import Canon.Lemmas.MainEquivalence.LinearFunctions.SymmetricSummand

/-!
# Functions on local systems with values in a linear quotient

Let an affine group act linearly on a vector space, and let `Z` be the quotient stack, over the
classifying stack of the group.  The functions on the local systems on a curve with values in `Z`
are a sheaf on the local systems of the group.  It is a direct summand of a sum of integrals: for
each number `m`, of the products of the values of the linear functions at `m` moving points.

The functions near finite subsets of the curve are the symmetric algebra of the linear functions,
and this is a direct summand of the tensor powers.

## Main results

* `MainEquivalence.exists_retract_functions`: families with linear coordinates.
* `MainEquivalence.IsAffineQuotient.exists_retract_functions`: linear quotients.
-/

universe u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory SatakeTheory.Tori
  SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence Functor.LaxMonoidal Functor.OplaxMonoidal
  InfinityCat SatakeTheory.DerivedFoundations BraidRep
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace MainEquivalence

attribute [local instance] additiveColours

variable {k : Type u} [Field k] [CharZero k]

/-- **The class of a tensor power.** -/
theorem toSkeleton_tensorPow {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    (M : C) (m : ℕ) : toSkeleton (tensorPow M m) = toSkeleton M ^ m := by
  induction m with
  | zero => rfl
  | succ m h =>
    rw [pow_succ', ← h]
    exact Skeleton.toSkeleton_tensorObj _ _

/-- Coproducts of sheaves exist. -/
theorem hasCoproducts_sheafColours (Y : Prestack k) : HasCoproducts.{u} (sheafColours Y) :=
  have := quasicategory_dgAlgebra k
  hasCoproductsColours (isCoCartesianFamily_moduleFamilyProj k) Y

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {B Z : Prestack k} {η₀ : classifyingPoints k H ⟶ B.obj}
  {f : Z ⟶ B}

/-- **Functions on local systems with values in a linear family** are a direct summand of
colours. -/
theorem exists_retract_functions (X : Over (Spec (CommRingCat.of k))) [GeometricallyConnected X.hom]
    [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] [Nonempty X.left]
    (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η₀)
    (hf : SSet.leftFibrations (Hom.points f)) (ha : IsAffineMorphism (Hom.points f))
    (hZ : IsDerivedStack Z.obj) {J : Type u} [Finite J] {N : sheafColours B}
    {α : (colourPullback f).obj N ⟶ 𝟙_ _} [HasCoproducts.{u} (sheafColours (localSystems X B))] :
    let p := pointSlice.toBase B (η₀.left.app _ (trivialTorsor k H))
    let g := strictPullback.fst p f hf
    ∀ {u : J → (𝟙_ _ ⟶ (colourPullback p).obj N)}, Nonempty (IsColimit (Cofan.mk _ u)) →
      (HasCoordinates (colourPullback g) fun j => ε (colourPullback g) ≫
        (colourPullback g).map (u j) ≫ restrictFunctions (strictPullback.condition p f hf).symm α) →
      ∀ {F : sheafColours (localSystems X B)}
        {φ : (colourPullback (localSystemsMap X f)).obj F ⟶ 𝟙_ _},
      (∀ M, Function.Bijective fun x : M ⟶ F => (colourPullback (localSystemsMap X f)).map x ≫ φ) →
      ∃ E : ℕ → sheafColours (localSystems X B),
        Nonempty (Retract F (∐ fun m : ULift.{u} ℕ => E m.down)) ∧ Nonempty (E 0 ≅ 𝟙_ _) ∧
        ∀ m, IsPushedClass (prod.fst _ (tuplesDeRham X (Labels.{u} m)))
          (valuesClass (universalMap X B) fun _ => toSkeleton N) (toSkeleton (E (m + 1))) := by
  intro p g u hu hc F φ hφ
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  -- functions near finite subsets
  obtain ⟨R, adj, -⟩ := exists_iso_tensorRight_of_affine hm (ranSpreadMap X f)
    (leftFibrations_ranSpreadMap X hf) (isAffineMorphism_ranSpreadMap X hf ha)
  have hβ (E) : Function.Bijective fun x : E ⟶ R.obj (𝟙_ _) =>
      (colourPullback (ranSpreadMap X f)).map x ≫ adj.counit.app (𝟙_ _) := by
    have h : (fun x : E ⟶ R.obj (𝟙_ _) => (colourPullback (ranSpreadMap X f)).map x ≫
        adj.counit.app (𝟙_ _)) = (adj.homEquiv E (𝟙_ _)).symm :=
      funext fun x => (adj.homEquiv_counit _ _ _).symm
    exact h ▸ (adj.homEquiv E (𝟙_ _)).symm.bijective
  obtain ⟨M, α', hM, hM'⟩ := exists_isSumOfValues X hf α
  obtain ⟨η, hη', -⟩ := exists_isUniversalArrowTo_functions X hf ha hβ hφ
  have (J : Type) (Y : Prestack k) : HasColimitsOfShape (Discrete J) (sheafColours Y) :=
    have := hasCoproducts_sheafColours Y
    hasColimitsOfShape_of_equivalence (Discrete.equivalence (Equiv.ulift.{u} (α := J)))
  obtain ⟨r⟩ := (isSymmetricAlgebra_of_isSumOfValues X hH hη hf ha hZ hu hc hβ hM).nonempty_retract
    fun n hn Y => isIso_nsmul_id_sheafColours hn Y
  -- their homology
  let q := prod.fst (localSystems X B) (ranSpace X)
  have : (colourPullback q).IsRightAdjoint :=
    isRightAdjoint_colourPullback hm (isUniversallyLeftAdjointable_prodFst_ranSpace X _)
  let a := Adjunction.ofIsRightAdjoint (colourPullback q)
  let E (m : ℕ) : sheafColours (localSystems X B) :=
    (colourPullback q).leftAdjoint.obj (tensorPow M m)
  have hE (m : ℕ) := a.isUniversalArrowTo_unit (tensorPow M m)
  have hE' (m : ℕ) : IsPushedClass q (toSkeleton M ^ m) (toSkeleton (E m)) :=
    ⟨_, _, _, hE m, toSkeleton_tensorPow M m, rfl⟩
  obtain ⟨r'⟩ := nonempty_retract_of_isUniversalArrowTo r hη' hE
  have hc (m : ℕ) : toSkeleton M ^ Fintype.card (Labels.{u} m) = toSkeleton M ^ (m + 1) := by simp
  obtain ⟨_, _⟩ := full_and_faithful_sheafPullback_prodFst_ranSpace X (localSystems X B)
  have := full_colourPullback q
  have := faithful_colourPullback q
  let j : ∐ E ≅ ∐ fun m : ULift.{u} ℕ => E m.down :=
    Sigma.whiskerEquiv (f := E) (g := fun m : ULift.{u} ℕ => E m.down) Equiv.ulift.symm
      fun m => Iso.refl (E m)
  exact ⟨E, ⟨r'.trans (Retract.ofIso j)⟩, ⟨(colourPullback q).leftAdjoint.mapIso
    (Functor.Monoidal.εIso (colourPullback q)) ≪≫ asIso (a.counit.app _)⟩, fun m =>
      (isPushedClass_pow_iff hM' (Labels.{u} m)).1 ((hc m).symm ▸ hE' (m + 1))⟩

/-- **Functions on local systems with values in a linear quotient** are a direct summand of
colours. -/
theorem IsAffineQuotient.exists_retract_functions (X : Over (Spec (CommRingCat.of k)))
    [GeometricallyConnected X.hom] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
    [Nonempty X.left] (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η₀)
    {J : Type} [Finite J] {c : AffineCoaction k H (MvPolynomial J k)}
    {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj}
    (h : IsAffineQuotient η₀ c ζ f) {V : Comod.{u, u, u} k H} {w : V ⟶ functionComodule c}
    {e : Module.Basis J k V.carrier} (he : ∀ j, w.1 (e j) = MvPolynomial.X j)
    (hw : ∀ w' : V ⟶ functionComodule c, ∃ a : k, w' = a • w) {N : sheafColours B}
    (hN : IsRepresentationClass η₀ (inDegreeZero V) (toSkeleton N))
    [HasCoproducts.{u} (sheafColours (localSystems X B))] {F : sheafColours (localSystems X B)}
    {φ : (colourPullback (localSystemsMap X f)).obj F ⟶ 𝟙_ _}
    (hφ : ∀ M, Function.Bijective fun x : M ⟶ F =>
      (colourPullback (localSystemsMap X f)).map x ≫ φ) :
    ∃ E : ℕ → sheafColours (localSystems X B),
      Nonempty (Retract F (∐ fun m : ULift.{u} ℕ => E m.down)) ∧ Nonempty (E 0 ≅ 𝟙_ _) ∧
      ∀ m, IsPushedClass (prod.fst _ (tuplesDeRham X (Labels.{u} m)))
        (valuesClass (universalMap X B) fun _ => toSkeleton N) (toSkeleton (E (m + 1))) := by
  obtain ⟨α, u, ⟨hu⟩, hx⟩ := h.exists_coordinates hη he hw hN
  exact MainEquivalence.exists_retract_functions X hH hη h.leftFibrations_points
    (h.isAffineMorphism hη) h.isUniversalMapTo.2.1 (J := ULift.{u} J) (u := u ∘ ULift.down)
    ⟨Cofan.isColimitEquivOfEquiv Equiv.ulift _ hu⟩ (hx.reindex Equiv.ulift) hφ

end MainEquivalence
