import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.AddedPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.FramedRetract

/-!
# Sheaves near the subsets that contain a point come from framed bundles

Let `x` be a point of a curve and `M` a sheaf on the pairs of a finite subset of the curve and a
bundle near it, for a connected reductive group.  Restricted to the subsets that contain `x`, it is
a direct summand of its sections over the extensions of a bundle to `x` with a frame at `x`, since
there a bundle has only one extension.

## Main results

* `SatakeTheory.CoarseFunctor.FramedFamily.withPointIso`: the union with a point that the subsets
  contain.
* `SatakeTheory.CoarseFunctor.FramedFamily.nonempty_retract_restriction`: the direct summand.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor

open FramedFamily

section

variable {k : Type u} [Field k] {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {x : (Prestack.algebraPoints X).sections}

/-- The union of subsets that contain the point with this point is the family itself. -/
def FramedFamily.withPointIso (A : FramedFamily x) : (withPoint x A.obj).obj ≅ A.obj where
  hom := SubsetFamily.union.snd
  inv := SubsetFamily.union.lift (toPoint A).hom (𝟙 _)

theorem FramedFamily.withPointIso_toSubsets (A : FramedFamily x) :
    A.withPointIso.hom ≫ toSubsets A.obj = toSubsets (withPoint x A.obj).obj := by
  refine SubsetFamily.Hom.ext ?_
  ext R n
  exact Subtype.ext (Subtype.ext (Set.union_eq_self_of_subset_left
    (Set.singleton_subset_iff.2 (A.property R n.2))).symm)

end

section

variable {k : Type u} [Field k] [CharZero k] {Y Z Z' : Prestack k}

/-- Couniversal arrows along a map that is followed by an isomorphism. -/
theorem exists_couniversal_of_isIso (f : Y ⟶ Z) (e : Z ⟶ Z') [IsIso e] {M : qcohHo.obj (op Z')}
    {V : qcohHo.obj (op Y)} (ε : (sheafPullback (f ≫ e)).obj M ⟶ V)
    (hε : ∀ T, Function.Bijective fun φ : T ⟶ M => (sheafPullback (f ≫ e)).map φ ≫ ε) :
    ∃ ε' : (sheafPullback f).obj ((sheafPullback e).obj M) ⟶ V,
      ∀ T, Function.Bijective fun φ : T ⟶ (sheafPullback e).obj M =>
        (sheafPullback f).map φ ≫ ε' := by
  have := isEquivalence_sheafPullback_of_isIso e
  have key : ∀ F, F = sheafPullback e ⋙ sheafPullback f → ∀ ε : F.obj M ⟶ V,
      (∀ T, Function.Bijective fun φ : T ⟶ M => F.map φ ≫ ε) →
        ∃ ε' : (sheafPullback f).obj ((sheafPullback e).obj M) ⟶ V,
          ∀ T, Function.Bijective fun φ : T ⟶ (sheafPullback e).obj M =>
            (sheafPullback f).map φ ≫ ε' := by
    rintro _ rfl ε hε
    refine ⟨ε, fun T => ?_⟩
    let i := (sheafPullback e).objObjPreimageIso T
    have h : Function.Bijective fun φ : (sheafPullback e).objPreimage T ⟶ M =>
        i.inv ≫ (sheafPullback e).map φ :=
      i.homFromEquiv.bijective.comp
        ((Functor.FullyFaithful.ofFullyFaithful (sheafPullback e)).map_bijective _ _)
    refine (Function.Bijective.of_comp_iff _ h).1 ?_
    have h' : (fun φ : T ⟶ (sheafPullback e).obj M => (sheafPullback f).map φ ≫ ε) ∘
        (fun φ : (sheafPullback e).objPreimage T ⟶ M => i.inv ≫ (sheafPullback e).map φ) =
        fun φ => (sheafPullback f).map i.inv ≫
          (sheafPullback e ⋙ sheafPullback f).map φ ≫ ε := by
      ext φ
      simp
    rw [h']
    exact ((sheafPullback f).mapIso i).homFromEquiv.bijective.comp (hε _)
  exact key _ (sheafPullback_comp _ _) ε hε

end

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {B : Prestack k} {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)

include hH hη

/-- Near subsets that contain a point every sheaf is a direct summand of one that classifies maps to
its pullback to framed bundles. -/
theorem FramedFamily.nonempty_retract_of_mem
    {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    (x : (Prestack.algebraPoints X).sections) (A : FramedFamily x) {R : Prestack k}
    (a : (spreads X B).obj (.ofKind ⊤) ⟶ R) {M : qcohHo.obj (op R)}
    {L : qcohHo.obj (op ((spreads X B).obj A.obj))}
    {ε : (sheafPullback (forgetPoint x _ (pointSlice.leftFibrations_points B
        (η.left.app _ (trivialTorsor k H))) A.obj)).obj L ⟶
      (sheafPullback ((framedSpreads x _ _).map (toAll (withPoint x A.obj)))).obj
        ((sheafPullback (forgetAll x _ _ ≫ a)).obj M)}
    (hε : ∀ T, Function.Bijective fun φ : T ⟶ L => (sheafPullback _).map φ ≫ ε) :
    Nonempty (Retract ((sheafPullback ((spreads X B).map (toSubsets A.obj) ≫ a)).obj M) L) := by
  have w : (spreads X B).map (SubsetFamily.union.snd : (withPoint x A.obj).obj ⟶ A.obj) ≫
      (spreads X B).map (toSubsets A.obj) ≫ a =
      (spreads X B).map (toSubsets (withPoint x A.obj).obj) ≫ a := by
    rw [← A.withPointIso_toSubsets, Functor.map_comp, Category.assoc]
    rfl
  have hi : IsIso ((spreads X B).map (SubsetFamily.union.snd : (withPoint x A.obj).obj ⟶ A.obj)) :=
    ((spreads X B).mapIso A.withPointIso).isIso_hom
  have := isEquivalence_sheafPullback_of_isIso ((spreads X B).map
    (SubsetFamily.union.snd : (withPoint x A.obj).obj ⟶ A.obj))
  have e := Functor.congr_obj ((sheafPullback_comp _ _).symm.trans (congrArg sheafPullback w)) M
  refine nonempty_retract_framedSections hH hη x a (θ := eqToHom e) (fun T => ?_) hε
  exact (Iso.homToEquiv (eqToIso e)).bijective.comp
    ((Functor.FullyFaithful.ofFullyFaithful (sheafPullback _)).map_bijective _ _)

/-- **Near the subsets that contain a point every sheaf is a direct summand of sections over framed
bundles.**  Here `P` consists of the sections of the sheaf `M` over the extensions of a bundle to
the point with a frame. -/
theorem FramedFamily.nonempty_retract_restriction
    {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [IsProper X.hom]
    (x : (Prestack.algebraPoints X).sections) {R : Prestack k}
    (a : (spreads X B).obj (.ofKind ⊤) ⟶ R) [IsIso a] {M P : qcohHo.obj (op R)}
    {ε : (sheafPullback (forgetPoint x _ (pointSlice.leftFibrations_points B
        (η.left.app _ (trivialTorsor k H))) (.ofKind ⊤) ≫ a)).obj P ⟶
      (sheafPullback ((framedSpreads x _ _).map (toAll (withPoint x (.ofKind ⊤))))).obj
        ((sheafPullback (forgetAll x _ _ ≫ a)).obj M)}
    (hε : ∀ T, Function.Bijective fun φ : T ⟶ P => (sheafPullback _).map φ ≫ ε) :
    Nonempty (Retract ((sheafPullback ((spreads X B).map (toSubsets (all x).obj) ≫ a)).obj M)
      ((sheafPullback ((spreads X B).map (toSubsets (all x).obj) ≫ a)).obj P)) := by
  obtain ⟨ε', hε'⟩ := exists_couniversal_of_isIso _ a ε hε
  have hf : IsAdjointableMap (toSubsets (all x).obj) := .toKind (isAdjointable_all x) _
  have h := bijective_push_of_adjointable (hf.spreads B) (leftFibrations_spreads_map B _)
    (isPullback_forgetPoint x _ _ _ hf.subset) (map_withPointMap_forgetPoint x _ _ _) hε'
  have w : (framedSpreads x _ (pointSlice.leftFibrations_points B
      (η.left.app _ (trivialTorsor k H)))).map (withPointMap x (toSubsets (all x).obj)) ≫
        (framedSpreads x _ _).map (toAll (withPoint x (.ofKind ⊤))) =
      (framedSpreads x _ _).map (toAll (withPoint x (all x).obj)) :=
    ((framedSpreads x _ _).map_comp _ _).symm
  have e := Functor.congr_obj ((sheafPullback_comp _ _).symm.trans (congrArg sheafPullback w))
    ((sheafPullback (forgetAll x _ _ ≫ a)).obj M)
  have e' := Functor.congr_obj (sheafPullback_comp ((spreads X B).map (toSubsets (all x).obj)) a) P
  obtain ⟨r⟩ := nonempty_retract_of_mem hH hη x (all x) a
    (ε := (eqToHom _ ≫ (sheafPullback _).map ε') ≫ eqToHom e) fun T => by
      have h' := (show Function.Bijective (· ≫ eqToHom e) from
        (eqToIso e).homToEquiv.bijective).comp (h T)
      simp only [Function.comp_def, Category.assoc] at h'
      simpa only [Category.assoc] using h'
  exact ⟨r.trans (Retract.ofIso (eqToIso e'.symm))⟩

end SatakeTheory.CoarseFunctor

end
