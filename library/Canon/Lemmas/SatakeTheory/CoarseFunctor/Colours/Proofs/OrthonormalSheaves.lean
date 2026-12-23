import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.ProductWeights
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.OrthonormalTwists
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.SplitSheaves
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.ExteriorInvariants

/-!
# Weights from orthonormal sheaves

Let `B` be a perfect stack and let `x l` be sheaves on `B` with duals `y l`.  Suppose that the
complex of global sections of `x l ⊗ y l` is the ground field and that `x l ⊗ y m` has no global
sections for `l ≠ m`, as for the irreducible representations of a reductive group.  By base change
and the projection formula sheaves on a product `B × D` then split into weights, the twists of the
sheaves on `D` by the `x l`, as soon as these twists detect zero.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.10.

## Main results

* `SatakeTheory.CoarseFunctor.hasWeights_of_exactPairing`: the weights.
* `SatakeTheory.CoarseFunctor.isZero_of_splitsProducts`: sums that split products detect zero.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  DerivedGeometry DerivedGeometry.Prestack InfinityCat.Operators InfinityFoundations
  LanglandsSpectral SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {B D : Prestack k}

section Weights

variable {L : Type*}

/-- It is enough to know the weights on products themselves. -/
theorem hasWeights_of_prod {c : L → SheafClasses B}
    (h : ∀ D, HasWeightsAlong (prod.snd B D) fun l => pullbackClass (prod.fst B D) (c l)) :
    HasWeights B c := fun Y D q p hqp => by
  have := (hasWeightsAlong_of_isPointwiseEquivalence (L := Unit) hqp).comp (h D)
  rw [Prestack.prod.lift_snd] at this
  exact this.reindex (Equiv.prodPUnit L).symm fun l => by
    rw [mul_one, pullbackClass_pullbackClass, Prestack.prod.lift_fst]
    rfl

variable (hB : IsPerfectArtinStack B) {R₀ : sheafColours B ⥤ sheafColours (point k)}
  (adj₀ : colourPullback (toPoint B) ⊣ R₀)

include hB adj₀

/-- **Base change**: if the ground field is the complex of global sections of a sheaf on `B`, then
its pullback to `B × D` has the structure sheaf of `D` as pushforward. -/
theorem nonempty_iso_pushforward_prodFst {F : sheafColours B}
    (e : 𝟙_ (sheafColours (point k)) ≅ R₀.obj F) {R : sheafColours (prod B D) ⥤ sheafColours D}
    (adj : colourPullback (prod.snd B D) ⊣ R) :
    Nonempty (𝟙_ (sheafColours D) ≅ R.obj ((colourPullback (prod.fst B D)).obj F)) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  let P := colourPullback (toPoint B)
  let v : 𝟙_ (sheafColours B) ⟶ F := ε P ≫ (adj₀.homEquiv _ _).symm e.hom
  have hv : IsIso (adj₀.homEquiv _ _ (η P ≫ v)) := by
    rw [← Category.assoc, Functor.Monoidal.η_ε, Category.id_comp, Equiv.apply_symm_apply]
    infer_instance
  obtain ⟨h⟩ := nonempty_isColimit_exteriorSections (hq := hq) hB adj₀ adj (A := PUnit)
    (v := fun _ => v) ⟨Cofan.isColimitMkOfUnique (@asIso _ _ _ _ _ hv) PUnit⟩ (𝟙_ _)
  exact ⟨@asIso _ _ _ _ _ (isIso_of_isColimit_cofan h) ≪≫
    R.mapIso (whiskerRightIso (Functor.Monoidal.εIso _).symm _ ≪≫ λ_ _)⟩

/-- **Weights from orthonormal sheaves** on a perfect stack. -/
theorem hasWeights_of_exactPairing {x y : L → sheafColours B}
    (p : ∀ l, Nonempty (ExactPairing (x l) (y l)))
    (h₁ : ∀ l, Nonempty (𝟙_ (sheafColours (point k)) ≅ R₀.obj (x l ⊗ y l)))
    (h₀ : ∀ {i j}, i ≠ j → IsZero (R₀.obj (x j ⊗ y i)))
    (hd : ∀ D (W : sheafColours (prod B D)), (∀ l M, Subsingleton
      ((colourPullback (prod.snd B D)).obj M ⊗ (colourPullback (prod.fst B D)).obj (x l) ⟶ W)) →
        IsZero W) :
    HasWeights B fun l => toSkeleton (x l) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  refine hasWeights_of_prod fun D o ho => ?_
  obtain ⟨S, a, hS⟩ := exists_projectionFormula_prodSnd (hq := hq) hB D
  obtain ⟨R, ⟨adj'⟩, -⟩ := exists_adjunction_homotopyColours (C := qcohMonoidal hq D)
    (D := qcohMonoidal hq (prod B D)) (isSymMonFunctor_pullback hq (prod.snd B D)) a
  let adj : colourPullback (prod.snd B D) ⊣ R := adj'
  let P := colourPullback (prod.fst B D)
  refine (isSplitFamily_of_exactPairing (x := fun l => P.obj (x l)) (y := fun l => P.obj (y l)) adj
    (fun M X => InfinityCat.Operators.isIso_projectionMap (C := qcohMonoidal hq D)
      (D := qcohMonoidal hq (prod B D)) (isSymMonFunctor_pullback hq (prod.snd B D)) a hS adj' M X)
    (fun M _ hZ => RK1.isZero_tensor_qcoh hq M hZ)
    (fun l => ⟨let _ := (p l).some; Functor.Monoidal.mapExactPairing P (x l) (y l)⟩)
    (fun l => ?_) (fun {i j} hij => ?_) (hd D)).of_iso fun l => ?_
  · obtain ⟨e⟩ := h₁ l
    obtain ⟨i⟩ := nonempty_iso_pushforward_prodFst hB adj₀ e adj
    exact ⟨i ≪≫ R.mapIso (Functor.Monoidal.μIso P (x l) (y l)).symm⟩
  · have := hasZeroObject_sheafColours D
    refine RK1.isZero_of_forall_subsingleton fun M => ?_
    exact (adj.homEquiv _ _).subsingleton_congr.1 (((Iso.refl _).homCongr
      (whiskerRightIso (Functor.Monoidal.εIso _).symm _ ≪≫ λ_ _ ≪≫
        (Functor.Monoidal.μIso P (x j) (y i)).symm)).subsingleton_congr.1
      (subsingleton_hom_exterior (hq := hq) adj₀ hB (h₀ hij) (𝟙_ _) M))
  · obtain ⟨i⟩ : Nonempty (P.obj (x l) ≅ o l) := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
      ((toSkeleton_colourPullback _ _).trans (ho l).symm)
    exact ⟨Functor.isoWhiskerLeft _ ((curriedTensor _).flip.mapIso i)⟩

end Weights

/-- **Sums that split products detect zero**: if every sheaf on a product with `B` is a retract of a
twist of a pullback by a sum of sheaves `x j`, the twists of pullbacks by the `x j` detect zero. -/
theorem isZero_of_splitsProducts {J : Type u} {x : J → sheafColours B} {c : Cofan x}
    (hc : IsColimit c) (h : SplitsProducts B (toSkeleton c.pt)) {W : sheafColours (prod B D)}
    (hW : ∀ j M, Subsingleton
      ((colourPullback (prod.snd B D)).obj M ⊗ (colourPullback (prod.fst B D)).obj (x j) ⟶ W)) :
    IsZero W := by
  have := quasicategory_dgAlgebra k
  let hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨d, hd⟩ := h (prod.fst B D) (prod.snd B D) (by
    rw [show prod.lift (prod.fst B D) (prod.snd B D) = 𝟙 _ from
      Prestack.prod.hom_ext (by rw [Prestack.prod.lift_fst, Category.id_comp])
        (by rw [Prestack.prod.lift_snd, Category.id_comp])]
    exact isPointwiseEquivalence_id _) W
  obtain ⟨N, rfl⟩ : ∃ N : sheafColours D, toSkeleton N = d := Quotient.exists_rep d
  rw [← toSkeleton_colourPullback, ← toSkeleton_colourPullback, ← Skeleton.toSkeleton_tensorObj,
    isRetractOfClass_toSkeleton] at hd
  obtain ⟨r⟩ := hd
  let P := colourPullback (prod.fst B D)
  let M := (colourPullback (prod.snd B D)).obj N
  have : PreservesColimitsOfShape (Discrete J) (tensorLeft M) :=
    preservesCoproducts_tensorLeft (hq := hq) M J
  have : PreservesColimitsOfShape (Discrete J) P :=
    preservesCoproducts_pullbackColourMap (hq := hq) (prod.fst B D) J
  have := hasZeroObject_sheafColours (prod B D)
  let _ := HasZeroObject.zeroMorphismsOfZeroObject (C := sheafColours (prod B D))
  have hr : r.r = 0 := (isColimitOfPreserves (P ⋙ tensorLeft M) hc).hom_ext fun j =>
    (hW j.as N).elim _ _
  exact (IsZero.iff_id_eq_zero W).2 (by rw [← r.retract, hr, comp_zero])

end SatakeTheory.CoarseFunctor

end
