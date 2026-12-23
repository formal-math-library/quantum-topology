import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PowersOrthogonal
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.DeterminedAt

/-!
# Functions on products with powers of a curve are determined at points

If functions on `Y` are determined at a family of points and functions on `Z` at one point, then
functions on `Y × Z` are determined at the pairs, as soon as pullback from `Y` to `Y × Z` has
universal arrows which base change keeps and whose targets are connective for connective source.
This holds when `Z` is a power of the de Rham prestack of a smooth proper curve.

## Main results

* `SatakeTheory.Tori.IsDeterminedAt.prod`: products;
* `SatakeTheory.Tori.IsDeterminedAt.prod_tuplesDeRham`: products with powers of a curve.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {I : Type*} {Y Z S : Prestack k}

/-- Morphisms agree after two pullbacks when they agree after the pullback along the composite. -/
theorem map_sheafPullback_eq_of_comp {W : Prestack k} {f : W ⟶ Y} {g : Y ⟶ Z} {h : W ⟶ Z}
    (e : f ≫ g = h) {N O : qcohHo.obj (op Z)} {φ ψ : N ⟶ O}
    (hφ : (sheafPullback h).map φ = (sheafPullback h).map ψ) :
    (sheafPullback f).map ((sheafPullback g).map φ) =
      (sheafPullback f).map ((sheafPullback g).map ψ) := by
  rw [← e, sheafPullback_comp] at hφ
  exact hφ

omit [CharZero k] in
/-- The fibre of a product over a point of the first factor is the second factor. -/
theorem isPullback_points_lift_point (y : point k ⟶ Y) :
    IsPullback (Hom.points (prod.lift (toPoint Z ≫ y) (𝟙 Z))) (Hom.points (toPoint Z))
      (Hom.points (prod.fst Y Z)) (Hom.points y) := by
  have hB : IsPullback (Hom.points (prod.fst Y Z)) (Hom.points (prod.snd Y Z)) Y.proj Z.proj :=
    IsPullback.of_hasPullback _ _
  have e₁ : Hom.points (prod.lift (toPoint Z ≫ y) (𝟙 Z)) ≫ Hom.points (prod.snd Y Z) = 𝟙 _ :=
    congrArg (fun m : Z ⟶ Z => Hom.points m) (Prestack.prod.lift_snd _ _)
  have : IsIso (point k).proj := inferInstanceAs (IsIso (𝟙 _))
  refine (IsPullback.of_bot ?_ ?_ hB).flip
  · rw [e₁, Hom.points_proj]
    exact IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans (Category.id_comp _).symm⟩
  · exact (congrArg (fun m : Z ⟶ Y => Hom.points m)
      (Prestack.prod.lift_fst (toPoint Z ≫ y) (𝟙 Z))).symm

/-- **Functions on a product are determined at pairs of points.** -/
theorem IsDeterminedAt.prod {y : I → (point k ⟶ Y)} {z : point k ⟶ Z}
    (hY : IsDeterminedAt Y y) (hZ : IsDeterminedAt Z fun _ : Unit => z)
    (hT : IsUniversallyLeftAdjointable (prod.fst Y Z))
    (hU : ∀ (U : Prestack k) (w : (dgPoints U : SSet.{u + 1}) _⦋0⦌), IsStronglyInitial w →
      ∀ M : qcohHo.obj (op U), IsOrthogonalToConnective M →
        IsOrthogonalToConnective ((sheafPullback (prod.fst U Z)).obj M)) :
    IsDeterminedAt (Prestack.prod Y Z) fun i => prod.lift (y i) z := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  intro N hN φ ψ hφ
  obtain ⟨A, η, hη, -⟩ := hT.exists_isKeptUniversal (isEquivalence_toAnimated k) N
  have hA := connectiveHo_of_isUniversalArrowTo_prodFst hT
    (fun U ⟨w, hw⟩ _ _ _ hN' ha => connectiveHo_of_isUniversalArrowTo_pullback _ hw (hU U w hw)
      hN' ha) hN hη
  let e := eqToHom (sheafPullback_unitSheaf (prod.fst Y Z)).symm
  obtain ⟨α, hα⟩ := (hη (unitSheaf Y)).2 (φ ≫ e)
  obtain ⟨β, hβ⟩ := (hη (unitSheaf Y)).2 (ψ ≫ e)
  suffices α = β by
    rw [← cancel_mono e]
    exact hα.symm.trans ((congrArg (fun m => η ≫ (sheafPullback (prod.fst Y Z)).map m) this).trans
      hβ)
  refine hY A hA α β fun i => ?_
  let w := prod.lift (toPoint Z ≫ y i) (𝟙 Z)
  have hw : w ≫ prod.fst Y Z = toPoint Z ≫ y i := Prestack.prod.lift_fst _ _
  have hk : IsKeptUniversal hw η :=
    (hT.isLeftAdjointableAt_field (𝟙 _)).isKeptUniversal_of_isPullback
      (leftFibrations_points_prodFst Y Z) (isPullback_points_lift_point (y i)) hw hη
  refine (hk _).1 ?_
  have hz : z ≫ w = prod.lift (y i) z := by
    refine Prestack.prod.hom_ext ?_ ?_
    · rw [Category.assoc, hw, Prestack.prod.lift_fst, ← Category.assoc,
        hom_ext_point (z ≫ toPoint Z) (𝟙 _), Category.id_comp]
    · rw [Category.assoc, Prestack.prod.lift_snd, Prestack.prod.lift_snd, Category.comp_id]
  have key : (sheafPullback w).map φ = (sheafPullback w).map ψ :=
    hZ.eq_of_iso (eqToIso (sheafPullback_unitSheaf w)) (connectiveHo_pullback w hN) fun _ =>
      map_sheafPullback_eq_of_comp hz (hφ i)
  have hs (γ : A ⟶ unitSheaf Y) : ((sheafPullback w).map η ≫
      eqToHom (CategoryTheory.Functor.congr_obj (sheafPullback_square hw) A)) ≫
        (sheafPullback (toPoint Z)).map ((sheafPullback (y i)).map γ) =
      (sheafPullback w).map (η ≫ (sheafPullback (prod.fst Y Z)).map γ) ≫
        eqToHom (CategoryTheory.Functor.congr_obj (sheafPullback_square hw) (unitSheaf Y)) := by
    have := CategoryTheory.Functor.congr_hom (sheafPullback_square hw) γ
    simp only [Functor.comp_map] at this
    rw [Functor.map_comp, Category.assoc, Category.assoc, this]
    simp
  refine (hs α).trans (Eq.trans ?_ (hs β).symm)
  rw [show η ≫ (sheafPullback (prod.fst Y Z)).map α = φ ≫ e from hα,
    show η ≫ (sheafPullback (prod.fst Y Z)).map β = ψ ≫ e from hβ, Functor.map_comp,
    Functor.map_comp, key]

variable (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] (K : Type u) [Finite K]

/-- The projection from products with powers of the de Rham prestack of a proper scheme is
universally left adjointable. -/
theorem isUniversallyLeftAdjointable_prodFst_tuplesDeRham :
    IsUniversallyLeftAdjointable (prod.fst S (tuplesDeRham X K)) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exact (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X
    isUniversallyLeftAdjointable_projectiveLine K).of_isPullback (a := prod.snd S _)
      (g := toPoint S) (tuplesDeRham X K).property
      (IsPullback.of_hasPullback S.proj (tuplesDeRham X K).proj).flip

/-- **Functions on a product with a power of a curve are determined at pairs of points.** -/
theorem IsDeterminedAt.prod_tuplesDeRham [SmoothOfRelativeDimension 1 X.hom] [Nonempty X.left]
    [Nonempty K] {s : I → (point k ⟶ S)} (hS : IsDeterminedAt S s) {z : point k ⟶ tuplesDeRham X K}
    (hZ : IsDeterminedAt (tuplesDeRham X K) fun _ : Unit => z) :
    IsDeterminedAt (Prestack.prod S (tuplesDeRham X K)) fun i => prod.lift (s i) z :=
  hS.prod hZ (isUniversallyLeftAdjointable_prodFst_tuplesDeRham X K)
    fun _ _ _ _ hM => isOrthogonalToConnective_sheafPullback_prodFst_tuplesDeRham X K hM

end SatakeTheory.Tori

end
