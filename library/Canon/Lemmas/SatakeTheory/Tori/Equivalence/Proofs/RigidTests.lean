import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TestPushforwards

/-!
# Endomorphisms of pushforwards over the powers of a curve

Let `f` be a map from a reduced affine scheme of finite type to a perfect Artin stack `L` and `M` a
shift of the pushforward of the structure sheaf along `f`.  Let `T` be a power of the de Rham
prestack of a smooth proper connected curve.  Every endomorphism of the pullback of `M` to `L × T`
comes from an endomorphism of `M`: such endomorphisms are determined by their pullbacks along
`f` to points of the affine scheme, at one point of `T`.

## Main results

* `SatakeTheory.Tori.connectiveHo_of_affine`: pushforwards along `f` keep connective sheaves;
* `SatakeTheory.Tori.exists_map_prodFst_eq`: the endomorphisms;
* `SatakeTheory.Tori.exists_map_forgetTuple_eq`: the case of local systems.
-/

universe u

open CategoryTheory Opposite Simplicial SSet AlgebraicGeometry InfinityCat
open InfinityFoundations DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
open LanglandsSpectral LanglandsSpectral.RankOne MonoidalCategory

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {S L : Prestack k} {f : S ⟶ L}

/-- **Pushforwards from an affine** to a stack with affine diagonal keep connective sheaves. -/
theorem connectiveHo_of_affine (hL : HasAffineDiagonal L.proj) {x : S.points _⦋0⦌}
    (hx : IsStronglyInitial x) {E : qcohHo.obj (op L)} {M : qcohHo.obj (op S)}
    {a : (sheafPullback f).obj E ⟶ M}
    (ha : ∀ N, Function.Bijective fun φ : N ⟶ E => (sheafPullback f).map φ ≫ a)
    (hM : connectiveHo S M) : connectiveHo L E := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  let r := fibreProduct.snd (𝟙 L) f
  let i := pathReplacement.incl f
  have : (sheafPullback i).IsEquivalence := isEquivalence_qcohHo_map_incl f
  have hf : sheafPullback f = sheafPullback (pathReplacement.proj f) ⋙ sheafPullback i := by
    rw [← sheafPullback_comp, pathReplacement.incl_proj]
  have hr : sheafPullback r ⋙ sheafPullback i = 𝟭 _ := by
    rw [← sheafPullback_comp, pathReplacement.incl_snd, sheafPullback_id]
  have key : ∀ (F : qcohHo.obj (op L) ⥤ qcohHo.obj (op S))
      (_ : F = sheafPullback (pathReplacement.proj f) ⋙ sheafPullback i) (a : F.obj E ⟶ M)
      (_ : ∀ N, Function.Bijective fun φ : N ⟶ E => F.map φ ≫ a),
      ∃ b : (sheafPullback (pathReplacement.proj f)).obj E ⟶ (sheafPullback r).obj M,
        ∀ N, Function.Bijective fun φ : N ⟶ E =>
          (sheafPullback (pathReplacement.proj f)).map φ ≫ b := by
    rintro _ rfl a ha
    let j : (sheafPullback i).obj ((sheafPullback r).obj M) ≅ M := eqToIso (Functor.congr_obj hr M)
    obtain ⟨b, hb⟩ := (sheafPullback i).map_surjective (a ≫ j.inv)
    obtain rfl : a = (sheafPullback i).map b ≫ j.hom := by
      rw [hb, Category.assoc, j.inv_hom_id, Category.comp_id]
    exact ⟨b, (bijective_equivalence_comp_iff _ (sheafPullback i) j b).1 ha⟩
  obtain ⟨b, hb⟩ := key _ hf a ha
  exact connectiveHo_of_couniversal (pathReplacement.leftFibrations_dgPoints f)
    (Prestack.isAffineMorphism_pathReplacement_proj f (isEquivalence_toAnimated k) hL ⟨x, hx⟩) hb
      (connectiveHo_pullback r hM)

/-- An endomorphism of a value comes from the object, up to what a retraction sees. -/
theorem exists_map_eq_of_comp_eq_id {C D : Type*} [Category* C] [Category* D] {P : C ⥤ D}
    {I : D ⥤ C} (e : P ⋙ I = 𝟭 C) {M : C} (g : P.obj M ⟶ P.obj M) :
    ∃ h : M ⟶ M, I.map (P.map h) = I.map g := by
  have : (P ⋙ I).Full := by rw [e]; infer_instance
  exact (P ⋙ I).map_surjective (I.map g)

section

variable [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]

/-- **Morphisms to a pushforward of a shifted structure sheaf** from a shift of a connective sheaf
are determined at points. -/
theorem hom_ext_of_couniversal {P Z : Prestack k} {I : Type*} {y : I → (point k ⟶ P)}
    (h : IsDeterminedAt P y) {j : P ⟶ Z} {N E : qcohHo.obj (op Z)} {M : qcohHo.obj (op P)} {n : ℤ}
    (e : M⟦n⟧ ≅ Tori.unitSheaf P) {a : (sheafPullback j).obj E ⟶ M}
    (ha : ∀ N, Function.Bijective fun φ : N ⟶ E => (sheafPullback j).map φ ≫ a)
    (hN : connectiveHo Z (N⟦n⟧)) {φ ψ : N ⟶ E}
    (hφ : ∀ i, (sheafPullback (y i ≫ j)).map φ = (sheafPullback (y i ≫ j)).map ψ) : φ = ψ := by
  refine (ha N).1 ((shiftFunctor _ n).map_injective (h.eq_of_iso e ((connectiveHo P).prop_of_iso
    (((sheafPullback j).commShiftIso n).app N) (connectiveHo_pullback j hN)) fun i => ?_))
  refine (map_eq_iff_of_iso ((sheafPullback (y i)).commShiftIso n) _ _).2 (congrArg _ ?_)
  exact ((sheafPullback (y i)).map_comp _ a).trans ((congrArg (· ≫ (sheafPullback (y i)).map a)
    (map_sheafPullback_eq_of_comp rfl (hφ i))).trans ((sheafPullback (y i)).map_comp _ a).symm)

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left] {K : Type u} [Finite K] [Nonempty K]
  {A : CommAlgCat.{u} k} [Algebra.FiniteType k A] [IsReduced A]

/-- **Endomorphisms of pushforwards over the powers of a curve** come from endomorphisms of the
pushforwards. -/
theorem exists_map_prodFst_eq (hL : IsPerfectArtinStack L) {x : S.points _⦋0⦌}
    (hx : IsStronglyInitial x) (hA : S.proj.app _ x =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A))
    {M : qcohHo.obj (op L)} {n : ℤ} {u : (sheafPullback f).obj M ⟶ (Tori.unitSheaf S)⟦n⟧}
    (hu : ∀ N, Function.Bijective fun φ : N ⟶ M => (sheafPullback f).map φ ≫ u)
    (t : point k ⟶ tuplesDeRham X K)
    (g : (sheafPullback (prod.fst L (tuplesDeRham X K))).obj M ⟶
      (sheafPullback (prod.fst L (tuplesDeRham X K))).obj M) :
    ∃ h : M ⟶ M, (sheafPullback (prod.fst L (tuplesDeRham X K))).map h = g := by
  let T := tuplesDeRham X K
  let i := prod.lift (𝟙 L) (toPoint L ≫ t)
  have hi : sheafPullback (prod.fst L T) ⋙ sheafPullback i = 𝟭 _ := by
    rw [← sheafPullback_comp, prod.lift_fst, sheafPullback_id]
  obtain ⟨h, hg⟩ := exists_map_eq_of_comp_eq_id hi g
  have w : prod.map f (𝟙 T) ≫ prod.fst L T = prod.fst S T ≫ f := prod.map_fst _ _
  have h₁ := couniversal_of_isPullback (hasPerfectFibres_of_isStronglyInitial hL.1.2.1 hx f)
    (leftFibrations_points_prodFst L T) (isPullback_prodMap_fst f T) w rfl rfl
      (sheafPullback_square w.symm) u hu
  let e : ((Tori.unitSheaf S)⟦n⟧)⟦-n⟧ ≅ Tori.unitSheaf S :=
    (shiftFunctorCompIsoId _ n (-n) (by simp)).app (Tori.unitSheaf S)
  have hM : connectiveHo L (M⟦-n⟧) := connectiveHo_of_affine hL.1.2.1 hx
    (bijective_shift_of_couniversal (sheafPullback f) hu (-n))
    ((connectiveHo S).prop_of_iso e.symm (connectiveHo_unitSheaf S))
  have hd := (isDeterminedAt_of_isStronglyInitial hx hA).prod_tuplesDeRham X K
    (isDeterminedAt_tuplesDeRham t)
  refine ⟨h, hom_ext_of_couniversal hd
    ((((sheafPullback (prod.fst S T)).commShiftIso (-n)).app ((Tori.unitSheaf S)⟦n⟧)).symm ≪≫
      (sheafPullback (prod.fst S T)).mapIso e ≪≫ eqToIso (sheafPullback_unitSheaf _)) h₁
    ((connectiveHo (prod L T)).prop_of_iso
      (((sheafPullback (prod.fst L T)).commShiftIso (-n)).app M)
        (connectiveHo_pullback (prod.fst L T) hM)) fun s => ?_⟩
  have hs : prod.lift s t ≫ prod.map f (𝟙 T) = (s ≫ f) ≫ i := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.map_fst, Category.assoc, prod.lift_fst, Category.comp_id,
        ← Category.assoc, prod.lift_fst]
    · rw [Category.assoc, prod.map_snd, Category.assoc, prod.lift_snd, Category.comp_id,
        prod.lift_snd, ← Category.assoc, toPoint_ext ((s ≫ f) ≫ toPoint L) (𝟙 _),
        Category.id_comp]
  rw [hs, sheafPullback_comp]
  exact congrArg (sheafPullback (s ≫ f)).map hg

end

attribute [local instance] DivisionRing.toRatAlgebra hasShiftColours

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left] {K : Type u} [Finite K] [Nonempty K]
  {B : Prestack k} [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {A : CommAlgCat.{u} k} [Algebra.Smooth k A]

/-- **Endomorphisms of pushforwards from smooth algebras to local systems** over the powers of a
curve come from endomorphisms of the pushforwards. -/
theorem exists_map_forgetTuple_eq (hL : IsPerfectArtinStack (localSystems X B))
    {f : Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ A)) ⟶ localSystems X B}
    {S : ColoursQCoh hm _ ⥤ ColoursQCoh hm (localSystems X B)} (adj : pullbackColourMap hm f ⊣ S)
    {n : ℤ} {y : (QCoh (localSystems X B) : SSet.{u + 1}) _⦋0⦌}
    (i : (hoToColours hm _).obj (hoObj y) ≅ (S.obj (𝟙_ _))⟦n⟧) (t : point k ⟶ tuplesDeRham X K)
    (g : (sheafPullback (forgetTuple X B K)).obj (hoObj y) ⟶
      (sheafPullback (forgetTuple X B K)).obj (hoObj y)) :
    ∃ h : hoObj y ⟶ hoObj y, (sheafPullback (forgetTuple X B K)).map h = g := by
  obtain ⟨iH, _, _, _, _, _, -, -, -, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨w, hw, u, hu⟩ := exists_couniversal_of_colours adj i
  have : IsReduced A := Algebra.Smooth.isReduced_of_field k
  let U := Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ A))
  obtain ⟨e⟩ : Nonempty ((Tori.unitSheaf U)⟦n⟧ ≅ hoObj w) :=
    let _ : HasShift (hoFunctor.obj (QCoh U : SSet.{u + 1})) ℤ := iH _
    (isShift_iff (hψ _).choose (isStableCategory_qcoh _) n (structureSheaf _) _).1 hw
  exact exists_map_prodFst_eq hL (AffineOpenPoints.isStronglyInitial_identityPoint _)
    (Prestack.Spec.proj_identityPoint _) (f := f) (M := hoObj y) (n := n) (u := u ≫ e.inv)
    (fun N => (congrArg Function.Bijective (funext fun φ => Category.assoc _ _ _)).mp
      (e.symm.homToEquiv.bijective.comp (hu N))) t g

end SatakeTheory.Tori

end
