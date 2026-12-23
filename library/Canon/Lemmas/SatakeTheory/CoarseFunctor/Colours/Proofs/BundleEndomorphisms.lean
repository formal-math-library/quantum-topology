import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.StructureSheafMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.AffineCovers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.LinearForms
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.TestEndomorphisms

/-!
# Endomorphisms of pushforwards of vector bundles to the powers of a curve

Let `S` be an affine prestack, `N` a sheaf in one degree on `S` and `T` a power of the de Rham
prestack of a smooth proper connected curve over an algebraically closed field of characteristic
zero.  Maps from connective sheaves on `S × T` to the pullback of `N` are determined on the slice
over a point of `T`.  So the pushforward to `T` of the pullback of `N`, tensored with a sheaf that
has a connective dual, has no endomorphisms of negative degree, and an endomorphism is determined by
its pullback to a point of `T`.

## Main results

* `SatakeTheory.CoarseFunctor.eq_of_slice`: slices;
* `SatakeTheory.CoarseFunctor.endomorphisms_of_dualisable`: pushforwards.
-/

universe u

open CategoryTheory Opposite Simplicial SSet AlgebraicGeometry InfinityCat InfinityFoundations
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsTheory
  SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Arrows whose transposes agree after `J` agree after `Z`, in a square of functors with compatible
retractions. -/
theorem map_eq_of_retractions {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] {F : A ⥤ B} {G : A ⥤ C} {P : B ⥤ D} {Q : C ⥤ D} {J : D ⥤ B} {Z : C ⥤ A}
    (e₁ : G ⋙ Q = F ⋙ P) (e₂ : P ⋙ J = 𝟭 B) (e₃ : Q ⋙ J = Z ⋙ F) (e₄ : G ⋙ Z = 𝟭 A) {V : A} {W : B}
    {ε : F.obj V ⟶ W} (hε : ∀ N, Function.Injective fun φ : N ⟶ V => F.map φ ≫ ε) {E : C}
    {φ φ' : E ⟶ G.obj V}
    (h : J.map (Q.map φ ≫ eqToHom (Functor.congr_obj e₁ V) ≫ P.map ε) =
      J.map (Q.map φ' ≫ eqToHom (Functor.congr_obj e₁ V) ≫ P.map ε)) : Z.map φ = Z.map φ' := by
  have key (φ : E ⟶ G.obj V) : F.map (Z.map φ ≫ eqToHom (Functor.congr_obj e₄ V)) ≫ ε =
      eqToHom (Functor.congr_obj e₃ E).symm ≫
        J.map (Q.map φ ≫ eqToHom (Functor.congr_obj e₁ V) ≫ P.map ε) ≫
          eqToHom (Functor.congr_obj e₂ W) := by
    have h₃ := Functor.congr_hom e₃ φ
    have h₂ := Functor.congr_hom e₂ ε
    dsimp at h₃ h₂
    simp [h₃, h₂, eqToHom_map]
  rw [← cancel_mono (eqToHom (Functor.congr_obj e₄ V))]
  exact hε _ (by simp only [key, h])

/-- Maps from a suspension are maps to a desuspension. -/
theorem subsingleton_hom_of_shift {C : Type*} [Category* C] [HasShift C ℤ] {D Y : C}
    (h : Subsingleton (D ⟶ Y⟦(-1 : ℤ)⟧)) : Subsingleton (D⟦(1 : ℤ)⟧ ⟶ Y) :=
  ((Iso.refl _).homCongr
    ((shiftFunctorCompIsoId C (-1 : ℤ) 1 (by simp)).app Y)).subsingleton_congr.1
      (shiftFunctor C (1 : ℤ)).map_surjective.subsingleton

variable {k : Type u} [Field k] [CharZero k]

/-- A sheaf in one degree on an affine prestack has a module of global sections over the point, in
one degree, and its pullback to any product too. -/
theorem exists_couniversal_sections {S : Prestack k} {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (hw : IsStronglyInitial w) {N : qcohHo.obj (op S)}
    (hN : ∀ a, ∀ n : ℤ, n ≠ 0 → ((valueTuple S N.as.as w).obj a).toDGModule.HomologyVanishes n)
    (T : Prestack k) :
    ∃ (V : qcohHo.obj (op (point k))) (ε : (sheafPullback (toPoint S)).obj V ⟶ N),
      (∀ n : ℤ, n ≠ 0 → ∀ K : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌,
        IsShift (QCoh (point k) : SSet.{u + 1}) n (structureSheaf (point k)) K →
          Subsingleton ((hoObj K : qcohHo.obj (op (point k))) ⟶ V)) ∧
      (∀ M, Function.Bijective fun φ : M ⟶ V => (sheafPullback (toPoint S)).map φ ≫ ε) ∧
      ∀ M, Function.Bijective fun φ : M ⟶ (sheafPullback (toPoint T)).obj V =>
        (sheafPullback (prod.snd S T)).map φ ≫ eqToHom (CategoryTheory.Functor.congr_obj
          (sheafPullback_square (toPoint_ext (prod.fst S T ≫ toPoint S)
            (prod.snd S T ≫ toPoint T))).symm V) ≫ (sheafPullback (prod.fst S T)).map ε := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints (point k)
  have hS := leftFibrations_dgPointsMap (toPoint S) S.property
  obtain ⟨-, -, -, hP, -⟩ := exists_affinePushforward (toPoint S) hS
    (isAffineMorphism_dgPointsMap_of_isStronglyInitial (isEquivalence_toAnimated k)
      (isPerfectArtinStack_pointPrestack k).1.2.1 (toPoint S) hS
      ⟨_, (isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) S).isStronglyInitial_app hw⟩)
    (isStableCategory_qcoh _).quasicategory (isStableCategory_qcoh _).quasicategory
  obtain ⟨V, ε, hε, hε'⟩ := exists_couniversal_pushed hP
    (leftFibrations_dgPointsMap (toPoint T) T.property)
    (isPullback_dgPointsMap_of_points (isPullback_points_prodFst S T) (toPoint_ext _ _))
    (toPoint_ext (prod.fst S T ≫ toPoint S) (prod.snd S T ≫ toPoint T)) N
  refine ⟨V, ε, fun n hn K hK => ?_, hε, hε'⟩
  have h := isShift_underlyingPullback (toPoint S) hK
  rw [show (underlyingPullback (toPoint S)).app _ (structureSheaf (point k)) = structureSheaf S from
    Subtype.ext (pullback_structureSheaf _)] at h
  have : Subsingleton ((sheafPullback (toPoint S)).obj (hoObj K) ⟶ N) :=
    (subsingleton_hom_iff_homologyVanishes hw h (M := N.as.as)).2 fun a => hN a n hn
  exact (hε (hoObj K)).1.subsingleton

variable [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [iP : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [iZ : ∀ T : Prestack k, Limits.HasZeroObject (qcohHo.obj (op T))]
  [iA : ∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [iT : ∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
  (hψ : ∀ T : Prestack k,
    letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
    ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
      ∀ K : Pretriangulated.Triangle (qcohHo.obj (op T)),
        K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [ConnectedSpace X.left] {K : Type u} [Finite K] [Nonempty K]
  {S : Prestack k} {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)
  {N : qcohHo.obj (op S)}
  (hN : ∀ a, ∀ n : ℤ, n ≠ 0 → ((valueTuple S N.as.as w).obj a).toDGModule.HomologyVanishes n)

include hψ hw hN

/-- The pullback of a sheaf in one degree has no maps from suspensions of connective sheaves. -/
theorem subsingleton_hom_shift_pullback {D : qcohHo.obj (op (prod S (tuplesDeRham X K)))}
    (hD : connectiveHo _ D) :
    Subsingleton (D⟦(1 : ℤ)⟧ ⟶ (sheafPullback (prod.fst S (tuplesDeRham X K))).obj N) := by
  refine subsingleton_hom_of_shift (((Iso.refl D).homCongr (((sheafPullback
    (prod.fst S (tuplesDeRham X K))).commShiftIso (-1 : ℤ)).app N)).subsingleton_congr.1
      (isOrthogonalToConnective_sheafPullback_prodFst_tuplesDeRham X K
        ((isOrthogonalToConnective_iff_value hw).2 fun a n hn => ?_) D hD))
  let _ : HasShift (hoFunctor.obj (QCoh S : SSet.{u + 1})) ℤ := iH S
  exact (homologyVanishes_valueTuple_shift_iff (hψ S).choose N w (-1) n).2
    (fun a => hN a _ (by omega)) a

variable [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).IsTriangulated] [IsAlgClosed k]

/-- **Maps from a connective sheaf** on `S × T` to the pullback of a sheaf in one degree on `S` are
determined on the slice over a point of `T`. -/
theorem eq_of_slice {Z : qcohHo.obj (op (prod S (tuplesDeRham X K)))}
    (hZ : connectiveHo _ Z) (z : point k ⟶ tuplesDeRham X K)
    {f f' : Z ⟶ (sheafPullback (prod.fst S (tuplesDeRham X K))).obj N}
    (h : (sheafPullback (prod.lift (𝟙 S) (toPoint S ≫ z))).map f =
      (sheafPullback (prod.lift (𝟙 S) (toPoint S ≫ z))).map f') : f = f' := by
  obtain ⟨B, ε, hB, hε⟩ := exists_connective_cover (leftFibrations_dgPointsMap_prodSnd S _)
    (LanglandsTheory.isAffineMorphism_dgPointsMap_prodSnd hw _) hZ
  refine hε _ (fun D hD => subsingleton_hom_shift_pullback hψ hw hN hD) f f' ?_
  obtain ⟨V, η, hV, hη, hη'⟩ := exists_couniversal_sections hw hN (tuplesDeRham X K)
  obtain ⟨φ, hφ⟩ := (hη' B).2 (ε ≫ f)
  obtain ⟨φ', hφ'⟩ := (hη' B).2 (ε ≫ f')
  suffices φ = φ' by rw [← hφ, ← hφ', this]
  have e₁ : prod.lift (𝟙 S) (toPoint S ≫ z) ≫ prod.fst S (tuplesDeRham X K) = 𝟙 S :=
    prod.lift_fst _ _
  have e₂ : prod.lift (𝟙 S) (toPoint S ≫ z) ≫ prod.snd S (tuplesDeRham X K) = toPoint S ≫ z :=
    prod.lift_snd _ _
  have e₃ : z ≫ toPoint (tuplesDeRham X K) = 𝟙 _ := toPoint_ext _ _
  refine eq_of_constant hV (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X
    isUniversallyLeftAdjointable_projectiveLine K) (isDeterminedAt_tuplesDeRham z) hB
      (map_eq_of_retractions (sheafPullback_square (toPoint_ext _ _)).symm
        ((sheafPullback_comp _ _).symm.trans ((congrArg sheafPullback e₁).trans
          (sheafPullback_id _)))
        ((sheafPullback_comp _ _).symm.trans ((congrArg sheafPullback e₂).trans
          (sheafPullback_comp _ _)))
        ((sheafPullback_comp _ _).symm.trans ((congrArg sheafPullback e₃).trans
          (sheafPullback_id _)))
        (fun M => (hη M).1) ?_)
  refine (congrArg (sheafPullback (prod.lift (𝟙 S) (toPoint S ≫ z))).map hφ).trans
    (Eq.trans ?_ (congrArg (sheafPullback (prod.lift (𝟙 S) (toPoint S ≫ z))).map hφ').symm)
  rw [Functor.map_comp, Functor.map_comp, h]

/-- **Endomorphisms of pushforwards of vector bundles with coefficients**: there are none of
negative degree, and they are determined by their pullback to a point. -/
theorem endomorphisms_of_dualisable {c c' : SheafClasses (prod S (tuplesDeRham X K))}
    (hc : c ∈ connectiveClasses (prod S (tuplesDeRham X K)))
    (hc' : c' ∈ connectiveClasses (prod S (tuplesDeRham X K)))
    (adj : tensorClass c ⊣ tensorClass c')
    {E : qcohHo.obj (op (tuplesDeRham X K))}
    {a : (sheafPullback (prod.snd S (tuplesDeRham X K)) ⋙ tensorClass c).obj E ⟶
      (sheafPullback (prod.fst S (tuplesDeRham X K))).obj N}
    (ha : ∀ M, Function.Bijective fun f : M ⟶ E =>
      (sheafPullback (prod.snd S (tuplesDeRham X K)) ⋙ tensorClass c).map f ≫ a)
    (z : point k ⟶ tuplesDeRham X K) :
    (∀ m : ℤ, m < 0 → Subsingleton (E ⟶ E⟦m⟧)) ∧
      ∀ f f' : E ⟶ E, (sheafPullback z).map f = (sheafPullback z).map f' → f = f' := by
  have hE : connectiveHo _ E := by
    refine connectiveHo_of_couniversal (leftFibrations_dgPointsMap_prodSnd S _)
      (LanglandsTheory.isAffineMorphism_dgPointsMap_prodSnd hw _) (a := adj.homEquiv _ _ a)
      (fun M => ?_)
      (connectiveHo_tensorClass hc' (connectiveHo_pullback _ (connectiveHo_of_value hw
        fun a n hn => hN a n hn.ne)))
    exact (congrArg Function.Bijective (funext fun f => adj.homEquiv_naturality_left _ _)).mp
      ((adj.homEquiv _ _).bijective.comp (ha M))
  have hZ := connectiveHo_tensorClass hc (connectiveHo_pullback (prod.snd S (tuplesDeRham X K)) hE)
  refine ⟨fun m hm => ?_, fun f f' h => (ha E).1 (eq_of_slice hψ hw hN hZ z ?_)⟩
  · obtain ⟨_⟩ := exists_commShift_tensorClass hψ c
    exact subsingleton_hom_shift_of_couniversal
      (sheafPullback (prod.snd S (tuplesDeRham X K)) ⋙ tensorClass c) (Iso.refl _)
      (fun M => (ha M).1) ((((shiftFunctorAdd' _ (-m - 1) 1 (-m) (by omega)).app _).homCongr
        (Iso.refl _)).subsingleton_congr.2 (subsingleton_hom_shift_pullback hψ hw hN
          fun y a n hn => homologyVanishes_shift ⟨(hψ _).choose⟩ hZ (by omega) y a))
  · obtain ⟨θ⟩ := nonempty_line_comp_sheafPullback_iso (t := prod.lift (𝟙 S) (toPoint S ≫ z))
      (p := prod.snd S (tuplesDeRham X K)) (p₀ := toPoint S) (s := z) (prod.lift_snd _ _) c
    exact ((sheafPullback _).map_comp _ a).trans ((congrArg (· ≫ (sheafPullback _).map a)
      ((map_eq_iff_of_iso θ f f').2 (congrArg _ h))).trans ((sheafPullback _).map_comp _ a).symm)

end SatakeTheory.CoarseFunctor

end
