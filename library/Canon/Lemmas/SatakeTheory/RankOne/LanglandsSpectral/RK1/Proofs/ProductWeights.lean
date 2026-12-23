import Canon.Lemmas.InfinityCat.EquivalenceOfAdjunctionFamily
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.ProductDetect
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.Seesaw
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.WeightDecomposition.Proofs.LineBundleSections

/-!
# The weights split sheaves on a product with `pt/𝔾ₘ`

Let `D` be a perfect stack and `L` a generating line bundle on `pt/𝔾ₘ`.  Sheaves on `pt/𝔾ₘ × D`
are the families of sheaves on `D`, by the pushforwards of their twists by the powers of `L`:
these have pullback followed by the opposite twists as fully faithful left adjoints with
orthogonal images, and they detect.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.

## Main results

* `LanglandsSpectral.RK1.isEquivalence_pi_lift_twistedPushforward`: the splitting.
-/

universe w u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open InfinityFoundations DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open CategoryTheory.Limits (IsZero)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open SatakeTheory.RankOne

/-- Functors of stable infinity-categories that preserve small colimits and jointly detect zero
jointly detect invertible edges. -/
theorem isInvertibleEdge_of_forall_detect [UnivLE.{w, u}] {C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] {I : Type*} {r : I → (C ⟶ D)} (hC : IsStableCategory C)
    (hD : IsStableCategory D) (hco : SSet.IsCocomplete.{w} C)
    (hr : ∀ i, SSet.PreservesSmallColimits.{w} (r i))
    (h : ∀ c, (∀ i, IsZero ((hoFunctor.map (r i)).toFunctor.obj c)) → IsZero c) {x y : C _⦋0⦌}
    (e : SSet.Edge x y) (he : ∀ i, InfinityCat.IsInvertibleEdge (e.map (r i))) :
    InfinityCat.IsInvertibleEdge e := by
  obtain ⟨_, _, _, _, _, φ, -, hdC⟩ := exists_isTriangulated_hoFunctor C hC
  obtain ⟨_, _, _, _, _, ψ, -, hdD⟩ := exists_isTriangulated_hoFunctor D hD
  refine (isInvertibleEdge_iff_isIso_class e).2 ?_
  let f : @Quiver.Hom (hoFunctor.obj C) _ (hoObj x) (hoObj y) :=
    Truncated.HomotopyCategory.homMk e.toTruncated
  obtain ⟨Z, g, h', hT⟩ := Pretriangulated.distinguished_cocone_triangle f
  refine (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).1 (h _ fun i => ?_)
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits (hr i) hD.exists_zero φ ψ
    hC.exists_zero (hasColimitsOfShape_of_isCocomplete hco fun _ => inferInstance) hdC hdD
  exact (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _
    ((hoFunctor.map (r i)).toFunctor.map_distinguished _ hT)).2
      ((isInvertibleEdge_iff_isIso_class (e.map (r i))).1 (he i))

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

include hq in
/-- Tensoring kills zero objects. -/
theorem isZero_tensor_qcoh {Y : Prestack k}
    (A : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq Y)))
    {B : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq Y))} (hB : IsZero B) :
    IsZero (A ⊗ B) := by
  have : Quasicategory (underlyingSSet (qcohMonoidal hq Y)) :=
    (underlyingQCat (qcohMonoidal hq Y)).property
  obtain ⟨a, ⟨i⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hq Y) A
  obtain ⟨b, ⟨j⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hq Y) B
  obtain ⟨T, hT⟩ := exists_tensorProduct (qcohMonoidal hq Y)
  obtain ⟨e⟩ := nonempty_tensorRight_iso hT a
  have h₀ := (isStableCategory_qcoh Y).exists_zero
  have hb := isZeroVertex_app_of_preservesSmallColimits
    ((preservesColimitsInEachVariable_qcoh_of_field hq Y hT).1 a) h₀
    (isZeroVertex_of_isZero_objColour h₀ (hB.of_iso j))
  exact ((isZero_objColour hb).of_iso (e.app (hoObj b))).of_iso
    (β_ A B ≪≫ (j.symm ⊗ᵢ i.symm))

variable {Z D : Prestack k} {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
  {L₁ : (QCoh Z : SSet.{u + 1}) _⦋0⦌} {g : (SheafClasses Z)ˣ}

include hq in
/-- Pushforward to `D` kills the non-trivial powers. -/
theorem isZero_pushforward_pow (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    (hL : IsGeneratingLineBundle Z L₁) (hg : Units.val g = sheafClass L₁)
    (hD : IsPerfectArtinStack D)
    {G : underlyingQCat (qcohMonoidal hq (Prestack.prod Z D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
      (D := qcohMonoidal hq (Prestack.prod Z D))
      (isSymMonFunctor_pullback hq (Prestack.prod.snd Z D))) G)
    {d : ℤ} (hd : d ≠ 0) {M : (QCoh (Prestack.prod Z D) : SSet.{u + 1}) _⦋0⦌}
    (hM : sheafClass M = pullbackClass (Prestack.prod.fst Z D) (Units.val (g ^ d))) :
    IsZero (hoObj (G.hom.app _ M)) := by
  obtain ⟨g', hg', hpow⟩ := hL.1.exists_sheafClass_zpow
  obtain rfl : g' = g := Units.ext (hg'.trans hg.symm)
  obtain ⟨N, hN, hNd⟩ := hpow d
  have : Algebra.FiniteType k (AddMonoidAlgebra k ℤ) := inferInstance
  have hne : ¬ Nonempty (hoObj N ≅ hoObj (structureSheaf Z)) := fun he => hd (by
    refine LanglandsStatement.eq_zero_of_toSkeleton_zpow_eq_one hη (isSymmetricMonoidal_qcoh Z) hL
      (g := g') hg ?_
    exact hNd.symm.trans ((sheafClass_eq_iff.2 he).trans (sheafClass_structureSheaf Z)))
  have h := isZero_pushforward_pullback_fst hq hη hD adj (M := N)
    fun s => subsingleton_hom_pullback_toPoint_of_isLineBundle hη hN hne s
  obtain ⟨i⟩ : Nonempty (hoObj M ≅
      hoObj ((underlyingPullback (Prestack.prod.fst Z D)).app (op ⦋0⦌) N)) :=
    sheafClass_eq_iff.1 (hM.trans ((congrArg _ hNd.symm).trans (pullbackClass_sheafClass _ N)))
  obtain ⟨j⟩ := ZeroOnPoint.map_iso G.hom ⟨i⟩
  exact h.of_iso j

include hq in
/-- **The weights split sheaves on `pt/𝔾ₘ × D`.** -/
theorem isEquivalence_pi_lift_twistedPushforward
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    (hL : IsGeneratingLineBundle Z L₁) (hg : Units.val g = sheafClass L₁)
    (hD : IsPerfectArtinStack D)
    {G : underlyingQCat (qcohMonoidal hq (Prestack.prod Z D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
      (D := qcohMonoidal hq (Prestack.prod Z D))
      (isSymMonFunctor_pullback hq (Prestack.prod.snd Z D))) G)
    (hG : SSet.PreservesSmallColimits.{u} G.hom)
    {T : underlyingSSet (qcohMonoidal hq (Prestack.prod Z D)) ⊗
      underlyingSSet (qcohMonoidal hq (Prestack.prod Z D)) ⟶
        underlyingSSet (qcohMonoidal hq (Prestack.prod Z D))}
    (hT : (qcohMonoidal hq (Prestack.prod Z D)).IsTensorProduct T)
    (M : ℤ → (QCoh (Prestack.prod Z D) : SSet.{u + 1}) _⦋0⦌)
    (hM : ∀ d, sheafClass (M d) =
      pullbackClass (Prestack.prod.fst Z D) (Units.val (g ^ d))) :
    InfinityCat.IsEquivalence
      (Limits.Pi.lift fun d => (lift (𝟙 _) (SSet.const (M d)) ≫ T) ≫ G.hom) := by
  let Y := Prestack.prod Z D
  let CY := qcohMonoidal hq Y
  let CD := qcohMonoidal hq D
  have hQ : ∀ U : Prestack k, Quasicategory (QCoh U : SSet.{u + 1}) :=
    fun U => (underlyingQCat (qcohMonoidal hq U)).property
  have := hQ Y
  have := hQ D
  have := isEquivalence_underlyingToColours CY
  have := isEquivalence_underlyingToColours CD
  have hY := isPerfectArtinStack_prod_of_perfect (isPerfectArtinStack_classifyingStack hη) hD
  let r : ℤ → (underlyingQCat CY ⟶ underlyingQCat CD) := fun d =>
    ObjectProperty.homMk ((lift (𝟙 _) (SSet.const (M d)) ≫ T) ≫ G.hom)
  have hTc := fun d => (preservesColimitsInEachVariable_qcoh_of_field hq Y hT).1 (M d)
  have hrc : ∀ d, SSet.PreservesSmallColimits.{u} (r d).hom := fun d =>
    PresentableObj.preservesSmallColimits_comp (hTc d) hG
  have hU : ∀ {X}, IsZero X → IsZero ((underlyingToColours CD).obj X) := fun {X} h =>
    IsZero.of_full_of_faithful_of_isZero (underlyingToColours CD).inv _
      (h.of_iso ((underlyingToColours CD).asEquivalence.unitIso.app X).symm)
  -- the adjunction on monoidal homotopy categories
  obtain ⟨Γ, ⟨adjC⟩, ⟨er⟩⟩ := exists_adjunction_homotopyColours (C := CD) (D := CY)
    (isSymMonFunctor_pullback hq (Prestack.prod.snd Z D)) adj
  let F := pullbackColourMap hq (Prestack.prod.snd Z D)
  let adjF : F ⊣ Γ := adjC
  let o : ℤ → Colours (isOperatorCategory_homotopyIndex CY) := fun d => colourAt CY (M d)
  have := isIso_colourUnit_prodSnd hq hη adj adjF
  have hpf := satisfiesProjectionFormula_pullback hq (fun R => isSymmetricMonoidal_modProj R)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    (fun R K hK => isCompatibleWithColimitsOfShape_modProj R K hK) exists_adjunction_baseChange
    (Prestack.prod.snd Z D) hY hD adj
  have hmul : ∀ i j, toSkeleton (o i ⊗ o j) = toSkeleton (o (i + j)) := fun i j => by
    rw [Skeleton.toSkeleton_tensorObj]
    change sheafClass (M i) * sheafClass (M j) = sheafClass (M (i + j))
    rw [hM, hM, hM, ← map_mul, ← Units.val_mul, zpow_add]
  obtain ⟨t, ht, horth⟩ := CategoryTheory.Adjunction.exists_twisted adjF o
    (fun i j => CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (hmul i j))
    (CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ((hM 0).trans
      (by rw [zpow_zero, Units.val_one, map_one]; rfl)))
    (fun A B => isIso_projectionMap _ adj hpf adjF A B)
    (fun A _ hz => isZero_tensor_qcoh hq A hz)
    (fun i hi => by
      have h := hU (isZero_pushforward_pow hq hη hL hg hD adj hi (hM i))
      exact h.of_iso (er.app (hoObj (M i))))
  -- the right adjoints on homotopy categories
  let R := fun d => MonoidalCategory.tensorRight (o d) ⋙ Γ
  let L := fun d => F ⋙ MonoidalCategory.tensorRight (o (-d))
  let a : ∀ d, L d ⊣ R d := fun d =>
    (t (-d)).ofNatIsoRight (eqToIso (congrArg (fun i => MonoidalCategory.tensorRight (o i) ⋙ Γ)
      (neg_neg d)))
  have hLf : ∀ d, (L d).Full ∧ (L d).Faithful := fun d => by
    have := ht (-d)
    exact ⟨((t (-d)).fullyFaithfulLOfIsIsoUnit).full, ((t (-d)).fullyFaithfulLOfIsIsoUnit).faithful⟩
  let UY := underlyingToColours CY
  let UD := underlyingToColours CD
  have hcomm : ∀ d, Nonempty (UY ⋙ R d ≅ HoCat.functor (r d) ⋙ UD) := fun d => by
    obtain ⟨e⟩ := nonempty_tensorRight_iso hT (M d)
    exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e Γ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ er ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm) _⟩
  let l := fun d => UD ⋙ L d ⋙ UY.inv
  let e : ∀ d, l d ⋙ UY ≅ UD ⋙ L d := fun d =>
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft UD (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (L d) UY.asEquivalence.counitIso ≪≫ (L d).rightUnitor)
  let adjH : ∀ d, l d ⊣ HoCat.functor (r d) := fun d =>
    (a d).restrictFullyFaithful (Functor.FullyFaithful.ofFullyFaithful UD)
      (Functor.FullyFaithful.ofFullyFaithful UY) (e d).symm (hcomm d).some
  refine isEquivalence_pi_lift_of_adjunctions (r := r) adjH (isCocomplete_qcoh Y)
    (fun d K hK => (preservesSmallColimits_iff _).1 (hrc d) K hK) (fun d c => ?_)
    (fun i j hij c => ⟨?_⟩) fun e he => ?_
  · have := (hLf d).1
    have := (hLf d).2
    infer_instance
  · refine (IsZero.of_full_of_faithful_of_isZero UD _ ?_).isInitial
    refine ((horth (-i) (-j) (fun h => hij (neg_injective h)) (UD.obj c)).of_iso ?_)
    exact ((hcomm j).some.app _).symm ≪≫ (R j).mapIso ((e i).app c) ≪≫
      eqToIso (congrArg (fun d => Γ.obj (((L i).obj (UD.obj c)) ⊗ o d)) (neg_neg j).symm)
  · refine isInvertibleEdge_of_forall_detect (isStableCategory_qcoh Y) (isStableCategory_qcoh D)
      (isCocomplete_qcoh Y) hrc (fun c hc => ?_) e he
    refine IsZero.of_full_of_faithful_of_isZero UY c (isZero_of_forall_pushforward_twist hq hη hL
      hg hD adjF (o := o) (fun d => (hM d)) (UY.obj c) fun d => ?_)
    exact (hU (hc d)).of_iso ((hcomm d).some.app c)

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
