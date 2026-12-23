import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.DetectedUnit
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.PointTransform
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.TransformUnit

/-!
# Functors that keep transforms and the sheaf at a point

Let `W` be a perfect stack and let the transform of an invertible class on `W × D` be an
equivalence.  Let a functor of sheaves on `W` keep the sheaf at a point of `W` and restrictions of
the transform.  Then a universal morphism from the structure sheaf to its value kills no morphism of
degree minus one, if classes of degree two on `D` that vanish on given classifying stacks of `𝔾ₘ`
are detected by these restrictions.

See more: Laumon, *Transformation de Fourier généralisée*, Section 6.

## Main results

* `SatakeTheory.Tori.IsTransform.eq_zero_of_comp_universal`.
-/

universe u

open CategoryTheory Opposite SSet InfinityCat InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RK1 LanglandsStatement.RankOne
  ClassicalLanglands LanglandsTheory InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.Tori

/-- **Values of a right adjoint are represented** by the values of the left adjoint. -/
theorem exists_bijective_of_rightAdjoint {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {L : A ⥤ C} {Γ : C ⥤ A} (adj : L ⊣ Γ) {V : C ⥤ B} {S : B ⥤ A} [S.Full] [S.Faithful]
    (v : V ⋙ S ≅ Γ) {a : A} {e : B} (i : S.obj e ≅ a) : ∃ κ : e ⟶ V.obj (L.obj a),
      ∀ N, Function.Bijective fun w : L.obj a ⟶ N => κ ≫ V.map w := by
  obtain ⟨κ, hκ⟩ := S.map_surjective (i.hom ≫ adj.unit.app a ≫ v.inv.app (L.obj a))
  refine ⟨κ, fun N => (Function.Bijective.of_comp_iff' (f := S.map)
    ⟨S.map_injective, S.map_surjective⟩ _).1 ?_⟩
  refine Eq.mp (congrArg Function.Bijective (funext fun w => ?_))
    ((v.symm.app N).homToEquiv.bijective.comp
      (i.symm.homFromEquiv.bijective.comp (adj.homEquiv a N).bijective))
  have h := v.inv.naturality w
  simp only [Functor.comp_map] at h
  simp [hκ, h, Adjunction.homEquiv_unit]

section

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] {O : C}

/-- Endomorphisms of a shift are zero or invertible if those of the object are. -/
theorem isIso_of_ne_zero_shift [∀ n : ℤ, (shiftFunctor C n).Additive]
    (hO : ∀ v : O ⟶ O, v ≠ 0 → IsIso v) {n : ℤ} (x : O⟦n⟧ ⟶ O⟦n⟧) (hx : x ≠ 0) : IsIso x := by
  obtain ⟨y, rfl⟩ := (shiftFunctor C n).map_surjective x
  have := hO y fun h => hx (by rw [h, Functor.map_zero])
  infer_instance

/-- Generators of the morphisms from the shifts generate those of degree minus one. -/
theorem exists_eq_sum_shift {J : Type*} [Fintype J] {g : J → (O⟦(1 : ℤ)⟧ ⟶ O)}
    (hg : ∀ (n : ℕ) (f : O⟦(n : ℤ)⟧⟦(1 : ℤ)⟧ ⟶ O), ∃ x : J → (O⟦(n : ℤ)⟧ ⟶ O),
      f = ∑ j, (x j)⟦(1 : ℤ)⟧' ≫ g j) (v : O⟦(1 : ℤ)⟧ ⟶ O) :
    ∃ x : J → (O⟦(1 : ℤ)⟧ ⟶ O⟦(1 : ℤ)⟧), v = ∑ j, x j ≫ g j := by
  let s := shiftFunctorZero' C ((0 : ℕ) : ℤ) rfl
  obtain ⟨y, hy⟩ := hg 0 ((s.hom.app O)⟦(1 : ℤ)⟧' ≫ v)
  refine ⟨fun j => (shiftFunctor C (1 : ℤ)).map (s.inv.app O ≫ y j), ?_⟩
  rw [← cancel_epi ((shiftFunctor C (1 : ℤ)).map (s.hom.app O)), hy, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Functor.map_comp_assoc, s.hom_inv_id_app_assoc]

end

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves preadditive_hoSheaves
  hasShift_hoSheaves hasZeroObject_hoSheaves additive_shift_hoSheaves pretriangulated_hoSheaves

variable {k : Type u} [Field k] [CharZero k] {W D : Prestack k}

/-- **The values of a normalised transform at the trivial point** of a classifying stack are
represented by the structure sheaf if the class is trivial there. -/
theorem exists_represents_trivialPoint (hW : IsPerfectArtinStack W) {c : (SheafClasses (prod W D))ˣ}
    {R : qcohHo.obj (op (prod W D)) ⥤ qcohHo.obj (op D)} (A : sheafPullback (prod.snd W D) ⊣ R)
    {Γ : hoFunctor.obj (QCoh W : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
    (AΓ : hoPullback (toPoint W) ⊣ Γ) {w : point k ⟶ W}
    {T : hoFunctor.obj (QCoh W : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh D : SSet.{u + 1})}
    (i : T ≅ normalisedTransform c R w)
    (z : ClassicalPrestack.deRham (k := k) (classifyingGm (CommRingCat.of k)) ⟶ D)
    (hz : ∀ s : point k ⟶ (ClassicalPrestack.base k).deRham, pullbackClass (prod.lift (𝟙 W)
      (toPoint W ≫ s ≫
        ClassicalPrestack.deRhamMap (k := k) (trivialPointGm (CommRingCat.of k)) ≫ z))
        c.val = 1) :
    ∃ κ : unitSheaf (ClassicalPrestack.base k).deRham ⟶ (pullbackTrivialPoint k).obj
        ((hoPullback z).obj (T.obj ((hoPullback (toPoint W)).obj (unitSheaf (point k))))),
      ∀ N, Function.Bijective fun w : (hoPullback (toPoint W)).obj (unitSheaf (point k)) ⟶ N =>
        κ ≫ (pullbackTrivialPoint k).map ((hoPullback z).map (T.map w)) := by
  obtain ⟨s⟩ := nonempty_pointToBase k
  let t := toPoint (ClassicalPrestack.base k).deRham
  have ht : hoPullback t ⋙ hoPullback s = 𝟭 _ := by
    rw [← hoPullback_comp, toPoint_ext (s ≫ t) (𝟙 _)]
    exact sheafPullback_id _
  have : (hoPullback t).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlyingPullback_toPoint_base k)
  have : (hoPullback t ⋙ hoPullback s).IsEquivalence := ht ▸ inferInstance
  have : (hoPullback s).IsEquivalence := Functor.isEquivalence_of_comp_left (hoPullback t) _
  obtain ⟨v⟩ := nonempty_normalisedTransform_comp_point_iso hW c A w (hz s) AΓ
  let q := ClassicalPrestack.deRhamMap (k := k) (trivialPointGm (CommRingCat.of k))
  have hq : hoPullback z ⋙ hoPullback q ⋙ hoPullback s = sheafPullback (s ≫ q ≫ z) := by
    refine Eq.trans ?_ (hoPullback_comp s (q ≫ z)).symm
    rw [hoPullback_comp q z]
    rfl
  exact exists_bijective_of_rightAdjoint AΓ (V := T ⋙ hoPullback z ⋙ pullbackTrivialPoint k)
    (S := hoPullback s) (Functor.isoWhiskerLeft T (eqToIso hq) ≪≫
      Functor.isoWhiskerRight i _ ≪≫ v) (eqToIso (hoPullback_obj_unitSheaf s))

variable [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}

/-- **Functors that keep transforms and the sheaf at a point** kill no morphisms of degree minus
one. -/
theorem IsTransform.eq_zero_of_comp_universal (hW : IsPerfectArtinStack W)
    -- an invertible transform
    {c : (SheafClasses (prod W D))ˣ} {Φ : (QCoh W : SSet.{u + 1}) ⟶ (QCoh D : SSet.{u + 1})}
    (hΦ : IsTransform hq (prod.fst W D) c.val Φ) (hΦ' : InfinityCat.IsEquivalence Φ)
    -- a functor that keeps the sheaf at a point
    {Ψ : (QCoh W : SSet.{u + 1}) ⟶ QCoh W} (hΨ : SSet.PreservesSmallColimits.{u} Ψ)
    {w : point k ⟶ W} {K : hoFunctor.obj (QCoh W : SSet.{u + 1})}
    (θ : (hoPullback w).obj K ⟶ unitSheaf (point k))
    (hθ : ∀ N, Function.Bijective fun φ : N ⟶ K => (hoPullback w).map φ ≫ θ)
    (hK : Nonempty ((hoFunctor.map Ψ).toFunctor.obj K ≅ K))
    -- and restrictions of the transform
    {J ι : Type*} {S : J → ι → Prestack k} (b : ∀ j n, S j n ⟶ D)
    {G : ∀ j n, (QCoh W : SSet.{u + 1}) ⟶ (QCoh (S j n) : SSet.{u + 1})}
    (hG : ∀ j n, IsTransform hq (prod.fst W (S j n))
      (pullbackClass (prod.map (𝟙 W) (b j n)) c.val) (G j n))
    (hΨ' : ∀ j n, AreNaturallyEquivalent (Ψ ≫ G j n) (G j n))
    -- classifying stacks
    [Fintype J]
    (z : J → (ClassicalPrestack.deRham (k := k) (classifyingGm (CommRingCat.of k)) ⟶ D))
    (hz : ∀ j (s : point k ⟶ (ClassicalPrestack.base k).deRham), pullbackClass (prod.lift (𝟙 W)
      (toPoint W ≫ s ≫
        ClassicalPrestack.deRhamMap (k := k) (trivialPointGm (CommRingCat.of k)) ≫ z j))
        c.val = 1)
    -- classes of degree two
    (i₂ : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧)
    (ev : J → (unitSheaf D ⟶ (hoPullback (toPoint D)).obj L))
    (hdet : ∀ (j : J) (w : J → (L ⟶ L)) (τ : unitSheaf D ⟶ (hoPullback (toPoint D)).obj L),
      pointClassPullback (z j) τ = 0 →
        (∀ n, ∃ (p : unitSheaf (S j n) ≅ unitSheaf (S j n))
            (q : (hoPullback (toPoint (S j n))).obj L ≅ (hoPullback (toPoint (S j n))).obj L),
          pointClassPullback (b j n) τ = p.hom ≫ pointClassPullback (b j n)
            (∑ i, ev i ≫ (hoPullback (toPoint D)).map (w i)) ≫ q.hom) → w j = 0)
    -- the structure sheaf
    {Γ : underlyingQCat (qcohMonoidal hq W) ⟶ underlyingQCat (qcohMonoidal hq (point k))}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (point k))
      (D := qcohMonoidal hq W) (isSymMonFunctor_pullback hq (toPoint W))) Γ)
    {O : hoFunctor.obj (QCoh W : SSet.{u + 1})}
    (hO : (hoPullback (toPoint W)).obj (unitSheaf (point k)) = O)
    (hO' : ∀ v : O ⟶ O, v ≠ 0 → IsIso v) {g : J → (O⟦(1 : ℤ)⟧ ⟶ O)}
    (hg : ∀ (n : ℕ) (f : O⟦(n : ℤ)⟧⟦(1 : ℤ)⟧ ⟶ O), ∃ x : J → (O⟦(n : ℤ)⟧ ⟶ O),
      f = ∑ j, (x j)⟦(1 : ℤ)⟧' ≫ g j)
    {η : O ⟶ (hoFunctor.map Ψ).toFunctor.obj O}
    (hη : ∀ N, Function.Bijective fun w : O ⟶ N => η ≫ (hoFunctor.map Ψ).toFunctor.map w)
    {v : O⟦(1 : ℤ)⟧ ⟶ O} (hv : v ≫ η = 0) : v = 0 := by
  subst hO
  obtain ⟨R, adjR, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW D
  choose R' A' _ using fun j n => exists_cocontinuous_pushforward_prodSnd hq hW (S j n)
  let A : sheafPullback (prod.snd W D) ⊣ (hoFunctor.map R.hom).toFunctor :=
    adjR.homotopyCategoryAdjunction
  let AΓ : hoPullback (toPoint W) ⊣ (hoFunctor.map Γ.hom).toFunctor :=
    adj.homotopyCategoryAdjunction
  let B (j : J) (n : ι) : sheafPullback (prod.snd W (S j n)) ⊣
      (hoFunctor.map (R' j n).hom).toFunctor := (A' j n).homotopyCategoryAdjunction
  obtain ⟨i⟩ := hΦ.nonempty_iso_classTransform A
  -- the normalised transform
  obtain ⟨f, hf, e⟩ := exists_tensorClass_eq
    (Units.map (pullbackClass (prod.lift (toPoint D ≫ w) (𝟙 D))) c⁻¹)
  have hT : InfinityCat.IsEquivalence (Φ ≫ f) := hΦ'.comp hf
  let T := (hoFunctor.map (Φ ≫ f)).toFunctor
  have : T.IsEquivalence := isEquivalence_hoFunctor_map hT
  let iT : T ≅ normalisedTransform c (hoFunctor.map R.hom).toFunctor w :=
    eqToIso ((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp Φ f)).trans
      (congrArg ((hoFunctor.map Φ).toFunctor ⋙ ·) e.symm)) ≪≫ Functor.isoWhiskerRight i _
  have hex {V : Prestack k} {Ξ : (QCoh W : SSet.{u + 1}) ⟶ (QCoh V : SSet.{u + 1})}
      (h : SSet.PreservesSmallColimits.{u} Ξ) :=
    exists_isTriangulated_of_preservesSmallColimits.{u, u + 1} h
      (isStableCategory_qcoh V).exists_zero (suspensionShiftIso (isStableCategory_qcoh W))
      (suspensionShiftIso (isStableCategory_qcoh V)) (isStableCategory_qcoh W).exists_zero
      (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh W) fun _ => inferInstance)
      (fun _ => Iff.rfl) fun _ => Iff.rfl
  obtain ⟨_, _⟩ := hex (InfinityCat.IsEquivalence.preservesSmallColimits.{u} hT)
  obtain ⟨_, _⟩ := hex hΨ
  choose κ hκ using fun j => exists_represents_trivialPoint hW A AΓ iT (z j) (hz j)
  obtain ⟨iK⟩ := nonempty_normalisedTransform_obj_iso hW c A θ hθ
  refine eq_zero_of_comp_universal_of_detects (T := T) (F := (hoFunctor.map Ψ).toFunctor) z hκ
    (iT.app K ≪≫ iK) hK b (fun j n => ?_) i₂ ev hdet hη (isIso_of_ne_zero_shift hO')
    (exists_eq_sum_shift hg) hv
  obtain ⟨β⟩ := (hG j n).nonempty_iso_classTransform (B j n)
  obtain ⟨ν⟩ := (hΨ' j n).nonempty_iso_comp
  obtain ⟨r⟩ := nonempty_normalisedTransform_comp_iso hW c A w (b j n) (B j n)
  let r' : T ⋙ sheafPullback (b j n) ≅ _ := Functor.isoWhiskerRight iT (sheafPullback (b j n)) ≪≫
    r ≪≫ Functor.isoWhiskerRight β.symm _
  exact ⟨Functor.isoWhiskerLeft _ r' ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ν _ ≪≫ r'.symm⟩

end SatakeTheory.Tori

end
