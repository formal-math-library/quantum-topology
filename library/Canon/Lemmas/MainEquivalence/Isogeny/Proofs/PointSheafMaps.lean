import Canon.Lemmas.MainEquivalence.Centre.Proofs.PointEndomorphisms
import Canon.Lemmas.MainEquivalence.CoherentDuality.Proofs.CoherentEmbedding
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.PointMaps
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.ValueRank
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain

/-!
# Finite maps from the sheaf of a point

Maps from a compact sheaf on the point to the shifts of the structure sheaf form finite vector
spaces, almost all zero.  Let `N` be the sheaf of a point over the ground field such that its direct
image along an affine map has a dual.  Then the sheaf that represents the maps from direct images to
that of `N` has the same property for the maps from `N`.

## Main results

* `SatakeTheory.MainEquivalence.finite_hom_shift_unitObject_point`: compact sheaves on the point.
* `SatakeTheory.MainEquivalence.finite_hom_rightAdjoint`: sheaves of points.
-/

universe w u

open CategoryTheory Limits MonoidalCategory Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open CategoryTheory.Triangulated.CompactThick

noncomputable section

/-- Maps out of a compact sum come from finitely many summands. -/
theorem CategoryTheory.Triangulated.CompactThick.exists_surjective_of_isColimit {k C : Type*}
    [CommRing k] [Category* C] [Preadditive C] [Linear k C] {J : Type w} {Y : J → C} {V : C}
    {i : ∀ j, Y j ⟶ V} (hi : IsColimit (Cofan.mk V i)) (hV : factorsFiniteSums.{w} C V) :
    ∃ s : Finset J, ∀ Z, ∃ f : (∀ j : s, Y j ⟶ Z) →ₗ[k] (V ⟶ Z), Function.Surjective f := by
  have : HasCoproduct Y := ⟨⟨⟨_, hi⟩⟩⟩
  let e : V ≅ ∐ Y := hi.coconePointUniqueUpToIso (coproductIsCoproduct _)
  obtain ⟨s, hs⟩ := hV Y e.hom
  refine ⟨s, fun Z => ⟨∑ j : s, Linear.leftComp k Z (e.hom ≫ sigmaProj Y j) ∘ₗ LinearMap.proj j,
    fun g => ⟨fun j => Sigma.ι Y j ≫ e.inv ≫ g, ?_⟩⟩⟩
  have h : e.hom ≫ (∑ j : s, sigmaProj Y j ≫ Sigma.ι Y j) ≫ e.inv ≫ g = g := by
    rw [Finset.sum_coe_sort s fun j => sigmaProj Y j ≫ Sigma.ι Y j, ← Category.assoc]
    exact (congrArg (· ≫ e.inv ≫ g) hs).trans (e.hom_inv_id_assoc g)
  refine Eq.trans ?_ h
  simp [Preadditive.sum_comp, Preadditive.comp_sum]

/-- Maps to an object that represents maps to `I` after a linear exact functor. -/
theorem CategoryTheory.Functor.nonempty_shift_equiv {k A U : Type*} [CommRing k] [Category* A]
    [Category* U] [Preadditive A] [Preadditive U] [CategoryTheory.Linear k A]
    [CategoryTheory.Linear k U] [HasShift A ℤ] [HasShift U ℤ]
    [∀ n : ℤ, (shiftFunctor A n).Additive] [∀ n : ℤ, (shiftFunctor U n).Additive]
    [∀ n : ℤ, (shiftFunctor A n).Linear k] [∀ n : ℤ, (shiftFunctor U n).Linear k] (T : A ⥤ U)
    [T.Additive] [T.Linear k] [T.CommShift ℤ] {P : A} {I : U} {v : T.obj P ⟶ I}
    (hv : ∀ V, Function.Bijective fun a : V ⟶ P => T.map a ≫ v) (N : A) (n : ℤ) :
    Nonempty ((N ⟶ P⟦n⟧) ≃ₗ[k] (T.obj N ⟶ I⟦n⟧)) := by
  obtain ⟨e⟩ := Linear.nonempty_shift_equiv (k := k) N P n
  obtain ⟨e'⟩ := Linear.nonempty_shift_equiv (k := k) (T.obj N) I n
  let t : (N⟦-n⟧ ⟶ P) ≃ₗ[k] (T.obj (N⟦-n⟧) ⟶ I) :=
    .ofBijective (Linear.rightComp k _ v ∘ₗ T.mapLinearMap k) (hv _)
  exact ⟨e.symm.trans (t.trans ((Linear.homCongr k ((T.commShiftIso (-n)).app N) (Iso.refl _)).trans
    e'))⟩

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Maps from a compact sheaf on the point** to the shifts of the structure sheaf are finite. -/
theorem finite_hom_shift_unitObject_point {E : StableHomotopy (isStableCategory_qcoh (point k))}
    (hE : factorsFiniteSums.{u} _ E) :
    (∀ n : ℤ, Module.Finite k (E ⟶ (unitObject (point k))⟦n⟧)) ∧
      Finite {n : ℤ // Nontrivial (E ⟶ (unitObject (point k))⟦n⟧)} := by
  have := quasicategory_dgAlgebra k
  obtain ⟨O, rfl, hs, ⟨ρ, hρ⟩, hc, hgen, hsh⟩ :=
    exists_scalars_structureSheaf_point (isCoCartesianFamily_moduleFamilyProj k)
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (point k))) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh (point k))) := hs
  obtain ⟨J, n, i, ⟨hi⟩⟩ := exists_isColimit_shifts
    (C := StableHomotopy (isStableCategory_qcoh (point k))) hρ hc hgen hsh E
  obtain ⟨s, hs⟩ := exists_surjective_of_isColimit (k := k) hi hE
  have h (a b : ℤ) : Module.Finite k ((unitObject (point k))⟦a⟧ ⟶ (unitObject (point k))⟦b⟧) := by
    obtain rfl | hab := eq_or_ne a b
    · refine Module.Finite.of_surjective (LinearMap.toSpanSingleton k _ (𝟙 _)) fun f => ?_
      obtain ⟨c, hc⟩ := exists_eq_smul_shift_unitObject exists_eq_smul_unitObject f
      exact ⟨c, hc.symm⟩
    · have : Subsingleton ((unitObject (point k))⟦a⟧ ⟶ (unitObject (point k))⟦b⟧) :=
        subsingleton_of_forall_eq 0 (hsh a b hab)
      infer_instance
  refine ⟨fun m => ?_, ?_⟩
  · obtain ⟨f, hf⟩ := hs ((unitObject (point k))⟦m⟧)
    have := fun j : s => h (n j) m
    exact .of_surjective f hf
  · refine Set.Finite.subset (s.finite_toSet.image n) fun m hm => ?_
    obtain ⟨f, hf⟩ := hs ((unitObject (point k))⟦m⟧)
    by_contra hm'
    have h' (j : s) : Subsingleton ((unitObject (point k))⟦n j⟧ ⟶ (unitObject (point k))⟦m⟧) :=
      subsingleton_of_forall_eq 0 (hsh _ _ fun e => hm' ⟨j, j.2, e⟩)
    exact not_subsingleton_iff_nontrivial.2 hm hf.subsingleton

attribute [local instance] preadditiveColours

/-- **Maps from the sheaf of a point** to the sheaf that represents the maps to its direct image. -/
theorem finite_hom_rightAdjoint [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {W Y : Prestack k} {p : point k ⟶ W}
    {z : (point k).points _⦋0⦌} (hz : IsStronglyInitial z)
    {N : StableHomotopy (isStableCategory_qcoh W)}
    (hN : IsPointSheaf W ((Hom.points p).app _ z) N) {f : W ⟶ Y}
    {F : StableHomotopy (isStableCategory_qcoh W) ⥤ StableHomotopy (isStableCategory_qcoh Y)}
    {G : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh W)}
    (a : hoPull f ⊣ F) (b : F ⊣ G) {K : ColoursQCoh hm Y}
    (hK : ExactPairing ((toColours hm Y).obj (F.obj N)) K) :
    (∀ i : ℤ, Module.Finite k (N ⟶ (G.obj (F.obj N))⟦i⟧)) ∧
      Finite {i : ℤ // Nontrivial (N ⟶ (G.obj (F.obj N))⟦i⟧)} ∧
        ∃ i : ℤ, Nontrivial (N ⟶ (G.obj (F.obj N))⟦i⟧) := by
  obtain ⟨v, hv⟩ := hN.exists_forall_bijective hz
  let E := (hoPull p).obj ((hoPull f).obj (F.obj N))
  have hE : factorsFiniteSums.{u} _ E := by
    let Φ := pullbackColourMap hm f
    let Ψ := pullbackColourMap hm p
    let M := (toColours hm Y).obj (F.obj N)
    let := Functor.Monoidal.mapExactPairing Φ M K
    let := Functor.Monoidal.mapExactPairing Ψ (Φ.obj M) (Φ.obj K)
    let e : (toColours hm (point k)).obj E ≅ Ψ.obj (Φ.obj M) :=
      (toColoursPull hm p).app _ ≪≫ Ψ.mapIso ((toColoursPull hm f).app _)
    exact factorsFiniteSums_of_toColours ((factorsFiniteSums.{u} _).prop_of_iso e.symm
      (factorsFiniteSums_of_exactPairing (isPerfectArtinStack_pointPrestack k) _
        (Ψ.obj (Φ.obj K))))
  obtain ⟨hE₁, hE₂⟩ := finite_hom_shift_unitObject_point hE
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _) (preservesSmallColimits_underlyingPullback_field f)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _) (preservesSmallColimits_underlyingPullback_field p)
  let := a.rightAdjointCommShift ℤ
  have := a.right_adjoint_additive
  have : F.Linear k := TensorCat.linear_rightAdjoint a
  have hw (V) : Function.Bijective fun x : V ⟶ G.obj (F.obj N) =>
      (F ⋙ hoPull f ⋙ hoPull p).map x ≫
        (hoPull p).map ((hoPull f).map (b.counit.app (F.obj N)) ≫ a.counit.app N) ≫ v := by
    convert (hv _).comp ((a.homEquiv _ _).symm.bijective.comp
      (b.homEquiv V (F.obj N)).symm.bijective) using 2 with x
    simp [Adjunction.homEquiv_counit]
  have e (n : ℤ) : Nonempty ((N ⟶ (G.obj (F.obj N))⟦n⟧) ≃ₗ[k] (E ⟶ (unitObject (point k))⟦n⟧)) :=
    (F ⋙ hoPull f ⋙ hoPull p).nonempty_shift_equiv hw N n
  refine ⟨fun n => ?_, ?_, 0, ?_⟩
  · have := hE₁ n
    exact .equiv (e n).some.symm
  · exact Set.Finite.subset hE₂ fun n (hn : Nontrivial _) => (e n).some.symm.toEquiv.nontrivial
  · by_contra! h
    have h₀ : IsZero (F.obj N) := (IsZero.iff_id_eq_zero _).2 ((b.homEquiv N (F.obj N)).injective
      (((shiftFunctorZero _ ℤ).symm.app (G.obj (F.obj N))).homToEquiv.injective
        (Subsingleton.elim _ _)))
    have : Subsingleton (unitObject Y ⟶ F.obj N) := ⟨fun x y => h₀.eq_of_tgt x y⟩
    have h₁ : Subsingleton ((hoPull p).obj ((hoPull f).obj (unitObject Y)) ⟶ unitObject _) :=
      ((hv _).comp (a.homEquiv _ _).symm.bijective).surjective.subsingleton
    rw [hoPull_obj_unitObject, hoPull_obj_unitObject] at h₁
    obtain ⟨O, rfl, -, ⟨ρ, hρ⟩, -⟩ := exists_scalars_structureSheaf_point hm
    exact one_ne_zero (hρ.1 (h₁.elim (ρ 1) (ρ 0)))

end SatakeTheory.MainEquivalence

end
