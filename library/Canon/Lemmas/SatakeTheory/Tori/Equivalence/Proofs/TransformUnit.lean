import Canon.Lemmas.InfinityCat.Stable.CompactGeneratorDetects
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.PointClasses
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.CorepresentedLinear
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ColourCharacters
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.TorusUnit

/-!
# The structure sheaf under functors that keep transforms

Let `W` be a perfect stack and let the transform of an invertible class on `W × D`, trivial at a
point of `D`, be an equivalence.  Let a functor of sheaves on `W` keep small colimits, global
sections and restrictions of the transform that detect equivalences.  Then the structure sheaf has a
universal morphism to its value, which is invertible if it kills no endomorphism of degree minus one
and these generate all others.

## Main results

* `SatakeTheory.Tori.IsTransform.exists_isIso_unit`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace InfinityCat

/-- Functors that jointly detect invertible edges detect isomorphisms of homotopy categories. -/
theorem isIso_of_forall_isIso_hoFunctor {C : SSet.{u}} [Quasicategory C] {ι : Type*}
    {Z : ι → SSet.{u}} [∀ i, Quasicategory (Z i)] {G : ∀ i, C ⟶ Z i}
    (hG : ∀ {x y : C _⦋0⦌} (e : Edge x y), (∀ i, IsInvertibleEdge (e.map (G i))) →
      IsInvertibleEdge e) {M N : hoFunctor.obj C} (f : M ⟶ N)
    (hf : ∀ i, IsIso ((hoFunctor.map (G i)).toFunctor.map f)) : IsIso f := by
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective M
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective N
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  exact (isInvertibleEdge_iff_isIso_class e).1
    (hG e fun i => (isInvertibleEdge_iff_isIso_class _).2 (hf i))

/-- Functors of homotopy categories agree after composites that are naturally equivalent. -/
theorem AreNaturallyEquivalent.nonempty_iso_comp {C D E : SSet.{u}} [Quasicategory C]
    [Quasicategory E] {F : C ⟶ D} {G : D ⟶ E} {G' : C ⟶ E}
    (h : AreNaturallyEquivalent (F ≫ G) G') :
    Nonempty ((hoFunctor.map F).toFunctor ⋙ (hoFunctor.map G).toFunctor ≅
      (hoFunctor.map G').toFunctor) := by
  obtain ⟨i⟩ := h.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp] at i
  exact ⟨i⟩

end InfinityCat

namespace SatakeTheory.Tori

attribute [local instance] RK1.quasicategory_hoSheaves RK1.preadditive_hoSheaves
  RK1.hasShift_hoSheaves RK1.hasZeroObject_hoSheaves RK1.additive_shift_hoSheaves
  RK1.pretriangulated_hoSheaves

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} {W D : Prestack k}

/-- **The structure sheaf and its value** under a functor that keeps global sections and the
restrictions of an invertible transform. -/
theorem IsTransform.exists_isIso_unit (hW : IsPerfectArtinStack W)
    -- an invertible transform
    {c : (SheafClasses (prod W D))ˣ} {Φ : (QCoh W : SSet.{u + 1}) ⟶ (QCoh D : SSet.{u + 1})}
    (hΦ : IsTransform hq (prod.fst W D) c.val Φ) (hΦ' : IsEquivalence Φ) {e : point k ⟶ D}
    (he : pullbackClass (prod.lift (𝟙 W) (toPoint W ≫ e)) c.val = 1)
    {S : underlyingQCat (qcohMonoidal hq W) ⟶ underlyingQCat (qcohMonoidal hq (point k))}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (point k))
      (D := qcohMonoidal hq W) (isSymMonFunctor_pullback hq (toPoint W))) S)
    -- its restrictions
    {ι : Type*} {V : ι → Prestack k} (a : ∀ t, V t ⟶ D)
    {G : ∀ t, (QCoh W : SSet.{u + 1}) ⟶ (QCoh (V t) : SSet.{u + 1})}
    (hG : ∀ t, IsTransform hq (prod.fst W (V t)) (pullbackClass (prod.map (𝟙 W) (a t)) c.val) (G t))
    (hG' : ∀ {x y} (f : Edge x y), (∀ t, IsInvertibleEdge (f.map (G t))) → IsInvertibleEdge f)
    -- a functor that keeps them
    {Ψ : (QCoh W : SSet.{u + 1}) ⟶ QCoh W} (hΨ : SSet.PreservesSmallColimits.{u} Ψ)
    (hS : AreNaturallyEquivalent (Ψ ≫ S.hom) S.hom)
    (hΨ' : ∀ t, AreNaturallyEquivalent (Ψ ≫ G t) (G t))
    -- the endomorphisms of the structure sheaf
    {O : hoFunctor.obj (QCoh W : SSet.{u + 1})}
    (hO : (hoPullback (toPoint W)).obj (unitSheaf (point k)) = O)
    (h₀ : ∀ n < (0 : ℤ), ∀ v : O⟦n⟧ ⟶ O, v = 0) (hO' : ∀ v : O ⟶ O, v ≠ 0 → IsIso v)
    (hend : ∀ v : O ⟶ O, ∃ w, eqToHom hO.symm ≫ (hoPullback (toPoint W)).map w ≫ eqToHom hO = v)
    {J : Type*} [Fintype J] {v : J → (O⟦(1 : ℤ)⟧ ⟶ O)}
    (hv : ∀ (n : ℕ) (f : O⟦(n : ℤ)⟧⟦(1 : ℤ)⟧ ⟶ O), ∃ g : J → (O⟦(n : ℤ)⟧ ⟶ O),
      f = ∑ j, (g j)⟦(1 : ℤ)⟧' ≫ v j)
    (h₁ : ∀ x : O ⟶ (hoFunctor.map Ψ).toFunctor.obj O,
      (∀ M, Function.Bijective fun g : O ⟶ M => x ≫ (hoFunctor.map Ψ).toFunctor.map g) →
        ∀ v : O⟦(1 : ℤ)⟧ ⟶ O, v ≫ x = 0 → v = 0) :
    ∃ x : O ⟶ (hoFunctor.map Ψ).toFunctor.obj O, IsIso x ∧
      ∀ M, Function.Bijective fun g : O ⟶ M => x ≫ (hoFunctor.map Ψ).toFunctor.map g := by
  subst hO
  obtain ⟨R, adjR, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW D
  choose R' A' _ using fun t => exists_cocontinuous_pushforward_prodSnd hq hW (V t)
  let A : sheafPullback (prod.snd W D) ⊣ (hoFunctor.map R.hom).toFunctor :=
    adjR.homotopyCategoryAdjunction
  let B (t : ι) : sheafPullback (prod.snd W (V t)) ⊣ (hoFunctor.map (R' t).hom).toFunctor :=
    (A' t).homotopyCategoryAdjunction
  obtain ⟨i⟩ := hΦ.nonempty_iso_classTransform A
  have : (classTransform c.val (hoFunctor.map R.hom).toFunctor).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ i (isEquivalence_hoFunctor_map hΦ')
  have he' : pullbackClass (prod.map (𝟙 W) e) c.val = 1 := by
    have h := congrArg (pullbackClass (prod.fst W (point k))) he
    rw [map_one, pullbackClass_pullbackClass] at h
    refine (congrArg (fun t => pullbackClass t _) (prod.hom_ext ?_ ?_)).trans h
    · rw [prod.map_fst, Category.assoc, prod.lift_fst]
    · rw [prod.map_snd, Category.assoc, prod.lift_snd, ← Category.assoc]
      exact congrArg (· ≫ e) (toPoint_ext _ _)
  choose cs _ using fun {S T : Prestack k} (φ : S ⟶ T) => RK1.exists_isTriangulated_hoPullback φ
  obtain ⟨hs, _⟩ := exists_isTriangulated_of_preservesSmallColimits.{u, u + 1} hΨ
    (isStableCategory_qcoh W).exists_zero (suspensionShiftIso (isStableCategory_qcoh W))
    (suspensionShiftIso (isStableCategory_qcoh W)) (isStableCategory_qcoh W).exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh W) fun _ => inferInstance)
    (fun _ => Iff.rfl) fun _ => Iff.rfl
  have hF : (hoFunctor.map Ψ).toFunctor.Additive := inferInstance
  let : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ := RK1.hasShift_hoSheaves
  let : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T)) := RK1.preadditive_hoSheaves
  have : ∀ T : Prestack k, Limits.HasZeroObject (qcohHo.obj (op T)) := RK1.hasZeroObject_hoSheaves
  have : ∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive :=
    RK1.additive_shift_hoSheaves
  let : ∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T)) := RK1.pretriangulated_hoSheaves
  let : ∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ := cs
  let F : qcohHo.obj (op W) ⥤ qcohHo.obj (op W) := (hoFunctor.map Ψ).toFunctor
  let : F.CommShift ℤ := hs
  have : F.Additive := hF
  exact Tori.exists_isIso_unit hW c he' A adj.homotopyCategoryAdjunction a
    (G := fun t => (hoFunctor.map (G t)).toFunctor)
    (isIso_of_forall_isIso_hoFunctor hG') B
    (fun t => (hG t).nonempty_iso_classTransform (B t)) F hS.nonempty_iso_comp
    (fun t => (hΨ' t).nonempty_iso_comp) (fun _ h => isZero_of_isCompactGenerator
      (isStableCategory_qcoh _) (fun _ => Iff.rfl) isCompactGenerator_structureSheaf_point h)
    (fun v => (hend v).imp fun w h =>
      (by simpa using h : (hoPullback (toPoint W)).map w = v)) hO' h₀ hv h₁

end SatakeTheory.Tori

end
