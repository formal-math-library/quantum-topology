import Canon.InfinityCat.DeltaOfSymmetric
import Canon.InfinityCat.DeltaRestriction.Sanity
import Canon.InfinityCat.GoodDeltaMonoidal
import Canon.InfinityCat.Models.TypeProductsTensor
import Canon.Lemmas.FoundationalLemmas.GoodTypes.PreservationEquivalence
import Canon.Lemmas.FoundationalLemmas.GoodTypes.SiftedProduct
import Canon.Lemmas.InfinityCat.AxisCut
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.MeetFamiliesCut
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.NerveTypeColimit

/-!
# Types with the cartesian product are good monoidal

The monoidal infinity-category of types with the cartesian product is good: its underlying
infinity-category, the nerve of the category of types, has the colimits of all small shapes, and
every tensor product is the product of two types, which commutes with sifted colimits and not
only with filtered ones.  With the product as each of `n` tensor products types are good for
every `n`.

## Main results

* `FoundationalLemmas.GoodTypes.exists_iso_of_isMonoidalProduct`: the tensor products are the
  nerves of functors isomorphic to the product of two types.
* `FoundationalLemmas.GoodTypes.isGoodMonoidal_of_isDeltaOfSymmetric_typeProd`.
* `FoundationalLemmas.GoodTypes.isGoodDeltaMonoidal_of_isDeltaOfSymmetric_typeProd`.
-/

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace FoundationalLemmas.GoodTypes

/-- The two projections of a pair of types are not naturally isomorphic. -/
theorem not_nonempty_fst_iso_snd :
    ¬ Nonempty (CategoryTheory.Prod.fst Type Type ≅ CategoryTheory.Prod.snd Type Type) :=
  fun ⟨e⟩ => ((e.inv.app (PEmpty.{1}, PUnit.{1})) PUnit.unit).elim

/-- For a functor from pairs of types to families indexed by two distinct points, whose members
are isomorphic to the two projections, the product of the members is isomorphic to the product of
the pair. -/
theorem nonempty_comp_piFunctor_iso {m : ℕ} {i₀ i₁ : Fin m} (hne : i₀ ≠ i₁)
    (h : ∀ i, i = i₀ ∨ i = i₁) (Γ : Type × Type ⥤ (Fin m → Type))
    (a : Γ ⋙ Pi.eval (fun _ : Fin m => Type) i₀ ≅ CategoryTheory.Prod.fst Type Type)
    (b : Γ ⋙ Pi.eval (fun _ : Fin m => Type) i₁ ≅ CategoryTheory.Prod.snd Type Type) :
    Nonempty (Γ ⋙ TypeProd.piFunctor m ≅ prodFunctor) := by
  let f : ∀ X : Type × Type, (∀ i, Γ.obj X i) → X.1 × X.2 :=
    fun X x => (a.hom.app X (x i₀), b.hom.app X (x i₁))
  have ha : ∀ X, Function.Bijective (a.hom.app X) := fun X => (a.app X).toEquiv.bijective
  have hb : ∀ X, Function.Bijective (b.hom.app X) := fun X => (b.app X).toEquiv.bijective
  have hf : ∀ X, Function.Bijective (f X) := fun X => by
    refine ⟨fun x y hxy => funext fun i => ?_, fun z => ?_⟩
    · obtain rfl | rfl := h i
      · exact (ha X).1 (congrArg Prod.fst hxy)
      · exact (hb X).1 (congrArg Prod.snd hxy)
    · obtain ⟨x₀, hx₀⟩ := (ha X).2 z.1
      obtain ⟨x₁, hx₁⟩ := (hb X).2 z.2
      refine ⟨fun i => if h₀ : i = i₀ then h₀ ▸ x₀ else ((h i).resolve_left h₀) ▸ x₁,
        Prod.ext ?_ ?_⟩
      · simpa [f] using hx₀
      · simpa [f, hne.symm] using hx₁
  refine ⟨NatIso.ofComponents (fun X => (Equiv.ofBijective _ (hf X)).toIso) fun {X Y} g => ?_⟩
  refine ConcreteCategory.hom_ext _ _ fun (x : ∀ i, Γ.obj X i) => ?_
  have h₀ := ConcreteCategory.congr_hom (a.hom.naturality g) (x i₀)
  have h₁ := ConcreteCategory.congr_hom (b.hom.naturality g) (x i₁)
  exact Prod.ext h₀ h₁

variable {V : SSet.{1}} {t : V ⟶ nerve TypeProd} {p : V ⟶ NDelta.{1} 1}
  {g : NDelta.{1} 1 ⟶ NFin.{1}} {m : ℕ} {i₀ i₁ : Fin m}

/-- In a pullback of types with the cartesian product along a map that cuts `[2]` into two
points, every tensor product is, through an isomorphism of the underlying infinity-category with
the nerve of types, the nerve of a functor isomorphic to the product of two types. -/
theorem exists_iso_of_isMonoidalProduct (sq : IsPullback t p TypeProd.proj g)
    (hg : NDelta.CutsTwo g i₀ i₁)
    {T : (deltaUnderlying 1 p : SSet.{1}) ⊗ (deltaUnderlying 1 p : SSet.{1}) ⟶
      (deltaUnderlying 1 p : SSet.{1})} (hT : IsMonoidalProduct p T) :
    ∃ (u : (deltaUnderlying 1 p : SSet.{1}) ≅ nerve Type) (Φ : Type × Type ⥤ Type),
      Nonempty (Φ ≅ prodFunctor) ∧
        AreNaturallyEquivalent
          (((u ⊗ᵢ u) ≪≫ (nerveProdIso Type Type).symm).hom ≫ nerveMap Φ ≫ u.inv) T := by
  obtain ⟨hp, F₀, F₁, D, G, h₀, h₁, hD, -, hε, hT⟩ := hT
  have := hp.isCoCartesianFibration.1
  obtain ⟨e₁, he₁⟩ := exists_fibre_iso_of_isPullback sq hg.app_corolla
  obtain ⟨e₂, he₂⟩ := exists_fibre_iso_of_isPullback sq hg.app_pt
  have hdesc : ∀ c : V _⦋1⦌, IsCoCartesianEdge p c →
      IsCoCartesianEdge TypeProd.proj (t.app _ c) := fun c hc =>
    isCoCartesianEdge_app_of_isPullback TypeProd.index sq TypeProd.isCoCartesianFibration_proj hc
  obtain ⟨Φ₀, ⟨a₀⟩, k₀⟩ := TypeProd.exists_iso_eval_of_isAssociatedFunctor m i₀
    (h₀.of_isPullback_of_forall_of_eq sq hdesc _ (NFin.rho m i₀) hg.app_pt hg.app_corolla
      hg.app_cellEdge_zero e₂ he₂ e₁ he₁)
  obtain ⟨Φ₁, ⟨a₁⟩, k₁⟩ := TypeProd.exists_iso_eval_of_isAssociatedFunctor m i₁
    (h₁.of_isPullback_of_forall_of_eq sq hdesc _ (NFin.rho m i₁) hg.app_pt hg.app_corolla
      hg.app_cellEdge_one e₂ he₂ e₁ he₁)
  obtain ⟨ΦD, ⟨aD⟩, kD⟩ := TypeProd.exists_iso_piFunctor_of_isAssociatedFunctor m
    (hD.of_isPullback_of_forall_of_eq sq hdesc _ (NFin.fold m) hg.app_pt hg.app_corolla
      hg.app_edgeMk e₂ he₂ e₁ he₁)
  let u := e₁ ≪≫ TypeProd.underlyingIso.symm
  let P := (u ⊗ᵢ u) ≪≫ (nerveProdIso Type Type).symm
  let Γ := functorOfNerveMap (P.inv ≫ G ≫ e₂.hom ≫ (TypeProd.fibreIso m).inv)
  have hΓ : nerveMap Γ = P.inv ≫ G ≫ e₂.hom ≫ (TypeProd.fibreIso m).inv :=
    nerveMap_functorOfNerveMap _
  have key : ∀ (F : (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{1}) ⟶
      (deltaUnderlying 1 p : SSet.{1})) (Φ : (Fin m → Type) ⥤ Type),
      e₂.inv ≫ F ≫ e₁.hom =
        (TypeProd.fibreIso m).inv ≫ nerveMap Φ ≫ TypeProd.underlyingIso.hom →
      nerveMap (Γ ⋙ Φ) = P.inv ≫ (G ≫ F) ≫ u.hom := fun F Φ hF => by
    rw [Iso.inv_comp_eq] at hF
    rw [nerveMap_comp', hΓ]
    simp only [u, Iso.trans_hom, Iso.symm_hom, Category.assoc, reassoc_of% hF,
      Iso.hom_inv_id, Category.comp_id]
  have hP₀ : P.inv ≫ fst _ _ ≫ u.hom = nerveMap (CategoryTheory.Prod.fst Type Type) := by
    simp only [P, Iso.trans_inv, Iso.symm_inv, tensorIso_inv, Category.assoc]
    rw [tensorHom_fst_assoc, Iso.inv_hom_id, Category.comp_id]
    exact lift_fst _ _
  have hP₁ : P.inv ≫ snd _ _ ≫ u.hom = nerveMap (CategoryTheory.Prod.snd Type Type) := by
    simp only [P, Iso.trans_inv, Iso.symm_inv, tensorIso_inv, Category.assoc]
    rw [tensorHom_snd_assoc, Iso.inv_hom_id, Category.comp_id]
    exact lift_snd _ _
  obtain ⟨a⟩ : Nonempty (Γ ⋙ Φ₀ ≅ CategoryTheory.Prod.fst Type Type) := by
    refine nonempty_iso_of_areNaturallyEquivalent_nerveMap ?_
    rw [key F₀ Φ₀ k₀, ← hP₀]
    have h := (hε.comp_right (fst _ _)).comp_right u.hom |>.comp_left P.inv
    rwa [Category.assoc G, lift_fst, Category.id_comp] at h
  obtain ⟨b⟩ : Nonempty (Γ ⋙ Φ₁ ≅ CategoryTheory.Prod.snd Type Type) := by
    refine nonempty_iso_of_areNaturallyEquivalent_nerveMap ?_
    rw [key F₁ Φ₁ k₁, ← hP₁]
    have h := (hε.comp_right (snd _ _)).comp_right u.hom |>.comp_left P.inv
    rwa [Category.assoc G, lift_snd, Category.id_comp] at h
  have a' := (Functor.isoWhiskerLeft Γ a₀).symm ≪≫ a
  have b' := (Functor.isoWhiskerLeft Γ a₁).symm ≪≫ b
  have hne : i₀ ≠ i₁ := by
    rintro rfl
    exact not_nonempty_fst_iso_snd ⟨a'.symm ≪≫ b'⟩
  obtain ⟨c⟩ := nonempty_comp_piFunctor_iso hne hg.eq_or_eq Γ a' b'
  refine ⟨u, Γ ⋙ ΦD, ⟨Functor.isoWhiskerLeft Γ aD ≪≫ c⟩, ?_⟩
  change AreNaturallyEquivalent (P.hom ≫ _ ≫ u.inv) T
  rw [key D ΦD kD]
  simpa using hT

/-- In a pullback of types with the cartesian product along a map that cuts `[2]` into two
points, every tensor product preserves the colimits of every sifted shape. -/
theorem preservesColimitsOfShape_of_isMonoidalProduct (sq : IsPullback t p TypeProd.proj g)
    (hg : NDelta.CutsTwo g i₀ i₁)
    {T : (deltaUnderlying 1 p : SSet.{1}) ⊗ (deltaUnderlying 1 p : SSet.{1}) ⟶
      (deltaUnderlying 1 p : SSet.{1})} (hT : IsMonoidalProduct p T) {K : SSet.{1}}
    (hK : IsSifted K) : PreservesColimitsOfShape K T := by
  have := hT.1.isCoCartesianFibration.1
  obtain ⟨u, Φ, ⟨e⟩, hΦ⟩ := exists_iso_of_isMonoidalProduct sq hg hT
  refine (preservesColimitsOfShape_iff_of_areNaturallyEquivalent hΦ).1 ?_
  have he : AreNaturallyEquivalent (nerveMap Φ) (nerveMap prodFunctor) :=
    ⟨nerveHomotopy e.hom, ι₀_nerveHomotopy _, ι₁_nerveHomotopy _,
      (isInvertibleTransformation_nerveHomotopy_iff _).2 fun _ => inferInstance⟩
  exact ((preservesColimitsOfShape_iff_of_areNaturallyEquivalent he).2
    (preservesColimitsOfShape_nerveMap_prodFunctor_of_isSifted hK)).iso_comp_iso _ u.symm

/-- A pullback of types with the cartesian product along a map that cuts `[2]` into two points
is a good monoidal infinity-category as soon as it is monoidal. -/
theorem isGoodMonoidal_of_isPullback (sq : IsPullback t p TypeProd.proj g)
    (hg : NDelta.CutsTwo g i₀ i₁) (hp : IsDeltaMonoidal 1 p) : IsGoodMonoidal.{0} p := by
  obtain ⟨e₁, -⟩ := exists_fibre_iso_of_isPullback sq hg.app_corolla
  refine ⟨hp, fun K hK hs => ⟨?_, fun T hT =>
    preservesColimitsOfShape_of_isMonoidalProduct sq hg hT hs⟩⟩
  have := hK (op ⦋0⦌)
  exact (hasColimitsOfShape_nerve_type.{0} K).of_iso (TypeProd.underlyingIso ≪≫ e₁.symm)

/-- Types with the cartesian product, as a monoidal infinity-category, are good. -/
theorem isGoodMonoidal_of_isDeltaOfSymmetric_typeProd
    (h : IsDeltaOfSymmetric TypeProd.proj p) : IsGoodMonoidal.{0} p := by
  obtain ⟨t, sq⟩ := h
  exact isGoodMonoidal_of_isPullback sq NDelta.cutsTwo_cut
    (isDeltaMonoidal_of_isPullback_cut sq TypeProd.isSymmetricMonoidal_proj)

/-- Types with the cartesian product as each of `n` tensor products are good, for every `n`. -/
theorem isGoodDeltaMonoidal_of_isDeltaOfSymmetric_typeProd {n : ℕ} {W : SSet.{1}}
    {q : W ⟶ NDelta.{1} n} (h : IsDeltaOfSymmetric TypeProd.proj q) :
    IsGoodDeltaMonoidal.{0} n q := by
  have hq : IsDeltaMonoidal n q := by
    obtain ⟨t, sq⟩ := h
    exact isDeltaMonoidal_of_isPullback_cut sq TypeProd.isSymmetricMonoidal_proj
  refine ⟨hq, fun σ W' q' hq' => ?_, fun _ => ?_⟩
  · obtain ⟨t, sq⟩ := exists_isPullback_axes_cut h hq'
    obtain ⟨m, i₀, i₁, hg⟩ := NDelta.exists_cutsTwo_axes_cut σ
    exact isGoodMonoidal_of_isPullback sq hg
      (DeltaRestrictionSanity.isDeltaMonoidal_of_isDeltaRestriction hq hq')
  · obtain ⟨t, sq⟩ := h
    obtain ⟨e, -⟩ := exists_deltaUnderlying_iso_of_isPullback_cut sq
    exact ⟨⟨(TypeProd.underlyingIso ≪≫ e.symm).hom.app _ (nerveEquiv.symm PUnit)⟩,
      fun K hK _ => have := hK (op ⦋0⦌)
        (hasColimitsOfShape_nerve_type.{0} K).of_iso (TypeProd.underlyingIso ≪≫ e.symm)⟩

end FoundationalLemmas.GoodTypes
