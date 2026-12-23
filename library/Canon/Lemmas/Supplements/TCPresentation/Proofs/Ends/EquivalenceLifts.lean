/-
Equivalences of algebras lift to equivalences of bimodules.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.FirstPower.Points
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Ends.RowRestriction

/-!
# Lifting equivalences of algebras to bimodules

In the row at `(0, …, 0)` every algebra of a short shape is composite, so equivalences of algebras
lift along restriction to two disjoint ends.

## Main results

* `Supplements.liftsEquivalences_rowAlgRestrict_zero`: the row at `(0, …, 0)`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (fst snd lift)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open Checks.MoritaMapping (LiftsEquivalences)

noncomputable section

namespace Supplements

section Sections

variable {P Q K V S : SSet.{u}} {q : V ⟶ S} {v : K ⟶ S} {u₁ : P ⟶ S} {u₂ : Q ⟶ S}

/-- Equivalences of sections with given vertices lift along restriction to two disjoint parts if
the vertices are closed under equivalence. -/
theorem liftsEquivalences_lift_of_restrict [InnerFibration q] [Quasicategory S] {i : P ⟶ K}
    {j : Q ⟶ K} [Mono i] [Mono j]
    (hdisj : ∀ (d : SimplexCategoryᵒᵖ) (x : P.obj d) (y : Q.obj d), i.app d x ≠ j.app d y)
    (h₁ : i ≫ v = u₁) (h₂ : j ≫ v = u₂) {C : ((ihom K).obj V).Subcomplex}
    {A : ((ihom P).obj V).Subcomplex} {B : ((ihom Q).obj V).Subcomplex}
    {C₀ : Set (((ihom K).obj V) _⦋0⦌)} {A₀ : Set (((ihom P).obj V) _⦋0⦌)}
    {B₀ : Set (((ihom Q).obj V) _⦋0⦌)} (hC : C = fullSections q v C₀)
    (hA : A = fullSections q u₁ A₀) (hB : B = fullSections q u₂ B₀)
    (hC₀ : ∀ x y : ((ihom K).obj V) _⦋0⦌, AreNaturallyEquivalentOver q
      ((homVertexEquiv K V).symm x) ((homVertexEquiv K V).symm y) → x ∈ C₀ → y ∈ C₀)
    {r : (C : SSet.{u}) ⟶ (A : SSet.{u})} {s : (C : SSet.{u}) ⟶ (B : SSet.{u})}
    (hr : r ≫ A.ι = C.ι ≫ (MonoidalClosed.pre i).app V)
    (hs : s ≫ B.ι = C.ι ≫ (MonoidalClosed.pre j).app V) : LiftsEquivalences (lift r s) := by
  subst hC hA hB
  have hr' : r = SectionKan.restrict i h₁ (pre_app_mem_of_restrict hr) :=
    (cancel_mono (Subcomplex.ι _)).1 (hr.trans (SectionKan.restrict_ι i h₁ _).symm)
  have hs' : s = SectionKan.restrict j h₂ (pre_app_mem_of_restrict hs) :=
    (cancel_mono (Subcomplex.ι _)).1 (hs.trans (SectionKan.restrict_ι j h₂ _).symm)
  have := SectionKan.quasicategory_fullSections q v C₀
  have := SectionKan.quasicategory_fullSections q u₁ A₀
  have := SectionKan.quasicategory_fullSections q u₂ B₀
  have := quasicategory_tensorObj (fullSections q u₁ A₀ : SSet.{u})
    (fullSections q u₂ B₀ : SSet.{u})
  intro x e hx he
  rw [hr', hs'] at hx
  have he' : InfinityCat.IsInvertibleEdge (Edge.mk e hx rfl) :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' e) rfl
      ((isInvertibleEdge_iff_isEquivalenceEdge (Edge.mk' e)).2 he)
  obtain ⟨y, t, ht, hte⟩ := FieldTheoryResults.DefectTriple.exists_invertible_lift_restrictPair (q := q)
    i j hdisj h₁ h₂ (pre_app_mem_of_restrict hr) (pre_app_mem_of_restrict hs) hC₀ x _ he'
  refine ⟨t.edge, t.src_eq, ?_, (isInvertibleEdge_iff_isEquivalenceEdge _).1
    (isInvertibleEdge_of_edge_eq (f := t) rfl ht)⟩
  rw [hr', hs']
  exact hte

end Sections

variable {m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
  (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric (π.app (op (zeroIndex m))) r → HasGoodRelativeTensorProducts r)
  {I J : Fin 1 → SimplexCategory}

include hπ hgood in
/-- The algebras of a short shape of the row at `(0, …, 0)` are all algebras in the first power. -/
theorem mem_rowAlg_zero_iff (hJ : ∀ i, (J i).len ≤ 1) {x : ((ihom (NDelta.over.{u} J)).obj
      (deltaPower (π.app (op (zeroIndex m))) 1 (1 : ℕ) : SSet.{u})) _⦋0⦌} :
    x ∈ (rowAlg π 1 (1 : ℕ) J (zeroIndex m)).obj (op ⦋0⦌) ↔ IsDeltaAlg (NDelta.overProj.{u} J)
      (deltaPower.proj (π.app (op (zeroIndex m))) 1 (1 : ℕ)) ((homVertexEquiv _ _).symm x) := by
  obtain ⟨hp, hg⟩ := ComparisonTheorems.TCPresentation.hasGoodRelativeTensorProducts_deltaPower_one
    (hπ (op (zeroIndex m))) hgood
  refine ⟨fun hx => (vertex_mem_fullSubcomplex_iff _).1 hx.1.2, fun hx => ?_⟩
  refine compositeAlg_le_rowAlg_zero _ ⟨⟨(vertex_mem_fibre_iff _ _ _).2 ?_,
    (vertex_mem_fullSubcomplex_iff _).2 hx⟩, (vertex_mem_fullSubcomplex_iff _).2
      (ComparisonTheorems.TCPresentation.isComposite_of_le_one hp hg hJ hx)⟩
  exact (Equiv.symm_apply_eq _).1 ((homVertexEquiv_symm_ihom_map _ _).trans hx.1)

/-- Equivalences of algebras of the row at `(0, …, 0)` lift along restriction of a short shape to
two disjoint ends. -/
theorem liftsEquivalences_rowAlgRestrict_zero (hJ : ∀ i, (J i).len ≤ 1) {f g : I ⟶ J}
    (hf : ∀ i, Mono (f i)) (hg : ∀ i, Mono (g i)) {i : Fin 1} (hfg : ∀ x y, f i x ≠ g i y) :
    LiftsEquivalences (lift (rowAlgRestrict (1 : ℕ) hπ hdeg le_rfl hgood (zeroIndex m) f)
      (rowAlgRestrict (1 : ℕ) hπ hdeg le_rfl hgood (zeroIndex m) g)) := by
  have := Checks.MoritaMapping.mono_overMap.{u} f hf
  have := Checks.MoritaMapping.mono_overMap.{u} g hg
  have := innerFibration_deltaPower_proj (hπ (op (zeroIndex m))) (n := 1) (1 : ℕ)
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have hp := (ComparisonTheorems.TCPresentation.hasGoodRelativeTensorProducts_deltaPower_one
    (hπ (op (zeroIndex m))) hgood).1.isCoCartesianFibration
  refine liftsEquivalences_lift_of_restrict
    (q := deltaPower.proj (π.app (op (zeroIndex m))) 1 (1 : ℕ)) (v := NDelta.overProj.{u} J)
    (Checks.MoritaMapping.overMap_app_ne.{u} hfg) rfl rfl
    (rowAlg_eq_inf_fullSubcomplex _ J _) (rowAlg_eq_inf_fullSubcomplex _ I _)
    (rowAlg_eq_inf_fullSubcomplex _ I _) (fun x y hxy hx => ?_)
    (rowAlgRestrict_ι _ hπ hdeg le_rfl hgood _ f) (rowAlgRestrict_ι _ hπ hdeg le_rfl hgood _ g)
  exact (mem_rowAlg_zero_iff hπ hgood hJ).2
    (Checks.MoritaMapping.isDeltaAlg_of_areNaturallyEquivalentOver hp hxy
      ((mem_rowAlg_zero_iff hπ hgood hJ).1 hx))

end Supplements
