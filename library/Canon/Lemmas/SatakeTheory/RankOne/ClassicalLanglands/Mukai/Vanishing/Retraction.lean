import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Pullback
import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.CocycleClass
import Canon.Lemmas.ClassicalLanglands.Mukai.Vanishing.Sections
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Approximation.ModuleModel

/-!
# Čech cocycles and retractions

Let `σ` be a section of `m : P ⟶ X` and `W` an open of `P` containing the image of `σ` on which
the terms of the pulled back Čech complex are acyclic. A Čech cocycle of `M` whose pullback has
class zero is then a coboundary: restricted to `W` the pullback is a coboundary, and `σ` takes
it back.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_d_eq_of_retraction`
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X P : Scheme.{u}} {m : P ⟶ X} {σ : X ⟶ P} (hσ : σ ≫ m = 𝟙 X) (M : X.Modules)

include hσ in
lemma preimage_preimage_of_comp_eq_id (U : X.Opens) : σ ⁻¹ᵁ (m ⁻¹ᵁ U) = U := by
  rw [← Scheme.Hom.comp_preimage, hσ, Scheme.Hom.id_preimage]

/-- For a section `σ` of `m`, the map `m^* M ⟶ σ_* M` restricting pulled back sections. -/
def retractionMap : (Modules.pullback m).obj M ⟶ (pushforward σ).obj M :=
  ((pullbackPushforwardAdjunction m).homEquiv M ((pushforward σ).obj M)).symm
    ((pushforwardId X).inv.app M ≫ (pushforwardCongr hσ.symm).hom.app M ≫
      (pushforwardComp σ m).inv.app M)

lemma retractionMap_pullbackSection {U : X.Opens} {D : P.Opens} (hD : D ≤ m ⁻¹ᵁ U)
    (h : σ ⁻¹ᵁ D ≤ U) (x : Γ(M, U)) :
    (retractionMap hσ M).app D (pullbackSectionHom m M hD x) = M.res h x := by
  refine (homEquiv_symm_app_pullbackSection m _ hD x).trans ?_
  simp only [Modules.Hom.comp_app, pushforwardId_inv_app_app, pushforwardCongr_hom_app_app,
    pushforwardComp_inv_app_app, Category.comp_id]
  exact res_res (preimage_preimage_of_comp_eq_id hσ U).le (σ.preimage_mono hD) x

variable {ι : Type} [LinearOrder ι] [Fintype ι] (U : ι → X.Opens)

omit [LinearOrder ι] [Fintype ι] in
lemma inf_preimageCover_inf_top_le (s : Finset ι) :
    s.inf (preimageCover m U) ⊓ ⊤ ≤ m ⁻¹ᵁ (s.inf U ⊓ ⊤) := by
  simp [inf_preimageCover]

include hσ in
omit [LinearOrder ι] [Fintype ι] in
lemma inf_inf_top_le_preimage {W : P.Opens} (hW : σ ⁻¹ᵁ W = ⊤) (s : Finset ι) :
    s.inf U ⊓ ⊤ ≤ σ ⁻¹ᵁ (s.inf (preimageCover m U) ⊓ W) := by
  rw [Scheme.Hom.preimage_inf, inf_preimageCover, preimage_preimage_of_comp_eq_id hσ, hW]

/-- Take a section of a pulled back module over the members of the cover in `W` back along `σ`. -/
def retractSection {W : P.Opens} (hW : σ ⁻¹ᵁ W = ⊤) (s : Finset ι) :
    Γ((Modules.pullback m).obj M, s.inf (preimageCover m U) ⊓ W) →+ Γ(M, s.inf U ⊓ ⊤) :=
  (M.presheaf.map (homOfLE (inf_inf_top_le_preimage hσ U hW s)).op).hom.comp
    ((retractionMap hσ M).app _).hom

omit [LinearOrder ι] [Fintype ι] in
lemma retractSection_res {W : P.Opens} (hW : σ ⁻¹ᵁ W = ⊤) {s t : Finset ι} (h : s ⊆ t)
    (y : Γ((Modules.pullback m).obj M, s.inf (preimageCover m U) ⊓ W)) :
    retractSection hσ M U hW t
        (Modules.res _ (inf_le_inf_right W (Finset.inf_mono h)) y) =
      M.res (inf_le_inf_right ⊤ (Finset.inf_mono h)) (retractSection hσ M U hW s y) := by
  refine (congrArg (M.res _) (res_app (retractionMap hσ M) _ y).symm).trans ?_
  exact (res_res _ _ _).trans (res_res (M := M) _ _ _).symm

include hσ in
/-- **Retraction of coboundaries.** A cocycle of `M` is a coboundary if the pulled back module
has no cohomology in its degree. -/
theorem exists_d_eq_of_retraction (hU : ⨆ i, U i = ⊤) {W : P.Opens} (hW : σ ⁻¹ᵁ W = ⊤)
    (hac : ∀ k, ((cechComplex (preimageCover m U) ((Modules.pullback m).obj M)).X k).IsAcyclicOn W)
    {n : ℕ} (h : ∀ β : openCohomology (⊤ : P.Opens) ((Modules.pullback m).obj M) (n + 1), β = 0)
    (c : Γ((cechComplex U M).X (n + 1), ⊤))
    (hc : ((cechComplex U M).d (n + 1) (n + 1 + 1)).app ⊤ c = 0) :
    ∃ t, ((cechComplex U M).d n (n + 1)).app ⊤ t = c := by
  let G := (Modules.pullback m).obj M
  let U' := preimageCover m U
  have hU' : ⨆ i, U' i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hU]
    rfl
  let K := cechComplex U' G
  let eP (V : P.Opens) (k : ℕ) := cechSectionsEquiv (𝟙 P) U' G V k
  let eX (k : ℕ) := cechSectionsEquiv (𝟙 X) U M ⊤ k
  let c' := (eP ⊤ (n + 1)).symm fun s ↦
    (pullbackSectionHom m M (inf_preimageCover_inf_top_le U s.1) (eX (n + 1) c s) :)
  have hc' (s : FinsetComplex.Simplex ι (n + 1)) :
      cechSectionsProj (𝟙 P) U' G ⊤ (n + 1) s.1 c' =
        pullbackSectionHom m M (inf_preimageCover_inf_top_le U s.1)
          (cechSectionsProj (𝟙 X) U M ⊤ (n + 1) s.1 c) :=
    congrFun ((eP ⊤ (n + 1)).apply_symm_apply _) s
  have hd : baseSectionsMap (𝟙 P) (K.d (n + 1) (n + 1 + 1)) ⊤ c' = 0 := by
    refine (eP ⊤ (n + 1 + 1)).injective (funext fun t ↦ ?_)
    rw [map_zero]
    refine (cechSectionsProj_d (𝟙 P) U' G ⊤ t.2 c').trans ?_
    have e := cechSectionsProj_d (𝟙 X) U M ⊤ t.2 c
    have h0 : baseSectionsMap (𝟙 X) ((cechComplex U M).d (n + 1) (n + 1 + 1)) ⊤ c = 0 := hc
    rw [h0, map_zero] at e
    refine Eq.trans ?_ ((congrArg (pullbackSectionHom m M (inf_preimageCover_inf_top_le U t.1))
      e).symm.trans
      (map_zero _))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [map_zsmul, hc' ⟨t.1.erase i, by rw [Finset.card_erase_of_mem hi, t.2]; rfl⟩]
    refine congrArg (_ • ·) ?_
    exact (res_pullbackSection M _ _ _).trans (pullbackSection_res M _ _ _).symm
  obtain ⟨z, hz⟩ := exists_app_eq_of_exact
    (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk (kernel.ι (K.d (n + 1) (n + 1 + 1))) _
      (kernel.condition _)) (kernelIsKernel _)) ⊤ c' hd
  have hK := exact_cechComplex (U := U') G hU'
  have := (exact_cechAugmentation (U := U') G hU').2
  have hε := (exact_cechAugmentation (U := U') G hU').1
  have hcl : cycleClass hK (cechAugmentation U' G) (cechAugmentation_comp_d U' G) hε
      (Modules.res _ (le_top : W ≤ ⊤) z) = 0 := by
    rw [cycleClass_res, h (cycleClass hK _ _ hε z), openCohomologyRes, Abelian.Ext.comp_zero]
  obtain ⟨t, ht⟩ := exists_eq_d_of_cycleClass_eq_zero hK _ _ hε hac _ hcl
  rw [← res_app, hz] at ht
  let r := fun s : FinsetComplex.Simplex ι n ↦
    (retractSection hσ M U hW s.1 (eP W n t s) : baseSectionsModule (𝟙 X) M (s.1.inf U ⊓ ⊤))
  refine ⟨(eX n).symm r, (eX (n + 1)).injective (funext fun s ↦ ?_)⟩
  refine (cechSectionsProj_d (𝟙 X) U M ⊤ s.2 _).trans ?_
  have e := (cechSectionsProj_d (𝟙 P) U' G W s.2 t).symm.trans
    ((congrArg (cechSectionsProj (𝟙 P) U' G W (n + 1) s.1) ht).trans
      ((cechSectionsProj_res (𝟙 P) U' G ⊤ le_top c').trans
        (congrArg (baseSectionsRes (𝟙 P) G (inf_le_inf_left _ le_top)) (hc' s))))
  have e' := congrArg (retractSection hσ M U hW s.1) e
  refine Eq.trans ?_ (e'.trans ?_)
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [map_zsmul]
    refine congrArg (_ • ·) ?_
    refine Eq.trans ?_ (retractSection_res hσ M U hW (Finset.erase_subset i s.1) _).symm
    exact congrArg (M.res _) (congrFun ((eX n).apply_symm_apply r)
      ⟨s.1.erase i, by rw [Finset.card_erase_of_mem hi, s.2]; rfl⟩)
  · refine (congrArg (fun y ↦ retractSection hσ M U hW s.1 y)
      (res_pullbackSection M _ _ _)).trans ?_
    refine (congrArg (M.res _) (retractionMap_pullbackSection hσ M _ ?_ _)).trans ?_
    · rw [Scheme.Hom.preimage_inf, inf_preimageCover, preimage_preimage_of_comp_eq_id hσ, hW]
    · exact (res_res _ _ _).trans (res_self _)

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
