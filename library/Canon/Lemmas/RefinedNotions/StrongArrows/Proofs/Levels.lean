import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.RowValues
import Canon.Lemmas.RefinedNotions.StrongArrows.Proofs.Algebras
import Canon.Lemmas.RefinedNotions.StrongArrows.Proofs.Points

/-!
# Algebras of strong arrows as chains of maps between algebras

An algebra of strong arrows of shape `(K, l)` has algebras of the row at `(0, …, 0)` as values at
the vertices of `K`, and it is a diagram of shape `K` in the algebras of the row `l`. Conversely, a
map whose values at the vertices are composite algebras is a composite algebra of strong arrows.

## Main results

* `RefinedNotions.exists_value`
* `RefinedNotions.exists_chains`
* `RefinedNotions.exists_isComposite_of_values`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat HigherCat.Bridge InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open CartesianMonoidalCategory (fst snd lift)
open ComparisonTheorems.TCPresentation.StrongArrows

namespace RefinedNotions

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {K T : SSet.{u}} {l : Fin m → SimplexCategory}
  {k : SegalGamma} {I : Fin n → SimplexCategory}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l : 𝒱.obj l ⟶ NFin.{u}))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
  (hc : IsCompatibleRows (nerve (DeltaCat.{u} 1)ᵒᵖ) π)
  (hI : ∀ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I, IsCompatibleRows (nerve (DeltaN.ActCell ξ)ᵒᵖ) π)
  (hn : 1 ≤ n) (v₀ : K _⦋0⦌)

/-- The strong arrows are constant over the pointed finite sets. -/
private theorem strongArrows_ι_map (v : K _⦋0⦌) :
    (strongArrows π K l).ι ≫ (ihom K).map (π.app (op l)) =
      ((strongArrows π K l).ι ≫ evalVertex (𝒱.obj (op l)) v ≫ π.app (op l)) ≫
        MonoidalClosed.curry (snd K NFin.{u}) := by
  have hv : MonoidalClosed.curry (snd K NFin.{u}) ≫ evalVertex NFin.{u} v = 𝟙 _ := by
    first
    | rw [comp_evalVertex, MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.lift_snd]
    | exact curry_snd_evalVertex v
  refine Eq.trans ?_ (congrArg (fun z => ((strongArrows π K l).ι ≫ z) ≫ _)
    (map_evalVertex (π.app (op l)) v))
  ext Δ ⟨x, hx⟩
  obtain ⟨z, hz⟩ := hx.1
  change ((ihom K).map (π.app (op l))).app Δ x = (MonoidalClosed.curry (snd K NFin.{u})).app Δ
    ((evalVertex NFin.{u} v).app Δ (((ihom K).map (π.app (op l))).app Δ x))
  rw [← hz]
  exact congrArg (fun φ => (MonoidalClosed.curry (snd K NFin.{u})).app Δ (φ.app Δ z)) hv.symm

include hπ hdeg hc hI hn

/-- The values of algebras of strong arrows at a vertex are algebras of the row at `(0, …, 0)`. -/
theorem exists_value (v : K _⦋0⦌) :
    ∃ a : (compositeAlg (deltaPower.proj (strongProj π K l v₀) n k) I : SSet.{u}) ⟶
        (rowAlg π n k I (zeroIndex m) : SSet.{u}),
      a ≫ rowMaps π n k I (zeroIndex m) = algMaps (strongProj π K l v₀) n k I ≫
        (ihom (NDelta.over.{u} I)).map ((ihom _).map (strongEval π K l v) ▷ NDelta.{u} n) := by
  let C := compositeAlg (deltaPower.proj (strongProj π K l v₀) n k) I
  suffices h : ∃ a, a ≫ algMaps (π.app (op (zeroIndex m))) n k I =
      algMaps (strongProj π K l v₀) n k I ≫ (ihom (NDelta.over.{u} I)).map
        ((ihom _).map (strongEval π K l v) ▷ NDelta.{u} n) by
    obtain ⟨a, ha⟩ := h
    exact ⟨a ≫ Subcomplex.homOfLE (rowAlg_zeroIndex π n k I).ge, ha⟩
  refine exists_hom_compositeAlg _ ?_ ?_ fun t => ?_
  · rw [total_comp_map, Category.assoc]
    refine (congrArg (_ ≫ ·) (strongEval_over v₀ v)).trans ?_
    have h := total_comp_algMaps (𝟙 (C : SSet.{u}))
    rwa [Category.id_comp] at h
  · rw [uncurry_comp_map_snd]
    have h := uncurry_comp_algMaps_snd (𝟙 (C : SSet.{u}))
    rwa [Category.id_comp] at h
  · obtain ⟨M, hM, e⟩ := exists_isComposite t
    refine ⟨_, (isComposite_strongProj_iff hπ hdeg hc hI hn k v₀ M).1 hM v, ?_⟩
    rw [Category.assoc, deltaPowerPush_ι, ← Category.assoc, e]
    exact (homVertexEquiv_symm_ihom_map _ _).symm

omit hc hI hn in
/-- The values of algebras of strong arrows as members of the diagrams that they give. -/
theorem value_shift (v : K _⦋0⦌) {a : (compositeAlg (deltaPower.proj (strongProj π K l v₀) n k) I :
      SSet.{u}) ⟶ (rowAlg π n k I (zeroIndex m) : SSet.{u})}
    (ha : a ≫ rowMaps π n k I (zeroIndex m) = algMaps (strongProj π K l v₀) n k I ≫
      (ihom (NDelta.over.{u} I)).map ((ihom _).map (strongEval π K l v) ▷ NDelta.{u} n)) :
    (a ≫ rowAlgShift k I hπ hdeg (toZero l)) ≫ rowMaps π n k I l =
      lift (SSet.const v) (𝟙 _) ≫ exchanged (algMaps (strongProj π K l v₀) n k I ≫
        (ihom _).map ((ihom _).map (strongArrows π K l).ι ▷ _)) := by
  rw [lift_const_exchanged, Category.assoc, rowAlgShift_incl, ← Category.assoc, ha]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  rw [map_comp_map, map_comp_map, strongEval_comp_map]

/-- Algebras of strong arrows as diagrams in the algebras of a row. -/
theorem exists_chains :
    ∃ b : K ⊗ (compositeAlg (deltaPower.proj (strongProj π K l v₀) n k) I : SSet.{u}) ⟶
        (rowAlg π n k I l : SSet.{u}),
      b ≫ rowMaps π n k I l = exchanged (algMaps (strongProj π K l v₀) n k I ≫
        (ihom _).map ((ihom _).map (strongArrows π K l).ι ▷ _)) := by
  let C := compositeAlg (deltaPower.proj (strongProj π K l v₀) n k) I
  have h := total_comp_algMaps (𝟙 (C : SSet.{u}))
  have h' := uncurry_comp_algMaps_snd (𝟙 (C : SSet.{u}))
  rw [Category.id_comp] at h h'
  refine exists_hom_rowAlg _ ?_ ?_ fun t => ?_
  · have e : total (algMaps (strongProj π K l v₀) n k I) ≫ (strongArrows π K l).ι ≫
        (ihom K).map (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) =
          (_ ◁ (fst _ _ ≫ NDelta.overProj.{u} I) ≫ gammaBase.{u} n k) ≫
            MonoidalClosed.curry (snd K NFin.{u}) :=
      (congrArg (_ ≫ ·) (strongArrows_ι_map v₀)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h))
    rw [total_exchanged, total_comp_map, Category.assoc, ← MonoidalClosed.uncurry_natural_right,
      Category.assoc, e, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    refine (congrArg (_ ≫ ·) (CartesianMonoidalCategory.whiskerLeft_snd _ _)).trans ?_
    rw [← Category.assoc, reorder_hom, CartesianMonoidalCategory.lift_snd, ← Category.assoc]
    exact congrArg (· ≫ _) (by cat_disch)
  · rw [uncurry_exchanged_snd, uncurry_comp_map_snd, h',
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  · obtain ⟨v, x⟩ := t
    obtain ⟨a, ha⟩ := exists_value hπ hdeg hc hI hn v₀ v
    have e := congrArg (fun φ => φ.app _ x) (value_shift hπ hdeg v₀ v ha)
    refine ⟨_, e.trans (congrArg ((exchanged _).app _) (Prod.ext (SSet.const_app_vertex v x) rfl))⟩

/-- Maps whose values at the vertices are composite algebras are composite algebras. -/
theorem exists_isComposite_of_values (M : NDelta.over.{u} I ⟶
      (ihom (gammaUnder.{u}.obj (op k))).obj (strongArrows π K l : SSet.{u}) ⊗ NDelta.{u} n)
    (hM : ∀ v, ∃ c, DeltaAlg.IsComposite (deltaPower.proj (π.app (op (zeroIndex m))) n k) I c ∧
      c ≫ (deltaPower (π.app (op (zeroIndex m))) n k).ι =
        M ≫ (ihom _).map (strongEval π K l v) ▷ NDelta.{u} n) :
    ∃ c, DeltaAlg.IsComposite (deltaPower.proj (strongProj π K l v₀) n k) I c ∧
      c ≫ (deltaPower (strongProj π K l v₀) n k).ι = M := by
  have hr : Subcomplex.range M ≤ deltaPower (strongProj π K l v₀) n k := by
    have h₁ : M ≫ fst _ _ ≫ (ihom _).map (strongProj π K l v₀) =
        M ≫ snd _ _ ≫ MonoidalClosed.curry (gammaBase.{u} n k) := by
      obtain ⟨c, -, e⟩ := hM v₀
      have h := congrArg (c ≫ ·) (deltaPower_ι_fst_comp (π.app (op (zeroIndex m))) n k)
      simp only [← Category.assoc c, e, Category.assoc,
        CartesianMonoidalCategory.whiskerRight_fst_assoc,
        CartesianMonoidalCategory.whiskerRight_snd_assoc] at h
      refine Eq.trans ?_ h
      refine congrArg (M ≫ fst _ _ ≫ ·) (Eq.trans ?_ ((ihom _).map_comp _ _))
      exact congrArg (ihom _).map (strongEval_over v₀ v₀).symm
    have h₂ := range_le_fullSubcomplex (P := {x | ∀ e : (gammaUnder.{u}.obj (op k)) _⦋1⦌,
      IsCoCartesianEdge (strongProj π K l v₀) (((homVertexEquiv _ _).symm x).app _ e)})
        (M ≫ fst _ _) fun o e => isCoCartesianEdge_strongProj
          (fun l => (hπ l).isCoCartesianFibration) hdeg v₀ fun v => by
      obtain ⟨c, -, hv⟩ := hM v
      have hv' : (c ≫ (deltaPower (π.app (op (zeroIndex m))) n k).ι) ≫ fst _ _ =
          (M ≫ fst _ _) ≫ (ihom _).map (strongEval π K l v) := by
        rw [hv, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
      have h := (vertex_mem_fullSubcomplex_iff _).1 (c.app _ o).2.2 e
      have h' := congrArg (fun φ => ((homVertexEquiv _ _).symm (φ.app _ o)).app _ e) hv'
      have h'' := congrArg (fun φ => φ.app _ e)
        (homVertexEquiv_symm_ihom_map (strongEval π K l v) ((M ≫ fst _ _).app _ o))
      exact (congrArg (IsCoCartesianEdge _) (h'.trans h'')).mp h
    rintro Δ _ ⟨x, rfl⟩
    have h := congrArg (fun φ : NDelta.over.{u} I ⟶ _ => φ.app Δ x) h₁
    exact ⟨h, h₂ _ ⟨x, rfl⟩⟩
  refine ⟨Subcomplex.lift M hr, (isComposite_strongProj_iff hπ hdeg hc hI hn k v₀ _).2 fun v => ?_,
    Subcomplex.lift_ι M hr⟩
  obtain ⟨c, hc, e⟩ := hM v
  convert hc
  rw [← cancel_mono (deltaPower (π.app (op (zeroIndex m))) n k).ι, e, Category.assoc,
    deltaPowerPush_ι, Subcomplex.lift_ι_assoc]

end RefinedNotions
