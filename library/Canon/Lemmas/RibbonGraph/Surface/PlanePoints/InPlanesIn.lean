/-
Objects of several copies of the plane placed inside planes of other copies.
-/
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.InPlanes

/-!
# Copies of the plane inside copies of the plane

Embeddings of the plane in itself, grouped by a map of finite ordinals, turn objects of one
family of copies of the plane into objects of another. Placing the result inside embedded planes
of a surface is the same as placing the original objects inside the composite planes.

## Main definitions

* `RibbonGraphB.SkeinCat.inPlanesIn`: the functor between the families of copies.

## Main statements

* `RibbonGraphB.SkeinCat.inPlanesIn_comp_inPlanes`: planes inside planes.
* `RibbonGraphB.SkeinCat.inPlanesIn_comp_eval`: a copy that holds one whole plane.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

namespace SkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (ℝ × ℝ) N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] {U : Opens N} {r s : ℕ}
  {φ : Fin r → PlaneEmbedding N} (hφ : PlaneEmbedding.PairwiseDisjoint φ)
  (hle : ∀ i, (φ i).range ≤ U)

/-- Objects inside planes are linear in each variable. -/
theorem isSlotwiseLinear_inPlanes :
    (inPlanes k θ (C := C) hφ hle).IsSlotwiseLinear k := by
  have hJ := isMultilinear_juxtaposeFamily k θ (C := C) hle hφ
  have hupd : ∀ {P Q : Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)} (f : P ⟶ Q) (j : Fin r)
      (u : P j ⟶ Q j), (Functor.pi fun i => planeInduced k θ (φ i)).map (Function.update f j u) =
        Function.update ((Functor.pi fun i => planeInduced k θ (φ i)).map f) j
          ((planeInduced k θ (φ j)).map u) := fun f j u => funext fun i =>
    Function.apply_update (fun i => (planeInduced k θ (φ i)).map) f j u i
  have hadd := fun j => induced_additive k θ (C := C) (φ j).toFun (φ j).contMDiff (φ j).injective
    (φ j).det_pos fun p (_ : p ∈ (⊤ : Opens (ℝ × ℝ))) => (φ j).mem_range p
  refine ⟨fun f j g g' => ?_, fun f j a g => ?_⟩
  · show (juxtaposeFamily k θ hle hφ).map _ = _
    have := hadd j
    rw [hupd, Functor.map_add]
    erw [hJ.map_update_add]
    exact congrArg₂ (· + ·) (congrArg _ (hupd f j g)).symm (congrArg _ (hupd f j g')).symm
  · show (juxtaposeFamily k θ hle hφ).map _ = _
    rw [hupd, induced_map_smul k θ (φ j).toFun (φ j).contMDiff (φ j).injective (φ j).det_pos]
    erw [hJ.map_update_smul]
    exact congrArg (a • ·) (congrArg _ (hupd f j g)).symm

variable (t : Fin s → Fin r) {κ : Fin s → PlaneEmbedding (ℝ × ℝ)}
  (hκ : ∀ i i', i ≠ i' → t i = t i' →
    _root_.Disjoint ((κ i).range : Set (ℝ × ℝ)) (κ i').range)

/-- Objects of copies of the plane inside the planes `κ` of the copies `t`. -/
def inPlanesIn : (Fin s → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) ⥤
    (Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) :=
  Functor.pi' fun j =>
    Pi.comap (fun _ => SkeinCat k θ (⊤ : Opens (ℝ × ℝ))) (fun m => (planeFibre t j m).1) ⋙
      inPlanes k θ (pairwiseDisjoint_fibre t hκ j) fun _ => le_top

/-- Changing one variable changes one copy. -/
theorem inPlanesIn_map_update {P Q : Fin s → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)}
    (f : P ⟶ Q) (j : Fin r) (m : Fin (Fintype.card {i // t i = j}))
    (g : P (planeFibre t j m).1 ⟶ Q (planeFibre t j m).1) :
    (inPlanesIn k θ t hκ).map (Function.update f (planeFibre t j m).1 g) =
      Function.update ((inPlanesIn k θ t hκ).map f) j
        ((inPlanes k θ (pairwiseDisjoint_fibre t hκ j) fun _ => le_top).map
          (Function.update ((Pi.comap (fun _ => SkeinCat k θ (⊤ : Opens (ℝ × ℝ)))
            fun m => (planeFibre t j m).1).map f) m g)) := by
  refine Function.eq_update_iff.2 ⟨?_, fun j' hj' => ?_⟩
  · exact congrArg (inPlanes k θ (pairwiseDisjoint_fibre t hκ j) fun _ => le_top).map
      (Function.update_comp_eq_of_injective' f
        (fun _ _ e => (planeFibre t j).injective (Subtype.ext e)) m g)
  · refine congrArg (inPlanes k θ (pairwiseDisjoint_fibre t hκ j') fun _ => le_top).map
      (funext fun m' => Function.update_of_ne (fun e => hj' ?_) _ _)
    exact (planeFibre t j' m').2.symm.trans ((congrArg t e).trans (planeFibre t j m).2)

/-- **Planes inside planes**: placing copies inside copies, and these inside embedded planes, is
placing the copies inside the composite planes. -/
theorem inPlanesIn_comp_inPlanes {ψ : Fin s → PlaneEmbedding N}
    (hψ : PlaneEmbedding.PairwiseDisjoint ψ) (hψU : ∀ i, (ψ i).range ≤ U)
    (h : ∀ i, (ψ i).toFun = (φ (t i)).toFun ∘ (κ i).toFun) :
    inPlanesIn k θ t hκ ⋙ inPlanes k θ (C := C) hφ hle = inPlanes k θ hψ hψU := by
  have hmm : ∀ i (z : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)),
      tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (φ (t i)).toFun
          (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (κ i).toFun z) =
        tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ψ i).toFun z := fun i z => by
    rw [h i]
    exact (tangentMap_comp_at _ ((φ (t i)).contMDiff.mdifferentiableAt (by simp))
      ((κ i).contMDiff.mdifferentiableAt (by simp))).symm
  have ho : ∀ A, (inPlanesIn k θ t hκ ⋙ inPlanes k θ hφ hle).obj A =
      (inPlanes k θ (C := C) hψ hψU).obj A := fun A => by
    refine (obj_boundary k θ _).symm.trans (Eq.trans (congrArg (obj k θ)
      (SurfaceBoundary.ext_pts ?_)) (obj_boundary k θ _))
    have hin : ∀ j, (boundary k θ ((inPlanesIn k θ t hκ).obj A j)).pts =
        ⋃ m, (fun a => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (κ (planeFibre t j m).1).toFun a.1,
          a.2)) '' (boundary k θ (A (planeFibre t j m).1)).pts := fun j =>
      pts_inPlanes_obj k θ (pairwiseDisjoint_fibre t hκ j) (fun _ => le_top) _
    show (boundary k θ ((inPlanes k θ hφ hle).obj ((inPlanesIn k θ t hκ).obj A))).pts = _
    rw [pts_inPlanes_obj, pts_inPlanes_obj]
    simp only [hin, image_iUnion, image_image]
    ext z
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨j, m, a, ha, rfl⟩
      exact ⟨(planeFibre t j m).1, a, ha, by rw [← hmm, (planeFibre t j m).2]⟩
    · rintro ⟨i, a, ha, rfl⟩
      obtain ⟨m, hm⟩ := (planeFibre t (t i)).surjective ⟨i, rfl⟩
      exact ⟨t i, m, a, hm ▸ ha, by rw [hm, hmm]⟩
  refine CategoryTheory.Functor.ext ho fun P Q f => ?_
  induction f using pi_hom_induction with
  | @diagrams P Q T =>
    choose S hS hSf using fun j => exists_inPlanes_map_eq_homMk k θ (pairwiseDisjoint_fibre t hκ j)
      (U := ⊤) (fun _ => le_top)
      ((Pi.comap (fun _ => SkeinCat k θ (⊤ : Opens (ℝ × ℝ))) fun m => (planeFibre t j m).1).map
        (fun i => homMk k θ (T i) : P ⟶ Q)) (fun m => T (planeFibre t j m).1) fun _ => rfl
    obtain ⟨D, hD, hDf⟩ := exists_inPlanes_map_eq_homMk k θ hφ hle
      ((inPlanesIn k θ t hκ).map (fun i => homMk k θ (T i) : P ⟶ Q)) S hS
    obtain ⟨D', hD', hD'f⟩ := exists_inPlanes_map_eq_homMk k θ hψ hψU
      (fun i => homMk k θ (T i) : P ⟶ Q) T fun _ => rfl
    refine eq_eqToHom_comp_of_arrow_mk_eq ?_ (ho P) (ho Q)
    refine (congrArg Arrow.mk hD).trans (Eq.trans ?_ (congrArg Arrow.mk hD').symm)
    refine arrow_mk_homMk_eq_of_figure_eq k θ (congrArg (boundary k θ) (ho P))
      (congrArg (boundary k θ) (ho Q)) ?_
    refine hD'f.trans (Eq.trans ?_ hDf.symm)
    have hmap : ∀ i, ((T i).figure.map (κ i).toFun).map (φ (t i)).toFun =
        (T i).figure.map (ψ i).toFun := fun i => by
      rw [h i]
      exact SurfaceFigure.map_map _ (fun p => (κ i).contMDiff.mdifferentiableAt (by simp))
        fun p => (φ (t i)).contMDiff.mdifferentiableAt (by simp)
    refine le_antisymm (iSup_le fun i => ?_) (iSup_le fun j => ?_)
    · obtain ⟨m, hm⟩ := (planeFibre t (t i)).surjective ⟨i, rfl⟩
      refine le_iSup_of_le (t i) (le_trans ?_
        (congrArg (SurfaceFigure.map (φ (t i)).toFun) (hSf (t i))).ge)
      rw [SurfaceFigure.map_iSup]
      exact le_iSup_of_le m (le_of_eq ((hmap i).symm.trans (congrArg
        (fun a => ((T a).figure.map (κ a).toFun).map (φ (t i)).toFun)
          (congrArg Subtype.val hm).symm)))
    · refine (congrArg (SurfaceFigure.map (φ j).toFun) (hSf j)).le.trans ?_
      rw [SurfaceFigure.map_iSup]
      refine iSup_le fun m => le_iSup_of_le (planeFibre t j m).1 (le_of_eq ?_)
      exact (congrArg (fun q => ((T (planeFibre t j m).1).figure.map
        (κ (planeFibre t j m).1).toFun).map (φ q).toFun) (planeFibre t j m).2.symm).trans
          (hmap _)
  | comp f g hf hg =>
    rw [Functor.map_comp, hf, hg, Functor.map_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  | zero f i =>
    obtain ⟨j, m, rfl⟩ : ∃ j m, (planeFibre t j m).1 = i :=
      ⟨t i, (planeFibre t (t i)).symm ⟨i, rfl⟩,
        congrArg Subtype.val ((planeFibre t (t i)).apply_symm_apply ⟨i, rfl⟩)⟩
    rw [Functor.comp_map, inPlanesIn_map_update,
      (isSlotwiseLinear_inPlanes k θ _ _).map_update_zero _ m,
      (isSlotwiseLinear_inPlanes k θ hψ hψU).map_update_zero, Limits.zero_comp, Limits.comp_zero]
    exact (isSlotwiseLinear_inPlanes k θ hφ hle).map_update_zero _ j
  | add f i g g' hg hg' =>
    obtain ⟨j, m, rfl⟩ : ∃ j m, (planeFibre t j m).1 = i :=
      ⟨t i, (planeFibre t (t i)).symm ⟨i, rfl⟩,
        congrArg Subtype.val ((planeFibre t (t i)).apply_symm_apply ⟨i, rfl⟩)⟩
    rw [Functor.comp_map, inPlanesIn_map_update] at hg hg' ⊢
    rw [(isSlotwiseLinear_inPlanes k θ _ _).map_update_add _ m,
      (isSlotwiseLinear_inPlanes k θ hψ hψU).map_update_add, Preadditive.add_comp,
      Preadditive.comp_add, ← hg, ← hg']
    exact (isSlotwiseLinear_inPlanes k θ hφ hle).map_update_add _ j _ _
  | smul f i a g hg =>
    obtain ⟨j, m, rfl⟩ : ∃ j m, (planeFibre t j m).1 = i :=
      ⟨t i, (planeFibre t (t i)).symm ⟨i, rfl⟩,
        congrArg Subtype.val ((planeFibre t (t i)).apply_symm_apply ⟨i, rfl⟩)⟩
    rw [Functor.comp_map, inPlanesIn_map_update] at hg ⊢
    rw [(isSlotwiseLinear_inPlanes k θ _ _).map_update_smul _ m,
      (isSlotwiseLinear_inPlanes k θ hψ hψU).map_update_smul, Linear.smul_comp, Linear.comp_smul,
      ← hg]
    exact (isSlotwiseLinear_inPlanes k θ hφ hle).map_update_smul _ j a _

/-- One plane which is the plane itself leaves objects where they are. -/
theorem inPlanes_eq_eval_of_id {n : ℕ} {χ : Fin n → PlaneEmbedding (ℝ × ℝ)}
    (hχ : PlaneEmbedding.PairwiseDisjoint χ) (m : Fin n) (huniq : ∀ m', m' = m)
    (hid : (χ m).toFun = id) :
    inPlanes k θ (C := C) hχ (fun _ => le_top) = Pi.eval _ m := by
  let _ : Unique (Fin n) := ⟨⟨m⟩, huniq⟩
  have ho : ∀ A, (inPlanes k θ (C := C) hχ fun _ => le_top).obj A = A m := fun A => by
    refine (obj_boundary k θ _).symm.trans (Eq.trans (congrArg (obj k θ)
      (SurfaceBoundary.ext_pts ?_)) (obj_boundary k θ _))
    rw [pts_inPlanes_obj, ← iSup_eq_iUnion, iSup_unique]
    show (fun a : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool =>
      (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (χ m).toFun a.1, a.2)) '' _ = _
    rw [hid, tangentMap_id]
    exact image_id _
  refine CategoryTheory.Functor.ext ho fun P Q f => ?_
  have hJ := isSlotwiseLinear_inPlanes k θ (C := C) (U := ⊤) hχ fun _ => le_top
  induction f using pi_hom_induction with
  | @diagrams P Q T =>
    obtain ⟨D, hD, hDf⟩ := exists_inPlanes_map_eq_homMk k θ hχ (U := ⊤) (fun _ => le_top)
      (fun i => homMk k θ (T i) : P ⟶ Q) T fun _ => rfl
    refine eq_eqToHom_comp_of_arrow_mk_eq ?_ (ho P) (ho Q)
    refine (congrArg Arrow.mk hD).trans ?_
    refine arrow_mk_homMk_eq_of_figure_eq k θ (congrArg (boundary k θ) (ho P))
      (congrArg (boundary k θ) (ho Q)) ?_
    refine Eq.trans ?_ (hDf.trans (iSup_unique _)).symm
    show (T m).figure = (T m).figure.map (χ m).toFun
    rw [hid, SurfaceFigure.map_id]
  | comp f g hf hg =>
    rw [Functor.map_comp, hf, hg, Functor.map_comp]
    simp only [Category.assoc]
    erw [eqToHom_trans_assoc]
    simp
  | zero f i =>
    obtain rfl := huniq i
    rw [hJ.map_update_zero]
    simp [Pi.eval]
  | add f i g g' hg hg' =>
    obtain rfl := huniq i
    rw [hJ.map_update_add, hg, hg']
    simp [Pi.eval]
  | smul f i a g hg =>
    obtain rfl := huniq i
    rw [hJ.map_update_smul, hg]
    simp [Pi.eval]

/-- **A copy that holds one whole plane** gets the object of that plane. -/
theorem inPlanesIn_comp_eval (j : Fin r) (i : Fin s) (hfib : ∀ i', t i' = j ↔ i' = i)
    (hid : (κ i).toFun = id) :
    inPlanesIn k θ (C := C) t hκ ⋙ Pi.eval _ j = Pi.eval _ i := by
  obtain ⟨m, hm⟩ := (planeFibre t j).surjective ⟨i, (hfib i).2 rfl⟩
  obtain rfl : (planeFibre t j m).1 = i := congrArg Subtype.val hm
  exact congrArg (Pi.comap (fun _ => SkeinCat k θ (⊤ : Opens (ℝ × ℝ)))
    (fun m => (planeFibre t j m).1) ⋙ ·)
      (inPlanes_eq_eval_of_id k θ (pairwiseDisjoint_fibre t hκ j) m
        (fun m' => (planeFibre t j).injective
          (Subtype.ext ((hfib _).1 (planeFibre t j m').2))) hid)

end SkeinCat

end RibbonGraphB

end
