/-
Decompositions along surfaces moved by isotopies that keep the parts of the boundary.
-/
import Canon.Lemmas.Goldman.Loops.SmoothPush
import Canon.Lemmas.Sutured.Decomposition.Move
import Canon.Lemmas.Sutured.DiagramPushforward

/-!
# Decompositions of a moved surface

An isotopy of a sutured manifold without tori that keeps `R₊`, `R₋` and the annuli carries the
cut along a decomposing surface to the cut along the moved surface, so both surfaces give the
same decompositions.

## Main results

* `Sutured.DecomposingSurface.IsDecomposition.withTube_moved`: the decomposition is carried along.
* `Sutured.DecomposingSurface.isDecomposition_withTube_iff`: the moved surface has the same ones.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ' : SuturedManifold o'}

namespace DecomposingSurface

variable {S : DecomposingSurface γ} {G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M}

/-- Decompositions move along a preserving isotopy. -/
theorem IsDecomposition.withTube_moved (h : S.IsDecomposition γ') (hG : γ.IsPreservingIsotopy G)
    (hT : γ.tori = ∅) {T : S.Surface × ℝ → M} (hTube : IsDecomposingTube γ T)
    (hmove : ∀ p, T p = G 1 (S.tube p)) : (S.withTube T hTube).IsDecomposition γ' := by
  obtain rfl : T = fun p => G 1 (S.tube p) := funext hmove
  obtain ⟨F, hF, hrange, hFs, hpos, d, hd, hd0, hdA, hdr, hdann, hdp, hdm⟩ := h
  set e := (G 1).toHomeomorph with he
  have hea : ∀ x, e x = G 1 x := fun x => rfl
  set S' := S.withTube _ hTube with hS'
  have himg : ∀ A : Set (S.Surface × ℝ), (fun p => G 1 (S.tube p)) '' A = e '' (S.tube '' A) :=
    fun A => (image_image (G 1) S.tube A).symm
  have hside : ∀ σ, S'.side σ = e '' S.side σ := fun σ => himg _
  have hcut : S'.cut = e '' S.cut := by
    show ((fun p => G 1 (S.tube p)) '' {p : S.Surface × ℝ | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ =
      e '' ((S.tube '' {p : S.Surface × ℝ | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ)
    rw [image_compl_eq e.bijective]
    exact congrArg compl (himg _)
  have hP : e '' γ.rPlus = γ.rPlus := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (hG.mem_rPlus_iff 1 x).2 hx,
      fun hy => ⟨e.symm y, (hG.mem_rPlus_iff 1 _).1 (by rw [← hea, e.apply_symm_apply]; exact hy),
        e.apply_symm_apply y⟩⟩
  have hM : e '' γ.rMinus = γ.rMinus := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (hG.mem_rMinus_iff 1 x).2 hx,
      fun hy => ⟨e.symm y, (hG.mem_rMinus_iff 1 _).1 (by rw [← hea, e.apply_symm_apply]; exact hy),
        e.apply_symm_apply y⟩⟩
  have hA : e '' (γ.annuli ∪ γ.tori) = γ.annuli ∪ γ.tori := by
    rw [hT, union_empty]
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (hG.mem_annuli_iff 1 x).2 hx,
      fun hy => ⟨e.symm y, (hG.mem_annuli_iff 1 _).1 (by rw [← hea, e.apply_symm_apply]; exact hy),
        e.apply_symm_apply y⟩⟩
  have hN' : (S'.side 1 ∩ γ.rMinus) ∪ (S'.side (-1) ∩ γ.rPlus) =
      e '' ((S.side 1 ∩ γ.rMinus) ∪ (S.side (-1) ∩ γ.rPlus)) := by
    rw [image_union, image_inter e.injective, image_inter e.injective, hP, hM, hside, hside]
  have hy : ∀ y : ↥((S'.side 1 ∩ γ.rMinus) ∪ (S'.side (-1) ∩ γ.rPlus)), e.symm y ∈
      (S.side 1 ∩ γ.rMinus) ∪ (S.side (-1) ∩ γ.rPlus) := fun y => by
    obtain ⟨x, hx, hxy⟩ := hN'.subset y.2
    rwa [← hxy, e.symm_apply_apply]
  let κ : ↥((S'.side 1 ∩ γ.rMinus) ∪ (S'.side (-1) ∩ γ.rPlus)) ≃ₜ
      ↥((S.side 1 ∩ γ.rMinus) ∪ (S.side (-1) ∩ γ.rPlus)) :=
    { toFun := fun y => ⟨e.symm y, hy y⟩
      invFun := fun x => ⟨e x, hN'.superset (mem_image_of_mem e x.2)⟩
      left_inv := fun y => Subtype.ext (e.apply_symm_apply _)
      right_inv := fun x => Subtype.ext (e.symm_apply_apply _)
      continuous_toFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.continuous.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨e ∘ F, e.isEmbedding.comp hF, by rw [range_comp, hrange, hcut],
    (G 1).contMDiff.comp_contMDiffOn hFs, fun p hp v hv => ?_,
    fun a => e (d (κ a.1, a.2)),
    e.isEmbedding.comp (hd.comp (κ.prodCongr (Homeomorph.refl _)).isEmbedding),
    fun z => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · have hint : IsOpen ((𝓡∂ 3).interior M') := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
    have hFd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) F p :=
      (hFs.contMDiffAt (hint.mem_nhds hp)).mdifferentiableAt (by simp)
    have hpres : o.Preserves o (G 1) := o.preservesAt_of_smoothFamily (ψ := fun u x => G u x)
      hG.contMDiff hG.zero (fun u x => (((G u).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
        (by simp)).injective) 1
    have h1 := IsPositiveFrame.map_diffeo (G 1) hpres (hpos p hp v hv)
    rw [show (e ∘ F) = G 1 ∘ F from rfl, mfderiv_comp p ((G 1).mdifferentiable (by simp) _) hFd]
    exact h1
  · show e (d (κ z, ⟨0, _⟩)) = z
    rw [hd0]
    exact e.apply_symm_apply _
  · have h2 := hdA (κ a.1, a.2) ((hG.mem_annuli_iff 1 _).1 ha)
    have h3 := (hG.mem_annuli_iff 1 _).2 h2
    rwa [← hea, show e (κ a.1 : M) = (a.1 : M) from e.apply_symm_apply _] at h3
  all_goals
    have hrd : range (fun a : ↥((S'.side 1 ∩ γ.rMinus) ∪ (S'.side (-1) ∩ γ.rPlus)) ×
        Icc (-1 : ℝ) 1 => e (d (κ a.1, a.2))) = e '' range d := by
      rw [← range_comp]
      exact Surjective.range_comp (κ.prodCongr (Homeomorph.refl _)).surjective (e ∘ d)
    rw [hrd]
  · rw [image_comp]
    exact image_mono hdr
  · rw [image_comp, hdann, image_union, image_inter e.injective, hA, hcut]
  · rw [image_comp, hdp, e.image_closure, image_sdiff e.injective, image_union, image_union,
      image_inter e.injective, image_inter e.injective, hP, hA, hcut, hside]
  · rw [image_comp, hdm, e.image_closure, image_sdiff e.injective, image_union, image_union,
      image_inter e.injective, image_inter e.injective, hM, hA, hcut, hside]

/-- A surface moved by a preserving isotopy has the same decompositions. -/
theorem isDecomposition_withTube_iff (hG : γ.IsPreservingIsotopy G) (hT : γ.tori = ∅)
    {T : S.Surface × ℝ → M} (hTube : IsDecomposingTube γ T) (he : ∀ p, T p = G 1 (S.tube p)) :
    (S.withTube T hTube).IsDecomposition γ' ↔ S.IsDecomposition γ' :=
  ⟨fun h => h.withTube_moved hG.symm hT (T := S.tube) S.isDecomposingTube fun p => by
      show S.tube p = (G 1).symm (T p)
      exact ((congrArg (G 1).symm (he p)).trans ((G 1).symm_apply_apply _)).symm,
    fun h => h.withTube_moved hG hT hTube he⟩

end DecomposingSurface

end Sutured
