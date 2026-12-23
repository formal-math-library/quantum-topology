/-
Juxtaposition commutes with embeddings of surfaces.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscUnion.Family
import Canon.Lemmas.RibbonGraph.Surface.Induced
import Canon.Lemmas.RibbonGraph.Surface.CouponFunctor

/-!
# Juxtaposition and embeddings

An embedding of surfaces that sends every piece into a piece sends diagrams beside each other to
their images beside each other.

## Main statements

* `RibbonGraphB.SkeinCat.juxtaposeFamily_comp_induced`: the equality of functors.
* `RibbonGraphB.SkeinCat.inclusion_le_rfl`: including a surface in itself is the identity.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]

theorem SurfaceFigure.map_iSup {ι : Sort*} (f : M → N) (T : ι → SurfaceFigure M C) :
    (⨆ i, T i).map f = ⨆ i, (T i).map f :=
  Prod.ext (by simp only [SurfaceFigure.map, Prod.fst_iSup, iSup_eq_iUnion, image_iUnion])
    (by simp only [SurfaceFigure.map, Prod.snd_iSup, iSup_eq_iUnion, image_iUnion])

namespace SkeinCat

variable [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Preadditive C]
  (k : Type w) [CommRing k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (θ : 𝟭 C ≅ 𝟭 C) [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- Including a surface in itself is the identity. -/
theorem inclusion_le_rfl (U : Opens M) :
    inclusion k θ (C := C) (le_refl U) = 𝟭 (SkeinCat k θ U) := by
  have := inclusion_additive k θ (C := C) (le_refl U)
  refine functor_ext k θ (fun f g => Functor.map_add _)
    (fun a g => inclusion_map_smul k θ _ a g) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun X => congrArg (obj k θ) (SurfaceBoundary.ext_pts rfl)) fun T => ?_
  rw [inclusion_map_homMk]
  exact HEq.rfl

variable [T2Space M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] [T2Space N] {n : ℕ}
  {V : Fin n → Opens M} {U : Opens M} (hV : ∀ i, V i ≤ U)
  (hVd : Pairwise fun i j => Disjoint (V i : Set M) (V j))
  {V' : Fin n → Opens N} {U' : Opens N} (hV' : ∀ i, V' i ≤ U')
  (hVd' : Pairwise fun i j => Disjoint (V' i : Set N) (V' j))
  (f : M → N) (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f) (hi : Function.Injective f)
  (hd : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
  (h : ∀ i, ∀ p ∈ V i, f p ∈ V' i) (hU : ∀ p ∈ U, f p ∈ U')

include hf in
/-- **Juxtaposition commutes with embeddings.** -/
theorem juxtaposeFamily_comp_induced :
    juxtaposeFamily k θ hV hVd ⋙ induced k θ (C := C) f hU hi.injOn (fun p _ => hd p) =
      Functor.pi (fun i => induced k θ f (h i) hi.injOn fun p _ => hd p) ⋙
        juxtaposeFamily k θ hV' hVd' := by
  have := induced_additive k θ f (C := C) hf hi hd hU
  have hadd := fun i => induced_additive k θ f (C := C) hf hi hd (h i)
  have hsm := fun {P Q} (r : k) (g : P ⟶ Q) =>
    induced_map_smul k θ f (C := C) hf hi hd hU (P := P) (Q := Q) r g
  set G : ∀ i, SkeinCat k θ (V i) ⥤ SkeinCat k θ (V' i) :=
    fun i => induced k θ f (h i) hi.injOn fun p _ => hd p with hG
  have ho : ∀ P : ∀ i, SkeinCat k θ (V i),
      (juxtaposeFamily k θ hV hVd ⋙ induced k θ f hU hi.injOn fun p _ => hd p).obj P =
        (Functor.pi G ⋙ juxtaposeFamily k θ hV' hVd').obj P := fun P => by
    obtain ⟨X, rfl⟩ :
        ∃ X : ∀ i, SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (V i) C, (fun i => obj k θ (X i)) = P :=
      ⟨fun i => boundary k θ (P i), rfl⟩
    show (induced k θ f hU _ _).obj _ =
      (juxtaposeFamily k θ hV' hVd').obj fun i => (G i).obj (obj k θ (X i))
    rw [juxtaposeFamily_obj, induced_obj k θ f hf hi hd hU,
      show (fun i => (G i).obj (obj k θ (X i))) = fun i => obj k θ ((X i).map f (V' i) (h i)
        hi.injOn fun p _ => injective_of_det_pos (hd p)) from
        funext fun i => induced_obj k θ f hf hi hd (h i) (X i), juxtaposeFamily_obj]
    exact congrArg (obj k θ) (SurfaceBoundary.ext_pts (image_iUnion ..))
  refine CategoryTheory.Functor.ext ho fun P Q g => ?_
  have hJ := isMultilinear_juxtaposeFamily k θ hV hVd
  have hJ' := isMultilinear_juxtaposeFamily k θ hV' hVd'
  have hupd : ∀ {P Q : ∀ i, SkeinCat k θ (V i)} (g : P ⟶ Q) (j : Fin n) (u : P j ⟶ Q j),
      (Functor.pi G).map (Function.update g j u) =
        Function.update ((Functor.pi G).map g) j ((G j).map u) := fun g j u => funext fun i => by
    rcases eq_or_ne i j with rfl | hij
    · exact (congrArg (G i).map (Function.update_self i u g)).trans
        (Function.update_self i ((G i).map u) ((Functor.pi G).map g)).symm
    · exact (congrArg (G i).map (Function.update_of_ne hij u g)).trans
        (Function.update_of_ne hij ((G j).map u) ((Functor.pi G).map g)).symm
  induction g using pi_hom_induction with
  | @diagrams P Q T =>
    obtain ⟨D, hD⟩ := SurfaceDiagram.exists_figure_iSup hV hVd T
    let T' := fun i => (T i).map f (V' i) hf (h i) hi.injOn fun p _ => hd p
    obtain ⟨D', hD'⟩ := SurfaceDiagram.exists_figure_iSup hV' hVd' T'
    have hb : ∀ P : ∀ i, SkeinCat k θ (V i),
        (SurfaceBoundary.juxtaposeFamily hV hVd fun i => boundary k θ (P i)).map f U' hU hi.injOn
            (fun p _ => injective_of_det_pos (hd p)) =
          SurfaceBoundary.juxtaposeFamily hV' hVd' fun i => (boundary k θ (P i)).map f (V' i) (h i)
            hi.injOn fun p _ => injective_of_det_pos (hd p) :=
      fun P => SurfaceBoundary.ext_pts (image_iUnion ..)
    have hA : Arrow.mk ((Functor.pi G).map (fun i => homMk k θ (T i) : P ⟶ Q)) =
        Arrow.mk (fun i => homMk k θ (T' i) :
          (fun i => obj k θ _) ⟶ fun i => obj k θ _) :=
      arrow_mk_eq_of_heq (funext fun i => induced_obj k θ f hf hi hd (h i) _)
        (funext fun i => induced_obj k θ f hf hi hd (h i) _)
        (Function.hfunext rfl fun i i' e => by
          cases e
          exact induced_map_homMk k θ f hf hi hd (h i) (T i))
    have e₂ : Arrow.mk ((Functor.pi G ⋙ juxtaposeFamily k θ hV' hVd').map
        (fun i => homMk k θ (T i) : P ⟶ Q)) = Arrow.mk (homMk k θ D') :=
      (congrArg (juxtaposeFamily k θ hV' hVd').mapArrow.obj hA).trans
        (congrArg Arrow.mk (juxtaposeFamily_map_homMk k θ hV' hVd' T' hD'))
    have e₁ : Arrow.mk ((juxtaposeFamily k θ hV hVd ⋙
        induced k θ f hU hi.injOn fun p _ => hd p).map (fun i => homMk k θ (T i) : P ⟶ Q)) =
          Arrow.mk (homMk k θ (D.map f U' hf hU hi.injOn fun p _ => hd p)) :=
      (congrArg (fun u => Arrow.mk ((induced k θ f hU hi.injOn fun p _ => hd p).map u))
        (juxtaposeFamily_map_homMk k θ hV hVd T hD)).trans
        (arrow_mk_eq_of_heq (induced_obj k θ f hf hi hd hU _) (induced_obj k θ f hf hi hd hU _)
          (induced_map_homMk k θ f hf hi hd hU D))
    refine eq_eqToHom_comp_of_arrow_mk_eq ?_ (ho P) (ho Q)
    refine e₁.trans (Eq.trans ?_ e₂.symm)
    refine arrow_mk_homMk_eq_of_figure_eq k θ (hb P) (hb Q) ?_
    rw [hD', SurfaceDiagram.figure_map, hD, SurfaceFigure.map_iSup]
    exact iSup_congr fun i => SurfaceDiagram.figure_map _ _ _ _ _ _ _
  | comp u u' hu hu' =>
    simp only [Functor.map_comp, hu, hu', Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  | zero u j =>
    have := hadd j
    simp only [Functor.comp_map, hupd]
    rw [hJ.map_update_zero, Functor.map_zero, Functor.map_zero]
    erw [hJ'.map_update_zero]
    simp only [Limits.zero_comp, Limits.comp_zero]
  | add u j a a' ha ha' =>
    have := hadd j
    simp only [Functor.comp_map, hupd] at ha ha' ⊢
    rw [hJ.map_update_add, Functor.map_add, Functor.map_add, ha, ha']
    erw [hJ'.map_update_add]
    simp only [Preadditive.add_comp, Preadditive.comp_add]
  | smul u j r a ha =>
    simp only [Functor.comp_map, hupd] at ha ⊢
    rw [hJ.map_update_smul, hsm, ha, induced_map_smul k θ f hf hi hd (h j)]
    erw [hJ'.map_update_smul]
    simp only [Linear.smul_comp, Linear.comp_smul]
    rfl

end SkeinCat

end RibbonGraphB

end
