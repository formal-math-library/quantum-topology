/-
Markings exist, and the two Lagrangians of a marked splitting meet in the representation space.
-/
import Canon.TopologicalTheories.SkeinFloer.FramedLagrangians
import Canon.Lemmas.Casson.HandlebodyGroup
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.RepresentationLocus
import Canon.Lemmas.Surface.StandardGroup

/-!
# The framed pair of a Heegaard splitting

Every Heegaard splitting has a marking. In a marked splitting of genus `g` the intersection of
the two Lagrangians is the space of representations of the fundamental group of the space.

## Main results

* `FarTopology.SkeinFloer.nonempty_splittingMarking`
* `FarTopology.SkeinFloer.exists_homeomorph_intersection`
-/

open Set Topology Manifold3 CharacterVariety Matrix
open scoped MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer

variable {g : ℕ}

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {U₀ U₁ : Set Y}

/-- **Markings exist** for every Heegaard splitting. -/
theorem nonempty_splittingMarking (h : IsHeegaardSplitting g U₀ U₁) :
    Nonempty (SplittingMarking g U₀ U₁) := by
  obtain ⟨y, hy⟩ := h.inter_nonempty
  obtain ⟨f⟩ := h.nonempty_homeomorph_inter_standard
  obtain ⟨e⟩ := Surface.nonempty_fundamentalGroup_standard_mulEquiv g (f ⟨y, hy⟩)
  let σ := ((FundamentalGroup.mulEquivOfHomotopyEquiv f.toHomotopyEquiv ⟨y, hy⟩).trans e).symm
  obtain ⟨b₀⟩ : Nonempty (FreeGroupBasis (Fin g) (FundamentalGroup U₀ ⟨y, hy.1⟩)) := by
    obtain ⟨e₀, -⟩ := h.exists_homeomorph_fst
    exact nonempty_freeGroupBasis_of_homeomorph_handlebody e₀ _
  obtain ⟨b₁⟩ : Nonempty (FreeGroupBasis (Fin g) (FundamentalGroup U₁ ⟨y, hy.2⟩)) := by
    obtain ⟨e₁, -⟩ := h.exists_homeomorph_snd
    exact nonempty_freeGroupBasis_of_homeomorph_handlebody e₁ _
  have h₀ : Function.Surjective ((inclusionMap inter_subset_left ⟨y, hy⟩).comp
      (σ.toMonoidHom.comp (surfaceClass g))) :=
    (Splitting.surjective_map_surface_fst h ⟨y, hy⟩).comp
      (σ.surjective.comp (PresentedGroup.mk_surjective _))
  have h₁ : Function.Surjective ((inclusionMap inter_subset_right ⟨y, hy⟩).comp
      (σ.toMonoidHom.comp (surfaceClass g))) :=
    (Splitting.surjective_map_surface_snd h ⟨y, hy⟩).comp
      (σ.surjective.comp (PresentedGroup.mk_surjective _))
  choose w₀ hw₀ using fun j => h₀ (b₀ j)
  choose w₁ hw₁ using fun j => h₁ (b₁ j)
  refine ⟨⟨⟨y, hy⟩, σ, w₀, w₁, ?_, ?_⟩⟩
  · rw [show (FreeGroup.lift fun j => inclusionMap inter_subset_left ⟨y, hy⟩
        (σ (surfaceClass g (w₀ j)))) = b₀.repr.symm.toMonoidHom from
      FreeGroup.ext_hom _ _ fun j => FreeGroup.lift_apply_of.trans (hw₀ j)]
    exact b₀.repr.symm.bijective
  · rw [show (FreeGroup.lift fun j => inclusionMap inter_subset_right ⟨y, hy⟩
        (σ (surfaceClass g (w₁ j)))) = b₁.repr.symm.toMonoidHom from
      FreeGroup.ext_hom _ _ fun j => FreeGroup.lift_apply_of.trans (hw₁ j)]
    exact b₁.repr.symm.bijective

variable (μ : SplittingMarking g U₀ U₁)

omit [T2Space Y] in
/-- The generators of the surface group of a marking generate it. -/
theorem SplittingMarking.closure_range_generators :
    Subgroup.closure (range fun s => μ.surfaceGroup (PresentedGroup.of s)) = ⊤ := by
  rw [show (fun s => μ.surfaceGroup (PresentedGroup.of s)) =
      μ.surfaceGroup.toMonoidHom ∘ PresentedGroup.of from rfl, range_comp,
    ← MonoidHom.map_closure, PresentedGroup.closure_range_of]
  exact Subgroup.map_top_of_surjective _ μ.surfaceGroup.surjective

/-- The free group of the first handlebody in the basis of a marking. -/
def SplittingMarking.fstIso :
    FundamentalGroup U₀ ⟨μ.base.1, μ.base.2.1⟩ ≃* FreeGroup (Fin g) :=
  (MulEquiv.ofBijective _ μ.fst_basis).symm

/-- The free group of the second handlebody in the basis of a marking. -/
def SplittingMarking.sndIso :
    FundamentalGroup U₁ ⟨μ.base.1, μ.base.2.2⟩ ≃* FreeGroup (Fin g) :=
  (MulEquiv.ofBijective _ μ.snd_basis).symm

omit [T2Space Y] in
/-- The first Lagrangian in the basis of the marking. -/
theorem SplittingMarking.fst_eq_image :
    μ.framedPair.fst = tupleArray '' range (fun (y : Fin g → SL(2, ℂ)) s => FreeGroup.lift y
      (μ.fstIso (Splitting.surfaceToFst U₀ U₁ μ.base (μ.surfaceGroup (PresentedGroup.of s))))) := by
  rw [← range_rep_eq_range_lift, ← range_comp]
  exact factoringTuples_eq_range _

omit [T2Space Y] in
/-- The second Lagrangian in the basis of the marking. -/
theorem SplittingMarking.snd_eq_image :
    μ.framedPair.snd = tupleArray '' range (fun (y : Fin g → SL(2, ℂ)) s => FreeGroup.lift y
      (μ.sndIso (Splitting.surfaceToSnd U₀ U₁ μ.base (μ.surfaceGroup (PresentedGroup.of s))))) := by
  rw [← range_rep_eq_range_lift, ← range_comp]
  exact factoringTuples_eq_range _

/-- **The intersection is the representation space** of the fundamental group of the space. -/
theorem exists_homeomorph_intersection (h : IsHeegaardSplitting g U₀ U₁) :
    IsClosed (μ.framedPair.fst ∩ μ.framedPair.snd) ∧
    ∃ e : @Homeomorph (FundamentalGroup Y μ.base.1 →* SL(2, ℂ)) μ.framedPair.intersection
      (repTopology (FundamentalGroup Y μ.base.1)) inferInstance,
      ∀ ρ s, matrixAt (e ρ).1 s = (ρ (Splitting.surfaceToSpace U₀ U₁ μ.base
        (μ.surfaceGroup (PresentedGroup.of s)))).1 := by
  obtain ⟨hC, e, he⟩ := Splitting.exists_homeomorph_commonTuples h μ.closure_range_generators
    μ.fstIso μ.sndIso
  have himg := (image_inter (isClosedEmbedding_tupleArray (g := g)).injective
    (s := range fun (y : Fin g → SL(2, ℂ)) s => FreeGroup.lift y
      (μ.fstIso (Splitting.surfaceToFst U₀ U₁ μ.base (μ.surfaceGroup (PresentedGroup.of s)))))
    (t := range fun (y : Fin g → SL(2, ℂ)) s => FreeGroup.lift y
      (μ.sndIso (Splitting.surfaceToSnd U₀ U₁ μ.base (μ.surfaceGroup
        (PresentedGroup.of s)))))).trans
    (congrArg₂ (· ∩ ·) μ.fst_eq_image μ.snd_eq_image).symm
  refine ⟨himg ▸ isClosedEmbedding_tupleArray.isClosedMap _ hC, ?_⟩
  let _ := repTopology (FundamentalGroup Y μ.base.1)
  exact ⟨(e.trans (isClosedEmbedding_tupleArray.isEmbedding.homeomorphImage _)).trans
    (Homeomorph.setCongr himg), fun ρ s => congrArg Subtype.val (he ρ s)⟩

end FarTopology.SkeinFloer
