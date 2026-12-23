/-
The universal family of polarisations along the first Lagrangian of a marked splitting.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.WordImage
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.FramedPair

/-!
# Words of a marked splitting

The values at `SL₂(ℂ)^g` of the words which express the generators of the surface in the free
basis of the first handlebody are the first Lagrangian, and the words of the marking give the
inverse.  So the universal family of polarisations applies to them; the same holds for the second
handlebody, so that both Lagrangians are images of words.

## Main definitions

* `FarTopology.SkeinFloer.SplittingMarking.fstImage`,
  `FarTopology.SkeinFloer.SplittingMarking.sndImage`: the words.

## Main results

* `FarTopology.SkeinFloer.SplittingMarking.lift_fstImage_fstWord`,
  `FarTopology.SkeinFloer.SplittingMarking.lift_fstImage_surfaceRelator`: the hypotheses of the
  family.
* `FarTopology.SkeinFloer.SplittingMarking.mem_fst_iff_exists_wordMap`,
  `FarTopology.SkeinFloer.SplittingMarking.polarisedMap_mem_fst`: the first Lagrangian.
* `FarTopology.SkeinFloer.SplittingMarking.fst_eq_wordImage`,
  `FarTopology.SkeinFloer.SplittingMarking.snd_eq_wordImage`: both Lagrangians.
-/

open Matrix Set

open scoped MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer

variable {g : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y] {U₀ U₁ : Set Y}
  (μ : SplittingMarking g U₀ U₁)

/-- The generators of the surface as words in the free basis of the first handlebody. -/
def SplittingMarking.fstImage (s : Fin g ⊕ Fin g) : FreeGroup (Fin g) :=
  μ.fstIso (Splitting.surfaceToFst U₀ U₁ μ.base (μ.surfaceGroup (PresentedGroup.of s)))

omit [T2Space Y] in
/-- The words extend to the map of the surface group. -/
theorem SplittingMarking.lift_fstImage (γ : FreeGroup (Fin g ⊕ Fin g)) :
    FreeGroup.lift μ.fstImage γ =
      μ.fstIso (Splitting.surfaceToFst U₀ U₁ μ.base (μ.surfaceGroup (surfaceClass g γ))) := by
  have h : FreeGroup.lift μ.fstImage = μ.fstIso.toMonoidHom.comp
      ((Splitting.surfaceToFst U₀ U₁ μ.base).comp
        (μ.surfaceGroup.toMonoidHom.comp (surfaceClass g))) :=
    FreeGroup.ext_hom _ _ fun s => by
      simp [SplittingMarking.fstImage, surfaceClass, PresentedGroup.of]
  exact DFunLike.congr_fun h γ

omit [T2Space Y] in
/-- The words of the marking are a left inverse. -/
theorem SplittingMarking.lift_fstImage_fstWord (j : Fin g) :
    FreeGroup.lift μ.fstImage (μ.fstWord j) = FreeGroup.of j := by
  rw [μ.lift_fstImage]
  refine (MulEquiv.ofBijective _ μ.fst_basis).symm_apply_eq.2 ?_
  exact (FreeGroup.lift_apply_of
    (f := fun j => inclusionMap inter_subset_left μ.base
      (μ.surfaceGroup (surfaceClass g (μ.fstWord j))))).symm

omit [T2Space Y] in
/-- The words kill the relator. -/
theorem SplittingMarking.lift_fstImage_surfaceRelator :
    FreeGroup.lift μ.fstImage (Surface.surfaceRelator g) = 1 := by
  rw [μ.lift_fstImage, surfaceClass, PresentedGroup.one_of_mem (mem_singleton _), map_one, map_one,
    map_one]

omit [T2Space Y] in
/-- **The first Lagrangian consists of the values of the words.** -/
theorem SplittingMarking.mem_fst_iff_exists_wordMap {x : SurfaceTuple g} :
    x ∈ μ.framedPair.fst ↔ ∃ y : Fin g → Fin 2 → Fin 2 → ℂ,
      (∀ j, (Matrix.of (y j)).det = 1) ∧ wordMap μ.fstImage y = x := by
  rw [μ.fst_eq_image]
  constructor
  · rintro ⟨-, ⟨y, rfl⟩, rfl⟩
    refine ⟨fun j => Matrix.of.symm (y j).1, fun j => (y j).2, ?_⟩
    rw [wordMap_coe]
    rfl
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨specialTuple y hy, rfl⟩, (wordMap_eq_tupleArray hy).symm⟩

omit [T2Space Y] in
/-- The slice `p = 0` of the family lies in the first Lagrangian. -/
theorem SplittingMarking.polarisedMap_mem_fst {w : Fin g → FreeGroup (Fin g ⊕ Fin g)}
    {z : PolarisationParam g × (Fin (g * 3) → ℂ) × (Fin (g * 3) → ℂ)}
    (hz : z ∈ polarisedDomain μ.fstImage w) (hp : z.2.2 = 0) :
    polarisedMap μ.fstImage w z ∈ μ.framedPair.fst :=
  μ.mem_fst_iff_exists_wordMap.2
    ⟨_, det_translate_of_mem_polarisedDomain hz, (polarisedMap_eq_wordMap hp).symm⟩

omit [T2Space Y] in
/-- The first Lagrangian is the image of its words. -/
theorem SplittingMarking.fst_eq_wordImage : μ.framedPair.fst = wordImage μ.fstImage :=
  Set.ext fun _ => μ.mem_fst_iff_exists_wordMap

/-- The generators of the surface as words in the free basis of the second handlebody. -/
def SplittingMarking.sndImage (s : Fin g ⊕ Fin g) : FreeGroup (Fin g) :=
  μ.sndIso (Splitting.surfaceToSnd U₀ U₁ μ.base (μ.surfaceGroup (PresentedGroup.of s)))

omit [T2Space Y] in
/-- The words of the second handlebody extend to the map of the surface group. -/
theorem SplittingMarking.lift_sndImage (γ : FreeGroup (Fin g ⊕ Fin g)) :
    FreeGroup.lift μ.sndImage γ =
      μ.sndIso (Splitting.surfaceToSnd U₀ U₁ μ.base (μ.surfaceGroup (surfaceClass g γ))) := by
  have h : FreeGroup.lift μ.sndImage = μ.sndIso.toMonoidHom.comp
      ((Splitting.surfaceToSnd U₀ U₁ μ.base).comp
        (μ.surfaceGroup.toMonoidHom.comp (surfaceClass g))) :=
    FreeGroup.ext_hom _ _ fun s => by
      simp [SplittingMarking.sndImage, surfaceClass, PresentedGroup.of]
  exact DFunLike.congr_fun h γ

omit [T2Space Y] in
/-- The words of the marking are a left inverse on the second handlebody. -/
theorem SplittingMarking.lift_sndImage_sndWord (j : Fin g) :
    FreeGroup.lift μ.sndImage (μ.sndWord j) = FreeGroup.of j := by
  rw [μ.lift_sndImage]
  refine (MulEquiv.ofBijective _ μ.snd_basis).symm_apply_eq.2 ?_
  exact (FreeGroup.lift_apply_of
    (f := fun j => inclusionMap inter_subset_right μ.base
      (μ.surfaceGroup (surfaceClass g (μ.sndWord j))))).symm

omit [T2Space Y] in
/-- The words of the second handlebody kill the relator. -/
theorem SplittingMarking.lift_sndImage_surfaceRelator :
    FreeGroup.lift μ.sndImage (Surface.surfaceRelator g) = 1 := by
  rw [μ.lift_sndImage, surfaceClass, PresentedGroup.one_of_mem (mem_singleton _), map_one, map_one,
    map_one]

omit [T2Space Y] in
/-- The second Lagrangian is the image of its words. -/
theorem SplittingMarking.snd_eq_wordImage : μ.framedPair.snd = wordImage μ.sndImage := by
  rw [μ.snd_eq_image]
  ext x
  constructor
  · rintro ⟨-, ⟨y, rfl⟩, rfl⟩
    refine ⟨fun j => Matrix.of.symm (y j).1, fun j => (y j).2, ?_⟩
    rw [wordMap_coe]
    rfl
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨specialTuple y hy, rfl⟩, (wordMap_eq_tupleArray hy).symm⟩

end FarTopology.SkeinFloer
