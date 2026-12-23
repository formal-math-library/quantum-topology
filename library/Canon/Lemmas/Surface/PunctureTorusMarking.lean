/-
The loop round the puncture of a torus in the markings of the extension.
-/
import Canon.Lemmas.Surface.PunctureLoop
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The loop round the puncture of a torus

In genus one the central generator `J` of the standard extension is distinct from its inverse, as
the Heisenberg group shows, and some marking sends the boundary loop of a given disc about the
puncture to `J⁻¹`.

## Main results

* `Surface.PunctureMarking.centre_one_ne_inv`: `J ≠ J⁻¹`.
* `Surface.PunctureMarking.centre_one_zpow_injective`: the powers of `J` are distinct.
* `Surface.PunctureMarking.exists_centre_one_inv`: an automorphism inverting `J`.
* `Surface.PunctureMarking.exists_apply_loopClass_eq_centre_inv`: the marking.
-/

open FlatConnection Topology
open scoped Manifold ContDiff

noncomputable section

namespace Surface.PunctureMarking

/-- The Heisenberg matrices of `a`, `b` and `J`. -/
private def heisenbergGen : Option (Fin 1 × Fin 2) → (Matrix (Fin 3) (Fin 3) ℤ)ˣ := fun o =>
  o.elim
    ⟨!![1, 0, 1; 0, 1, 0; 0, 0, 1], !![1, 0, -1; 0, 1, 0; 0, 0, 1],
      by simp [Matrix.one_fin_three], by simp [Matrix.one_fin_three]⟩
    fun p => if p.2 = 0 then
      ⟨!![1, 1, 0; 0, 1, 0; 0, 0, 1], !![1, -1, 0; 0, 1, 0; 0, 0, 1],
        by simp [Matrix.one_fin_three], by simp [Matrix.one_fin_three]⟩
    else
      ⟨!![1, 0, 0; 0, 1, 1; 0, 0, 1], !![1, 0, 0; 0, 1, -1; 0, 0, 1],
        by simp [Matrix.one_fin_three], by simp [Matrix.one_fin_three]⟩

/-- The surface word of genus one. -/
private theorem surfaceWord_one :
    surfaceWord 1 = [((0, 0), true), ((0, 1), true), ((0, 0), false), ((0, 1), false)] := rfl

/-- The matrices satisfy the relations of the extension. -/
private theorem heisenbergGen_rels :
    ∀ r ∈ surfaceExtensionRels 1, FreeGroup.lift heisenbergGen r = 1 := by
  rintro r (rfl | ⟨⟨i, j⟩, rfl⟩)
  · rw [map_mul, map_inv, surfaceWord_one, FreeGroup.map.mk, FreeGroup.lift_mk,
      FreeGroup.lift_apply_of, mul_inv_eq_one]
    ext : 1
    simp [heisenbergGen]
  · fin_cases i
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    ext : 1
    fin_cases j <;> simp [heisenbergGen]

/-- In genus one `J` is not its own inverse. -/
theorem centre_one_ne_inv :
    SurfaceGroupExtension.centre 1 ≠ (SurfaceGroupExtension.centre 1)⁻¹ := by
  intro h
  have h' := congrArg (PresentedGroup.toGroup heisenbergGen_rels) h
  rw [map_inv, SurfaceGroupExtension.centre, PresentedGroup.toGroup.of] at h'
  have h'' := congrArg (fun z : (Matrix (Fin 3) (Fin 3) ℤ)ˣ =>
    (z : Matrix (Fin 3) (Fin 3) ℤ) 0 2) h'
  simp [heisenbergGen] at h''

/-- The powers of `J` are distinct in genus one. -/
theorem centre_one_zpow_injective :
    Function.Injective fun k : ℤ => SurfaceGroupExtension.centre 1 ^ k := by
  intro i j h
  have hpow : ∀ k : ℤ, ((heisenbergGen none ^ k : (Matrix (Fin 3) (Fin 3) ℤ)ˣ) :
      Matrix (Fin 3) (Fin 3) ℤ) = !![1, 0, k; 0, 1, 0; 0, 0, 1] := by
    intro k
    induction k using Int.induction_on with
    | zero => simp [Matrix.one_fin_three]
    | succ k ih => rw [zpow_add_one, Units.val_mul, ih]; simp [heisenbergGen]; ring
    | pred k ih => rw [zpow_sub_one, Units.val_mul, ih]; simp [heisenbergGen]; ring
  have h' := congrArg (fun x => ((PresentedGroup.toGroup heisenbergGen_rels x :
    (Matrix (Fin 3) (Fin 3) ℤ)ˣ) : Matrix (Fin 3) (Fin 3) ℤ) 0 2) h
  simp only [map_zpow, SurfaceGroupExtension.centre, PresentedGroup.toGroup.of, hpow] at h'
  simpa using h'

/-- The elements over the identity of the surface group are the powers of `J`. -/
theorem ker_toSurfaceGroup_le_zpowers (g : ℕ) :
    (SurfaceGroupExtension.toSurfaceGroup g).ker ≤
      Subgroup.zpowers (SurfaceGroupExtension.centre g) := by
  have : (Subgroup.zpowers (SurfaceGroupExtension.centre g)).Normal := ⟨fun n hn x => by
    rwa [Subgroup.mem_center_iff.1 ((Subgroup.zpowers_le.2 (centre_mem_center g)) hn) x,
      mul_inv_cancel_right]⟩
  let π := QuotientGroup.mk' (Subgroup.zpowers (SurfaceGroupExtension.centre g))
  have hrel : ∀ r ∈ ({FreeGroup.mk (surfaceWord g)} : Set (FreeGroup (Fin g × Fin 2))),
      FreeGroup.lift (fun x => π (PresentedGroup.of (some x))) r = 1 := by
    rintro r rfl
    have h : FreeGroup.lift (fun x => π (PresentedGroup.of (some x))) =
        π.comp (freeToExtension g) :=
      FreeGroup.ext_hom _ _ fun x => by simp [freeToExtension]
    rw [h, MonoidHom.comp_apply, freeToExtension_word]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)
  have h : (PresentedGroup.toGroup hrel).comp (SurfaceGroupExtension.toSurfaceGroup g) = π := by
    refine PresentedGroup.ext fun o => ?_
    rcases o with - | x
    · simp only [MonoidHom.comp_apply, SurfaceGroupExtension.toSurfaceGroup,
        PresentedGroup.toGroup.of, Option.elim_none, map_one]
      exact ((QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)).symm
    · simp [SurfaceGroupExtension.toSurfaceGroup]
  intro x hx
  exact (QuotientGroup.eq_one_iff _).1 ((DFunLike.congr_fun h x).symm.trans (by
    rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 hx, map_one]))

/-- The exchange of `a` and `b` respects the relations and inverts `J`. -/
private def swapGen : Option (Fin 1 × Fin 2) → SurfaceGroupExtension 1 := fun o =>
  o.elim (SurfaceGroupExtension.centre 1)⁻¹ fun p => PresentedGroup.of (some (p.1, p.2.rev))

/-- The exchanged generators satisfy the relations. -/
private theorem swapGen_rels :
    ∀ r ∈ surfaceExtensionRels 1, FreeGroup.lift swapGen r = 1 := by
  rintro r (rfl | ⟨x, rfl⟩)
  · rw [map_mul, map_inv, surfaceWord_one, FreeGroup.map.mk, FreeGroup.lift_mk,
      FreeGroup.lift_apply_of, mul_inv_eq_one]
    change _ = (SurfaceGroupExtension.centre 1)⁻¹
    rw [← freeToExtension_word, surfaceWord_one, freeToExtension, FreeGroup.lift_mk]
    simp [swapGen, mul_assoc]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    change (SurfaceGroupExtension.centre 1)⁻¹ * _ = _ * (SurfaceGroupExtension.centre 1)⁻¹
    exact ((Subgroup.mem_center_iff.1 (inv_mem (centre_mem_center 1))) _).symm

/-- The exchange is an involution. -/
private theorem swapHom_swapHom :
    (PresentedGroup.toGroup swapGen_rels).comp (PresentedGroup.toGroup swapGen_rels) =
      MonoidHom.id (SurfaceGroupExtension 1) := by
  refine PresentedGroup.ext fun o => ?_
  rcases o with - | x
  · simp [swapGen, SurfaceGroupExtension.centre]
  · simp [swapGen]

/-- In genus one some automorphism of the extension inverts `J`. -/
theorem exists_centre_one_inv : ∃ τ : MulAut (SurfaceGroupExtension 1),
    τ (SurfaceGroupExtension.centre 1) = (SurfaceGroupExtension.centre 1)⁻¹ :=
  ⟨MonoidHom.toMulEquiv (PresentedGroup.toGroup swapGen_rels)
      (PresentedGroup.toGroup swapGen_rels) swapHom_swapHom swapHom_swapHom,
    PresentedGroup.toGroup.of swapGen_rels (x := none)⟩

/-- Some marking of the punctured torus sends the boundary loop of the disc to `J⁻¹`. -/
theorem exists_apply_loopClass_eq_centre_inv {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] {p : S}
    {q : ({p}ᶜ : Set S)} [PathConnectedSpace ({p}ᶜ : Set S)] (hS : IsOfType S 1 0 0)
    {D : EuclideanSpace ℝ (Fin 2) → S} (hD : IsOpenEmbedding D) (h0 : D 0 = p)
    (c : C(Circle, ({p}ᶜ : Set S))) (hc : ∀ z, (c z : S) = D (circlePlane z))
    (δ : Path (c 1) q) :
    ∃ μ : PuncturedExtension p q ≃* SurfaceGroupExtension 1,
      μ (QuotientGroup.mk (loopClass c δ)) = (SurfaceGroupExtension.centre 1)⁻¹ := by
  obtain ⟨μ, m, hl⟩ := exists_liesOver one_pos hS p q
  have hK := punctureKernel_eq_normalClosure hD h0 c hc δ
  have hz : loopClass c δ ∈ punctureKernel p q := hK ▸ Subgroup.subset_normalClosure rfl
  set z : PuncturedExtension p q := QuotientGroup.mk (loopClass c δ)
  obtain ⟨j, hj⟩ : ∃ j : ℤ, SurfaceGroupExtension.centre 1 ^ j = μ z := by
    refine Subgroup.mem_zpowers_iff.1 (ker_toSurfaceGroup_le_zpowers 1 (MonoidHom.mem_ker.2 ?_))
    refine (hl _).trans ?_
    rw [mem_punctureKernel.1 hz]
    exact map_one m
  obtain ⟨i, hi⟩ : ∃ i : ℤ, μ z ^ i = SurfaceGroupExtension.centre 1 := by
    have : (Subgroup.zpowers (μ z)).Normal := ⟨fun n hn x => by
      rwa [Subgroup.mem_center_iff.1 ((Subgroup.zpowers_le.2 (hj ▸
        (Subgroup.center _).zpow_mem (centre_mem_center 1) j)) hn) x, mul_inv_cancel_right]⟩
    obtain ⟨w, hw⟩ := μ.surjective (SurfaceGroupExtension.centre 1)
    induction w using QuotientGroup.induction_on with
    | _ y =>
      have hy : y ∈ punctureKernel p q := by
        rw [mem_punctureKernel]
        refine m.map_eq_one_iff.1 ((hl y).symm.trans ?_)
        rw [hw]
        simp [SurfaceGroupExtension.toSurfaceGroup, SurfaceGroupExtension.centre]
      rw [hK] at hy
      have hy' : y ∈ (Subgroup.zpowers (μ z)).comap
          (μ.toMonoidHom.comp (QuotientGroup.mk' _)) :=
        Subgroup.normalClosure_le_normal (N := (Subgroup.zpowers (μ z)).comap
            (μ.toMonoidHom.comp (QuotientGroup.mk' _)))
          (Set.singleton_subset_iff.2 (show μ z ∈ Subgroup.zpowers (μ z) from
            Subgroup.mem_zpowers _)) hy
      exact Subgroup.mem_zpowers_iff.1 (hw ▸ hy')
  have hJ : SurfaceGroupExtension.centre 1 ^ (j * i) = SurfaceGroupExtension.centre 1 := by
    rw [zpow_mul, hj, hi]
  have hij : j * i = 1 := centre_one_zpow_injective (hJ.trans (zpow_one _).symm)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hij with rfl | rfl
  · refine ⟨μ.trans (MonoidHom.toMulEquiv (PresentedGroup.toGroup swapGen_rels)
      (PresentedGroup.toGroup swapGen_rels) swapHom_swapHom swapHom_swapHom), ?_⟩
    rw [MulEquiv.trans_apply, ← hj, zpow_one]
    exact PresentedGroup.toGroup.of swapGen_rels (x := none)
  · exact ⟨μ, by rw [← hj, zpow_neg_one]⟩

end Surface.PunctureMarking

end
