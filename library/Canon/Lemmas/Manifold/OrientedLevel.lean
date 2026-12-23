/-
Regular level sets of real functions on oriented manifolds as oriented manifolds.
-/
import Canon.Lemmas.Manifold.Orientation.Coorientation
import Canon.Lemmas.Manifold.Orientation.NormalCoordinates
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.RegularLevelTube.Tube

/-!
# Oriented level sets

The zero set of a real function on an oriented manifold is an oriented manifold of one dimension
less, if the differential of the function vanishes nowhere on it.

## Main results

* `Manifold.exists_orientedLevel`: the zero set of a function.
-/

open Set Function Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : ℕ}

/-- **The zero set of a function** on an oriented manifold, at whose points the differential is not
zero, is an oriented manifold. -/
theorem exists_orientedLevel {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    (o : Orientation I P) {g : P → ℝ} (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    (hint : ∀ x, g x = 0 → I.IsInteriorPoint x) (hreg : ∀ x, g x = 0 → mfderiv I 𝓘(ℝ, ℝ) g x ≠ 0)
    (hdim : finrank ℝ E = k + 1) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) F)
      (_ : IsManifold (𝓡 k) ∞ F) (_ : Orientation (𝓡 k) F) (ι : F → P), IsEmbedding ι ∧
      range ι = {x | g x = 0} ∧ ContMDiff (𝓡 k) I ∞ ι ∧ ∀ y, Injective (mfderiv (𝓡 k) I ι y) := by
  have h : IsRegularZeroSet I k fun _ : Fin 1 => g := by
    refine ⟨fun _ => hg, fun x hx => hint x (hx 0), hdim, fun x hx w => ?_⟩
    let L : E →ₗ[ℝ] ℝ := (mfderiv I 𝓘(ℝ, ℝ) g x).toLinearMap
    have hL : L ≠ 0 := fun h0 => hreg x (hx 0) (ContinuousLinearMap.coe_injective h0)
    obtain ⟨v, hv⟩ := LinearMap.surjective hL (w 0)
    exact ⟨v, fun l => by rw [Subsingleton.elim l 0]; exact hv⟩
  let _ := h.chartedSpace
  have := h.isManifold
  obtain ⟨R, -⟩ := o.exists_coorientation (ι := (Subtype.val : zeroSet _ → P)) (F := g)
    (finBasis ℝ ℝ).orientation (h.contMDiff_val.of_le (by simp)) (hg.of_le (by simp))
    (fun y => y.2 0) h.injective_mfderiv_val (fun y => hreg y (y.2 0))
    (by rw [finrank_euclideanSpace_fin, hdim])
  exact ⟨zeroSet fun _ : Fin 1 => g, inferInstance, inferInstance, inferInstance, R, Subtype.val,
    .subtypeVal, by simp [zeroSet], h.contMDiff_val, h.injective_mfderiv_val⟩

/-- **The common zero set of two functions** on an oriented manifold, at whose points the
differentials are linearly independent, is an oriented manifold. -/
theorem exists_orientedLevel_two {P : Type} [TopologicalSpace P] [ChartedSpace H P]
    [IsManifold I ∞ P] [BoundarylessManifold I P] (o : Orientation I P) {g : Fin 2 → P → ℝ}
    (hg : ∀ l, ContMDiff I 𝓘(ℝ, ℝ) ∞ (g l))
    (hreg : ∀ x ∈ zeroSet g, ∀ w : Fin 2 → ℝ,
      ∃ v : TangentSpace I x, ∀ l, mfderiv I 𝓘(ℝ, ℝ) (g l) x v = w l)
    (hdim : finrank ℝ E = k + 2) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) F)
      (_ : IsManifold (𝓡 k) ∞ F) (_ : Orientation (𝓡 k) F) (ι : F → P), IsEmbedding ι ∧
      range ι = zeroSet g ∧ ContMDiff (𝓡 k) I ∞ ι ∧ ∀ y, Injective (mfderiv (𝓡 k) I ι y) := by
  let U : TopologicalSpace.Opens P := ⟨_, isOpen_setOf_surjective_mfderiv hg⟩
  have hval : ContMDiff I I ∞ (Subtype.val : U → P) := contMDiff_subtype_val
  have hd : ∀ l (x : P), MDifferentiableAt I 𝓘(ℝ, ℝ) (g l) x := fun l x =>
    (hg l).mdifferentiableAt (by simp)
  obtain ⟨Y, h1, h2, h3, oY, i, hi, hir, his, hid⟩ := exists_orientedLevel (o.restrictOpens U)
    (g := g 0 ∘ Subtype.val) ((hg 0).comp hval)
    (fun x _ => (BoundarylessManifold.isInteriorPoint : I.IsInteriorPoint (x : P)))
    (fun x _ h0 => by
      obtain ⟨v, hv⟩ := x.2 fun _ => 1
      rw [mfderiv_comp x (hd 0 x) (hval.mdifferentiableAt (by simp)),
        mfderiv_opens_subtype_val] at h0
      exact one_ne_zero (α := ℝ) ((hv 0).symm.trans (DFunLike.congr_fun h0 v))) hdim
  have hic : ContMDiff (𝓡 (k + 1)) I ∞ (Subtype.val ∘ i) := hval.comp his
  have hi0 : ∀ y, g 0 (i y) = 0 := fun y => hir.subset (mem_range_self y)
  have hici : ∀ y, Injective (mfderiv (𝓡 (k + 1)) I (Subtype.val ∘ i) y) := fun y => by
    rw [mfderiv_comp y (hval.mdifferentiableAt (by simp)) (his.mdifferentiableAt (by simp)),
      mfderiv_opens_subtype_val]
    exact hid y
  -- the tangent vectors of the first level set
  have hker : ∀ y (v : E), mfderiv I 𝓘(ℝ, ℝ) (g 0) (i y) v = 0 →
      ∃ u, mfderiv (𝓡 (k + 1)) I (Subtype.val ∘ i) y u = v := fun y v hv => by
    let D : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] E :=
      (mfderiv (𝓡 (k + 1)) I (Subtype.val ∘ i) y).toLinearMap
    let B : E →ₗ[ℝ] ℝ := (mfderiv I 𝓘(ℝ, ℝ) (g 0) (i y)).toLinearMap
    have hBD : B ∘ₗ D = 0 := by
      have h1 := mfderiv_comp y (hd 0 _) (hic.mdifferentiableAt (by simp))
      rw [show g 0 ∘ Subtype.val ∘ i = fun _ => 0 from funext hi0, mfderiv_const] at h1
      exact LinearMap.ext fun u => (DFunLike.congr_fun h1 u).symm
    have hB : Surjective B := fun c => by
      obtain ⟨v, hv⟩ := (i y).2 fun _ => c
      exact ⟨v, hv 0⟩
    have h4 : LinearMap.range D = LinearMap.ker B := by
      refine Submodule.eq_of_le_of_finrank_eq (LinearMap.range_le_ker_iff.2 hBD) ?_
      have h1 := LinearMap.finrank_range_add_finrank_ker B
      have h2 := LinearMap.finrank_range_of_inj (f := D) (hici y)
      rw [LinearMap.range_eq_top.2 hB, finrank_top, finrank_self] at h1
      rw [h2, finrank_euclideanSpace_fin]
      omega
    exact (h4 ▸ LinearMap.mem_ker.2 hv : v ∈ LinearMap.range D)
  obtain ⟨F, h4, h5, h6, oF, i', hi', hir', his', hid'⟩ := exists_orientedLevel oY
    (g := g 1 ∘ Subtype.val ∘ i) ((hg 1).comp hic)
    (fun x _ => BoundarylessManifold.isInteriorPoint) (fun y _ h0 => by
      obtain ⟨v, hv⟩ := (i y).2 ![0, 1]
      obtain ⟨u, rfl⟩ := hker y v (hv 0)
      rw [mfderiv_comp y (hd 1 _) (hic.mdifferentiableAt (by simp))] at h0
      exact one_ne_zero (α := ℝ) ((hv 1).symm.trans (DFunLike.congr_fun h0 u)))
    finrank_euclideanSpace_fin
  refine ⟨F, h4, h5, h6, oF, (Subtype.val ∘ i) ∘ i', (IsEmbedding.subtypeVal.comp hi).comp hi', ?_,
    hic.comp his', fun y => ?_⟩
  · ext x
    constructor
    · rintro ⟨z, rfl⟩ l
      fin_cases l
      exacts [hi0 _, hir'.subset (mem_range_self z)]
    · intro hx
      obtain ⟨y, hy⟩ := hir.superset (show (⟨x, hreg x hx⟩ : U) ∈ _ from hx 0)
      obtain ⟨z, rfl⟩ := hir'.superset (show g 1 (i y) = 0 by rw [hy]; exact hx 1)
      exact ⟨z, congrArg Subtype.val hy⟩
  · rw [mfderiv_comp y (hic.mdifferentiableAt (by simp)) (his'.mdifferentiableAt (by simp))]
    exact (hici _).comp (hid' y)

end Manifold
