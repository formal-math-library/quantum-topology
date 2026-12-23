import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoreCoverExists
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEightRigidity
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.FormPairing

/-!
# The stabilizer of the cusp at infinity

For cusp data at infinity the elements whose matrices fix the line of the first basis vector are
those of the lattice of the cusp, as they carry high points to high points. If the meridian
generates the group normally, some element moves that line, as otherwise the group would be
abelian and the longitude a power of the meridian, with real modulus.

## Main results

* `Canon.IsCuspData.commute_meridian_longitude`
* `Canon.IsCuspData.vecDet_eq_zero_iff_mem_closure`
* `Canon.IsCuspData.exists_apply_one_zero_ne_zero`
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3 IdealTetrahedron

namespace IsCuspData

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- The meridian and the longitude of cusp data commute. -/
theorem commute_meridian_longitude {ι : Type*} {g : ι → SL(2, ℂ)} {h : ι → ℝ} {m l : ι → Γ}
    {τ : ι → ℂ} (hD : IsCuspData Γ g h m l τ) (i : ι) : Commute (m i) (l i) := by
  refine eq_of_inv_mul_eq_one (hD.eq_one_of_smul_eq _ (g i • default) ?_)
  rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul, hD.longitude_smul, hD.meridian_smul,
    hD.meridian_smul, hD.longitude_smul]
  refine congrArg (g i • ·) (UpperHalfSpace3.ext ?_ ?_)
  · simp only [translationMatrix_smul_base]
    ring
  · simp only [translationMatrix_smul_height]

variable {G : Type*} [Group G] {μ l : G} {Φ : G ≃* Γ} {h : ℝ} {s : ℂ} {σ : G →* SL(2, ℂ)}
  (hD : IsCuspData Γ (fun _ : Unit => (1 : SL(2, ℂ))) (fun _ => h) (fun _ => Φ μ) (fun _ => Φ l)
    fun _ => s)
  (hσ : ∀ x, (Φ x).1 = toIsometryEquiv (σ x))
include hD hσ

/-- The matrices of the lattice of the cusp at infinity are upper triangular. -/
theorem apply_one_zero_of_mem_closure {x : G} (hx : x ∈ Subgroup.closure {μ, l}) :
    (σ x).1 1 0 = 0 := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    have key : ∀ (y : G) (w : ℂ), (∀ p, Φ y • p = translationMatrix w • p) →
        (σ y).1 1 0 = 0 := fun y w hy => by
      rcases eq_or_eq_neg_of_toIsometryEquiv_eq (A := σ y) (B := translationMatrix w)
        (IsometryEquiv.ext fun p => by
          rw [← hσ, toIsometryEquiv_apply]
          exact hy p) with e | e <;>
        rw [e] <;> simp [translationMatrix_coe]
    rcases hx with rfl | rfl
    · exact key _ 1 fun p => by simpa only [one_smul] using hD.meridian_smul () p
    · exact key _ s fun p => by simpa only [one_smul] using hD.longitude_smul () p
  | one => simp
  | mul a b _ _ ha hb =>
    rw [map_mul, Matrix.SpecialLinearGroup.coe_mul]
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  | inv a _ ha =>
    rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simpa using ha

/-- The elements fixing the line of the first basis vector are those of the lattice of the cusp
at infinity. -/
theorem apply_one_zero_eq_zero_iff (x : G) :
    (σ x).1 1 0 = 0 ↔ x ∈ Subgroup.closure {μ, l} := by
  refine ⟨fun hx => ?_, apply_one_zero_of_mem_closure hD hσ⟩
  set N := Complex.normSq ((σ x).1 1 1)
  have hN : 0 < N := Complex.normSq_pos.2 fun h0 => by
    have := (σ x).2
    rw [Matrix.det_fin_two, hx, h0] at this
    simp at this
  have hh : 0 < h := hD.height_pos ()
  set r := h + h * N
  have hr : 0 < r := by positivity
  obtain ⟨p, hpr⟩ : ∃ p : UpperHalfSpace3, p.height = r := ⟨⟨0, r, hr⟩, rfl⟩
  have hp : (Φ x • p).height = r / N := by
    show ((Φ x).1 p).height = _
    rw [hσ, toIsometryEquiv_apply, UpperHalfSpace3.smul_def]
    simp [poincareExtension, heightFactor, hx, hpr, N]
  obtain ⟨-, a, b, hab⟩ := hD.eq_of_height_le () () (Φ x) p
    (by
      simp only [inv_one, one_smul, hpr]
      exact le_add_of_nonneg_right (by positivity))
    (by
      simp only [inv_one, one_smul, hp]
      rw [le_div_iff₀ hN]
      exact le_add_of_nonneg_left hh.le)
  rw [← map_zpow, ← map_zpow, ← map_mul] at hab
  rw [Φ.injective hab]
  have hμ : μ ∈ Subgroup.closure {μ, l} := Subgroup.subset_closure (Set.mem_insert μ _)
  have hl : l ∈ Subgroup.closure {μ, l} :=
    Subgroup.subset_closure (Set.mem_insert_of_mem μ (Set.mem_singleton l))
  exact mul_mem (zpow_mem hμ a) (zpow_mem hl b)

/-- The vertex of an element is the cusp exactly for the elements of its lattice. -/
theorem vecDet_eq_zero_iff_mem_closure (x : G) :
    vecDet ![1, 0] ((σ x).1 *ᵥ ![1, 0]) = 0 ↔ x ∈ Subgroup.closure {μ, l} := by
  rw [← apply_one_zero_eq_zero_iff hD hσ x]
  simp [vecDet, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- If the meridian generates the group normally, some element moves the cusp. -/
theorem exists_apply_one_zero_ne_zero (hμ : Subgroup.normalClosure {μ} = ⊤) :
    ∃ x, (σ x).1 1 0 ≠ 0 := by
  by_contra! hall
  have hcomm : Commute μ l :=
    Φ.injective (by simpa only [map_mul] using (hD.commute_meridian_longitude ()).eq)
  have hmem : ∀ x, x ∈ Subgroup.closure {μ, l} := fun x =>
    (apply_one_zero_eq_zero_iff hD hσ x).1 (hall x)
  have hμc : ∀ x, Commute x μ := fun x => by
    induction hmem x using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      exacts [Commute.refl _, hcomm.symm]
    | one => exact Commute.one_left _
    | mul a b _ _ ha hb => exact ha.mul_left hb
    | inv a _ ha => exact ha.inv_left
  have : (Subgroup.zpowers μ).Normal := ⟨fun n hn g => by
    obtain ⟨k, rfl⟩ := hn
    exact ⟨k, by simp only; rw [((hμc g).zpow_right k).eq, mul_inv_cancel_right]⟩⟩
  obtain ⟨k, hk⟩ : l ∈ Subgroup.zpowers μ :=
    Subgroup.normalClosure_le_normal (N := Subgroup.zpowers μ)
      (Set.singleton_subset_iff.2 (Subgroup.mem_zpowers μ)) (hμ ▸ Subgroup.mem_top l)
  have h1 := hD.lattice_smul () k (-1) default
  have e : Φ μ ^ k * Φ l ^ (-1 : ℤ) = 1 := by
    rw [← map_zpow, ← map_zpow, ← map_mul, ← map_one Φ, ← hk]
    simp
  rw [e] at h1
  have h2 := congrArg UpperHalfSpace3.base h1
  simp only [one_smul, inv_one, translationMatrix_smul_base] at h2
  have h3 := congrArg Complex.im h2
  simp at h3
  exact hD.tau_im_ne_zero () h3

end IsCuspData

end Canon

end
