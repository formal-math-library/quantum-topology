import Canon.Other.Proofs.HigherCategory.Bordism.Realisation
import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidalHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.ProductEnded
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.ImmersionDifferential
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Thickenings as embedded cylinders

A thickened manifold is the cylinder on it, embedded by an affine change of time; and thickenings
stay thickenings when intervals and parameters are reindexed. So the degenerate edge at a thickening
is an embedded cylinder.

## Main results

* `Canon.Bordism.IsThickening.reindex`, `Canon.Bordism.IsThickening.isEmbeddedBordism_cylinder`,
  `Canon.Bordism.IsThickening.isEmbeddedBordism_degenerate`.
* `Canon.Bordism.isProductEnded_cylinderEmbedding`.
-/

open CategoryTheory Simplicial Opposite Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

variable {d : ℕ} {M : ClosedManifold d}

/-- The cylinder on `M` between the times `c₀` and `c₁`. -/
def cylinderEmbedding (e : M.carrier → ℕ → ℝ) (c₀ c₁ : ℝ)
    (w : (UnorientedBordism.cylinder (Diffeomorph.refl (𝓡 d) M.carrier ∞)).carrier) :
    (ℕ → ℝ) × ℝ :=
  (e w.1, c₀ + w.2.1 * (c₁ - c₀))

variable {e : M.carrier → ℕ → ℝ} {c₀ c₁ : ℝ}

/-- A cylinder fills the product of the image of the embedding with its interval of times. -/
theorem range_cylinderEmbedding (hc : c₀ < c₁) :
    range (cylinderEmbedding e c₀ c₁) = range e ×ˢ Icc c₀ c₁ := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨⟨x, t⟩, rfl⟩
    exact ⟨⟨x, rfl⟩, by show c₀ ≤ c₀ + _; nlinarith [t.2.1],
      by show c₀ + _ ≤ c₁; nlinarith [t.2.2]⟩
  · rintro ⟨a, t⟩ ⟨⟨x, rfl⟩, ht⟩
    have hL : 0 < c₁ - c₀ := sub_pos.2 hc
    exact ⟨(x, ⟨(t - c₀) / (c₁ - c₀), div_nonneg (sub_nonneg.2 ht.1) hL.le,
      (div_le_one hL).2 (by linarith [ht.2])⟩),
      Prod.ext rfl (by simp [cylinderEmbedding, div_mul_cancel₀ _ hL.ne'])⟩

/-- A smooth embedding of a manifold gives a smooth embedding of its cylinder. -/
theorem isSmoothEmbedding_cylinderEmbedding {R : ℕ}
    (he : _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin R → ℝ) ∞
      fun x (j : Fin R) ↦ e x j) (hc : c₀ < c₁) :
    _root_.Manifold.IsSmoothEmbedding (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞
      (truncate R ∘ cylinderEmbedding e c₀ c₁) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hL : c₁ - c₀ ≠ 0 := sub_ne_zero.2 hc.ne'
  have h := he.prodMap (_root_.Manifold.IsSmoothEmbedding.mk
    (isImmersionOfComplement_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).isImmersion
    Topology.IsEmbedding.subtypeVal)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  refine isSmoothEmbedding_diffeomorph_comp (H' := (Fin R → ℝ) × ℝ) (J := 𝓘(ℝ, (Fin R → ℝ) × ℝ))
    (N := (Fin R → ℝ) × ℝ)
    (f := Prod.map (fun x (j : Fin R) ↦ e x j) fun z : Icc (0 : ℝ) 1 ↦ (z : ℝ)) h
    { toFun := fun q : (Fin R → ℝ) × ℝ ↦ (q.1, c₀ + q.2 * (c₁ - c₀))
      invFun := fun q ↦ (q.1, (q.2 - c₀) / (c₁ - c₀))
      left_inv := fun q ↦ by simp [hL]
      right_inv := fun q ↦ by simp [hL]
      contMDiff_toFun := (contDiff_fst.prodMk
        (contDiff_const.add (contDiff_snd.mul contDiff_const))).contMDiff
      contMDiff_invFun := (contDiff_fst.prodMk
        ((contDiff_snd.sub contDiff_const).div_const _)).contMDiff }

/-- At the incoming end the cylinder is embedded at the earlier time. -/
theorem cylinderEmbedding_inCollar_zero (x : M.carrier) :
    cylinderEmbedding e c₀ c₁
      ((UnorientedBordism.cylinder (Diffeomorph.refl (𝓡 d) M.carrier ∞)).inCollar (x, 0)) =
      (e x, c₀) := by
  simp [UnorientedBordism.cylinder, Manifold.cylinderCollarBot_zero, cylinderEmbedding]

/-- At the outgoing end the cylinder is embedded at the later time. -/
theorem cylinderEmbedding_outCollar_zero (x : M.carrier) :
    cylinderEmbedding e c₀ c₁
      ((UnorientedBordism.cylinder (Diffeomorph.refl (𝓡 d) M.carrier ∞)).outCollar (x, 0)) =
      (e x, c₁) := by
  simp [UnorientedBordism.cylinder, Manifold.cylinderCollarTop_zero, cylinderEmbedding]

/-- The cylinder has product ends of every width up to half its height. -/
theorem isProductEnded_cylinderEmbedding {R : ℕ} (h0 : ∀ x j, R ≤ j → e x j = 0)
    (he : _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin R → ℝ) ∞
      fun x (j : Fin R) ↦ e x j) {η : ℝ} (hη : 0 < η) (hη' : c₀ + η ≤ c₁ - η) :
    IsProductEnded (UnorientedBordism.cylinder (Diffeomorph.refl (𝓡 d) M.carrier ∞))
      e e c₀ c₁ η (cylinderEmbedding e c₀ c₁) := by
  have hc : c₀ < c₁ := by linarith
  have hemb := isSmoothEmbedding_cylinderEmbedding he hc
  have hrange := range_cylinderEmbedding (e := e) hc
  refine ⟨⟨R, fun w j hj ↦ h0 w.1 j hj, hemb.contMDiff, fun w ↦
    Manifold.injective_mfderiv_of_isImmersionAt (hemb.isImmersion.isImmersionAt w) (by simp)⟩,
    Injective.of_comp hemb.isEmbedding.injective, hη, hη', cylinderEmbedding_inCollar_zero,
    cylinderEmbedding_outCollar_zero, fun w ↦ ?_, fun x t ht ↦ ?_, fun x t ht ↦ ?_,
    fun w _ ↦ ⟨w.1, rfl⟩, fun w _ ↦ ⟨w.1, rfl⟩⟩
  · exact (hrange.le ⟨w, rfl⟩ : cylinderEmbedding e c₀ c₁ w ∈ range e ×ˢ Icc c₀ c₁).2
  · rw [hrange]
    exact ⟨⟨x, rfl⟩, ht.1, by linarith [ht.2]⟩
  · rw [hrange]
    exact ⟨⟨x, rfl⟩, by linarith [ht.1], ht.2⟩

namespace IsThickening

variable {k₁ : Fin 1 → ℕ}

/-- A thickening is the cylinder, embedded between its third points. -/
theorem isEmbeddedBordism_cylinder {v : BordismFamilyOfDim (d + 1) 1 1 k₁ 0}
    (h : IsThickening v M e) :
    IsEmbeddedBordism v (UnorientedBordism.cylinder (Diffeomorph.refl (𝓡 d) M.carrier ∞)) e e := by
  obtain ⟨⟨R, h0, he⟩, hpart⟩ := h
  let s : TopologicalSimplex 0 := stdSimplex.vertex 0
  let I := v.intervals 0
  have hlo := I.monotone_lo s (Fin.zero_le (Fin.last (k₁ 0)))
  have hhi := I.monotone_hi s (Fin.zero_le (Fin.last (k₁ 0)))
  have h₀ := I.lo_lt_hi 0 s
  have h₁ := I.lo_lt_hi (Fin.last (k₁ 0)) s
  have hc : (2 * I.lo 0 s + I.hi 0 s) / 3 <
      (I.lo (Fin.last (k₁ 0)) s + 2 * I.hi (Fin.last (k₁ 0)) s) / 3 := by linarith
  refine ⟨cylinderEmbedding e _ _, ⟨R, fun w j hj ↦ h0 w.1 j hj,
    isSmoothEmbedding_cylinderEmbedding he hc⟩, ?_,
    cylinderEmbedding_inCollar_zero, cylinderEmbedding_outCollar_zero⟩
  rw [range_cylinderEmbedding hc, hpart]
  ext ⟨a, t⟩
  constructor
  · rintro ⟨ha, ht⟩
    refine ⟨ht, ((a, fun _ ↦ t), s), ⟨fun i ↦ ?_, ha⟩, rfl, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    show t ∈ Ioo (I.lo 0 s) (I.hi (Fin.last (k₁ 0)) s)
    exact ⟨lt_of_lt_of_le (by linarith) ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩
  · rintro ⟨ht, p, ⟨-, hp⟩, rfl, -⟩
    exact ⟨hp, ht⟩

/-- A thickening reindexed is a thickening. -/
theorem reindex {k' : Fin 1 → ℕ} {v : BordismFamilyOfDim (d + 1) 1 1 k₁ (SimplexCategory.mk 0).len}
    (h : IsThickening v M e) (g : ∀ i, Fin (k' i + 1) →o Fin (k₁ i + 1))
    (f : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 0) :
    IsThickening (v.reindex some g f) M e := by
  obtain ⟨he, hpart⟩ := h
  refine ⟨he, Set.ext fun p ↦ ⟨?_, fun hp ↦ ⟨hp.1, 0, rfl, ?_⟩⟩⟩
  · rintro ⟨hbox, β, -, hp⟩
    obtain rfl : β = 0 := Subsingleton.elim _ _
    exact ⟨hbox, (hpart.le hp).2⟩
  · exact hpart.ge ⟨v.intervals.mapsTo_box_reindex g f (x := timeParam p) hp.1, hp.2⟩

/-- The degenerate edge at a thickening is an embedded cylinder. -/
theorem isEmbeddedBordism_degenerate
    {v : ((((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌)}
    (h : IsThickening v M e) :
    IsEmbeddedBordism (d := d) (((((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)).map
        (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋0⦌)) v)
      (UnorientedBordism.cylinder (Diffeomorph.refl (𝓡 d) M.carrier ∞)) e e :=
  (h.reindex _ _).isEmbeddedBordism_cylinder

end IsThickening

end Canon.Bordism
