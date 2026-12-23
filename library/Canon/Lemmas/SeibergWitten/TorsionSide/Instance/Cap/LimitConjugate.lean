/-
Conjugations of the pieces of a cut manifold make one on the manifold with the middle tori removed.
-/
import Canon.Lemmas.SeibergWitten.FrameRotation.Conjugation
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.GluedConfiguration

/-!
# Conjugations of the pieces

Let maps to the unit quaternions on the pieces of a cut manifold conjugate one family of monopoles
to another and tend to one along the ends.  Read in the frames of the necks they make one map on
the manifold with the middle tori removed, which conjugates the configuration of the first family
to that of the second and tends to one along the ends.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_endConjugation`: the map.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion
open Set Filter Function Module Manifold Quaternion

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  (N : C.Neck d) (h : C.IsMatched d r) {u : M.Field}
  (hU : IsCollar N.isFrame u (C.seamRegion d 1) (C.seamHeight d))

include h in
/-- **Conjugations of the pieces on the manifold with the middle tori removed.** -/
theorem exists_endConjugation [Finite ι] {v v' : (x : endPiece hU) → TangentSpace (𝓡 3) x}
    {w w' : ∀ a, (P a).Field}
    (hw : ∀ a, IsEndField (d a).isFrame (d a).endField (w a))
    (hwv : ∀ a z, direction (N.isFrame_piece a) (w a) z = direction hU.isLocalFrameOn_endFrame v
      ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩)
    (hwv' : ∀ a z, direction (N.isFrame_piece a) (w' a) z = direction hU.isLocalFrameOn_endFrame v'
      ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩)
    {f f' : ∀ a, (P a).carrier → C₇} {g : ∀ a, (P a).carrier → ℍ[ℝ]}
    (hg : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (g a)) (hg1 : ∀ a z, normSq (g a z) = 1)
    (hgc : ∀ a z, imQ (direction (d a).isFrame (w' a) z) =
      star (g a z) * imQ (direction (d a).isFrame (w a) z) * g a z)
    (hgf : ∀ a z, f' a z =
      ((f a z).1 * g a z, (f a z).2 + conjugationForm (d a).isFrame (w a) (g a) z))
    (hgt : ∀ a, Tendsto (g a) (comap (d a).exhaustion atTop) (𝓝 1))
    {F F' : endPiece hU → C₇}
    (hF : ∀ a z (hz : C.pushed d a z ∈ endPiece hU), F ⟨C.pushed d a z, hz⟩ =
      rotatedConfiguration (d a).isFrame (N.pieceFrame a) (w a) (fun y => (f a y).1)
        (fun y => (f a y).2) z)
    (hF' : ∀ a z (hz : C.pushed d a z ∈ endPiece hU), F' ⟨C.pushed d a z, hz⟩ =
      rotatedConfiguration (d a).isFrame (N.pieceFrame a) (w' a) (fun y => (f' a y).1)
        (fun y => (f' a y).2) z) :
    ∃ Γ : endPiece hU → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ Γ ∧ (∀ x, normSq (Γ x) = 1) ∧
      (∀ x, imQ (direction hU.isLocalFrameOn_endFrame v' x) =
        star (Γ x) * imQ (direction hU.isLocalFrameOn_endFrame v x) * Γ x) ∧
      (∀ x, F' x = ((F x).1 * Γ x,
        (F x).2 + conjugationForm hU.isLocalFrameOn_endFrame v Γ x)) ∧
      Tendsto Γ (comap (fun x : endPiece hU =>
        endExhaustion (C.seamRegion d 1) (C.seamHeight d) (x : M.carrier)) atTop) (𝓝 1) := by
  classical
  set A := fun a z => frameMatrix (d a).isFrame (N.pieceFrame a) z
  have hA : ∀ a z, A a z * (A a z)ᵀ = 1 := fun a => N.frameMatrix_mul_transpose a
  have hdet : ∀ a z, (A a z).det = 1 := fun a => N.det_frameMatrix a
  set Φ : (Σ a, (P a).carrier) → M.carrier := fun q => C.pushed d q.1 q.2
  set Γm : M.carrier → ℍ[ℝ] := Function.extend Φ (fun q => rotQ (A q.1 q.2) (g q.1 q.2)) 0
  have hΓm : ∀ a z, Γm (C.pushed d a z) = rotQ (A a z) (g a z) := fun a z =>
    (injective_pushed_sigma (C := C) (d := d)).extend_apply _ _ ⟨a, z⟩
  set Γ : endPiece hU → ℍ[ℝ] := fun x => Γm (x : M.carrier) with hΓdef
  have hΓ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ Γ := fun x => by
    obtain ⟨a, z, hz⟩ := N.exists_pushed_eq h hU x
    refine ContMDiffAt.comp (g := Γm) x ?_ (contMDiff_subtype_val x)
    rw [← hz]
    refine ((C.isLocalDiffeomorph_pushed d a z).contMDiffAt_comp_iff).1 ?_
    rw [show Γm ∘ C.pushed d a = fun z => rotQ (A a z) (g a z) from funext (hΓm a)]
    exact contMDiff_rotQ_frameMatrix (d a).isFrame (N.isFrame_piece a) (hg a) z
  have key : ∀ a z, normSq (Γ ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩) = 1 ∧
      imQ (direction hU.isLocalFrameOn_endFrame v'
          ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩) =
        star (Γ ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩) *
          imQ (direction hU.isLocalFrameOn_endFrame v
            ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩) *
          Γ ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩ ∧
      F' ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩ =
        ((F ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩).1 *
            Γ ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩,
          (F ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩).2 +
            conjugationForm hU.isLocalFrameOn_endFrame v Γ
              ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩) := fun a z => by
    obtain ⟨k1, k2, k3⟩ := rotated_conjugation (d a).isFrame (N.isFrame_piece a) (hA a) (hdet a)
      (hw a).contMDiff (hw a).ne_zero (hg a) (hg1 a) (hgc a) (hgf a) z
    have : Nonempty (P a).carrier := ⟨z⟩
    obtain ⟨j, hj, hsrc, hid⟩ := N.exists_pieceIdentification h hU a
    have hΓj : Γ ∘ j = fun y => rotQ (A a y) (g a y) := funext fun y => by
      rw [comp_apply, hΓdef]
      dsimp only
      rw [hj, hΓm]
    have hjz : j z = ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩ := Subtype.ext (hj z)
    have hΓz : Γ ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩ = rotQ (A a z) (g a z) := by
      rw [← hjz]
      exact congrFun hΓj z
    have hform : conjugationForm hU.isLocalFrameOn_endFrame v Γ
        ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩ =
        conjugationForm (N.isFrame_piece a) (w a) (fun y => rotQ (A a y) (g a y)) z := by
      funext k
      have hd : frameDeriv (endFrame hU) k Γ ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩ =
          frameDeriv (N.pieceFrame a) k (fun y => rotQ (A a y) (g a y)) z := by
        rw [← hΓj, hid.frameDeriv_comp (hsrc ▸ mem_univ z) k (hΓ.mdifferentiableAt (by simp)),
          hjz]
      simp only [conjugationForm, mulFrameVec, hd, hΓz, ← hwv]
    rw [hΓz, ← hwv, ← hwv', hF, hF', hform]
    exact ⟨k1, k2, k3⟩
  have hall : ∀ Q : endPiece hU → Prop,
      (∀ a z, Q ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩) → ∀ x, Q x := fun Q hQ x => by
    obtain ⟨a, z, hz⟩ := N.exists_pushed_eq h hU x
    obtain rfl : (⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩ : endPiece hU) = x :=
      Subtype.ext hz
    exact hQ a z
  refine ⟨Γ, hΓ, hall _ fun a z => (key a z).1, hall _ fun a z => (key a z).2.1,
    hall _ fun a z => (key a z).2.2, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- beyond the images of compact parts of the pieces
  have := Fintype.ofFinite ι
  have hT : ∀ a, ∃ T : ℝ, ∀ z, T < (d a).exhaustion z → dist (g a z) 1 < ε := fun a => by
    obtain ⟨s, hs, hsub⟩ := mem_comap.1 (Metric.tendsto_nhds.1 (hgt a) ε hε)
    obtain ⟨T, hT⟩ := mem_atTop_sets.1 hs
    exact ⟨T, fun z hz => hsub (hT _ hz.le)⟩
  choose T hT using hT
  have hK : IsCompact (⋃ a, (fun z => (⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩ :
      endPiece hU)) '' {z | (d a).exhaustion z ≤ T a}) := isCompact_iUnion fun a =>
    ((d a).isCompact_le (T a)).image ((C.pushed d a).continuous.subtype_mk _)
  obtain ⟨S, hS⟩ := (hK.image hU.contMDiff_endExhaustion.continuous).bddAbove
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop S)] with x hx
  obtain ⟨a, z, hz⟩ := N.exists_pushed_eq h hU x
  obtain rfl : (⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩ : endPiece hU) = x :=
    Subtype.ext hz
  have hzT : T a < (d a).exhaustion z := by
    by_contra hle
    exact (not_le.2 hx) (hS (mem_image_of_mem _
      (mem_iUnion.2 ⟨a, mem_image_of_mem _ (show z ∈ {z | _ ≤ T a} from not_lt.1 hle)⟩)))
  have h1 : Γ ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩ = rotQ (A a z) (g a z) := hΓm a z
  rw [h1, dist_eq_norm]
  have h2 : rotQ (A a z) (g a z) - 1 = rotQ (A a z) (g a z - 1) := by
    rw [rotQ_sub, show rotQ (A a z) 1 = 1 by
      ext <;> simp [rotQ, imVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
  rw [h2, norm_rotQ (hA a z), ← dist_eq_norm]
  exact hT a z hzT

end SeibergWitten.TorsionSide.TorusCut.Neck

end
