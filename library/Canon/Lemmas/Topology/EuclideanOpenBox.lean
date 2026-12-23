/-
Open boxes of Euclidean space.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Open boxes of Euclidean space

The open boxes of `ℝ^n`, products of open intervals, form a basis of the topology closed under
intersection, and every non-empty one is the image of a smooth open embedding of `ℝ^n` with
smooth inverse.

## Main results

* `EuclideanSpace.openBox_inter`, `EuclideanSpace.exists_openBox_subset`.
* `EuclideanSpace.exists_openPartialHomeomorph_openBox`.
-/

open Set OpenPartialHomeomorph

noncomputable section

namespace EuclideanSpace

variable {n : ℕ}

/-- The product of the open intervals `(a i, b i)`. -/
def openBox (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  equiv (Fin n) ℝ ⁻¹' univ.pi fun i => Ioo (a i) (b i)

theorem openBox_inter (a b a' b' : Fin n → ℝ) :
    openBox a b ∩ openBox a' b' = openBox (a ⊔ a') (b ⊓ b') := by
  simp only [openBox, ← preimage_inter, ← pi_inter_distrib, Ioo_inter_Ioo]
  rfl

/-- Every neighbourhood of a point contains an open box around it. -/
theorem exists_openBox_subset {v : EuclideanSpace ℝ (Fin n)}
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN : N ∈ nhds v) :
    ∃ a b : Fin n → ℝ, v ∈ openBox a b ∧ openBox a b ⊆ N := by
  let e := equiv (Fin n) ℝ
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (e.symm.continuous.continuousAt.preimage_mem_nhds
      (show N ∈ nhds (e.symm (e v)) by rwa [e.symm_apply_apply]))
  refine ⟨fun i => e v i - δ, fun i => e v i + δ, fun i _ => ⟨by linarith, by linarith⟩, ?_⟩
  intro w hw
  have h : e w ∈ Metric.ball (e v) δ := by
    rw [ball_pi _ hδ]
    intro i _
    simp only [Real.ball_eq_Ioo]
    exact hw i trivial
  simpa using hball h

/-- A non-empty open box is a smooth image of the whole space, with smooth inverse. -/
theorem exists_openPartialHomeomorph_openBox {a b : Fin n → ℝ} (h : ∀ i, a i < b i) :
    ∃ ρ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      ρ.source = univ ∧ ρ.target = openBox a b ∧ ContDiff ℝ (⊤ : ℕ∞) ρ ∧
        ContDiffOn ℝ (⊤ : ℕ∞) ρ.symm ρ.target := by
  let e := equiv (Fin n) ℝ
  let u : Fin n → OpenPartialHomeomorph ℝ ℝ :=
    fun i => univBall ((a i + b i) / 2) ((b i - a i) / 2)
  have hu : ∀ i, (u i).target = Ioo (a i) (b i) := fun i => by
    rw [univBall_target _ (by linarith [h i]), Real.ball_eq_Ioo]
    congr 1 <;> ring
  let ρ := (e.toHomeomorph.toOpenPartialHomeomorph.trans (OpenPartialHomeomorph.pi u)).trans
    e.symm.toHomeomorph.toOpenPartialHomeomorph
  have ht : ρ.target = openBox a b := by
    ext w
    simp [ρ, openBox, e, hu]
  refine ⟨ρ, by simp [ρ, u], ht, ?_, ?_⟩
  · exact e.symm.contDiff.comp (contDiff_pi.2 fun i => contDiff_univBall.comp
      ((contDiff_apply ℝ ℝ i).comp e.contDiff))
  · refine (e.symm.contDiff.comp_contDiffOn (contDiffOn_pi.2 fun i => ?_))
    refine ContDiffOn.comp (s := ρ.target) (t := (u i).target) ?_
      ((contDiff_apply ℝ ℝ i).comp e.contDiff).contDiffOn ?_
    · have := contDiffOn_univBall_symm (n := (⊤ : ℕ∞)) (c := (a i + b i) / 2)
        (r := (b i - a i) / 2)
      rwa [← univBall_target _ (by linarith [h i] : (0 : ℝ) < (b i - a i) / 2)] at this
    · rw [ht, hu]
      exact fun w hw => hw i trivial

end EuclideanSpace

end
