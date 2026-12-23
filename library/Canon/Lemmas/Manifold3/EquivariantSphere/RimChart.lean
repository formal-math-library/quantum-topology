/-
The rim of a tetrahedron seen as a plane and a point.
-/
import Canon.Lemmas.Manifold3.EquivariantSphere.CellHomeo
import Canon.Lemmas.Topology.SimplexBallHomeomorph
import Canon.Lemmas.Topology.SpherePuncture
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The rim of a tetrahedron

The rim of a tetrahedron is a sphere, so that without one of its points it is a plane.

## Main results

* `EquivariantSphere.exists_rim_chart`
-/

open Set Topology

noncomputable section

namespace EquivariantSphere

variable {V : Type*} {s : Finset V}

/-- A rim is compact. -/
theorem isCompact_rim (s : Finset V) : IsCompact (rim s) := by
  have h : rim s = cell s ∩ ⋃ v ∈ s, {p : V → ℝ | p v = 0} := by
    ext p
    simp [rim, and_assoc]
  rw [h]
  exact (isCompact_cell s).inter_right
    (s.finite_toSet.isClosed_biUnion fun v _ => isClosed_eq (continuous_apply v) continuous_const)

/-- **The punctured rim is a plane.** -/
theorem exists_rim_chart (hs : s.card = 4) {q : V → ℝ} (hq : q ∈ rim s) :
    ∃ ψ : ℂ → V → ℝ, IsEmbedding ψ ∧ range ψ = rim s \ {q} ∧ insert q (range ψ) = rim s := by
  classical
  let e : Fin 4 ≃ s := (s.equivFinOfCardEq hs).symm
  let ext' : (Fin 4 → ℝ) → V → ℝ := fun z v => if h : v ∈ s then z (e.symm ⟨v, h⟩) else 0
  have hext : ∀ z i, ext' z (e i) = z i := fun z i => by simp [ext']
  let R : Set (Fin 4 → ℝ) := {z | z ∈ stdSimplex ℝ (Fin 4) ∧ ∃ j, z j = 0}
  have hsum : ∀ w : V → ℝ, ∑ i, w (e i) = ∑ v ∈ s, w v := fun w => by
    rw [Fintype.sum_equiv e (fun i => w (e i)) (fun v => w v) fun _ => rfl]
    exact Finset.sum_coe_sort s w
  let E : rim s ≃ₜ R :=
    { toFun := fun w => ⟨fun i => w.1 (e i),
        ⟨fun i => w.2.1.2.1 _, (hsum w.1).trans w.2.1.2.2⟩,
        by obtain ⟨v, hv, h0⟩ := w.2.2; exact ⟨e.symm ⟨v, hv⟩, by simp [h0]⟩⟩
      invFun := fun z => ⟨ext' z.1,
        ⟨fun v hv => dif_neg hv, fun v => by
          by_cases hv : v ∈ s
          · simp only [ext', dif_pos hv]
            exact z.2.1.1 _
          · simp [ext', hv],
          by rw [← hsum]; simpa [hext] using z.2.1.2⟩,
        by obtain ⟨j, hj⟩ := z.2.2; exact ⟨e j, (e j).2, by rw [hext]; exact hj⟩⟩
      left_inv := fun w => Subtype.ext <| funext fun v => by
        by_cases hv : v ∈ s
        · simp [ext', hv]
        · simp [ext', hv, w.2.1.1 v hv]
      right_inv := fun z => Subtype.ext <| funext fun i => hext _ i
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun i =>
        ((continuous_apply ((e i : s) : V)).comp continuous_subtype_val :
          Continuous fun w : rim s => (w : V → ℝ) (e i))) _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun v => by
        by_cases hv : v ∈ s
        · simp only [ext', dif_pos hv]
          exact (continuous_apply (e.symm ⟨v, hv⟩)).comp continuous_subtype_val
        · simp only [ext', dif_neg hv]
          fun_prop) _ }
  obtain ⟨σ₀⟩ := SimplexBall.nonempty_homeomorph_sphere 2
  let σ := E.trans σ₀
  obtain ⟨π⟩ := nonempty_homeomorph_compl_singleton_sphere (σ ⟨q, hq⟩)
  let χ : ℂ ≃ₜ ({σ ⟨q, hq⟩}ᶜ : Set _) :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.trans π.symm
  have hemb : IsEmbedding fun z => ((σ.symm (χ z).1 : rim s) : V → ℝ) :=
    IsEmbedding.subtypeVal.comp (σ.symm.isEmbedding.comp
      (IsEmbedding.subtypeVal.comp χ.isEmbedding))
  have hrange : range (fun z => ((σ.symm (χ z).1 : rim s) : V → ℝ)) = rim s \ {q} := by
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨(σ.symm _).2, fun h => (χ z).2 ?_⟩
      rw [mem_singleton_iff, ← σ.apply_symm_apply (χ z).1]
      exact congrArg σ (Subtype.ext h)
    · rintro ⟨hp, hpq⟩
      refine ⟨χ.symm ⟨σ ⟨p, hp⟩, fun h => hpq ?_⟩, by simp⟩
      exact congrArg Subtype.val (σ.injective h)
  exact ⟨_, hemb, hrange, by rw [hrange, insert_sdiff_singleton, insert_eq_of_mem hq]⟩

end EquivariantSphere

end
