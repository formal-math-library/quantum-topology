import Canon.Lemmas.YangLeeNet.Symmetry
import Canon.Lemmas.SharedLemmas.Switch.YangLee.Torus

/-!
# Loops on the string nets of a honeycomb torus

Loops keep the functions that vanish off the admissible labellings. On these functions a loop
`B` satisfies `B² = 1 + B`, so `1 + d B` sends them to functions that the loop fixes.
-/

namespace SharedLemmas.GoldenNet

open YangLee.StringNet YangLeeNet

variable {K : Type*} [CommRing K] (p : Param K)

variable {E : Type*} (h : Hexagon E)

/-- A fixed function at a labelling with side `k` at `τ`, in terms of the labellings with that
side trivial. -/
theorem eq_loop_of_isFixed_side (k : Fin 6) {f : (E → Bool) → K} (hf : h.IsFixed p f)
    (h0 : IsUnit (1 + p.d ^ 2)) {c : E → Bool} (hc : c (h.side k) = true) :
    f c = p.d * ∑ x with x k = false, h.weightAt p c x * f (h.relabel c x) := by
  have hf' : (h.shift k).IsFixed p f := by rwa [Hexagon.IsFixed, h.loop_shift]
  rw [(h.shift k).eq_loop_of_isFixed p hf' h0 (c := c) (by simpa [Hexagon.shift] using hc)]
  refine congrArg (p.d * ·) ?_
  rw [Finset.sum_filter, Finset.sum_filter]
  refine (Fintype.sum_equiv ((Equiv.addRight k).symm.arrowCongr (Equiv.refl Bool)) _ _
    fun x => ?_).symm
  have hx : (((Equiv.addRight k).symm.arrowCongr (Equiv.refl Bool)) x) = fun i => x (i + k) := by
    funext i; simp [Equiv.arrowCongr]
  rw [hx, h.relabel_shift]
  simp only [zero_add]
  congr 2
  exact (weight_shift p k _ _ x).symm

/-- The multiple `1 + d B` of the projection onto the functions fixed by the loop `B`. -/
noncomputable def fixing : ((E → Bool) → K) →ₗ[K] ((E → Bool) → K) :=
  LinearMap.id + p.d • h.loop p

/-- The values of `1 + d B`. -/
theorem fixing_apply (f : (E → Bool) → K) : fixing p h f = f + p.d • h.loop p f := rfl

variable {a b : ℕ}

/-- Admissibility at the corners of a face and of a relabelling of its sides everywhere else
gives admissibility everywhere. -/
theorem isAdmissible_of_relabel (ha : a ≠ 1) (hb : b ≠ 1) (f : ZMod a × ZMod b)
    {c : TorusEdge a b → Bool} (hf : (face ha hb f).admissibleAt c = true) (x : Fin 6 → Bool)
    (hx : IsAdmissible (unroll ((face ha hb f).relabel c x))) : IsAdmissible (unroll c) := by
  rw [Hexagon.admissibleAt_iff] at hf
  obtain ⟨i₀, j₀⟩ := f
  have rot : ∀ u v w, admissible u v w = admissible v w u := fun u v w => by
    rw [admissible_swap_left, admissible_swap_right]
  have A5 : admissible (c (0, i₀, j₀)) (c (1, i₀, j₀)) (c (2, i₀, j₀)) = true := by
    rw [rot]; exact hf 5
  have A1 : admissible (c (0, i₀ + 1, j₀)) (c (1, i₀ + 1, j₀)) (c (2, i₀ + 1, j₀)) = true := hf 1
  have A3 : admissible (c (0, i₀ + 1, j₀ - 1)) (c (1, i₀ + 1, j₀ - 1))
      (c (2, i₀ + 1, j₀ - 1)) = true := by
    rw [rot, rot]; exact hf 3
  have B0 : admissible (c (0, i₀, j₀)) (c (1, i₀ + 1, j₀)) (c (2, i₀, j₀ + 1)) = true := by
    rw [rot, rot]; exact hf 0
  have B2 : admissible (c (0, i₀ + 1, j₀ - 1)) (c (1, i₀ + 1 + 1, j₀ - 1))
      (c (2, i₀ + 1, j₀ - 1 + 1)) = true := by
    rw [admissible_swap_left, admissible_swap_right, sub_add_cancel, add_assoc, one_add_one_eq_two]
    exact hf 2
  have B4 :
      admissible (c (0, i₀, j₀ - 1)) (c (1, i₀ + 1, j₀ - 1)) (c (2, i₀, j₀ - 1 + 1)) = true := by
    rw [sub_add_cancel]; exact hf 4
  rw [isAdmissible_unroll_iff] at hx ⊢
  intro i j
  constructor
  · by_cases h : ∃ k, (faceSide (i₀, j₀) k = (0, i, j) ∨ faceSide (i₀, j₀) k = (1, i, j) ∨
        faceSide (i₀, j₀) k = (2, i, j))
    · obtain ⟨k, hk⟩ := h
      fin_cases k <;> simp [faceSide] at hk <;> obtain ⟨rfl, rfl⟩ := hk <;> assumption
    · push Not at h
      have := (hx i j).1
      rwa [(face ha hb _).relabel_of_forall_ne _ _ fun k => (h k).1,
        (face ha hb _).relabel_of_forall_ne _ _ fun k => (h k).2.1,
        (face ha hb _).relabel_of_forall_ne _ _ fun k => (h k).2.2] at this
  · by_cases h : ∃ k, (faceSide (i₀, j₀) k = (0, i, j) ∨ faceSide (i₀, j₀) k = (1, i + 1, j) ∨
        faceSide (i₀, j₀) k = (2, i, j + 1))
    · obtain ⟨k, hk⟩ := h
      fin_cases k <;> simp [faceSide, ← sub_eq_iff_eq_add] at hk <;> obtain ⟨h1, h2⟩ := hk <;>
        subst h1 <;> subst h2 <;> simp_all
    · push Not at h
      have := (hx i j).2
      rwa [(face ha hb _).relabel_of_forall_ne _ _ fun k => (h k).1,
        (face ha hb _).relabel_of_forall_ne _ _ fun k => (h k).2.1,
        (face ha hb _).relabel_of_forall_ne _ _ fun k => (h k).2.2] at this

/-- A loop of a face keeps string nets. -/
theorem loop_mem_stringNets (ha : a ≠ 1) (hb : b ≠ 1) (f : ZMod a × ZMod b)
    {φ : (TorusEdge a b → Bool) → K} (hφ : φ ∈ stringNets a b K) :
    (face ha hb f).loop p φ ∈ stringNets a b K := by
  intro c hc
  rw [Hexagon.loop_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  cases h : (face ha hb f).admissibleAt c
  · rw [Hexagon.weightAt_eq_zero _ p h, zero_mul]
  · rw [hφ _ fun hx => hc (isAdmissible_of_relabel ha hb f h x hx), mul_zero]

/-- An admissible labelling is admissible at the corners of every face. -/
theorem admissibleAt_of_isAdmissible (ha : a ≠ 1) (hb : b ≠ 1) (f : ZMod a × ZMod b)
    {c : TorusEdge a b → Bool} (hc : IsAdmissible (unroll c)) :
    (face ha hb f).admissibleAt c = true := by
  rw [Hexagon.admissibleAt_iff]
  rw [isAdmissible_unroll_iff] at hc
  obtain ⟨i, j⟩ := f
  have rot : ∀ u v w, admissible u v w = admissible v w u := fun u v w => by
    rw [admissible_swap_left, admissible_swap_right]
  have h1 := (hc i j).1
  have h2 := (hc i j).2
  have h3 := (hc (i + 1) j).1
  have h4 := (hc (i + 1) (j - 1)).1
  have h5 := (hc (i + 1) (j - 1)).2
  have h6 := (hc i (j - 1)).2
  have e : i + 1 + 1 = i + 2 := by ring
  rw [sub_add_cancel, e] at h5
  rw [sub_add_cancel] at h6
  intro k
  fin_cases k <;> simp [face, faceSide, faceLeg]
  · rw [rot]; exact h2
  · exact h3
  · rw [rot, rot]; exact h5
  · rw [rot]; exact h4
  · exact h6
  · rw [rot, rot]; exact h1

/-- On string nets the loop of a face squares to one plus itself. -/
theorem loop_loop_of_mem (ha : a ≠ 1) (hb : b ≠ 1) (f : ZMod a × ZMod b)
    {φ : (TorusEdge a b → Bool) → K} (hφ : φ ∈ stringNets a b K) :
    (face ha hb f).loop p ((face ha hb f).loop p φ) = φ + (face ha hb f).loop p φ := by
  funext c
  rw [Hexagon.loop_loop, Pi.add_apply]
  congr 1
  split_ifs with h
  · rfl
  · exact (hφ c fun hc => h (admissibleAt_of_isAdmissible ha hb f hc)).symm

/-- `1 + d B` sends string nets to string nets that the loop `B` fixes. -/
theorem isFixed_fixing (ha : a ≠ 1) (hb : b ≠ 1) (f : ZMod a × ZMod b)
    {φ : (TorusEdge a b → Bool) → K} (hφ : φ ∈ stringNets a b K) :
    fixing p (face ha hb f) φ ∈ stringNets a b K ∧
      (face ha hb f).IsFixed p (fixing p (face ha hb f) φ) := by
  refine ⟨add_mem hφ (Submodule.smul_mem _ _ (loop_mem_stringNets p ha hb f hφ)), ?_⟩
  rw [Hexagon.IsFixed, fixing_apply, map_add, map_smul, loop_loop_of_mem p ha hb f hφ]
  ext c
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-((face ha hb f).loop p φ c)) * p.d_sq

/-- The loops of the faces of a torus commute on its string nets. -/
def LoopsCommute (ha : a ≠ 1) (hb : b ≠ 1) : Prop :=
  ∀ f g : ZMod a × ZMod b, ∀ φ ∈ stringNets a b K,
    (face ha hb f).loop p ((face ha hb g).loop p φ) =
      (face ha hb g).loop p ((face ha hb f).loop p φ)

/-- A function is a ground state when it is a string net that every face fixes. -/
theorem mem_groundStates {ha : a ≠ 1} {hb : b ≠ 1} {φ : (TorusEdge a b → Bool) → K} :
    φ ∈ groundStates p ha hb ↔ φ ∈ stringNets a b K ∧ ∀ f, (face ha hb f).IsFixed p φ := by
  simp [groundStates, Hexagon.IsFixed, sub_eq_zero]

end SharedLemmas.GoldenNet
