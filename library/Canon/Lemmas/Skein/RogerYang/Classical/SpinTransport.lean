/-
The transport of spinors along paths of vectors.
-/
import Canon.Lemmas.QuantumTrace.Classical.FrameSign
import Canon.Lemmas.Skein.RogerYang.Classical.SpinorField
import Canon.Lemmas.Teichmuller.SecantSimple

/-!
# Transport along paths of vectors

Along a path of lifted tangent vectors the frame lift of the directions, times the sign of the
curve of frames in space, is the transport of spinors.  It multiplies along paths, does not see
the parameter and does not change in a family of loops.

## Main definitions

* `Skein.RogerYang.Classical.IsVectorPath ι p P a b`: the continuous paths of lifted vectors.
* `Skein.RogerYang.Classical.IsTransport j N D P a b T`: the transport of spinors.

## Main statements

* `Skein.RogerYang.Classical.IsTransport.eq_of_loop_family`: invariance in families of loops.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Teichmuller FundamentalGroup Skein.FrameSign
open Manifold Manifold.PuncturedTangentBundle

noncomputable section

namespace Skein.RogerYang.Classical

/-- The matrix of a sign is its own inverse. -/
theorem signMatrix_inv (σ : ℤˣ) : (signMatrix σ)⁻¹ = signMatrix σ := by
  rw [← map_inv, Int.units_inv_eq_self]

/-- The matrix of a sign commutes with every matrix. -/
theorem signMatrix_mul_comm (σ : ℤˣ) (M : SL(2, ℝ)) : signMatrix σ * M = M * signMatrix σ := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [signMatrix]

/-- The matrix of the sign `-1`. -/
theorem signMatrix_neg_one : signMatrix (-1) = -1 := by simp [signMatrix]

/-- A sign does not change the frames that a matrix carries. -/
theorem carriesFrame_signMatrix_mul (σ : ℤˣ) {M : SL(2, ℝ)} {z w : ℍ} {v d : ℂ}
    (h : CarriesFrame M z v w d) : CarriesFrame (signMatrix σ * M) z v w d := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rwa [map_one, one_mul]
  · rw [signMatrix_neg_one, neg_one_mul]
    exact h.neg

/-- The trace of a matrix times a sign. -/
theorem trace_signMatrix_mul (σ : ℤˣ) (M : SL(2, ℝ)) :
    (signMatrix σ * M) 0 0 + (signMatrix σ * M) 1 1 = ((σ : ℤ) : ℝ) * (M 0 0 + M 1 1) := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [signMatrix]
  ring

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {S : Type*}

/-- A continuous path of lifted tangent vectors on an interval. -/
def IsVectorPath (ι : S → Sbar) (p : ℍ → S)
    (P : ℝ → ℍ × PuncturedTangentBundle (𝓡 2) Sbar) (a b : ℝ) : Prop :=
  ContinuousOn P (Icc a b) ∧ MapsTo P (Icc a b) (tangentPoints ι p)

/-- The matrix `T` is the transport along the path `P`: the frame lift of the directions times
the sign of the frames in space. -/
def IsTransport (j N : Sbar → EuclideanSpace ℝ (Fin 3))
    (D : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → ℂ)
    (P : ℝ → ℍ × PuncturedTangentBundle (𝓡 2) Sbar) (a b : ℝ) (T : SL(2, ℝ)) : Prop :=
  ∃ M, IsFrameLiftOn (fun t => (P t).1) (fun t => D (P t)) a b M ∧
    T = signMatrix (seg (fun t => vectorFrame j N (P t).2) a b) * M

variable {ι : S → Sbar} {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S}
  {D : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → ℂ}
  {P : ℝ → ℍ × PuncturedTangentBundle (𝓡 2) Sbar} {a b c : ℝ} {T T' : SL(2, ℝ)}

/-- A path of lifted vectors restricts. -/
theorem IsVectorPath.mono {a' b' : ℝ} (h : IsVectorPath ι p P a b) (ha : a ≤ a') (hb : b' ≤ b) :
    IsVectorPath ι p P a' b' :=
  ⟨h.1.mono (Icc_subset_Icc ha hb), h.2.mono_left (Icc_subset_Icc ha hb)⟩

/-- Every path has a transport. -/
theorem exists_isTransport (hD : IsDirectionTransfer ι p D) (hab : a ≤ b)
    (hP : IsVectorPath ι p P a b) : ∃ T, IsTransport j N D P a b T := by
  obtain ⟨M, hM⟩ := exists_isFrameLiftOn hab (c := fun t => (P t).1) (u := fun t => D (P t))
    (continuous_fst.comp_continuousOn hP.1) (hD.continuousOn.comp hP.1 hP.2)
    fun t ht => hD.ne_zero _ (hP.2 ht)
  exact ⟨_, M, hM, rfl⟩

namespace IsTransport

/-- The transport is unique. -/
theorem unique (hD : IsDirectionTransfer ι p D) (hab : a ≤ b) (hP : IsVectorPath ι p P a b)
    (h : IsTransport j N D P a b T) (h' : IsTransport j N D P a b T') : T = T' := by
  obtain ⟨M, hM, rfl⟩ := h
  obtain ⟨M', hM', rfl⟩ := h'
  rw [hM.unique hab (hD.ne_zero _ (hP.2 ⟨le_rfl, hab⟩)) hM']

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The transport carries the first direction to the last one. -/
theorem carries (h : IsTransport j N D P a b T) (hab : a ≤ b) :
    CarriesFrame T (P a).1 (D (P a)) (P b).1 (D (P b)) := by
  obtain ⟨M, ⟨g, -, -, hb, H⟩, rfl⟩ := h
  exact carriesFrame_signMatrix_mul _ (hb ▸ H b ⟨hab, le_rfl⟩)

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- A change of the parameter. -/
theorem comp {θ : ℝ → ℝ} {a' b' : ℝ} (h : IsTransport j N D P a b T) (hθ : Continuous θ)
    (hab : a' ≤ b') (hm : MapsTo θ (Icc a' b') (Icc a b)) (ha : θ a' = a) (hb : θ b' = b)
    (hF : ContinuousOn (fun t => vectorFrame j N (P t).2) (Icc a b)) :
    IsTransport j N D (fun t => P (θ t)) a' b' T := by
  obtain ⟨M, ⟨g, hg, hga, hgb, H⟩, rfl⟩ := h
  refine ⟨M, ⟨g ∘ θ, hg.comp hθ, by simp [ha, hga], by simp [hb, hgb], fun t ht => ?_⟩, ?_⟩
  · simpa [ha] using H (θ t) (hm ht)
  · refine congrArg (fun σ => signMatrix σ * M) ?_
    have h := segValue_comp (φ := spin) (η := spider) (a := a') (b := b') (ordConnected_Icc
      (a := a) (b := b)) hF (θ := θ) hθ.continuousOn (by rwa [uIcc_of_le hab])
    rw [ha, hb] at h
    exact h.symm

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- Transports multiply along a concatenation. -/
theorem trans {T₁ T₂ : SL(2, ℝ)} (h₁ : IsTransport j N D P a b T₁)
    (h₂ : IsTransport j N D P b c T₂) (hab : a ≤ b) (hbc : b ≤ c)
    (hF : ContinuousOn (fun t => vectorFrame j N (P t).2) (Icc a c)) :
    IsTransport j N D P a c (T₂ * T₁) := by
  obtain ⟨M₁, hM₁, rfl⟩ := h₁
  obtain ⟨M₂, hM₂, rfl⟩ := h₂
  refine ⟨M₂ * M₁, hM₁.trans hM₂ hab hbc, ?_⟩
  have h := segValue_mul_segValue (φ := spin) (η := spider) ordConnected_Icc hF
    (left_mem_Icc.2 (hab.trans hbc)) (mem_Icc.2 ⟨hab, hbc⟩) (right_mem_Icc.2 (hab.trans hbc))
  rw [seg, seg, seg, ← h, map_mul, mul_assoc (signMatrix _) M₂, ← mul_assoc M₂,
    ← signMatrix_mul_comm, ← mul_assoc, ← mul_assoc, ← mul_assoc, signMatrix_mul_comm _
      (signMatrix _)]

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- A path run backwards has the inverse transport. -/
theorem symm (h : IsTransport j N D P a b T) (hab : a ≤ b)
    (hF : ContinuousOn (fun t => vectorFrame j N (P t).2) (Icc a b)) :
    IsTransport j N D (fun t => P (a + b - t)) a b T⁻¹ := by
  obtain ⟨M, ⟨g, hg, hga, hgb, H⟩, rfl⟩ := h
  have hθ : ∀ t ∈ Icc a b, a + b - t ∈ Icc a b := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨M⁻¹, ⟨fun t => g (a + b - t) * M⁻¹, (hg.comp (by fun_prop)).mul continuous_const,
    by simp [hgb], by simp [hga], fun t ht => ?_⟩, ?_⟩
  · have h1 := (H b ⟨hab, le_rfl⟩).inv.mul (H _ (hθ t ht))
    rw [hgb] at h1
    simpa using h1
  · have h := segValue_comp (φ := spin) (η := spider) (a := a) (b := b) (ordConnected_Icc
      (a := a) (b := b)) hF (θ := fun t => a + b - t) (by fun_prop) (by rwa [uIcc_of_le hab])
    rw [add_sub_cancel_left, add_sub_cancel_right, segValue_symm (fun t => vectorFrame j N (P t).2)
      a b, Int.units_inv_eq_self] at h
    rw [mul_inv_rev, signMatrix_inv, ← signMatrix_mul_comm]
    exact congrArg (fun σ => signMatrix σ * M⁻¹) h.symm

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The transport depends only on the path between the two times. -/
theorem congr {Q : ℝ → ℍ × PuncturedTangentBundle (𝓡 2) Sbar} (h : IsTransport j N D P a b T)
    (hab : a ≤ b) (hQ : ∀ t ∈ Icc a b, Q t = P t) : IsTransport j N D Q a b T := by
  obtain ⟨M, hM, rfl⟩ := h
  refine ⟨M, hM.congr (fun t ht => congrArg Prod.fst (hQ t ht))
    fun t ht => ⟨1, one_pos, by rw [hQ t ht]; simp⟩, ?_⟩
  exact congrArg (fun σ => signMatrix σ * M) (segValue_congr fun t ht => by
    rw [uIcc_of_le hab] at ht
    simp only [hQ t ht])

/-- In a continuous family of loops the transport does not change. -/
theorem eq_of_loop_family (hD : IsDirectionTransfer ι p D)
    (hF : Continuous (vectorFrame j N))
    {G : ℝ × ℝ → ℍ × PuncturedTangentBundle (𝓡 2) Sbar} (hab : a ≤ b)
    (hG : ContinuousOn G (Icc 0 1 ×ˢ Icc a b))
    (hm : MapsTo G (Icc 0 1 ×ˢ Icc a b) (tangentPoints ι p))
    (hloop : ∀ s ∈ Icc (0 : ℝ) 1, G (s, a) = G (s, b))
    (h : IsTransport j N D (fun t => G (0, t)) a b T)
    (h' : IsTransport j N D (fun t => G (1, t)) a b T') : T = T' := by
  obtain ⟨M, hM, rfl⟩ := h
  obtain ⟨M', hM', rfl⟩ := h'
  have e : M = M' := IsFrameLiftOn.eq_of_homotopy (c := fun s t => (G (s, t)).1)
    (u := fun s t => D (G (s, t))) hab (continuous_fst.comp_continuousOn hG)
    (hD.continuousOn.comp hG hm) (fun q hq => hD.ne_zero _ (hm hq)) (T := 1)
    (fun s hs => by
      rw [hloop s hs]
      exact carriesFrame_one _ _) hM hM'
  have e' := segValue_eq_of_homotopy_loop (φ := spin) (η := spider) (a := a) (b := b) (c := 0)
    (d := 1) (G := fun q : ℝ × ℝ => vectorFrame j N (G (q.2, q.1)).2)
    (hF.comp_continuousOn (continuous_snd.comp_continuousOn (hG.comp
      continuous_swap.continuousOn fun q hq => by
        rw [uIcc_of_le hab, uIcc_of_le zero_le_one] at hq
        exact ⟨hq.2, hq.1⟩)))
    (fun s hs => by
      rw [uIcc_of_le zero_le_one] at hs
      show vectorFrame j N (G (s, a)).2 = vectorFrame j N (G (s, b)).2
      rw [hloop s hs])
  rw [e]
  exact congrArg (fun σ => signMatrix σ * M') e'

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The transport along a constant path is the identity. -/
theorem of_const (hab : a ≤ b) {q : ℍ × PuncturedTangentBundle (𝓡 2) Sbar}
    (hq : ∀ t ∈ Icc a b, P t = q) : IsTransport j N D P a b 1 := by
  refine ⟨1, ⟨fun _ => 1, continuous_const, rfl, rfl, fun t ht => ?_⟩, ?_⟩
  · simp only [hq a ⟨le_rfl, hab⟩, hq t ht]
    exact carriesFrame_one _ _
  · have h := segValue_congr (φ := spin) (η := spider) (F := fun t => vectorFrame j N (P t).2)
      (G := fun _ => vectorFrame j N q.2) (a := a) (b := b) fun t ht => by
        rw [uIcc_of_le hab] at ht
        simp only [hq t ht]
    have h' := segValue_comp (φ := spin) (η := spider) (a := a) (b := b) ordConnected_univ
      (continuousOn_const (c := vectorFrame j N q.2)) (θ := fun _ => a) continuousOn_const
      (mapsTo_univ _ _)
    rw [seg, h, show (fun _ : ℝ => vectorFrame j N q.2) = (fun _ : ℝ => vectorFrame j N q.2) ∘
      fun _ => a from rfl, h', segValue_self, map_one, one_mul]

end IsTransport

end Skein.RogerYang.Classical
