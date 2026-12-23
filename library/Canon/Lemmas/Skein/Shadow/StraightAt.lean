/-
Diagrams which are straight at a crossing.
-/
import Canon.Lemmas.Skein.Shadow.Chart
import Canon.Lemmas.Skein.Shadow.Straighten
import Canon.Lemmas.Skein.Shadow.Column

/-!
# Diagrams which are straight at a crossing

A diagram upstairs is *straight* at a crossing when the shadows of its two cores through the
crossing are straight lines near the crossing, the two points over the crossing lie at different
heights, and a small parallelogram spanned by the two velocities about the crossing point is
embedded modulo `ℤ²` and meets the shadows of the cores in the two straight pieces only.  This
is the intermediate normal form between a diagram and a diagram in standard position at a
crossing (`Skein.Shadow.IsStandardAt`).

## Main definitions and results

* `Skein.Shadow.IsStraightAt`: the diagram is straight at a crossing.
* `Skein.Shadow.exists_isStraightAt`: a diagram is isotopic to a diagram with the same number of
  crossings which is straight at a given crossing.
-/

namespace Skein

namespace Shadow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The diagram `b` is straight at a crossing: near the parameters `s₁` of the core `i₁` and
`s₂` of the core `i₂` the shadows of the two cores are the straight lines through the shadow of
`q₀`, modulo `ℤ²`, with the velocities `u` and `v`; the two points lie at different heights; and
the parallelogram of the points `shadow q₀ + a u + c v`, `|a|, |c| ≤ ρ`, is embedded modulo `ℤ²`
and meets the shadows of the cores, modulo `ℤ²`, in the two straight pieces only. -/
structure IsStraightAt {n : ℕ} (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (i₁ i₂ : Fin n)
    (s₁ s₂ : ℝ) (q₀ : EuclideanSpace ℝ (Fin 3)) (u v : ℝ × ℝ) (ρ : ℝ) : Prop where
  /-- The size of the parallelogram is positive. -/
  pos : 0 < ρ
  /-- The two velocities are linearly independent. -/
  det_ne : det u v ≠ 0
  /-- The shadow of the first core is straight. -/
  first : ∀ τ, |τ| ≤ ρ → shadow (b i₁ (s₁ + τ, 0)) = shadow q₀ + τ • u
  /-- The shadow of the second core is straight, modulo a vector with integer coordinates. -/
  second : ∃ m₁ m₂ : ℤ, ∀ τ, |τ| ≤ ρ →
    shadow (b i₂ (s₂ + τ, 0)) = shadow q₀ + τ • v + ((m₁ : ℝ), (m₂ : ℝ))
  /-- The two points of the cores over the crossing point lie at different heights. -/
  height : b i₁ (s₁, 0) 2 ≠ b i₂ (s₂, 0) 2
  /-- The parallelogram is embedded modulo `ℤ²`. -/
  injOn : ∀ p q : EuclideanSpace ℝ (Fin 3), |p 0| ≤ ρ → |p 1| ≤ ρ → |q 0| ≤ ρ → |q 1| ≤ ρ →
    SameShadow (skewChart q₀ u v 1 p) (skewChart q₀ u v 1 q) → p 0 = q 0 ∧ p 1 = q 1
  /-- The points of the cores over the parallelogram lie on the two straight pieces. -/
  column : ∀ (i : Fin n) (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)), |p 0| ≤ ρ → |p 1| ≤ ρ →
    SameShadow (b i (s, 0)) (skewChart q₀ u v 1 p) →
    (i = i₁ ∧ ∃ k : ℤ, |s - s₁ - k| ≤ ρ) ∨ (i = i₂ ∧ ∃ k : ℤ, |s - s₂ - k| ≤ ρ)

/-- The shadow of a point of the skew affine chart. -/
theorem shadow_skewChart (q₀ : EuclideanSpace ℝ (Fin 3)) (u v : ℝ × ℝ) (η : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    shadow (skewChart q₀ u v η p) = shadow q₀ + p 0 • u + p 1 • v := by
  rw [shadow_apply, shadow_apply, skewChart_apply, skewChart_apply]
  ext <;> simp <;> ring

/-- A diagram is isotopic to a diagram with the same number of crossings which is straight at a
given crossing. -/
theorem exists_isStraightAt [T2Space M] [IsManifold I (⊤ : ℕ∞) M] {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π gridLattice) {n : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsDiagram b) {i₁ i₂ : Fin n}
    {s₁ s₂ : ℝ} (hsame : SameShadow (b i₁ (s₁, 0)) (b i₂ (s₂, 0)))
    (hne : b i₁ (s₁, 0) 2 ≠ b i₂ (s₂, 0) 2) :
    ∃ (b₁ : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (hb₁ : IsDiagram b₁)
      (q₀ : EuclideanSpace ℝ (Fin 3)) (u v : ℝ × ℝ) (ρ : ℝ),
      IsStraightAt b₁ i₁ i₂ s₁ s₂ q₀ u v ρ ∧
      (hπ.link hb.isBandFamilyMod).IsotopicB (hπ.link hb₁.isBandFamilyMod) ∧
      (crossingSet fun i s => b₁ i (s, 0)).ncard = (crossingSet fun i s => b i (s, 0)).ncard := by
  obtain ⟨b₁, hb₁, u₀, v₀, ρ, hρ, hdet, hiso, hcard, hheight, hsame₁, h₁, h₂⟩ :=
    exists_isDiagram_straight hπ hb hsame hne
  have hne₁ : b₁ i₁ (s₁, 0) 2 ≠ b₁ i₂ (s₂, 0) 2 := by
    rw [hheight, hheight]
    exact hne
  obtain ⟨ρa, hρa, hA⟩ := exists_pos_forall_eq_zero_of_det_ne_zero hdet
  obtain ⟨ρ₁, hρ₁, hρ₁ρ, hcol⟩ := exists_column hb₁ hsame₁ hne₁ hdet hρ h₁ h₂
  have hρ' : 0 < min ρ₁ (ρa / 2) := lt_min hρ₁ (by positivity)
  have hle₁ : min ρ₁ (ρa / 2) ≤ ρ₁ := min_le_left _ _
  have hlea : min ρ₁ (ρa / 2) ≤ ρa / 2 := min_le_right _ _
  refine ⟨b₁, hb₁, b₁ i₁ (s₁, 0), u₀, v₀, min ρ₁ (ρa / 2), ⟨hρ', hdet,
    fun τ hτ => h₁ τ (hτ.trans (hle₁.trans hρ₁ρ)), ?_, hne₁, ?_, ?_⟩, hiso, hcard⟩
  · obtain ⟨k, l, hkl⟩ := sameShadow_iff.1 hsame₁
    refine ⟨-k, -l, fun τ hτ => ?_⟩
    rw [h₂ τ (hτ.trans (hle₁.trans hρ₁ρ)), hkl]
    ext <;> simp <;> ring
  · intro p q hp0 hp1 hq0 hq1 h
    obtain ⟨k, l, hkl⟩ := sameShadow_iff.1 h
    rw [shadow_skewChart, shadow_skewChart] at hkl
    have hcomb : (p 0 - q 0) • u₀ + (p 1 - q 1) • v₀ = ((k : ℝ), (l : ℝ)) := by
      rw [Prod.ext_iff] at hkl ⊢
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hkl ⊢
      constructor <;> linarith [hkl.1, hkl.2]
    obtain ⟨e0, e1⟩ := hA (p 0 - q 0) (p 1 - q 1) k l
      ((abs_sub _ _).trans (by linarith)) ((abs_sub _ _).trans (by linarith)) hcomb
    exact ⟨sub_eq_zero.1 e0, sub_eq_zero.1 e1⟩
  · intro i s p hp0 hp1 h
    obtain ⟨k, l, hkl⟩ := sameShadow_iff.1 h
    rw [shadow_skewChart] at hkl
    rcases hcol i s (p 0) (p 1) k l (hp0.trans hle₁) (hp1.trans hle₁) hkl with
      ⟨hi, -, m, hm⟩ | ⟨hi, -, m, hm⟩
    · exact Or.inl ⟨hi, m, by rwa [hm, show s₁ + p 0 + (m : ℝ) - s₁ - m = p 0 by ring]⟩
    · exact Or.inr ⟨hi, m, by rwa [hm, show s₂ + p 1 + (m : ℝ) - s₂ - m = p 1 by ring]⟩

end Shadow

end Skein
