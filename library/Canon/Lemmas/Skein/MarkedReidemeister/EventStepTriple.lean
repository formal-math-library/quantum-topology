/-
The step of marked shadows at a triple point of the shadows of a family of core systems.
-/
import Canon.Lemmas.Diagram.EventTriangleCurves
import Canon.Lemmas.Diagram.EventTriangleVertices
import Canon.Lemmas.Skein.MarkedReidemeister.EventMove3
import Canon.Lemmas.Skein.MarkedReidemeister.EventSetup

/-!
# The step of marked shadows at a triple point

Let `C` be a family of core systems in the total space of a fibred map to a surface which moves
only over a disc of the base chart of a fibre chart, and let its shadows have a nondegenerate
triple point at the time `c`.  For times `a' < c < b'` close to `c` and a small bump function at
the triple point, the marked shadows of the cores of the time `a'` and of the hybrid cores,
which are the cores of the time `b'` near the point and those of the time `a'` away from it,
differ by a third move which keeps the sign of each of the three vertices: one branch is moved
across the vertex of the other two in a small disc about the point.

The proof reads the event on a plane picture of the family over a disc
(`Skein.Fibred.IsDiscPicture`): the picture has a triple point, so the pictures of the two
systems show two triangles with opposite orders of the vertices in a round disc
(`Diagram.IsLocalTriple.exists_disc_triangle`); the three branches have different heights in the
fibre chart, at all times and parameters nearby, and with the branches taken in the order of
their heights the two triangles are a third move of the marked shadows
(`Skein.Fibred.IsEventChange.isSignedMove3`).

## Main results

* `Skein.Fibred.IsDiscPicture.shadowStep_hybrid_of_isLocalTriple`: the step at a triple point of
  a picture, the branches in the order of their heights.
* `Skein.Fibred.IsTripleEvent.shadowStep_hybrid`: the step at a triple point.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open Diagram PlaneDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {o : Manifold.Orientation I M} {p : M → F} {sec : F → M}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → M} {C : ℝ → Fin n → ℝ → M}
  {K : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)}

/-- **The step at a triple point of the picture, the branches in the order of their heights.**
Let `K` be a picture of a family of core systems over the round disc of radius `1` about `x₀`
with a nondegenerate triple point at the time `c`, at the point `x₀`, and let the first of the
three branches be higher in the fibre chart than the second, and the second higher than the
third.  Then for all small bump functions `χ` at `x₀`, with slope function `σ`, and all times
`a' < c < b'` close to `c`, every marked shadow of the cores of the time `a'` is carried by a
third move which keeps the signs of the vertices to a marked shadow of the hybrid cores,
provided these form a core system with regular shadows. -/
theorem IsDiscPicture.shadowStep_hybrid_of_isLocalTriple (hE' : Module.finrank ℝ E' = 2)
    (hp : IsFibred o p) (hps : IsSectioned I J p sec) (hψ : IsFibreChart o p e ψ)
    (hC : IsCoreFamily I C) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (hK : IsDiscPicture p e C K x₀ 1) {i j k : Fin n} {s₁ s₂ s₃ : ℝ}
    (ht : IsLocalTriple K c i j k (2 * Real.pi * s₁) (2 * Real.pi * s₂) (2 * Real.pi * s₃))
    (hx : K c i (2 * Real.pi * s₁) = x₀) (h1 : C c i s₁ ∈ range ψ) (h2 : C c j s₂ ∈ range ψ)
    (h3 : C c k s₃ ∈ range ψ)
    (h12 : chartHeight ψ (C c j s₂) < chartHeight ψ (C c i s₁))
    (h23 : chartHeight ψ (C c k s₃) < chartHeight ψ (C c j s₂)) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∀ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (σ : Fin n → ℝ → ℝ), IsBumpAt χ x₀ ρ →
      (∀ l s, p (C c l s) ∈ e.source → σ l s = χ (e (p (C c l s)))) →
      (∀ l s, p (C c l s) ∉ e.source → σ l s = 0) →
      ∃ δ > 0, ∀ a' b' : ℝ, c - δ < a' → a' < c → c < b' → b' < c + δ →
        IsCoreSystem I (fun l s => C (a' + (b' - a') * σ l s) l s) →
        IsRegularOver o p (fun l s => C (a' + (b' - a') * σ l s) l s) univ →
        ShadowStep o p J (C a') (fun l s => C (a' + (b' - a') * σ l s) l s) := by
  have hc01 : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  -- the order of the heights of the three branches persists nearby
  obtain ⟨η₁, hη₁, hA⟩ := hψ.exists_pos_forall_chartHeight_lt hC.1 h1 h2 h12
  obtain ⟨η₂, hη₂, hB⟩ := hψ.exists_pos_forall_chartHeight_lt hC.1 h1 h3 (h23.trans h12)
  obtain ⟨η₃, hη₃, hC'⟩ := hψ.exists_pos_forall_chartHeight_lt hC.1 h2 h3 h23
  set η : ℝ := min η₁ (min η₂ η₃) with hηdef
  have hη : 0 < η := lt_min hη₁ (lt_min hη₂ hη₃)
  have hle₁ : η ≤ η₁ := min_le_left _ _
  have hle₂ : η ≤ η₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hle₃ : η ≤ η₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hA' : ∀ u u' s s', |u - c| < η → |u' - c| < η → |s - s₁| < η → |s' - s₂| < η →
      chartHeight ψ (C u' j s') < chartHeight ψ (C u i s) := fun u u' s s' a1 a2 a3 a4 =>
    hA u u' s s' (a1.trans_le hle₁) (a2.trans_le hle₁) (a3.trans_le hle₁) (a4.trans_le hle₁)
  have hB' : ∀ u u' s s', |u - c| < η → |u' - c| < η → |s - s₁| < η → |s' - s₃| < η →
      chartHeight ψ (C u' k s') < chartHeight ψ (C u i s) := fun u u' s s' a1 a2 a3 a4 =>
    hB u u' s s' (a1.trans_le hle₂) (a2.trans_le hle₂) (a3.trans_le hle₂) (a4.trans_le hle₂)
  have hC'' : ∀ u u' s s', |u - c| < η → |u' - c| < η → |s - s₂| < η → |s' - s₃| < η →
      chartHeight ψ (C u' k s') < chartHeight ψ (C u j s) := fun u u' s s' a1 a2 a3 a4 =>
    hC' u u' s s' (a1.trans_le hle₃) (a2.trans_le hle₃) (a3.trans_le hle₃) (a4.trans_le hle₃)
  have hw : 0 < Real.pi * η := mul_pos Real.pi_pos hη
  obtain ⟨ρ₀, hρ₀, hW⟩ := ht.exists_disc_triangle hK.contDiff hK.periodic one_pos hw
  refine ⟨min ρ₀ 1, lt_min hρ₀ one_pos, fun ρ hρ hρle χ σ hχ hσ₁ hσ₀ => ?_⟩
  obtain ⟨δ₁, hδ₁, hW'⟩ := hW ρ hρ (hρle.trans (min_le_left _ _)) χ (by rw [hx]; exact hχ)
  have hσ := slope_mem_Icc hχ hσ₁ hσ₀
  refine ⟨min δ₁ (min η (min c (1 - c))),
    lt_min hδ₁ (lt_min hη (lt_min hc.1 (sub_pos.2 hc.2))), fun a' b' ha1 ha2 hb1 hb2 hcore
      hreg => ?_⟩
  have hδa : min δ₁ (min η (min c (1 - c))) ≤ δ₁ := min_le_left _ _
  have hδb : min δ₁ (min η (min c (1 - c))) ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hδc : min δ₁ (min η (min c (1 - c))) ≤ c :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδd : min δ₁ (min η (min c (1 - c))) ≤ 1 - c :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have ha' : a' ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hc.2]⟩
  have hb' : b' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hc.1], by linarith⟩
  obtain ⟨R, a, b, a₂, b₂, a₃, b₃, x, y, z, x', y', z', hR, hR1, hsub₁, hsub₂, hsub₃, hch,
    hOoff, htr₁, htr₂, o₁, o₂, o₃, d₁₂, d₁₃, d₂₃⟩ := hW' a' b' (by linarith) ha2 hb1 (by linarith)
  rw [hx] at hch hOoff
  intro D hD
  obtain ⟨D', e₁, ψ₁, hEC⟩ := hK.exists_isEventChange hE' hp hps hψ hc01 ha' hb' hχ
    (hρle.trans (min_le_right _ _)) hσ₁ hσ₀ (hC.2 a' ha') hcore hreg (by linarith) hR1 hch hOoff
    (fun l m u v hne hu hv heq => htr₁.inArc_of_eq (hK.periodic a') hne hu hv heq) hD
  have hta : |a' - c| < η := by rw [abs_lt]; constructor <;> linarith
  have htb : |b' - c| < η := by rw [abs_lt]; constructor <;> linarith
  have hab : a' ≤ b' := by linarith
  exact ⟨D', hEC.shadow_right, (MarkedDiagram.MoveChain.refl D).move3
    (hEC.isSignedMove3 htr₁ htr₂ o₁ o₂ o₃ d₁₂ d₁₃ d₂₃
      (chartHeight_slowCurves_lt hA' hab hta htb hσ hsub₁ hsub₂)
      (chartHeight_slowCurves_lt hB' hab hta htb hσ hsub₁ hsub₃)
      (chartHeight_slowCurves_lt hC'' hab hta htb hσ hsub₂ hsub₃))⟩

/-- **The step at a triple point.**  Let the shadows of a family of core systems which moves
only over a disc of the base chart of a fibre chart have a nondegenerate triple point at the
time `c`.  Then for all small bump functions `χ` at the triple point, with slope function `σ`,
and all times `a' < c < b'` close to `c`, every marked shadow of the cores of the time `a'` is
carried by a third move which keeps the signs of the vertices to a marked shadow of the hybrid
cores `s ↦ C (a' + (b' - a') σ l s) l s`, provided these form a core system with regular
shadows. -/
theorem IsTripleEvent.shadowStep_hybrid [T2Space F] (hE' : Module.finrank ℝ E' = 2)
    (hp : IsFibred o p) (hps : IsSectioned I J p sec) (hψ : IsFibreChart o p e ψ) {r : ℝ}
    (hC : IsCoreFamily I C) (hloc : IsLocalCoreFamily p e r C) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {i j k : Fin n} {s₁ s₂ s₃ : ℝ}
    (hev : IsTripleEvent o p e C c i j k s₁ s₂ s₃) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∀ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (σ : Fin n → ℝ → ℝ),
      IsBumpAt χ (e (p (C c i s₁))) ρ →
      (∀ l s, p (C c l s) ∈ e.source → σ l s = χ (e (p (C c l s)))) →
      (∀ l s, p (C c l s) ∉ e.source → σ l s = 0) →
      ∃ δ > 0, ∀ a' b' : ℝ, c - δ < a' → a' < c → c < b' → b' < c + δ →
        IsCoreSystem I (fun l s => C (a' + (b' - a') * σ l s) l s) →
        IsRegularOver o p (fun l s => C (a' + (b' - a') * σ l s) l s) univ →
        ShadowStep o p J (C a') (fun l s => C (a' + (b' - a') * σ l s) l s) := by
  have hc01 : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  obtain ⟨K, hK⟩ := hloc.exists_isDiscPicture hp hψ hC hc01 hev.mem_source hev.isRegularOver 1
  have ht := hev.isLocalTriple hc one_pos hK
  have hx₁ : K c i (2 * Real.pi * s₁) = e (p (C c i s₁)) :=
    hK.eq_center zero_le_one hc01 hev.mem_source rfl
  have hx₂ : K c j (2 * Real.pi * s₂) = e (p (C c i s₁)) := ht.eq₁₂.symm.trans hx₁
  have hx₃ : K c k (2 * Real.pi * s₃) = e (p (C c i s₁)) := ht.eq₂₃.symm.trans hx₂
  have hcs := hC.2 c hc01
  have h1 : C c i s₁ ∈ range ψ := hψ.mem_range _ (hcs.2.2.2.2 i s₁) hev.mem_source
  have h2 : C c j s₂ ∈ range ψ :=
    hψ.mem_range _ (hcs.2.2.2.2 j s₂) (hev.proj_eq₁₂ ▸ hev.mem_source)
  have h3 : C c k s₃ ∈ range ψ :=
    hψ.mem_range _ (hcs.2.2.2.2 k s₃) ((hev.proj_eq₁₂.trans hev.proj_eq₂₃) ▸ hev.mem_source)
  -- the three branches have different heights
  have d12 := hψ.chartHeight_ne h1 h2 hev.proj_eq₁₂
    fun heq => hev.ne₁₂ (hcs.2.2.2.1 i j s₁ s₂ heq)
  have d13 := hψ.chartHeight_ne h1 h3 (hev.proj_eq₁₂.trans hev.proj_eq₂₃)
    fun heq => hev.ne₁₃ (hcs.2.2.2.1 i k s₁ s₃ heq)
  have d23 := hψ.chartHeight_ne h2 h3 hev.proj_eq₂₃
    fun heq => hev.ne₂₃ (hcs.2.2.2.1 j k s₂ s₃ heq)
  rcases lt_or_gt_of_ne d12 with a12 | a12 <;> rcases lt_or_gt_of_ne d13 with a13 | a13 <;>
    rcases lt_or_gt_of_ne d23 with a23 | a23
  · -- the third branch is the highest, the first the lowest
    exact hK.shadowStep_hybrid_of_isLocalTriple hE' hp hps hψ hC hc ht.swap₁₂.swap₂₃.swap₁₂ hx₃
      h3 h2 h1 a23 a12
  · -- the second branch is the highest, the first the lowest
    exact hK.shadowStep_hybrid_of_isLocalTriple hE' hp hps hψ hC hc ht.swap₁₂.swap₂₃ hx₂
      h2 h3 h1 a23 a13
  · exact absurd (a12.trans a23) (lt_asymm a13)
  · -- the second branch is the highest, the third the lowest
    exact hK.shadowStep_hybrid_of_isLocalTriple hE' hp hps hψ hC hc ht.swap₁₂ hx₂
      h2 h1 h3 a12 a13
  · -- the third branch is the highest, the second the lowest
    exact hK.shadowStep_hybrid_of_isLocalTriple hE' hp hps hψ hC hc ht.swap₂₃.swap₁₂ hx₃
      h3 h1 h2 a13 a12
  · exact absurd (a23.trans a12) (lt_asymm a13)
  · -- the first branch is the highest, the second the lowest
    exact hK.shadowStep_hybrid_of_isLocalTriple hE' hp hps hψ hC hc ht.swap₂₃ hx₁
      h1 h3 h2 a13 a23
  · -- the first branch is the highest, the third the lowest
    exact hK.shadowStep_hybrid_of_isLocalTriple hE' hp hps hψ hC hc ht hx₁ h1 h2 h3 a12 a23

end Skein.Fibred
