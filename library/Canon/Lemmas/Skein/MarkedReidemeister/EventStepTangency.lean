/-
The step of marked shadows at a tangency of the shadows of a family of core systems.
-/
import Canon.Lemmas.Diagram.EventArcVertices
import Canon.Lemmas.Diagram.EventBigonCurves
import Canon.Lemmas.Skein.MarkedReidemeister.EventMove2
import Canon.Lemmas.Skein.MarkedReidemeister.EventSetup

/-!
# The step of marked shadows at a tangency

Let `C` be a family of core systems in the total space of a fibred map to a surface which moves
only over a disc of the base chart of a fibre chart, and let its shadows have a nondegenerate
tangency at the time `c`.  For times `a' < c < b'` close to `c` and a small bump function at the
point of tangency, the marked shadows of the cores of the time `a'` and of the hybrid cores,
which are the cores of the time `b'` near the point and those of the time `a'` away from it,
differ by a second move whose two vertices have opposite signs: a bigon is born or dies in a
small disc about the point.

The proof reads the event on a plane picture of the family over a disc
(`Skein.Fibred.IsDiscPicture`): the picture has a tangency, so the pictures of the two systems
differ by a bigon pattern in a round disc (`Diagram.IsLocalTangency.exists_disc_bigon`); one of
the two branches is higher than the other in the fibre chart, at all times and parameters
nearby, and the pattern is a second move of the marked shadows
(`Skein.Fibred.IsEventChange.isSignedMove2`).

## Main result

* `Skein.Fibred.IsTangencyEvent.shadowStep_hybrid`: the step at a tangency.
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

/-- **The step at a tangency.**  Let the shadows of a family of core systems which moves only
over a disc of the base chart of a fibre chart have a nondegenerate tangency at the time `c`.
Then for all small bump functions `χ` at the point of tangency, with slope function `σ`, and
all times `a' < c < b'` close to `c`, every marked shadow of the cores of the time `a'` is
carried by a second move, whose two vertices have opposite signs, to a marked shadow of the
hybrid cores `s ↦ C (a' + (b' - a') σ l s) l s`, provided these form a core system with
regular shadows. -/
theorem IsTangencyEvent.shadowStep_hybrid [T2Space F] (hE' : Module.finrank ℝ E' = 2)
    (hp : IsFibred o p) (hps : IsSectioned I J p sec) (hψ : IsFibreChart o p e ψ) {r : ℝ}
    (hC : IsCoreFamily I C) (hloc : IsLocalCoreFamily p e r C) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {i j : Fin n} {s₁ s₂ : ℝ}
    (hev : IsTangencyEvent o p e C c i j s₁ s₂) :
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
  have hlt := hev.isLocalTangency hψ hc one_pos hK
  have hx : K c i (2 * Real.pi * s₁) = e (p (C c i s₁)) :=
    hK.eq_center zero_le_one hc01 hev.mem_source rfl
  -- one of the two branches is higher than the other, at all times and parameters nearby
  have hcs := hC.2 c hc01
  have h1 : C c i s₁ ∈ range ψ := hψ.mem_range _ (hcs.2.2.2.2 i s₁) hev.mem_source
  have h2 : C c j s₂ ∈ range ψ :=
    hψ.mem_range _ (hcs.2.2.2.2 j s₂) (hev.proj_eq ▸ hev.mem_source)
  have hne : C c i s₁ ≠ C c j s₂ := fun heq => hev.ne (hcs.2.2.2.1 i j s₁ s₂ heq)
  obtain ⟨η, hη, hheight⟩ : ∃ η > 0,
      (∀ u u' s s', |u - c| < η → |u' - c| < η → |s - s₁| < η → |s' - s₂| < η →
        chartHeight ψ (C u' j s') < chartHeight ψ (C u i s)) ∨
      ∀ u u' s s', |u - c| < η → |u' - c| < η → |s - s₂| < η → |s' - s₁| < η →
        chartHeight ψ (C u' i s') < chartHeight ψ (C u j s) := by
    rcases lt_or_gt_of_ne (hψ.chartHeight_ne h1 h2 hev.proj_eq hne) with h | h
    · obtain ⟨η, hη, h3⟩ := hψ.exists_pos_forall_chartHeight_lt hC.1 h2 h1 h
      exact ⟨η, hη, Or.inr h3⟩
    · obtain ⟨η, hη, h3⟩ := hψ.exists_pos_forall_chartHeight_lt hC.1 h1 h2 h
      exact ⟨η, hη, Or.inl h3⟩
  have hw : 0 < Real.pi * η := mul_pos Real.pi_pos hη
  obtain ⟨ρ₀, hρ₀, hW⟩ := hlt.exists_disc_bigon hK.contDiff hK.periodic one_pos hw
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
  obtain ⟨R, a, b, a₂, b₂, z₁, z₂, hR, hR1, hsub, hsub', hch, hOoff, hpair⟩ :=
    hW' a' b' (by linarith) ha2 hb1 (by linarith)
  rw [hx] at hch hOoff
  have hperH : ∀ l, Function.Periodic (hybridCurves K c χ a' b' l) (2 * Real.pi) :=
    periodic_hybridCurves hK.periodic a' b'
  intro D hD
  obtain ⟨D', e₁, ψ₁, hEC⟩ := hK.exists_isEventChange hE' hp hps hψ hc01 ha' hb' hχ
    (hρle.trans (min_le_right _ _)) hσ₁ hσ₀ (hC.2 a' ha') hcore hreg hR hR1 hch hOoff
    (fun l m u v hne hu hv heq => by
      rcases hpair with hb | hb
      · exact (hb.inArc_of_eq (hK.periodic a') hperH hne hu hv).1 heq
      · exact (hb.inArc_of_eq hperH (hK.periodic a') hne hu hv).2 heq) hD
  refine ⟨D', hEC.shadow_right, (MarkedDiagram.MoveChain.refl D).move2
    (hEC.isSignedMove2 hpair ?_)⟩
  have hta : |a' - c| < η := by rw [abs_lt]; constructor <;> linarith
  have htb : |b' - c| < η := by rw [abs_lt]; constructor <;> linarith
  rcases hheight with h | h
  · exact Or.inl (chartHeight_slowCurves_lt h (by linarith) hta htb hσ hsub hsub')
  · exact Or.inr fun u hu v hv =>
      chartHeight_slowCurves_lt h (by linarith) hta htb hσ hsub' hsub v hv u hu

end Skein.Fibred
