/-
Modular functors with their glueing isomorphisms rescaled label by label.
-/
import Canon.TopologicalTheories.ConformalBlocks.VacuaModularFunctor

/-!
# Rescaling the glueing isomorphisms

Multiplying the component of each label of every glueing isomorphism by a non-zero scalar of the
label gives again a modular functor, on the same spaces.  A vacua modular functor stays one, the
sewing elements taking up the scalars.  So a comparison with a vacua modular functor need hold
only up to such scalars.

## Main results

* `FarTopology.ConformalBlocks.rescale`: the rescaled modular functor.
* `FarTopology.ConformalBlocks.IsVacuaModularFunctor.rescale`: it keeps the vacua functors.
-/

noncomputable section

open CategoryTheory CFT BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold Topology

namespace FarTopology.ConformalBlocks

section General

variable {Λ : Type} [LabelSet Λ] [Finite Λ]

/-- The component of each label multiplied by the scalar of the label. -/
def scaleComponents (a : Λ → ℂˣ) (M : Λ → Type*) [∀ μ, AddCommGroup (M μ)]
    [∀ μ, Module ℂ (M μ)] : (⨁ μ, M μ) ≃ₗ[ℂ] ⨁ μ, M μ :=
  DFinsupp.mapRange.linearEquiv fun μ => LinearEquiv.smulOfUnit (a μ)

omit [LabelSet Λ] [Finite Λ] in
/-- The rescaled component of a label. -/
theorem scaleComponents_apply (a : Λ → ℂˣ) {M : Λ → Type*} [∀ μ, AddCommGroup (M μ)]
    [∀ μ, Module ℂ (M μ)] (x : ⨁ μ, M μ) (μ : Λ) :
    scaleComponents a M x μ = (a μ : ℂ) • x μ :=
  rfl

/-- **The modular functor with the glueing isomorphisms rescaled**: the component of the label
`μ` is multiplied by `a μ`; spaces, morphisms and disjoint unions are unchanged. -/
def rescale (a : Λ → ℂˣ) (V : BordismB.ModularFunctor Λ) : BordismB.ModularFunctor Λ where
  __ := V
  glueIso G l :=
    (V.glueIso G l).trans (scaleComponents a fun μ => V.obj (Labeled.mk _ (G.label l μ)))
  glueIso_map G G₂ l l₂ f' f hf x μ := by
    simp only [LinearEquiv.trans_apply, scaleComponents_apply]
    rw [V.glueIso_map G G₂ l l₂ f' f hf x μ]
    exact ((V.map (f μ)).hom.hom.map_smul _ _).symm
  glueIso_glueingMap G G₂ l l₂ f' ι hι hf x μ := by
    simp only [LinearEquiv.trans_apply, scaleComponents_apply]
    rw [V.glueIso_glueingMap G G₂ l l₂ f' ι hι hf x μ]
    exact ((V.map (ι μ)).hom.hom.map_smul _ _).symm
  glueIso_sum_left {S S' T p q c c'} G G' l m ι hι hG x μ := by
    have h := congrArg ((a μ : ℂ) • ·) (V.glueIso_sum_left G G' l m ι hι hG x μ)
    simp only [← LinearMap.smul_apply, ← TensorProduct.map_smul_left] at h
    refine ((congrArg _ ((V.map (ι μ)).hom.hom.map_smul _ _)).trans
      ((V.unionIso _ _).map_smul _ _)).trans (h.trans (congrArg (TensorProduct.map · _ _) ?_))
    ext y
    rfl
  glueIso_sum_right {S S' T p q c c'} G G' l m ι hι hG x μ := by
    have h := congrArg ((a μ : ℂ) • ·) (V.glueIso_sum_right G G' l m ι hι hG x μ)
    simp only [← LinearMap.smul_apply, ← TensorProduct.map_smul_right] at h
    refine ((congrArg _ ((V.map (ι μ)).hom.hom.map_smul _ _)).trans
      ((V.unionIso _ _).map_smul _ _)).trans (h.trans (congrArg (TensorProduct.map _ · _) ?_))
    ext y
    rfl
  glueIso_comm {S S₁ S₂ S₁₂ p q r t a₁ b₁ p₂ q₂ c d d₁ c₂} G₁ G₁₂ G₂ G₂₁ l ι hι ha hb hp hq hG
      x μ ν := by
    simp only [LinearEquiv.trans_apply, scaleComponents_apply, map_smul, DirectSum.smul_apply]
    rw [← V.glueIso_comm G₁ G₁₂ G₂ G₂₁ l ι hι ha hb hp hq hG x μ ν]
    exact smul_comm _ _ _

end General

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- A multiple of sewing elements is one. -/
theorem IsSewingElements.smul {w w' : Weight N K}
    {γ : ℤ → slModule hN w ⊗[ℂ] slModule hN w'} (h : IsSewingElements hN w w' γ) {r : ℂ}
    (hr : r ≠ 0) : IsSewingElements hN w w' fun d => r • γ d := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨fun d hd => by simp [h₁ d hd], smul_ne_zero hr h₂, fun d => ?_, fun n d x => ?_⟩
  · rw [map_smul, h₃ d, smul_comm]
  · rw [map_smul, map_smul, ← smul_add, h₄ n d x, smul_zero]

/-- **Rescaled forms are sewn with the elements divided by the scalars.** -/
theorem IsSewnAt.rescale {S S' : MarkedSurface} {p q : S.points}
    {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {G : S.Glueing p q g S'} {γ : SewingFamily hN K} {h : ℂ → ℂ} {t : ℝ}
    {l : S'.points → LevelLabel hN K} {m : ℕ} {c : PointedCurve S m}
    {Φ : FormFamily hN (labelWeight (MarkedSurface.Labeled.mk S' l))}
    {Ψ : ∀ μ, FormFamily hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ)))}
    (H : IsSewnAt G γ h t l c Φ Ψ) (a : LevelLabel hN K → ℂˣ) :
    IsSewnAt G (fun μ d => ((a μ)⁻¹ : ℂˣ).1 • γ μ d) h t l c Φ
      fun μ => (a μ : ℂ) • Ψ μ := by
  refine fun c' hc' u' u hu hu' => (H c' hc' u' u hu hu').congr_fun fun j => ?_
  have hT : sewingTensor G (fun μ d => ((a μ)⁻¹ : ℂˣ).1 • γ μ d) l j.1 j.2 (u j.1) =
      ((a j.1)⁻¹ : ℂˣ).1 • sewingTensor G γ l j.1 j.2 (u j.1) :=
    (congrArg _ (map_smul _ _ _)).trans (map_smul _ _ _)
  rw [sewnTerm, sewnTerm, hT, map_smul]
  refine congrArg (fun z : ℂ => sewingCoefficient h j.1.weight t j.2 * z) ?_
  show ((a j.1)⁻¹ : ℂˣ).1 * ((a j.1 : ℂ) * _) = _
  rw [← mul_assoc, Units.inv_mul, one_mul]

/-- **A rescaled vacua modular functor is one**: its sewing elements are divided by the
scalars. -/
theorem IsVacuaModularFunctor.rescale {V : BordismB.ModularFunctor (LevelLabel hN K)}
    (hV : IsVacuaModularFunctor V) (a : LevelLabel hN K → ℂˣ) :
    IsVacuaModularFunctor (ConformalBlocks.rescale a V) := by
  obtain ⟨e, he₁, he₂, γ, hγ, hsew⟩ := hV
  refine ⟨e, he₁, he₂, fun μ d => ((a μ)⁻¹ : ℂˣ).1 • γ μ d,
    fun μ => (hγ μ).smul (Units.ne_zero _), fun S S' p q g G m c hc => ?_⟩
  obtain ⟨h, hh, hev⟩ := hsew S S' p q g G m c hc
  refine ⟨h, hh, hev.mono fun t ht i => ?_⟩
  show IsSewnAt G _ h t i.1 c (e _ i.2).1 fun μ => (e _ ((a μ : ℂ) • V.glueIso G i.1 i.2 μ)).1
  simp only [map_smul, Submodule.coe_smul]
  exact (ht i).rescale a

end FarTopology.ConformalBlocks

end
