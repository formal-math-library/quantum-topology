/-
Values of links that read off single arcs the determinants at the ends of their lifts.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.Point
import Canon.Lemmas.Skein.RogerYang.Poisson.HeightArcs
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Values of arcs in vector models

A value of links at a point of decorated space has the determinants of arcs when the absolute
value of a single band, crossings allowed, is the determinant of the horocycle vectors at the two
ends of a lift of its core.  In a vector model these are the vectors of the cusps of the ends.

## Main definition and statement

* `Skein.RogerYang.Poisson.HasArcDeterminants x W`.
* `Skein.RogerYang.Poisson.HasArcDeterminants.norm_eq`: the value in a vector model.
-/

open scoped Manifold ContDiff Topology MatrixGroups
open Set Filter UpperHalfPlane Teichmuller

noncomputable section

namespace Skein.RogerYang.Poisson

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {S : Type*} [TopologicalSpace S] {ι : S → Sbar}

/-- The value `W` of links at `x` gives every single band the absolute determinant of the vectors
of the horocycles of `x` at the ends of a lift of its core, in every uniformisation of `x`. -/
def HasArcDeterminants (x : DecoratedSpace ι) (W : Link (range ι)ᶜ → ℂ) : Prop :=
  ∀ (L : Link (range ι)ᶜ) (β : ℝ × ℝ → Sbar × ℝ),
    IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β) →
    L.1 = bandSystemSet Fin.elim0 (fun _ : Fin 1 => β) →
    ∀ (p : ℍ → S) (hp : IsFiniteAreaUniformization p), FiniteAreaSpace.mk p hp = x.forget →
    ∀ (σ : ℝ → ℝ), Continuous σ → (∀ t, σ t ∈ Ioo (0 : ℝ) 1) → Tendsto σ atBot (𝓝[>] 0) →
      Tendsto σ atTop (𝓝[<] 1) →
    ∀ (l : C(ℝ, ℍ)), (∀ t, ι (p (l t)) = (β (σ t, 0)).1) →
    ∀ (q q' : Puncture ι) (g g' : SL(2, ℝ)), IsCuspCoordinate ι p q g →
      IsCuspCoordinate ι p q' g' → Tendsto (fun t => g⁻¹ • l t) atBot atImInfty →
      Tendsto (fun t => g'⁻¹ • l t) atTop atImInfty →
      ‖W L‖ = |vecDet (Classical.cuspVec g (x.horocycleLength q))
        (Classical.cuspVec g' (x.horocycleLength q'))|

variable {G C X E : Type*} [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace X]
  [MulAction G X] [SimplyConnectedSpace X] {pr : X → S} {cusp : C → Filter X}
  {T : FareySet.IdealTriangulation G pr cusp E} {v : C → ℝ × ℝ} {Φ : X ≃ₜ ℍ}
  {x : DecoratedSpace ι} {W : Link (range ι)ᶜ → ℂ}

/-- **In a vector model an arc has the determinant of the cusps at the ends of a lift.** -/
theorem HasArcDeterminants.norm_eq (hW : HasArcDeterminants x W)
    (hx : IsVectorModel T ι v Φ x) {L : Link (range ι)ᶜ} {β : ℝ × ℝ → Sbar × ℝ}
    (hβ : IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β))
    (hL : L.1 = bandSystemSet Fin.elim0 (fun _ : Fin 1 => β)) {l : Ioo (0 : ℝ) 1 → X}
    (hl : Continuous l) (hlp : ∀ t, ι (pr (l t)) = (β ((t : ℝ), 0)).1) {c c' : C}
    (h0 : Tendsto l (comap Subtype.val (𝓝 0)) (cusp c))
    (h1 : Tendsto l (comap Subtype.val (𝓝 1)) (cusp c')) :
    ‖W L‖ = |vecDet (v c) (v c')| := by
  obtain ⟨hp, hfor⟩ := hx.forget_eq
  obtain ⟨q₀, g₀, t₀, -, ht₀, hu₀, hq₀, hh₀⟩ := hx.exists_coordinate c
  obtain ⟨q₁, g₁, t₁, -, ht₁, hu₁, hq₁, hh₁⟩ := hx.exists_coordinate c'
  -- a vector model writes the vectors in the coordinates
  have hvec : ∀ (g : SL(2, ℝ)) (t : ℝ) (w : ℝ × ℝ) (r : ℝ), 0 < t → r = 1 / t ^ 2 →
      (mobVec g (t, 0) = w ∨ mobVec g (t, 0) = -w) →
      Classical.cuspVec g r = w ∨ Classical.cuspVec g r = -w := fun g t w r ht hr hw => by
    rw [Classical.cuspVec, hr, one_div, Real.sqrt_inv, Real.sqrt_sq ht.le, inv_inv]
    exact hw
  have key : ∀ (g : SL(2, ℝ)) (t : ℝ) (w : ℝ × ℝ), 0 < t →
      (mobVec g (t, 0) = w ∨ mobVec g (t, 0) = -w) → ∀ {γ : ℝ → X} {F : Filter ℝ} {d : C},
        v d = w → Tendsto γ F (cusp d) → Tendsto (fun s => g⁻¹ • Φ (γ s)) F atImInfty := by
    intro g t w ht hw γ F d hd hγ
    have e : ∀ z, horoHeight z w = horoHeight z (mobVec g (t, 0)) := fun z => by
      rcases hw with h | h <;> rw [h]
      rw [horoHeight_neg]
    have h' : Tendsto (fun s => Φ (γ s)) F (comap (fun z => horoHeight z (v d)) (𝓝 0)) := by
      rw [← hx.map_cusp d]
      exact tendsto_map.comp hγ
    rw [hd, funext e, comap_horoHeight_mobVec g ht.ne', map_eq_comap_of_inverse
      (n := fun z : ℍ => g⁻¹ • z) (funext fun z => smul_inv_smul g z)
      (funext fun z => inv_smul_smul g z)] at h'
    exact tendsto_comap.comp h'
  have hmem : ∀ s : ℝ, Real.sigmoid s ∈ Ioo (0 : ℝ) 1 := fun s =>
    ⟨Real.sigmoid_pos s, Real.sigmoid_lt_one s⟩
  let γ : ℝ → X := fun s => l ⟨Real.sigmoid s, hmem s⟩
  have hγ : Continuous γ := hl.comp (continuous_sigmoid.subtype_mk _)
  rw [hW L β hβ hL _ hp hfor.symm Real.sigmoid continuous_sigmoid hmem
    (tendsto_nhdsWithin_iff.2
      ⟨Real.tendsto_sigmoid_atBot, Eventually.of_forall fun s => (hmem s).1⟩)
    (tendsto_nhdsWithin_iff.2
      ⟨Real.tendsto_sigmoid_atTop, Eventually.of_forall fun s => (hmem s).2⟩)
    ⟨Φ ∘ γ, Φ.continuous.comp hγ⟩ (fun s => by simpa [γ] using hlp ⟨_, hmem s⟩)
    q₀ q₁ g₀ g₁ hq₀ hq₁
    (key g₀ t₀ _ ht₀ hu₀ rfl (h0.comp (tendsto_comap_iff.2 Real.tendsto_sigmoid_atBot)))
    (key g₁ t₁ _ ht₁ hu₁ rfl (h1.comp (tendsto_comap_iff.2 Real.tendsto_sigmoid_atTop)))]
  rcases hvec g₀ t₀ _ _ ht₀ hh₀ hu₀ with e | e <;>
    rcases hvec g₁ t₁ _ _ ht₁ hh₁ hu₁ with e' | e' <;> rw [e, e'] <;>
    simp only [vecDet, Prod.fst_neg, Prod.snd_neg, neg_mul, mul_neg, neg_neg, neg_sub_neg] <;>
    rw [abs_sub_comm]

end Skein.RogerYang.Poisson
