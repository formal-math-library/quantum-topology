import Canon.Lemmas.MainEquivalence.Chart.AdaptedChart

/-!
# Homogeneous Kodaira–Spencer classes

The fields of the coordinates of a chart along exponentials have Kodaira–Spencer classes at the
origin that are homogeneous for the action of the multiplicative group on the bundle there.

## Main results

* `SatakeTheory.CoarseFunctor.IsKodairaSpencer.exists_sub_mem`: families with an action.
* `SatakeTheory.CoarseFunctor.ExponentialChart.exists_sub_mem`: charts.
-/

noncomputable section

open RightComodule
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- An eigenvector modulo an invariant subspace comes from an eigenvector. -/
theorem Module.End.exists_eigenspace_sub_mem {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {E : Module.End K V} {N : Submodule K V} (hN : ∀ v ∈ N, E v ∈ N) {v : V}
    (hv : v ∈ ⨆ μ, E.eigenspace μ) {μ : K} (h : E v - μ • v ∈ N) :
    ∃ v₀ ∈ E.eigenspace μ, v - v₀ ∈ N := by
  let N' := N ⊔ Submodule.span K {v}
  have hN' : ∀ x ∈ N', E x - μ • x ∈ N := fun x hx ↦ by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have h₁ := add_mem (sub_mem (hN y hy) (N.smul_mem μ hy)) (N.smul_mem c h)
    rwa [smul_sub, smul_comm c μ, sub_add_sub_comm, ← map_smul, ← map_add, ← smul_add] at h₁
  have h₁ : ⨆ ν, E.eigenspace ν ⊓ N' ≤ E.eigenspace μ ⊔ N := iSup_le fun ν x hx ↦ by
    obtain rfl | hν := eq_or_ne ν μ
    · exact Submodule.mem_sup_left hx.1
    · have h₂ := hN' x hx.2
      rw [mem_eigenspace_iff.1 hx.1, ← sub_smul] at h₂
      exact Submodule.mem_sup_right ((N.smul_mem_iff (sub_ne_zero.2 hν)).1 h₂)
  obtain ⟨v₀, h₀, n, hn, rfl⟩ := Submodule.mem_sup.1 <| h₁ <|
    mem_iSup_eigenspace_inf (fun x hx ↦ by
      rw [← sub_add_cancel (E x) (μ • x)]
      exact add_mem (Submodule.mem_sup_left (hN' x hx)) (N'.smul_mem μ hx))
    Function.injective_id (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)) hv
  exact ⟨v₀, h₀, by rwa [add_sub_cancel_left]⟩

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R} {F : TwoChartTorsor H C k}
  {z : R →ₐ[k] k} {h : TwoChartTorsor.Hom z T F} {D : Derivation k R R} {κ κ' : Module.End k F.P}

/-- Commutators of coboundaries with infinitesimal automorphisms. -/
theorem commutator_mem_sup {η η' : Module.End k T.P} (h₀ : η ∈ extensions T.ι₀)
    (h₁ : η ∈ extensions T.ι₁) (h : η' ∈ extensions T.ι₀ ⊔ extensions T.ι₁) :
    η.commutator η' ∈ extensions T.ι₀ ⊔ extensions T.ι₁ := by
  obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ := Submodule.mem_sup.1 h
  rw [map_add]
  exact add_mem (Submodule.mem_sup_left (commutator_mem_extensions h₀ hv₀))
    (Submodule.mem_sup_right (commutator_mem_extensions h₁ hv₁))

namespace IsKodairaSpencer

/-- The class of a vector field is unique up to coboundaries. -/
theorem sub_mem_sup (hκ : IsKodairaSpencer h D κ) (hκ' : IsKodairaSpencer h D κ') :
    κ - κ' ∈ extensions F.ι₀ ⊔ extensions F.ι₁ := by
  have h₁ := hκ.sub_zsmul hκ' 1
  rw [one_smul, one_smul, sub_self] at h₁
  exact h₁.mem_sup

variable [CharZero k] [Algebra.FiniteType k H] {e₀ : Module.End k T.P₀} {e₁ : Module.End k T.P₁}
  {e : Module.End k T.P} {f₀ : Module.End k F.P₀} {f₁ : Module.End k F.P₁} {f : Module.End k F.P}

/-- **Kodaira–Spencer classes of a family with an action have weight zero**, up to coboundaries. -/
theorem exists_sub_mem (he : IsFamilyGrading T e₀ e₁ e) (hf : IsFamilyGrading F f₀ f₁ f)
    (hh : ∀ a, h.map (e a) = f (h.map a)) (hκ : IsKodairaSpencer h D κ) :
    ∃ κ₀ ∈ weightDerivations F.P f 0, κ - κ₀ ∈ extensions F.ι₀ ⊔ extensions F.ι₁ := by
  have hκ₁ := (isKodairaSpencer_iff.1 hκ).1
  have h₁ : f.commutator κ ∈ extensions F.ι₀ ⊔ extensions F.ι₁ :=
    hκ.lie_mem_sup he.mem_extensions₀ he.mem_extensions₁ hf.isGrading.mem hh
  obtain ⟨κ₀, h₀, hκ₀⟩ := Module.End.exists_eigenspace_sub_mem
    (fun _ ↦ commutator_mem_sup hf.mem_extensions₀ hf.mem_extensions₁)
    ((hf.isGrading.verticalDerivations_le.trans (iSup_le fun m ↦ le_iSup _ (m : k))) hκ₁) (μ := 0)
    (by simpa using h₁)
  have hle : extensions F.ι₀ ⊔ extensions F.ι₁ ≤ verticalDerivations F.P :=
    sup_le (fun _ h ↦ h.1) fun _ h ↦ h.1
  refine ⟨κ₀, mem_weightDerivations.2 ⟨?_, by simpa using h₀⟩, hκ₀⟩
  simpa using sub_mem hκ₁ (hle hκ₀)

end IsKodairaSpencer

namespace ExponentialChart

variable [CharZero k] {T₀ : TwoChartTorsor H C k} {d n : ℕ} {V : ExponentialChart T₀ R d n}
  {e : Module.End k T₀.P} (hV : ∀ a, V.toPoint.map (V.action a) = e (V.toPoint.map a))

include hV

/-- The derivations that change the gluing are homogeneous at the point. -/
theorem pointDerivation_mem (he : e ∈ verticalDerivations T₀.P) (i : Fin n) :
    (V.pointDerivation i).1 ∈ weightDerivations T₀.P e (2 * V.weight i) := by
  refine ⟨(V.pointDerivation i).2.1, fun a ↦ ?_⟩
  induction a using V.toPoint.homOverlap.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, ← hx, ← hy, add_sub_add_comm]
  | mul x a =>
    have h (b : T₀.P) : (V.pointDerivation i).1 (algebraMap _ T₀.P x * b) =
      algebraMap _ T₀.P x * (V.pointDerivation i).1 b :=
        apply_algebraMap_mul (V.pointDerivation i).2.1 x b
    show e ((V.pointDerivation i).1 (algebraMap _ T₀.P x * V.toPoint.map a)) -
      (V.pointDerivation i).1 (e (algebraMap _ T₀.P x * V.toPoint.map a)) =
        _ • (V.pointDerivation i).1 (algebraMap _ T₀.P x * V.toPoint.map a)
    rw [h, V.pointDerivation_map, apply_algebraMap_mul he, apply_algebraMap_mul he, h, ← hV, ← hV,
      V.pointDerivation_map, ← mul_sub, ← map_sub, (V.mem_weightDerivations i).2, map_smul,
      mul_smul_comm]

/-- **Homogeneous Kodaira–Spencer classes** of the coordinates. -/
theorem exists_sub_mem [Algebra.Smooth k H] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    {e₀ : Module.End k T₀.P₀} {e₁ : Module.End k T₀.P₁} (he : IsFamilyGrading T₀ e₀ e₁ e)
    {i : Fin (d + n)} {κ : Module.End k T₀.P}
    (hκ : IsKodairaSpencer V.toOrigin (V.coordinates.deriv i) κ) :
    ∃ κ₀ ∈ weightDerivations T₀.P e (2 * V.weights i),
      κ - κ₀ ∈ extensions T₀.ι₀ ⊔ extensions T₀.ι₁ := by
  induction i using Fin.addCases with
  | left i =>
    obtain ⟨κ', hκ'⟩ := exists_isKodairaSpencer hμ V.toPoint (V.base.deriv i)
    obtain ⟨κ₀, h₀, h⟩ := hκ'.exists_sub_mem V.isFamilyGrading he hV
    refine ⟨κ₀, by simpa using h₀, ?_⟩
    have := add_mem (hκ.sub_mem_sup (isKodairaSpencer_castAdd hκ')) h
    rwa [sub_add_sub_cancel] at this
  | right i =>
    exact ⟨_, by simpa using pointDerivation_mem hV he.isGrading.mem i,
      hκ.sub_mem_sup (isKodairaSpencer_natAdd (fun i ↦ (V.pointDerivation i).2.1)
        (fun i a ↦ (V.pointDerivation_map i a).symm) i)⟩

end ExponentialChart

end SatakeTheory.CoarseFunctor
