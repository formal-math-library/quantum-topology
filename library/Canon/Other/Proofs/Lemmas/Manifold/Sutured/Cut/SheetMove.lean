import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Extension
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic
import Canon.Other.Proofs.Lemmas.Manifold.EulerCharacteristic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Comap

/-!
# A sheet moved in the open piece

A family of diffeomorphisms from the identity that move nothing outside a closed part of the open
piece carries a sheet to one of its class, with the same germs at the edge, of the same type.

## Main results

* `Canon.Sutured.Piece.IsSheet.comp_move`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece.IsSheet

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

/-- A sheet after the end of a motion in the open piece is a sheet of its class, the same near the
edge and of the same type. -/
theorem comp_move (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) (hfree : SphereFree (P.sheet φ))
    {Θ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} (hc : Continuous fun p : ℝ × N => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) {C : Set N} (hC : IsClosed C) (hCP : C ⊆ {x | 0 < P.height x})
    (hfix : ∀ s, ∀ x ∉ C, Θ s x = x) :
    P.IsSheet (φ ∘ Θ 1) ∧ P.MeetsEdge (φ ∘ Θ 1) ∧ SphereFree (P.sheet (φ ∘ Θ 1)) ∧
      (∀ x ∈ P.edge, φ ∘ Θ 1 =ᶠ[𝓝 x] φ) ∧
      (∃ θ : N → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = φ (Θ 1 x)) ∧
      eulerCharacteristic ↥(P.sheet φ) = eulerCharacteristic ↥(P.sheet (φ ∘ Θ 1)) := by
  have hsymm : ∀ s, ∀ x ∉ C, (Θ s).symm x = x := fun s x hx =>
    (congrArg (Θ s).symm (hfix s x hx).symm).trans ((Θ s).symm_apply_apply x)
  have hside : ∀ T : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (∀ x ∉ C, T x = x) → ∀ x ∈ P.side, T x ∈ P.side :=
    fun T hT x hx => by
      by_cases hxC : x ∈ C
      · exact (show 0 < P.height (T x) from
          hCP (by_contra fun h => h ((T.injective (hT _ h)).symm ▸ hxC))).le
      · rwa [hT x hxC]
  have hsub : {x | P.height x ≤ 0} ⊆ Cᶜ := fun x (hx : P.height x ≤ 0) hxC => hx.not_gt (hCP hxC)
  have hedge : ∀ x ∈ P.edge, φ ∘ Θ 1 =ᶠ[𝓝 x] φ := fun x hx =>
    eventually_of_mem (hC.isOpen_compl.mem_nhds (hsub (le_of_eq hx))) fun y hy =>
      congrArg φ (hfix 1 y hy)
  have hsheet : P.sheet (φ ∘ Θ 1) = Θ 1 ⁻¹' P.sheet φ := Set.ext fun x => and_congr_left fun _ =>
    ⟨fun h => hside _ (hfix 1) x h, fun h =>
      (Θ 1).symm_apply_apply x ▸ hside _ (hsymm 1) _ h⟩
  refine ⟨hφ.comp_symm (Θ 1).symm hC.isOpen_compl hsub (hsymm 1), fun x hx => ?_, ?_, hedge, ?_,
    ?_⟩
  · rw [hsheet, connectedComponentIn_preimage]
    obtain ⟨y, hy, hye⟩ := hm (Θ 1 x) (hsheet ▸ hx :)
    exact ⟨y, by rwa [mem_preimage, hfix 1 y (hsub (le_of_eq hye))], hye⟩
  · intro x hx
    rw [hsheet, connectedComponentIn_preimage]
    exact ⟨fun ψ => (hfree (Θ 1 x) (hsheet ▸ hx :)).false
      (((Θ 1).toHomeomorph.subtype fun _ => Iff.rfl).symm.trans ψ)⟩
  · classical
    obtain ⟨g, hg⟩ : ∃ g : N → Circle, ∀ x ∈ P.side, (g x : ℂ) = φ x :=
      ⟨fun x => if h : x ∈ P.side then
          ⟨φ x, mem_sphere_zero_iff_norm.2 (hφ.norm_eq_one x h)⟩ else 1,
        fun x hx => by simp [hx]⟩
    have hgc : ContinuousOn g P.side := by
      refine continuousOn_iff_continuous_domRestrict.2 (continuous_induced_rng.2 ?_)
      exact (hφ.contMDiff.continuous.comp continuous_subtype_val).congr fun x => (hg x x.2).symm
    obtain ⟨θ, hθ, hθe⟩ : HasLiftOn (fun x => g (Θ 1 x) / g x) P.side := by
      refine hasLiftOn_of_homotopy (H := fun q : ℝ × N => g (Θ q.1 q.2) / g q.2)
        ((hgc.comp hc.continuousOn fun q hq => hside _ (hfix q.1) q.2 hq.2).div'
          (hgc.comp continuous_snd.continuousOn fun q hq => hq.2))
        ⟨fun _ => 0, continuousOn_const, fun x _ => ?_⟩
      simp [h0]
    refine ⟨θ, hθ, fun x hx => ?_⟩
    have h := congrArg (fun z : Circle => (z : ℂ)) (hθe x hx)
    simp only [Circle.coe_exp, Circle.coe_div, hg x hx, hg _ (hside _ (hfix 1) x hx)] at h
    rw [h, div_mul_cancel₀]
    exact fun h' => by simpa [h'] using hφ.norm_eq_one x hx
  · rw [hsheet]
    exact (eulerCharacteristic_eq_of_homotopyEquiv ((Θ 1).toHomeomorph.subtype
      (p := fun x => x ∈ Θ 1 ⁻¹' P.sheet φ) fun _ => Iff.rfl).toHomotopyEquiv).symm

end Canon.Sutured.Piece.IsSheet

end
