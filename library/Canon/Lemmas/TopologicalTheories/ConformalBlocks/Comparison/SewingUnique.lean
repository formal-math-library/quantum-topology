/-
Glueing isomorphisms that are sewing are determined up to one scalar for each label.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Unique

/-!
# Uniqueness of sewing

The glueing isomorphisms of a modular functor of sections are sewing for some sewing elements.  The
elements are unique up to one scalar for each label, and near a curve there is only one isomorphism
that is sewing for given elements.  So sewing fixes the glueing isomorphisms of all surfaces up to
these scalars.

## Main results

* `FarTopology.ConformalBlocks.IsSewing.exists_glueIso_eq_smul`: the comparison.
-/

noncomputable section

open BordismB BordismB.MarkedSurface
open scoped Manifold

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {V W : BordismB.ModularFunctor (LevelLabel hN K)}

/-- **Sewing determines the glueing isomorphisms.**  If the glueing isomorphisms of two modular
functors are sewing on sections, then they agree there up to one scalar for each label, the same for
all surfaces. -/
theorem IsSewing.exists_glueIso_eq_smul {e : SectionIdentification V} {e' : SectionIdentification W}
    (hV : IsSewing V e) (hW : IsSewing W e') :
    ∃ a : LevelLabel hN K → ℂˣ, ∀ (S S' : MarkedSurface) (p q : S.points)
      (g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)))
      (G : S.Glueing p q g S') (l : S'.points → LevelLabel hN K)
      (x : V.obj (Labeled.mk S' l)) (y : W.obj (Labeled.mk S' l)), e _ x = e' _ y →
        ∀ μ, e' _ (W.glueIso G l y μ) = (a μ : ℂ) • e _ (V.glueIso G l x μ) := by
  obtain ⟨γ, hγ, hsew⟩ := hV
  obtain ⟨γ', hγ', hsew'⟩ := hW
  choose b hb0 hb using fun μ => (hγ μ).exists_eq_smul (hγ' μ)
  let a : LevelLabel hN K → ℂˣ := fun μ => (Units.mk0 (b μ) (hb0 μ))⁻¹
  refine ⟨a, fun S S' p q g G l x y hxy μ => ?_⟩
  let U := ConformalBlocks.rescale a V
  obtain ⟨m, c, hc, hp⟩ := PointedCurve.exists_isAdapted G
  have hU : IsSewnNear G γ' c (fun i : Σ l, U.obj (Labeled.mk S' l) => i.1)
      (fun i => (e _ i.2).1) fun i μ => (e _ (U.glueIso G i.1 i.2 μ)).1 := by
    obtain ⟨f, hf, hev⟩ := hsew S S' p q g G m c hc
    refine ⟨f, hf, hev.mono fun t ht i => ?_⟩
    have h' := (ht i).rescale a
    rw [show (fun μ d => ((a μ)⁻¹ : ℂˣ).1 • γ μ d) = γ' from
      funext fun μ => funext fun d => by simp [a, hb μ d]] at h'
    show IsSewnAt G γ' f t i.1 c (e _ i.2).1 fun μ =>
      (e _ ((a μ : ℂ) • V.glueIso G i.1 i.2 μ)).1
    simp only [map_smul, Submodule.coe_smul]
    exact h'
  have h := IsSewingNear.eq (PointedCurve.eventually_exists_isPlumbed G c hc hp)
    (fun _ d _ h0 => section_eq_of_apply_eq (c := d) (Φ' := 0) h0)
    (isSewingNear_sectionGlueing (V := U) hU)
    (isSewingNear_sectionGlueing (hsew' S S' p q g G m c hc))
  have h₁ := congrFun (LinearEquiv.congr_fun (congrFun h l) (e _ x)) μ
  replace h₁ := (sectionGlueing_apply (V := U) e G l x μ).symm.trans h₁
  have h₂ := sectionGlueing_apply e' G l y μ
  rw [← hxy] at h₂
  exact (h₁.trans h₂).symm.trans (map_smul (e _) (a μ : ℂ) (V.glueIso G l x μ))

end FarTopology.ConformalBlocks

end
