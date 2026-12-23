import Canon.Other.Proofs.Lemmas.Knot.GenusRank.Carrier
import Canon.Other.Proofs.Lemmas.Topology.CircleMaps

/-!
# Maps of a Seifert surface to the circle

A Seifert surface has small simply connected open sets, so every homomorphism of its first
homology to the integers is the degree of a map to `ℝ / ℤ`.

## Main results

* `Canon.SeifertSurface.exists_addCircleMap`
-/

noncomputable section

open Set Filter Topology
open scoped Real unitInterval

namespace Canon

namespace SeifertSurface

variable {L : Link} (F : SeifertSurface L)

/-- Every homomorphism of the first homology of a Seifert surface to the integers is the increase
of the lifts of a map to `ℝ / ℤ` along loops. -/
theorem exists_addCircleMap (x : F.carrier) (c : AbelianizedFundamentalGroup F.carrier x →+ ℤ) :
    ∃ f : C(F.carrier, AddCircle (1 : ℝ)), ∀ (p : Path x x) (θ : C(I, ℝ)),
      (∀ t, ((θ t : ℝ) : AddCircle (1 : ℝ)) = f (p t)) →
        (c (abelianizedClass (FundamentalGroup.fromPath ⟦p⟧)) : ℝ) = θ 1 - θ 0 := by
  have := isCompact_iff_compactSpace.1 F.isCompact
  obtain ⟨f, a, ha, hf⟩ := CircleMaps.exists_circleMap (fun z => by
    obtain ⟨V, -, hV, hzV, hsc⟩ := F.exists_isSimplyConnected_subset z univ_mem
    exact ⟨V, hV, hzV, hsc⟩) x c
  let h := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm
  refine ⟨(h : C(Circle, AddCircle (1 : ℝ))).comp f, fun p θ hθ => ?_⟩
  have hL : ∀ t, Circle.exp (2 * π * θ t) = f (p t) := fun t => by
    have := congrArg (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))) (hθ t)
    rw [ContinuousMap.comp_apply, ContinuousMap.coe_coe, Homeomorph.apply_symm_apply,
      AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one] at this
    exact this
  let L : C(I, ℝ) := ⟨fun t => 2 * π * θ t, by fun_prop⟩
  have hb : Circle.exp (L 0) = f x := by rw [← p.source]; exact hL 0
  have h1 := hf (abelianizedClass (FundamentalGroup.fromPath ⟦p⟧))
  rw [CircleMaps.circleTurns_eq f x a (L 0) ha hb,
    circleTurns_abelianizedClass f x (L 0) hb p L rfl hL] at h1
  have h2 : (2 * π) * ((c (abelianizedClass (FundamentalGroup.fromPath ⟦p⟧)) : ℝ) - (θ 1 - θ 0)) = 0 := by
    simp only [L, ContinuousMap.coe_mk] at h1
    linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (by positivity))

end SeifertSurface

end Canon
