/-
The perverse sheaf of the graph of the differential of a power.
-/
import Canon.FurtherTheory.LagrangianFloer.VanishingCycles.Sanity
import Canon.Lemmas.FurtherTheory.LagrangianFloer.Comparison
import Canon.Lemmas.FurtherTheory.LagrangianFloer.PerverseStalk
import Canon.Lemmas.FurtherTheory.LagrangianFloer.Quadric
import Canon.Models.FurtherNotions.SimplyConnectedVanishing

/-!
# The perverse sheaf of the graph of the differential of a power

The graph of the differential of `q ^ n` meets the zero section of `T*ℂ` in one point, with
multiplicity `n - 1`, the Milnor number of the function.

## Main results

* `FurtherNotions.PowerPerverseSheaf.homology_stalk`: the stalk of the perverse sheaf at this point has
  rank `n - 1`.
-/

open CategoryTheory TopologicalSpace Topology Set TopCat.Sheaf.Microlocal
open FurtherTheory.LagrangianFloer FurtherTheory.LagrangianFloer.Cotangent
open FurtherTheory.LagrangianFloer.VanishingCyclesTest FurtherNotions.SimplyConnectedVanishing
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PowerPerverseSheaf

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard graphChartedSpace graph_isManifold

variable {k : Type} [CommRing k] {n : ℕ} (hn : 2 ≤ n) {f : HolomorphicOn (⊤ : Opens (Coord 1))}
  (hf : ∀ q, f.1 q = q 0 ^ n)
include hn hf

theorem differential_eq_zero_iff (q : Coord 1) : differential f.1 q = 0 ↔ q 0 = 0 := by
  have h : HasFDerivAt f.1 _ q := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ)
    0).hasFDerivAt.pow n).congr_of_eventuallyEq (.of_forall hf)
  have e : differential f.1 q 0 = n * q 0 ^ (n - 1) :=
    (congrArg (fun l : Coord 1 →L[ℂ] ℂ => l (Pi.single 0 1)) h.fderiv).trans (by simp)
  rw [funext_iff, Fin.forall_fin_one, e]
  simp [show n ≠ 0 by omega, show n - 1 ≠ 0 by omega]

/-- The stalk of the perverse sheaf of the zero section and the graph of the differential of
`q ^ n` has rank `n - 1`. -/
theorem homology_stalk {S₀ : CanonicalRoot 1 (graph (zeroOn (⊤ : Opens (Coord 1))))}
    {S₁ : CanonicalRoot 1 (graph f)} {X : TopCat.{0}} {j : X → (pair f S₀ S₁).ambient}
    {hj : IsIntersection (pair f S₀ S₁) j} {K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))}
    (hK : IsPerverseSheafOfPair k hj K) (x : X) :
    Nonempty (((stalkFunctor k x).obj K.obj).homology 0 ≃ₗ[k] (Fin (n - 1) → k)) := by
  obtain ⟨-, θ, -⟩ := hK
  let c := chart f S₀ S₁
  have hn0 : n ≠ 0 := by omega
  have h0 := differential_eq_zero_iff hn hf
  have hc : c.toChart = _ := chart_toChart f S₀ S₁ fun q _ h =>
    (hf q).trans (by rw [(h0 q).1 h, zero_pow hn0])
  let F := c.toFamily
  have hb (z : Coord 0 × Coord 1) : z ∈ F.base := by
    show (z.2, (0 : Coord 1)) ∈ c.toChart.target
    rw [hc]
    trivial
  let G : ℂ × Coord 0 ≃ₜ F.base :=
    { toFun w := ⟨(w.2, fun _ => w.1), hb _⟩
      invFun z := (z.1.2 0, z.1.1)
      left_inv _ := rfl
      right_inv z := Subtype.ext (Prod.ext rfl (funext fun i =>
        congrArg z.1.2 (Subsingleton.elim _ _)))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let f' : C^ω⟮𝓘(ℂ, ℂ × Coord 0), ℂ × Coord 0; 𝓘(ℂ), ℂ⟯ :=
    ⟨fun z => z.1 ^ n, ContDiff.contMDiff (by fun_prop)⟩
  obtain ⟨z, rfl⟩ := c.exists_toIntersection_eq hj (x := x) (by rw [hc]; trivial)
  let w : f' ⁻¹' {0} := ⟨G.symm z.1, by
    show (z.1.1.2 0) ^ n = 0
    rw [(h0 _).1 z.2, zero_pow hn0]⟩
  have hw := (stalk_pow k hn0 (f := f') (fun _ => rfl) w).map fun e => (constantStalkIso subset_rfl
    w 0 ≪≫ stalkHomologyIso (P := TopCat.of (f' ⁻¹' {0})) _ w 0).toLinearEquiv.symm.trans e
  exact hw.map2 (fun e e' => ((stalkImageEquiv F z (θ F) 0).trans
    (stalkFamilyEquiv F z (by norm_num))).trans (e'.trans e)) (nonempty_stalkEquiv (f' := f')
      F.isDoubleCovering F.potentialMap_eq_zero (fun _ h => h) ⟨G, G.continuous⟩ G.isOpenEmbedding
      (fun w => (hf (G w).1.2).symm) (fun w hw => (h0 _).2 (eq_zero_of_pow_eq_zero hw))
      (G.apply_symm_apply z.1) 0)

end FurtherNotions.PowerPerverseSheaf

end
