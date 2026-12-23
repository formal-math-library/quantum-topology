/-
A loop group space with proper moment map as the fibre product over its holonomy manifold.
-/
import Canon.Geometry.Manifold.LoopGroup.Correspondence
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondencePieces

/-!
# The fibre product over the holonomy manifold

When the moment map of a loop group space is proper, the projection to a holonomy manifold and
the moment map identify the space with the fibre product of the manifold and the connections,
on points and on tangent vectors.

## Main results

* `StatementNotions.LoopGroup.isFibreProduct_of_isHolonomyManifold`.
-/

noncomputable section

open Set Function LieGroup
open scoped Manifold ContDiff

universe v

namespace StatementNotions.LoopGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] [ConnectedSpace G] {s : ℝ} [Fact (1 / 2 < s)] {m : OrthogonalStructure 𝓘(ℝ, E) G}

/-- A loop group space with proper moment map is the fibre product, by its projection, of any of
its holonomy manifolds and the connections. -/
theorem isFibreProduct_of_isHolonomyManifold {d : ℕ} (N : HamiltonianLoopSpace.{v} m s)
    (M : QuasiHamiltonianSpace.{v} m d) {q : N.carrier → M.carrier}
    (hq : IsHolonomyManifold 𝓘(ℝ, N.Model) (𝓡 d) m N.form N.momentMap M.momentMap q)
    (hN : IsProperMap N.momentMap) : N.IsFibreProduct M q := by
  have hσ := hq.isHamiltonian
  let := SobolevLoop.gaugeMulAction (E := E) (G := G) (s := s)
  obtain ⟨U, sec, g, hcov⟩ := SobolevLoop.exists_gaugeCover (E := E) (G := G) (s := s)
  have hQ := Manifold.isGaugeQuotient_of_submersion
    (Ω := SobolevLoop.basedSubgroup E G s) (hol := fun a => loopHolonomy a 1)
    hσ.contMDiffSMul.contMDiff_smul hσ.contMDiff_momentMap hN
    (fun u _ z => hσ.momentMap_smul u z) hq.contMDiff hq.surjective hq.surjective_mfderiv
    hq.eq_iff hq.momentMap_eq
  have hV : ContMDiff (𝓘(ℝ, LoopAlgebra E s).prod 𝓘(ℝ, LoopConnection E s))
      𝓘(ℝ, LoopConnection E s) ∞
      fun x : SobolevLoop E G s × LoopConnection E s => x.1 • x.2 :=
    SobolevLoop.contMDiff_uncurry_gaugeAction
  refine ⟨hq.contMDiff, hQ.injective_prodMap hcov, fun p => ?_, fun x v α => ?_⟩
  · exact (Set.ext_iff.1 (hQ.range_prodMap hcov) p).trans Iff.rfl
  let T : N.Model →L[ℝ] EuclideanSpace ℝ (Fin d) × LoopConnection E s :=
    mfderiv 𝓘(ℝ, N.Model) ((𝓡 d).prod 𝓘(ℝ, LoopConnection E s))
      (fun w : N.carrier => (q w, N.momentMap w)) x
  have hT : ∀ u, T u = (mfderiv 𝓘(ℝ, N.Model) (𝓡 d) q x u,
      mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x u) := fun u =>
    DFunLike.congr_fun (mfderiv_prodMk ((hq.contMDiff x).mdifferentiableAt (by simp))
      ((hσ.contMDiff_momentMap x).mdifferentiableAt (by simp))) u
  have hinj : Injective T := hQ.injective_mfderiv_prodMap hcov hq.contMDiff hq.surjective_mfderiv x
  have hrange := (SetLike.ext_iff.1
    (hQ.range_mfderiv_prodMap hcov hq.contMDiff hq.surjective_mfderiv hV x)
    ((v, α) : EuclideanSpace ℝ (Fin d) × LoopConnection E s)).trans sub_eq_zero
  refine ⟨fun ⟨u, hu, _⟩ => hrange.1 ⟨u, (hT u).trans (Prod.ext hu.1 hu.2)⟩, fun h => ?_⟩
  obtain ⟨u, hu⟩ := hrange.2 h
  refine ⟨u, ⟨congrArg Prod.fst ((hT u).symm.trans hu), congrArg Prod.snd ((hT u).symm.trans hu)⟩,
    fun u' hu' => hinj (((hT u').trans (Prod.ext hu'.1 hu'.2)).trans hu.symm)⟩

end StatementNotions.LoopGroup

end
