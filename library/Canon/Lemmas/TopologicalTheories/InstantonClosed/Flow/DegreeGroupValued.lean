/-
Group valued additive homotopy invariants of gauge transformations.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.DegreeNormalForm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.PointValue
import Canon.Lemmas.InstantonFloer.Closed.DegreeInteger

/-!
# Group valued invariants

On a connected manifold a function of gauge transformations with values in a commutative group
which is additive and invariant under homotopies is a multiple of the degree: it is a multiple of
its value on one small cap piece, and so is the degree.

## Main results

* `FarTopology.InstantonClosed.exists_eq_zsmul_gaugeDegree`: the factorisation through the degree.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold InstantonFloer.Closed SingularInstanton

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- At a preimage of `-1` the Jacobian of minus the imaginary part is the determinant of the
matrix of the gauge transformation. -/
theorem det_frameDeriv_neg_imPart {γ : M → ℍ[ℝ]} (hγ : γ ∈ gaugeGroup M) {x : M} (hx : γ x = -1) :
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i =>
      frameDeriv e.toFun i (fun y => -imPart (γ y)) x) = (logDerivMatrix e γ x).det := by
  have h : ∀ a, frameDeriv e.toFun a (fun y => -imPart (γ y)) x = -imPart (e.deriv a γ x) :=
    fun a => frameDeriv_clm_apply e.toFun a (-imPart) (mdifferentiableAt_of_mem_gaugeGroup hγ x)
  rw [Module.Basis.det_apply, ← Matrix.det_transpose (logDerivMatrix e γ x)]
  congr 1
  ext c a
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, h, PiLp.neg_apply, imPart_apply, Matrix.transpose_apply,
    logDerivMatrix, Matrix.of_apply, hx]
  simp

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Group valued invariants factor through the degree**: there is one `c` such that the value at
each gauge transformation is `n • c`, with `n` its degree. -/
theorem exists_eq_zsmul_gaugeDegree [ConnectedSpace M] {A : Type} [AddCommGroup A]
    {Φ : (M → ℍ[ℝ]) → A}
    (hmul : ∀ g ∈ gaugeGroup M, ∀ h ∈ gaugeGroup M, Φ (g * h) = Φ g + Φ h)
    (hhom : ∀ Gs : ℝ → M → ℍ[ℝ],
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × M => Gs q.1 q.2) →
      (∀ s, Gs s ∈ gaugeGroup M) → Φ (Gs 0) = Φ (Gs 1)) :
    ∃ c : A, ∀ g ∈ gaugeGroup M, ∃ n : ℤ, gaugeDegree e g = n ∧ Φ g = n • c := by
  set Ψ : (M → ℍ[ℝ]) → A × ℝ := fun g => (Φ g, gaugeDegree e g) with hΨ
  have hΨm : ∀ g ∈ gaugeGroup M, ∀ h ∈ gaugeGroup M, Ψ (g * h) = Ψ g + Ψ h := fun g hg h hh =>
    Prod.ext (hmul g hg h hh) (gaugeDegree_mul e hg hh)
  have hΨh : ∀ Gs : ℝ → M → ℍ[ℝ],
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × M => Gs q.1 q.2) →
      (∀ s, Gs s ∈ gaugeGroup M) → Ψ (Gs 0) = Ψ (Gs 1) := fun Gs hs hm =>
    Prod.ext (hhom Gs hs hm) (gaugeDegree_eq_of_homotopy e hs hm 0 1)
  by_cases hone : ∃ g ∈ gaugeGroup M, gaugeDegree e g = 1
  · obtain ⟨cd, hcd⟩ := exists_capPiece_value e hΨh
    have hk : ∀ g ∈ gaugeGroup M, ∃ k : ℤ, Ψ g = k • cd := fun g hg => by
      refine exists_zsmul_of_capPieces e hΨm hΨh (fun γ hγ x hx hd => ?_) hg
      obtain ⟨U₀, hU₀, h⟩ := hcd x univ (fun y => -imPart (γ y)) isOpen_univ trivial
        ((-imPart).contMDiff.comp hγ.1).contMDiffOn (by ext c; simp [hx, imPart_apply,
          Quaternion.inner_def, imUnit_re])
        (by rwa [det_frameDeriv_neg_imPart e hγ hx])
      exact ⟨U₀, hU₀, fun U hU hxU hUs => by simpa only [smul_neg] using h U hU hxU hUs⟩
    obtain ⟨g₁, hg₁, hd₁⟩ := hone
    obtain ⟨k₁, hk₁⟩ := hk g₁ hg₁
    refine ⟨k₁ • cd.1, fun g hg => ?_⟩
    obtain ⟨n, hn⟩ := exists_int_gaugeDegree_eq e hg
    obtain ⟨k, hkg⟩ := hk g hg
    refine ⟨n, hn, ?_⟩
    have h1 : (1 : ℝ) = k₁ * cd.2 := by
      simpa [hΨ, hd₁, zsmul_eq_mul] using congrArg Prod.snd hk₁
    have h2 : (n : ℝ) = k * cd.2 := by
      simpa [hΨ, hn, zsmul_eq_mul] using congrArg Prod.snd hkg
    have h3 : k = n * k₁ := by
      have : (k : ℝ) = n * k₁ := by linear_combination (k : ℝ) * h1 - (k₁ : ℝ) * h2
      exact_mod_cast this
    rw [← mul_zsmul, ← h3]
    exact congrArg Prod.fst hkg
  · refine ⟨0, fun g hg => ⟨0, ?_⟩⟩
    have h := eq_zero_of_pieces e hΨm hΨh
      (fun e' As _ _ _ _ τ hτ g' hg' h' hh' K hK hKτ hgK hhK hgh hHs => absurd
        ⟨g', hg', gaugeDegree_eq_one_of_piece e hτ hg' hh' hK hKτ hgK hhK hgh hHs⟩ hone) hg
    exact ⟨(congrArg Prod.snd h).trans Int.cast_zero.symm, by
      rw [zero_zsmul]; exact congrArg Prod.fst h⟩

end FarTopology.InstantonClosed
