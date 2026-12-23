import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.UnitFrame

/-!
# The lengths of the frames of two twists

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.IsFrame.length_add`: without first cohomology in a twist,
  the frames of a larger twist are longer by the rank of the bundle on the divisor at infinity.
-/

noncomputable section

open Matrix TensorProduct
open HopfAlgebra (AffineTorsor)
open SatakeTheory.CoarseFunctor
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R}
  {a a' : ℕ} {m : ℤ} {j : ℕ} {v : Fin a → T.P₀.rows c × T.P₁.rows c}
  {v' : Fin a' → T.P₀.rows c × T.P₁.rows c}

/-- **The lengths of the frames of two twists.** -/
theorem IsFrame.length_add [Nontrivial R] (hc : FDComod.IsComatrix (k := k) c)
    (hT : Function.Surjective (T.cech c m)) (hv : T.IsFrame c m v) (hv' : T.IsFrame c (m + j) v') :
    a' = a + n * Module.finrank k (C.A₁ ⧸ Ideal.span {C.s ^ j}) := by
  have := finite_quotient_span_s_pow C j
  have := T.P₁.isScalarTower_rows (c := c)
  let Q := EvalModule T.P₁ c (Ideal.span {C.s ^ j})
  obtain ⟨_, _⟩ := EvalModule.finite_projective T.P₁ hc (Ideal.span {C.s ^ j})
  obtain ⟨A, hA⟩ := exists_isTransition hv.mem hv'
  let q : T.P₁.rows c →ₗ[R] Q := (EvalModule.mk T.P₁ c (Ideal.span {C.s ^ j})).restrictScalars R
  have hq (w : T.P₁.rows c) : q w = 0 ↔ ∃ w', ((1 : R) ⊗ₜ[k] (C.s ^ j)) • w' = w :=
    EvalModule.mk_span_singleton_eq_zero
  let g : (Fin a' → R) →ₗ[R] Q := q ∘ₗ LinearMap.snd R _ _ ∘ₗ Fintype.linearCombination R v'
  have hAv (z : Fin a → R) : ∑ l, (A *ᵥ z) l • v' l = twistUp T c j (∑ i, z i • v i) := by
    have hi (i : Fin a) : twistUp T c j (z i • v i) = z i • ∑ l, A l i • v' l :=
      (map_smul (twistUp T c j) (z i) (v i)).trans (congrArg _ (hA i))
    rw [map_sum]
    simp only [hi, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, Matrix.mulVec, dotProduct, mul_comm]
  have hg : Function.Surjective g := fun y ↦ by
    obtain ⟨y, rfl⟩ := EvalModule.mk_surjective T.P₁ c _ y
    obtain ⟨r, y', hy⟩ := exists_eq_sum_add hT hv' y
    refine ⟨r, Eq.trans ?_ ((congrArg q hy).trans (map_add q _ _)).symm⟩
    rw [(hq _).2 ⟨y', rfl⟩, add_zero]
    exact congrArg q Prod.snd_sum
  have hfg : Function.Exact A.mulVecLin g := fun x ↦ by
    refine ⟨fun h ↦ ?_, ?_⟩
    · obtain ⟨w, hw⟩ := (hq _).1 h
      have hup : twistUp T c j ((∑ l, x l • v' l).1, w) = ∑ l, x l • v' l := Prod.ext rfl hw
      obtain ⟨z, hz⟩ := (hv.existsUnique ((∑ l, x l • v' l).1, w) (by
        rw [LinearMap.mem_ker, ← cech_twistUp m j, hup]
        exact Submodule.sum_mem _ fun l _ ↦ LinearMap.mem_ker.2 <|
          (T.cech_baseSMul (x l) (v' l)).trans
            (by rw [LinearMap.mem_ker.1 (hv'.mem l), smul_zero]))).exists
      exact ⟨z, hv'.eq_of_sum_eq ((hAv z).trans ((congrArg _ hz).trans hup))⟩
    · rintro ⟨z, rfl⟩
      exact (hq _).2 ⟨(∑ i, z i • v i).2, (congrArg Prod.snd (hAv z)).symm⟩
  have hf : Function.Injective A.mulVecLin := fun z z' h ↦
    hv.eq_of_sum_eq (twistUp_injective hc T j ((hAv z).symm.trans ((congrArg
      (fun x ↦ ∑ l, x l • v' l) h).trans (hAv z'))))
  obtain ⟨σ, hσ⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hg)
  let e := (hfg.splitSurjectiveEquiv hf ⟨σ, hσ⟩).1
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum R) := inferInstance
  have h := congrFun (Module.rankAtStalk_eq_of_equiv e) p
  rw [Module.rankAtStalk_prod, Pi.add_apply, EvalModule.rankAtStalk_eq T.P₁ hc] at h
  simpa using h

end ClassicalLanglands.BunG.TwoChartTorsor
