/-
A family of tame perturbations that separates paths off a sequence of sets of gauge classes.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.IrreduciblePaths
import Canon.Lemmas.MonopoleFloer.BlownUp.ReduciblePaths
import Canon.Lemmas.MonopoleFloer.Reducible.QuadraticPerturbation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.FiniteOrbits

/-!
# Separating families

For a sequence of finite sets of gauge classes there is one family of tame perturbations with a
sequence of subspaces of parameters.  The members of the `n`-th subspace vanish on the `n`-th set
with their first two derivatives, and they separate the paths off this set.  Those among them which
vanish at all reducible pairs still separate the irreducible paths and the spinors along the
reducible ones.

## Main definitions and result

* `FurtherProofs.MonopoleKnot.TameFamily.restrict`: the members with parameters in a subspace.
* `FurtherProofs.MonopoleKnot.TameFamily.reducibleKernel`: the parameters of the members which
  vanish at the reducible pairs.
* `MonopoleFloer.exists_tameFamily_separates`: the family.
-/

open scoped Manifold ContDiff Real
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- The members of a family of perturbations with parameters in a subspace. -/
def FurtherProofs.MonopoleKnot.TameFamily.restrict {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Q : TameFamily he u E) (F : Submodule ℝ E) : TameFamily he u F where
  map := Q.map ∘ₗ F.subtype
  isTame ε := Q.isTame ε
  exists_pathNormNat_le k z hz := (Q.exists_pathNormNat_le k z hz).imp fun _ hC ε => hC ε

/-- The parameters of the members which vanish at the reducible pairs. -/
def FurtherProofs.MonopoleKnot.TameFamily.reducibleKernel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Q : TameFamily he u E) : Submodule ℝ E :=
  ⨅ a : {a : Y → Fin 3 → ℝ // ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a},
    LinearMap.ker (LinearMap.proj ((a.1, 0) : MonopoleFloer.Field Y) ∘ₗ Q.map)

namespace MonopoleFloer

/-- The members which vanish at the reducible pairs. -/
theorem mem_reducibleKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : TameFamily he u E} {ε : E} : ε ∈ Q.reducibleKernel ↔ ∀ a : Y → Fin 3 → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a → Q.map ε (a, 0) = 0 := by
  simp [TameFamily.reducibleKernel]

/-- They form a closed subspace. -/
theorem isClosed_reducibleKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : TameFamily he u E) : IsClosed (Q.reducibleKernel : Set E) := by
  refine isClosed_of_closure_subset fun ε hε => mem_reducibleKernel.2 fun a ha => ?_
  have hx : IsSmoothField ((a, 0) : Field Y) := ⟨ha, contMDiff_const⟩
  have hv := isSmoothField_apply (Q.isTame ε).smooth hx
  obtain ⟨C, hC⟩ := Q.exists_pathNormNat_le 0 _ (isSmoothFamily_const hx)
  obtain ⟨δ, hδ, hδε⟩ := mem_closure_iff_seq_limit.1 hε
  have h1 : fieldNorm e 0 (Q.map ε (a, 0)) ≤ 0 := by
    refine ge_of_tendsto' (by simpa using ((tendsto_const_nhds (x := ε)).sub hδε).norm.const_mul C)
      fun n => ?_
    have h2 := hC (ε - δ n)
    rwa [map_sub, Pi.sub_apply, mem_reducibleKernel.1 (hδ n) a ha, sub_zero,
      pathNormNat_const] at h2
  have h2 := abs_fieldInner_le he hv hv
  rw [le_antisymm h1 (Real.sqrt_nonneg _), zero_mul] at h2
  exact eq_zero_of_fieldInner_self he hv (abs_nonpos_iff.1 h2)

omit [T2Space Y] in
/-- The gradient of a product vanishes at the critical zeros of one factor. -/
private theorem apply_eq_zero_of_mul [Nonempty Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {A B : Field Y → ℝ}
    (hA : IsCosineFamily e fun _ : ℝ × ℝ => A) {q : Field Y → Field Y} (hq : IsSmoothMap q)
    (h : IsGradientOf e (fun x => A x * B x) q) {x : Field Y} (hx : IsSmoothField x) (hB : B x = 0)
    (hB' : ∀ h, IsSmoothField h → HasDerivAt (fun r : ℝ => B (x + r • h)) 0 0) : q x = 0 := by
  have hv := isSmoothField_apply hq hx
  have h1 := ((hA.contDiff he (s := fun _ => 0) contDiff_const
    (isSmoothFamily_add_smul hx hv)).differentiable (by simp) 0).hasDerivAt.mul (hB' _ hv)
  exact eq_zero_of_fieldInner_self he hv ((h x _ hx hv).unique (h1.congr_deriv (by simp [hB])))

/-- **A family that separates paths** off the gauge classes of the pairs `r n i`, for all `n`. -/
theorem exists_tameFamily_separates [ConnectedSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {ι : ℕ → Type*}
    [∀ n, Finite (ι n)] {r : ∀ n, ι n → Field Y} {C : ℕ → Set (Field Y)}
    (hC : ∀ n, ∀ x ∈ C n, IsSmoothField x ∧ ∀ g ∈ gaugeGroup Y, gaugeField he u g x ∈ C n)
    (hr : ∀ n i, r n i ∈ C n)
    (hCr : ∀ n, ∀ x ∈ C n, ∃ i, ∃ g ∈ gaugeGroup Y, x = gaugeField he u g (r n i)) :
    ∃ Q : TameFamily he u (lp (fun _ : ℕ => ℝ) 1), ∀ n,
      ∃ F : Submodule ℝ (lp (fun _ : ℕ => ℝ) 1), IsClosed (F : Set (lp (fun _ : ℕ => ℝ) 1)) ∧
        (Q.restrict F).IsFlatOn 2 (C n) ∧ (Q.restrict F).SeparatesIrreducibly (C n) ∧
        (Q.restrict F).SeparatesReducible (C n)
          (fun z w => AreSpinorsTurned he u z w ∧ AreFormsTangent he u z w) ∧
        (Q.restrict (F ⊓ Q.reducibleKernel)).SeparatesIrreducibly (C n) ∧
        (Q.restrict (F ⊓ Q.reducibleKernel)).SeparatesReducible (C n) (AreSpinorsTurned he u) := by
  obtain ⟨P⟩ := nonempty_phaseAtlas he
  obtain ⟨V⟩ := nonempty_denseCurve Y P.Test
  obtain ⟨H, hH, hHg, hH0⟩ := exists_orbitFunctions_of_finite he ⟨hu, hu0⟩ fun n i =>
    (hC n _ (hr n i)).1
  obtain ⟨M, hM, hMg, hM0⟩ := exists_reducibleFunction he ⟨hu, hu0⟩
  obtain ⟨N, s, Q', hN, hs, hNg, hN0, -, hQ', hQ'0, hsep⟩ :=
    exists_quadratic_isCosineFamily (he := he) ⟨hu, hu0⟩
  have hHC (n : ℕ) (x : Field Y) (hx : IsSmoothField x) : H ((1 / 2) ^ n) x = 0 ↔ x ∈ C n := by
    refine ((hH0 x hx).2 n).trans ⟨?_, hCr n x⟩
    rintro ⟨i, g, hg, rfl⟩
    exact (hC n _ (hr n i)).2 g hg
  obtain ⟨d, hd, hdK⟩ := exists_seq_subset_closure (K := Icc (0 : ℝ) 1 ×ˢ Icc (-π) π)
    ⟨(0, 0), by simp, by simp [Real.pi_nonneg]⟩
  obtain ⟨φ, hφ⟩ := exists_surjective_nat (ℕ × ℕ × Fin 3 × ℕ)
  -- three kinds of functions, chosen by the vector in the parameter
  have hW := P.isCosineFamily_wave he ⟨hu, hu0⟩ V
  have hv (m : Fin 3) : IsCosineFamily e fun (q : ℝ × (ℝ × ℝ) × (Fin 3 → ℝ) × ℝ) _ =>
      Real.sin (q.2.2.1 m) := .of_contDiff (by fun_prop) fun q => Real.abs_sin_le_one _
  obtain ⟨Q, hQ, hQ0⟩ := (hH.comp_left
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × (ℝ × ℝ) × (Fin 3 → ℝ) × ℝ → ℝ))
    ).exists_flat_tameFamily_of_mem he ⟨hu, hu0⟩
      ((hW.comp_left (g := fun q : ℝ × (ℝ × ℝ) × (Fin 3 → ℝ) × ℝ => q.2.1) (by fun_prop)).mul he
        ((hv 0).add he (((hv 1).mul he ((hM.mul he hM).comp_left (contDiff_const (c := 0)))).add he
          ((hv 2).mul he (hN.comp_left (g := fun q => q.2.2.2) (by fun_prop))))))
    (fun q => hHg q.1) (fun q g hg x hx => by
      rw [P.wave_gaugeField he ⟨hu, hu0⟩ V hg _ hx, hMg g hg x hx, hNg _ g hg x hx])
    (fun q x hx => (hH0 x hx).1 _) (K := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc (-π) π) ×ˢ
      range (fun m : Fin 3 => Pi.single m (π / 2)) ×ˢ Icc 0 1)
    (isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).prod
      ((finite_range _).isCompact.prod isCompact_Icc)))
    (p := fun j => ((1 / 2) ^ (φ j).1, d (φ j).2.1, Pi.single (φ j).2.2.1 (π / 2), s (φ j).2.2.2))
    fun j => ⟨⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩, hd _, mem_range_self _,
      hs _⟩
  refine ⟨Q, fun n => ?_⟩
  let F : Submodule ℝ (lp (fun _ : ℕ => ℝ) 1) := ⨅ j : {j // (φ j).1 ≠ n},
    LinearMap.ker (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 j.1).toLinearMap
  have hF (ε : lp (fun _ : ℕ => ℝ) 1) : ε ∈ F ↔ ∀ j, ε j ≠ 0 → (φ j).1 = n := by
    simp only [F, Submodule.mem_iInf, Subtype.forall, not_imp_comm (a := (ε _ = 0))]
    rfl
  have hQF (j : ℕ) (m : Fin 3) (k : ℕ) : ∃ ε : F, IsGradientOf e (fun x => H ((1 / 2) ^ n) x *
      H ((1 / 2) ^ n) x * (P.wave he u V (d j) x * ![1, M x * M x, N (s k) x] m))
        ((Q.restrict F).map ε) := by
    obtain ⟨i, hi⟩ := hφ (n, j, m, k)
    refine ⟨⟨lp.single 1 i 1, (hF _).2 fun l hl => ?_⟩, ?_⟩
    · by_contra h
      exact hl (lp.single_apply_ne _ _ _ fun h' => h (by rw [h', hi]))
    · refine Eq.subst (motive := fun f => IsGradientOf e f (Q.map (lp.single 1 i 1)))
        (funext fun x => ?_) (hQ i)
      simp only [hi]
      fin_cases m <;> simp
  have hH' : IsCosineFamily e fun _ : ℝ × ℝ => H ((1 / 2) ^ n) := hH.comp_left contDiff_const
  have hQK (j : ℕ) {m : Fin 3} (hm : m ≠ 0) (k : ℕ) : ∃ ε : ↥(F ⊓ Q.reducibleKernel),
      IsGradientOf e (fun x => H ((1 / 2) ^ n) x * H ((1 / 2) ^ n) x *
        (P.wave he u V (d j) x * ![1, M x * M x, N (s k) x] m))
          ((Q.restrict (F ⊓ Q.reducibleKernel)).map ε) := by
    obtain ⟨ε, hε⟩ := hQF j m k
    refine ⟨⟨ε, ε.2, mem_reducibleKernel.2 fun a ha => ?_⟩, hε⟩
    have hx : IsSmoothField ((a, 0) : Field Y) := ⟨ha, contMDiff_const⟩
    have hM1 : M (a, 0) = 0 := (hM0 _ hx).2.2 rfl
    have hA := (hH'.mul he hH').mul he (hW.comp_left (contDiff_const (c := d j)))
    refine apply_eq_zero_of_mul he hA (B := fun x => ![1, M x * M x, N (s k) x] m)
      (Q.isTame _).smooth ?_ hx ?_ fun h hh => ?_
    · change IsGradientOf e _ ((Q.restrict F).map ε)
      simpa only [mul_assoc] using hε
    · fin_cases m
      exacts [(hm rfl).elim, by simp [hM1], hN0 _ a]
    · fin_cases m
      · exact (hm rfl).elim
      · have h1 := ((hM.contDiff he (s := fun _ => 0) contDiff_const
          (isSmoothFamily_add_smul hx hh)).differentiable (by simp) 0).hasDerivAt
        exact (h1.mul h1).congr_deriv (by simp [hM1])
      · exact (hQ' k _ h hx hh).congr_deriv (by simp [hQ'0 _ a ha, fieldInner])
  choose ε hε using fun j => hQF j 0 0
  simp only [Matrix.cons_val_zero, mul_one] at hε
  have hsep' {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q₀ : TameFamily he u E} :=
    separatesReducible (Q := Q₀) hu hu0 (hC n) hH' (hHC n) (fun k => Q'.isTame _) hQ'
      (fun _ => hN0 _) (fun _ => hQ'0 _) hsep P V hdK (fun j => (Q.restrict F).isTame (ε j)) hε
  refine ⟨F, ?_, fun x hx ε m hm hs hhs => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [F, Submodule.coe_iInf]
    exact isClosed_iInter fun j => (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 j.1).isClosed_ker
  · exact hQ0 ε ((1 / 2) ^ n, 0) x (fun j hj => by rw [(hF _).1 ε.2 j hj]) (hC n x hx).1
      ((hHC n x (hC n x hx).1).2 hx) m hm hs hhs
  · exact separatesIrreducibly hu hu0 (hC n) hH' (hHC n) hM (fun x hx => (hM0 x hx).2) P V hdK
      fun j => by simpa only [Matrix.cons_val, mul_comm (P.wave he u V (d j) _)] using hQF j 1 0
  · exact (hsep' fun j k => by simpa only [Matrix.cons_val, mul_assoc] using hQF j 2 k).mono
      fun z w h => ⟨h.1, h.2 fun j => ⟨_, rfl⟩⟩
  · exact separatesIrreducibly hu hu0 (hC n) hH' (hHC n) hM (fun x hx => (hM0 x hx).2) P V hdK
      fun j => by
        simpa only [Matrix.cons_val, mul_comm (P.wave he u V (d j) _)] using hQK j one_ne_zero 0
  · have h2 : (2 : Fin 3) ≠ 0 := by decide
    exact (hsep' fun j k => by simpa only [Matrix.cons_val, mul_assoc] using hQK j h2 k).mono
      fun z w h => h.1

end MonopoleFloer
