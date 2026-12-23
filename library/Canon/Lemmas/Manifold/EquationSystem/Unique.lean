/-
Two equations of one submanifold of codimension two differ by an isotopy.
-/
import Canon.Lemmas.Manifold.EquationIsotopy
import Canon.Lemmas.Manifold.EquationPull
import Canon.Lemmas.Manifold.EquationSystem.Exists
import Canon.Lemmas.Manifold.EquationSystem.Pull

/-!
# Two equations of one submanifold

A submanifold of codimension two may have several equations.  An isotopy near a compact part of the
submanifold, which keeps its points, carries one of them to another, up to factors and conjugation,
if they agree on the other part.  The same holds for systems of local equations, if the compact part
has an equation.

## Main results

* `Manifold.IsEquationSystem.exists_isotopy_of_cutoff`: the isotopy of a cut-off function
* `Manifold.IsEquationSystem.exists_isotopy_of_isEquationSystem`
* `Manifold.IsEquation.exists_isotopy`
-/

open Set
open scoped ContDiff ComplexConjugate Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S O : Set M} {f g : M → ℂ}
  [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **The isotopy of a cut-off function.**  Two systems of local equations are given of one
submanifold, whose part in `O` has an equation and lies in the closed set `L`.  The isotopy keeps
the points off the compact set `K`, and carries one system to the other, up to factors and
conjugation, where the cut-off function `χ` is one, and off `K` where they agree. -/
theorem IsEquationSystem.exists_isotopy_of_cutoff
    (hg : IsEquationSystem I S (fun _ : Unit => O) fun _ => g) (hS : IsClosed S) {K L : Set M}
    (hL : IsClosed L) (hSL : S ∩ O ⊆ L) (hLO : L ⊆ O) (hK : IsCompact K) {χ : M → ℝ}
    (hχs : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ x ∉ K, χ x = 0)
    {ι κ : Type*} {U : ι → Set M} {V : κ → Set M} {e : ι → M → ℂ} {f : κ → M → ℂ}
    (he : IsEquationSystem I S U e) (hf : IsEquationSystem I S V f) (hU : S ⊆ ⋃ i, U i)
    (hV : S ⊆ ⋃ j, V j) :
    ∃ ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, IsCompactlySupportedIsotopy I ψ ∧
      (∀ t, ∀ x, x ∉ K ∨ x ∈ S → ψ t x = x) ∧ ∀ i j x, x ∈ U i → ψ 1 x ∈ V j →
        (x ∈ S → x ∈ O ∧ χ =ᶠ[𝓝 x] 1 ∨ x ∉ K ∧ IsConformalAt I (f j) (e i) x) →
          IsConformalAt I (f j ∘ ψ 1) (e i) x := by
  obtain ⟨O₁, a₁, b₁, hO₁, hLO₁, hOO₁, ha₁, hb₁, hab₁, hc₁⟩ :=
    hg.exists_mul_add_mul_conj hS hL hLO isClosed_univ he (by rwa [inter_univ])
  obtain ⟨O₂, a₂, b₂, hO₂, hLO₂, hOO₂, ha₂, hb₂, hab₂, hc₂⟩ :=
    hg.exists_mul_add_mul_conj hS hL hLO isClosed_univ hf (by rwa [inter_univ])
  -- the equation near the compact part
  have hg' : IsEquationSystem I (S ∩ O) (fun _ : Unit => O₁ ∩ O₂) fun _ => g :=
    { isOpen := fun _ => hO₁.inter hO₂
      contMDiffOn := fun _ => (hg.contMDiffOn ()).mono fun x hx => hOO₁ hx.1
      eq_zero_iff := fun {_ x} hx => (hg.eq_zero_iff (i := ()) (hOO₁ hx.1)).trans
        (and_iff_left (hOO₁ hx.1)).symm
      surjective := fun {_ x} hx hS => hg.surjective (i := ()) (hOO₁ hx.1) hS.1
      isConformalAt := fun _ _ => .refl g _ }
  -- the path of equations
  let c : ℝ × M → ℝ := fun p => Real.smoothTransition p.1 * χ p.2
  have hcs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ c :=
    (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul (hχs.comp contMDiff_snd)
  have hc01 : ∀ p, 0 ≤ c p ∧ c p ≤ 1 := fun p =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (hχ _).1,
      mul_le_one₀ (Real.smoothTransition.le_one _) (hχ _).1 (hχ _).2⟩
  let A : ℝ × M → ℂ := fun p => (1 - c p) • a₁ p.2 + c p • a₂ p.2
  let B : ℝ × M → ℂ := fun p => (1 - c p) • b₁ p.2 + c p • b₂ p.2
  have hA : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ A :=
    ((contMDiff_const.sub hcs).smul (ha₁.comp contMDiff_snd)).add
      (hcs.smul (ha₂.comp contMDiff_snd))
  have hB : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ B :=
    ((contMDiff_const.sub hcs).smul (hb₁.comp contMDiff_snd)).add
      (hcs.smul (hb₂.comp contMDiff_snd))
  have hAB : ∀ p : ℝ × M, p.2 ∈ O₁ ∩ O₂ → ‖B p‖ < ‖A p‖ := fun p hp => by
    obtain ⟨h0, h1⟩ := hc01 p
    have h2 : (A p).re = (1 - c p) * (a₁ p.2).re + c p * (a₂ p.2).re := by simp [A]
    have h3 : ‖B p‖ ≤ (1 - c p) * ‖b₁ p.2‖ + c p * ‖b₂ p.2‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (sub_nonneg.2 h1)]
    refine (h3.trans_lt ?_).trans_le (h2.symm.trans_le (Complex.re_le_norm _))
    rcases h0.eq_or_lt with h4 | h4
    · rw [← h4]
      linarith [hab₁ p.2 hp.1]
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hab₁ p.2 hp.1).le
        (sub_nonneg.2 h1)) (mul_lt_mul_of_pos_left (hab₂ p.2 hp.2) h4)
  have hslice : ∀ t : ℝ, ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ fun y : M => (t, y) := fun t =>
    contMDiff_const.prodMk contMDiff_id
  have hpath := (hg'.comp_of_surjective (φ := (Prod.snd : ℝ × M → M)) contMDiff_snd fun p v =>
    ⟨(0, v), by rw [mfderiv_snd]; rfl⟩).mul_add_mul_conj hA hB fun p hp => hAB p hp
  have hSO' : ∀ {x}, x ∈ S → x ∈ O → x ∈ O₁ ∩ O₂ := fun {x} hx hx' =>
    ⟨hLO₁ (hSL ⟨hx, hx'⟩), hLO₂ (hSL ⟨hx, hx'⟩)⟩
  have hSO : IsClosed (S ∩ O) := by
    rw [(subset_inter inter_subset_left hSL).antisymm (inter_subset_inter_right S hLO)]
    exact hS.inter hL
  obtain ⟨ψ, hψ, hψS, -, hψc⟩ := hpath.exists_isotopy (S := S) (hSO.preimage continuous_snd)
    (fun _ p hp hpS => (hg'.mul_add_mul_conj (hA.comp (hslice p.1)) (hB.comp (hslice p.1))
      fun y hy => hAB (p.1, y) hy).surjective (i := ()) hp hpS) hK fun p hp => by
      refine ⟨(), hSO' hp.1 hp.2, ?_⟩
      filter_upwards [((hO₁.inter hO₂).preimage continuous_snd).mem_nhds (hSO' hp.1 hp.2)] with
        q hqO hq
      refine (hasDerivAt_const q.1 (A (0, q.2) * g q.2 + B (0, q.2) * conj (g q.2)))
        |>.congr_of_eventuallyEq (.of_forall fun t => ?_)
      rcases hq with hq | hq
      · simp [A, B, c, hχ0 q.2 hq]
      · simp [(hg'.eq_zero_iff (i := ()) hqO).2 ⟨hq, hOO₁ hqO.1⟩]
  refine ⟨ψ, hψ, hψS, fun i j x hi hj hx' => ?_⟩
  have hfj : ∀ᶠ y in nhds (ψ 1 x), ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (f j) y := by
    filter_upwards [(hf.isOpen j).mem_nhds hj] with y hy
      using (hf.contMDiffOn j).contMDiffAt ((hf.isOpen j).mem_nhds hy)
  by_cases hxS : x ∈ S
  · have hx : ψ 1 x = x := hψS 1 x (.inr hxS)
    rw [hx] at hj
    rcases hx' hxS with ⟨hxO, hχ1⟩ | ⟨hxK, hfe⟩
    · have hxO' := hSO' hxS hxO
      have h1 := hψc 1 () () x (hx.symm ▸ hxO') hxO'
      have h2 := (hc₂ j x ⟨⟨hxO'.2, hj⟩, trivial⟩).symm
      rw [← hx] at h2
      refine ((h2.comp (ψ 1).contMDiff).trans (h1.congr ?_ .rfl)).trans
        ((hc₁ i x ⟨⟨hxO'.1, hi⟩, trivial⟩).congr (.of_forall fun y => by simp [A, B, c]) .rfl)
      have h3 := (ψ 1).contMDiff.continuous.tendsto x
      rw [hx] at h3
      filter_upwards [h3.eventually hχ1] with y hy
      simp [A, B, c, hy]
    · refine hfe.congr ?_ .rfl
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact congrArg (f j) (hψS 1 y (.inl hy))
  · refine .of_ne_zero ?_ ?_ (fun h => hxS ?_) (mt (he.eq_zero_iff hi).1 hxS)
    · filter_upwards [(ψ 1).contMDiff.continuous.continuousAt.eventually hfj] with y hy
        using hy.comp y (ψ 1).contMDiff.contMDiffAt
    · filter_upwards [(he.isOpen i).mem_nhds hi] with y hy
        using (he.contMDiffOn i).contMDiffAt ((he.isOpen i).mem_nhds hy)
    · have h1 := (hf.eq_zero_iff hj).1 h
      exact (ψ 1).injective (hψS 1 _ (.inr h1)) ▸ h1

/-- **Two systems of local equations** of one submanifold which agree off `O`, up to factors and
conjugation, differ by an isotopy in `O`, if the part of the submanifold in `O` is compact and has
an equation. -/
theorem IsEquationSystem.exists_isotopy_of_isEquationSystem
    (hg : IsEquationSystem I S (fun _ : Unit => O) fun _ => g) (hS : IsClosed S)
    (hSO : IsCompact (S ∩ O)) {ι κ : Type*} {U : ι → Set M} {V : κ → Set M} {e : ι → M → ℂ}
    {f : κ → M → ℂ} (he : IsEquationSystem I S U e) (hf : IsEquationSystem I S V f)
    (hU : S ⊆ ⋃ i, U i) (hV : S ⊆ ⋃ j, V j)
    (hef : ∀ i j, ∀ x ∈ S \ O, x ∈ U i → x ∈ V j → IsConformalAt I (f j) (e i) x) :
    ∃ ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, IsCompactlySupportedIsotopy I ψ ∧
      (∀ t, ∀ x, x ∉ O ∨ x ∈ S → ψ t x = x) ∧ ∀ i j x, x ∈ U i → ψ 1 x ∈ V j →
        IsConformalAt I (f j ∘ ψ 1) (e i) x := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K, hK, hSK, hKO⟩ := exists_compact_between hSO (hg.isOpen ()) inter_subset_right
  obtain ⟨χ, hχ1, hχ0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) I
    hSO.isClosed hSK
  obtain ⟨ψ, hψ, hψS, h⟩ := hg.exists_isotopy_of_cutoff hS hK.isClosed (hSK.trans interior_subset)
    hKO hK χ.contMDiff hχ hχ0 he hf hU hV
  refine ⟨ψ, hψ, fun t x hx => hψS t x (hx.imp_left fun h h' => h (hKO h')),
    fun i j x hi hj => h i j x hi hj fun hx => ?_⟩
  by_cases hxO : x ∈ O
  · exact .inl ⟨hxO, hχ1.filter_mono (nhds_le_nhdsSet (mem_inter hx hxO))⟩
  · refine .inr ⟨fun h => hxO (hKO h), hef i j x ⟨hx, hxO⟩ hi ?_⟩
    rwa [hψS 1 x (.inr hx)] at hj

/-- **Two equations of one submanifold** which agree off `O`, up to factors and conjugation, differ
by an isotopy in `O`, if the part of the submanifold in `O` is compact. -/
theorem IsEquation.exists_isotopy (hf : IsEquation I S f) (hg : IsEquation I S g)
    (hO : IsOpen O) (hS : IsCompact (S ∩ O)) (hfg : ∀ x ∈ S \ O, IsConformalAt I f g x) :
    ∃ ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, IsCompactlySupportedIsotopy I ψ ∧
      (∀ t, ∀ x, x ∉ O ∨ x ∈ S → ψ t x = x) ∧ ∀ x, IsConformalAt I (f ∘ ψ 1) g x := by
  obtain ⟨ψ, h1, h2, h3⟩ := (hg.isEquationSystem fun _ => hO).exists_isotopy_of_isEquationSystem
    hg.isClosed hS (hg.isEquationSystem (ι := Unit) fun _ => isOpen_univ)
    (hf.isEquationSystem (ι := Unit) fun _ => isOpen_univ) (fun _ _ => mem_iUnion.2 ⟨(), trivial⟩)
    (fun _ _ => mem_iUnion.2 ⟨(), trivial⟩) fun _ _ x hx _ _ => hfg x hx
  exact ⟨ψ, h1, h2, fun x => h3 () () x trivial trivial⟩

end Manifold
