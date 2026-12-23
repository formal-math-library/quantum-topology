/-
The stated skein algebra of the bigon filtered by the number of parallel arcs.
-/
import Canon.Lemmas.Skein.BigonBasis
import Canon.Lemmas.Skein.BigonCoproductTheorem
import Canon.Lemmas.Skein.BigonCounitExists
import Canon.Lemmas.Skein.BigonIso
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Skein.BigonSpanTop
import Canon.Lemmas.Skein.EndCount
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The stated skein algebra of the bigon filtered by the number of parallel arcs

The classes of at most `n` parallel arcs span a submodule `Skein.Bigon.arcsSpan R r n`.  These
submodules multiply with the numbers adding.  A stated tangle with at most `n` ends over the
right edge lies in the `n`-th one; in particular one that stands vertically over a subset of the
bigon with at most `n` points on that edge.  Over a
nontrivial ring the class of `n + 1` parallel arcs with all states `+` is not in the `n`-th one.

## Main statements

* `Skein.Bigon.arcsSpan_mul_le`: the submodules form a filtration compatible with the product.
* `Skein.Bigon.mk_mem_arcsSpan_of_encard_le`: the tangles standing vertically over their shadow.
* `Skein.Bigon.arcs_one_notMem_arcsSpan`: the inclusions are strict.
-/

open scoped Manifold ContDiff TensorProduct LaurentPolynomial
open Set

noncomputable section

namespace Skein.Bigon

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The span of the classes of at most `n` parallel arcs. -/
def arcsSpan (n : ℕ) : Submodule R (StatedSkein orientation R r) :=
  Submodule.span R {x | ∃ (k : ℕ) (η μ : Fin k → ℤˣ), k ≤ n ∧ x = arcs R r η μ}

/-- A product of parallel arcs is the class of parallel arcs, as many as the two factors have. -/
theorem exists_arcs_mul_arcs {k : ℕ} (η μ : Fin k → ℤˣ) :
    ∀ {l : ℕ} (η' μ' : Fin l → ℤˣ), ∃ (N : ℕ) (η'' μ'' : Fin N → ℤˣ),
      N = k + l ∧ arcs R r η μ * arcs R r η' μ' = arcs R r η'' μ'' := by
  induction k with
  | zero =>
    intro l η' μ'
    refine ⟨l, η', μ', (zero_add l).symm, ?_⟩
    rw [arcs, arcs_zero, ← StatedSkein.one_def, one_mul]
  | succ k ih =>
    intro l η' μ'
    obtain ⟨N, η'', μ'', hN, h⟩ := ih (fun j => η j.castSucc) (fun j => μ j.castSucc) η' μ'
    refine ⟨N + 1, Fin.snoc η'' (η (Fin.last k)), Fin.snoc μ'' (μ (Fin.last k)), by omega, ?_⟩
    simp only [arcs] at h ⊢
    rw [mk_arcs_one_succ R r η μ, mul_assoc, h,
      mk_arcs_one_succ R r (Fin.snoc η'' (η (Fin.last k)))]
    simp only [Fin.snoc_last, Fin.snoc_castSucc]

/-- The spans of at most `k` and of at most `m` parallel arcs multiply into that of at most
`k + m`. -/
theorem arcsSpan_mul_le (k m : ℕ) :
    arcsSpan R r k * arcsSpan R r m ≤ arcsSpan R r (k + m) := by
  rw [arcsSpan, arcsSpan, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨i, η, μ, hi, rfl⟩, _, ⟨i', η', μ', hi', rfl⟩, rfl⟩
  obtain ⟨N, η'', μ'', hN, h⟩ := exists_arcs_mul_arcs R r η μ η' μ'
  exact Submodule.subset_span ⟨N, η'', μ'', by omega, h⟩

/-- The class of a stated tangle with at most `n` ends over the right edge is a combination of
classes of at most `n` parallel arcs. -/
theorem mk_mem_arcsSpan_of_endCount_le
    (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) {N : ℕ}
    (hT : T.endCount {z | (z.1 : ℝ) = 1} ≤ N) :
    StatedSkein.mk orientation R r T ∈ arcsSpan R r N := by
  classical
  obtain ⟨T₁, δ, nL, nR, n, m, c, a, σ, hiso, h, hT₁, hcol⟩ := exists_isCollaredParam T
  have hB : T₁.1.1 = bandSystemSet c a := congrArg Prod.fst hT₁
  have hedge : ∀ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ),
      x ∈ {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1} →
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x ⊆
        {z | (z.1 : ℝ) = 1} := fun x hx hx1 => by
    rw [connectedComponentIn_boundary_strip hx]
    exact fun z hz => (show (z.1 : ℝ) = x.1 from hz).trans hx1
  have hnR : nR ≤ N := by
    refine le_trans ?_ ((hiso.endCount_eq hedge).symm.trans_le hT)
    rw [T₁.endCount_eq h hB, paramEndCount, Finset.sum_boole, Nat.cast_id]
    let P : Fin nR → (Icc (0 : ℝ) 1 × ℝ) × ℝ := fun k =>
      ((⟨1, right_mem_Icc.2 zero_le_one⟩, ((k : ℕ) : ℝ)), ((k : ℕ) : ℝ))
    have hP : ∀ k, ∃ e, P k ∈ endSegment a e := fun k =>
      h.exists_mem_endSegment (hB ▸ (hcol.mem_right_iff hB _ rfl).2 ⟨k, k.2, rfl, by simp [P]⟩)
        ((mem_boundary_thickStrip_iff _).2 (Or.inr rfl))
    choose e he using hP
    have hfst : ∀ k, (a (e k).1 (endParam (e k).2, 0)).1 = (P k).1 := fun k =>
      (h.fst_eq_of_mem_endSegment (he k)).symm
    calc nR = (Finset.univ : Finset (Fin nR)).card := (Finset.card_fin nR).symm
      _ ≤ _ := Finset.card_le_card_of_injOn e
          (fun k _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hfst]; rfl⟩)
          (fun k _ k' _ hkk => by
            have h2 := hfst k'
            rw [← hkk, hfst k] at h2
            exact Fin.ext (Nat.cast_injective (R := ℝ) (congrArg Prod.snd h2)))
  obtain ⟨ε, hε⟩ := exists_counit R r
  obtain ⟨Δ, hΔ⟩ := exists_isCoproduct R r
  choose Tl hTl using hcol.exists_isStdRelabel_left h hT₁
  choose Tr hTr using hcol.exists_isStdRelabel_right h hT₁
  have hself : Tl (fun k : Fin nL => leftState T₁ k) = T₁ :=
    (hTl _).unique (hcol.isStdRelabel_left_self hB)
  obtain ⟨Λ, hΛ⟩ := exists_contractLeft ε
  have key := congrArg Λ ((hcol.coproduct_eq_sum_left h hT₁ R r Δ hΔ Tl hTl).symm.trans
    (hcol.coproduct_eq_sum_right h hT₁ R r Δ hΔ Tr hTr))
  simp only [map_sum, hΛ, hε] at key
  rw [Finset.sum_eq_single (fun k : Fin nL => leftState T₁ k)
    (fun ν _ hν => by rw [if_neg (Ne.symm hν), zero_smul])
    (fun hne => absurd (Finset.mem_univ _) hne), if_pos rfl, one_smul, hself] at key
  rw [StatedSkein.mk_eq_of_isotopic hiso, key]
  exact Submodule.sum_mem _ fun ν _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨nR, ν, _, hnR, rfl⟩)

/-- A stated tangle that stands vertically over a set of the bigon has at most as many ends over
the right edge as that set has points there. -/
theorem endCount_right_le (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
    (hv : ∀ z : Icc (0 : ℝ) 1 × ℝ, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected) :
    (T.endCount {z | (z.1 : ℝ) = 1} : ℕ∞) ≤
      {z ∈ Prod.fst '' T.1.1 | (z.1 : ℝ) = 1}.encard := by
  classical
  obtain ⟨n, m, c, a, σ, h, hB, -⟩ := T.2
  rw [T.endCount_eq h hB, paramEndCount, Finset.sum_boole, Nat.cast_id]
  set F := Finset.univ.filter fun e : Fin m × Bool =>
    (a e.1 (endParam e.2, 0)).1 ∈ {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1}
  set z : Fin m × Bool → Icc (0 : ℝ) 1 × ℝ := fun e => (a e.1 (endParam e.2, 0)).1 with hz
  have hmem : ∀ e : Fin m × Bool, a e.1 (endParam e.2, 0) ∈ T.1.1 := fun e => hB ▸ Or.inr
    (mem_iUnion.2 ⟨e.1, mem_image_of_mem _ (endParam_mem_bandRect e.2 ⟨by norm_num, by norm_num⟩)⟩)
  have hinj : InjOn z F := by
    intro e he e' _ hee
    by_contra hne
    let S : Fin m × Bool → Set ℝ := fun f => (fun t : ℝ => (z e, t)) ⁻¹' endSegment a f
    have hS : ∀ f, IsClosed (S f) := fun f =>
      (h.isClosed_endSegment f).preimage (continuous_const.prodMk continuous_id)
    have hdisj : ∀ f f', ∀ p, p ∈ endSegment a f → p ∈ endSegment a f' → f = f' := by
      rintro f f' _ ⟨s, hs, rfl⟩ ⟨s', hs', he⟩
      obtain ⟨h1, h2⟩ := h.1.2.2.2.1 _ _ _ (endParam_mem_bandRect f'.2 hs') _
        (endParam_mem_bandRect f.2 hs) he
      exact Prod.ext h1.symm (endParam_injective (congrArg Prod.fst h2).symm)
    have hpre : IsPreconnected {t : ℝ | (z e, t) ∈ T.1.1} := (hv (z e)).isPreconnected
    have hcover : {t : ℝ | (z e, t) ∈ T.1.1} ⊆ S e ∪ ⋃ f ∈ {f | f ≠ e}, S f := by
      intro t ht
      obtain ⟨f, hf⟩ := h.exists_mem_endSegment (p := (z e, t)) (hB ▸ ht)
        ((mem_boundary_thickStrip_iff _).2 (Or.inr (Finset.mem_filter.1 he).2))
      rcases eq_or_ne f e with rfl | hfe
      · exact Or.inl hf
      · exact Or.inr (mem_biUnion hfe hf)
    have hself : ∀ f, z f = z e → (z e, (a f.1 (endParam f.2, 0)).2) ∈ endSegment a f := by
      intro f hf
      rw [← hf]
      exact ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
    obtain ⟨t, -, ht, ht'⟩ := isPreconnected_closed_iff.1 hpre _ _ (hS e)
      ((toFinite _).isClosed_biUnion fun f _ => hS f) hcover
      ⟨(a e.1 (endParam e.2, 0)).2, hmem e, hself e rfl⟩
      ⟨(a e'.1 (endParam e'.2, 0)).2, by rw [mem_ofPred_eq, hee]; exact hmem e',
        mem_biUnion (Ne.symm hne) (hself e' hee.symm)⟩
    obtain ⟨f, hf, htf⟩ := mem_iUnion₂.1 ht'
    exact hf (hdisj f e _ htf ht)
  calc (F.card : ℕ∞) = (z '' (F : Set (Fin m × Bool))).encard := by rw [hinj.encard_image, encard_coe_eq_coe_finsetCard]
    _ ≤ _ := encard_le_encard (by
      rintro _ ⟨e, he, rfl⟩
      exact ⟨⟨_, hmem e, rfl⟩, (Finset.mem_filter.1 he).2⟩)

/-- **A tangle that stands vertically over a set with at most `n` points on the right edge** is a
combination of classes of at most `n` parallel arcs. -/
theorem mk_mem_arcsSpan_of_encard_le
    (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) {n : ℕ}
    (hv : ∀ z : Icc (0 : ℝ) 1 × ℝ, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected)
    (hn : {z ∈ Prod.fst '' T.1.1 | (z.1 : ℝ) = 1}.encard ≤ n) :
    StatedSkein.mk orientation R r T ∈ arcsSpan R r n :=
  mk_mem_arcsSpan_of_endCount_le R r T (by exact_mod_cast (endCount_right_le T hv).trans hn)

/-- **The inclusions are strict**: over a nontrivial ring the class of `n + 1` parallel arcs with
all states `+` is no combination of classes of at most `n` parallel arcs. -/
theorem arcs_one_notMem_arcsSpan [Nontrivial R] (n : ℕ) :
    arcs R r (fun _ : Fin (n + 1) => (1 : ℤˣ)) (fun _ => 1) ∉ arcsSpan R r n := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_oqSL2 R r
  simp only [arcs] at hφ
  let ψ : QuantumGroup.OqSL2 R (r ^ 4) →ₐ[R] R[T;T⁻¹] :=
    QuantumGroup.OqSL2.Presented.lift _ (QuantumGroup.OqSL2.Presented.lift_rel
      (LaurentPolynomial.T 1) 0 0 (LaurentPolynomial.T (-1)) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp only [← LaurentPolynomial.T_add, mul_zero, smul_zero, sub_zero]; simp)
      (by simp only [← LaurentPolynomial.T_add, mul_zero, smul_zero, sub_zero]; simp))
  have hψa : ψ QuantumGroup.OqSL2.a = LaurentPolynomial.T 1 :=
    QuantumGroup.OqSL2.Presented.lift_a _ _
  have hψd : ψ QuantumGroup.OqSL2.d = LaurentPolynomial.T (-1) :=
    QuantumGroup.OqSL2.Presented.lift_d _ _
  have hψb : ψ QuantumGroup.OqSL2.b = 0 := QuantumGroup.OqSL2.Presented.lift_b _ _
  have hψc : ψ QuantumGroup.OqSL2.c = 0 := QuantumGroup.OqSL2.Presented.lift_c _ _
  let θ : StatedSkein orientation R r →ₐ[R] R[T;T⁻¹] := ψ.comp φ.toAlgHom
  have hone : ∀ s t : ℤˣ, ∃ i : ℤ, i.natAbs ≤ 1 ∧ ∃ u : R,
      θ (StatedSkein.mk orientation R r (arcs.tangle 1 ![s] ![t])) =
        u • LaurentPolynomial.T i := by
    intro s t
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
    · exact ⟨1, le_rfl, 1, by simp [θ, hφ.1, hψa]⟩
    · exact ⟨0, by simp, 0, by simp [θ, hφ.2.1, hψb]⟩
    · exact ⟨0, by simp, 0, by simp [θ, hφ.2.2.1, hψc]⟩
    · exact ⟨-1, le_rfl, 1, by simp [θ, hφ.2.2.2, hψd]⟩
  have hdeg : ∀ (k : ℕ) (η μ : Fin k → ℤˣ), ∃ i : ℤ, i.natAbs ≤ k ∧ ∃ u : R,
      θ (arcs R r η μ) = u • LaurentPolynomial.T i := by
    intro k
    induction k with
    | zero =>
      intro η μ
      exact ⟨0, le_rfl, 1, by rw [arcs, arcs_zero, ← StatedSkein.one_def, map_one]; simp⟩
    | succ k ih =>
      intro η μ
      obtain ⟨i, hi, u, hu⟩ := hone (η (Fin.last k)) (μ (Fin.last k))
      obtain ⟨i', hi', u', hu'⟩ := ih (fun j => η j.castSucc) (fun j => μ j.castSucc)
      refine ⟨i + i', (Int.natAbs_add_le i i').trans (by omega), u * u', ?_⟩
      rw [arcs] at hu'
      rw [arcs, mk_arcs_one_succ, map_mul, hu, hu', smul_mul_smul_comm, LaurentPolynomial.T_add]
  have hpow : ∀ k : ℕ,
      θ (arcs R r (fun _ : Fin k => (1 : ℤˣ)) (fun _ => 1)) = LaurentPolynomial.T (k : ℤ) := by
    intro k
    induction k with
    | zero => rw [arcs, arcs_zero, ← StatedSkein.one_def, map_one]; simp
    | succ k ih =>
      rw [arcs] at ih
      rw [arcs, mk_arcs_one_succ, map_mul, ih]
      have h1 : θ (StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![1])) =
          LaurentPolynomial.T 1 := by simp [θ, hφ.1, hψa]
      rw [h1, ← LaurentPolynomial.T_add]
      congr 1
      omega
  intro hmem
  have h0 : ∀ x ∈ arcsSpan R r n, (θ x).coeff ((n : ℤ) + 1) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, η, μ, hk, rfl⟩ := hx
      obtain ⟨i, hi, u, hu⟩ := hdeg k η μ
      have hne : i ≠ (n : ℤ) + 1 := by omega
      simp [hu, hne]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul u x _ hx => simp [hx]
  simpa [hpow] using h0 _ hmem

end Skein.Bigon
