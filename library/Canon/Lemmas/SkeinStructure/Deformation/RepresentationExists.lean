/-
The representation on symmetric functions from the representations in finite rank.
-/
import Canon.Lemmas.SkeinStructure.Deformation.RankLimit
import Canon.Lemmas.SkeinStructure.Deformation.VerticalScalar
import Canon.Lemmas.SkeinStructure.EllipticHall.Generation
import Canon.Lemmas.SkeinStructure.Interface.HallRepresentation

/-!
# Existence of the Macdonald representation

Let `Φ_n` act on spaces of Laurent polynomials in `n + 1` variables by the normalised ray
elements, and let the projections `ι_n` of the symmetric functions carry the Macdonald functions
to joint eigenvectors of the power sums of the `Y`.  Then `u_(1,0)` and the vertical generators
have limits at `t^N = 1`, and these are the representation of the half `E^≥`.

## Main results

* `SkeinStructure.Deformation.HasRankLimit.of_span`: limits may be checked on a spanning set.
* `SkeinStructure.Deformation.exists_isMacdonaldRepresentation_of_rankFamily`: the existence.
-/

noncomputable section

namespace SkeinStructure.Deformation

open DAHA.TypeA EllipticHall EllipticHall.HallAlgebra SymmetricFunction

section Span

variable {K A M : Type*} [Field K] [Ring A] [Algebra K A] [AddCommGroup M] [Module K M]
  {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
  {Φ : ∀ n, A →ₐ[K] Module.End K (V n)} {ι : ∀ n, M →ₗ[K] V n} {U : ℕ → Kˣ}
  {a : A} {T : Module.End K M}

/-- Limits may be checked on a spanning set. -/
theorem HasRankLimit.of_span {s : Set M} (hs : Submodule.span K s = ⊤)
    (h : ∀ f ∈ s, ∃ p : ℤ →₀ M,
      (∀ n, Φ n a (ι n f) = p.sum fun j m => ((U n ^ j : Kˣ) : K) • ι n m) ∧
        p.sum (fun _ m => m) = T f) : HasRankLimit Φ ι U a T := by
  intro f
  induction (hs ▸ Submodule.mem_top : f ∈ Submodule.span K s) using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact ⟨0, fun n => by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp, hp'⟩ := hx
    obtain ⟨p', hq, hq'⟩ := hy
    refine ⟨p + p', fun n => ?_, ?_⟩
    · rw [map_add, map_add, hp n, hq n,
        Finsupp.sum_add_index' (by simp) (by simp [smul_add])]
    · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hp', hq', map_add]
  | smul c x _ hx =>
    obtain ⟨p, hp, hp'⟩ := hx
    refine ⟨c • p, fun n => ?_, ?_⟩
    · rw [map_smul, map_smul, hp n, Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]
      refine Finsupp.sum_congr fun j _ => ?_
      rw [map_smul, smul_comm]
    · rw [map_smul, ← hp', Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.smul_sum]

end Span

variable {K : Type*} [Field K] [CharZero K]

/-- **Existence of the Macdonald representation** from the representations in finite rank. -/
theorem exists_isMacdonaldRepresentation_of_rankFamily (r v : Kˣ)
    (hrv : AlgebraicIndependent ℚ ![(r : K) ^ 2, (v : K) ^ 2])
    (hα : ∀ i, 0 < i → alpha ((r : K) ^ 2) ((v : K) ^ 2) i ≠ 0)
    (P : Module.Basis YoungDiagram K (MvPolynomial ℕ K))
    (hP : ∀ μ Q, IsMacdonaldFunction ((r : K) ^ 2) ((v : K) ^ 2) μ Q → Q = P μ)
    (ι : ∀ n, MvPolynomial ℕ K →ₐ[K] Laurent K n)
    (hpow : ∀ n, ι n (powerSum K 1) = powerSumVars K n 1)
    (hmono : ∀ n n', n ≤ n' → ∀ f, ι n' f = 0 → ι n f = 0)
    (hinj : ∀ f, (∀ n, ι n f = 0) → f = 0)
    (hzero : ∀ n (μ : YoungDiagram), n + 1 < μ.colLen 0 → ι n (P μ) = 0)
    (heig : ∀ n (μ : YoungDiagram), μ.colLen 0 ≤ n + 1 → ∀ k : ℤ, k ≠ 0 →
      scaledRep n (r ^ 2) 1 v (yLaurent (powerSumVars K n k)) (ι n (P μ)) =
        spectralEval (r ^ 2) v μ.rowLen (powerSumVars K n k) • ι n (P μ))
    (W : ∀ n, Submodule K (Laurent K n)) (hW : ∀ n f, ι n f ∈ W n)
    (Φ : ∀ n, HallAlgebra ((r : K) ^ 2) ((v : K) ^ 2) →ₐ[K] Module.End K (W n))
    (hΦ : ∀ n (x : Index) (f : W n), (Φ n (u _ _ x) f : Laurent K n) =
      (((r ^ (x : ℤ × ℤ).1 * (r * v ^ n) ^ (x : ℤ × ℤ).2 : Kˣ) : K) /
          (((r ^ (-(deg (x : ℤ × ℤ) : ℤ)) : Kˣ) : K) - ((r ^ (deg (x : ℤ × ℤ) : ℤ) : Kˣ) : K))) •
        scaledRep n (r ^ 2) 1 v (rayElement n r v x) (f : Laurent K n)) :
    ∃ ρ, IsMacdonaldRepresentation ((r : K) ^ 2) ((v : K) ^ 2) ρ := by
  classical
  have hr : ∀ k : ℤ, k ≠ 0 → (r ^ 2) ^ k ≠ 1 := fun k hk e => hk
    (FurtherTheory.eq_zero_of_zpow_mul_zpow_eq_one hrv (a := k) (b := 0)
      (by simpa using congrArg Units.val e)).1
  have hv : ∀ k : ℤ, k ≠ 0 → (v ^ 2) ^ k ≠ 1 := fun k hk e => hk
    (FurtherTheory.eq_zero_of_zpow_mul_zpow_eq_one hrv (a := 0) (b := k)
      (by simpa using congrArg Units.val e)).2
  let G := {x : Index // (x : ℤ × ℤ).1 = 0 ∨ (x : ℤ × ℤ) = (1, 0)}
  let op : G → Module.End K (MvPolynomial ℕ K) := fun x =>
    if (x.1 : ℤ × ℤ).1 = 0 then
      P.constr K fun μ =>
        verticalEigenvalue ((r : K) ^ 2) ((v : K) ^ 2) μ (x.1 : ℤ × ℤ).2 • P μ
    else (((r : K) ^ 2)⁻¹ - 1)⁻¹ • LinearMap.mulLeft K (powerSum K 1)
  let U : ℕ → Kˣ := fun n => (v ^ 2) ^ ((n : ℤ) + 1)
  let ι' : ∀ n, MvPolynomial ℕ K →ₗ[K] W n := fun n => (ι n).toLinearMap.codRestrict (W n) (hW n)
  have hop : ∀ x : G, HasRankLimit Φ ι' U (u ((r : K) ^ 2) ((v : K) ^ 2) x.1) (op x) := by
    rintro ⟨⟨⟨a, k⟩, hx⟩, h⟩
    rcases h with h | h
    · obtain rfl : a = 0 := h
      have hk : k ≠ 0 := fun e => hx (by rw [e]; rfl)
      refine HasRankLimit.of_span P.span_eq ?_
      rintro _ ⟨μ, rfl⟩
      set κ : K := (k.sign : K) / ((((r ^ 2) ^ (-k) : Kˣ) : K) - 1) /
        (1 - (((v ^ 2) ^ k : Kˣ) : K)) with hκ
      refine ⟨Finsupp.single 0 ((verticalEigenvalue ((r : K) ^ 2) ((v : K) ^ 2) μ k + κ) • P μ) +
        Finsupp.single k (-κ • P μ), fun n => ?_, ?_⟩
      · refine Subtype.ext ?_
        refine (hΦ n _ _).trans ?_
        rw [Finsupp.sum_add_index' (by simp) (by simp [smul_add]),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), map_smul,
          map_smul, smul_smul, smul_smul, ← add_smul, Submodule.coe_smul]
        show _ • scaledRep n (r ^ 2) 1 v (rayElement n r v (0, k)) (ι n (P μ)) = _ • ι n (P μ)
        rcases le_or_gt (μ.colLen 0) (n + 1) with hn | hn
        · rw [rayElement_vertical hk, heig n μ hn k hk, smul_smul]
          congr 1
          have hd : deg ((0 : ℤ), k) = k.natAbs := by simp [deg]
          have hU : (U n ^ k : Kˣ) = (v ^ 2) ^ ((n + 1 : ℤ) * k) := (zpow_mul _ _ _).symm
          simp only [hd, zpow_zero, one_mul, Units.val_one, hU]
          rw [mul_zpow r, ← zpow_natCast v, ← zpow_mul v,
            smul_spectralEval_powerSumVars r v hn (hr k hk) (hv k hk), hκ]
          ring
        · rw [hzero n μ hn, map_zero, smul_zero, smul_zero]
      · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, ← add_smul,
          add_neg_cancel_right]
        simp [op, Module.Basis.constr_basis]
    · obtain ⟨rfl, rfl⟩ : a = 1 ∧ k = 0 := by simpa using h
      intro f
      refine ⟨Finsupp.single 0 ((((r : K) ^ 2)⁻¹ - 1)⁻¹ • (powerSum K 1 * f)),
        fun n => Subtype.ext ?_, ?_⟩
      · refine (hΦ n _ _).trans ?_
        rw [Finsupp.sum_single_index (by simp), zpow_zero, zpow_zero, Units.val_one, one_smul]
        show _ • scaledRep n (r ^ 2) 1 v (rayElement n r v (1, 0)) (ι n f) =
          ι n ((((r : K) ^ 2)⁻¹ - 1)⁻¹ • (powerSum K 1 * f))
        rw [rayElement_horizontal one_ne_zero, polynomialRep_ofLaurent, map_smul, map_mul, hpow]
        congr 1
        have h1 : (r : K) * r ≠ 1 := fun e => hr 1 one_ne_zero (by
          rw [zpow_one, sq]; exact Units.ext e)
        have hd : deg ((1 : ℤ), (0 : ℤ)) = 1 := rfl
        have hr0 := Units.ne_zero r
        simp only [hd, mul_one, Nat.cast_one, zpow_one, zpow_neg_one, Units.val_inv_eq_inv_val]
        field_simp
      · simp [op, Finsupp.sum_single_index]
  have hU : Function.Injective U := fun a b e => by
    by_contra hne
    refine hv ((a : ℤ) + 1 - ((b : ℤ) + 1)) (by omega) ?_
    rw [zpow_sub]
    exact mul_inv_eq_one.2 e
  obtain ⟨ρ, hρ⟩ :=
    exists_algHom_adjoin_of_rankLimit (fun x : G => u ((r : K) ^ 2) ((v : K) ^ 2) x.1) op hop
    (fun n n' hn f hf => Subtype.ext (hmono n n' hn f (congrArg Subtype.val hf)))
    (fun f hf => hinj f fun n => congrArg Subtype.val (hf n)) hU
  have hrange : nonnegative ((r : K) ^ 2) ((v : K) ^ 2) ≤
      Algebra.adjoin K (Set.range fun x : G => u ((r : K) ^ 2) ((v : K) ^ 2) x.1) :=
    (adjoin_vertical_horizontal ((r : K) ^ 2) ((v : K) ^ 2) hα).ge.trans
      (Algebra.adjoin_mono (Set.image_subset_iff.2 fun x hx => ⟨⟨x, hx⟩, rfl⟩))
  refine ⟨ρ.comp (Subalgebra.inclusion hrange),
    isMacdonaldRepresentation_of hrv (fun x hx h f => ?_) fun k x hx h μ Q hQ => ?_⟩
  · have hρx : ρ.comp (Subalgebra.inclusion hrange)
        (nonnegativeU ((r : K) ^ 2) ((v : K) ^ 2) x hx) = op ⟨x, .inr h⟩ := by
      rw [AlgHom.comp_apply, ← hρ ⟨x, .inr h⟩]
      refine congrArg ρ (Subtype.ext ?_)
      rw [Subalgebra.coe_inclusion, coe_nonnegativeU (not_root_of_alpha_ne_zero _ _ hα)]
    have hq1 : ((r : K) ^ 2)⁻¹ - 1 ≠ 0 := fun e => hr 1 one_ne_zero (Units.ext (by
      rw [zpow_one, Units.val_pow_eq_pow_val, Units.val_one]
      exact inv_eq_one.1 (sub_eq_zero.1 e)))
    rw [hρx]
    simp only [op, show ¬(x : ℤ × ℤ).1 = 0 by simp [h], if_false]
    rw [LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hq1, one_smul]
    rfl
  · have hx0 : (x : ℤ × ℤ).1 = 0 := by rw [h]
    have hρx : ρ.comp (Subalgebra.inclusion hrange)
        (nonnegativeU ((r : K) ^ 2) ((v : K) ^ 2) x hx) = op ⟨x, .inl hx0⟩ := by
      rw [AlgHom.comp_apply, ← hρ ⟨x, .inl hx0⟩]
      refine congrArg ρ (Subtype.ext ?_)
      rw [Subalgebra.coe_inclusion, coe_nonnegativeU (not_root_of_alpha_ne_zero _ _ hα)]
    rw [hρx, hP μ Q hQ]
    simp [op, h, Module.Basis.constr_basis]

end SkeinStructure.Deformation

end
