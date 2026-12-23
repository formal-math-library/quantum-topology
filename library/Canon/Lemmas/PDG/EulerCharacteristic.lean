import Canon.Lemmas.PDG.GradedDimension
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Euler characteristic of finite-dimensional `p`-complexes

Modulo `1 + T ^ δ + ⋯ + T ^ ((p - 1) δ)` the graded dimension only depends on a finite-dimensional
`p`-complex up to maps homotopic to the identity (`PComplex.dvd_gradedDim_sub`). It is additive on
short exact sequences and multiplicative on tensor products.
-/

open DirectSum Module LaurentPolynomial

namespace PComplex

variable {k M N : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- Rank and nullity for the restriction of a map to a subspace. -/
theorem finrank_map_add_inf_ker [FiniteDimensional k M] (L : M →ₗ[k] N) (S : Submodule k M) :
    finrank k (S.map L) + finrank k (S ⊓ LinearMap.ker L : Submodule k M) = finrank k S := by
  rw [← LinearMap.finrank_range_add_finrank_ker (L.domRestrict S), ← Submodule.map_comap_subtype,
    Submodule.finrank_map_subtype_eq, LinearMap.range_domRestrict, LinearMap.ker_domRestrict]

variable (𝒜 : ℤ → Submodule k M) [DirectSum.Decomposition 𝒜]

/-- Only finitely many pieces of a finite-dimensional graded space are nonzero. -/
theorem finite_support_finrank [FiniteDimensional k M] :
    (Function.support fun n => (finrank k (𝒜 n) : ℤ)).Finite := by
  refine (Submodule.finite_ne_bot_of_iSupIndep
    (DirectSum.Decomposition.isInternal 𝒜).submodule_iSupIndep).subset fun n hn h => hn ?_
  simp [h]

/-- The terms of a family of dimensions bounded by those of the pieces have finite support. -/
theorem finite_support_smul_T [FiniteDimensional k M] {f : ℤ → ℤ}
    (hf : ∀ n, finrank k (𝒜 n) = 0 → f n = 0) (c : ℤ) :
    (Function.support fun n => f n • (T (n + c) : ℤ[T;T⁻¹])).Finite :=
  (finite_support_finrank 𝒜).subset fun n hn h => hn (by simp [hf n (by simpa using h)])

variable {δ : ℤ} {p : ℕ} {d : M →ₗ[k] M}

/-- The dimension of a piece is the sum of those of the steps of the socle filtration above it. -/
theorem finrank_piece_eq_sum_socle [FiniteDimensional k M]
    (hd : ∀ n, ∀ m ∈ 𝒜 n, d m ∈ 𝒜 (n + δ)) (hp : d ^ p = 0) (n : ℤ) :
    finrank k (𝒜 n) = ∑ r ∈ Finset.range p,
      finrank k (LinearMap.ker d ⊓ LinearMap.range (d ^ r) ⊓ 𝒜 (n + r * δ) : Submodule k M) := by
  suffices H : ∀ r, finrank k (𝒜 n ⊓ LinearMap.ker (d ^ r) : Submodule k M) =
      ∑ i ∈ Finset.range r,
        finrank k (LinearMap.ker d ⊓ LinearMap.range (d ^ i) ⊓ 𝒜 (n + i * δ) : Submodule k M) by
    have h := H p
    rwa [hp, LinearMap.ker_zero, inf_top_eq] at h
  intro r
  induction r with
  | zero => simp [Module.End.one_eq_id]
  | succ r ih =>
    have hle : 𝒜 n ⊓ LinearMap.ker (d ^ (r + 1)) ⊓ LinearMap.ker (d ^ r) =
        𝒜 n ⊓ LinearMap.ker (d ^ r) := by
      have h : LinearMap.ker (d ^ r) ≤ LinearMap.ker (d ^ (r + 1)) := fun m hm => by
        rw [LinearMap.mem_ker, pow_succ', Module.End.mul_apply, show (d ^ r) m = 0 from hm,
          map_zero]
      rw [inf_assoc, inf_eq_right.2 h]
    have hmap : (𝒜 n ⊓ LinearMap.ker (d ^ (r + 1))).map (d ^ r) =
        LinearMap.ker d ⊓ LinearMap.range (d ^ r) ⊓ 𝒜 (n + r * δ) := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨m, ⟨hm, hker⟩, rfl⟩
        refine ⟨⟨?_, m, rfl⟩, pow_mem hd r hm⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ']
        exact hker
      · rintro _ ⟨⟨hy, w, rfl⟩, hyn⟩
        have he : (d ^ r) (decompose 𝒜 w n : M) = (d ^ r) w := by
          rw [← decompose_map 𝒜 (fun _ _ h => pow_mem hd r h) w n, decompose_of_mem_same 𝒜 hyn]
        refine ⟨_, ⟨Subtype.coe_prop _, ?_⟩, he⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, pow_succ', Module.End.mul_apply, he]
        exact hy
    rw [Finset.sum_range_succ, ← ih,
      ← finrank_map_add_inf_ker (d ^ r) (𝒜 n ⊓ LinearMap.ker (d ^ (r + 1))), hle, hmap, add_comm]

/-- The graded dimension as a sum over the steps of the socle filtration. -/
theorem gradedDim_eq_sum_socle [FiniteDimensional k M]
    (hd : ∀ n, ∀ m ∈ 𝒜 n, d m ∈ 𝒜 (n + δ)) (hp : d ^ p = 0) :
    gradedDim 𝒜 = ∑ r ∈ Finset.range p, ∑ᶠ n : ℤ,
      (finrank k (LinearMap.ker d ⊓ LinearMap.range (d ^ r) ⊓ 𝒜 n : Submodule k M) : ℤ) •
        T (n + -(r * δ)) := by
  simp only [gradedDim, finrank_piece_eq_sum_socle 𝒜 hd hp, Nat.cast_sum, Finset.sum_smul]
  rw [finsum_sum_comm]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [← finsum_comp_equiv (Equiv.addRight ((r : ℤ) * δ)) (f := fun n =>
      (finrank k (LinearMap.ker d ⊓ LinearMap.range (d ^ r) ⊓ 𝒜 n : Submodule k M) : ℤ) •
        T (n + -(r * δ)))]
    refine finsum_congr fun n => ?_
    rw [Equiv.coe_addRight, add_assoc, add_neg_cancel, add_zero]
  · intro r _
    refine ((finite_support_finrank 𝒜).image fun n => n - r * δ).subset fun n hn => ?_
    refine ⟨n + r * δ, fun h => hn ?_, add_sub_cancel_right _ _⟩
    have h0 : finrank k (LinearMap.ker d ⊓ LinearMap.range (d ^ r) ⊓ 𝒜 (n + r * δ) :
        Submodule k M) = 0 :=
      Nat.eq_zero_of_le_zero ((Submodule.finrank_mono inf_le_right).trans
        (le_of_eq (Int.natCast_eq_zero.1 h)))
    simp [h0]

omit [DirectSum.Decomposition 𝒜] in
variable {𝒜} in
/-- Half of the comparison of the socle filtrations of two `p`-complexes that are equivalent up
to homotopy. -/
theorem finrank_socle_add_le [FiniteDimensional k M] [FiniteDimensional k N]
    {ℬ : ℤ → Submodule k N} {e : N →ₗ[k] N} {f : M →ₗ[k] N} {g : N →ₗ[k] M} {h : M →ₗ[k] M}
    (hf : ∀ n, ∀ m ∈ 𝒜 n, f m ∈ ℬ n) (hfd : e.comp f = f.comp d)
    (hgd : d.comp g = g.comp e)
    (hh : ∀ m, g (f m) - m = ∑ i ∈ Finset.range p, (d ^ (p - 1 - i)) (h ((d ^ i) m)))
    (hp : 0 < p) {r : ℕ} (hr : r < p) (n : ℤ) :
    finrank k (LinearMap.ker d ⊓ LinearMap.range (d ^ r) ⊓ 𝒜 n : Submodule k M) +
        finrank k (LinearMap.ker e ⊓ LinearMap.range (e ^ (p - 1)) ⊓ ℬ n : Submodule k N) ≤
      finrank k (LinearMap.ker e ⊓ LinearMap.range (e ^ r) ⊓ ℬ n : Submodule k N) +
        finrank k (LinearMap.ker d ⊓ LinearMap.range (d ^ (p - 1)) ⊓ 𝒜 n : Submodule k M) := by
  set S := LinearMap.ker d ⊓ LinearMap.range (d ^ r) ⊓ 𝒜 n
  set U := LinearMap.ker e ⊓ LinearMap.range (e ^ r) ⊓ ℬ n
  set U' := LinearMap.ker e ⊓ LinearMap.range (e ^ (p - 1)) ⊓ ℬ n
  have hfp : ∀ i, (e ^ i).comp f = f.comp (d ^ i) := fun i =>
    Module.End.commute_pow_left_of_commute hfd i
  have hgp : ∀ i, (d ^ i).comp g = g.comp (e ^ i) := fun i =>
    Module.End.commute_pow_left_of_commute hgd i
  have hle : U' ≤ U := by
    refine inf_le_inf_right _ (inf_le_inf_left _ ?_)
    rintro _ ⟨w, rfl⟩
    exact ⟨(e ^ (p - 1 - r)) w, by rw [← Module.End.mul_apply, ← pow_add]; congr 2; omega⟩
  have hU := finrank_map_add_inf_ker U'.mkQ U
  rw [Submodule.ker_mkQ, inf_eq_right.2 hle] at hU
  have hS := finrank_map_add_inf_ker (U'.mkQ.comp f) S
  have h1 : finrank k (S.map (U'.mkQ.comp f)) ≤ finrank k (U.map U'.mkQ) := by
    refine Submodule.finrank_mono ?_
    rw [Submodule.map_comp]
    refine Submodule.map_mono ?_
    rintro _ ⟨m, ⟨⟨hm, w, rfl⟩, hmn⟩, rfl⟩
    refine ⟨⟨?_, f w, LinearMap.congr_fun (hfp r) w⟩, hf n _ hmn⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← LinearMap.comp_apply e, hfd, LinearMap.comp_apply,
      show d ((d ^ r) w) = 0 from hm, map_zero]
  have h2 : S ⊓ LinearMap.ker (U'.mkQ.comp f) ≤
      LinearMap.ker d ⊓ LinearMap.range (d ^ (p - 1)) ⊓ 𝒜 n := by
    rintro m ⟨⟨⟨hm, -⟩, hmn⟩, hmk⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hmk
    obtain ⟨w, hw⟩ := hmk.1.2
    refine ⟨⟨hm, g w - h m, ?_⟩, hmn⟩
    have hsum : g (f m) - m = (d ^ (p - 1)) (h m) := by
      rw [hh, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hp)]
      · simp
      · intro i _ hi
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
        rw [pow_succ, Module.End.mul_apply, show d m = 0 from hm, map_zero, map_zero, map_zero]
    rw [map_sub, ← LinearMap.comp_apply, hgp, LinearMap.comp_apply, hw, ← hsum, sub_sub_cancel]
  have := Submodule.finrank_mono h2
  omega

/-- **The Euler characteristic is a stable invariant**: if two finite-dimensional `p`-complexes
are equivalent up to homotopy, their graded dimensions agree modulo
`1 + T ^ δ + ⋯ + T ^ ((p - 1) δ)`. -/
theorem dvd_gradedDim_sub [FiniteDimensional k M] [FiniteDimensional k N]
    (ℬ : ℤ → Submodule k N) [DirectSum.Decomposition ℬ] {e : N →ₗ[k] N} {f : M →ₗ[k] N}
    {g : N →ₗ[k] M} {h : M →ₗ[k] M} {h' : N →ₗ[k] N}
    (hd : ∀ n, ∀ m ∈ 𝒜 n, d m ∈ 𝒜 (n + δ)) (hdp : d ^ p = 0)
    (he : ∀ n, ∀ m ∈ ℬ n, e m ∈ ℬ (n + δ)) (hep : e ^ p = 0)
    (hf : ∀ n, ∀ m ∈ 𝒜 n, f m ∈ ℬ n) (hfd : e.comp f = f.comp d)
    (hg : ∀ n, ∀ m ∈ ℬ n, g m ∈ 𝒜 n) (hgd : d.comp g = g.comp e)
    (hh : ∀ m, g (f m) - m = ∑ i ∈ Finset.range p, (d ^ (p - 1 - i)) (h ((d ^ i) m)))
    (hh' : ∀ m, f (g m) - m = ∑ i ∈ Finset.range p, (e ^ (p - 1 - i)) (h' ((e ^ i) m))) :
    (∑ i ∈ Finset.range p, (T ((i : ℤ) * δ) : ℤ[T;T⁻¹])) ∣ gradedDim 𝒜 - gradedDim ℬ := by
  set D : ℤ → ℤ := fun n =>
    (finrank k (LinearMap.ker d ⊓ LinearMap.range (d ^ (p - 1)) ⊓ 𝒜 n : Submodule k M) : ℤ) -
      finrank k (LinearMap.ker e ⊓ LinearMap.range (e ^ (p - 1)) ⊓ ℬ n : Submodule k N)
  have hsupp : (Function.support D).Finite :=
    ((finite_support_finrank 𝒜).union (finite_support_finrank ℬ)).subset fun n hn => by
      by_contra hc
      simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not,
        Nat.cast_eq_zero] at hc
      refine hn ?_
      simp [D, Nat.eq_zero_of_le_zero ((Submodule.finrank_mono inf_le_right).trans hc.1.le),
        Nat.eq_zero_of_le_zero ((Submodule.finrank_mono inf_le_right).trans hc.2.le)]
  refine ⟨T (-(((p - 1 : ℕ) : ℤ) * δ)) * ∑ᶠ n, D n • T n, ?_⟩
  rw [gradedDim_eq_sum_socle 𝒜 hd hdp, gradedDim_eq_sum_socle ℬ he hep, ← Finset.sum_sub_distrib,
    ← mul_assoc, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_range_reflect (fun i : ℕ => T ((i : ℤ) * δ) *
      T (-(((p - 1 : ℕ) : ℤ) * δ)) * ∑ᶠ n, D n • (T n : ℤ[T;T⁻¹]))]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  have hD : ∀ n, (finrank k (LinearMap.ker d ⊓ LinearMap.range (d ^ r) ⊓ 𝒜 n : Submodule k M) : ℤ) -
      finrank k (LinearMap.ker e ⊓ LinearMap.range (e ^ r) ⊓ ℬ n : Submodule k N) = D n := by
    intro n
    have h1 := finrank_socle_add_le hf hfd hgd hh (by omega) hr n
    have h2 := finrank_socle_add_le hg hgd hfd hh' (by omega) hr n
    simp only [D]
    omega
  rw [← finsum_sub_distrib
      (finite_support_smul_T 𝒜 (fun n hn => Int.natCast_eq_zero.2
        (Nat.eq_zero_of_le_zero ((Submodule.finrank_mono inf_le_right).trans hn.le))) _)
      (finite_support_smul_T ℬ (fun n hn => Int.natCast_eq_zero.2
        (Nat.eq_zero_of_le_zero ((Submodule.finrank_mono inf_le_right).trans hn.le))) _),
    mul_finsum]
  refine finsum_congr fun n => ?_
  rw [← sub_smul, hD, mul_smul_comm, ← T_add, ← T_add]
  congr 2
  rw [Nat.cast_sub (show r ≤ p - 1 by omega)]
  ring

section Exact

variable {L : Type*} [AddCommGroup L] [Module k L] (ℬ : ℤ → Submodule k N)
  [DirectSum.Decomposition ℬ] (𝒞 : ℤ → Submodule k L) [DirectSum.Decomposition 𝒞]

variable {𝒜 ℬ} in
/-- A map of degree zero commutes with taking components. -/
theorem decompose_map_of_degree_zero {f : M →ₗ[k] N} (hf : ∀ n, ∀ m ∈ 𝒜 n, f m ∈ ℬ n) (m : M)
    (n : ℤ) : (decompose ℬ (f m) n : N) = f (decompose 𝒜 m n : M) := by
  induction m using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i m =>
    rcases eq_or_ne i n with rfl | h
    · rw [decompose_of_mem_same ℬ (hf i m m.2), decompose_of_mem_same 𝒜 m.2]
    · rw [decompose_of_mem_ne ℬ (hf i m m.2) h, decompose_of_mem_ne 𝒜 m.2 h, map_zero]
  | add x y hx hy => simp [decompose_add, hx, hy]

/-- The graded dimension is additive on short exact sequences of maps of degree zero. -/
theorem gradedDim_eq_add_of_exact [FiniteDimensional k M] [FiniteDimensional k N]
    [FiniteDimensional k L] {f : M →ₗ[k] N} {g : N →ₗ[k] L}
    (hf : ∀ n, ∀ m ∈ 𝒜 n, f m ∈ ℬ n) (hg : ∀ n, ∀ m ∈ ℬ n, g m ∈ 𝒞 n)
    (hinj : Function.Injective f) (hsurj : Function.Surjective g) (hfg : Function.Exact f g) :
    gradedDim ℬ = gradedDim 𝒜 + gradedDim 𝒞 := by
  have key : ∀ n, finrank k (ℬ n) = finrank k (𝒜 n) + finrank k (𝒞 n) := by
    intro n
    have hker : ℬ n ⊓ LinearMap.ker g = (𝒜 n).map f := by
      refine le_antisymm ?_ ?_
      · rintro y ⟨hy, hk⟩
        obtain ⟨m, rfl⟩ := (hfg y).1 hk
        refine ⟨_, Subtype.coe_prop (decompose 𝒜 m n), ?_⟩
        rw [← decompose_map_of_degree_zero hf, decompose_of_mem_same ℬ hy]
      · rintro _ ⟨m, hm, rfl⟩
        exact ⟨hf n m hm, (hfg _).2 ⟨m, rfl⟩⟩
    have hrange : (ℬ n).map g = 𝒞 n := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨m, hm, rfl⟩
        exact hg n m hm
      · intro z hz
        obtain ⟨y, rfl⟩ := hsurj z
        exact ⟨_, Subtype.coe_prop (decompose ℬ y n),
          by rw [← decompose_map_of_degree_zero hg, decompose_of_mem_same 𝒞 hz]⟩
    rw [← finrank_map_add_inf_ker g (ℬ n), hker, hrange, add_comm,
      (Submodule.equivMapOfInjective f hinj (𝒜 n)).finrank_eq]
  simp only [gradedDim, key, Nat.cast_add, add_smul]
  exact finsum_add_distrib
    ((finite_support_finrank 𝒜).subset fun n hn h => hn (by simp [Int.natCast_eq_zero.1 h]))
    ((finite_support_finrank 𝒞).subset fun n hn h => hn (by simp [Int.natCast_eq_zero.1 h]))

end Exact

/-- A finite-dimensional graded space has a homogeneous basis. -/
theorem exists_homogeneous_basis [FiniteDimensional k M] :
    ∃ (b : Basis (Fin (finrank k M)) k M) (deg : Fin (finrank k M) → ℤ),
      ∀ i, b i ∈ 𝒜 (deg i) := by
  classical
  let hint := DirectSum.Decomposition.isInternal 𝒜
  let B := hint.collectedBasis fun n => Basis.ofVectorSpace k (𝒜 n)
  have := FiniteDimensional.fintypeBasisIndex B
  let E := Fintype.equivFinOfCardEq (finrank_eq_card_basis B).symm
  exact ⟨B.reindex E, fun i => (E.symm i).1,
    fun i => by rw [Basis.reindex_apply]; exact hint.collectedBasis_mem _ _⟩

/-- The graded dimension is multiplicative on tensor products. -/
theorem gradedDim_tensor [FiniteDimensional k M] [FiniteDimensional k N] (ℬ : ℤ → Submodule k N)
    [DirectSum.Decomposition ℬ] (𝒞 : ℤ → Submodule k (TensorProduct k M N))
    [DirectSum.Decomposition 𝒞]
    (h : ∀ i j, ∀ m ∈ 𝒜 i, ∀ n ∈ ℬ j, TensorProduct.tmul k m n ∈ 𝒞 (i + j)) :
    gradedDim 𝒞 = gradedDim 𝒜 * gradedDim ℬ := by
  obtain ⟨b, u, hb⟩ := exists_homogeneous_basis 𝒜
  obtain ⟨c, v, hc⟩ := exists_homogeneous_basis ℬ
  rw [gradedDim_eq_sum b u hb, gradedDim_eq_sum c v hc,
    gradedDim_eq_sum (b.tensorProduct c) (fun x => u x.1 + v x.2)
      (fun x => by rw [Basis.tensorProduct_apply']; exact h _ _ _ (hb _) _ (hc _)),
    Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => T_add _ _

end PComplex
