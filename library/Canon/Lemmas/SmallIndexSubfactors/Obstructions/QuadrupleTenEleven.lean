import Canon.Lemmas.SmallIndexSubfactors.Obstructions.BranchInequality
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.QuadrupleSquare
import Canon.Lemmas.Subfactor.Gap.CommonVertex
import Canon.Lemmas.Subfactor.Gap.ForkCount
import Canon.Lemmas.Subfactor.Gap.TpoAlgebra

/-!
# No quadruple point with weights 8, 10, 11 at index five

At index five let both principal graphs be chains up to depth `6`, with three vertices of weights
`8`, `10`, `11` there, and let every vertex of depth `7` of the first graph lie above the second
with weight `2√5` or above the third with weight `3√5`. The three Wenzl corners on each side of
the square at depth `7` and the projection `ν e₆` then have the overlaps that
`SmallIndexSubfactors.false_of_quadruple_overlaps` excludes.

## Main results

* `SmallIndexSubfactors.false_of_quadruple_ten_eleven`: there is no such lattice.
-/

open LambdaLattice Module Subfactor.Gap

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- Three branches above a chain whose traces add up to that of the part of `ν` outside the Wenzl
corner add up to this part. -/
private theorem sum_eq_sub_wenzl {k : ℕ} (hk : 1 ≤ k) {ν₀ ν a b c : 𝔄}
    (h₀ : L.IsChainTop (k - 1) ν₀) (h : L.IsChainTop k ν) (hν0 : ν ≠ 0)
    (ha : IsStarProjection a) (hb : IsStarProjection b) (hc : IsStarProjection c)
    (hab : a * b = 0) (hac : a * c = 0) (hbc : b * c = 0)
    (haJ : ∀ j ∈ L.basicIdeal (k + 1), a * j = 0) (hbJ : ∀ j ∈ L.basicIdeal (k + 1), b * j = 0)
    (hcJ : ∀ j ∈ L.basicIdeal (k + 1), c * j = 0)
    (htr : L.tr a + L.tr b + L.tr c = L.tr ν - (L.modulus : ℂ)⁻¹ ^ 2 * L.tr ν₀) :
    a + b + c = ν - L.wenzl k ν₀ ν ∧ 1 - (a + b + c) ∈ L.basicIdeal (k + 1) := by
  have hJ : ∀ j ∈ L.basicIdeal (k - 1), ν * j = 0 := fun j hj => h.mul_eq_zero j (by
    have := L.basicIdeal_le_succ (k - 1) hj
    rwa [Nat.sub_add_cancel hk] at this)
  have hW := h₀.isWenzlCorner hk h.mem h.proj hν0 hJ
  have hy : IsStarProjection (ν - L.wenzl k ν₀ ν) :=
    hW.minimal.2.1.sub_of_mul_eq_right h.proj hW.mul_left
  have hS : IsStarProjection (a + b + c) :=
    (ha.add hb hab).add hc (by rw [add_mul, hac, hbc, add_zero])
  have key : ∀ r : 𝔄, (∀ j ∈ L.basicIdeal (k + 1), r * j = 0) →
      r * (ν - L.wenzl k ν₀ ν) = r := fun r hr => by
    have h1 := hr _ (L.basicIdeal_le_succ k h.one_sub_mem)
    rw [mul_sub, mul_one, sub_eq_zero] at h1
    rw [mul_sub, hr _ hW.mem_ideal, sub_zero, ← h1]
  have hsub : IsStarProjection (ν - L.wenzl k ν₀ ν - (a + b + c)) :=
    hS.sub_of_mul_eq_left hy (by rw [add_mul, add_mul, key a haJ, key b hbJ, key c hcJ])
  have heq : a + b + c = ν - L.wenzl k ν₀ ν := by
    refine (sub_eq_zero.1 (L.eq_zero_of_tr_star_mul_self ?_)).symm
    rw [hsub.isSelfAdjoint.star_eq, hsub.isIdempotentElem.eq, map_sub, map_sub, map_add, map_add,
      hW.tr_eq, htr, sub_self]
  refine ⟨heq, ?_⟩
  rw [heq, ← sub_add]
  exact add_mem (L.basicIdeal_le_succ k h.one_sub_mem) hW.mem_ideal

/-- A minimal projection outside the ideal kills it. -/
private theorem out_mul_eq_zero {k : ℕ} {v : L.PrincipalVertex} (hv : v.1 = k) :
    ∀ j ∈ L.basicIdeal k, v.2.out.1 * j = 0 := fun j hj => by
  obtain ⟨hm, hI⟩ := L.isMinimalProjection_out v hv
  have := congrArg star (L.mul_eq_zero_of_mem_basicIdeal (L.star_mem_basicIdeal hj) hm hI)
  rwa [star_mul, star_star, hm.2.1.isSelfAdjoint.star_eq, star_zero] at this

variable {ν F : 𝔄}

/-- A branch of the graph at depth `6` and its right Wenzl corner. -/
private theorem row_facts {v₀ : L.PrincipalVertex} (h₀ : v₀.1 = 5) (hν : L.IsChainTop 5 ν)
    (hν0 : ν ≠ 0) (hF : L.IsDualChainTop 5 F) {v : L.PrincipalVertex} (hv : v.1 = 6)
    (he : L.wgraph.adj v₀ v = 1) :
    IsStarProjection v.2.out.1 ∧ L.IsWenzlCorner 7 ν v.2.out.1 (L.wenzl 6 ν v.2.out.1) ∧
      (∀ j ∈ L.basicIdeal 7, (v.2.out.1 - L.wenzl 6 ν v.2.out.1) * j = 0) ∧
      L.wenzl 6 ν v.2.out.1 * ν = L.wenzl 6 ν v.2.out.1 ∧ v.2.out.1 * F = v.2.out.1 ∧
      L.tr (L.wenzl 6 ν v.2.out.1 * (ν * L.e 6)) =
        (L.modulus : ℂ)⁻¹ ^ 2 * L.tr v.2.out.1 := by
  obtain ⟨hm, -⟩ := L.isMinimalProjection_out v hv
  have hk := out_mul_eq_zero L hv
  have hk5 : ∀ j ∈ L.basicIdeal 5, v.2.out.1 * j = 0 := fun j hj =>
    hk j (L.basicIdeal_le_succ 5 hj)
  have hcen : ∀ x ∈ L.alg 0 6, ∃ c : ℂ, x * v.2.out.1 = c • v.2.out.1 := fun x hx =>
    exists_mul_out_eq_smul_of_adj_eq_one L (k := 5) hν.dec h₀ hv he hx
  have hvν : v.2.out.1 * ν = v.2.out.1 := hν.mul_eq_of_forall (k := 6) hk5
  have hW := hν.isWenzlCorner (k := 6) (by norm_num) hm.1 hm.2.1 hm.2.2.1 hk5
  have hπν : L.wenzl 6 ν v.2.out.1 * ν = L.wenzl 6 ν v.2.out.1 := by
    rw [← hW.mul_right, mul_assoc, hvν]
  have hvF := hk _ (L.dualIdeal_le_basicIdeal_succ 5 hF.one_sub_mem)
  rw [mul_sub, mul_one, sub_eq_zero] at hvF
  refine ⟨hm.2.1, hW, hν.sub_wenzl_mul (k := 6) (by norm_num) hm.1 hm.2.1 hm.2.2.1 hk5 hcen,
    hπν, hvF.symm, ?_⟩
  exact tr_wenzl_mul_e L (k := 6) (by norm_num) hν hν0 hm.1 hm.2.1 hm.2.2.1 hk5

/-- A branch of the dual graph at depth `6` and its left Wenzl corner. -/
private theorem col_facts {v₀ : L.dual.PrincipalVertex} (h₀ : v₀.1 = 5) {F : L.dualCarrier}
    (hν : L.IsChainTop 5 ν) (hF : L.dual.IsChainTop 5 F) {v : L.dual.PrincipalVertex}
    (hv : v.1 = 6) (he : L.dual.wgraph.adj v₀ v = 1) :
    (v.2.out.1 : 𝔄) ∈ L.alg 1 7 ∧ IsStarProjection (v.2.out.1 : 𝔄) ∧
      L.IsWenzlCorner 7 ν (v.2.out.1 : 𝔄) (L.wenzl 1 ν (v.2.out.1 : 𝔄)) ∧
      (∀ j ∈ L.basicIdeal 7, ((v.2.out.1 : 𝔄) - L.wenzl 1 ν (v.2.out.1 : 𝔄)) * j = 0) ∧
      (F : 𝔄) * v.2.out.1 = v.2.out.1 ∧ (v.2.out.1 : 𝔄) * F = v.2.out.1 := by
  obtain ⟨hm, -⟩ := L.dual.isMinimalProjection_out v hv
  have hk := out_mul_eq_zero L.dual hv
  have hp : IsStarProjection (v.2.out.1 : 𝔄) := L.isStarProjection_coe_dualCarrier_iff.2 hm.2.1
  have h0 : (v.2.out.1 : 𝔄) ≠ 0 := fun h => hm.2.2.1 (Subtype.ext h)
  have hJ : ∀ j ∈ L.dualIdeal 6, (v.2.out.1 : 𝔄) * j = 0 := by
    rintro _ ⟨j, hj, rfl⟩
    exact congrArg Subtype.val (hk j hj)
  have hcen : ∀ x ∈ L.alg 1 7, ∃ c : ℂ, x * (v.2.out.1 : 𝔄) = c • (v.2.out.1 : 𝔄) := by
    intro x hx
    obtain ⟨c, hc⟩ := exists_mul_out_eq_smul_of_adj_eq_one L.dual (k := 5) hF.dec h₀ hv he
      (x := ⟨x, 7, hx⟩) hx
    exact ⟨c, congrArg Subtype.val hc⟩
  have hvF : (v.2.out.1 : 𝔄) * F = v.2.out.1 := by
    have := hk _ (L.dual.basicIdeal_le_succ 5 hF.one_sub_mem)
    rw [mul_sub, mul_one, sub_eq_zero] at this
    exact congrArg Subtype.val this.symm
  refine ⟨hm.1, hp, hν.isWenzlCorner_left (n := 6) (by norm_num) hm.1 hp h0 hJ,
    hν.sub_wenzl_left_mul (n := 6) (by norm_num) hm.1 hp h0 hJ hcen, ?_, hvF⟩
  have := congrArg star hvF
  rwa [star_mul, hp.isSelfAdjoint.star_eq,
    (L.isStarProjection_coe_dualCarrier_iff.2 hF.proj).isSelfAdjoint.star_eq] at this

/-- The rests of a branch `r` and of a branch `X` of the dual are orthogonal when the vertices
above `r` do not occur in `X`: each has weight `w`, and those of depth `7` occurring in `X` have
weights `2√5` or `3√5`, with `q` times `√5` in all. -/
private theorem rest_mul_rest_eq_zero (hd : L.modulus = √5)
    (hg : L.wgraph.IsGraded L.modulus) {R : L.PrincipalVertex} (hR : R.1 = 6) {X πX : 𝔄}
    (hX : X ∈ L.alg 1 7) (hXp : IsStarProjection X) {q k : ℕ}
    (hqk : q = 2 ∧ k = 3 ∨ q = 3 ∧ k = 2)
    (hWR : L.IsWenzlCorner 7 ν R.2.out.1 (L.wenzl 6 ν R.2.out.1))
    (hWX : L.IsWenzlCorner 7 ν X πX) (hKX : ∀ j ∈ L.basicIdeal 7, (X - πX) * j = 0)
    (htr : (L.tr X).re - (L.tr πX).re = q / 125)
    (hw : ∀ z, L.wgraph.depth z = 7 → L.wgraph.adj R z ≠ 0 → L.wgraph.wt z = k * √5)
    (hall : ∀ z, L.wgraph.depth z = 7 → 2 * √5 ≤ L.wgraph.wt z) :
    (R.2.out.1 - L.wenzl 6 ν R.2.out.1) * (X - πX) = 0 := by
  classical
  by_contra hne
  obtain ⟨hRm, -⟩ := L.isMinimalProjection_out R hR
  have hR7 : R.2.out.1 ∈ L.alg 0 7 := L.mem_alg_zero_of_le (by norm_num) hRm.1
  have hX7 : X ∈ L.alg 0 7 := L.alg_mono 1 7 0 7 (Nat.zero_le 1) le_rfl hX
  obtain ⟨z, hz, hz1, hz2⟩ := L.exists_vertex_of_mul_ne_zero hR7 hX7
    (sub_mem hR7 hWR.minimal.1) (sub_mem hX7 hWX.minimal.1)
    (hWX.minimal.2.1.sub_of_mul_eq_right hXp hWX.mul_left)
    (by rw [mul_sub, hRm.2.1.isIdempotentElem.eq, hWR.mul_left])
    (by rw [mul_sub, hXp.isIdempotentElem.eq, hWX.mul_left]) hKX hne
  rw [← L.adj_eq_finrank_corner hR hz] at hz1
  have hlev : ∀ v : L.PrincipalVertex, v ∈ L.wgraph.level 7 ↔ v.1 = 7 := fun v => hg.mem_level
  have key := L.tr_eq_add_sum_finrank_corner hX7 hXp hWX.minimal.1 hWX.minimal.2.1 hWX.mul_left
    hWX.mul_right hWX.mem_ideal hKX _ hlev
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h5' : (0 : ℝ) < √5 := by positivity
  have hp7 : √5 ^ 7 = 125 * √5 := by
    rw [show √5 ^ 7 = (√5 * √5) * (√5 * √5) * (√5 * √5) * √5 by ring, h5]; ring
  have hterm : ∀ v ∈ L.wgraph.level 7,
      (finrank ℂ (L.corner 7 X v.2.out.1) : ℝ) * (L.tr v.2.out.1).re =
      (finrank ℂ (L.corner 7 X v.2.out.1) : ℝ) * L.wgraph.wt v / (125 * √5) := by
    intro v hv
    rw [L.tr_out_eq_traceWeight, Complex.ofReal_re,
      show L.modulus ^ v.1 = 125 * √5 by rw [(hlev v).1 hv, hd, hp7],
      show L.traceWeight v = L.wgraph.wt v from rfl, mul_div_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div] at key
  have hsum : ∑ v ∈ L.wgraph.level 7, (finrank ℂ (L.corner 7 X v.2.out.1) : ℝ) * L.wgraph.wt v =
      q * √5 := by
    have h := sub_eq_of_eq_add' key
    rw [htr, eq_div_iff (by positivity)] at h
    linarith
  rw [← Finset.add_sum_erase _ _ ((hlev z).2 hz), hw z hz hz1] at hsum
  have hm : (1 : ℝ) ≤ finrank ℂ (L.corner 7 X z.2.out.1) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hz2
  have hnn : ∀ v ∈ (L.wgraph.level 7).erase z,
      0 ≤ (finrank ℂ (L.corner 7 X v.2.out.1) : ℝ) * L.wgraph.wt v := fun v _ =>
    mul_nonneg (Nat.cast_nonneg _) (hg.wt_pos v).le
  rcases hqk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast at hsum
  · nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ 3 * √5 by positivity),
      Finset.sum_nonneg hnn]
  · by_cases h0 : ∀ v ∈ (L.wgraph.level 7).erase z, finrank ℂ (L.corner 7 X v.2.out.1) = 0
    · rw [Finset.sum_eq_zero fun v hv => by rw [h0 v hv, Nat.cast_zero, zero_mul],
        add_zero] at hsum
      have : (finrank ℂ (L.corner 7 X z.2.out.1) : ℝ) * 2 = 3 :=
        mul_right_cancel₀ h5'.ne' (by linarith)
      norm_cast at this
      omega
    · push Not at h0
      obtain ⟨v, hv, hv0⟩ := h0
      have h1 := (hall v ((hlev v).1 (Finset.mem_of_mem_erase hv))).trans
        ((le_mul_of_one_le_left (hg.wt_pos v).le
          (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hv0 :
            (1 : ℝ) ≤ finrank ℂ (L.corner 7 X v.2.out.1))).trans
          (Finset.single_le_sum hnn hv))
      nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ 2 * √5 by positivity)]

/-- The corners of three branches of the graph and three of the dual above chains ending with `ν`,
`F` form, with `ν e₆`, the square of `false_of_quadruple_overlaps`, and their overlaps are those of
the branches less the overlaps of the rests. -/
private theorem false_of_corners {A B C A' B' C' : 𝔄} {a b c x y T : 𝔄}
    (WA : L.IsWenzlCorner 7 ν A a) (WB : L.IsWenzlCorner 7 ν B b) (WC : L.IsWenzlCorner 7 ν C c)
    (WA' : L.IsWenzlCorner 7 ν A' x) (WB' : L.IsWenzlCorner 7 ν B' y)
    (WC' : L.IsWenzlCorner 7 ν C' T) (pA' : IsStarProjection A') (pB' : IsStarProjection B')
    (pC' : IsStarProjection C') (KA' : ∀ j ∈ L.basicIdeal 7, (A' - x) * j = 0)
    (KB' : ∀ j ∈ L.basicIdeal 7, (B' - y) * j = 0) (KC' : ∀ j ∈ L.basicIdeal 7, (C' - T) * j = 0)
    (KA : ∀ j ∈ L.basicIdeal 7, (A - a) * j = 0) (KB : ∀ j ∈ L.basicIdeal 7, (B - b) * j = 0)
    (KC : ∀ j ∈ L.basicIdeal 7, (C - c) * j = 0)
    (νa : a * ν = a) (νb : b * ν = b) (νc : c * ν = c)
    (FA : A * F = A) (FB : B * F = B) (FC : C * F = C) (hFp : IsStarProjection F)
    (hνm : IsMinimalProjection (L.alg 0 5) ν)
    (oAB : A * B = 0) (oAC : A * C = 0) (oBC : B * C = 0)
    (hA : a = A) (hA' : x = A') (hBC : (B - b) * (C' - T) = 0) (hCB : (C - c) * (B' - y) = 0)
    {G : 𝔄} (hsum : A' + B' + C' = F - (11 / 8 : ℂ) • (F * L.e 6 * F))
    (hcomp : G = A' + B' + C') (hG : 1 - G ∈ L.basicIdeal 7)
    (hd : (L.modulus : ℂ)⁻¹ ^ 2 = 1 / 5) (tν : L.tr ν = 8 / 25)
    (hrX : ∀ r ∈ [A, B, C], ∀ X ∈ [A', B', C'], L.tr (r * X) = L.tr r * L.tr X / (8 / 25))
    (tA : L.tr A = 8 / 125) (tB : L.tr B = 10 / 125) (tC : L.tr C = 11 / 125)
    (tA' : L.tr A' = 8 / 125) (tB' : L.tr B' = 10 / 125) (tC' : L.tr C' = 11 / 125)
    (eA : L.tr (a * (ν * L.e 6)) = 1 / 5 * L.tr A) (eB : L.tr (b * (ν * L.e 6)) = 1 / 5 * L.tr B)
    (eC : L.tr (c * (ν * L.e 6)) = 1 / 5 * L.tr C) : False := by
  have hm : ∀ {r π : 𝔄}, L.IsWenzlCorner 7 ν r π → L.tr π = ((8 / 125 : ℝ) : ℂ) := fun h => by
    rw [h.tr_eq, hd, tν]
    norm_num
  have mid : ∀ {r X π ρ : 𝔄}, L.IsWenzlCorner 7 ν r π → L.IsWenzlCorner 7 ν X ρ →
      IsStarProjection X → (∀ j ∈ L.basicIdeal 7, (X - ρ) * j = 0) → π * ρ = π * X := by
    intro r X π ρ hπ hρ hX hK
    have := congrArg star (hK π hπ.mem_ideal)
    rw [star_mul, hπ.minimal.2.1.isSelfAdjoint.star_eq, star_sub, hX.isSelfAdjoint.star_eq,
      hρ.minimal.2.1.isSelfAdjoint.star_eq, star_zero, mul_sub, sub_eq_zero] at this
    exact this.symm
  have orth : ∀ {r π r' π' : 𝔄}, L.IsWenzlCorner 7 ν r π → L.IsWenzlCorner 7 ν r' π' →
      r * r' = 0 → π * π' = 0 := by
    intro r π r' π' h h' h0
    calc π * π' = π * r * (r' * π') := by rw [h.mul_right, h'.mul_left]
      _ = π * (r * r') * π' := by simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  have split : ∀ {r π X ρ : 𝔄}, L.IsWenzlCorner 7 ν r π → L.IsWenzlCorner 7 ν X ρ →
      IsStarProjection X → (∀ j ∈ L.basicIdeal 7, (X - ρ) * j = 0) →
      (∀ j ∈ L.basicIdeal 7, (r - π) * j = 0) →
      L.tr (π * ρ) = L.tr (r * X) - L.tr ((r - π) * (X - ρ)) := by
    intro r π X ρ hπ hρ hX hK hKr
    rw [← map_sub, mid hπ hρ hX hK, mul_sub (r - π), hKr ρ hρ.mem_ideal, sub_zero, sub_mul]
    congr 1
    abel
  have diag : ∀ {r π : 𝔄}, L.IsWenzlCorner 7 ν r π → (∀ j ∈ L.basicIdeal 7, (r - π) * j = 0) →
      (r - π) * (B' - y) + (r - π) * (C' - T) = r - π := by
    intro r π hπ hK
    have h := hK _ hG
    rw [hcomp, mul_sub, mul_one, sub_eq_zero, mul_add, mul_add] at h
    have h0 : (r - π) * A' = 0 := by rw [← hA']; exact hK x WA'.mem_ideal
    rw [h0, zero_add] at h
    rw [mul_sub, mul_sub, hK y WB'.mem_ideal, hK T WC'.mem_ideal, sub_zero, sub_zero, ← h]
  have hBB' : (B - b) * (B' - y) = B - b := by simpa [hBC] using diag WB KB
  have hCC' : (C - c) * (C' - T) = C - c := by simpa [hCB] using diag WC KC
  have hP : IsStarProjection (a + b + c) :=
    (WA.minimal.2.1.add WB.minimal.2.1 (orth WA WB oAB)).add WC.minimal.2.1
      (by rw [add_mul, orth WA WC oAC, orth WB WC oBC, add_zero])
  have hS : (a + b + c) * (x + y + T + (11 / 8 : ℂ) • (ν * L.e 6)) * (a + b + c) =
      a + b + c := by
    have hPX : (a + b + c) * (x + y + T) = (a + b + c) * (A' + B' + C') := by
      simp only [add_mul, mul_add, mid WA WA' pA' KA', mid WB WA' pA' KA', mid WC WA' pA' KA',
        mid WA WB' pB' KB', mid WB WB' pB' KB', mid WC WB' pB' KB', mid WA WC' pC' KC',
        mid WB WC' pC' KC', mid WC WC' pC' KC']
    have hFP : (a + b + c) * F = a + b + c := by
      rw [add_mul, add_mul, ← WA.mul_right, mul_assoc, FA, ← WB.mul_right, mul_assoc, FB,
        ← WC.mul_right, mul_assoc, FC]
    have hνP : (a + b + c) * ν = a + b + c := by rw [add_mul, add_mul, νa, νb, νc]
    have hFP' : F * (a + b + c) = a + b + c := by
      have := congrArg star hFP
      rwa [star_mul, hP.isSelfAdjoint.star_eq, hFp.isSelfAdjoint.star_eq] at this
    rw [mul_add _ (x + y + T), hPX, hsum, mul_sub, hFP, add_mul _ _ (a + b + c), sub_mul,
      hP.isIdempotentElem.eq,
      mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
    have e : (a + b + c) * (F * L.e 6 * F) * (a + b + c) =
        (a + b + c) * (ν * L.e 6) * (a + b + c) := by
      calc (a + b + c) * (F * L.e 6 * F) * (a + b + c)
          = (a + b + c) * F * L.e 6 * (F * (a + b + c)) := by simp only [mul_assoc]
        _ = (a + b + c) * (ν * L.e 6) * (a + b + c) := by
          rw [hFP, hFP', ← mul_assoc (a + b + c) ν, hνP]
    rw [e, sub_add_cancel]
  have tE : L.tr (ν * L.e 6) = ((8 / 125 : ℝ) : ℂ) := by
    rw [L.tr_mul_e (by norm_num) (L.mem_alg_zero_of_le (by norm_num) hνm.1), hd, tν]
    norm_num
  have hpos : ∀ u : 𝔄, 0 ≤ (L.tr (star u * u)).re := by
    intro u
    by_cases hu : u = 0
    · rw [hu, mul_zero, map_zero, Complex.zero_re]
    · obtain ⟨r, hr, hr'⟩ := L.tr_star_mul_self_pos u hu
      rw [hr', Complex.ofReal_re]
      exact hr.le
  refine false_of_quadruple_overlaps L.tr L.tr_mul_comm hpos WA.minimal WB.minimal WC.minimal
    WA'.minimal WB'.minimal WC'.minimal (L.isMinimalProjection_mul_e 5 hνm)
    (orth WA WB oAB) (orth WA WC oAC) (orth WB WC oBC) (m := 8 / 125) (by norm_num)
    (hm WA) (hm WB) (hm WC) (hm WA') (hm WB') (hm WC') tE ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hS
  · rw [split WA WC' pC' KC' KA, hA, sub_self, zero_mul, map_zero,
      hrX A (by simp) C' (by simp), tA, tC']
    norm_num
  · rw [split WB WC' pC' KC' KB, hBC, map_zero, hrX B (by simp) C' (by simp), tB, tC']
    norm_num
  · rw [split WC WC' pC' KC' KC, hCC', map_sub, hrX C (by simp) C' (by simp), tC, tC', hm WC]
    norm_num
  · rw [eA, tA]
    norm_num
  · rw [eB, tB]
    norm_num
  · rw [eC, tC]
    norm_num
  · rw [split WA WA' pA' KA' KA, hA, sub_self, zero_mul, map_zero,
      hrX A (by simp) A' (by simp), tA, tA']
    norm_num
  · rw [split WB WA' pA' KA' KB, hA', sub_self, mul_zero, map_zero,
      hrX B (by simp) A' (by simp), tB, tA']
    norm_num
  · rw [split WA WB' pB' KB' KA, hA, sub_self, zero_mul, map_zero,
      hrX A (by simp) B' (by simp), tA, tB']
    norm_num
  · rw [split WB WB' pB' KB' KB, hBB', map_sub, hrX B (by simp) B' (by simp), tB, tB', hm WB]
    norm_num

/-- **No quadruple point with branch weights 8, 10, 11 at index five.** Let a standard λ-lattice
have modulus `√5`, let both principal graphs be chains up to depth `6`, and let `A`, `B`, `C` and
`A'`, `B'`, `C'` be three vertices of depth `6` of each, joined to the chain by one edge, of
weights `8`, `10`, `11`. If the vertices of depth `7` of the first graph joined to `B` have weight
`2√5`, those joined to `C` weight `3√5`, and there are no others, this is contradictory. -/
theorem false_of_quadruple_ten_eleven (hst : L.IsStandard) (hd : L.modulus = √5)
    {c₁ : ℕ → L.PrincipalVertex} {c₂ : ℕ → L.dual.PrincipalVertex}
    (hc₁ : L.wgraph.IsChainOf 6 c₁) (hc₂ : L.dual.wgraph.IsChainOf 6 c₂)
    {A B C : L.PrincipalVertex} {A' B' C' : L.dual.PrincipalVertex}
    (hA : L.wgraph.depth A = 6) (hB : L.wgraph.depth B = 6) (hC : L.wgraph.depth C = 6)
    (hA' : L.dual.wgraph.depth A' = 6) (hB' : L.dual.wgraph.depth B' = 6)
    (hC' : L.dual.wgraph.depth C' = 6)
    (eA : L.wgraph.adj (c₁ 5) A = 1) (eB : L.wgraph.adj (c₁ 5) B = 1)
    (eC : L.wgraph.adj (c₁ 5) C = 1) (eA' : L.dual.wgraph.adj (c₂ 5) A' = 1)
    (eB' : L.dual.wgraph.adj (c₂ 5) B' = 1) (eC' : L.dual.wgraph.adj (c₂ 5) C' = 1)
    (wA : L.wgraph.wt A = 8) (wB : L.wgraph.wt B = 10) (wC : L.wgraph.wt C = 11)
    (wA' : L.dual.wgraph.wt A' = 8) (wB' : L.dual.wgraph.wt B' = 10)
    (wC' : L.dual.wgraph.wt C' = 11)
    (hBy : ∀ y, L.wgraph.depth y = 7 → L.wgraph.adj B y ≠ 0 → L.wgraph.wt y = 2 * √5)
    (hCy : ∀ y, L.wgraph.depth y = 7 → L.wgraph.adj C y ≠ 0 → L.wgraph.wt y = 3 * √5)
    (hex : ∀ y, L.wgraph.depth y = 7 → L.wgraph.adj B y ≠ 0 ∨ L.wgraph.adj C y ≠ 0) : False := by
  have g₁ := L.isGraded_wgraph hst
  have g₂ : L.dual.wgraph.IsGraded L.modulus := by
    have := L.dual.isGraded_wgraph (L.dual_isStandard hst)
    rwa [L.dual_modulus] at this
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hp4 : √5 ^ 4 = 25 := by nlinarith [h5]
  have hp6 : √5 ^ 6 = 125 := by rw [show √5 ^ 6 = √5 ^ 4 * (√5 * √5) by ring, hp4, h5]; norm_num
  have hch4 : GapArithmetic.cheb √5 4 = 11 := by
    simp [GapArithmetic.cheb_add_two]
    nlinarith [h5, hp4]
  have hch5 : GapArithmetic.cheb √5 5 = 8 * √5 := by
    rw [GapArithmetic.cheb_add_two, hch4]
    simp [GapArithmetic.cheb_add_two]
    nlinarith [h5]
  have hτ : (L.modulus : ℂ)⁻¹ ^ 2 = 1 / 5 := by
    rw [hd, show ((√5 : ℝ) : ℂ)⁻¹ ^ 2 = (((√5 * √5)⁻¹ : ℝ) : ℂ) by push_cast; ring, h5]
    norm_num
  -- the ends of the chains and their traces
  have hν : L.IsChainTop 5 (c₁ 5).2.out.1 := L.isChainTop_of_isChainOf hc₁ (by norm_num)
  have hF₀ : L.dual.IsChainTop 4 (c₂ 4).2.out.1 :=
    L.dual.isChainTop_of_isChainOf hc₂ (by norm_num)
  have hF : L.dual.IsChainTop 5 (c₂ 5).2.out.1 :=
    L.dual.isChainTop_of_isChainOf hc₂ (by norm_num)
  have hνd := (hc₁.1 5 (by norm_num)).1
  have hνm := (L.isMinimalProjection_out (c₁ 5) hνd).1
  have hFm := (L.dual.isMinimalProjection_out (c₂ 5) (hc₂.1 5 (by norm_num)).1).1
  have hp5 : 8 * √5 / √5 ^ 5 = (8 / 25 : ℝ) := by rw [pow_succ, hp4]; field_simp
  have tν : L.tr (c₁ 5).2.out.1 = 8 / 25 := by
    rw [L.tr_out_of_isChainOf g₁ hc₁ (by norm_num), hd, hch5, hp5]
    norm_num
  have tF : L.tr ((c₂ 5).2.out.1 : 𝔄) = 8 / 25 := by
    rw [L.tr_coe_out_of_isChainOf g₂ hc₂ (by norm_num), hd, hch5, hp5]
    norm_num
  have tF₀ : L.tr ((c₂ 4).2.out.1 : 𝔄) = 11 / 25 := by
    rw [L.tr_coe_out_of_isChainOf g₂ hc₂ (by norm_num), hd, hch4, hp4]
    norm_num
  -- the branches
  have htr : ∀ (v : L.PrincipalVertex) (w : ℕ), v.1 = 6 → L.wgraph.wt v = w →
      L.tr v.2.out.1 = (w : ℂ) / 125 := by
    intro v w hv hw
    rw [L.tr_out_eq_traceWeight, show L.traceWeight v = w from hw, hv, hd, hp6]
    push_cast
    rfl
  have htr' : ∀ (v : L.dual.PrincipalVertex) (w : ℕ), v.1 = 6 → L.dual.wgraph.wt v = w →
      L.tr (v.2.out.1 : 𝔄) = (w : ℂ) / 125 := by
    intro v w hv hw
    rw [L.tr_coe_out_eq_traceWeight, show L.dual.traceWeight v = w from hw, hv, hd, hp6]
    push_cast
    rfl
  have tA : L.tr A.2.out.1 = 8 / 125 := htr A 8 hA (by rw [wA]; norm_num)
  have tB : L.tr B.2.out.1 = 10 / 125 := htr B 10 hB (by rw [wB]; norm_num)
  have tC : L.tr C.2.out.1 = 11 / 125 := htr C 11 hC (by rw [wC]; norm_num)
  have tA' : L.tr (A'.2.out.1 : 𝔄) = 8 / 125 := htr' A' 8 hA' (by rw [wA']; norm_num)
  have tB' : L.tr (B'.2.out.1 : 𝔄) = 10 / 125 := htr' B' 10 hB' (by rw [wB']; norm_num)
  have tC' : L.tr (C'.2.out.1 : 𝔄) = 11 / 125 := htr' C' 11 hC' (by rw [wC']; norm_num)
  have hne : ∀ {u v : L.PrincipalVertex}, L.wgraph.wt u ≠ L.wgraph.wt v → u ≠ v :=
    fun h he => h (by rw [he])
  have hne' : ∀ {u v : L.dual.PrincipalVertex}, L.dual.wgraph.wt u ≠ L.dual.wgraph.wt v → u ≠ v :=
    fun h he => h (by rw [he])
  have hFd := IsChainTop.isDualChainTop L hF
  obtain ⟨pA, WA, KA, νA, FA, eEA⟩ := row_facts L hνd hν hνm.2.2.1 hFd hA eA
  obtain ⟨pB, WB, KB, νB, FB, eEB⟩ := row_facts L hνd hν hνm.2.2.1 hFd hB eB
  obtain ⟨pC, WC, KC, νC, FC, eEC⟩ := row_facts L hνd hν hνm.2.2.1 hFd hC eC
  have hFdep := (hc₂.1 5 (by norm_num)).1
  obtain ⟨mA', pA', WA', KA', FA₁, FA₂⟩ := col_facts L hFdep hν hF hA' eA'
  obtain ⟨mB', pB', WB', KB', FB₁, FB₂⟩ := col_facts L hFdep hν hF hB' eB'
  obtain ⟨mC', pC', WC', KC', FC₁, FC₂⟩ := col_facts L hFdep hν hF hC' eC'
  -- the sum of the columns
  obtain ⟨hsum, hcomp⟩ := sum_eq_sub_wenzl L.dual (k := 5) (by norm_num) hF₀ hF
    hFm.2.2.1 (L.isStarProjection_coe_dualCarrier_iff.1 pA')
    (L.isStarProjection_coe_dualCarrier_iff.1 pB') (L.isStarProjection_coe_dualCarrier_iff.1 pC')
    (L.dual.out_mul_out_eq_zero hA' hB' (hne' (by rw [wA', wB']; norm_num)))
    (L.dual.out_mul_out_eq_zero hA' hC' (hne' (by rw [wA', wC']; norm_num)))
    (L.dual.out_mul_out_eq_zero hB' hC' (hne' (by rw [wB', wC']; norm_num)))
    (out_mul_eq_zero L.dual hA') (out_mul_eq_zero L.dual hB') (out_mul_eq_zero L.dual hC') (by
      change L.tr (A'.2.out.1 : 𝔄) + L.tr (B'.2.out.1 : 𝔄) + L.tr (C'.2.out.1 : 𝔄) =
        L.tr ((c₂ 5).2.out.1 : 𝔄) - (L.dual.modulus : ℂ)⁻¹ ^ 2 * L.tr ((c₂ 4).2.out.1 : 𝔄)
      rw [tA', tB', tC', tF, tF₀, L.dual_modulus, hτ]
      norm_num)
  have he : ((L.dual.e 5 : L.dualCarrier) : 𝔄) = L.e 6 := L.dual_e (by norm_num)
  have hsum' : (A'.2.out.1 : 𝔄) + B'.2.out.1 + C'.2.out.1 = ((c₂ 5).2.out.1 : 𝔄) -
      (11 / 8 : ℂ) • (((c₂ 5).2.out.1 : 𝔄) * L.e 6 * ((c₂ 5).2.out.1 : 𝔄)) := by
    refine (congrArg Subtype.val hsum).trans ?_
    change ((c₂ 5).2.out.1 : 𝔄) - (L.tr ((c₂ 4).2.out.1 : 𝔄) / L.tr ((c₂ 5).2.out.1 : 𝔄)) •
      (((c₂ 5).2.out.1 : 𝔄) * ((L.dual.e 5 : L.dualCarrier) : 𝔄) * ((c₂ 5).2.out.1 : 𝔄)) = _
    rw [he, tF, tF₀]
    norm_num
  have hall : ∀ z, L.wgraph.depth z = 7 → 2 * √5 ≤ L.wgraph.wt z := fun z hz => by
    rcases hex z hz with h | h
    · rw [hBy z hz h]
    · rw [hCy z hz h]
      linarith [Real.sqrt_nonneg 5]
  refine false_of_corners L WA WB WC WA' WB' WC' pA' pB' pC' KA' KB' KC' KA KB KC νA νB νC
    FA FB FC hFd.proj hνm
    (L.out_mul_out_eq_zero hA hB (hne (by rw [wA, wB]; norm_num)))
    (L.out_mul_out_eq_zero hA hC (hne (by rw [wA, wC]; norm_num)))
    (L.out_mul_out_eq_zero hB hC (hne (by rw [wB, wC]; norm_num)))
    (eq_of_tr_eq_of_mul_eq L pA WA.minimal.2.1 WA.mul_left
      (by rw [WA.tr_eq, hτ, tν, tA]; norm_num))
    (eq_of_tr_eq_of_mul_eq L pA' WA'.minimal.2.1 WA'.mul_left
      (by rw [WA'.tr_eq, hτ, tν, tA']; norm_num))
    ?_ ?_ hsum' rfl (L.coe_mem_basicIdeal_succ_of_mem_dual_basicIdeal (k := 6) hcomp) hτ tν
    ?_ tA tB tC tA' tB' tC' (by rw [eEA, hτ]) (by rw [eEB, hτ]) (by rw [eEC, hτ])
  · exact rest_mul_rest_eq_zero L hd g₁ hB mC' pC' (q := 3) (k := 2) (Or.inr ⟨rfl, rfl⟩) WB WC'
      KC' (by rw [WC'.tr_eq, hτ, tν, tC']; norm_num) hBy hall
  · exact rest_mul_rest_eq_zero L hd g₁ hC mB' pB' (q := 2) (k := 3) (Or.inl ⟨rfl, rfl⟩) WC WB'
      KB' (by rw [WB'.tr_eq, hτ, tν, tB']; norm_num) hCy hall
  · intro r hr X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hX
    rcases hr with rfl | rfl | rfl <;> rcases hX with rfl | rfl | rfl <;>
      rw [IsDualChainTop.tr_mul L (n := 6) (by norm_num) hFd (L.isMinimalProjection_out _
        (by assumption)).1.1 (by assumption) (by assumption) (by assumption) (by assumption), tF]

end SmallIndexSubfactors
