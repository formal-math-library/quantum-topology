import Canon.LambdaLattice.StronglyAmenable
import Canon.Lemmas.VonNeumann.ExtremalTrace
import Canon.Subfactor.StronglyAmenable.Proofs

/-!
# Strong amenability of an inclusion and of its standard invariant

Some proofs about subfactors call a tracial λ-lattice strongly amenable when its principal graph is
amenable and its trace is extremal on the unions of both rows, `⋃ j, A 0 j` and `⋃ j, A 1 j`. The
official notion belongs to an inclusion `N ⊆ M` and asks for extremality on the relative
commutants `N' ∩ M_j` only. For the standard invariant of an inclusion of hyperfinite factors the
two notions agree: by Popa's theorem the relative commutants of a tunnel generate `M`, so the union
of the second row is a dense subalgebra of `M` with the products reversed, and a trace on it that
is dominated by the trace of `M` is a multiple of that trace.

## Main results

* `Published3.Links.StrongAmenability.isExtremalOn_core_one`: extremality on the second row.
* `Published3.Links.StrongAmenability.isStronglyAmenable_iff`: an inclusion is strongly amenable
  exactly when its factors are hyperfinite and its standard invariant is strongly amenable.
-/

open scoped InnerProductSpace
open Filter

universe u v

namespace Published3.Links.StrongAmenability

open Canon.FiniteVonNeumannAlgebra Canon.Subfactor.PopaClassification

variable {M : Type u} [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M] [Canon.IIOneFactor M]

omit [Canon.IIOneFactor M] in
/-- The distance in `L²(M)` is the `2`-norm of the difference. -/
theorem dist_toL2 (x y : M) : dist (toL2 x) (toL2 y) = twoNorm (x - y) := by
  rw [dist_eq_norm, ← map_sub, norm_toL2]

/-- Let `g` map a star-algebra onto a dense subalgebra of a factor of type II₁ with the products
reversed. A positive trace on the star-algebra that is dominated by the trace of the factor is a
multiple of it. -/
theorem eq_mul_tr_of_dense {A : Type v} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (g : A →ₗ[ℂ] M) (h1 : g 1 = 1) (hmul : ∀ x y, g (x * y) = g y * g x)
    (hstar : ∀ x, g (star x) = star (g x)) (hd : DenseRange fun a => toL2 (g a))
    (φ : A →ₗ[ℂ] ℂ) (hφ : ∀ x y, φ (x * y) = φ (y * x))
    (hpos : ∀ x, ∃ r ∈ Set.Icc (0 : ℝ) (tr (g (star x * x))).re, φ (star x * x) = r) (x : A) :
    φ x = φ 1 * tr (g x) := by
  let π : A →⋆ₐ[ℂ] (L2 M →L[ℂ] L2 M) :=
    { toFun := fun a => rightMul (g a)
      map_one' := by rw [h1, rightMul_one]
      map_mul' := fun a b => by rw [hmul, rightMul_mul]
      map_zero' := by simpa using rightMul_smul (0 : ℂ) (g 0)
      map_add' := fun a b => by rw [map_add, rightMul_add]
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, h1,
          rightMul_smul, rightMul_one]
      map_star' := fun a => by rw [hstar, star_rightMul] }
  have hπ : ∀ a, ⟪toL2 1, π a (toL2 1)⟫_ℂ = tr (g a) := fun a => by
    change ⟪toL2 1, rightMul (g a) (toL2 1)⟫_ℂ = _
    rw [rightMul_toL2, inner_toL2, star_one, one_mul, one_mul]
  -- the generated von Neumann algebra consists of right multiplications
  have hright : ∀ T ∈ VonNeumannAlgebra.bicommutant π.range, ∃ m, rightMul m = T := fun T hT =>
    exists_rightMul_eq fun a => ((VonNeumannAlgebra.mem_bicommutant_iff.1 hT) (leftMul a) (by
      rintro _ ⟨b, rfl⟩
      exact (leftMul_comp_rightMul a (g b)).symm)).symm
  have hfac : (VonNeumannAlgebra.bicommutant π.range).IsFactorB := by
    intro T hT hT'
    obtain ⟨m, rfl⟩ := hright T hT
    have hcomm : ∀ a, g a * m = m * g a := fun a => rightMul_injective (by
      rw [rightMul_mul, rightMul_mul]
      exact (VonNeumannAlgebra.mem_commutant_iff.1 hT' _
        (VonNeumannAlgebra.mem_bicommutant_of_mem ⟨a, rfl⟩)).symm)
    have hm : m ∈ Set.center M := Semigroup.mem_center_iff.2 fun y => toL2_injective (by
      rw [← rightMul_toL2, ← leftMul_toL2]
      exact congrFun (hd.equalizer (rightMul m).continuous (leftMul m).continuous
        (funext fun a => by simp [hcomm a])) (toL2 y))
    rw [Canon.IIOneFactor.center_eq] at hm
    obtain ⟨c, rfl⟩ := hm
    refine ⟨c, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, rightMul_smul, rightMul_one]
  have := VonNeumannAlgebra.apply_eq_mul_inner_of_isFactor_bicommutant π (Ω := toL2 1)
    (by rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_toL2_sq]; simp [tr_one])
    (fun x y => by rw [hπ, hπ, hmul, hmul, tr_mul_comm]) (fun T hT h0 => by
      obtain ⟨m, rfl⟩ := hright T hT
      rw [rightMul_toL2, one_mul] at h0
      rw [toL2_injective (h0.trans (map_zero toL2).symm), ← zero_smul ℂ (0 : M), rightMul_smul,
        zero_smul]) hfac φ hφ (fun x => by rw [hπ]; exact hpos x) x
  rwa [hπ] at this

variable {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The relative commutants of a tunnel are, with the products reversed, the algebras `A 1 j` of the
standard invariant. -/
theorem exists_regionCopy {S : ℕ → Canon.Subfactor M} {e : ℕ → M} {lam : ℝ} (h : IsTunnel S e lam)
    (hf : (S 1).HasFiniteIndex) (hx : (S 1).IsExtremal) {L : LambdaLattice 𝔄} (hL : L.IsStandard)
    (hS : (S 1).IsStandardInvariant (L.toOther hL)) :
    ∃ κ : ∀ m, relComm S 0 m →ₗ[ℂ] 𝔄, (∀ m, Function.Injective (κ m)) ∧ (∀ m, κ m 1 = 1) ∧
      (∀ m x y, κ m (x * y) = κ m y * κ m x) ∧ (∀ m x, κ m (star x) = star (κ m x)) ∧
      (∀ m x, L.tr (κ m x) = tr (x : M)) ∧
      (∀ m (x : relComm S 0 m) (y : relComm S 0 (m + 1)), (x : M) = y → κ (m + 1) y = κ m x) ∧
      ∀ m z, z ∈ L.alg 1 (m + 1) ↔ ∃ x, κ m x = z := by
  obtain ⟨T, hT⟩ := hS
  obtain ⟨G, hGi, hGr, hGt, hGc⟩ := hT.exists_unionMap
  obtain ⟨f, hfi, hf1, hfm, hfs, hft, hfc, hfr, -⟩ := h.exists_regionMap hf hx T
  have hreg : ∀ m, f m '' {x | (x : M) ∈ relComm S 0 m} =
      G (m + 1) '' {z | (z : 𝔄) ∈ L.alg 1 (m + 1)} := fun m =>
    (hfr m 0 m (Nat.zero_le m) le_rfl).trans (hGr 1 (m + 1) (Nat.le_add_left 1 m)).symm
  have hex : ∀ m (x : relComm S 0 m), ∃ z : L.alg 0 (m + 1),
      (z : 𝔄) ∈ L.alg 1 (m + 1) ∧ G (m + 1) z = f m x := fun m x =>
    (hreg m).subset ⟨x, x.2, rfl⟩
  choose κ hκ hκf using hex
  have heq : ∀ {m x} {z : L.alg 0 (m + 1)}, G (m + 1) z = f m x → κ m x = z := fun hz =>
    hGi _ ((hκf _ _).trans hz.symm)
  refine ⟨fun m =>
    { toFun := fun x => κ m x
      map_add' := fun x y => congrArg Subtype.val (heq (z := κ m x + κ m y)
        (by rw [map_add, map_add, hκf, hκf]))
      map_smul' := fun c x => congrArg Subtype.val (heq (z := c • κ m x)
        (by rw [map_smul, map_smul, hκf])) },
    fun m x y hxy => hfi m ((hκf m x).symm.trans ((congrArg _ (Subtype.ext hxy)).trans (hκf m y))),
    fun m => ?_, fun m x y => ?_, fun m x => ?_, fun m x => ?_, fun m x y hxy => ?_,
    fun m z => ⟨fun hz => ?_, ?_⟩⟩
  · exact congrArg Subtype.val (heq (z := 1) (by rw [map_one, hf1]))
  · exact congrArg Subtype.val (heq (z := κ m y * κ m x) (by rw [map_mul, hfm, hκf, hκf]))
  · exact congrArg Subtype.val (heq (z := star (κ m x)) (by rw [map_star, hfs, hκf]))
  · exact (hGt (m + 1) (κ m x)).symm.trans ((congrArg _ (hκf m x)).trans (hft m x))
  · exact congrArg Subtype.val (heq (z := ⟨κ m x, L.alg_mono _ _ _ _ le_rfl (m + 1).le_succ
      (κ m x).2⟩) ((hGc (m + 1) (κ m x) _ rfl).trans ((hκf m x).trans (hfc m x y hxy).symm)))
  · have hz0 : z ∈ L.alg 0 (m + 1) := L.alg_mono _ _ _ _ zero_le_one le_rfl hz
    obtain ⟨x, -, hx⟩ := (hreg m).symm.subset ⟨⟨z, hz0⟩, hz, rfl⟩
    exact ⟨x, congrArg Subtype.val (heq hx.symm)⟩
  · rintro ⟨x, rfl⟩
    exact hκ m x

/-- Popa's theorem on tunnels, read in the standard invariant: the union of the algebras `A 1 j`
is, with the products reversed, a dense subalgebra of the larger factor. -/
theorem exists_dense_copy {S : ℕ → Canon.Subfactor M} {e : ℕ → M} {lam : ℝ}
    (h : IsAmenableTunnel S e lam) (hM : Canon.IsHyperfinite M) (hf : (S 1).HasFiniteIndex)
    (hx : (S 1).IsExtremal) {L : LambdaLattice 𝔄} (hL : L.IsStandard)
    (hS : (S 1).IsStandardInvariant (L.toOther hL)) :
    ∃ g : L.core 1 →ₗ[ℂ] M, g 1 = 1 ∧ (∀ x y, g (x * y) = g y * g x) ∧
      (∀ x, g (star x) = star (g x)) ∧ (∀ x, tr (g x) = L.tr x) ∧
      DenseRange fun x => toL2 (g x) := by
  obtain ⟨κ, hκi, hκ1, hκm, hκs, hκt, hκc, hκr⟩ :=
    exists_regionCopy h.toIsTunnel hf hx hL hS
  obtain ⟨n, U, hn, hU, hstab, hdense⟩ := h.exists_generating hM
  have hA : Monotone fun m => relComm S 0 m := fun a b hab =>
    relComm_le_relComm h.antitone le_rfl hab
  -- `y` is the copy of `z`
  let R : 𝔄 → M → Prop := fun z y => ∀ᶠ m in atTop,
    ∃ x : relComm S 0 m, κ m x = z ∧ star (U m) * x * U m = y
  have hstart : ∀ m (x : relComm S 0 m), R (κ m x) (star (U m) * x * U m) := fun m x =>
    eventually_atTop.2 ⟨m, fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => exact ⟨x, rfl, rfl⟩
      | succ k hk ih =>
        obtain ⟨x', h1, h2⟩ := ih
        exact ⟨⟨x', hA k.le_succ x'.2⟩, (hκc k x' _ rfl).trans h1,
          (hstab k x' (hA hn.le_apply x'.2)).trans h2⟩⟩
  have hex : ∀ z : L.core 1, ∃ y, R z y := fun z => by
    obtain ⟨j, hj⟩ := L.exists_mem_alg_of_mem_core z.2
    obtain ⟨x, hx⟩ := (hκr j z).1 (L.alg_mono _ _ _ _ le_rfl j.le_succ hj)
    exact ⟨_, hx ▸ hstart j x⟩
  have huniq : ∀ {z y y'}, R z y → R z y' → y = y' := fun hy hy' => by
    obtain ⟨m, ⟨x, h1, h2⟩, x', h1', h2'⟩ := (hy.and hy').exists
    rw [← h2, ← h2', hκi m (h1.trans h1'.symm)]
  choose g hg using hex
  refine ⟨
    { toFun := g
      map_add' := fun z w => huniq (hg (z + w)) ?_
      map_smul' := fun c z => huniq (hg (c • z)) ?_ },
    huniq (hg 1) ?_, fun z w => huniq (hg (z * w)) ?_, fun z => huniq (hg (star z)) ?_,
    fun z => ?_, fun ξ => Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  · filter_upwards [hg z, hg w]
    rintro m ⟨x, h1, h2⟩ ⟨x', h1', h2'⟩
    exact ⟨x + x', by rw [map_add, h1, h1']; rfl,
      by rw [← h2, ← h2', AddMemClass.coe_add, mul_add, add_mul]⟩
  · filter_upwards [hg z]
    rintro m ⟨x, h1, h2⟩
    exact ⟨c • x, by rw [map_smul, h1]; rfl,
      by rw [← h2, SetLike.val_smul, mul_smul_comm, smul_mul_assoc]; rfl⟩
  · exact Eventually.of_forall fun m => ⟨1, hκ1 m,
      by rw [OneMemClass.coe_one, mul_one, Unitary.star_mul_self_of_mem (hU m).2]⟩
  · filter_upwards [hg z, hg w]
    rintro m ⟨x, h1, h2⟩ ⟨x', h1', h2'⟩
    refine ⟨x' * x, by rw [hκm, h1, h1']; rfl, ?_⟩
    change _ = g w * g z
    rw [← h2, ← h2', MulMemClass.coe_mul]
    calc star (U m) * (x' * x : M) * U m
        = star (U m) * x' * 1 * x * U m := by simp only [mul_assoc, one_mul]
      _ = _ := by
        rw [← Unitary.mul_star_self_of_mem (hU m).2]
        simp only [mul_assoc]
  · filter_upwards [hg z]
    rintro m ⟨x, h1, h2⟩
    refine ⟨star x, by rw [hκs, h1]; rfl, ?_⟩
    change _ = star (g z)
    rw [← h2, StarMemClass.coe_star, star_mul, star_mul, star_star, mul_assoc]
  · obtain ⟨m, x, h1, h2⟩ := (hg z).exists
    change tr (g z) = _
    rw [← h2, mul_assoc, tr_mul_comm, mul_assoc, Unitary.mul_star_self_of_mem (hU m).2, mul_one,
      ← hκt, h1]
  · obtain ⟨y, hy⟩ := (denseRange_toL2 (M := M)).exists_dist_lt ξ (half_pos hε)
    obtain ⟨k, a, ha, hlt⟩ := hdense y (ε / 2) (half_pos hε)
    have hlater : ∀ l, k ≤ l → star (U l) * a * U l = star (U k) * a * U k := fun l hl => by
      induction l, hl using Nat.le_induction with
      | base => rfl
      | succ l hl ih => exact (hstab l a (hA (hn.monotone hl) ha)).trans ih
    have hz : κ (n k) ⟨a, ha⟩ ∈ L.core 1 :=
      le_iSup (fun j => L.alg 1 j) _ ((hκr _ _).2 ⟨_, rfl⟩)
    refine ⟨_, ⟨⟨_, hz⟩, rfl⟩, (dist_triangle _ (toL2 y) _).trans_lt ?_⟩
    have hgz : g ⟨_, hz⟩ = star (U k) * a * U k :=
      (huniq (hg ⟨_, hz⟩) (hstart _ ⟨a, ha⟩)).trans (hlater _ hn.le_apply)
    change _ + dist (toL2 y) (toL2 (g ⟨_, hz⟩)) < ε
    rw [hgz, dist_toL2]
    linarith

/-- A λ-lattice of modulus `1` consists of scalars. -/
theorem alg_eq_bot_of_modulus_eq_one {L : LambdaLattice 𝔄} (h1 : L.modulus = 1) (i j : ℕ) :
    L.alg i j = ⊥ := by
  induction j with
  | zero => exact L.alg_eq_bot i 0 (Nat.zero_le i)
  | succ j ih =>
    rcases le_or_gt (j + 1) i with hj | hj
    · exact L.alg_eq_bot i (j + 1) hj
    · have he := L.e_isStarProjection (j + 1) j.succ_pos
      have h0 : L.e (j + 1) = 1 := by
        by_contra hne
        obtain ⟨r, hr, h⟩ := L.tr_star_mul_self_pos (1 - L.e (j + 1)) (sub_ne_zero.2 (Ne.symm hne))
        have htr := L.tr_mul_e j.succ_pos (one_mem (L.alg 0 (j + 1)))
        rw [one_mul, L.tr_one, h1] at htr
        rw [he.one_sub.isSelfAdjoint.star_eq, he.one_sub.isIdempotentElem.eq, map_sub, L.tr_one,
          htr] at h
        simp only [Complex.ofReal_one, inv_one, one_pow, mul_one, sub_self] at h
        exact hr.ne' (Complex.ofReal_eq_zero.1 h.symm)
      refine le_antisymm (fun x hx => ?_) bot_le
      have := L.e_mul_mul_e i (j + 1) hj x hx
      rw [h0, one_mul, mul_one, mul_one, Nat.add_sub_cancel] at this
      rw [← ih, this]
      exact L.cond_mem _ _ _

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N Q : VonNeumannAlgebra H} {L : LambdaLattice 𝔄}

/-- The trace of the standard invariant of a strongly amenable subfactor is extremal on the union
of the second row, the relative commutants `M' ∩ M_j`. -/
theorem isExtremalOn_core_one (hL : Subfactor.IsStandardInvariant N Q L.toCommutingSquareLattice)
    (h : Subfactor.IsStronglyAmenable N Q) : L.IsExtremalOn (L.core 1) := by
  obtain ⟨hN, hQ, hle, hfin, hN', hQ', -⟩ := id h
  have hst : L.IsStandard := hL.1
  obtain ⟨M, _, _, _, -, P, -, hM, hP, hinv, T, hTn, hTe⟩ :=
    Subfactor.exists_stronglyAmenable_model hN hQ hle hfin hN' hQ' hst hL
      ((Subfactor.isStronglyAmenable_iff_of_isStandardInvariant hL).1 h).2.2
  intro φ hφ hpos
  by_cases h1 : P.index = 1
  · have hmod : L.modulus = 1 := by
      obtain ⟨T', hT', -⟩ := hinv
      have h2 : ENNReal.ofReal (L.modulus⁻¹ ^ 2)⁻¹ = 1 := hT'.symm.trans h1
      rw [ENNReal.ofReal_eq_one, inv_pow, inv_inv] at h2
      exact (pow_eq_one_iff_of_nonneg L.modulus_pos.le two_ne_zero).1 h2
    refine ⟨φ 1, fun x => ?_⟩
    obtain ⟨j, hj⟩ := L.exists_mem_alg_of_mem_core x.2
    rw [alg_eq_bot_of_modulus_eq_one hmod] at hj
    obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1 hj
    obtain rfl : x = c • 1 := Subtype.ext (by rw [← hc, Algebra.algebraMap_eq_smul_one]; rfl)
    rw [map_smul, smul_eq_mul, SetLike.val_smul, map_smul, OneMemClass.coe_one, L.tr_one,
      smul_eq_mul, mul_one, mul_comm]
  · obtain ⟨S, e, lam, hS, rfl⟩ :=
      Canon.Subfactor.exists_isAmenableTunnel_of_extreme P hM hP T.hasFiniteIndex T hTn hTe h1
    obtain ⟨g, hg1, hgm, hgs, hgt, hgd⟩ := exists_dense_copy hS hM T.hasFiniteIndex
      (Canon.Subfactor.IsAmenable.isExtremal ⟨T.hasFiniteIndex, T, hTn⟩) hst hinv
    exact ⟨φ 1, fun x => (eq_mul_tr_of_dense g hg1 hgm hgs hgd φ hφ
      (fun x => by rw [hgt]; exact hpos x) x).trans (by rw [hgt])⟩

/-- An inclusion is a strongly amenable subfactor exactly when its factors are hyperfinite and its
standard invariant is strongly amenable. -/
theorem isStronglyAmenable_iff
    (hL : Subfactor.IsStandardInvariant N Q L.toCommutingSquareLattice) :
    Subfactor.IsStronglyAmenable N Q ↔
      N.IsHyperfiniteB ∧ Q.IsHyperfiniteB ∧ L.IsStronglyAmenable :=
  ⟨fun h =>
    have h' := (Subfactor.isStronglyAmenable_iff_of_isStandardInvariant hL).1 h
    ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2, isExtremalOn_core_one hL h⟩,
    fun h => (Subfactor.isStronglyAmenable_iff_of_isStandardInvariant hL).2
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩

end Published3.Links.StrongAmenability
