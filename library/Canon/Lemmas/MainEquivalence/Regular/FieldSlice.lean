import Canon.Lemmas.MainEquivalence.Nilpotency.Residue
import Canon.Lemmas.MainEquivalence.Regular.Centralizers
import Canon.Lemmas.MainEquivalence.Regular.PrincipalTriple
import Canon.Lemmas.MainEquivalence.Regular.TraceCoordinates
import Canon.Lemmas.MainEquivalence.Regular.TorusConjugates

/-!
# The principal slice over a field

Let a linear form on the Lie algebra of a reductive group over a field be nilpotent, and on the
positive root vectors a combination of the coordinates at all simple roots. Then a unipotent point
takes it to this combination. The proof is linear: by a count of dimensions, the sum of the positive
coroots can be changed by positive root vectors so that it acts on the form as a number, and the
result is conjugate to the sum of the positive coroots.

## Main results

* `HopfAlgebra.WeightRep.exists_tangentMat_tangentAdjoint_eq`: for nilpotent vectors.
* `HopfAlgebra.WeightRep.exists_apply_tangentAdjoint_eq_sum`: for nilpotent forms.
-/

noncomputable section

open Matrix

universe u

/-- A matrix that raises a grading is traceless. -/
theorem Matrix.trace_eq_zero_of_mem_raising {ν R : Type*} [CommRing R] [Fintype ν] {g : ν → ℤ}
    {A : Matrix ν ν R} {m : ℤ} (hA : A ∈ raising R g m) (hm : 0 < m) : A.trace = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by_contra fun h ↦ by
    have := hA i i h
    omega

/-- A linear form that is zero on the kernel of one map and on the range of another one is a
composite with a third map, if the dimensions leave no room. -/
theorem LinearMap.exists_eq_comp_of_finrank_le {K M W P : Type*} [Field K] [AddCommGroup M]
    [Module K M] [Module.Finite K M] [AddCommGroup W] [Module K W] [Finite P]
    {x : (P → K) →ₗ[K] M} {c : M →ₗ[K] W} {Ψ : M →ₗ[K] P → K} (hΨ : range Ψ = ⊤)
    (hx : ∀ y, c (x y) = 0 → y = 0) (h1 : ∀ y, Ψ (x y) = 0) (h2 : ∀ m, c m = 0 → Ψ m = 0)
    (h3 : Module.finrank K (range c) ≤ 2 * Nat.card P) {f : M →ₗ[K] K} (hf1 : ∀ y, f (x y) = 0)
    (hf2 : ∀ m, c m = 0 → f m = 0) : ∃ g : (P → K) →ₗ[K] K, g ∘ₗ Ψ = f := by
  have := Fintype.ofFinite P
  have hker : range x ⊔ ker c = ker Ψ := by
    refine Submodule.eq_of_le_of_finrank_le (sup_le ?_ h2) ?_
    · rintro _ ⟨y, rfl⟩
      exact h1 y
    · have h4 := Submodule.finrank_sup_add_finrank_inf_eq (range x) (ker c)
      have h5 : range x ⊓ ker c = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨⟨y, rfl⟩, hy⟩
        rw [hx y hy, map_zero]
        exact zero_mem _
      have h6 : Module.finrank K (range x) = Nat.card P := by
        rw [finrank_range_of_inj, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
        exact (injective_iff_map_eq_zero x).2 fun y hy ↦ hx y (by rw [hy, map_zero])
      have h7 := finrank_range_add_finrank_ker c
      have h8 := finrank_range_add_finrank_ker Ψ
      rw [hΨ, finrank_top, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h8
      rw [h5, finrank_bot, h6] at h4
      omega
  have hf : f ∈ (ker Ψ).dualAnnihilator := by
    rw [← hker, Submodule.dualAnnihilator_sup_eq, Submodule.mem_inf,
      Submodule.mem_dualAnnihilator, Submodule.mem_dualAnnihilator]
    refine ⟨?_, hf2⟩
    rintro _ ⟨y, rfl⟩
    exact hf1 y
  rwa [← range_dualMap_eq_dualAnnihilator_ker] at hf

namespace HopfAlgebra

variable {k H K X : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Field K]
  [Algebra k K] {ι Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Fintype ι]
  {D : CellDatum k H ι X Y} {n : ℕ} {V : WeightRep D.torus n} {b : D.P.Base}

omit [CharZero k] in
/-- Half of the roots are positive. -/
theorem CellDatum.card_isPos (b : D.P.Base) : Nat.card ι = 2 * Nat.card {i // b.IsPos i} := by
  classical
  let := D.P.indexNeg
  have h (i : ι) : b.height (D.opp i) = -b.height i := b.height_reflectionPerm_self i
  have hpos (i : ι) : ¬ b.IsPos i ↔ b.IsPos (D.opp i) := by
    change ¬ 0 < b.height i ↔ 0 < b.height (D.opp i)
    rw [h]
    have := b.height_ne_zero i
    omega
  let e : {i // ¬ b.IsPos i} ≃ {i // b.IsPos i} :=
    { toFun := fun i ↦ ⟨D.opp i, (hpos i).1 i.2⟩
      invFun := fun i ↦ ⟨D.opp i, (hpos _).2 (by rw [D.opp_opp]; exact i.2)⟩
      left_inv := fun i ↦ Subtype.ext (D.opp_opp _)
      right_inv := fun i ↦ Subtype.ext (D.opp_opp _) }
  rw [← Nat.card_congr (Equiv.sumCompl b.IsPos), Nat.card_sum, Nat.card_congr e, two_mul]

namespace WeightRep

/-- The lowest term of a tangent vector. -/
theorem tangentMat_sub_lowering_mem {c : X →+ K} {a : ι → K} (ha : ∀ p, b.height p < -1 → a p = 0) :
    V.tangentMat (bigCellTangent D.isRootHom (c, a)) - V.lowering b a ∈
      raising K (V.level b) (-1) := by
  rw [V.tangentMat_bigCellTangent, lowering,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ fun p ↦ b.height p = -1]
  refine (congrArg (· ∈ _) (by abel : _ = diagonal (fun i ↦ c (V.χ i)) +
    ∑ p with ¬ b.height p = -1, a p • (V.rootMat p).map (algebraMap k K))).mpr
      (add_mem (fun i j h ↦ ?_) (sum_mem fun p hp i j h ↦ ?_))
  · obtain rfl : i = j := of_not_not fun h0 ↦ h (diagonal_apply_ne _ h0)
    omega
  · have h1 : b.height p ≠ -1 := (Finset.mem_filter.1 hp).2
    have h2 : ¬ b.height p < -1 := fun h2 ↦ h (by simp [ha p h2])
    rw [V.level_sub_of_rootMat_ne_zero b (p := p) fun h0 ↦ h (by simp [h0])]
    omega

variable [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Finite ℤ X] (hG : IsReductive k H)
  (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)

include hG hV

/-- **Conjugates of a nilpotent vector under unipotent points.** A nilpotent tangent vector whose
lowest term is a combination of the vectors of all roots of height minus one is conjugate to this
term. -/
theorem exists_tangentMat_tangentAdjoint_eq
    {c : X →+ K} {a : ι → K} (ha : ∀ p, b.height p < -1 → a p = 0)
    (ha1 : ∀ p, b.height p = -1 → a p ≠ 0)
    (hN : IsNilpotent (V.tangentMat (bigCellTangent D.isRootHom (c, a)))) :
    ∃ q ∈ D.rootSubgroup (R := K) {i | b.IsPos i},
      V.tangentMat (tangentAdjoint q (bigCellTangent D.isRootHom (c, a))) = V.lowering b a := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hlow := V.tangentMat_sub_lowering_mem (b := b) (c := c) ha
  generalize hv : bigCellTangent D.isRootHom (c, a) = v at hN hlow ⊢
  have hfin : Module.Finite K (tangentSpace k H K) :=
    Module.Finite.of_injective V.tangentMat V.tangentMat_injective
  -- the trace form is not degenerate
  have hnd (w : tangentSpace k H K)
      (hw : ∀ u, (V.tangentMat u * V.tangentMat w).trace = 0) : w = 0 := by
    obtain ⟨m, e, f, h⟩ := hG.exists_forall_sum_trace_smul_eq (D := D) hV K
    rw [← h w]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hw, zero_smul]
  have hlowN (r s) (h : V.level b r - V.level b s ≤ -2) :
      V.tangentMat v r s = V.lowering b a r s := by
    by_contra h1
    have := hlow r s (sub_ne_zero.2 h1)
    omega
  have hlow' : V.lowering b a ∈ raising K (V.level b) (-2) := fun r s h ↦
    (V.level_sub_of_lowering_ne_zero h).ge
  have hvr : V.tangentMat v ∈ raising K (V.level b) (-2) := by
    rw [← sub_add_cancel (V.tangentMat v) (V.lowering b a)]
    exact add_mem (raising_anti (by norm_num) hlow) hlow'
  -- positive root vectors
  let P := {i // b.IsPos i}
  let x : (P → K) →ₗ[K] tangentSpace k H K :=
    Fintype.linearCombination K fun i : P ↦ (D.isRootHom i.1).rootTangent K
  have hx (y : P → K) : V.tangentMat (x y) ∈ raising K (V.level b) 2 := by
    rw [Fintype.linearCombination_apply, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (raising_anti ?_ (V.tangentMat_rootTangent_mem b i.1))
    have : 0 < b.height i.1 := i.2
    omega
  have hxb (y : P → K) : bigCellTangent D.isRootHom ((0 : X →+ K),
      fun i ↦ if h : b.IsPos i then y ⟨i, h⟩ else 0) = x y := by
    rw [bigCellTangent_apply, map_zero, zero_add, ← Finset.sum_filter_of_ne (p := b.IsPos),
      Finset.sum_subtype (p := b.IsPos) _ (by simp), Fintype.linearCombination_apply]
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [dif_pos i.2]
    · exact fun i _ h ↦ of_not_not fun h0 ↦ h (by rw [dif_neg h0, zero_smul])
  have hx0 (y : P → K) (h : V.commutator v (x y) = 0) : y = 0 := by
    have h1 := V.eq_zero_of_commute_lowering ha1 hlowN (A := V.tangentMat (x y))
      (fun r s h ↦ by have := hx y r s h; omega) (sub_eq_zero.1 h)
    rw [← hxb, ← map_zero V.tangentMat] at h1
    funext i
    have h3 := congrArg (fun p ↦ p.2 i.1)
      (D.bigCellTangent_injective ((V.tangentMat_injective h1).trans (map_zero _).symm))
    simpa [i.2] using h3
  -- the pairing with the commutators of positive root vectors
  let M := LinearMap.range (V.tangentMat : tangentSpace k H K →ₗ[K] Matrix (Fin n) (Fin n) K)
  let Ψ : M →ₗ[K] P → K := LinearMap.pi fun i ↦ traceLinearMap (Fin n) K K ∘ₗ
    LinearMap.mulRight K (V.commutator v ((D.isRootHom i.1).rootTangent K)) ∘ₗ M.subtype
  have hΨ (f : (P → K) →ₗ[K] K) (u : M) : f (Ψ u) =
      (u.1 * V.commutator v (x fun i ↦ f (Pi.single i 1))).trace := by
    rw [Fintype.linearCombination_apply, map_sum, Finset.mul_sum, trace_sum,
      LinearMap.pi_apply_eq_sum_univ f]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, mul_smul_comm, trace_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    congr 2
    funext j
    rw [Pi.single_apply]
    simp only [eq_comm]
  have hΨs : LinearMap.range Ψ = ⊤ := by
    by_contra h
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    obtain ⟨w, hw⟩ := exists_tangentMat_eq_commutator V (x fun i ↦ f (Pi.single i 1)) v
    have h1 : w = 0 := hnd w fun u ↦ by
      rw [hw]
      exact (hΨ f ⟨_, u, rfl⟩).symm.trans (hle ⟨_, rfl⟩)
    have h2 := hx0 _ (hw.symm.trans (by rw [h1, map_zero]))
    refine hf (LinearMap.pi_ext' fun i ↦ LinearMap.ext_ring ?_)
    simpa using congrFun h2 i
  -- the commutator with the sum of the positive coroots
  let s : X →+ K := (Int.castAddHom K).comp (D.level b)
  have hs : V.tangentMat (torusTangent D.torus s) = V.levelMat K b := V.tangentMat_torusTangent s
  obtain ⟨w₀, hw₀⟩ := exists_tangentMat_eq_commutator V (torusTangent D.torus s) v
  have hw₀r : (-2 : K) • V.tangentMat v - V.tangentMat w₀ ∈ raising K (V.level b) (-1) := by
    have h1 (r l) : ((-2 : K) • V.tangentMat v - V.tangentMat w₀) r l =
        -((V.level b r - V.level b l + 2 : ℤ) : K) * V.tangentMat v r l := by
      rw [hw₀, hs, WeightRep.levelMat, Matrix.sub_apply, Matrix.sub_apply, diagonal_mul,
        mul_diagonal, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring
    intro r l h
    rw [h1] at h
    have h2 := hvr r l (right_ne_zero_of_mul h)
    by_contra h3
    refine left_ne_zero_of_mul h ?_
    rw [show V.level b r - V.level b l + 2 = 0 by omega, Int.cast_zero, neg_zero]
  obtain ⟨g, hg⟩ : ∃ g : (P → K) →ₗ[K] K, g ∘ₗ Ψ = traceLinearMap (Fin n) K K ∘ₗ
      LinearMap.mulRight K ((-2 : K) • V.tangentMat v - V.tangentMat w₀) ∘ₗ M.subtype := by
    refine LinearMap.exists_eq_comp_of_finrank_le (M := M) hΨs
      (x := (V.tangentMat : tangentSpace k H K →ₗ[K] Matrix (Fin n) (Fin n) K).rangeRestrict ∘ₗ x)
      (c := (LinearMap.mulRight K (V.tangentMat v) - LinearMap.mulLeft K (V.tangentMat v)) ∘ₗ
        M.subtype)
      hx0 (fun y ↦ funext fun i ↦ ?_) (fun u hu ↦ funext fun i ↦ ?_) ?_ (fun y ↦ ?_) fun u hu ↦ ?_
    · have he := V.tangentMat_rootTangent_mem (R := K) b i.1
      have hi : 0 < b.height i.1 := i.2
      change (V.tangentMat (x y) * (_ - _)).trace = 0
      refine trace_eq_zero_of_mem_raising (mul_mem_raising (hx y) (sub_mem (mul_mem_raising he hvr)
        (?_ : _ ∈ raising K (V.level b) _))) (by omega)
      rw [add_comm]
      exact mul_mem_raising hvr he
    · have hu' : u.1 * V.tangentMat v = V.tangentMat v * u.1 := sub_eq_zero.1 hu
      change (u.1 * V.commutator v _).trace = 0
      rw [commutator_apply, mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, hu', trace_mul_comm,
        ← mul_assoc, sub_self]
    · rw [← CellDatum.card_isPos b, LinearMap.range_comp, Submodule.range_subtype,
        ← LinearMap.range_comp]
      exact V.finrank_range_commutator_le b v
    · exact trace_eq_zero_of_mem_raising (mul_mem_raising (hx y) hw₀r) (by norm_num)
    · have hu' : u.1 * V.tangentMat v = V.tangentMat v * u.1 := sub_eq_zero.1 hu
      change (u.1 * (_ - _)).trace = 0
      have h1 : IsNilpotent (u.1 * V.tangentMat v) :=
        (show Commute _ _ from hu').isNilpotent_mul_left hN
      rw [mul_sub, trace_sub, mul_smul_comm, trace_smul,
        (isNilpotent_trace_of_isNilpotent h1).eq_zero, smul_zero, zero_sub, neg_eq_zero, hw₀,
        mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, hu', trace_mul_comm, ← mul_assoc, sub_self]
  let y : tangentSpace k H K := x fun i ↦ g (Pi.single i 1)
  obtain ⟨w₁, hw₁⟩ := exists_tangentMat_eq_commutator V y v
  have hw : (-2 : K) • V.tangentMat v = V.tangentMat w₀ + V.tangentMat w₁ := by
    have h1 : V.tangentMat ((-2 : K) • v + (-1 : K) • w₀ + (-1 : K) • w₁) =
        (-2 : K) • V.tangentMat v - V.tangentMat w₀ - V.tangentMat w₁ := by
      simp only [map_add, map_smul]
      module
    have h2 := hnd _ fun u ↦ (by
      rw [h1, mul_sub, trace_sub, sub_eq_zero, hw₁]
      exact (LinearMap.congr_fun hg ⟨_, u, rfl⟩).symm.trans (hΨ g _))
    rw [h2, map_zero, sub_sub, eq_comm, sub_eq_zero] at h1
    exact h1
  -- the conjugate vector
  obtain ⟨q, hq, hqs⟩ := V.exists_tangentAdjoint_torusTangent_eq b (s := s) (v := y)
    (fun p hp ↦ isUnit_iff_ne_zero.2 (by
      change ((D.level b (D.P.root p) : ℤ) : K) ≠ 0
      have := b.height_ne_zero p
      rw [D.level_root, Int.cast_ne_zero]
      omega)) (raising_anti (by norm_num) (hx _))
  refine ⟨q⁻¹, inv_mem hq, ?_⟩
  have h1 := congrArg V.tangentMat hqs
  have h2 := V.tangentMat_tangentAdjoint q⁻¹ v
  obtain ⟨w, hwr, h3⟩ := V.exists_tangentAdjoint_eq_add b (inv_mem hq) hvr
  rw [tangentMat_tangentAdjoint, map_add, hs] at h1
  rw [inv_inv] at h2
  generalize tangentAdjoint q⁻¹ v = v' at h2 h3 ⊢
  have h4 : V.levelMat K b * V.tangentMat v' - V.tangentMat v' * V.levelMat K b =
      (-2 : K) • V.tangentMat v' := by
    have h5 := V.mat_mul_inv q
    have h6 := V.mat_inv_mul q
    generalize V.mat q = A at h1 h2 h6
    generalize V.mat q⁻¹ = B at h1 h2 h6
    have h7 : V.levelMat K b * B = B * (V.levelMat K b + V.tangentMat y) := by
      rw [← h1, ← mul_assoc, ← mul_assoc, h6, one_mul]
    have h8 : A * V.levelMat K b = (V.levelMat K b + V.tangentMat y) * A := by
      rw [← h1, mul_assoc _ B, h6, mul_one]
    rw [h2, ← mul_assoc, ← mul_assoc, h7, mul_assoc _ A, h8, ← smul_mul_assoc, ← mul_smul_comm, hw,
      hw₀, hw₁, hs]
    noncomm_ring
  refine sub_eq_zero.1 (Matrix.ext fun r l ↦ by_contra fun h ↦ ?_)
  have h5 : -1 ≤ V.level b r - V.level b l := by
    have h6 : V.tangentMat v' - V.lowering b a ∈ raising K (V.level b) (-1) := by
      rw [h3, map_add, add_sub_right_comm]
      exact add_mem hlow (raising_anti (by norm_num) hwr)
    exact h6 r l h
  have h6 : V.lowering b a r l = 0 := by_contra fun h6 ↦ by
    have := V.level_sub_of_lowering_ne_zero h6
    omega
  have h7 := congrArg (fun A ↦ A r l) h4
  rw [Matrix.zero_apply, Matrix.sub_apply, h6, sub_zero] at h
  simp only [WeightRep.levelMat, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply,
    smul_eq_mul] at h7
  have h8 : ((V.level b r - V.level b l + 2 : ℤ) : K) * V.tangentMat v' r l = 0 := by
    push_cast
    linear_combination h7
  have := Int.cast_eq_zero.1 ((mul_eq_zero.1 h8).resolve_right h)
  omega

/-- **The slice over a field.** A nilpotent form that is on the positive root vectors a combination
of the coordinates at all simple roots is conjugate to this combination under a unipotent point. -/
theorem exists_apply_tangentAdjoint_eq_sum {φ : tangentSpace k H K →ₗ[K] K}
    {v : tangentSpace k H K} (hφ : ∀ u, φ u = (V.tangentMat v * V.tangentMat u).trace)
    (hv : IsNilpotent (V.tangentMat v))
    (h1 : ∀ p, b.height p = 1 → φ ((D.isRootHom p).rootTangent K) ≠ 0)
    (h0 : ∀ p, 1 < b.height p → φ ((D.isRootHom p).rootTangent K) = 0) :
    ∃ q ∈ D.rootSubgroup (R := K) {i | b.IsPos i}, ∀ c a,
      φ (tangentAdjoint q (bigCellTangent D.isRootHom (c, a))) =
        ∑ p with b.height p = 1, φ ((D.isRootHom p).rootTangent K) * a p := by
  classical
  obtain ⟨κ, hκ, h⟩ := hG.exists_trace_eq_sum (D := D) hV
  obtain ⟨c₀, a₀, rfl⟩ := D.exists_bigCellTangent_eq v
  have hneg (i : ι) : b.height (D.opp i) = -b.height i :=
    let := D.P.indexNeg
    b.height_reflectionPerm_self i
  have hopp (i j : ι) : D.opp i = j ↔ i = D.opp j :=
    ⟨fun h ↦ by rw [← h, D.opp_opp], fun h ↦ by rw [h, D.opp_opp]⟩
  have hsingle {R : Type u} [CommRing R] [Algebra k R] (p : ι) (a : ι → R) (c : X →+ R) :
      (V.tangentMat (bigCellTangent D.isRootHom (0, Pi.single p 1)) *
        V.tangentMat (bigCellTangent D.isRootHom (c, a))).trace =
          algebraMap k R (κ (D.opp p)) * a (D.opp p) := by
    rw [h, Finset.sum_eq_single (D.opp p) (fun i _ hi ↦ ?_) fun hp ↦ (hp (Finset.mem_univ _)).elim]
    · change _ * (Pi.single p 1 : ι → R) (D.opp (D.opp p)) * _ = _
      rw [D.opp_opp, Pi.single_eq_same, mul_one]
    · change _ * (Pi.single p 1 : ι → R) (D.opp i) * _ = _
      rw [Pi.single_eq_of_ne fun hp ↦ hi ((hopp i p).1 hp), mul_zero, zero_mul]
  have hφ' (p : ι) : φ ((D.isRootHom p).rootTangent K) =
      algebraMap k K (κ (D.opp p)) * a₀ (D.opp p) := by
    rw [hφ, trace_mul_comm, ← hsingle]
    congr 3
    simp [bigCellTangent_apply, Pi.single_apply]
  have h2 (p) (hp : b.height p < -1) : a₀ p = 0 := by
    have h3 := (hφ' (D.opp p)).symm.trans (h0 _ (by rw [hneg]; omega))
    rw [D.opp_opp] at h3
    exact (mul_eq_zero.1 h3).resolve_left ((map_ne_zero _).2 (hκ p))
  have h3 (p) (hp : b.height p = -1) : a₀ p ≠ 0 := by
    have h3 := h1 (D.opp p) (by rw [hneg]; omega)
    rw [hφ', D.opp_opp] at h3
    exact right_ne_zero_of_mul h3
  obtain ⟨q, hq, hqv⟩ := exists_tangentMat_tangentAdjoint_eq hG hV h2 h3 hv
  refine ⟨q⁻¹, inv_mem hq, fun c a ↦ ?_⟩
  have h4 : V.lowering b a₀ = V.tangentMat (bigCellTangent D.isRootHom
      ((0 : X →+ K), fun p ↦ if b.height p = -1 then a₀ p else 0)) := by
    rw [V.tangentMat_bigCellTangent, lowering, Finset.sum_filter]
    simp [ite_smul]
  have hκ' (p : ι) : κ (D.opp p) = κ p := by
    have h5 := hsingle p (R := k) (Pi.single (D.opp p) 1) 0
    have h6 := hsingle (D.opp p) (R := k) (Pi.single p 1) 0
    rw [trace_mul_comm, h5, D.opp_opp] at h6
    simpa using h6
  rw [hφ, tangentMat_tangentAdjoint, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc,
    inv_inv, ← tangentMat_tangentAdjoint, hqv, h4, h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change _ * (if b.height (D.opp i) = -1 then a₀ (D.opp i) else 0) * _ = _
  rw [hneg, hφ', hκ']
  simp [neg_inj]

end WeightRep

end HopfAlgebra

end
