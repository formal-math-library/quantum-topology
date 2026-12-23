/-
The top monomial and the sign of the degree of a configuration without groups.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Presentation.Radical
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# The degree of a configuration without groups through its presentation

The top standard monomial has degree `1`: modulo the monomials of lower weight it is the product
of the differences that vanish at all fixed points but one, where it is the Euler class.  So a
functional that kills the relations and the other degrees is a multiple of the degree, and the
degree is positive on the top power of a hierarchical combination of the nef generators, in which
a node weighs much more than the later ones.

* `HodgeRiemann.Configuration.IsValidWith.degree_topMonomial`.
* `HodgeRiemann.Configuration.IsValidWith.exists_degree_pow_pos`.
-/

open Finset MvPolynomial

namespace HodgeRiemann.Configuration

/-- The monomial `a` leads `f`: its coefficient is `1` and the others of `f` have its degree and
smaller weight. -/
def IsLeading {σ : Type*} [Fintype σ] (ρ : σ → ℕ) (f : MvPolynomial σ ℝ) (a : σ →₀ ℕ) : Prop :=
  coeff a f = 1 ∧ ∀ d ∈ f.support,
    d = a ∨ d.degree = a.degree ∧ Triangular.weight ρ d < Triangular.weight ρ a

section Leading

variable {σ : Type*} [Fintype σ] {ρ : σ → ℕ}

theorem IsLeading.one : IsLeading ρ 1 0 :=
  ⟨by simp, fun d hd => Or.inl (by simpa using MvPolynomial.support_monomial_subset hd)⟩

theorem IsLeading.mul {f g : MvPolynomial σ ℝ} {a b : σ →₀ ℕ} (hf : IsLeading ρ f a)
    (hg : IsLeading ρ g b) : IsLeading ρ (f * g) (a + b) := by
  classical
  refine ⟨?_, fun d hd => ?_⟩
  · rw [coeff_mul, sum_eq_single (a, b), hf.1, hg.1, mul_one]
    · rintro ⟨x, y⟩ hxy hne
      by_contra h
      obtain ⟨hx, hy⟩ := mul_ne_zero_iff.1 h
      have hsum : Triangular.weight ρ x + Triangular.weight ρ y =
          Triangular.weight ρ a + Triangular.weight ρ b := by
        rw [← Triangular.weight_add, ← Triangular.weight_add, mem_antidiagonal.1 hxy]
      rcases hf.2 x (mem_support_iff.2 hx) with rfl | hx' <;>
        rcases hg.2 y (mem_support_iff.2 hy) with rfl | hy'
      · exact hne rfl
      all_goals omega
    · simp
  · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul f g hd)
    rcases hf.2 x hx with rfl | hx' <;> rcases hg.2 y hy with rfl | hy'
    · exact Or.inl rfl
    all_goals
      refine Or.inr ⟨by simp only [map_add]; omega, ?_⟩
      simp only [Triangular.weight_add]
      omega

theorem IsLeading.prod {ι : Type*} {s : Finset ι} {f : ι → MvPolynomial σ ℝ} {a : ι → σ →₀ ℕ}
    (h : ∀ i ∈ s, IsLeading ρ (f i) (a i)) : IsLeading ρ (∏ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsLeading.one
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (h i (mem_insert_self i s)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem IsLeading.pow {f : MvPolynomial σ ℝ} {a : σ →₀ ℕ} (h : IsLeading ρ f a) (n : ℕ) :
    IsLeading ρ (f ^ n) (n • a) := by
  simpa using IsLeading.prod (s := (Finset.univ : Finset (Fin n))) fun _ _ => h

/-- A variable less a form of degree `1` in variables of smaller rank. -/
theorem isLeading_X_sub [DecidableEq σ] {i : σ} {u : MvPolynomial σ ℝ} (hu : u.IsHomogeneous 1)
    (hsupp : u ∈ supported ℝ {j | ρ j < ρ i}) :
    IsLeading ρ (MvPolynomial.X i - u) (Finsupp.single i 1) := by
  have hlow : ∀ d ∈ u.support, d.degree = 1 ∧
      Triangular.weight ρ d < Triangular.weight ρ (Finsupp.single i 1) := fun d hd => by
    have hdeg : d.degree = 1 := hu.degree_eq_sum_deg_support hd ▸ rfl
    have hvars : ∀ j, d j ≠ 0 → ρ j < ρ i := fun j hj =>
      mem_supported.1 hsupp (mem_coe.2 ((mem_vars_iff_mem_support j).2
        ⟨d, hd, Finsupp.mem_support_iff.2 hj⟩))
    refine ⟨hdeg, Triangular.IsLower.weight_lt ⟨hdeg, ?_, fun j hj => Or.inr (hvars j hj)⟩⟩
    by_contra h
    exact lt_irrefl _ (hvars i (by omega))
  refine ⟨?_, fun d hd => ?_⟩
  · rw [coeff_sub, coeff_X, if_pos rfl, sub_eq_self]
    by_contra h
    exact lt_irrefl _ (hlow _ (mem_support_iff.2 h)).2
  · by_cases hd' : d = Finsupp.single i 1
    · exact Or.inl hd'
    · rw [mem_support_iff, coeff_sub, coeff_X, if_neg (Ne.symm hd'), zero_sub, neg_ne_zero] at hd
      exact Or.inr ⟨by simp [(hlow d (mem_support_iff.2 hd)).1], (hlow d (mem_support_iff.2 hd)).2⟩

end Leading

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] (c : Configuration X V) {k : ℕ}
  (arr : Fin k → c.Arrow)

/-- The exponent of the top standard monomial. -/
noncomputable def topExponent : c.Gen →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => c.genBound arr i - 1

/-- The product of the differences of the class of every node with the other places left for it,
times those of the class of the layer with its roots, at zero parameters. -/
noncomputable def topClass : MvPolynomial c.Gen ℝ :=
  (∏ r, c.nodeRoot r ^ (c.nodeRank r - 1)) *
    ∏ e : c.Entry arr, (MvPolynomial.X (Sum.inr (Sum.inr ())) - c.rootClass arr e)

variable {c} {arr}

theorem genBound_pos (hc : c.IsValid) [Nonempty c.FlagPoint] (i : c.Gen) :
    0 < c.genBound arr i := by
  rcases i with r | g | u
  · obtain ⟨q⟩ := ‹Nonempty c.FlagPoint›
    have h := hc.card_kernel_sdiff_lowSet q.2.2.1 r
    show 0 < c.nodeRank r
    omega
  · exact Nat.one_pos
  · exact Nat.succ_pos _

theorem topExponent_add_one (hc : c.IsValid) [Nonempty c.FlagPoint] (i : c.Gen) :
    c.topExponent arr i + 1 = c.genBound arr i := by
  have := genBound_pos (arr := arr) hc i
  simp only [topExponent, Finsupp.coe_equivFunOnFinite_symm]
  omega

theorem IsValidWith.degree_topExponent_eq (h : c.IsValidWith arr) [IsEmpty (Fin c.numGroups)]
    [Nonempty c.FlagPoint] : ((c.topExponent arr).degree : ℤ) = c.dimension arr := by
  obtain ⟨q⟩ := ‹Nonempty c.FlagPoint›
  have hsum : ∑ r, ((c.nodeRank r - 1 : ℕ) : ℤ) =
      ∑ r, ((((c.low r).map c.codim).getD (c.blockSet (c.nodeBlock r)).card : ℤ) -
        ((c.up r).map c.codim).getD 0 - 1) := sum_congr rfl fun r _ => by
    rw [← card_node_weights h.valid q.2.2.1 r, ← h.valid.card_kernel_sdiff_lowSet q.2.2.1 r]
    simp
  simp [Finsupp.degree_eq_sum, topExponent, dimension, Fintype.sum_sum_type, genBound,
    ← hsum]

theorem isLeading_topClass [IsEmpty (Fin c.numGroups)] :
    IsLeading c.genOrder (c.topClass arr) (c.topExponent arr) := by
  classical
  have hexp : c.topExponent arr = (∑ r, (c.nodeRank r - 1) • Finsupp.single (Sum.inl r) 1) +
      ∑ _e : c.Entry arr, Finsupp.single (Sum.inr (Sum.inr ())) 1 := by
    ext i
    rcases i with r | g | u
    · simp only [Finsupp.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [sum_eq_single r (fun x _ hx => by simp [hx]) (by simp)]
      simp [topExponent, genBound]
    · exact isEmptyElim g
    · simp [topExponent, genBound]
  rw [topClass, hexp]
  refine (IsLeading.prod fun r _ => IsLeading.pow ?_ _).mul (IsLeading.prod fun e _ => ?_)
  · refine isLeading_X_sub ?_ ?_
    · rcases c.up r with _ | s
      · exact isHomogeneous_zero _ _ _
      · exact isHomogeneous_X _ _
    · rcases hu : c.up r with _ | s
      · exact zero_mem _
      · exact X_mem_supported.2 (show (s : ℕ) < r from c.up_lt r s hu)
  · refine isLeading_X_sub (rootClass_isHomogeneous e)
      (supported_mono ?_ (rootClass_mem_supported e))
    rintro _ ⟨r, rfl⟩
    exact r.isLt

/-- The product of the differences has degree `1`. -/
theorem IsValidWith.degree_topClass (h : c.IsValidWith arr) [IsEmpty (Fin c.numGroups)]
    [Nonempty c.FlagPoint] : c.degree arr (c.topClass arr) = 1 := by
  classical
  obtain ⟨q₀⟩ := ‹Nonempty c.FlagPoint›
  let U : Fin c.numNodes → Finset X := fun r => c.kernel q₀.1.2 r \ c.lowSet q₀.1.2 (c.low r)
  let F : MvPolynomial c.Gen (MvPolynomial (c.Param k) ℝ) :=
    (∏ r, ∏ a ∈ U r, (MvPolynomial.map MvPolynomial.C (c.nodeRoot r) -
      MvPolynomial.C (c.coord k a))) * c.layerLift arr
  have hF : MvPolynomial.map constantCoeff F = c.topClass arr := by
    rw [map_mul, map_constantCoeff_layerLift, topClass, map_prod]
    congr 1
    refine prod_congr rfl fun r _ => ?_
    have h1 : ∀ a ∈ U r, MvPolynomial.map constantCoeff
        (MvPolynomial.map MvPolynomial.C (c.nodeRoot r) - MvPolynomial.C (c.coord k a)) =
        c.nodeRoot r := fun a _ => by
      rw [map_sub, MvPolynomial.map_map, MvPolynomial.constantCoeff_comp_C, MvPolynomial.map_id]
      simp
    rw [map_prod, prod_congr rfl h1, prod_const,
      ← h.valid.card_kernel_sdiff_lowSet q₀.2.2.1 r]
    simp [U]
  have hval : ∀ p : c.Point arr, MvPolynomial.aeval (c.genValue arr p) F =
      if p = (q₀, none) then c.tangent arr p else 0 := by
    rintro ⟨q, e⟩
    simp only [F, map_mul, map_prod, map_sub, aeval_genValue_map, MvPolynomial.aeval_C,
      h.value_nodeRoot, h.aeval_layerLift, Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hq : q = q₀
    · subst hq
      cases e with
      | none =>
        have he : univ.erase (none : Option (c.Entry arr)) = univ.map Function.Embedding.some := by
          ext x
          cases x <;> simp
        simp [tangent, U, he, root]
      | some e =>
        rw [if_neg fun he => Option.some_ne_none e (congrArg Prod.snd he),
          prod_eq_zero (mem_univ e) (sub_self _), mul_zero]
    · rw [if_neg fun he => hq (congrArg Prod.fst he)]
      have hne : q.1.2 ≠ q₀.1.2 := fun e2 =>
        hq (Subtype.ext (Prod.ext (funext fun g => isEmptyElim g) e2))
      obtain ⟨r, hr, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin c.numNodes))
        {r | q.1.2 r ≠ q₀.1.2 r} (Function.ne_iff.1 hne)
      have hagree : ∀ t < r, q.1.2 t = q₀.1.2 t := fun t ht => by_contra fun h' => hmin t h' ht
      have hmem : q.1.2 r ∈ U r := by
        have h2 := mem_sdiff.1 (q.2.2.1 r)
        rw [c.upSet_congr _ fun u hu t ht => hagree t (lt_of_le_of_lt ht (c.up_lt r u hu)),
          c.lowSet_congr fun u hu t ht => hagree t (lt_of_le_of_lt ht (c.low_lt r u hu))] at h2
        exact mem_sdiff.2 ⟨(c.kernel_eq q₀.1.2 r).symm ▸ mem_erase.2 ⟨hr, h2.1⟩, h2.2⟩
      rw [prod_eq_zero (mem_univ r) (prod_eq_zero hmem (sub_self _)), zero_mul]
  obtain ⟨Φ, hΦ, hdeg⟩ := h.exists_linearMap_localSum
  have hone : Φ F = 1 := by
    refine IsFractionRing.injective (MvPolynomial (c.Param k) ℝ)
      (FractionRing (MvPolynomial (c.Param k) ℝ)) ?_
    rw [hΦ, sum_eq_single (q₀, none) (fun p _ hp => by rw [hval, if_neg hp, map_zero, zero_div])
      (by simp), hval, if_pos rfl, map_one,
      ← c.diagonalWeight_self_mul_pinned arr h.valid (q₀, none)]
    rw [show c.pinned arr (q₀, none) = 1 from prod_eq_one fun g _ => isEmptyElim g, mul_one]
    exact div_self ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
      (c.diagonalWeight_self_ne_zero arr h.valid h.arrow _))
  rw [← hF, ← hdeg, hone, map_one]

/-- The degree kills the monomials of top degree that are not standard and have no higher
weight. -/
theorem IsValidWith.degree_monomial_eq_zero (h : c.IsValidWith arr) [IsEmpty (Fin c.numGroups)]
    [Nonempty c.FlagPoint] {d : c.Gen →₀ ℕ} (hd : d.degree = (c.topExponent arr).degree)
    (hw : Triangular.weight c.genOrder d ≤ Triangular.weight c.genOrder (c.topExponent arr))
    (hne : d ≠ c.topExponent arr) : c.degree arr (monomial d 1) = 0 := by
  have hmem := h.relationIdeal_le (Triangular.monomial_mem_of_weight_le c.genOrder
    (c.genBound arr) (I := c.relationIdeal arr) pow_genBound_mem
    (topExponent_add_one h.valid) hd hw hne)
  simpa using h.mem_radical_iff.1 hmem 1

/-- The top standard monomial has degree `1`. -/
theorem IsValidWith.degree_topMonomial (h : c.IsValidWith arr) [IsEmpty (Fin c.numGroups)]
    [Nonempty c.FlagPoint] : c.degree arr (monomial (c.topExponent arr) 1) = 1 := by
  classical
  obtain ⟨hc1, hlead⟩ := isLeading_topClass (c := c) (arr := arr)
  have htop := h.degree_topClass
  rw [(c.topClass arr).as_sum, ← h.degreeMap_apply, map_sum,
    sum_eq_single (c.topExponent arr)] at htop
  · rwa [hc1, h.degreeMap_apply] at htop
  · intro d hd hne
    rcases hlead d hd with rfl | hd'
    · exact absurd rfl hne
    rw [← mul_one (coeff d _), ← smul_eq_mul, ← smul_monomial, map_smul, h.degreeMap_apply,
      h.degree_monomial_eq_zero hd'.1 hd'.2.le hne, smul_zero]
  · intro hn
    rw [notMem_support_iff.1 hn] at hc1
    exact absurd hc1 zero_ne_one

variable (c arr) in
/-- The factor by which a generator enters a hierarchical combination of the nef generators. -/
noncomputable def hierarchyFactor (ε : ℝ) : c.Gen → ℝ :=
  Sum.elim (fun r => 1 + (#{a | (arr a).tgt 0 = some r} : ℕ) * ε ^ (c.numNodes - (r : ℕ)))
    fun _ => 1

theorem sum_hierarchy [IsEmpty (Fin c.numGroups)] (ε : ℝ) :
    ∑ x, ε ^ c.genOrder x • c.coneGen arr x =
      ∑ x, (ε ^ c.genOrder x * c.hierarchyFactor arr ε x) • MvPolynomial.X x := by
  classical
  have h1 : ∑ a, c.nodeClass ((arr a).tgt 0) =
      ∑ r, ((#{a | (arr a).tgt 0 = some r} : ℕ) : ℝ) •
        MvPolynomial.X (R := ℝ) (Sum.inl r : c.Gen) := by
    simp only [Nat.cast_smul_eq_nsmul, ← sum_const]
    rw [← Finset.sum_fiberwise univ (fun a => (arr a).tgt 0) fun a => c.nodeClass ((arr a).tgt 0),
      Fintype.sum_option]
    rw [sum_eq_zero (s := univ.filter _) fun a ha => by
      rw [(mem_filter.1 ha).2]; rfl, zero_add]
    exact sum_congr rfl fun r _ => sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2]; rfl
  have hpow : ∀ r : Fin c.numNodes,
      ε ^ (r : ℕ) * ε ^ (c.numNodes - (r : ℕ)) = ε ^ c.numNodes := fun r => by
    rw [← pow_add, Nat.add_sub_cancel' r.isLt.le]
  simp only [Fintype.sum_sum_type, Fintype.sum_empty, zero_add, genOrder, hierarchyFactor, coneGen,
    Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, smul_add, h1, smul_sum, smul_smul, mul_one,
    mul_add, add_smul, sum_add_distrib]
  rw [add_comm (_ • MvPolynomial.X _) (∑ _, _), ← add_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (sum_congr rfl fun r _ => ?_)) rfl
  rw [mul_left_comm, hpow, mul_comm]

/-- **The sign of the degree.** The top power of some positive natural combination of the nef
generators has positive degree. -/
theorem IsValidWith.exists_degree_pow_pos (h : c.IsValidWith arr) [IsEmpty (Fin c.numGroups)]
    [Nonempty c.FlagPoint] : ∃ t : c.Gen → ℕ, (∀ x, 0 < t x) ∧
      0 < c.degree arr ((∑ x, (t x : ℝ) • c.coneGen arr x) ^ (c.dimension arr).toNat) := by
  classical
  set top := c.topExponent arr
  set w := Triangular.weight c.genOrder top
  have hD : (c.dimension arr).toNat = top.degree := by
    rw [← h.degree_topExponent_eq]
    rfl
  set D := top.degree
  let expo : (Fin D → c.Gen) → c.Gen →₀ ℕ := fun f => ∑ i, Finsupp.single (f i) 1
  have hwexpo : ∀ f, Triangular.weight c.genOrder (expo f) = ∑ i, c.genOrder (f i) := fun f => by
    simp only [Triangular.weight, expo, Finsupp.coe_finsetSum, Finset.sum_apply, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp [Finsupp.single_apply]
  have hdexpo : ∀ f, (expo f).degree = top.degree := fun f => by
    simp [expo, map_sum]
    rfl
  let G : ℝ → ℝ := fun ε => ∑ f : Fin D → c.Gen,
    (∏ i, c.hierarchyFactor arr ε (f i)) * ε ^ (Triangular.weight c.genOrder (expo f) - w) *
      c.degree arr (monomial (expo f) 1)
  have hG : ∀ ε : ℝ, c.degree arr ((∑ x, ε ^ c.genOrder x • c.coneGen arr x) ^ D) =
      ε ^ w * G ε := fun ε => by
    rw [sum_hierarchy, sum_pow', ← h.degreeMap_apply, map_sum, mul_sum,
      Fintype.piFinset_univ]
    refine sum_congr rfl fun f _ => ?_
    have hprod : ∏ i, (MvPolynomial.X (f i) : MvPolynomial c.Gen ℝ) = monomial (expo f) 1 := by
      simp only [expo, monomial_sum_one]
      rfl
    rw [Finset.prod_smul, hprod, map_smul, h.degreeMap_apply, smul_eq_mul, prod_mul_distrib,
      prod_pow_eq_pow_sum, ← hwexpo]
    by_cases hlt : Triangular.weight c.genOrder (expo f) < w
    · rw [h.degree_monomial_eq_zero (hdexpo f) hlt.le fun e => (hlt.ne (congrArg _ e))]
      ring
    · conv_lhs => rw [← Nat.add_sub_cancel' (not_lt.1 hlt), pow_add]
      ring
  have hcont : Continuous G := continuous_finsetSum _ fun f _ =>
    ((continuous_finsetProd _ fun i _ => by
      rcases f i with r | u <;> simp only [hierarchyFactor, Sum.elim_inl, Sum.elim_inr] <;>
        fun_prop).mul (continuous_pow _)).mul continuous_const
  have hG0 : 0 < G 0 := by
    have hfac : ∀ x, c.hierarchyFactor arr 0 x = 1 := fun x => by
      rcases x with r | u
      · simp [hierarchyFactor, zero_pow (Nat.sub_ne_zero_of_lt r.isLt)]
      · rfl
    have hterm : ∀ f, (∏ i, c.hierarchyFactor arr 0 (f i)) *
        0 ^ (Triangular.weight c.genOrder (expo f) - w) * c.degree arr (monomial (expo f) 1) =
          if expo f = top then 1 else 0 := fun f => by
      rw [prod_eq_one fun i _ => hfac _, one_mul, zero_pow_eq]
      by_cases hf : expo f = top
      · rw [if_pos hf, hf, if_pos (Nat.sub_self _), one_mul, h.degree_topMonomial]
      · rw [if_neg hf]
        split_ifs with hw
        · rw [one_mul, h.degree_monomial_eq_zero (hdexpo f) (Nat.sub_eq_zero_iff_le.1 hw) hf]
        · rw [zero_mul]
    simp only [G, hterm, sum_boole, Nat.cast_pos, card_pos]
    obtain ⟨e⟩ : Nonempty (Fin D ≃ Σ x, Fin (top x)) :=
      ⟨(Fintype.equivFinOfCardEq (by simp [D, Finsupp.degree_eq_sum])).symm⟩
    refine ⟨fun i => (e i).1, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    simp only [expo]
    rw [e.sum_comp fun y : Σ x, Fin (top x) => Finsupp.single y.1 1, Fintype.sum_sigma]
    ext x
    simp
  obtain ⟨M, hM, hM'⟩ := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (hcont.continuousAt.eventually (eventually_gt_nhds hG0)) |>.and
      (Filter.eventually_gt_atTop 0)).exists
  refine ⟨fun x => M ^ (c.numNodes - c.genOrder x), fun x => pow_pos hM' _, ?_⟩
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM'
  have hord : ∀ x, c.genOrder x ≤ c.numNodes := fun x => by
    rcases x with r | u
    · exact r.isLt.le
    · exact le_rfl
  have hscale : (∑ x, ((M ^ (c.numNodes - c.genOrder x) : ℕ) : ℝ) • c.coneGen arr x) =
      (M : ℝ) ^ c.numNodes • ∑ x, (M : ℝ)⁻¹ ^ c.genOrder x • c.coneGen arr x := by
    rw [smul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [smul_smul, Nat.cast_pow, pow_sub₀ _ hM0.ne' (hord x), inv_pow]
  rw [hscale, hD, smul_pow, h.degree_smul, hG]
  positivity

end HodgeRiemann.Configuration
