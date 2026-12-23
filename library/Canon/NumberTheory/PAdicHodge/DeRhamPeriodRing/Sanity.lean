import Canon.NumberTheory.PAdicHodge.DeRhamPeriodRing

namespace DeRhamPeriodRingSanity

open WittVector Topology

variable {O : Type*} [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]

/-- For `ϖ⁽⁰⁾ = -p`, `θ(ξ) = ϖ⁽⁰⁾ + p = 0`: `ξ` lies in `ker θ`.
Catalogue: nt-con-the-element-generating-ker. -/
theorem fontaineTheta_fontaineXi [IsAdicComplete (Ideal.span {(p : O)}) O] (ϖ : PreTilt O p)
    (hϖ : PreTilt.untilt ϖ = -(p : O)) : fontaineTheta O p (fontaineXi p ϖ) = 0 := by
  rw [fontaineXi, map_add, fontaineTheta_teichmuller, map_natCast, hϖ, neg_add_cancel]

/-- The `0`-th Witt coordinate of `ξ = (ϖ, 1, 0, …)` is `ϖ`.
Catalogue: nt-con-the-element-generating-ker. -/
theorem fontaineXi_coeff_zero (ϖ : PreTilt O p) : (fontaineXi p ϖ).coeff 0 = ϖ := by
  rw [fontaineXi, add_coeff_zero, teichmuller_coeff_zero, coeff_p_zero, add_zero]

/-- The first Witt coordinate of `ξ = (ϖ, 1, 0, …)` is `1`.
Catalogue: nt-con-the-element-generating-ker. -/
theorem fontaineXi_coeff_one (ϖ : PreTilt O p) : (fontaineXi p ϖ).coeff 1 = 1 := by
  have hd (n : ℕ) :
      (teichmuller p ϖ).coeff n = 0 ∨ (p : WittVector p (PreTilt O p)).coeff n = 0 := by
    rcases n with _ | n
    · exact Or.inr (coeff_p_zero p _)
    · exact Or.inl (teichmuller_coeff_pos p ϖ _ n.succ_pos)
  rw [fontaineXi, coeff_add_of_disjoint 1 _ _ hd, teichmuller_coeff_pos p ϖ 1 one_pos, coeff_p_one,
    zero_add]

/-- The degenerate case `ϖ = 0`: `ξ = [0] + p = p`.
Catalogue: nt-con-the-element-generating-ker. -/
theorem fontaineXi_zero : fontaineXi p (0 : PreTilt O p) = (p : WittVector p (PreTilt O p)) := by
  rw [fontaineXi, teichmuller_zero, zero_add]

/-- Each coordinate `R → O/pO` is continuous for the discrete topology on `O/pO`.
Catalogue: nt-def-natural-topology-on-b-dr. -/
theorem continuous_coeff_inverseLimitTopology (n : ℕ) :
    Continuous[PreTilt.inverseLimitTopology O p, ⊥] (Perfection.coeff (ModP O p) p n) := by
  let _ : TopologicalSpace (ModP O p) := ⊥
  let _ : TopologicalSpace (PreTilt O p) := PreTilt.inverseLimitTopology O p
  exact (continuous_apply n).comp continuous_induced_dom

/-- `R` is Hausdorff for its inverse limit topology.
Catalogue: nt-def-natural-topology-on-b-dr. -/
theorem t2Space_inverseLimitTopology :
    @T2Space (PreTilt O p) (PreTilt.inverseLimitTopology O p) := by
  let _ : TopologicalSpace (ModP O p) := ⊥
  have _ : DiscreteTopology (ModP O p) := ⟨rfl⟩
  exact @T2Space.of_injective_continuous _ _ (PreTilt.inverseLimitTopology O p) _ _ _
    (fun x y h => Perfection.ext fun n => congrFun h n) continuous_induced_dom

omit [Fact p.Prime] [Fact ¬IsUnit (p : O)] in
/-- The inverse limit topology is `Perfection.instTopologicalSpace` (nt-con-inverse-limit-topology)
of `O/pO` with the discrete topology.
Catalogue: nt-def-natural-topology-on-b-dr. -/
theorem inverseLimitTopology_eq :
    PreTilt.inverseLimitTopology O p = @Perfection.instTopologicalSpace (ModP O p) _ ⊥ p :=
  rfl

/-- Universal property of the inverse limit: a map into `R` is continuous iff every coordinate
`x ↦ (f x)_n ∈ O/pO` is continuous, `O/pO` discrete.
Catalogue: nt-def-natural-topology-on-b-dr. -/
theorem continuous_inverseLimitTopology_iff {X : Type*} [TopologicalSpace X] (f : X → PreTilt O p) :
    Continuous[_, PreTilt.inverseLimitTopology O p] f ↔
      ∀ n : ℕ, Continuous[_, ⊥] (fun x => Perfection.coeff (ModP O p) p n (f x)) := by
  let _ : TopologicalSpace (ModP O p) := ⊥
  exact continuous_induced_rng.trans continuous_pi_iff

omit [Fact p.Prime] in
/-- Each Witt coordinate `W(A) → A` is continuous.
Catalogue: nt-def-natural-topology-on-b-dr. -/
theorem continuous_coeff_productTopology {A : Type*} (τ : TopologicalSpace A) (n : ℕ) :
    Continuous[WittVector.productTopology p τ, τ] (fun x : WittVector p A => x.coeff n) := by
  let _ : TopologicalSpace A := τ
  let _ : TopologicalSpace (WittVector p A) := WittVector.productTopology p τ
  exact (continuous_apply n).comp continuous_induced_dom

/-- The Teichmüller map `A → W(A)` is continuous (it fails for the `p`-adic topology of `W(A)`).
Catalogue: nt-def-natural-topology-on-b-dr. -/
theorem continuous_teichmuller_productTopology {A : Type*} [CommRing A] (τ : TopologicalSpace A) :
    Continuous[τ, WittVector.productTopology p τ] (teichmuller p : A → WittVector p A) := by
  let _ : TopologicalSpace A := τ
  let _ : TopologicalSpace (WittVector p A) := WittVector.productTopology p τ
  refine continuous_induced_rng.2 (continuous_pi fun n => ?_)
  rcases n with _ | n
  · simp only [Function.comp_apply, teichmuller_coeff_zero]
    exact continuous_id
  · have h (a : A) : (teichmuller p a).coeff (n + 1) = 0 :=
      teichmuller_coeff_pos p a (n + 1) n.succ_pos
    simp only [Function.comp_apply, h]
    exact continuous_const

/-- Each `x ↦ x/pⁿ` is continuous `W(A) → W(A)[1/p]`.
Catalogue: nt-def-natural-topology-on-b-dr. -/
theorem continuous_mk'_invPTopology {A : Type*} [CommRing A] (τ : TopologicalSpace A) (n : ℕ) :
    Continuous[WittVector.productTopology p τ, WittVector.invPTopology p τ]
      (fun x : WittVector p A => IsLocalization.mk' (Localization.Away (p : WittVector p A)) x
        (⟨(p : WittVector p A) ^ n, n, rfl⟩ : Submonoid.powers (p : WittVector p A))) :=
  continuous_iSup_rng continuous_coinduced_rng

/-- The inclusion `W(A) → W(A)[1/p]` is continuous.
Catalogue: nt-def-natural-topology-on-b-dr. -/
theorem continuous_algebraMap_invPTopology {A : Type*} [CommRing A] (τ : TopologicalSpace A) :
    Continuous[WittVector.productTopology p τ, WittVector.invPTopology p τ]
      (algebraMap (WittVector p A) (Localization.Away (p : WittVector p A))) := by
  let _ : TopologicalSpace (WittVector p A) := WittVector.productTopology p τ
  let _ : TopologicalSpace (Localization.Away (p : WittVector p A)) := WittVector.invPTopology p τ
  refine (continuous_mk'_invPTopology p τ 0).congr fun x => ?_
  rw [IsLocalization.mk'_eq_iff_eq_mul]
  change _ = _ * algebraMap _ _ ((p : WittVector p A) ^ 0)
  rw [pow_zero, map_one, mul_one]

/-- Universal property of the inductive limit: a map out of `W(A)[1/p]` is continuous iff every
`x ↦ f (x/pⁿ)` is continuous from `W(A)`.
Catalogue: nt-def-natural-topology-on-b-dr. -/
theorem continuous_invPTopology_iff {A : Type*} [CommRing A] (τ : TopologicalSpace A) {X : Type*}
    [TopologicalSpace X] (f : Localization.Away (p : WittVector p A) → X) :
    Continuous[WittVector.invPTopology p τ, _] f ↔ ∀ n : ℕ,
      Continuous[WittVector.productTopology p τ, _] (fun x : WittVector p A =>
        f (IsLocalization.mk' (Localization.Away (p : WittVector p A)) x
          (⟨(p : WittVector p A) ^ n, n, rfl⟩ : Submonoid.powers (p : WittVector p A)))) :=
  continuous_iSup_dom.trans (forall_congr' fun _ => continuous_coinduced_dom)

variable [IsAdicComplete (Ideal.span {(p : O)}) O]

set_option hygiene false in
local notation "𝕃" => Localization.Away (p : WittVector p (PreTilt O p))
set_option hygiene false in
local notation "𝕀" => RingHom.ker (fontaineThetaInvertP O p)

/-- The map `W(R)[1/p] → B_dR⁺` is continuous for the natural topology (not for the topology of the
discrete valuation ring `B_dR⁺`).
Catalogue: nt-def-natural-topology-on-b-dr. -/
theorem continuous_of_naturalTopology :
    Continuous[WittVector.invPTopology p (PreTilt.inverseLimitTopology O p),
      BDeRhamPlus.naturalTopology O p] (AdicCompletion.of 𝕀 𝕃 : 𝕃 → BDeRhamPlus O p) := by
  let _ : TopologicalSpace 𝕃 := WittVector.invPTopology p (PreTilt.inverseLimitTopology O p)
  let _ : ∀ n : ℕ, TopologicalSpace (𝕃 ⧸ (𝕀 ^ n • ⊤ : Submodule 𝕃 𝕃)) := fun n =>
    TopologicalSpace.coinduced (Submodule.mkQ _)
      (WittVector.invPTopology p (PreTilt.inverseLimitTopology O p))
  let _ : TopologicalSpace (BDeRhamPlus O p) := BDeRhamPlus.naturalTopology O p
  exact continuous_induced_rng.2 (continuous_pi fun n =>
    (continuous_coinduced_rng).congr fun x => (AdicCompletion.of_apply 𝕀 𝕃 x n).symm)

/-- Each projection `B_dR⁺ → W(R)[1/p]/(ker θ)ⁿ` is continuous for the quotient topology.
Catalogue: nt-def-natural-topology-on-b-dr. -/
theorem continuous_eval_naturalTopology (n : ℕ) :
    Continuous[BDeRhamPlus.naturalTopology O p, TopologicalSpace.coinduced
      (Submodule.mkQ (𝕀 ^ n • ⊤ : Submodule 𝕃 𝕃))
      (WittVector.invPTopology p (PreTilt.inverseLimitTopology O p))]
      (fun x : AdicCompletion 𝕀 𝕃 => x.val n) := by
  let _ : TopologicalSpace 𝕃 := WittVector.invPTopology p (PreTilt.inverseLimitTopology O p)
  let _ : ∀ n : ℕ, TopologicalSpace (𝕃 ⧸ (𝕀 ^ n • ⊤ : Submodule 𝕃 𝕃)) := fun n =>
    TopologicalSpace.coinduced (Submodule.mkQ _)
      (WittVector.invPTopology p (PreTilt.inverseLimitTopology O p))
  let _ : TopologicalSpace (BDeRhamPlus O p) := BDeRhamPlus.naturalTopology O p
  exact (continuous_apply n).comp continuous_induced_dom

variable {k K : Type*} [Field k] [Field K] (ι : k →+* PreTilt O p)

/-- `P₀` contains the Teichmüller lifts `[ι a]` of the residue field.
Catalogue: nt-con-the-subrings-p-0-and-p-of-b-dr. -/
theorem teichmuller_mem_unramifiedSubring (a : k) :
    (AdicCompletion.of 𝕀 𝕃 (algebraMap _ 𝕃 (teichmuller p (ι a))) : BDeRhamPlus O p) ∈
      BDeRhamPlus.unramifiedSubring O p ι := by
  refine RingHom.mem_range.2 ⟨algebraMap _ (Localization.Away (p : WittVector p k))
    (teichmuller p a), ?_⟩
  rw [RingHom.comp_apply, Localization.awayLift, IsLocalization.Away.lift_eq, RingHom.comp_apply,
    map_teichmuller, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

/-- `p` is invertible in `P₀`: `P₀ = W(k)[1/p]`, not `W(k)`.
Catalogue: nt-con-the-subrings-p-0-and-p-of-b-dr. -/
theorem exists_mul_p_eq_one_unramifiedSubring :
    ∃ y ∈ BDeRhamPlus.unramifiedSubring O p ι, y * (p : BDeRhamPlus O p) = 1 := by
  have key (φ : Localization.Away (p : WittVector p k) →+* AdicCompletion 𝕀 𝕃) :
      ∃ y ∈ φ.range, y * (p : AdicCompletion 𝕀 𝕃) = 1 :=
    ⟨φ (IsLocalization.Away.invSelf (p : WittVector p k)), RingHom.mem_range_self _ _, by
      rw [← map_natCast φ p, ← map_mul,
        ← map_natCast (algebraMap (WittVector p k) (Localization.Away (p : WittVector p k))) p,
        mul_comm, IsLocalization.Away.mul_invSelf, map_one]⟩
  exact key _

/-- Every element of `P₀` is `W(ι)(a)/pⁿ` for some `a ∈ W(k)` and `n`, and conversely.
Catalogue: nt-con-the-subrings-p-0-and-p-of-b-dr. -/
theorem mem_unramifiedSubring_iff (x : BDeRhamPlus O p) :
    x ∈ BDeRhamPlus.unramifiedSubring O p ι ↔ ∃ (a : WittVector p k) (n : ℕ),
      x * (p : BDeRhamPlus O p) ^ n =
        AdicCompletion.of 𝕀 𝕃 (algebraMap _ 𝕃 (WittVector.map ι a)) := by
  set W := Localization.Away (p : WittVector p k)
  set φ : W →+* AdicCompletion 𝕀 𝕃 := (algebraMap 𝕃 (AdicCompletion 𝕀 𝕃)).comp
    (Localization.awayLift ((algebraMap (WittVector p (PreTilt O p)) 𝕃).comp (WittVector.map ι))
      (p : WittVector p k) (by simpa only [RingHom.comp_apply, map_natCast] using
        IsLocalization.Away.algebraMap_isUnit (S := 𝕃) (p : WittVector p (PreTilt O p))))
  have hφ (a : WittVector p k) :
      φ (algebraMap _ W a) = AdicCompletion.of 𝕀 𝕃 (algebraMap _ 𝕃 (WittVector.map ι a)) := by
    rw [RingHom.comp_apply, Localization.awayLift, IsLocalization.Away.lift_eq, RingHom.comp_apply,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have hp : φ (algebraMap _ W (p : WittVector p k)) = (p : AdicCompletion 𝕀 𝕃) := by
    rw [map_natCast, map_natCast]
  have key (z : AdicCompletion 𝕀 𝕃) : z ∈ φ.range ↔ ∃ (a : WittVector p k) (n : ℕ),
      z * (p : AdicCompletion 𝕀 𝕃) ^ n =
        AdicCompletion.of 𝕀 𝕃 (algebraMap _ 𝕃 (WittVector.map ι a)) := by
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨n, a, h⟩ := IsLocalization.Away.surj (p : WittVector p k) y
      exact ⟨a, n, by rw [← hp, ← map_pow, ← map_mul, h, hφ]⟩
    · rintro ⟨a, n, h⟩
      have hu : IsUnit ((p : AdicCompletion 𝕀 𝕃) ^ n) := by
        rw [← hp]
        exact ((IsLocalization.Away.algebraMap_isUnit (S := W) _).map φ).pow n
      refine ⟨algebraMap _ W a * IsLocalization.Away.invSelf (p : WittVector p k) ^ n, ?_⟩
      refine hu.mul_left_inj.1 ?_
      rw [h, ← hφ, ← hp, ← map_pow, ← map_mul, mul_assoc, ← mul_pow,
        mul_comm _ (algebraMap _ W _), IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  exact key x

/-- `P₀ ⊆ P`.
Catalogue: nt-con-the-subrings-p-0-and-p-of-b-dr. -/
theorem unramifiedSubring_le (s : K →+* BDeRhamPlus O p) :
    BDeRhamPlus.unramifiedSubring O p ι ≤ BDeRhamPlus.unramifiedClosureSubring O p ι s :=
  le_sup_left

/-- `s(K̄) ⊆ P`.
Catalogue: nt-con-the-subrings-p-0-and-p-of-b-dr. -/
theorem range_le_unramifiedClosureSubring (s : K →+* BDeRhamPlus O p) :
    s.range ≤ BDeRhamPlus.unramifiedClosureSubring O p ι s :=
  le_sup_right

/-- `P` is the smallest subring containing `P₀` and `s(K̄)`.
Catalogue: nt-con-the-subrings-p-0-and-p-of-b-dr. -/
theorem unramifiedClosureSubring_le (s : K →+* BDeRhamPlus O p) (S : Subring (BDeRhamPlus O p))
    (h₀ : BDeRhamPlus.unramifiedSubring O p ι ≤ S) (hs : s.range ≤ S) :
    BDeRhamPlus.unramifiedClosureSubring O p ι s ≤ S :=
  sup_le h₀ hs

/-- `x ∈ ℤ_p(1)*` iff every `x⁽ⁿ⁾ = untilt (x^{1/pⁿ})` is a `pⁿ`-th root of unity of `O`.
Catalogue: nt-not-the-multiplicative-group-z-p-1-and-its-relation-to-t. -/
theorem mem_tateTwistUnits_iff (x : (PreTilt O p)ˣ) :
    x ∈ PreTilt.tateTwistUnits O p ↔ ∀ n : ℕ,
      PreTilt.untilt (((frobeniusEquiv (PreTilt O p) p).symm^[n]) (x : PreTilt O p)) ^ p ^ n =
        1 := by
  have h : x ∈ PreTilt.tateTwistUnits O p ↔ PreTilt.untilt (x : PreTilt O p) = 1 := by
    rw [PreTilt.tateTwistUnits, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one]
  rw [h]
  exact ⟨fun hx n => by rw [PreTilt.untilt_iterate_frobeniusEquiv_symm_pow, hx],
    fun hx => by simpa only [Function.iterate_zero, id_eq, pow_zero, pow_one] using hx 0⟩

/-- `x ∈ ℤ_p(1)*` iff `[x] - 1 ∈ ker θ`, the condition under which `log [x]` converges.
Catalogue: nt-not-the-multiplicative-group-z-p-1-and-its-relation-to-t. -/
theorem mem_tateTwistUnits_iff_teichmuller_sub_one_mem (x : (PreTilt O p)ˣ) :
    x ∈ PreTilt.tateTwistUnits O p ↔
      teichmuller p (x : PreTilt O p) - 1 ∈ RingHom.ker (fontaineTheta O p) := by
  rw [PreTilt.tateTwistUnits, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one,
    RingHom.mem_ker, map_sub, map_one, fontaineTheta_teichmuller, sub_eq_zero]

/-- `[x] - 1 ∈ ker θ_ℚ` in `W(R)[1/p]` for `x ∈ ℤ_p(1)*`.
Catalogue: nt-not-the-multiplicative-group-z-p-1-and-its-relation-to-t. -/
theorem algebraMap_teichmuller_sub_one_mem (x : PreTilt.tateTwistUnits O p) :
    algebraMap _ 𝕃 (teichmuller p ((x : (PreTilt O p)ˣ) : PreTilt O p) - 1) ∈ 𝕀 := by
  have hx := (mem_tateTwistUnits_iff_teichmuller_sub_one_mem p _).1 x.2
  rw [RingHom.mem_ker] at hx ⊢
  rw [fontaineThetaInvertP, Localization.awayLift, IsLocalization.Away.lift_eq, RingHom.comp_apply,
    hx, map_zero]

variable [Algebra ℚ 𝕃]

/-- `log [1] = 0`, at every level `n`.
Catalogue: nt-not-the-multiplicative-group-z-p-1-and-its-relation-to-t. -/
theorem eval_logTeichmuller_one (n : ℕ) :
    AdicCompletion.eval 𝕀 𝕃 n (BDeRhamPlus.logTeichmuller O p 1 : AdicCompletion 𝕀 𝕃) = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  change (∑ k ∈ Finset.range n, algebraMap ℚ 𝕃 ((-1) ^ k / (k + 1)) * algebraMap _ 𝕃
    (teichmuller p (((1 : PreTilt.tateTwistUnits O p) : (PreTilt O p)ˣ) : PreTilt O p) - 1) ^
      (k + 1)) ∈ _
  simp only [OneMemClass.coe_one, Units.val_one, map_one, sub_self, map_zero,
    zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero]
  exact zero_mem _

/-- `log [x] ≡ [x] - 1` modulo `(ker θ)²`: the series starts with `+([x] - 1)`.
Catalogue: nt-not-the-multiplicative-group-z-p-1-and-its-relation-to-t. -/
theorem eval_two_logTeichmuller (x : PreTilt.tateTwistUnits O p) :
    AdicCompletion.eval 𝕀 𝕃 2 (BDeRhamPlus.logTeichmuller O p x : AdicCompletion 𝕀 𝕃) =
      Submodule.mkQ _
        (algebraMap _ 𝕃 (teichmuller p ((x : (PreTilt O p)ˣ) : PreTilt O p) - 1)) := by
  have hu := algebraMap_teichmuller_sub_one_mem p x
  refine (Submodule.Quotient.eq _).2 ?_
  change (∑ k ∈ Finset.range 2, algebraMap ℚ 𝕃 ((-1) ^ k / (k + 1)) * algebraMap _ 𝕃
    (teichmuller p ((x : (PreTilt O p)ˣ) : PreTilt O p) - 1) ^ (k + 1)) -
      algebraMap _ 𝕃 (teichmuller p ((x : (PreTilt O p)ˣ) : PreTilt O p) - 1) ∈ _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.cast_zero,
    div_one, map_one, one_mul, pow_one]
  rw [add_sub_cancel_left, smul_eq_mul, Ideal.mul_top]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hu 2)

/-- `log [x] ≡ u - u²/2` modulo `(ker θ)³`, `u = [x] - 1`: the coefficients are `(-1)^{k+1}/k`.
Catalogue: nt-not-the-multiplicative-group-z-p-1-and-its-relation-to-t. -/
theorem eval_three_logTeichmuller (x : PreTilt.tateTwistUnits O p) :
    AdicCompletion.eval 𝕀 𝕃 3 (BDeRhamPlus.logTeichmuller O p x : AdicCompletion 𝕀 𝕃) =
      Submodule.mkQ _
        (algebraMap _ 𝕃 (teichmuller p ((x : (PreTilt O p)ˣ) : PreTilt O p) - 1) -
          algebraMap ℚ 𝕃 (1 / 2) *
            algebraMap _ 𝕃 (teichmuller p ((x : (PreTilt O p)ˣ) : PreTilt O p) - 1) ^ 2) := by
  have hu := algebraMap_teichmuller_sub_one_mem p x
  refine (Submodule.Quotient.eq _).2 ?_
  change (∑ k ∈ Finset.range 3, algebraMap ℚ 𝕃 ((-1) ^ k / (k + 1)) * algebraMap _ 𝕃
    (teichmuller p ((x : (PreTilt O p)ˣ) : PreTilt O p) - 1) ^ (k + 1)) -
      (algebraMap _ 𝕃 (teichmuller p ((x : (PreTilt O p)ˣ) : PreTilt O p) - 1) -
        algebraMap ℚ 𝕃 (1 / 2) *
          algebraMap _ 𝕃 (teichmuller p ((x : (PreTilt O p)ˣ) : PreTilt O p) - 1) ^ 2) ∈ _
  generalize algebraMap _ 𝕃 (teichmuller p ((x : (PreTilt O p)ˣ) : PreTilt O p) - 1) = u at hu ⊢
  have h0 : ((-1 : ℚ) ^ 0 / (((0 : ℕ) : ℚ) + 1)) = 1 := by norm_num
  have h1 : ((-1 : ℚ) ^ 1 / (((1 : ℕ) : ℚ) + 1)) = -(1 / 2) := by norm_num
  have h2 : ((-1 : ℚ) ^ 2 / (((2 : ℕ) : ℚ) + 1)) = 1 / 3 := by norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, map_one,
    map_neg, one_mul, pow_one, neg_mul, ← sub_eq_add_neg, show 1 + 1 = 2 from rfl,
    show 2 + 1 = 3 from rfl, add_sub_cancel_left, smul_eq_mul, Ideal.mul_top]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hu 3)

end DeRhamPeriodRingSanity
