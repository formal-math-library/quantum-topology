import Canon.AlgebraicGeometry.Adic.StructurePresheaf
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.Sheaves.PUnit

noncomputable section

open CategoryTheory Opposite TopologicalSpace Limits Metric Filter Topology

universe u

namespace SheafyHuberPairs

/-- A topological ring with `0 = 1` is terminal in `TopCommRingCat`. -/
def isTerminalOfZeroEqOne (R : TopCommRingCat.{u}) (h : (0 : R) = 1) : IsTerminal R :=
  haveI := subsingleton_of_zero_eq_one h
  IsTerminal.ofUniqueHom
    (fun _ => ⟨⟨⟨⟨fun _ => 0, h⟩, fun _ _ => Subsingleton.elim _ _⟩, rfl,
      fun _ _ => Subsingleton.elim _ _⟩, continuous_const⟩)
    (fun _ _ => Subtype.ext (RingHom.ext fun _ => Subsingleton.elim _ _))

/-- The valuation `|a| = 0` if `φ a = 0` and `|a| = 1` otherwise, for `φ : R → F` to a field. -/
@[instance_reducible]
def kerRel {R F : Type u} [CommRing R] [Field F] (φ : R →+* F) : ValuativeRel R where
  vle a b := φ b = 0 → φ a = 0
  vle_total a b := by
    by_cases h : φ a = 0
    · exact Or.inl fun _ => h
    · exact Or.inr fun h' => absurd h' h
  vle_trans h₁ h₂ h := h₁ (h₂ h)
  vle_add h₁ h₂ h := by rw [map_add, h₁ h, h₂ h, add_zero]
  mul_vle_mul_left h z hz := by
    rw [map_mul] at hz ⊢
    rcases mul_eq_zero.1 hz with h' | h'
    · rw [h h', zero_mul]
    · rw [h', mul_zero]
  vle_mul_cancel h0 h hy := by
    have hz : φ _ ≠ 0 := fun hz => h0 fun _ => hz
    have := h (by rw [map_mul, hy, zero_mul])
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hz
  not_vle_one_zero h := one_ne_zero ((map_one φ).symm.trans (h (map_zero φ)))
  vle_mul_comm h := by rwa [mul_comm]

/-- `kerRel φ` reads `|a| ≤ |b| ↔ (φ b = 0 → φ a = 0)`. -/
theorem kerRel_vle_iff {R F : Type u} [CommRing R] [Field F] (φ : R →+* F) (a b : R) :
    (kerRel φ).vle a b ↔ (φ b = 0 → φ a = 0) :=
  Iff.rfl

section DiscreteRing

variable (A : Type u) [CommRing A] [TopologicalSpace A] [DiscreteTopology A]

/-- The Huber pair `(A, A)` of a discrete commutative ring `A`: ring of definition `A`, ideal of
definition `0`. -/
def discretePair : HuberPair A where
  isHuberRing := ⟨⟨⊤, isOpen_discrete _, ⊥, Submodule.fg_bot, isAdic_iff.2
    ⟨fun _ => isOpen_discrete _, fun s hs => ⟨1, by
      simp only [pow_one, Submodule.bot_coe, Set.singleton_subset_iff]
      exact mem_of_mem_nhds hs⟩⟩⟩⟩
  plus := ⊤
  isRingOfIntegralElements := ⟨isOpen_discrete _,
    isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {x} _ => ⟨⟨x, trivial⟩, rfl⟩⟩,
    fun _ _ U hU => ⟨{0}, (isOpen_discrete _).mem_nhds rfl, fun v hv _ _ => by
      rw [Set.mem_singleton_iff.1 hv, zero_mul]; exact mem_of_mem_nhds hU⟩⟩

/-- The discrete topology on a ring, as a ring topology. -/
def discreteRingTopology (R : Type u) [Ring R] : RingTopology R :=
  letI : TopologicalSpace R := ⊥
  haveI : DiscreteTopology R := ⟨rfl⟩
  { toTopologicalSpace := ⊥, toIsTopologicalRing := inferInstance }

variable {A}

/-- Over a discrete ring every `A(T/s)` is discrete: the discrete ring topology lies in the family
whose infimum is the topology of `A(T/s)`. -/
instance discreteTopology_localizedRing (p : Spa.RationalPresentation A) :
    DiscreteTopology p.AwayRing := by
  refine ⟨le_bot_iff.1 ?_⟩
  have : p.topology ≤ discreteRingTopology (Localization.Away p.s) := by
    let t : TopologicalSpace (Localization.Away p.s) :=
      (discreteRingTopology (Localization.Away p.s)).toTopologicalSpace
    have hd : DiscreteTopology (Localization.Away p.s) := ⟨rfl⟩
    refine sInf_le ⟨fun U hU => ⟨⊥, isOpen_discrete _, ?_⟩, continuous_of_discreteTopology,
      fun t _ U hU => ⟨{0}, (isOpen_discrete _).mem_nhds rfl, fun v hv _ _ => ?_⟩⟩
    · rintro _ rfl; exact mem_of_mem_nhds hU
    · rw [Set.mem_singleton_iff.1 hv, zero_mul]; exact mem_of_mem_nhds hU
  exact this

/-- `A(T/0) = 0`: the localisation at `s = 0` is the zero ring. -/
theorem subsingleton_localizedRing_of_s_eq_zero {R : Type u} [CommRing R] [TopologicalSpace R]
    (p : Spa.RationalPresentation R) (hs : p.s = 0) : Subsingleton p.AwayRing :=
  IsLocalization.subsingleton (M := Submonoid.powers p.s) (S := Localization.Away p.s)
    ⟨1, by change p.s ^ 1 = 0; rw [pow_one, hs]⟩

end DiscreteRing

section DiscreteField

variable (k : Type u) [Field k] [TopologicalSpace k] [DiscreteTopology k]

/-- The trivial valuation of `k`, the point of `Spa(k, k)`. -/
def trivialPoint : Spa (discretePair k) :=
  ⟨kerRel (RingHom.id k), fun _ => isOpen_discrete _, fun _ _ h => absurd h one_ne_zero⟩

variable {k}

/-- Every point of `Spa(k, k)` is the trivial valuation: `|a| ≤ |b| ↔ (b = 0 → a = 0)`. -/
theorem vle_iff (x : Spa (discretePair k)) (a b : k) : x.1.vle a b ↔ (b = 0 → a = 0) := by
  let _ := x.1
  have hle1 (c : k) : c ≤ᵥ 1 := x.2.2 c trivial
  have h1le {c : k} (hc : c ≠ 0) : 1 ≤ᵥ c := by
    have := ValuativeRel.mul_vle_mul_left (hle1 c⁻¹) c
    rwa [inv_mul_cancel₀ hc, one_mul] at this
  constructor
  · intro h hb
    subst hb
    by_contra ha
    exact ValuativeRel.not_vle_one_zero (ValuativeRel.vle_trans (h1le ha) h)
  · intro h
    by_cases hb : b = 0
    · rw [h hb]; exact ValuativeRel.zero_vle _
    · by_cases ha : a = 0
      · rw [ha]; exact ValuativeRel.zero_vle _
      · exact ValuativeRel.vle_trans (hle1 a) (h1le hb)

/-- `Spa(k, k)` is the one point `trivialPoint k`. -/
theorem eq_trivialPoint (x : Spa (discretePair k)) : x = trivialPoint k := by
  obtain ⟨v, hv⟩ := x
  apply Subtype.ext
  have h := vle_iff ⟨v, hv⟩
  cases v
  simp only [trivialPoint, kerRel]
  congr
  funext a b
  exact propext (h a b)

/-- `Spa(k, k)` has at most one point. -/
instance subsingleton_spa_discretePair : Subsingleton (Spa (discretePair k)) :=
  ⟨fun x y => (eq_trivialPoint x).trans (eq_trivialPoint y).symm⟩

/-- The topology of `Spa(k, k)` is indiscrete (it has at most one point). -/
theorem isTop_topology : (TopCat.of (Spa (discretePair k))).str = ⊤ := by
  refine top_unique fun s _ => ?_
  rw [TopologicalSpace.isOpen_top_iff]
  rcases (Set.subsingleton_of_subsingleton (s := s)).eq_empty_or_singleton with h | ⟨x, h⟩
  · exact Or.inl h
  · exact Or.inr (h.trans (Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ rfl))

/-- A presentation `(T, s)` with `U(T/s) = ∅` has `s = 0`. -/
theorem s_eq_zero {p : Spa.RationalPresentation k}
    (hp : Spa.rationalOpen (discretePair k) p.T p.s ⊆ ∅) : p.s = 0 := by
  by_contra hs
  exact hp (show trivialPoint k ∈ _ from
    ⟨fun t _ => (vle_iff _ t p.s).2 fun h => absurd h hs, fun h => hs ((vle_iff _ _ _).1 h rfl)⟩)

/-- `𝒪(∅) = 0`: every `A⟨T/s⟩` with `U(T/s) = ∅` is `A⟨T/0⟩ = 0`. -/
theorem zero_eq_one_structureSections_empty :
    (0 : Spa.structureSections (discretePair k) ∅) = 1 := by
  refine Subtype.ext (funext fun p => ?_)
  have := subsingleton_localizedRing_of_s_eq_zero p.1 (s_eq_zero p.2)
  change UniformSpace.Completion.coeRingHom (0 : p.1.AwayRing) =
    UniformSpace.Completion.coeRingHom 1
  rw [Subsingleton.elim (0 : p.1.AwayRing) 1]

/-- (L2c) The structure presheaf of `Spa(k, k)` is a sheaf: `(discretePair k).IsSheafy`. -/
theorem isSheaf_discretePair : (Spa.structurePresheaf (discretePair k)).IsSheaf :=
  TopCat.Presheaf.isSheaf_of_isTerminal_of_indiscrete isTop_topology _
    (isTerminalOfZeroEqOne _ zero_eq_one_structureSections_empty)

end DiscreteField

section Padic

/-- `‖2‖₂ = 1/2`. -/
theorem norm_two : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
  rw [show ((2 : ℚ_[2])) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]
  norm_num

/-- `ℤ₂ = {|x|₂ ≤ 1}` as a valuation subring of `ℚ₂`. -/
def valuationSubring₂ : ValuationSubring ℚ_[2] :=
  { PadicInt.subring 2 with
    mem_or_inv_mem' := fun a => by
      rcases le_total ‖a‖ 1 with h | h
      · exact Or.inl h
      · exact Or.inr (show ‖a⁻¹‖ ≤ 1 by rw [norm_inv]; exact inv_le_one_of_one_le₀ h) }

/-- `2 ∈ ℤ₂`. -/
def two₂ : PadicInt.subring 2 :=
  ⟨2, by rw [PadicInt.mem_subring_iff, norm_two]; norm_num⟩

/-- `x ∈ (2)ⁿ ↔ ‖x‖₂ ≤ 2⁻ⁿ` in `ℤ₂`. -/
theorem mem_span_two_pow_iff (x : PadicInt.subring 2) (n : ℕ) :
    x ∈ Ideal.span {two₂} ^ n ↔ ‖(x : ℚ_[2])‖ ≤ 2⁻¹ ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    have hc : ‖(c : ℚ_[2])‖ ≤ 1 := c.2
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, norm_mul, norm_pow]
    rw [show ((two₂ : PadicInt.subring 2) : ℚ_[2]) = 2 from rfl, norm_two]
    exact mul_le_of_le_one_right (by positivity) hc
  · intro hx
    have h2 : (2 : ℚ_[2]) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    refine ⟨⟨(x : ℚ_[2]) / 2 ^ n, ?_⟩, Subtype.ext ?_⟩
    · rw [PadicInt.mem_subring_iff, norm_div, norm_pow, norm_two, div_le_one (by positivity)]
      exact hx
    · simp only [Subring.coe_mul, SubmonoidClass.coe_pow]
      rw [show ((two₂ : PadicInt.subring 2) : ℚ_[2]) = 2 from rfl, mul_div_cancel₀ _ h2]

/-- The topology of `ℤ₂` is the `2`-adic one. -/
theorem isAdic_span_two : IsAdic (Ideal.span {two₂}) := by
  rw [isAdic_iff]
  refine ⟨fun n => ?_, fun s hs => ?_⟩
  · have : ((Ideal.span {two₂} ^ n : Ideal (PadicInt.subring 2)) : Set (PadicInt.subring 2)) =
        Subtype.val ⁻¹' closedBall (0 : ℚ_[2]) (2⁻¹ ^ n) := by
      ext x
      simp only [SetLike.mem_coe, mem_span_two_pow_iff, Set.mem_preimage, mem_closedBall,
        dist_zero_right]
    rw [this]
    exact (IsUltrametricDist.isOpen_closedBall _ (by positivity)).preimage continuous_subtype_val
  · rw [nhds_subtype, Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
    refine ⟨n, fun x hx => hts (hεt ?_)⟩
    rw [SetLike.mem_coe, mem_span_two_pow_iff] at hx
    simpa only [mem_ball, ZeroMemClass.coe_zero, dist_zero_right] using hx.trans_lt hn

/-- `ℤ₂` is a ring of definition of `ℚ₂`, with ideal of definition `2ℤ₂`. -/
theorem isRingOfDefinition₂ : (PadicInt.subring 2).IsRingOfDefinition := by
  refine ⟨?_, Ideal.span {two₂}, Submodule.fg_span_singleton _, isAdic_span_two⟩
  have : (PadicInt.subring 2 : Set ℚ_[2]) = closedBall 0 1 := by
    ext x; simp only [SetLike.mem_coe, PadicInt.mem_subring_iff, mem_closedBall, dist_zero_right]
  rw [this]
  exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

/-- The Huber pair `(ℚ₂, ℤ₂)`. -/
def huberPair₂ : HuberPair ℚ_[2] where
  isHuberRing := { exists_isRingOfDefinition := ⟨_, isRingOfDefinition₂⟩ }
  plus := valuationSubring₂.toSubring
  isRingOfIntegralElements := by
    refine ⟨isRingOfDefinition₂.1,
      (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := valuationSubring₂) ℚ_[2]).mp
        inferInstance, fun x hx U hU => ?_⟩
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨ball 0 ε, ball_mem_nhds _ hε, ?_⟩
    rintro v hv _ ⟨n, rfl⟩
    have hx' : ‖x‖ ≤ 1 := hx
    apply hεU
    simp only [mem_ball, dist_zero_right, norm_mul, norm_pow] at hv ⊢
    exact (mul_le_of_le_one_right (norm_nonneg v) (pow_le_one₀ (norm_nonneg x) hx')).trans_lt hv

/-- The valuation `|a| = ‖φ a‖₂`, for `φ : R → ℚ₂`. -/
@[instance_reducible]
def normRel {R : Type u} [CommRing R] (φ : R →+* ℚ_[2]) : ValuativeRel R where
  vle a b := ‖φ a‖ ≤ ‖φ b‖
  vle_total _ _ := le_total _ _
  vle_trans h₁ h₂ := h₁.trans h₂
  vle_add h₁ h₂ := by
    rw [map_add]; exact (Padic.nonarchimedean _ _).trans (max_le h₁ h₂)
  mul_vle_mul_left h z := by
    rw [map_mul, map_mul, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  vle_mul_cancel h0 h := by
    rw [map_mul, map_mul, norm_mul, norm_mul] at h
    rw [map_zero, norm_zero, not_le] at h0
    exact le_of_mul_le_mul_right h h0
  not_vle_one_zero h := by
    rw [map_one, map_zero, norm_one, norm_zero] at h; exact absurd h (by norm_num)
  vle_mul_comm {x y} := by show ‖φ (x * y)‖ ≤ ‖φ (y * x)‖; rw [mul_comm]

/-- `normRel φ` reads `|a| ≤ |b| ↔ ‖φ a‖₂ ≤ ‖φ b‖₂`. -/
theorem normRel_vle_iff {R : Type u} [CommRing R] (φ : R →+* ℚ_[2]) (a b : R) :
    (normRel φ).vle a b ↔ ‖φ a‖ ≤ ‖φ b‖ :=
  Iff.rfl

/-- The `2`-adic point of `Spa(ℚ₂, ℤ₂)`. -/
def padicPoint : Spa huberPair₂ :=
  ⟨normRel (RingHom.id _), fun b => by
    simp only [normRel_vle_iff, RingHom.id_apply, not_le]
    exact isOpen_lt continuous_norm continuous_const,
    fun a ha => by rw [normRel_vle_iff, RingHom.id_apply, RingHom.id_apply, norm_one]; exact ha⟩

/-- Every point of `Spa(ℚ₂, ℤ₂)` is the `2`-adic valuation: a continuous valuation with `|ℤ₂| ≤ 1`
has `|w| < 1` whenever `‖w‖ < 1` (as `wⁿ → 0`), hence `|c| ≤ 1 ↔ ‖c‖ ≤ 1`. -/
theorem vle_iff₂ (x : Spa huberPair₂) (a b : ℚ_[2]) : x.1.vle a b ↔ ‖a‖ ≤ ‖b‖ := by
  let _ := x.1
  have hsmall (w : ℚ_[2]) (hw : ‖w‖ < 1) : ¬ (1 : ℚ_[2]) ≤ᵥ w := by
    intro h
    have hpow (n : ℕ) : (1 : ℚ_[2]) ≤ᵥ w ^ n := by
      induction n with
      | zero => rw [pow_zero]; exact ValuativeRel.vle_refl _
      | succ n ih =>
        rw [pow_succ]
        have := ValuativeRel.mul_vle_mul_left ih w
        rw [one_mul] at this
        exact ValuativeRel.vle_trans h this
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hw).eventually
      ((x.2.1 1).mem_nhds ValuativeRel.not_vle_one_zero)).exists
    exact hn (hpow n)
  have hle1 (c : ℚ_[2]) : c ≤ᵥ 1 ↔ ‖c‖ ≤ 1 := by
    refine ⟨fun h => ?_, fun h => x.2.2 c h⟩
    by_contra hc
    rw [not_le] at hc
    have hc0 : c ≠ 0 := by rintro rfl; rw [norm_zero] at hc; exact absurd hc (by norm_num)
    have := ValuativeRel.mul_vle_mul_left h c⁻¹
    rw [mul_inv_cancel₀ hc0, one_mul] at this
    exact hsmall c⁻¹ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc) this
  by_cases hb : b = 0
  · subst hb
    rw [norm_zero, norm_le_zero_iff]
    refine ⟨fun h => ?_, fun h => h ▸ ValuativeRel.vle_refl _⟩
    by_contra ha
    have := ValuativeRel.mul_vle_mul_left h a⁻¹
    rw [mul_inv_cancel₀ ha, zero_mul] at this
    exact ValuativeRel.not_vle_one_zero this
  · have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
    rw [← div_le_one hb', ← norm_div, ← hle1]
    constructor
    · intro h
      have := ValuativeRel.mul_vle_mul_left h b⁻¹
      rwa [mul_inv_cancel₀ hb, ← div_eq_mul_inv] at this
    · intro h
      have := ValuativeRel.mul_vle_mul_left h b
      rwa [div_mul_cancel₀ _ hb, one_mul] at this

/-- `Spa(ℚ₂, ℤ₂)` is the one point `padicPoint`. -/
theorem eq_padicPoint (x : Spa huberPair₂) : x = padicPoint := by
  obtain ⟨v, hv⟩ := x
  apply Subtype.ext
  have h := vle_iff₂ ⟨v, hv⟩
  cases v
  simp only [padicPoint, normRel]
  congr
  funext a b
  exact propext (h a b)

/-- `Spa(ℚ₂, ℤ₂)` has at most one point. -/
instance subsingleton_spa₂ : Subsingleton (Spa huberPair₂) :=
  ⟨fun x y => (eq_padicPoint x).trans (eq_padicPoint y).symm⟩

/-- The topology of `Spa(ℚ₂, ℤ₂)` is indiscrete (it has at most one point). -/
theorem isTop_topology₂ : (TopCat.of (Spa huberPair₂)).str = ⊤ := by
  refine top_unique fun s _ => ?_
  rw [TopologicalSpace.isOpen_top_iff]
  rcases (Set.subsingleton_of_subsingleton (s := s)).eq_empty_or_singleton with h | ⟨x, h⟩
  · exact Or.inl h
  · exact Or.inr (h.trans (Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ rfl))

/-- If `‖s‖ < ‖t‖` for some `t ∈ T`, then `1` lies in every neighbourhood of `0` in `A(T/s)`:
`(s/t)ⁿ → 0` and the powers of `t/s` are bounded, and `(s/t)ⁿ (t/s)ⁿ = 1`. -/
theorem one_specializes_zero {p : Spa.RationalPresentation ℚ_[2]} {t : ℚ_[2]} (ht : t ∈ p.T)
    (hst : ‖p.s‖ < ‖t‖) : (1 : p.AwayRing) ⤳ 0 := by
  rw [specializes_iff_pure]
  show pure 1 ≤ @nhds _ (sInf (RingTopology.toTopologicalSpace '' _)) 0
  rw [nhds_sInf]
  refine le_iInf₂ fun _ hτ => ?_
  obtain ⟨τ, ⟨-, hcont, hpb⟩, rfl⟩ := hτ
  let : TopologicalSpace (Localization.Away p.s) := τ.toTopologicalSpace
  show pure (1 : Localization.Away p.s) ≤ 𝓝 0
  intro W hW
  rw [Filter.mem_pure]
  have ht0 : t ≠ 0 := fun h => by rw [h, norm_zero] at hst; exact (norm_nonneg _).not_gt hst
  obtain ⟨V, hV, hVW⟩ := hpb t ht W hW
  have hlt : ‖p.s * t⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one (norm_pos_iff.2 ht0)]; exact hst
  have htend := (hcont.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt)
  rw [map_zero] at htend
  obtain ⟨n, hn⟩ := (htend.eventually hV).exists
  have key := hVW _ hn _ ⟨n, rfl⟩
  simp only [Function.comp_apply, map_pow, ← mul_pow] at key
  rwa [IsLocalization.mul_mk'_eq_mk'_of_mul, mul_assoc, inv_mul_cancel₀ ht0, mul_one,
    IsLocalization.mk'_self, one_pow] at key

/-- A presentation `(T, s)` with `U(T/s) = ∅` has `s = 0` or `‖s‖ < ‖t‖` for some `t ∈ T`. -/
theorem s_eq_zero_or₂ {p : Spa.RationalPresentation ℚ_[2]}
    (hp : Spa.rationalOpen huberPair₂ p.T p.s ⊆ ∅) : p.s = 0 ∨ ∃ t ∈ p.T, ‖p.s‖ < ‖t‖ := by
  by_contra h
  push Not at h
  exact hp (show padicPoint ∈ _ from
    ⟨fun t ht => (vle_iff₂ _ t p.s).2 (h.2 t ht),
      fun hs => h.1 (norm_le_zero_iff.1 ((vle_iff₂ _ _ _).1 hs |>.trans_eq norm_zero))⟩)

/-- `𝒪(∅) = 0` on `Spa(ℚ₂, ℤ₂)`. -/
theorem zero_eq_one_structureSections_empty₂ :
    (0 : Spa.structureSections huberPair₂ ∅) = 1 := by
  refine Subtype.ext (funext fun p => ?_)
  change UniformSpace.Completion.coeRingHom (0 : p.1.AwayRing) =
    UniformSpace.Completion.coeRingHom 1
  rcases s_eq_zero_or₂ p.2 with hs | ⟨t, ht, hst⟩
  · have := subsingleton_localizedRing_of_s_eq_zero p.1 hs
    rw [Subsingleton.elim (0 : p.1.AwayRing) 1]
  · exact ((one_specializes_zero ht hst).map
      (UniformSpace.Completion.continuous_coe _)).eq.symm

/-- (L2c) `(ℚ₂, ℤ₂)` is sheafy: `huberPair₂.IsSheafy`. -/
theorem isSheaf₂ : (Spa.structurePresheaf huberPair₂).IsSheaf :=
  TopCat.Presheaf.isSheaf_of_isTerminal_of_indiscrete isTop_topology₂ _
    (isTerminalOfZeroEqOne _ zero_eq_one_structureSections_empty₂)

end Padic

end SheafyHuberPairs
