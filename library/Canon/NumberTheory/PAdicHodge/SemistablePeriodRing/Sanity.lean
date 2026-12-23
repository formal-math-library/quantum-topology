import Canon.Lemmas.ComplementaryLemmas.PeriodRings.AffineExample
import Canon.Lemmas.ComplementaryLemmas.PeriodRings.CompleteValuation
import Canon.NumberTheory.PAdicHodge.SemistablePeriodRing
import Mathlib.RepresentationTheory.Invariants

open Polynomial TensorProduct PAdicHodge

noncomputable section

namespace SemistablePeriodRingSanity

open ComplementaryLemmas.PeriodExample

variable (p : ℕ) [Fact p.Prime]

/-- The trivial representation of `G` on `ℚ_p`. -/
def trivRep (G : Type) [Group G] : Representation ℚ_[p] G ℚ_[p] := 1

/-- The sign character of `ℤˣ` on `ℚ_p`. -/
def sign : Representation ℚ_[p] ℤˣ ℚ_[p] where
  toFun u := ((u : ℤ) : ℚ_[p]) • LinearMap.id
  map_one' := by
    ext
    simp
  map_mul' u w := by
    ext
    simp [mul_comm]

/-- The Galois group `Gal(ℚ_p/ℚ_p)`. -/
abbrev Gal := ℚ_[p] ≃ₐ[ℚ_[p]] ℚ_[p]

/-- The group of the signs and the affine maps `x ↦ a x + c` of `ℤ_p`. -/
abbrev Aff := SignedAffine p

/-- The discrete topology on `Aff`. -/
@[instance_reducible]
def affTopology : TopologicalSpace (Aff p) := ⊥

/-- `Aff` acting trivially on `K̄ = ℚ_p` (through the trivial map to `Gal(ℚ_p/ℚ_p)`). -/
abbrev affTrivAction : MulSemiringAction (Aff p) ℚ_[p] :=
  MulSemiringAction.compHom ℚ_[p] (1 : Aff p →* Gal p)

attribute [local instance] affTopology affTrivAction

/-- The period data `B_cris = ℚ_p((t))`, `B_dR = ℚ_p(s)((t))` over `ℚ_p`, with `t ↦ a t` and
`s t ↦ s t + c t` for the affine map `x ↦ a x + c`. -/
def toyData : PeriodData p ℚ_[p] ℚ_[p] ℚ_[p] (Aff p) (Cris p) (DR p) where
  act := act p
  act_one := act_one p
  act_mul := act_mul p
  mem_range_iff_forall_act b :=
    ⟨fun ⟨a, ha⟩ g ↦ ha ▸ (act p g).commutes a, fun h ↦ exists_algebraMap_eq_of_act p (h _)⟩
  sigma := RingHom.id ℚ_[p]
  frobenius := frobenius p
  frobenius_algebraMap a := AlgHom.commutes _ a
  frobenius_injective := RingHom.injective _
  frobenius_act := frobenius_act p
  character :=
    { toFun := SignedAffine.scale
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  period := Units.mk0 (line p 1) (line_ne_zero p one_ne_zero)
  act_period g := by
    rw [Units.val_mk0, act_line, algebraMap_mul_line]
    rfl
  frobenius_period := by
    rw [Units.val_mk0, frobenius_line, ← map_natCast (algebraMap ℚ_[p] (Cris p)),
      algebraMap_mul_line]
  cocycle g := line p (g.shift : ℚ_[p])
  cocycle_mul g h := by
    rw [act_line, line_add, SignedAffine.mul_shift, PadicInt.coe_add, PadicInt.coe_mul]
    rfl
  frobenius_cocycle g := by
    rw [frobenius_line, ← map_natCast (algebraMap ℚ_[p] (Cris p)), algebraMap_mul_line]
  cocycle_not_coboundary c := by
    refine ⟨SignedAffine.translation p 1, ?_⟩
    rw [act_of_scaleQ_eq_one p (SignedAffine.scaleQ_translation p 1), AlgHom.id_apply, sub_self]
    exact line_ne_zero p (by simp [SignedAffine.translation])
  actDR := actDR p
  actDR_one := actDR_one p
  actDR_mul := actDR_mul p
  actDR_algebraMap_bcris := actDR_algebraMap_cris p
  actDR_algebraMap_kbar := actDR_algebraMap p
  mem_range_iff_forall_actDR x :=
    ⟨fun ⟨a, ha⟩ g ↦ ha ▸ actDR_algebraMap p g a, exists_algebraMap_eq_of_actDR p⟩
  ord := ord p
  ord_period := ord_line p one_ne_zero
  ord_algebraMap_nonneg := ord_algebraMap_nonneg p
  ord_algebraMap_kbar_nonneg := ord_algebraMap_nonneg p
  ord_actDR := ord_actDR p
  exists_sum := exists_sum_DR p
  logQuot := log p
  actDR_logQuot := actDR_log p
  one_le_ord_logQuot := (ord_log p).ge
  transcendental_logQuot := transcendental_log p

section PeriodData

variable {Kbar : Type*} [NormedField Kbar] {K₀ K : Type*} [Field K₀] [Field K] {G : Type}
  [Group G] [MulSemiringAction G Kbar] {Bcris BdR : Type*} [CommRing Bcris] [Field BdR]
  [Algebra K₀ Bcris] [Algebra ℚ_[p] Bcris] [Algebra K BdR] [Algebra Bcris BdR] [Algebra Kbar BdR]
  (P : PeriodData p K₀ K Kbar G Bcris BdR)

/-- `v_dR(t^i) = i`. -/
theorem ord_period_zpow (i : ℤ) :
    P.ord (algebraMap Bcris BdR (P.period ^ i : Bcrisˣ)) = i := by
  have h := Units.val_zpow_eq_zpow_val (Units.map (algebraMap Bcris BdR : Bcris →* BdR) P.period) i
  rw [← _root_.map_zpow] at h
  exact (congrArg P.ord h).trans (ComplementaryLemmas.CompleteValuation.map_zpow P.ord_period i)

/-- `Fil^i B_dR = t^i B_dR⁺`, `B_dR⁺ = Fil⁰ B_dR`. -/
theorem mem_fil_iff_exists (i : ℤ) (x : BdR) :
    x ∈ P.fil i ↔ ∃ y ∈ P.fil 0, x = algebraMap Bcris BdR (P.period ^ i : Bcrisˣ) * y := by
  constructor
  · intro hx
    refine ⟨algebraMap Bcris BdR (P.period ^ (-i) : Bcrisˣ) * x, ?_, ?_⟩
    · rw [PeriodData.mem_fil, AddValuation.map_mul, ord_period_zpow]
      refine le_trans ?_ (add_le_add_right (P.mem_fil.1 hx) _)
      rw [← WithTop.coe_add, neg_add_cancel]
    · rw [← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
        Units.val_one, map_one, one_mul]
  · rintro ⟨y, hy, rfl⟩
    rw [PeriodData.mem_fil, AddValuation.map_mul, ord_period_zpow]
    exact le_add_of_nonneg_right hy

/-- `b ⊗ 1 ∈ Fil^i B_dR ⊗ ℚ_p` if and only if `b ∈ Fil^i B_dR`. -/
theorem tmul_one_mem_span_fil_iff [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR]
    (i : ℤ) (b : BdR) :
    b ⊗ₜ[ℚ_[p]] (1 : ℚ_[p]) ∈ Submodule.span K {x | ∃ b ∈ P.fil i, ∃ w : ℚ_[p], x = b ⊗ₜ[ℚ_[p]] w} ↔
      b ∈ P.fil i := by
  refine ⟨fun h ↦ ?_, fun h ↦ Submodule.subset_span ⟨b, h, 1, rfl⟩⟩
  have hle : Submodule.span K {x | ∃ b ∈ P.fil i, ∃ w : ℚ_[p], x = b ⊗ₜ[ℚ_[p]] w} ≤
      (P.fil i).comap (AlgebraTensorModule.rid ℚ_[p] K BdR).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, hb, w, rfl⟩
    simpa using Submodule.smul_of_tower_mem (P.fil i) w hb
  simpa using hle h

/-- `v_dR` is `0` on `K^×`. -/
theorem ord_algebraMap {a : K} (ha : a ≠ 0) : P.ord (algebraMap K BdR a) = 0 := by
  refine le_antisymm ?_ (P.ord_algebraMap_nonneg a)
  have h := P.ord.map_mul (algebraMap K BdR a) (algebraMap K BdR a⁻¹)
  rw [← map_mul, mul_inv_cancel₀ ha, map_one, AddValuation.map_one] at h
  exact h ▸ le_add_of_nonneg_right (P.ord_algebraMap_nonneg a⁻¹)

theorem ord_two : P.ord 2 = 0 := by
  have h : (2 : BdR) ≠ 0 := by
    have := (_root_.map_ne_zero ((algebraMap Bcris BdR).comp (algebraMap ℚ_[p] Bcris))).2
      two_ne_zero
    rwa [map_ofNat] at this
  rw [← map_ofNat (algebraMap K BdR) 2] at h ⊢
  exact ord_algebraMap p P ((_root_.map_ne_zero _).1 h)

/-- The valuation `v_dR`, hence the filtration, is determined by the field `B_dR`. -/
theorem ord_eq (Q : PeriodData p K₀ K Kbar G Bcris BdR) : P.ord = Q.ord :=
  ComplementaryLemmas.CompleteValuation.eq_of_isComplete P.exists_sum Q.exists_sum (ord_two p P)
    (ord_two p Q) P.ord_period Q.ord_period

/-- `ℓ = log([p̃]/p)` is determined by its cocycle and `v_dR(ℓ) ≥ 1`. -/
theorem eq_logQuot {x : BdR} (h1 : 1 ≤ P.ord x)
    (hx : ∀ g, P.actDR g x = x + algebraMap Bcris BdR (P.cocycle g)) : x = P.logQuot := by
  obtain ⟨a, ha⟩ := (P.mem_range_iff_forall_actDR (x - P.logQuot)).2 fun g ↦ by
    rw [map_sub, hx, P.actDR_logQuot, add_sub_add_right_eq_sub]
  have h := P.ord.map_le_sub h1 P.one_le_ord_logQuot
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [map_zero] at ha
    exact sub_eq_zero.1 ha.symm
  · rw [← ha, ord_algebraMap p P ha0] at h
    exact absurd h (not_le.2 zero_lt_one)

variable [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR]
  [Algebra.IsAlgebraic K₀ K]

/-- `ι_log : B_st → B_dR` is injective. -/
theorem logEmbedding_injective [NormedAlgebra ℚ_[p] Kbar] (log : GaloisLogarithm p Kbar G) :
    Function.Injective (Bst.logEmbedding p log P.logQuot : Bst Bcris →ₐ[Bcris] BdR) := by
  obtain ⟨a, ha⟩ := (P.mem_range_iff_forall_actDR (algebraMap Kbar BdR (log.toFun p))).2 fun g ↦ by
    rw [P.actDR_algebraMap_kbar, ← log.map_smul,
      show g • (p : Kbar) = p from map_natCast (MulSemiringAction.toRingHom G Kbar g) p]
  have hinj : Function.Injective (algebraMap Bcris BdR) :=
    (injective_iff_map_eq_zero _).2 fun b hb ↦ C_eq_zero.1
      (transcendental_iff.1 P.transcendental_logQuot (C b) (by rw [aeval_C, hb]))
  have : IsDomain Bcris := hinj.isDomain (algebraMap Bcris BdR)
  have h : IsAlgebraic Bcris (algebraMap Kbar BdR (log.toFun p)) := by
    rw [← ha]
    have := (Algebra.IsAlgebraic.isAlgebraic (R := K₀) a).algebraMap (A := BdR)
    exact this.extendScalars (algebraMap K₀ Bcris).injective
  refine transcendental_iff_injective.1 fun h' ↦ P.transcendental_logQuot ?_
  have := h'.sub h
  rwa [add_sub_cancel_right] at this

end PeriodData

section Choice

variable {Kbar : Type*} [NormedField Kbar] [NormedAlgebra ℚ_[p] Kbar] {Bcris : Type*}
  [CommRing Bcris] [Algebra ℚ_[p] Bcris]

/-- `N_v(u) = −v(p)`: the sign and the normalisation of the monodromy. -/
theorem monodromy_X (v : KbarValuation p Kbar) :
    Bst.monodromy p v (X : Bst Bcris) =
      -C (algebraMap ℚ_[p] Bcris ((v.toAddValuation (p : Kbar)).untopD 0 : ℚ)) := by
  simp only [Bst.monodromy, LinearMap.smul_apply, derivative_X, smul_eq_C_mul, mul_one, map_neg]

/-- Every admissible valuation has `v(p) > 0` (the trivial valuation is excluded). -/
theorem valuation_p_pos (v : KbarValuation p Kbar) : 0 < v.toAddValuation (p : Kbar) := by
  have hp : ‖(p : Kbar)‖ = ‖(p : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] Kbar), norm_algebraMap']
  have hp1 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have hp0 : 0 < ‖(p : ℚ_[p])‖ :=
    norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hpne : (p : Kbar) ≠ 0 := norm_pos_iff.1 (hp ▸ hp0)
  have ha : 0 ≤ v.toAddValuation (p : Kbar) := (v.nonneg_iff _).2 (by rw [hp]; exact hp1.le)
  have hb : ¬ 0 ≤ v.toAddValuation (p : Kbar)⁻¹ := fun h ↦ by
    have h' := (v.nonneg_iff _).1 h
    rw [norm_inv, hp] at h'
    exact absurd ((one_lt_inv₀ hp0).2 hp1) (not_lt.2 h')
  have hsum : v.toAddValuation (p : Kbar) + v.toAddValuation (p : Kbar)⁻¹ = 0 := by
    rw [← AddValuation.map_mul, mul_inv_cancel₀ hpne, AddValuation.map_one]
  refine lt_of_le_of_ne ha fun h ↦ hb ?_
  rw [← h, zero_add] at hsum
  exact hsum.ge

/-- Units of `𝒪_K̄` (`‖x‖ = 1`) have valuation `0`. -/
theorem valuation_eq_zero_of_norm_eq_one (v : KbarValuation p Kbar) {x : Kbar} (hx : ‖x‖ = 1) :
    v.toAddValuation x = 0 := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)
  have ha : 0 ≤ v.toAddValuation x := (v.nonneg_iff _).2 hx.le
  have hb : 0 ≤ v.toAddValuation x⁻¹ := (v.nonneg_iff _).2 (by rw [norm_inv, hx, inv_one])
  have hsum : v.toAddValuation x + v.toAddValuation x⁻¹ = 0 := by
    rw [← AddValuation.map_mul, mul_inv_cancel₀ hx0, AddValuation.map_one]
  exact le_antisymm (hsum ▸ le_add_of_nonneg_right hb) ha

variable {G : Type} [Group G] [MulSemiringAction G Kbar]

/-- A Galois logarithm is a homomorphism: `log 1 = 0`. -/
theorem galoisLogarithm_one (log : GaloisLogarithm p Kbar G) : log.toFun 1 = 0 := by
  have h := log.map_mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  simpa using h

/-- `log x⁻¹ = −log x` on `K̄^×`. -/
theorem galoisLogarithm_inv (log : GaloisLogarithm p Kbar G) {x : Kbar} (hx : x ≠ 0) :
    log.toFun x⁻¹ = -log.toFun x := by
  have h := log.map_mul x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, galoisLogarithm_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- `log xⁿ = n log x` on `K̄^×`. -/
theorem galoisLogarithm_pow (log : GaloisLogarithm p Kbar G) {x : Kbar} (hx : x ≠ 0) (n : ℕ) :
    log.toFun (x ^ n) = n • log.toFun x := by
  induction n with
  | zero => simp [galoisLogarithm_one]
  | succ n ih => rw [pow_succ, log.map_mul _ _ (pow_ne_zero n hx) hx, ih, succ_nsmul]

variable {BdR : Type*} [Field BdR] [Algebra Bcris BdR] [Algebra Kbar BdR]

omit [Algebra ℚ_[p] Bcris] in
/-- `ι_log(u) = ℓ + log p`: the embedding depends on the chosen `log p`. -/
theorem embedding_X (log : GaloisLogarithm p Kbar G) (ℓ : BdR) :
    Bst.logEmbedding p log ℓ (X : Bst Bcris) = ℓ + algebraMap Kbar BdR (log.toFun p) := by
  simp only [Bst.logEmbedding, aeval_X]

omit [Algebra ℚ_[p] Bcris] in
/-- `ι_log` is the structure map on `B_cris ⊆ B_st`. -/
theorem embedding_C (log : GaloisLogarithm p Kbar G) (ℓ : BdR) (b : Bcris) :
    Bst.logEmbedding p log ℓ (C b : Bst Bcris) = algebraMap Bcris BdR b := by
  simp only [Bst.logEmbedding, aeval_C]

end Choice

section Bst

variable {Kbar : Type*} [NormedField Kbar] {K₀ K : Type*} [Field K₀] [Field K] {G : Type}
  [Group G] [MulSemiringAction G Kbar] {Bcris BdR : Type*} [CommRing Bcris] [Field BdR]
  [Algebra K₀ Bcris] [Algebra ℚ_[p] Bcris] [Algebra K BdR] [Algebra Bcris BdR] [Algebra Kbar BdR]

/-- `κ(1) = 0`, from the cocycle law. -/
theorem cocycle_one (P : PeriodData p K₀ K Kbar G Bcris BdR) : P.cocycle 1 = 0 := by
  have h := P.cocycle_mul 1 1
  rw [one_mul, P.act_one] at h
  simpa using h

/-- The identity of `G` acts trivially on `B_st`. -/
theorem bstAction_one (P : PeriodData p K₀ K Kbar G Bcris BdR) :
    P.bstAction p 1 = AlgHom.id K₀ (Bst Bcris) := by
  unfold PeriodData.bstAction
  apply Polynomial.algHom_ext'
  · ext b; simp [P.act_one]
  · simp [cocycle_one]

/-- `g ↦ bstAction g` is an action (uses the cocycle law). -/
theorem bstAction_mul (P : PeriodData p K₀ K Kbar G Bcris BdR) (g h : G) :
    P.bstAction p (g * h) = (P.bstAction p g).comp (P.bstAction p h) := by
  unfold PeriodData.bstAction
  apply Polynomial.algHom_ext'
  · ext b; simp [P.act_mul]
  · simp [P.cocycle_mul]; ring

/-- `φ(u) = p u` on `B_st`. -/
theorem bstFrobenius_X (P : PeriodData p K₀ K Kbar G Bcris BdR) :
    P.bstFrobenius p (X : Bst Bcris) = C (p : Bcris) * X := by
  simp [PeriodData.bstFrobenius, Polynomial.coe_mapAlgHom]

/-- `φ` on `B_st` extends `φ` on `B_cris`. -/
theorem bstFrobenius_C (P : PeriodData p K₀ K Kbar G Bcris BdR) (b : Bcris) :
    P.bstFrobenius p (C b) = C (P.frobenius b) := by
  simp [PeriodData.bstFrobenius, Polynomial.coe_mapAlgHom]

/-- `φ` commutes with `G` on `B_st` (uses `φ ∘ g = g ∘ φ` on `B_cris` and `φ(κ(g)) = p κ(g)`). -/
theorem bstFrobenius_bstAction [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris]
    (P : PeriodData p K₀ K Kbar G Bcris BdR) (g : G) (x : Bst Bcris) :
    P.bstFrobenius p (P.bstAction p g x) = P.bstAction p g (P.bstFrobenius p x) := by
  have h : (P.bstFrobenius p).comp ((P.bstAction p g).restrictScalars ℚ_[p]) =
      ((P.bstAction p g).restrictScalars ℚ_[p]).comp (P.bstFrobenius p) := by
    apply Polynomial.algHom_ext'
    · ext b
      simp [PeriodData.bstFrobenius, PeriodData.bstAction, Polynomial.coe_mapAlgHom,
        P.frobenius_act]
    · simp [PeriodData.bstFrobenius, PeriodData.bstAction, Polynomial.coe_mapAlgHom,
        P.frobenius_cocycle]
      ring
  exact AlgHom.congr_fun h x

variable [NormedAlgebra ℚ_[p] Kbar]

/-- `N φ = p φ N` on `B_st`. -/
theorem monodromy_bstFrobenius (v : KbarValuation p Kbar) (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (x : Bst Bcris) :
    Bst.monodromy p v (P.bstFrobenius p x) =
      (p : Bst Bcris) * P.bstFrobenius p (Bst.monodromy p v x) := by
  unfold Bst.monodromy PeriodData.bstFrobenius
  simp only [LinearMap.smul_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Polynomial.coe_mapAlgHom]
  set c := -(algebraMap ℚ_[p] Bcris) ((WithTop.untopD 0 (v.toAddValuation p) : ℚ) : ℚ_[p])
    with hcdef
  have hc : P.frobenius c = c := by
    rw [hcdef]; simp
  rw [← Polynomial.comp_eq_aeval, ← Polynomial.comp_eq_aeval]
  simp [Polynomial.derivative_comp, Polynomial.derivative_map, hc, Polynomial.smul_eq_C_mul]
  ring

theorem logEmbedding_equivariant (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (log : GaloisLogarithm p Kbar G) (g : G) (x : Bst Bcris) :
    P.actDR g (Bst.logEmbedding p log P.logQuot x) =
      Bst.logEmbedding p log P.logQuot (P.bstAction p g x) := by
  have hp : g • (p : Kbar) = p := by
    exact map_natCast (MulSemiringAction.toRingHom G Kbar g) p
  have h : (P.actDR g).comp (Bst.logEmbedding p log P.logQuot).toRingHom =
      ((Bst.logEmbedding p log P.logQuot).toRingHom).comp (P.bstAction p g).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro b
      simp [Bst.logEmbedding, PeriodData.bstAction, Polynomial.coe_mapAlgHom,
        P.actDR_algebraMap_bcris]
    · simp [Bst.logEmbedding, PeriodData.bstAction, Polynomial.coe_mapAlgHom,
        P.actDR_logQuot, P.actDR_algebraMap_kbar]
      rw [← log.map_smul, hp]
      abel
  exact RingHom.congr_fun h x

end Bst

section Invariants

variable {G : Type} [Group G] {K₀ : Type*} [Field K₀] [Algebra ℚ_[p] K₀] {B : Type*} [CommRing B]
  [Algebra K₀ B] [Algebra ℚ_[p] B] [IsScalarTower ℚ_[p] K₀ B] {V : Type*} [AddCommGroup V]
  [Module ℚ_[p] V]

/-- The `K₀`-representation `g ↦ act g ⊗ ρ g` of `G` on `B ⊗_{ℚ_p} V`. -/
def tensorRep (act : G →* (B →ₐ[K₀] B)) (ρ : Representation ℚ_[p] G V) :
    Representation K₀ G (B ⊗[ℚ_[p]] V) where
  toFun g := AlgebraTensorModule.map (act g).toLinearMap (ρ g)
  map_one' := by
    ext b v
    simp
  map_mul' g h := by
    ext b v
    simp

/-- `D_B(V)` is Mathlib's `Representation.invariants` of `B ⊗ V` under `g ⊗ g`. -/
theorem invariants_eq_representationInvariants (act : G →* (B →ₐ[K₀] B))
    (ρ : Representation ℚ_[p] G V) :
    PeriodData.invariants p act ρ = (tensorRep p act ρ).invariants := by
  ext x
  simp [PeriodData.invariants, tensorRep]

/-- A character `ρ` is not `B`-admissible if some `g` acts trivially on `B` and by `-1` on `ℚ_p`
(`D_B = 0`, `α_B` not onto). -/
theorem not_isAdmissible_of_neg [Nontrivial B] (act : G → B →ₐ[K₀] B)
    (ρ : Representation ℚ_[p] G ℚ_[p]) {g : G} (hact : ∀ b, act g b = b) (hρ : ∀ x, ρ g x = -x) :
    ¬ IsAdmissible p act ρ := by
  intro h
  have hneg : ∀ y : B ⊗[ℚ_[p]] ℚ_[p],
      AlgebraTensorModule.map (act g).toLinearMap (ρ g) y = -y := fun y ↦ by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b w => simp [hρ, hact, tmul_neg]
    | add y z hy hz => rw [map_add, hy, hz, neg_add]
  have hD : ∀ d : PeriodData.invariants p act ρ, (d : B ⊗[ℚ_[p]] ℚ_[p]) = 0 := fun d ↦ by
    have hd := d.2
    simp only [PeriodData.invariants, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_coe,
      id_eq] at hd
    have h2 := hd g
    rw [hneg] at h2
    have h3 : (2 : ℚ_[p]) • (d : B ⊗[ℚ_[p]] ℚ_[p]) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h2]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have h0 : ∀ z, (PeriodData.invariants p act ρ).subtype.liftBaseChange B z = 0 :=
    fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul b d => simp [LinearMap.liftBaseChange_tmul, hD]
      | add y z hy hz => rw [map_add, hy, hz, add_zero]
  obtain ⟨z, hz⟩ := h.2 ((1 : B) ⊗ₜ (1 : ℚ_[p]))
  rw [h0] at hz
  have h4 := congrArg (TensorProduct.rid ℚ_[p] B) hz
  simp at h4

/-- With trivial `B`-action, the sign character is not `B`-admissible. -/
theorem not_isAdmissible_sign {B : Type*} [CommRing B] [Nontrivial B] [Algebra ℚ_[p] B]
    (act : ℤˣ → B →ₐ[ℚ_[p]] B) (hact : ∀ g b, act g b = b) :
    ¬ IsAdmissible p act (sign p) :=
  not_isAdmissible_of_neg p act _ (hact (-1)) fun x ↦ by simp [sign]

/-- The zero representation is `B`-admissible for every `B`. -/
theorem isAdmissible_zero (act : G → B →ₐ[K₀] B) :
    IsAdmissible p act (Representation.trivial ℚ_[p] G PUnit) := by
  have : Subsingleton (PeriodData.invariants p act (Representation.trivial ℚ_[p] G PUnit)) :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- `D(id) = id`. -/
theorem invariantsMap_id (act : G → B →ₐ[K₀] B) (ρ : Representation ℚ_[p] G V) :
    invariantsMap p act (ρ := ρ) (σ := ρ) LinearMap.id (fun _ ↦ rfl) = LinearMap.id := by
  ext x
  simp [invariantsMap, AlgebraTensorModule.map_id]

/-- `D(g ∘ f) = D(g) ∘ D(f)`. -/
theorem invariantsMap_comp {U W : Type*} [AddCommGroup U] [Module ℚ_[p] U] [AddCommGroup W]
    [Module ℚ_[p] W] (act : G → B →ₐ[K₀] B) {ρ : Representation ℚ_[p] G U}
    {σ : Representation ℚ_[p] G V} {τ : Representation ℚ_[p] G W} (f : U →ₗ[ℚ_[p]] V)
    (g : V →ₗ[ℚ_[p]] W) (hf : ∀ h : G, f ∘ₗ ρ h = σ h ∘ₗ f)
    (hg : ∀ h : G, g ∘ₗ σ h = τ h ∘ₗ g) :
    invariantsMap p act (g ∘ₗ f)
        (fun h ↦ by rw [LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, hg]; rfl) =
      invariantsMap p act g hg ∘ₗ invariantsMap p act f hf := by
  ext x
  unfold invariantsMap
  change _ = (AlgebraTensorModule.map LinearMap.id g ∘ₗ AlgebraTensorModule.map LinearMap.id f) x.1
  rw [← AlgebraTensorModule.map_comp]
  rfl

end Invariants

section Generic

variable {Kbar : Type*} [NormedField Kbar] {K₀ K : Type*} [Field K₀] [Field K] {G : Type}
  [Group G] [MulSemiringAction G Kbar] {Bcris BdR : Type*} [CommRing Bcris] [Field BdR]
  [Algebra K₀ Bcris] [Algebra ℚ_[p] Bcris] [Algebra K BdR] [Algebra Bcris BdR] [Algebra Kbar BdR]
  [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]

/-- `g ↦ bstAction g` as a monoid homomorphism. -/
def bstActionHom (P : PeriodData p K₀ K Kbar G Bcris BdR) : G →* (Bst Bcris →ₐ[K₀] Bst Bcris) where
  toFun := P.bstAction p
  map_one' := bstAction_one p P
  map_mul' := bstAction_mul p P

/-- `D_st(V)` is `Representation.invariants` for the action `g ↦ bstAction g ⊗ ρ g`. -/
theorem dst_eq_representationInvariants (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (ρ : Representation ℚ_[p] G V) :
    PeriodData.invariants p (P.bstAction p) ρ = (tensorRep p (bstActionHom p P) ρ).invariants := by
  ext x
  simp [PeriodData.invariants, tensorRep, bstActionHom]

/-- `u ⊗ 1 ∉ D_st(ℚ_p)` as soon as some `κ(g) ≠ 0` (`g(u) = u + κ(g)`). -/
theorem X_tmul_one_not_mem_dst (P : PeriodData p K₀ K Kbar G Bcris BdR) (g : G)
    (hg : P.cocycle g ≠ 0) :
    (X ⊗ₜ[ℚ_[p]] (1 : ℚ_[p]) : Bst Bcris ⊗[ℚ_[p]] ℚ_[p]) ∉
      PeriodData.invariants p (P.bstAction p) (trivRep p G) := by
  intro h
  simp only [PeriodData.invariants, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_coe,
    id_eq] at h
  have h1 := congrArg (TensorProduct.rid ℚ_[p] (Bst Bcris)) (h g)
  simp [PeriodData.bstAction, trivRep] at h1
  exact hg h1

variable (K₀) in
/-- `B_cris ⊗ V → B_st ⊗ V`, induced by `B_cris ⊆ B_st`. -/
def incl : Bcris ⊗[ℚ_[p]] V →ₗ[K₀] Bst Bcris ⊗[ℚ_[p]] V :=
  AlgebraTensorModule.map (IsScalarTower.toAlgHom K₀ Bcris (Bst Bcris)).toLinearMap LinearMap.id

/-- `D_cris(V) ⊆ D_st(V)`, and `N` vanishes on it. -/
theorem dcris_subset_dst [NormedAlgebra ℚ_[p] Kbar] (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (v : KbarValuation p Kbar) (ρ : Representation ℚ_[p] G V) (x : Bcris ⊗[ℚ_[p]] V)
    (hx : x ∈ PeriodData.invariants p P.act ρ) :
    incl p K₀ x ∈ PeriodData.invariants p (P.bstAction p) ρ ∧
      AlgebraTensorModule.map ((Bst.monodromy p v).restrictScalars K₀)
        (LinearMap.id : V →ₗ[ℚ_[p]] V) (incl p K₀ x) = 0 := by
  have key : ∀ g b, P.bstAction p g (C b) = C (P.act g b) := fun g b ↦ by
    simp [PeriodData.bstAction, Polynomial.coe_mapAlgHom]
  refine ⟨?_, ?_⟩
  · simp only [PeriodData.invariants, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_coe,
      id_eq] at hx ⊢
    intro g
    have comm : ∀ z, AlgebraTensorModule.map (P.bstAction p g).toLinearMap (ρ g) (incl p K₀ z) =
        incl p K₀ (AlgebraTensorModule.map (P.act g).toLinearMap (ρ g) z) := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul b w =>
        simp only [incl, AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe,
          id_eq, IsScalarTower.toAlgHom_apply, Polynomial.algebraMap_eq]
        rw [key]
      | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
    rw [comm, hx g]
  · have h : ∀ z : Bcris ⊗[ℚ_[p]] V, AlgebraTensorModule.map
        ((Bst.monodromy p v).restrictScalars K₀) (LinearMap.id : V →ₗ[ℚ_[p]] V)
        (incl p K₀ z) = 0 := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp [incl]
      | tmul b w => simp [incl, Bst.monodromy]
      | add y z hy hz => rw [map_add, map_add, hy, hz, add_zero]
    exact h x

omit [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] in
/-- `g` acts on `B_cris ⊆ B_st` through `B_cris`. -/
theorem bstAction_C (P : PeriodData p K₀ K Kbar G Bcris BdR) (g : G) (b : Bcris) :
    P.bstAction p g (C b) = C (P.act g b) := by
  simp [PeriodData.bstAction, Polynomial.coe_mapAlgHom]

omit [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] in
/-- `d/du` commutes with `G` on `B_st`. -/
theorem derivative_bstAction (P : PeriodData p K₀ K Kbar G Bcris BdR) (g : G) (f : Bst Bcris) :
    derivative (P.bstAction p g f) = P.bstAction p g (derivative f) := by
  simp only [PeriodData.bstAction, AlgHom.coe_comp, AlgHom.coe_restrictScalars', coe_mapAlgHom,
    Function.comp_apply, ← comp_eq_aeval, derivative_comp, derivative_add, derivative_X,
    derivative_C, add_zero, one_mul, derivative_map]

omit [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] in
/-- `B_cris` is nonzero: the cocycle is not a coboundary. -/
theorem bcris_nontrivial (P : PeriodData p K₀ K Kbar G Bcris BdR) : Nontrivial Bcris := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  obtain ⟨g, hg⟩ := P.cocycle_not_coboundary 0
  exact hg (Subsingleton.elim _ _)

omit [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] in
/-- `B_st^G = K₀` (from `κ` not a coboundary; Exp. II, 3.1). -/
theorem bstAction_eq_self_iff (P : PeriodData p K₀ K Kbar G Bcris BdR) (f : Bst Bcris) :
    (∀ g, P.bstAction p g f = f) ↔ f ∈ Set.range (algebraMap K₀ (Bst Bcris)) := by
  refine ⟨fun hf ↦ ?_, fun ⟨a, ha⟩ g ↦ ha ▸ (P.bstAction p g).commutes a⟩
  have hconst : ∀ b : Bcris, (∀ g, P.bstAction p g (C b) = C b) →
      C b ∈ Set.range (algebraMap K₀ (Bst Bcris)) := fun b hb ↦ by
    obtain ⟨a, ha⟩ := (P.mem_range_iff_forall_act b).2 fun g ↦ by
      simpa [bstAction_C] using hb g
    exact ⟨a, by rw [Polynomial.algebraMap_apply, ha]⟩
  have hunit : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : Bcris) := fun n ↦ by
    rw [← map_natCast (algebraMap ℚ_[p] Bcris)]
    exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 n.succ_ne_zero)).map _
  suffices h : ∀ n, ∀ f : Bst Bcris, f.natDegree ≤ n → (∀ g, P.bstAction p g f = f) →
      f ∈ Set.range (algebraMap K₀ (Bst Bcris)) from h _ f le_rfl hf
  intro n
  induction n with
  | zero =>
    intro f hn hf
    rw [eq_C_of_natDegree_le_zero hn] at hf ⊢
    exact hconst _ hf
  | succ n ih =>
    intro f hn hf
    obtain ⟨a, ha⟩ := ih (derivative f) ((natDegree_derivative_le f).trans (by omega))
      fun g ↦ by rw [← derivative_bstAction, hf g]
    set b₁ := algebraMap K₀ Bcris a
    have hf1 : f = C b₁ * X + C (f.coeff 0) := by
      ext k
      rcases k with _ | k
      · simp
      · have hk := congrArg (fun q ↦ Polynomial.coeff q k) ha
        simp only [coeff_derivative, Polynomial.algebraMap_apply, coeff_C] at hk
        rcases k with _ | k
        · simpa [b₁] using hk.symm
        · simp only [coeff_add, coeff_C_mul_X, coeff_C, Nat.add_one_ne_zero, if_false,
            add_zero]
          rw [if_neg k.succ_ne_zero] at hk
          have : f.coeff (k + 2) * ((k + 1 + 1 : ℕ) : Bcris) = 0 := by
            rw [hk]; push_cast; ring
          exact (hunit (k + 1)).mul_left_eq_zero.1 this
    by_cases ha0 : a = 0
    · rw [hf1, show b₁ = 0 by simp [b₁, ha0], map_zero, zero_mul, zero_add] at hf ⊢
      exact hconst _ hf
    · exfalso
      obtain ⟨g, hg⟩ := P.cocycle_not_coboundary (algebraMap K₀ Bcris a⁻¹ * f.coeff 0)
      have h0 := congrArg (fun q ↦ Polynomial.coeff q 0) (hf g)
      rw [hf1] at h0
      simp only [map_add, map_mul, bstAction_C] at h0
      simp only [b₁, PeriodData.bstAction, AlgHom.coe_comp, AlgHom.coe_restrictScalars',
        coe_mapAlgHom, Function.comp_apply, map_X, aeval_X, coeff_add, coeff_C_mul, coeff_X_zero,
        mul_zero, zero_add, coeff_C_zero, AlgHom.commutes] at h0
      have h1 : f.coeff 0 - P.act g (f.coeff 0) = algebraMap K₀ Bcris a * P.cocycle g := by
        linear_combination -h0
      apply hg
      rw [map_mul, AlgHom.commutes, ← mul_sub, h1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha0,
        map_one, one_mul]
    
section Period

variable {B : Type*} [CommRing B] [Algebra K₀ B] [Algebra ℚ_[p] B] [IsScalarTower ℚ_[p] K₀ B]
  (act : G → B →ₐ[K₀] B) (hact : ∀ b, (∀ g, act g b = b) → b ∈ Set.range (algebraMap K₀ B))
  (ρ : Representation ℚ_[p] G ℚ_[p]) (s : Bˣ) (hs : ∀ g, ρ g 1 • act g (s : B) = s)

include hact hs

/-- If `B^G = K₀`, then `D_B(ρ) = K₀ (s ⊗ 1)` for a character `ρ` with a period `s ∈ B^×`,
`ρ(g) g(s) = s`. -/
theorem invariants_eq_span_of_period :
    PeriodData.invariants p act ρ = K₀ ∙ ((s : B) ⊗ₜ[ℚ_[p]] (1 : ℚ_[p])) := by
  have hmem : ∀ b : B, (b * s) ⊗ₜ[ℚ_[p]] (1 : ℚ_[p]) ∈ PeriodData.invariants p act ρ ↔
      ∀ g, act g b = b := fun b ↦ by
    have hb : ∀ g, AlgebraTensorModule.map (act g).toLinearMap (ρ g) ((b * s) ⊗ₜ[ℚ_[p]] 1) =
        (TensorProduct.rid ℚ_[p] B).symm (act g b * s) := fun g ↦ by
      rw [AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply, map_mul,
        TensorProduct.rid_symm_apply]
      nth_rewrite 2 [← hs g]
      rw [mul_smul_comm, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    simp only [PeriodData.invariants, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_coe,
      id_eq, hb]
    refine forall_congr' fun g ↦ ?_
    rw [← TensorProduct.rid_symm_apply, EmbeddingLike.apply_eq_iff_eq, Units.mul_left_inj]
  refine le_antisymm (fun d hd ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · obtain ⟨b, rfl⟩ : ∃ b : B, d = (b * s) ⊗ₜ 1 :=
      ⟨TensorProduct.rid ℚ_[p] B d * ↑s⁻¹, by
        rw [Units.inv_mul_cancel_right, ← TensorProduct.rid_symm_apply,
          LinearEquiv.symm_apply_apply]⟩
    obtain ⟨a, rfl⟩ := hact b ((hmem b).1 hd)
    exact Submodule.mem_span_singleton.2 ⟨a, by rw [smul_tmul', Algebra.smul_def]⟩
  · have := (hmem 1).2 fun g ↦ map_one (act g)
    rwa [one_mul] at this

/-- If `B^G = K₀`, a character with a period in `B^×` is `B`-admissible. -/
theorem isAdmissible_of_period : IsAdmissible p act ρ := by
  have hspan := invariants_eq_span_of_period p act hact ρ s hs
  set D := PeriodData.invariants p act ρ
  set d₁ : D := ⟨_, hspan.ge (Submodule.mem_span_singleton_self _)⟩
  have hz : ∀ z : B ⊗[K₀] D, ∃ b : B, z = b ⊗ₜ d₁ := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul b d =>
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hspan.le d.2)
      exact ⟨a • b, by rw [TensorProduct.smul_tmul, show a • d₁ = d from Subtype.ext ha]⟩
    | add y z hy hz =>
      obtain ⟨⟨b, rfl⟩, ⟨c, rfl⟩⟩ := And.intro hy hz
      exact ⟨b + c, by rw [add_tmul]⟩
  have hα : ∀ b : B, D.subtype.liftBaseChange B (b ⊗ₜ d₁) = (b * s) ⊗ₜ (1 : ℚ_[p]) := fun b ↦ by
    simp [LinearMap.liftBaseChange_tmul, d₁, smul_tmul']
  refine ⟨fun z z' h ↦ ?_, fun y ↦ ⟨(TensorProduct.rid ℚ_[p] B y * ↑s⁻¹) ⊗ₜ d₁, ?_⟩⟩
  · obtain ⟨⟨b, rfl⟩, ⟨c, rfl⟩⟩ := And.intro (hz z) (hz z')
    rw [hα, hα] at h
    have := congrArg (TensorProduct.rid ℚ_[p] B) h
    simp only [TensorProduct.rid_tmul, one_smul, Units.mul_left_inj] at this
    rw [this]
  · rw [hα, Units.inv_mul_cancel_right, ← TensorProduct.rid_symm_apply,
      LinearEquiv.symm_apply_apply]

end Period

/-- The trivial character is `B`-admissible whenever `B^G = K₀`. -/
theorem isAdmissible_trivRep {B : Type*} [CommRing B] [Algebra K₀ B] [Algebra ℚ_[p] B]
    [IsScalarTower ℚ_[p] K₀ B] (act : G → B →ₐ[K₀] B)
    (hact : ∀ b, (∀ g, act g b = b) → b ∈ Set.range (algebraMap K₀ B)) :
    IsAdmissible p act (trivRep p G) :=
  isAdmissible_of_period p act hact _ 1 fun g ↦ by simp [trivRep]


end Generic

section Dst

variable {Kbar : Type*} [NormedField Kbar] [NormedAlgebra ℚ_[p] Kbar] {K₀ K : Type*} [Field K₀]
  [Field K] {G : Type} [Group G] [MulSemiringAction G Kbar] {Bcris BdR : Type*} [CommRing Bcris]
  [Field BdR] [Algebra K₀ Bcris] [Algebra ℚ_[p] Bcris] [Algebra K BdR] [Algebra Bcris BdR]
  [Algebra Kbar BdR] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] {V : Type*}
  [AddCommGroup V] [Module ℚ_[p] V]

/-- `incl` is `C ⊗ 1` over `ℚ_p`. -/
theorem incl_eq_rTensor (x : Bcris ⊗[ℚ_[p]] V) :
    incl p K₀ x = (IsScalarTower.toAlgHom ℚ_[p] Bcris (Bst Bcris)).toLinearMap.rTensor V x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b w => rfl
  | add y z hy hz => rw [map_add, map_add, hy, hz]

/-- `B_cris ⊗ V → B_st ⊗ V` is injective (`V` is flat over `ℚ_p`). -/
theorem incl_injective : Function.Injective (incl p K₀ : Bcris ⊗[ℚ_[p]] V →ₗ[K₀] _) := by
  intro x y h
  rw [incl_eq_rTensor, incl_eq_rTensor] at h
  exact Module.Flat.rTensor_preserves_injective_linearMap _
    (fun a b hab ↦ Polynomial.C_injective hab) h

omit [NormedAlgebra ℚ_[p] Kbar] in
/-- `incl` is `G`-equivariant. -/
theorem incl_equivariant (P : PeriodData p K₀ K Kbar G Bcris BdR) (ρ : Representation ℚ_[p] G V)
    (g : G) (z : Bcris ⊗[ℚ_[p]] V) :
    AlgebraTensorModule.map (P.bstAction p g).toLinearMap (ρ g) (incl p K₀ z) =
      incl p K₀ (AlgebraTensorModule.map (P.act g).toLinearMap (ρ g) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b w =>
    simp only [incl, AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe,
      id_eq, IsScalarTower.toAlgHom_apply, Polynomial.algebraMap_eq, bstAction_C]
  | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]

/-- `0 < v(p)` as a rational number. -/
theorem untopD_valuation_p_pos (v : KbarValuation p Kbar) :
    0 < (v.toAddValuation (p : Kbar)).untopD 0 := by
  have h := valuation_p_pos p v
  cases hv : v.toAddValuation (p : Kbar) with
  | top =>
    have hp : (p : Kbar) ≠ 0 := by
      rw [← map_natCast (algebraMap ℚ_[p] Kbar)]
      exact (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    exact absurd ((AddValuation.top_iff _).1 hv) hp
  | coe q => rw [hv] at h; simpa using h

/-- `ker N = B_cris` in `B_st` (`v(p) ≠ 0`, `ℚ_p ⊆ B_cris`). -/
theorem monodromy_exact (v : KbarValuation p Kbar) :
    Function.Exact (IsScalarTower.toAlgHom ℚ_[p] Bcris (Bst Bcris)).toLinearMap
      ((Bst.monodromy p v).restrictScalars ℚ_[p]) := by
  intro f
  have hq : (((v.toAddValuation (p : Kbar)).untopD 0 : ℚ) : ℚ_[p]) ≠ 0 := by
    exact_mod_cast (untopD_valuation_p_pos p v).ne'
  have hunit : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : Bcris) := fun n ↦ by
    rw [← map_natCast (algebraMap ℚ_[p] Bcris)]
    exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 n.succ_ne_zero)).map _
  have hN : Bst.monodromy p v f = 0 ↔ derivative f = 0 := by
    simp only [Bst.monodromy, LinearMap.smul_apply, neg_smul, neg_eq_zero, algebraMap_smul]
    exact smul_eq_zero.trans (or_iff_right hq)
  simp only [LinearMap.coe_restrictScalars, hN, Set.mem_range, AlgHom.toLinearMap_apply,
    IsScalarTower.toAlgHom_apply, Polynomial.algebraMap_eq]
  refine ⟨fun h ↦ ⟨f.coeff 0, ?_⟩, ?_⟩
  · ext k
    rcases k with _ | k
    · simp
    · have hk := congrArg (fun q ↦ Polynomial.coeff q k) h
      simp only [coeff_derivative, coeff_zero] at hk
      rw [coeff_C, if_neg k.succ_ne_zero]
      have : f.coeff (k + 1) * ((k + 1 : ℕ) : Bcris) = 0 := by
        convert hk using 2; push_cast; ring
      exact ((hunit k).mul_left_eq_zero.1 this).symm
  · rintro ⟨b, rfl⟩
    exact derivative_C

/-- `N ⊗ 1` is `(N ⊗ 1)` over `ℚ_p`. -/
theorem monodromyTensor_eq_rTensor (v : KbarValuation p Kbar) (x : Bst Bcris ⊗[ℚ_[p]] V) :
    AlgebraTensorModule.map ((Bst.monodromy p v).restrictScalars K₀)
        (LinearMap.id : V →ₗ[ℚ_[p]] V) x =
      ((Bst.monodromy p v).restrictScalars ℚ_[p]).rTensor V x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b w => rfl
  | add y z hy hz => rw [map_add, map_add, hy, hz]

/-- `D_cris(V) = ker N` on `D_st(V)`. -/
theorem ker_dstMonodromy (P : PeriodData p K₀ K Kbar G Bcris BdR) (v : KbarValuation p Kbar)
    (ρ : Representation ℚ_[p] G V) :
    LinearMap.ker (dstMonodromy p P v ρ) = LinearMap.range (dcrisToDst p P ρ) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hx
    have hx' : ((Bst.monodromy p v).restrictScalars ℚ_[p]).rTensor V x.1 = 0 := by
      rw [← monodromyTensor_eq_rTensor p (K₀ := K₀)]
      exact congrArg Subtype.val hx
    obtain ⟨y, hy⟩ := ((Module.Flat.rTensor_exact V (monodromy_exact p v)) x.1).1 hx'
    rw [← incl_eq_rTensor p (K₀ := K₀)] at hy
    have hyD : y ∈ PeriodData.invariants p P.act ρ := by
      have hxD := x.2
      simp only [PeriodData.invariants, Submodule.mem_iInf, LinearMap.mem_eqLocus,
        LinearMap.id_coe, id_eq] at hxD ⊢
      intro g
      apply incl_injective p (K₀ := K₀)
      rw [← incl_equivariant, hy, hxD g]
    exact ⟨⟨y, hyD⟩, Subtype.ext hy⟩
  · rintro ⟨y, rfl⟩
    exact Subtype.ext (dcris_subset_dst p P v ρ y.1 y.2).2

omit [NormedAlgebra ℚ_[p] Kbar] in
/-- `D_cris(V) → D_st(V)` is injective. -/
theorem dcrisToDst_injective (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (ρ : Representation ℚ_[p] G V) : Function.Injective (dcrisToDst p P ρ) :=
  fun _ _ h ↦ Subtype.ext (incl_injective p (congrArg Subtype.val h))

/-- `N φ = p φ N` on `D_st(V)`. -/
theorem dstMonodromy_dstFrobenius (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (v : KbarValuation p Kbar) (ρ : Representation ℚ_[p] G V)
    (x : PeriodData.invariants p (P.bstAction p) ρ) :
    dstMonodromy p P v ρ (dstFrobenius p P ρ x) =
      p • dstFrobenius p P ρ (dstMonodromy p P v ρ x) := by
  apply Subtype.ext
  suffices h : ∀ y : Bst Bcris ⊗[ℚ_[p]] V,
      AlgebraTensorModule.map ((Bst.monodromy p v).restrictScalars K₀)
        (LinearMap.id : V →ₗ[ℚ_[p]] V) ((P.bstFrobenius p).toLinearMap.rTensor V y) =
      p • (P.bstFrobenius p).toLinearMap.rTensor V (AlgebraTensorModule.map
        ((Bst.monodromy p v).restrictScalars K₀) (LinearMap.id : V →ₗ[ℚ_[p]] V) y) from h x.1
  intro y
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | tmul b w =>
    simp only [LinearMap.rTensor_tmul, AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply,
      LinearMap.coe_restrictScalars, LinearMap.id_coe, id_eq, monodromy_bstFrobenius,
      ← nsmul_eq_mul, smul_tmul']
  | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz, smul_add]

end Dst

section Trivial

variable {Kbar : Type*} [NormedField Kbar] {K₀ K : Type*} [Field K₀] [Field K] {G : Type}
  [Group G] [TopologicalSpace G] [MulSemiringAction G Kbar] {Bcris BdR : Type*} [CommRing Bcris]
  [Field BdR] [Algebra K₀ Bcris] [Algebra ℚ_[p] Bcris] [Algebra K BdR] [Algebra Bcris BdR]
  [Algebra Kbar BdR] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris]

theorem isContinuousRep_trivRep : IsContinuousRep p (FDRep.of (trivRep p G)) := fun _ ↦ by
  let _ : TopologicalSpace (FDRep.of (trivRep p G)) := moduleTopology ℚ_[p] _
  exact continuous_const

/-- The trivial character is crystalline, for all period data (`B_cris^G = K₀`). -/
theorem trivRep_mem_repCris (P : PeriodData p K₀ K Kbar G Bcris BdR) :
    repCris p P (FDRep.of (trivRep p G)) :=
  ⟨isContinuousRep_trivRep p, isAdmissible_trivRep p P.act fun b hb ↦
    (P.mem_range_iff_forall_act b).2 hb⟩

/-- The trivial character is semi-stable, for all period data (`B_st^G = K₀`). -/
theorem trivRep_mem_repSt (P : PeriodData p K₀ K Kbar G Bcris BdR) :
    repSt p P (FDRep.of (trivRep p G)) :=
  ⟨isContinuousRep_trivRep p, isAdmissible_trivRep p (P.bstAction p) fun b hb ↦
    (bstAction_eq_self_iff p P b).1 hb⟩

end Trivial

section TateTwist

variable {Kbar : Type*} [NormedField Kbar] {K₀ K : Type*} [Field K₀] [Field K] {G : Type}
  [Group G] [MulSemiringAction G Kbar] {Bcris BdR : Type*} [CommRing Bcris] [Field BdR]
  [Algebra K₀ Bcris] [Algebra ℚ_[p] Bcris] [Algebra K BdR] [Algebra Bcris BdR] [Algebra Kbar BdR]
  (P : PeriodData p K₀ K Kbar G Bcris BdR)

/-- The cyclotomic character with values in `ℚ_p^×`. -/
def characterQ : G →* ℚ_[p]ˣ :=
  (Units.map (algebraMap ℤ_[p] ℚ_[p] : ℤ_[p] →* ℚ_[p])).comp P.character

/-- `ℚ_p(i)`: `g` acts on `ℚ_p` by `χ(g)^i`. -/
def tateRep (i : ℤ) : Representation ℚ_[p] G ℚ_[p] where
  toFun g := ((characterQ p P g ^ i : ℚ_[p]ˣ) : ℚ_[p]) • LinearMap.id
  map_one' := by
    ext
    simp
  map_mul' g h := by
    ext
    simp [mul_zpow, mul_comm]

theorem tateRep_apply (i : ℤ) (g : G) (x : ℚ_[p]) :
    tateRep p P i g x = ((characterQ p P g ^ i : ℚ_[p]ˣ) : ℚ_[p]) * x :=
  rfl

/-- `g(t^i) = χ(g)^i t^i`. -/
theorem act_period_zpow (g : G) (i : ℤ) : P.act g (P.period ^ i : Bcrisˣ) =
    ((characterQ p P g ^ i : ℚ_[p]ˣ) : ℚ_[p]) • ((P.period ^ i : Bcrisˣ) : Bcris) := by
  have h : Units.map (P.act g : Bcris →* Bcris) P.period =
      Units.map (algebraMap ℚ_[p] Bcris : ℚ_[p] →* Bcris) (characterQ p P g) * P.period :=
    Units.ext (P.act_period g)
  have h2 := congrArg (fun u : Bcrisˣ ↦ ((u ^ i : Bcrisˣ) : Bcris)) h
  rw [← _root_.map_zpow, mul_zpow, ← _root_.map_zpow] at h2
  rw [Algebra.smul_def]
  exact h2

/-- `φ(t^i) = p^i t^i`. -/
theorem frobenius_period_zpow (i : ℤ) : P.frobenius (P.period ^ i : Bcrisˣ) =
    ((p : ℚ_[p]) ^ i) • ((P.period ^ i : Bcrisˣ) : Bcris) := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h : Units.map (P.frobenius : Bcris →* Bcris) P.period =
      Units.map (algebraMap ℚ_[p] Bcris : ℚ_[p] →* Bcris) (Units.mk0 (p : ℚ_[p]) hp) * P.period :=
    Units.ext (P.frobenius_period.trans (by simp))
  have h2 := congrArg (fun u : Bcrisˣ ↦ ((u ^ i : Bcrisˣ) : Bcris)) h
  rw [← _root_.map_zpow, mul_zpow, ← _root_.map_zpow] at h2
  rw [Algebra.smul_def]
  refine h2.trans ?_
  rw [Units.val_mul, Units.coe_map, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  rfl

theorem tateRep_smul_bstAction (i : ℤ) (g : G) :
    tateRep p P i g 1 • P.bstAction p g
        (Units.map (C : Bcris →+* Bst Bcris) (P.period ^ (-i)) : (Bst Bcris)ˣ) =
      (Units.map (C : Bcris →+* Bst Bcris) (P.period ^ (-i)) : (Bst Bcris)ˣ) := by
  rw [Units.coe_map, MonoidHom.coe_coe, bstAction_C, act_period_zpow, tateRep_apply, mul_one,
    smul_C, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
    one_smul]

variable [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris]

/-- The representations `ℚ_p(i)` are crystalline, with period `t^{-i}`. -/
theorem tateRep_mem_repCris [TopologicalSpace G]
    (hχ : Continuous fun g ↦ (characterQ p P g : ℚ_[p])) (i : ℤ) :
    repCris p P (FDRep.of (tateRep p P i)) := by
  refine ⟨fun v ↦ ?_, isAdmissible_of_period p P.act
    (fun b hb ↦ (P.mem_range_iff_forall_act b).2 hb) _ (P.period ^ (-i)) fun g ↦ ?_⟩
  · change @Continuous G ℚ_[p] _ (moduleTopology ℚ_[p] ℚ_[p]) fun g ↦ tateRep p P i g v
    rw [← eq_moduleTopology ℚ_[p] ℚ_[p]]
    simp only [tateRep_apply, Units.val_zpow_eq_zpow_val]
    exact (hχ.zpow₀ i fun g ↦ Or.inl (characterQ p P g).ne_zero).mul continuous_const
  · change tateRep p P i g 1 • _ = _
    rw [act_period_zpow, tateRep_apply, mul_one, smul_smul, ← Units.val_mul, ← zpow_add,
      add_neg_cancel, zpow_zero, Units.val_one, one_smul]

/-- The representations `ℚ_p(i)` are semi-stable. -/
theorem isAdmissible_tateRep (i : ℤ) : IsAdmissible p (P.bstAction p) (tateRep p P i) :=
  isAdmissible_of_period p _ (fun b hb ↦ (bstAction_eq_self_iff p P b).1 hb) _ _
    (tateRep_smul_bstAction p P i)

/-- `D_st(ℚ_p(i)) = K₀ (t^{-i} ⊗ 1)`. -/
theorem invariants_tateRep (i : ℤ) : PeriodData.invariants p (P.bstAction p) (tateRep p P i) =
    K₀ ∙ ((C ((P.period ^ (-i) : Bcrisˣ) : Bcris) : Bst Bcris) ⊗ₜ[ℚ_[p]] (1 : ℚ_[p])) := by
  have h := invariants_eq_span_of_period p (P.bstAction p)
    (fun b hb ↦ (bstAction_eq_self_iff p P b).1 hb) _ _ (tateRep_smul_bstAction p P i)
  rwa [Units.coe_map] at h

/-- The vector `t^{-i} ⊗ 1` of `D_st(ℚ_p(i))`. -/
def tateVec (i : ℤ) : PeriodData.invariants p (P.bstAction p) (tateRep p P i) :=
  ⟨_, (invariants_tateRep p P i).ge (Submodule.mem_span_singleton_self _)⟩

/-- `φ = p^{-i}` on `D_st(ℚ_p(i))`. -/
theorem dstFrobenius_tateVec (i : ℤ) :
    dstFrobenius p P _ (tateVec p P i) = ((p : K₀) ^ (-i)) • tateVec p P i := by
  refine Subtype.ext ?_
  change (P.bstFrobenius p).toLinearMap.rTensor ℚ_[p] (C _ ⊗ₜ 1) = _ • C _ ⊗ₜ 1
  rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, bstFrobenius_C, frobenius_period_zpow,
    TensorProduct.smul_tmul', ← smul_C]
  rw [← IsScalarTower.algebraMap_smul K₀ ((p : ℚ_[p]) ^ (-i)), map_zpow₀, map_natCast]

variable [NormedAlgebra ℚ_[p] Kbar]

/-- `N = 0` on `D_st(ℚ_p(i))`. -/
theorem dstMonodromy_tateVec (v : KbarValuation p Kbar) (i : ℤ) :
    dstMonodromy p P v _ (tateVec p P i) = 0 := by
  refine Subtype.ext ?_
  change AlgebraTensorModule.map ((Bst.monodromy p v).restrictScalars K₀)
        (LinearMap.id : ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p]) (C _ ⊗ₜ 1) = 0
  rw [AlgebraTensorModule.map_tmul, LinearMap.restrictScalars_apply, Bst.monodromy,
    LinearMap.smul_apply, derivative_C, smul_zero, zero_tmul]

variable [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR]
  [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR]
  [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar] [IsScalarTower K Kbar BdR]
  [IsScalarTower ℚ_[p] K Kbar]

/-- The Hodge jump of `D_st(ℚ_p(i))` is `-i`. -/
theorem tateVec_mem_dstFil_iff (log : GaloisLogarithm p Kbar G) (i j : ℤ) :
    (1 : K) ⊗ₜ tateVec p P i ∈ dstFil p P log (tateRep p P i) j ↔ j ≤ -i := by
  have h : (dstToDeRham p P log (tateRep p P i)).liftBaseChange K ((1 : K) ⊗ₜ tateVec p P i) =
      algebraMap Bcris BdR (P.period ^ (-i) : Bcrisˣ) ⊗ₜ 1 := by
    rw [LinearMap.liftBaseChange_tmul, one_smul, dstToDeRham]
    change AlgebraTensorModule.map _ _ (C _ ⊗ₜ[ℚ_[p]] (1 : ℚ_[p])) = _
    rw [AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply, AlgHom.restrictScalars_apply,
      embedding_C, LinearMap.id_apply]
  rw [dstFil, Submodule.mem_comap, h, tmul_one_mem_span_fil_iff, PeriodData.mem_fil,
    ord_period_zpow, WithTop.coe_le_coe]

end TateTwist

/-- The trivial character is semi-stable for the toy data. -/
theorem toy_trivRep_mem_repSt : repSt p (toyData p) (FDRep.of (trivRep p (Aff p))) :=
  trivRep_mem_repSt p _

/-- The translation `x ↦ x + 1` moves `u`: `u ⊗ 1 ∉ D_st(ℚ_p)` for the toy data. -/
theorem toy_X_tmul_one_not_mem_dst :
    (X ⊗ₜ[ℚ_[p]] (1 : ℚ_[p]) : Bst (Cris p) ⊗[ℚ_[p]] ℚ_[p]) ∉
      PeriodData.invariants p ((toyData p).bstAction p) (trivRep p (Aff p)) :=
  X_tmul_one_not_mem_dst p (toyData p) (SignedAffine.translation p 1)
    (line_ne_zero p (by simp [SignedAffine.translation]))

/-- The sign character of the group `Aff`. -/
def affSign : Representation ℚ_[p] (Aff p) ℚ_[p] :=
  (sign p).comp
    { toFun := SignedAffine.sign
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

theorem affSign_minus (x : ℚ_[p]) : affSign p (SignedAffine.minus p) x = -x := by
  simp [affSign, sign, SignedAffine.minus]

theorem toyData_act_minus (b : Cris p) : (toyData p).act (SignedAffine.minus p) b = b := by
  change act p _ b = b
  rw [act_of_scaleQ_eq_one p (SignedAffine.scaleQ_minus p), AlgHom.id_apply]

/-- The sign `-1` acts trivially on `B_st`. -/
theorem toyData_bstAction_minus (f : Bst (Cris p)) :
    (toyData p).bstAction p (SignedAffine.minus p) f = f := by
  have h : (toyData p).cocycle (SignedAffine.minus p) = 0 :=
    (congrArg (line p) PadicInt.coe_zero).trans (line_zero p)
  have h2 : (toyData p).bstAction p (SignedAffine.minus p) = AlgHom.id ℚ_[p] (Bst (Cris p)) := by
    refine Polynomial.algHom_ext' (AlgHom.ext fun b ↦ ?_) ?_
    · simp [bstAction_C, toyData_act_minus]
    · simp [PeriodData.bstAction, h]
  rw [h2, AlgHom.id_apply]

/-- The sign character is not crystalline for the toy data. -/
theorem affSign_not_mem_repCris : ¬ repCris p (toyData p) (FDRep.of (affSign p)) :=
  fun h ↦ not_isAdmissible_of_neg p _ _ (toyData_act_minus p) (affSign_minus p) h.2

/-- The sign character is not semi-stable for the toy data. -/
theorem affSign_not_mem_repSt : ¬ repSt p (toyData p) (FDRep.of (affSign p)) :=
  fun h ↦ not_isAdmissible_of_neg p _ _ (toyData_bstAction_minus p) (affSign_minus p) h.2

/-- The zero representation is semi-stable (and crystalline) for all period data. -/
theorem zero_mem_repSt {Kbar : Type*} [NormedField Kbar] {K₀ K : Type*} [Field K₀] [Field K]
    {G : Type} [Group G] [TopologicalSpace G] [MulSemiringAction G Kbar] {Bcris BdR : Type*}
    [CommRing Bcris] [Field BdR] [Algebra K₀ Bcris] [Algebra ℚ_[p] Bcris] [Algebra K BdR]
    [Algebra Bcris BdR] [Algebra Kbar BdR] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris]
    (P : PeriodData p K₀ K Kbar G Bcris BdR) :
    repSt p P (FDRep.of (Representation.trivial ℚ_[p] G PUnit)) := by
  refine ⟨fun v ↦ ?_, isAdmissible_zero p _⟩
  let _ : TopologicalSpace (FDRep.of (Representation.trivial ℚ_[p] G PUnit)) :=
    moduleTopology ℚ_[p] _
  exact continuous_const

/-- The group `{±1}` (a copy of `ℤˣ` carrying the indiscrete topology). -/
def SignGrp : Type := ℤˣ

instance : Group SignGrp := inferInstanceAs (Group ℤˣ)

instance : TopologicalSpace SignGrp := ⊤

/-- The element `-1` of `SignGrp`. -/
def SignGrp.neg : SignGrp := (-1 : ℤˣ)

/-- The sign representation of `{±1}` on `ℚ_p`. -/
def signRep : Representation ℚ_[p] SignGrp ℚ_[p] :=
  (algebraMap ℤ (Module.End ℚ_[p] ℚ_[p])).toMonoidHom.comp (Units.coeHom ℤ)

theorem signRep_neg (x : ℚ_[p]) : signRep p SignGrp.neg x = -x := by
  show (((((-1 : ℤˣ) : ℤ) : Module.End ℚ_[p] ℚ_[p])) x) = -x
  simp

theorem signRep_one (x : ℚ_[p]) : signRep p 1 x = x := by
  simp

/-- The sign representation of `{±1}` with the indiscrete topology is not continuous. -/
theorem not_isContinuousRep_signRep : ¬ IsContinuousRep p (FDRep.of (signRep p)) := by
  unfold IsContinuousRep
  intro h
  have h2 : (0 : ℝ) < ‖(2 : ℚ_[p])‖ := norm_pos_iff.2 two_ne_zero
  have hopen : @IsOpen ℚ_[p] (moduleTopology ℚ_[p] ℚ_[p])
      (Metric.ball (1 : ℚ_[p]) ‖(2 : ℚ_[p])‖) := by
    rw [← eq_moduleTopology ℚ_[p] ℚ_[p]]; exact Metric.isOpen_ball
  have hc := h (1 : ℚ_[p])
  rw [continuous_def] at hc
  have ho := hc _ hopen
  have hf : ∀ g, (FDRep.of (signRep p)).ρ g (1 : ℚ_[p]) = signRep p g 1 := fun _ ↦ rfl
  rcases (TopologicalSpace.isOpen_top_iff _).1 ho with h0 | h0
  · have : (1 : SignGrp) ∈ (fun g ↦ (FDRep.of (signRep p)).ρ g (1 : ℚ_[p])) ⁻¹'
        Metric.ball (1 : ℚ_[p]) ‖(2 : ℚ_[p])‖ := by
      simp only [Set.mem_preimage, hf, signRep_one, Metric.mem_ball, dist_self]; exact h2
    rw [h0] at this; exact this
  · have : SignGrp.neg ∈ (fun g ↦ (FDRep.of (signRep p)).ρ g (1 : ℚ_[p])) ⁻¹'
        Metric.ball (1 : ℚ_[p]) ‖(2 : ℚ_[p])‖ := by rw [h0]; trivial
    simp only [Set.mem_preimage, hf, signRep_neg, Metric.mem_ball, dist_eq_norm] at this
    rw [show (-1 : ℚ_[p]) - 1 = -2 by norm_num, norm_neg] at this
    exact lt_irrefl _ this

/-- The filtration on `D_st(V)_K` is decreasing. -/
theorem dstFil_antitone {Kbar : Type*} [NormedField Kbar] [NormedAlgebra ℚ_[p] Kbar] {K₀ K : Type*}
    [Field K₀] [Field K] {G : Type} [Group G] [MulSemiringAction G Kbar] {Bcris BdR : Type*}
    [CommRing Bcris] [Field BdR] [Algebra K₀ Bcris] [Algebra ℚ_[p] Bcris] [Algebra K BdR]
    [Algebra Bcris BdR] [Algebra Kbar BdR] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris]
    {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Algebra K₀ K] [Algebra K₀ BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K]
    [IsScalarTower ℚ_[p] K BdR] [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar]
    [IsScalarTower K Kbar BdR] [IsScalarTower ℚ_[p] K Kbar] (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (log : GaloisLogarithm p Kbar G) (ρ : Representation ℚ_[p] G V) :
    Antitone (dstFil p P log ρ) := by
  intro i j hij
  apply Submodule.comap_mono
  apply Submodule.span_mono
  rintro x ⟨b, hb, w, rfl⟩
  exact ⟨b, P.fil_antitone hij hb, w, rfl⟩

/-- `(ι ⊗ 1)(u ⊗ w₁ + b ⊗ w₂) = (ℓ + log p) ⊗ w₁ + b ⊗ w₂`: `ι ⊗ 1` sees the chosen `log p`. -/
theorem dstToDeRham_of_eq {Kbar : Type*} [NormedField Kbar] [NormedAlgebra ℚ_[p] Kbar]
    {K₀ K : Type*} [Field K₀] [Field K] {G : Type} [Group G] [MulSemiringAction G Kbar]
    {Bcris BdR : Type*} [CommRing Bcris] [Field BdR] [Algebra K₀ Bcris] [Algebra ℚ_[p] Bcris]
    [Algebra K BdR] [Algebra Bcris BdR] [Algebra Kbar BdR] [Algebra ℚ_[p] K₀]
    [IsScalarTower ℚ_[p] K₀ Bcris] {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Algebra K₀ K]
    [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] BdR]
    [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR] [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar]
    [IsScalarTower K Kbar BdR] [IsScalarTower ℚ_[p] K Kbar] (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (log : GaloisLogarithm p Kbar G) (ρ : Representation ℚ_[p] G V)
    (d : PeriodData.invariants p (P.bstAction p) ρ) (w₁ w₂ : V) (b : Bcris)
    (hd : (d : Bst Bcris ⊗[ℚ_[p]] V) = X ⊗ₜ w₁ + C b ⊗ₜ w₂) :
    dstToDeRham p P log ρ d =
      (P.logQuot + algebraMap Kbar BdR (log.toFun p)) ⊗ₜ w₁ + algebraMap Bcris BdR b ⊗ₜ w₂ := by
  simp only [dstToDeRham, LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply, hd,
    map_add, AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply, AlgHom.coe_restrictScalars',
    Bst.logEmbedding, aeval_X, aeval_C, LinearMap.id_coe, id_eq]

end SemistablePeriodRingSanity
