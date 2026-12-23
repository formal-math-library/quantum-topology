import Canon.NumberTheory.PAdicHodge.Sen.Operator
import Canon.NumberTheory.PAdicHodge.Sen.Operator.Sanity
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.AddChar
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

open Filter Topology Module TensorProduct

noncomputable section

namespace NT.Witnesses.NumberTheory.PAdicHodge.Sen.Operator

variable (p : ℕ) [Fact p.Prime]

/-- `Γ = ℤ_p^×` as an abstract profinite group (a type synonym: no action on `ℤ_p` attached). -/
def Gamma : Type := ℤ_[p]ˣ

instance : Group (Gamma p) := inferInstanceAs (Group ℤ_[p]ˣ)
instance : TopologicalSpace (Gamma p) := inferInstanceAs (TopologicalSpace ℤ_[p]ˣ)
instance : IsTopologicalGroup (Gamma p) := inferInstanceAs (IsTopologicalGroup ℤ_[p]ˣ)
instance : CompactSpace (Gamma p) := inferInstanceAs (CompactSpace ℤ_[p]ˣ)
instance : T2Space (Gamma p) := inferInstanceAs (T2Space ℤ_[p]ˣ)
instance : TotallyDisconnectedSpace (Gamma p) :=
  inferInstanceAs (TotallyDisconnectedSpace ℤ_[p]ˣ)

/-- The trivial action of `Γ` on `ℤ_p`. -/
instance : MulSemiringAction (Gamma p) ℤ_[p] where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

instance : SMulCommClass (Gamma p) ℤ_[p] ℤ_[p] where
  smul_comm _ _ _ := rfl

/-- `χ(γ) ∈ ℤ_p` for `γ ∈ Γ`. -/
def chi (γ : Gamma p) : ℤ_[p] := ((show ℤ_[p]ˣ from γ) : ℤ_[p])

open Classical in
/-- The `p`-adic valuation `v_p(x) = -log_p ‖x‖` on `ℤ_p`, `v_p(0) = +∞`. -/
def vp (x : ℤ_[p]) : WithTop ℝ := if x = 0 then ⊤ else ((-Real.logb p ‖x‖ : ℝ) : WithTop ℝ)

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem vp_zero : vp p 0 = ⊤ := by simp [vp]

theorem vp_eq_top_iff (x : ℤ_[p]) : vp p x = ⊤ ↔ x = 0 := by
  unfold vp
  split_ifs with h <;> simp [h]

/-- `C ≤ v_p(x) ↔ ‖x‖ ≤ p^{-C}`. -/
theorem coe_le_vp_iff (C : ℝ) (x : ℤ_[p]) : (C : WithTop ℝ) ≤ vp p x ↔ ‖x‖ ≤ (p : ℝ) ^ (-C) := by
  by_cases hx : x = 0
  · simp only [hx, vp_zero, le_top, norm_zero, true_iff]
    exact (Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_p p)) _).le
  · rw [vp, if_neg hx, WithTop.coe_le_coe, le_neg,
      Real.logb_le_iff_le_rpow (one_lt_p p) (norm_pos_iff.2 hx)]

theorem withTop_le_of_forall {a b : WithTop ℝ}
    (h : ∀ C : ℝ, (C : WithTop ℝ) ≤ a → (C : WithTop ℝ) ≤ b) : a ≤ b := by
  induction b using WithTop.recTopCoe with
  | top => exact le_top
  | coe r =>
    induction a using WithTop.recTopCoe with
    | top =>
      have := WithTop.coe_le_coe.1 (h (r + 1) le_top)
      linarith
    | coe s => exact h s le_rfl

theorem vp_mul (x y : ℤ_[p]) : vp p x + vp p y ≤ vp p (x * y) := by
  by_cases hx : x = 0
  · simp [hx, vp_zero]
  by_cases hy : y = 0
  · simp [hy, vp_zero]
  rw [vp, vp, vp, if_neg hx, if_neg hy, if_neg (mul_ne_zero hx hy), norm_mul,
    Real.logb_mul (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy), ← WithTop.coe_add, neg_add]

theorem vp_add (x y : ℤ_[p]) : min (vp p x) (vp p y) ≤ vp p (x + y) :=
  withTop_le_of_forall fun C hC => by
    rw [le_min_iff, coe_le_vp_iff, coe_le_vp_iff] at hC
    rw [coe_le_vp_iff]
    exact (PadicInt.nonarchimedean x y).trans (max_le hC.1 hC.2)

theorem vp_one : vp p 1 = ((0 : ℝ) : WithTop ℝ) := by
  rw [vp, if_neg one_ne_zero, norm_one, Real.logb_one, neg_zero]

theorem vp_p : vp p (p : ℤ_[p]) = ((1 : ℝ) : WithTop ℝ) := by
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [vp, if_neg hp, PadicInt.norm_p, Real.logb_inv, neg_neg,
    Real.logb_self_eq_one (one_lt_p p)]

theorem vp_p_mul (x : ℤ_[p]) : vp p ((p : ℤ_[p]) * x) = vp p p + vp p x := by
  by_cases hx : x = 0
  · simp [hx, vp_zero]
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [vp, vp, vp, if_neg hx, if_neg hp, if_neg (mul_ne_zero hp hx), norm_mul,
    Real.logb_mul (norm_ne_zero_iff.2 hp) (norm_ne_zero_iff.2 hx), ← WithTop.coe_add, neg_add]

/-- `ℤ_p` is complete for `v_p`. -/
theorem vp_complete (s : ℕ → ℤ_[p])
    (hs : ∀ C : ℝ, ∃ N, ∀ m ≥ N, ∀ n ≥ N, (C : WithTop ℝ) ≤ vp p (s m - s n)) :
    ∃ x, ∀ C : ℝ, ∃ N, ∀ n ≥ N, (C : WithTop ℝ) ≤ vp p (s n - x) := by
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans (one_lt_p p)
  have hc : CauchySeq s := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hs (-Real.logb p (ε / 2))
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := (coe_le_vp_iff p _ _).1 (hN m hm n hn)
    rw [neg_neg, Real.rpow_logb hp0 (one_lt_p p).ne' (half_pos hε)] at h
    rw [dist_eq_norm]
    linarith
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x, fun C => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx _ (Real.rpow_pos_of_pos hp0 (-C))
  exact ⟨N, fun n hn => (coe_le_vp_iff p _ _).2 (by rw [← dist_eq_norm]; exact (hN n hn).le)⟩

/-- `χ = id : Γ → ℤ_p^×`. -/
def chiHom : Gamma p →ₜ* ℤ_[p]ˣ := ContinuousMonoidHom.id ℤ_[p]ˣ

/-- The quadruple `(ℤ_p^×, id, ℤ_p, v_p)`, `G_0 = ℤ_p^×` acting trivially on `Λ̃ = ℤ_p`. -/
def trivialQuadruple : TateSenQuadruple p (Gamma p) ℤ_[p] where
  χ := chiHom p
  isOpen_range := by
    rw [show Set.range (chiHom p) = Set.univ from Set.range_eq_univ.2 fun x => ⟨x, rfl⟩]
    exact isOpen_univ
  v := vp p
  v_eq_top_iff := vp_eq_top_iff p
  v_mul := vp_mul p
  v_add := vp_add p
  v_p_pos := by rw [vp_p]; exact WithTop.coe_lt_coe.2 one_pos
  v_p_mul := vp_p_mul p
  complete := vp_complete p
  v_smul _ _ := rfl
  continuous_orbit x C := Filter.univ_mem' fun g => by
    show (C : WithTop ℝ) ≤ vp p (x - x)
    rw [sub_self, vp_zero]
    exact le_top

/-- `H_0 = ker χ` is trivial. -/
theorem trivialQuadruple_ker_eq (h : (trivialQuadruple p).ker) : h = 1 :=
  Subtype.ext h.2

instance : Subsingleton (trivialQuadruple p).ker :=
  ⟨fun a b => (trivialQuadruple_ker_eq p a).trans (trivialQuadruple_ker_eq p b).symm⟩

/-- The (TS2) data of `(ℤ_p^×, id, ℤ_p, v_p)`: `C_2 = 1`, `n(H) = 0`, `Λ_{H,n} = Λ̃^H = ℤ_p`,
`R_{H,n} = id` (the only choice: a `ℤ_p`-subalgebra of `ℤ_p` is `ℤ_p`). -/
def trivialTraces : (trivialQuadruple p).NormalizedTraces where
  C₂ := 1
  C₂_pos := one_pos
  n₀ _ := 0
  level _ _ := ⊤
  trace _ _ x := x
  level_le _ _ _ _ _ _ _ _ := rfl
  level_mono _ _ _ _ _ _ _ := le_rfl
  level_eq _ _ _ _ _ _ _ := ⟨fun h => ⟨h, fun _ _ => rfl⟩, fun _ => Algebra.mem_top⟩
  trace_eq _ _ _ _ _ _ _ _ := rfl
  smul_mem_level _ _ _ _ _ _ _ := Algebra.mem_top
  smul_trace _ _ _ _ _ _ _ := rfl
  trace_mem _ _ _ _ _ _ := Algebra.mem_top
  trace_add _ _ _ _ _ _ _ _ := rfl
  trace_mul _ _ _ _ _ _ _ _ := rfl
  trace_of_mem _ _ _ _ _ _ := rfl
  v_trace _ _ _ _ _ _ := le_add_of_nonneg_right (WithTop.coe_nonneg.2 zero_le_one)
  tendsto_trace _ x _ _ _ := ⟨0, fun _ _ => by
    show _ ≤ vp p (x - x)
    rw [sub_self, vp_zero]
    exact le_top⟩

/-- `(ℤ_p^×, id, ℤ_p, v_p)` satisfies (TS1)–(TS3), with the traces `trivialTraces`. -/
theorem trivialQuadruple_isTateSen : (trivialQuadruple p).IsTateSen := by
  refine ⟨fun C₁ hC₁ H₁ H₂ _ _ => ⟨1, fun _ _ => rfl, ?_, ?_⟩, trivialTraces p, 0, ?_⟩
  · show _ < vp p 1
    rw [vp_one, WithTop.coe_lt_coe]
    linarith
  · have hsub : ∀ x : H₂ ⧸ H₁.subgroupOf H₂, x = QuotientGroup.mk 1 := by
      intro x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
      rw [show y = 1 from Subtype.ext (Subsingleton.elim _ _)]
    rw [finsum_eq_single _ (QuotientGroup.mk 1) fun x hx => absurd (hsub x) hx]
    rfl
  · intro G _
    refine ⟨0, le_rfl, fun n _ γ _ _ => ?_⟩
    intro X
    have hX : ∀ y ∈ X, y = 0 := by
      rintro y ⟨z, -, rfl⟩
      exact sub_self z
    refine ⟨fun y hy => ⟨0, ⟨0, fun _ _ => rfl, (sub_self (0 : ℤ_[p])).symm⟩, ?_, ?_⟩,
      fun x hx _ => hX x hx⟩
    · rw [hX y hy]
      exact sub_self (0 : ℤ_[p])
    · rw [hX y hy]
      show vp p 0 ≤ vp p 0 + _
      rw [vp_zero, top_add]

/-- `ℤ_p(1)`: `γ ∈ Γ` acts on `ℤ_p` by `χ(γ)`. -/
def cyclotomicRep : Representation ℤ_[p] (Gamma p) ℤ_[p] where
  toFun γ := chi p γ • LinearMap.id
  map_one' := by
    ext
    simp [chi]
    rfl
  map_mul' a b := by
    ext
    simp only [LinearMap.smul_apply, LinearMap.id_apply, Module.End.mul_apply, smul_eq_mul]
    show chi p (a * b) * 1 = chi p a * (chi p b * 1)
    rw [mul_one, mul_one]
    exact Units.val_mul (α := ℤ_[p]) a b

/-- `G = 1 + pℤ_p`, the kernel of `ℤ_p^× → (ℤ/p)^×`. -/
def principalUnits : Subgroup (Gamma p) :=
  (Units.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p).toMonoidHom).ker

theorem norm_chi_sub_one_lt {γ : Gamma p} (hγ : γ ∈ principalUnits p) : ‖chi p γ - 1‖ < 1 := by
  have h : PadicInt.toZMod (chi p γ) = 1 := congrArg Units.val hγ
  have hm : chi p γ - 1 ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [RingHom.mem_ker, map_sub, h, map_one, sub_self]
  rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal] at hm
  exact PadicInt.mem_nonunits.1 hm

/-- `Γ` acts on `ℤ_p ⊗ ℤ_p(1)` by `χ(γ)`. -/
theorem tprod_cyclotomicRep (γ : Gamma p) (x : ℤ_[p] ⊗[ℤ_[p]] ℤ_[p]) :
    (Representation.ofDistribMulAction ℤ_[p] (Gamma p) ℤ_[p]).tprod (cyclotomicRep p) γ x =
      chi p γ • x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul a t =>
    rw [TensorProduct.smul_tmul']
    show a ⊗ₜ[ℤ_[p]] (chi p γ • LinearMap.id (R := ℤ_[p]) t) = (chi p γ • a) ⊗ₜ[ℤ_[p]] t
    rw [TensorProduct.smul_tmul, LinearMap.id_apply]

instance : Subsingleton (Fin (finrank ℤ_[p] ℤ_[p])) := by
  rw [finrank_self]; infer_instance

/-- `D_{H,n}(ℤ_p(1))` on `(ℤ_p^×, id, ℤ_p, v_p)` with `trivialTraces`, `G = 1 + pℤ_p`,
`n = 0`, `C_3 = 0`: the basis `1 ⊗ e` of `ℤ_p ⊗ ℤ_p(1)`, with `V_γ = χ(γ)`, `v_p(χ(γ) - 1) > 0`.
-/
def cyclotomicDescendedLattice :
    (trivialQuadruple p).DescendedLattice (trivialTraces p) (cyclotomicRep p)
      (principalUnits p) 0 0 where
  basis := Algebra.TensorProduct.basis ℤ_[p] (Module.finBasis ℤ_[p] ℤ_[p])
  fixed h i _ := by
    rw [tprod_cyclotomicRep, show (h : Gamma p) = 1 from h.2]
    exact one_smul _ _
  mem_level _ _ _ _ := Algebra.mem_top
  v_sub_one γ i j hγ := by
    rw [tprod_cyclotomicRep, map_smul, Module.Basis.repr_self, Subsingleton.elim i j,
      if_pos rfl, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    show _ < vp p _
    by_cases h0 : chi p γ - 1 = 0
    · rw [h0, vp_zero]
      exact WithTop.coe_lt_top _
    · rw [vp, if_neg h0, WithTop.coe_lt_coe, neg_pos]
      exact Real.logb_neg (one_lt_p p) (norm_pos_iff.2 h0) (norm_chi_sub_one_lt p hγ)

/-- (Degenerate) the normalised traces (TS2) of the quadruple `(ℤ_3^×, id, ℤ_3, v_3)` (`ℤ_3^×`
acting trivially, `H_0 = 1`): `Λ_{H,n} = ℤ_3`, `R_{H,n} = id`, `C_2 = 1`; with them the quadruple
satisfies (TS1)–(TS3) trivially (`trivialQuadruple_isTateSen`). Not Tate's traces on `ℂ_p`. -/
def ts2 : (trivialQuadruple 3).NormalizedTraces := trivialTraces 3

/-- (Degenerate) the descended lattice `D_{H,0}(ℤ_3(1))` on `(ℤ_3^×, id, ℤ_3, v_3)` with the
traces `ts2`, `G = 1 + 3ℤ_3`, `C_3 = 0`: basis `1 ⊗ e`, `V_γ = χ(γ)`, `v_3(χ(γ) - 1) ≥ 1 > 0`;
`H = 1` and `Λ_{H,0} = Λ̃`, so no descent takes place. -/
def dhn : (trivialQuadruple 3).DescendedLattice ts2 (cyclotomicRep 3) (principalUnits 3) 0 0 :=
  cyclotomicDescendedLattice 3

section GaloisCp

open Polynomial IntermediateField

attribute [local instance] krullTopology_t2

/-- `p` is prime. -/
theorem prime_p : p.Prime := Fact.out

/-- Galois automorphisms of `K̄/ℚ_p` preserve the spectral norm. -/
theorem norm_gal (g : Gal(PadicAlgCl p/ℚ_[p])) (x : PadicAlgCl p) : ‖g x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  simp only [spectralNorm, minpoly.algEquiv_eq]

/-- Galois automorphisms of `K̄` are uniformly continuous. -/
theorem uniformContinuous_gal (g : Gal(PadicAlgCl p/ℚ_[p])) :
    UniformContinuous (g : PadicAlgCl p → PadicAlgCl p) :=
  (AddMonoidHomClass.isometry_of_norm g (norm_gal p g)).uniformContinuous

/-- `G_{ℚ_p}` acts uniformly continuously on `K̄`. -/
instance : UniformContinuousConstSMul Gal(PadicAlgCl p/ℚ_[p]) (PadicAlgCl p) :=
  ⟨uniformContinuous_gal p⟩

theorem coe_gal_smul (g : Gal(PadicAlgCl p/ℚ_[p])) (x : PadicAlgCl p) :
    g • (x : ℂ_[p]) = ((g x : PadicAlgCl p) : ℂ_[p]) :=
  (UniformSpace.Completion.coe_smul g x).symm

theorem continuous_gal_smul (g : Gal(PadicAlgCl p/ℚ_[p])) :
    Continuous fun x : ℂ_[p] => g • x :=
  continuous_const_smul g

/-- The action of `G_{ℚ_p}` on `ℂ_p`, by continuity from `K̄`. -/
instance galAction : MulSemiringAction Gal(PadicAlgCl p/ℚ_[p]) ℂ_[p] :=
  { (inferInstance : DistribMulAction Gal(PadicAlgCl p/ℚ_[p]) ℂ_[p]) with
    smul_one := fun g => by
      rw [← UniformSpace.Completion.coe_one, coe_gal_smul, map_one]
    smul_mul := fun g x y => by
      refine UniformSpace.Completion.induction_on₂ x y
        (isClosed_eq ((continuous_gal_smul p g).comp continuous_mul)
          (((continuous_gal_smul p g).comp continuous_fst).mul
            ((continuous_gal_smul p g).comp continuous_snd))) fun a b => ?_
      rw [← UniformSpace.Completion.coe_mul, coe_gal_smul, coe_gal_smul, coe_gal_smul, map_mul,
        UniformSpace.Completion.coe_mul] }

theorem norm_smul_eq (g : Gal(PadicAlgCl p/ℚ_[p])) (x : ℂ_[p]) : ‖g • x‖ = ‖x‖ := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (continuous_norm.comp (continuous_gal_smul p g)) continuous_norm) fun a => ?_
  rw [coe_gal_smul, PadicComplex.norm_extends, PadicComplex.norm_extends, norm_gal]

theorem smul_algebraMap_padic (g : Gal(PadicAlgCl p/ℚ_[p])) (c : ℚ_[p]) :
    g • algebraMap ℚ_[p] ℂ_[p] c = algebraMap ℚ_[p] ℂ_[p] c := by
  rw [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p], ← PadicComplex.coe_eq,
    coe_gal_smul, AlgEquiv.commutes]

/-- `ℤ_p` acts on `K̄` through `ℚ_p`, uniformly continuously. -/
instance : UniformContinuousConstSMul ℤ_[p] (PadicAlgCl p) :=
  ⟨fun a => uniformContinuous_const_smul (a : ℚ_[p])⟩

/-- `ℤ_p ⊆ ℚ_p ⊆ ℂ_p`, the completion of the algebra `ℤ_p → K̄`. -/
instance padicIntAlgebra : Algebra ℤ_[p] ℂ_[p] := UniformSpace.Completion.algebra _ _

theorem algebraMap_padicInt (a : ℤ_[p]) :
    algebraMap ℤ_[p] ℂ_[p] a = algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p]) := by
  rw [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]]
  rfl

instance smulCommClass : SMulCommClass Gal(PadicAlgCl p/ℚ_[p]) ℤ_[p] ℂ_[p] where
  smul_comm g a x := by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', algebraMap_padicInt,
      smul_algebraMap_padic]

open Classical in
/-- `v = -log_p ‖·‖` on `ℂ_p`, `v(0) = ∞`. -/
def vC (x : ℂ_[p]) : WithTop ℝ := if x = 0 then ⊤ else ((-Real.logb p ‖x‖ : ℝ) : WithTop ℝ)

theorem vC_of_ne {x : ℂ_[p]} (hx : x ≠ 0) : vC p x = ((-Real.logb p ‖x‖ : ℝ) : WithTop ℝ) := by
  simp [vC, hx]

/-- `C ≤ v(x)` iff `‖x‖ ≤ p^{-C}`. -/
theorem le_vC_iff (x : ℂ_[p]) (C : ℝ) : (C : WithTop ℝ) ≤ vC p x ↔ ‖x‖ ≤ (p : ℝ) ^ (-C) := by
  by_cases hx : x = 0
  · simp [vC, hx, Real.rpow_nonneg (by linarith [one_lt_p p] : (0 : ℝ) ≤ p)]
  rw [vC_of_ne p hx, WithTop.coe_le_coe, le_neg, Real.logb_le_iff_le_rpow (one_lt_p p)
    (norm_pos_iff.2 hx)]

theorem vC_le_vC_iff {x y : ℂ_[p]} (hy : y ≠ 0) : vC p x ≤ vC p y ↔ ‖y‖ ≤ ‖x‖ := by
  by_cases hx : x = 0
  · simp [vC, hx, hy]
  rw [vC_of_ne p hx, vC_of_ne p hy, WithTop.coe_le_coe, neg_le_neg_iff,
    Real.logb_le_logb (one_lt_p p) (norm_pos_iff.2 hy) (norm_pos_iff.2 hx)]

theorem vC_mul (x y : ℂ_[p]) : vC p (x * y) = vC p x + vC p y := by
  by_cases hx : x = 0
  · simp [vC, hx]
  by_cases hy : y = 0
  · simp [vC, hy]
  rw [vC_of_ne p hx, vC_of_ne p hy, vC_of_ne p (mul_ne_zero hx hy), norm_mul,
    Real.logb_mul (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy), ← WithTop.coe_add, neg_add]

theorem norm_p_C : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have := PadicComplex.norm_extends' p (p : ℚ_[p])
  rw [Padic.norm_p] at this
  rw [← this]
  simp

theorem vC_p : vC p (p : ℂ_[p]) = 1 := by
  have hp0 : (p : ℂ_[p]) ≠ 0 := fun h => by
    have := norm_p_C p
    rw [h, norm_zero] at this
    exact (inv_pos.2 (by linarith [one_lt_p p])).ne this
  rw [vC_of_ne p hp0, norm_p_C, Real.logb_inv, Real.logb_self_eq_one (one_lt_p p), neg_neg,
    WithTop.coe_one]

/-- The `p`-adic cyclotomic character of `ℚ_p`, continuous for the Krull topology. -/
def psi : Gal(PadicAlgCl p/ℚ_[p]) →ₜ* ℤ_[p]ˣ where
  toMonoidHom := (cyclotomicCharacter (PadicAlgCl p) p).comp
    (MulSemiringAction.toRingAut Gal(PadicAlgCl p/ℚ_[p]) (PadicAlgCl p))
  continuous_toFun := cyclotomicCharacter.continuous p ℚ_[p] (PadicAlgCl p)

theorem psi_spec (g : Gal(PadicAlgCl p/ℚ_[p])) {n : ℕ} (t : PadicAlgCl p) (ht : t ^ p ^ n = 1) :
    g t = t ^ (((psi p g : ℤ_[p]ˣ) : ℤ_[p]).toZModPow n).val :=
  cyclotomicCharacter.spec p
    (MulSemiringAction.toRingAut Gal(PadicAlgCl p/ℚ_[p]) (PadicAlgCl p) g) t ht

/-- `(X + 1)`-shifted `p^{n+1}`-th cyclotomic polynomial over `ℤ`. -/
abbrev shiftedCyclotomic (n : ℕ) : ℤ[X] := (cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)

omit [Fact p.Prime] in
theorem shiftedCyclotomic_monic (n : ℕ) : (shiftedCyclotomic p n).Monic :=
  (cyclotomic.monic _ ℤ).comp_X_add_C 1

theorem shiftedCyclotomic_coeff_zero (n : ℕ) : (shiftedCyclotomic p n).coeff 0 = p := by
  rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_one, zero_add,
    eval_one_cyclotomic_prime_pow]

/-- The shifted cyclotomic polynomial is irreducible over `ℤ_p` (Eisenstein). -/
theorem shiftedCyclotomic_irreducible_padicInt (n : ℕ) :
    Irreducible ((shiftedCyclotomic p n).map (Int.castRingHom ℤ_[p])) := by
  have hE := cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p n
  have hm := (shiftedCyclotomic_monic p n).map (Int.castRingHom ℤ_[p])
  have hdeg : ((shiftedCyclotomic p n).map (Int.castRingHom ℤ_[p])).natDegree =
      (shiftedCyclotomic p n).natDegree :=
    (shiftedCyclotomic_monic p n).natDegree_map _
  have hpos : 0 < (shiftedCyclotomic p n).natDegree := by
    rw [natDegree_comp, natDegree_cyclotomic, show (X + 1 : ℤ[X]) = X + C 1 by simp,
      natDegree_X_add_C, mul_one]
    exact Nat.totient_pos.2 (pow_pos (prime_p p).pos _)
  refine irreducible_of_eisenstein_criterion (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).isPrime
    ?_ (fun k hk => ?_) ?_ ?_ hm.isPrimitive
  · rw [hm.leadingCoeff]
    exact fun h => (IsLocalRing.mem_maximalIdeal _).1 h isUnit_one
  · rw [coeff_map, PadicInt.maximalIdeal_eq_span_p]
    have hk' : k < (shiftedCyclotomic p n).natDegree := by
      rw [← hdeg]; exact (coe_lt_degree).1 hk
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hE.mem hk')
    rw [Ideal.mem_span_singleton']
    exact ⟨c, by rw [← hc]; simp⟩
  · rw [degree_eq_natDegree hm.ne_zero, hdeg]
    exact_mod_cast hpos
  · rw [coeff_map, shiftedCyclotomic_coeff_zero, PadicInt.maximalIdeal_eq_span_p,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (prime_p p).ne_zero
    have h1 : (p : ℤ_[p]) * (p * c) = p * 1 := by
      rw [mul_one]; simpa [pow_two, mul_assoc] using hc.symm
    exact PadicInt.p_nonunit (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hp0 h1))

/-- The shifted cyclotomic polynomial over `ℚ_p`. -/
abbrev shiftedCyclotomicQ (n : ℕ) : ℚ_[p][X] := (shiftedCyclotomic p n).map (Int.castRingHom ℚ_[p])

theorem shiftedCyclotomicQ_irreducible (n : ℕ) : Irreducible (shiftedCyclotomicQ p n) := by
  have h := ((shiftedCyclotomic_monic p n).map (Int.castRingHom ℤ_[p])
    ).irreducible_iff_irreducible_map_fraction_map (K := ℚ_[p]) |>.1
    (shiftedCyclotomic_irreducible_padicInt p n)
  rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap ℤ_[p] ℚ_[p]).comp
    (Int.castRingHom ℤ_[p])) (Int.castRingHom ℚ_[p])] at h

theorem minpoly_sub_one {n : ℕ} {η : PadicAlgCl p} (hη : IsPrimitiveRoot η (p ^ (n + 1))) :
    minpoly ℚ_[p] (η - 1) = shiftedCyclotomicQ p n := by
  refine (minpoly.eq_of_irreducible_of_monic (shiftedCyclotomicQ_irreducible p n) ?_
    ((shiftedCyclotomic_monic p n).map _)).symm
  show aeval (η - 1) ((shiftedCyclotomic p n).map (algebraMap ℤ ℚ_[p])) = 0
  rw [aeval_map_algebraMap, aeval_comp]
  simp only [map_add, aeval_X, map_one, sub_add_cancel]
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact (hη.isRoot_cyclotomic (pow_pos (prime_p p).pos _))

/-- Two primitive `p^{n+1}`-th roots of unity in `K̄` are Galois conjugate over `ℚ_p`. -/
theorem exists_gal_eq {n : ℕ} {ζ η : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1)))
    (hη : IsPrimitiveRoot η (p ^ (n + 1))) : ∃ g : Gal(PadicAlgCl p/ℚ_[p]), g ζ = η := by
  obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (PadicAlgCl p)).1
    ((minpoly_sub_one p hη).trans (minpoly_sub_one p hζ).symm)
  refine ⟨g, ?_⟩
  have : g (ζ - 1) = η - 1 := hg
  rwa [map_sub, map_one, sub_left_inj] at this

/-- `‖ζ - 1‖^{φ(p^{n+1})} = p⁻¹` for `ζ` a primitive `p^{n+1}`-th root of unity. -/
theorem norm_sub_one_pow {n : ℕ} {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    ‖ζ - 1‖ ^ (p ^ (n + 1)).totient = (p : ℝ)⁻¹ := by
  have hprod := congrArg (eval 1) (cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
  rw [eval_one_cyclotomic_prime_pow, eval_prod] at hprod
  have hn := congrArg norm hprod
  rw [norm_prod] at hn
  have hall : ∀ μ ∈ primitiveRoots (p ^ (n + 1)) (PadicAlgCl p),
      ‖eval 1 (X - C μ)‖ = ‖ζ - 1‖ := by
    intro μ hμ
    obtain ⟨g, hg⟩ := exists_gal_eq p hζ ((mem_primitiveRoots (pow_pos (prime_p p).pos _)).1 hμ)
    rw [eval_sub, eval_X, eval_C, norm_sub_rev, ← hg, ← norm_gal p g (ζ - 1), map_sub, map_one]
  rw [Finset.prod_congr rfl hall, Finset.prod_const, hζ.card_primitiveRoots] at hn
  rw [← hn]
  have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [Padic.norm_p] at h
  simpa [PadicAlgCl.coe_eq] using h

/-- The continuous character `a ↦ (1 + p²)^a` of `ℤ_p`. -/
def uChar : AddChar ℤ_[p] ℤ_[p] :=
  PadicInt.addChar_of_value_at_one ((p : ℤ_[p]) ^ 2)
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
      rw [norm_pow, PadicInt.norm_p]
      exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (one_lt_p p)) two_ne_zero))

theorem continuous_uChar : Continuous (uChar p) :=
  PadicInt.continuous_addChar_of_value_at_one _

theorem uChar_natCast (n : ℕ) : uChar p n = ((((1 + p ^ 2) ^ n : ℕ)) : ℤ_[p]) := by
  rw [← nsmul_one, AddChar.map_nsmul_eq_pow, uChar, PadicInt.addChar_of_value_at_one_def,
    add_comm]
  push_cast
  ring

theorem uChar_mul_eq_one {b : ℤ_[p]} (hb : uChar p b = 1) (c : ℤ_[p]) : uChar p (b * c) = 1 := by
  have h := PadicInt.denseRange_natCast.equalizer
    ((continuous_uChar p).comp (continuous_const_mul b))
    (continuous_const : Continuous fun _ : ℤ_[p] => (1 : ℤ_[p]))
    (funext fun n : ℕ => by
      simp only [Function.comp_apply]
      rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, hb, one_pow])
  exact congr_fun h c

theorem uChar_eq_one {a : ℤ_[p]} (ha : uChar p a = 1) : a = 0 := by
  by_contra h0
  have h := uChar_mul_eq_one p ha ↑(PadicInt.unitCoeff h0)⁻¹
  have e : a * ↑(PadicInt.unitCoeff h0)⁻¹ = ((p ^ a.valuation : ℕ) : ℤ_[p]) := by
    have hs := PadicInt.unitCoeff_spec h0
    generalize PadicInt.unitCoeff h0 = u at hs ⊢
    generalize a.valuation = k at hs ⊢
    rw [hs, mul_comm, ← mul_assoc, Units.inv_mul, one_mul, Nat.cast_pow]
  rw [e, uChar_natCast] at h
  have h := Nat.cast_eq_one.1 h
  have : 1 < (1 + p ^ 2) ^ p ^ (a.valuation) :=
    Nat.one_lt_pow (pow_ne_zero _ (prime_p p).ne_zero)
      (Nat.lt_add_of_pos_right (pow_pos (prime_p p).pos 2))
  omega

/-- `a ↦ (1 + p²)^a` into `ℤ_p^×`. -/
def uUnits : Multiplicative ℤ_[p] →* ℤ_[p]ˣ := (uChar p).toMonoidHom.toHomUnits

theorem continuous_uUnits : Continuous (uUnits p) := by
  rw [Units.continuous_iff]
  refine ⟨(continuous_uChar p).comp continuous_toAdd, ?_⟩
  have : (fun x => (((uUnits p x)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) =
      fun x => uChar p (-Multiplicative.toAdd x) := by
    funext x
    rw [← map_inv]
    rfl
  rw [this]
  exact (continuous_uChar p).comp (continuous_toAdd.neg)

theorem injective_uUnits : Function.Injective (uUnits p) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have : uChar p (Multiplicative.toAdd x) = 1 := congrArg Units.val hx
  exact Multiplicative.toAdd.injective (uChar_eq_one p this)

/-- `a ↦ (1 + p²)^a` as a continuous homomorphism. -/
def uHom : Multiplicative ℤ_[p] →ₜ* ℤ_[p]ˣ :=
  { uUnits p with continuous_toFun := continuous_uUnits p }

instance : CompactSpace (Multiplicative ℤ_[p]) := inferInstanceAs (CompactSpace ℤ_[p])

theorem coprime_one_add_sq (k : ℕ) : Nat.Coprime (1 + p ^ 2) (p ^ k) := by
  refine Nat.Coprime.pow_right _ ?_
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (prime_p p)]
  intro h
  have : p ∣ 1 := (Nat.dvd_add_right (dvd_pow_self p two_ne_zero)).1 (by rwa [add_comm] at h)
  exact (prime_p p).one_lt.ne' (Nat.dvd_one.1 this)

/-- `χ(g) ≡ 1 + p² (mod p^n)` for some `g` (conjugacy of primitive roots of unity). -/
theorem exists_psi_toZModPow (n : ℕ) : ∃ g : Gal(PadicAlgCl p/ℚ_[p]),
    ((psi p g : ℤ_[p]ˣ) : ℤ_[p]).toZModPow n = ((1 + p ^ 2 : ℕ) : ZMod (p ^ n)) := by
  rcases n with _ | n
  · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ (n + 1))
  obtain ⟨g, hg⟩ := exists_gal_eq p hζ (hζ.pow_of_coprime _ (coprime_one_add_sq p _))
  refine ⟨g, ?_⟩
  refine (cyclotomicCharacter.toZModPow (L := PadicAlgCl p) p
    (MulSemiringAction.toRingAut Gal(PadicAlgCl p/ℚ_[p]) (PadicAlgCl p) g)).trans
    (modularCyclotomicCharacter.unique _ _ _ fun t ht => ?_).symm
  obtain ⟨i, -, rfl⟩ := (hζ.isUnit_unit (NeZero.ne _)).eq_pow_of_mem_rootsOfUnity ht
  simp only [Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_pow]
  change (g ζ) ^ i = _
  rw [hg, ← pow_mul, ← pow_mul, ← pow_mod_orderOf ζ ((1 + p ^ 2) * i),
    ← pow_mod_orderOf ζ (i * _), ← hζ.eq_orderOf, ZMod.val_natCast, mul_comm i]
  rw [Nat.mod_mul_mod]

/-- `χ(g) = 1 + p²` for some `g` (the range of `χ` is compact). -/
theorem exists_psi_eq : ∃ g, psi p g = uUnits p (Multiplicative.ofAdd 1) := by
  have hcl : IsClosed (Set.range fun g : Gal(PadicAlgCl p/ℚ_[p]) =>
      ((psi p g : ℤ_[p]ˣ) : ℤ_[p])) :=
    (isCompact_range (Units.continuous_val.comp (map_continuous (psi p)))).isClosed
  have hmem : ((1 + p ^ 2 : ℕ) : ℤ_[p]) ∈ closure (Set.range fun g : Gal(PadicAlgCl p/ℚ_[p]) =>
      ((psi p g : ℤ_[p]ˣ) : ℤ_[p])) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
    obtain ⟨g, hg⟩ := exists_psi_toZModPow p k
    refine ⟨_, ⟨g, rfl⟩, lt_of_le_of_lt ?_ hk⟩
    rw [dist_comm, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, hg, map_natCast, sub_self]
  obtain ⟨g, hg⟩ := hcl.closure_eq ▸ hmem
  have hg : ((psi p g : ℤ_[p]ˣ) : ℤ_[p]) = ((1 + p ^ 2 : ℕ) : ℤ_[p]) := hg
  refine ⟨g, Units.ext ?_⟩
  change _ = uChar p (1 : ℤ_[p])
  rw [hg, show (1 : ℤ_[p]) = ((1 : ℕ) : ℤ_[p]) from Nat.cast_one.symm, uChar_natCast, pow_one]

/-- `(1 + p²)^{ℤ_p} ⊆ χ(G_{ℚ_p})`. -/
theorem range_uUnits_subset : Set.range (uUnits p) ⊆ Set.range (psi p) := by
  obtain ⟨g, hg⟩ := exists_psi_eq p
  have hcl : IsClosed (Set.range (psi p)) := (isCompact_range (map_continuous (psi p))).isClosed
  have hS : IsClosed {a : ℤ_[p] | uUnits p (Multiplicative.ofAdd a) ∈ Set.range (psi p)} :=
    hcl.preimage ((continuous_uUnits p).comp continuous_ofAdd)
  have hN : Set.range ((↑) : ℕ → ℤ_[p]) ⊆
      {a | uUnits p (Multiplicative.ofAdd a) ∈ Set.range (psi p)} := by
    rintro _ ⟨n, rfl⟩
    refine ⟨g ^ n, ?_⟩
    rw [map_pow, hg, ← map_pow, ← ofAdd_nsmul, nsmul_one]
  rintro _ ⟨a, rfl⟩
  have := closure_minimal hN hS
    ((PadicInt.denseRange_natCast (p := p)).closure_eq ▸ Set.mem_univ (Multiplicative.toAdd a))
  exact this

/-- `1 + p² ℤ_p ⊆ (1 + p²)^{ℤ_p}` (counting in `(ℤ/p^{n+2})^×`). -/
theorem mem_range_uUnits_of_norm {w : ℤ_[p]ˣ} (hw : ‖(w : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)) :
    w ∈ Set.range (uUnits p) := by
  have h2 : PadicInt.toZModPow 2 (w : ℤ_[p]) = 1 := by
    have := (PadicInt.norm_le_pow_iff_mem_span_pow _ 2).1 (by exact_mod_cast hw)
    rwa [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
  have happrox : ∀ n : ℕ, ∃ k : ℕ, PadicInt.toZModPow (n + 2) (((1 + p ^ 2) ^ k : ℕ) : ℤ_[p]) =
      PadicInt.toZModPow (n + 2) (w : ℤ_[p]) := by
    intro n
    have hdvd : p ^ 2 ∣ p ^ (n + 2) := pow_dvd_pow p (by omega)
    have : NeZero (p ^ (n + 2)) := ⟨pow_ne_zero _ (prime_p p).ne_zero⟩
    have : NeZero (p ^ 2) := ⟨pow_ne_zero _ (prime_p p).ne_zero⟩
    let π := ZMod.unitsMap hdvd
    let u : (ZMod (p ^ (n + 2)))ˣ := ZMod.unitOfCoprime _ (coprime_one_add_sq p (n + 2))
    have hu_val : (u : ZMod (p ^ (n + 2))) = ((1 + p ^ 2 : ℕ) : ZMod (p ^ (n + 2))) := rfl
    have hord : orderOf u = p ^ n := by
      rw [← orderOf_units, hu_val]
      have := ZMod.orderOf_one_add_mul_prime_pow (prime_p p) 2 two_ne_zero
        (by have := (prime_p p).two_le; omega) 1
        (fun h => (prime_p p).one_lt.ne'
          (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)) n
      push_cast at this ⊢
      simpa using this
    have hcardG : Nat.card (ZMod (p ^ (n + 2)))ˣ = p ^ (n + 1) * (p - 1) := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow_succ (prime_p p)]
    have hcardH : Nat.card (ZMod (p ^ 2))ˣ = p * (p - 1) := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow_succ (prime_p p), pow_one]
    have hker : Nat.card π.ker = p ^ n := by
      have h1 := Subgroup.card_mul_index π.ker
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 (ZMod.unitsMap_surjective hdvd),
        Subgroup.card_top, hcardG, hcardH] at h1
      have hp1 : 0 < p * (p - 1) :=
        Nat.mul_pos (prime_p p).pos (by have := (prime_p p).two_le; omega)
      apply Nat.eq_of_mul_eq_mul_right hp1
      rw [h1]
      ring
    have hle : Subgroup.zpowers u ≤ π.ker := by
      rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
      ext
      rw [Units.val_one]
      show ZMod.castHom hdvd (ZMod (p ^ 2)) ((1 + p ^ 2 : ℕ) : ZMod (p ^ (n + 2))) = 1
      rw [map_natCast, Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_one]
    have heq : Subgroup.zpowers u = π.ker :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [hker, Nat.card_zpowers, hord])
    let w' : (ZMod (p ^ (n + 2)))ˣ := Units.map (PadicInt.toZModPow (n + 2)).toMonoidHom w
    have hw' : w' ∈ π.ker := by
      rw [MonoidHom.mem_ker]
      ext
      rw [Units.val_one]
      have := congrArg (fun f => f (w : ℤ_[p]))
        (PadicInt.zmod_cast_comp_toZModPow (p := p) 2 (n + 2) (by omega))
      simp only [RingHom.comp_apply] at this
      exact this.trans h2
    rw [← heq, ← mem_powers_iff_mem_zpowers] at hw'
    obtain ⟨k, hk⟩ := hw'
    have hk : u ^ k = w' := hk
    refine ⟨k, ?_⟩
    rw [map_natCast, Nat.cast_pow, ← hu_val, ← Units.val_pow_eq_pow_val, hk]
    rfl
  have hcl : IsClosed (Set.range fun a : ℤ_[p] => uChar p a) :=
    (isCompact_range (continuous_uChar p)).isClosed
  have hmem : (w : ℤ_[p]) ∈ closure (Set.range fun a : ℤ_[p] => uChar p a) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
    obtain ⟨k, hk⟩ := happrox n
    refine ⟨_, ⟨(k : ℤ_[p]), rfl⟩, lt_of_le_of_lt ?_ hn⟩
    have : ‖(w : ℤ_[p]) - uChar p k‖ ≤ (p : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
      rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
        map_sub, uChar_natCast, hk, sub_self]
    rw [dist_eq_norm]
    exact this.trans (zpow_le_zpow_right₀ (one_lt_p p).le (by push_cast; omega))
  obtain ⟨a, ha⟩ := hcl.closure_eq ▸ hmem
  exact ⟨Multiplicative.ofAdd a, Units.ext ha⟩

/-- `χ(G_{ℚ_p})` is open in `ℤ_p^×`: a subgroup containing `1 + p²ℤ_p`. -/
theorem isOpen_range_psi : IsOpen (Set.range (psi p)) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨g, rfl⟩
  let W : Set ℤ_[p]ˣ := {w | ‖(((psi p g)⁻¹ * w : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)}
  have hW : IsOpen W := by
    have hb := IsUltrametricDist.isOpen_closedBall (1 : ℤ_[p])
      (zpow_pos (by linarith [one_lt_p p] : (0 : ℝ) < p) (-2 : ℤ)).ne'
    have hc : Continuous fun w : ℤ_[p]ˣ => (((psi p g)⁻¹ * w : ℤ_[p]ˣ) : ℤ_[p]) :=
      Units.continuous_val.comp (continuous_const.mul continuous_id)
    convert hb.preimage hc using 1
    ext w
    simp [W, dist_eq_norm]
  have hxW : psi p g ∈ W := by
    simp only [W, Set.mem_ofPred_eq, inv_mul_cancel, Units.val_one, sub_self, norm_zero]
    positivity
  refine Filter.mem_of_superset (hW.mem_nhds hxW) fun y hy => ?_
  obtain ⟨h, hh⟩ := range_uUnits_subset p (mem_range_uUnits_of_norm p hy)
  exact ⟨g * h, by rw [map_mul, hh, mul_inv_cancel_left]⟩

/-- The Tate–Sen quadruple `(G_{ℚ_p}, χ, ℂ_p, v_p)` (Fontaine–Ouyang, Example 3.39, `K = ℚ_p`):
`G_{ℚ_p}` profinite, `χ` the cyclotomic character with open image, `ℂ_p` with `v_p = -log_p ‖·‖`
and the continuous isometric Galois action. -/
def cpQuadruple : TateSenQuadruple p Gal(PadicAlgCl p/ℚ_[p]) ℂ_[p] where
  χ := psi p
  isOpen_range := isOpen_range_psi p
  v := vC p
  v_eq_top_iff x := by by_cases hx : x = 0 <;> simp [vC, hx]
  v_mul x y := (vC_mul p x y).ge
  v_add x y := by
    by_cases hxy : x + y = 0
    · simp [vC, hxy]
    rcases le_total ‖x‖ ‖y‖ with h | h
    · refine min_le_of_right_le ((vC_le_vC_iff p hxy).2 ?_)
      exact (PadicComplex.isNonarchimedean p x y).trans (max_le h le_rfl)
    · refine min_le_of_left_le ((vC_le_vC_iff p hxy).2 ?_)
      exact (PadicComplex.isNonarchimedean p x y).trans (max_le le_rfl h)
  v_p_pos := by rw [vC_p]; exact_mod_cast zero_lt_one
  v_p_mul x := vC_mul p _ x
  complete s hs := by
    have hc : CauchySeq s := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (one_lt_p p))
      obtain ⟨N, hN⟩ := hs n
      refine ⟨N, fun m hm k hk => ?_⟩
      rw [dist_eq_norm]
      have h := (le_vC_iff p (s m - s k) n).1 (hN m hm k hk)
      refine lt_of_le_of_lt h ?_
      rwa [Real.rpow_neg (by linarith [one_lt_p p]), Real.rpow_natCast, ← inv_pow]
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨x, fun C => ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx ((p : ℝ) ^ (-C))
      (Real.rpow_pos_of_pos (by linarith [one_lt_p p]) _)
    refine ⟨N, fun n hn => (le_vC_iff p _ C).2 ?_⟩
    rw [← dist_eq_norm]
    exact (hN n hn).le
  v_smul g x := by
    by_cases hx : x = 0
    · simp [hx]
    have hgx : g • x ≠ 0 := fun h => hx (by
      rw [← norm_eq_zero, ← norm_smul_eq p g, h, norm_zero])
    rw [vC_of_ne p hx, vC_of_ne p hgx, norm_smul_eq]
  continuous_orbit x C := by
    have hpos : 0 < (p : ℝ) ^ (-C) := Real.rpow_pos_of_pos (by linarith [one_lt_p p]) _
    obtain ⟨y, hy⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt x hpos
    have hy' : ‖x - (y : ℂ_[p])‖ ≤ (p : ℝ) ^ (-C) := by rw [← dist_eq_norm]; exact hy.le
    have hfin : FiniteDimensional ℚ_[p] ℚ_[p]⟮y⟯ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
    refine Filter.mem_of_superset ((IntermediateField.fixingSubgroup_isOpen
      ℚ_[p]⟮y⟯).mem_nhds (Subgroup.one_mem _)) fun g hg => ?_
    have hgy : g y = y := hg ⟨y, IntermediateField.mem_adjoin_simple_self ℚ_[p] y⟩
    refine (le_vC_iff p _ C).2 ?_
    have e : g • x - x = g • (x - (y : ℂ_[p])) - (x - (y : ℂ_[p])) := by
      rw [smul_sub, coe_gal_smul, hgy]
      ring
    rw [e, sub_eq_add_neg]
    refine (PadicComplex.isNonarchimedean p _ _).trans ?_
    rw [norm_neg, norm_smul_eq]
    exact max_le hy' hy'

end GaloisCp

/-- The Tate–Sen quadruple `(G_{ℚ_3}, χ, ℂ_3, v_3)` of Fontaine–Ouyang, Example 3.39 (§3.4.1,
pdf p. 64) at `K = ℚ_3`: `Gal(K̄/ℚ_3)` acting continuously and isometrically on `ℂ_3`, `χ` the
`3`-adic cyclotomic character (open image `⊇ 1 + 9ℤ_3`), `v_3 = -log_3 ‖·‖`. -/
def tsq : TateSenQuadruple 3 Gal(PadicAlgCl 3/ℚ_[3]) ℂ_[3] := cpQuadruple 3

end NT.Witnesses.NumberTheory.PAdicHodge.Sen.Operator
