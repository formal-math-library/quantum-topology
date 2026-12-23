import Canon.NumberTheory.PAdicHodge.PotentiallySemistable
import Mathlib.LinearAlgebra.Dual.Lemmas

open Polynomial TensorProduct CategoryTheory PAdicHodge

noncomputable section

namespace PotentiallySemistableSanity

variable (p : ℕ) [Fact p.Prime]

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

/-- The trivial action of `SignGrp` on `B = ℚ_p`. -/
def trivAct : SignGrp → ℚ_[p] →ₐ[ℚ_[p]] ℚ_[p] := fun _ ↦ AlgHom.id ℚ_[p] ℚ_[p]

/-- Every open subgroup of `SignGrp` is everything. -/
theorem mem_openSubgroup (U : OpenSubgroup SignGrp) (g : SignGrp) : g ∈ U := by
  rcases (TopologicalSpace.isOpen_top_iff _).1 U.isOpen with h | h
  · have h1 : (1 : SignGrp) ∈ (U : Set SignGrp) := U.one_mem
    rw [h] at h1
    exact absurd h1 (Set.notMem_empty _)
  · rw [← SetLike.mem_coe, h]
    trivial

/-- `1 ⊗ 1` is moved by `-1` under the sign representation. -/
theorem map_neg_one_tmul_one :
    AlgebraTensorModule.map (trivAct p SignGrp.neg).toLinearMap (signRep p SignGrp.neg)
      ((1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (1 : ℚ_[p])) ≠ 1 ⊗ₜ 1 := by
  intro h
  have h2 := congrArg (TensorProduct.lid ℚ_[p] ℚ_[p]) h
  simp only [AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply, trivAct, AlgHom.coe_id,
    id_eq, signRep_neg, TensorProduct.lid_tmul, one_smul] at h2
  norm_num at h2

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

/-- The zero representation of `G`. -/
abbrev zeroRep (G : Type) [Group G] : FDRep ℚ_[p] G :=
  FDRep.of (Representation.trivial ℚ_[p] G PUnit)

theorem isContinuousRep_zeroRep (G : Type) [Group G] [TopologicalSpace G] :
    IsContinuousRep p (zeroRep p G) := fun _ ↦ by
  let _ : TopologicalSpace (zeroRep p G) := moduleTopology ℚ_[p] _
  exact continuous_const

/-- The trivial one-dimensional representation `ℚ_p` of `G`. -/
abbrev oneRep (G : Type) [Group G] : FDRep ℚ_[p] G :=
  FDRep.of (Representation.trivial ℚ_[p] G ℚ_[p])

theorem isContinuousRep_oneRep (G : Type) [Group G] [TopologicalSpace G] :
    IsContinuousRep p (oneRep p G) := fun v ↦ by
  let _ : TopologicalSpace (oneRep p G) := moduleTopology ℚ_[p] _
  exact (continuous_const (y := v)).congr fun _ ↦ rfl

theorem finrank_oneRep (G : Type) [Group G] : Module.finrank ℚ_[p] (oneRep p G) = 1 :=
  Module.finrank_self ℚ_[p]

section Relative

variable {G : Type} [Group G] {K₀ B V : Type*} [Field K₀] [CommRing B] [Algebra K₀ B]
  [Algebra ℚ_[p] B] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ B] [AddCommGroup V] [Module ℚ_[p] V]

/-- `L = K̄` (`G_L = 1`): `B^{G_L} = B`. -/
theorem fixedSubalgebra_bot (act : G → B →ₐ[K₀] B) (hact : act 1 = AlgHom.id K₀ B) :
    fixedSubalgebra act ⊥ = ⊤ := by
  refine eq_top_iff.2 fun b _ h hh ↦ ?_
  rw [Subgroup.mem_bot.1 hh, hact, AlgHom.id_apply]

omit [Algebra ℚ_[p] K₀] in
/-- `B_cris^{G_K} = K₀`. -/
theorem mem_fixedSubalgebra_top_iff {Kbar K Bcris BdR : Type*} [NormedField Kbar] [Field K]
    [MulSemiringAction G Kbar] [CommRing Bcris] [Field BdR] [Algebra K₀ Bcris]
    [Algebra ℚ_[p] Bcris] [Algebra K BdR] [Algebra Bcris BdR] [Algebra Kbar BdR]
    (P : PeriodData p K₀ K Kbar G Bcris BdR) (b : Bcris) :
    b ∈ fixedSubalgebra P.act ⊤ ↔ b ∈ Set.range (algebraMap K₀ Bcris) :=
  ⟨fun h ↦ (P.mem_range_iff_forall_act b).2 fun g ↦ h g (Subgroup.mem_top g),
    fun h g _ ↦ (P.mem_range_iff_forall_act b).1 h g⟩

/-- For `L = K`, `D_{B,L}(V)` is the upstream `D_B(V) = (B ⊗ V)^G`. -/
theorem relInvariants_top (act : G → B →ₐ[K₀] B) (ρ : Representation ℚ_[p] G V) :
    (relInvariants p act ⊤ ρ : Set (B ⊗[ℚ_[p]] V)) = PeriodData.invariants p act ρ := by
  ext x
  simp only [SetLike.mem_coe, PeriodData.invariants, Submodule.mem_iInf, LinearMap.mem_eqLocus,
    LinearMap.id_coe, id_eq]
  exact ⟨fun h g ↦ h g (Subgroup.mem_top g), fun h g _ ↦ h g⟩

/-- `L = K̄`: `D_{B,K̄}(V) = B ⊗ V`, whatever the action. -/
theorem mem_relInvariants_bot (act : G → B →ₐ[K₀] B) (hact : act 1 = AlgHom.id K₀ B)
    (ρ : Representation ℚ_[p] G V) (x : B ⊗[ℚ_[p]] V) : x ∈ relInvariants p act ⊥ ρ := by
  intro h hh
  rw [Subgroup.mem_bot.1 hh, hact, map_one]
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b w => simp only [AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply, AlgHom.id_apply,
      Module.End.one_apply]
  | add y z hy hz => rw [map_add, hy, hz]

/-- `g ⊗ 1` on `B ⊗ ℚ_p` is `g` on `B` under `B ⊗ ℚ_p ≅ B`. -/
theorem rid_map_trivial (act : G → B →ₐ[K₀] B) (g : G) (y : B ⊗[ℚ_[p]] ℚ_[p]) :
    AlgebraTensorModule.rid ℚ_[p] B B (AlgebraTensorModule.map (act g).toLinearMap
      (Representation.trivial ℚ_[p] G ℚ_[p] g) y) =
      act g (AlgebraTensorModule.rid ℚ_[p] B B y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b a =>
    simp only [AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply, Representation.trivial_apply,
      AlgebraTensorModule.rid_tmul]
    rw [← algebraMap_smul K₀ a, ← algebraMap_smul K₀ a, map_smul]
  | add y z hy hz => simp only [map_add, hy, hz]

/-- `(B ⊗ ℚ_p)^{G_L} ≅ B^{G_L}` as `B^{G_L}`-modules (`V` trivial, one-dimensional). -/
def relInvariantsOneEquiv (act : G → B →ₐ[K₀] B) (H : Subgroup G) :
    relInvariants p act H (Representation.trivial ℚ_[p] G ℚ_[p]) ≃ₗ[fixedSubalgebra act H]
      fixedSubalgebra act H where
  toFun x := ⟨AlgebraTensorModule.rid ℚ_[p] B B x, fun h hh ↦ by
    rw [← rid_map_trivial, x.2 h hh]⟩
  invFun s := ⟨(s : B) ⊗ₜ 1, fun h hh ↦ by
    rw [← (AlgebraTensorModule.rid ℚ_[p] B B).injective.eq_iff, rid_map_trivial,
      AlgebraTensorModule.rid_tmul, one_smul, s.2 h hh]⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' s x := Subtype.ext (map_smul (AlgebraTensorModule.rid ℚ_[p] B B) (s : B) x.1)
  left_inv x := Subtype.ext ((AlgebraTensorModule.rid ℚ_[p] B B).symm_apply_apply x.1)
  right_inv s := Subtype.ext (by simp only [AlgebraTensorModule.rid_tmul, one_smul])

/-- `dim_{B^{G_L}} (B ⊗ ℚ_p)^{G_L} = 1`. -/
theorem finrank_relInvariants_one [Nontrivial B] (act : G → B →ₐ[K₀] B) (H : Subgroup G) :
    Module.finrank (fixedSubalgebra act H)
      (relInvariants p act H (Representation.trivial ℚ_[p] G ℚ_[p])) = 1 :=
  (relInvariantsOneEquiv p act H).finrank_eq.trans (Module.finrank_self _)

/-- `⋃_L (B ⊗ ℚ_p)^{G_L} ≅ P₀` as `P₀`-modules (`V` trivial, one-dimensional). -/
def smoothVectorsOneEquiv [TopologicalSpace G] (act : G → B →ₐ[K₀] B) :
    smoothVectors p act (Representation.trivial ℚ_[p] G ℚ_[p]) ≃ₗ[smoothSubalgebra act]
      smoothSubalgebra act where
  toFun x := ⟨AlgebraTensorModule.rid ℚ_[p] B B x, by
    obtain ⟨U, hU⟩ := x.2
    exact ⟨U, fun h hh ↦ by rw [← rid_map_trivial, hU h hh]⟩⟩
  invFun s := ⟨(s : B) ⊗ₜ 1, by
    obtain ⟨U, hU⟩ := s.2
    exact ⟨U, fun h hh ↦ by
      rw [← (AlgebraTensorModule.rid ℚ_[p] B B).injective.eq_iff, rid_map_trivial,
        AlgebraTensorModule.rid_tmul, one_smul, hU h hh]⟩⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' s x := Subtype.ext (map_smul (AlgebraTensorModule.rid ℚ_[p] B B) (s : B) x.1)
  left_inv x := Subtype.ext ((AlgebraTensorModule.rid ℚ_[p] B B).symm_apply_apply x.1)
  right_inv s := Subtype.ext (by simp only [AlgebraTensorModule.rid_tmul, one_smul])

/-- `dim_{P₀} ⋃_L (B ⊗ ℚ_p)^{G_L} = 1`. -/
theorem finrank_smoothVectors_one [TopologicalSpace G] [Nontrivial B] (act : G → B →ₐ[K₀] B) :
    Module.finrank (smoothSubalgebra act)
      (smoothVectors p act (Representation.trivial ℚ_[p] G ℚ_[p])) = 1 :=
  (smoothVectorsOneEquiv p act).finrank_eq.trans (Module.finrank_self _)

end Relative

/-- `B_cris ≠ 0`, since `κ` is not a coboundary. -/
theorem bcris_nontrivial {Kbar K₀ K Bcris BdR : Type*} {G : Type} [Group G] [NormedField Kbar]
    [Field K₀] [Field K] [MulSemiringAction G Kbar] [CommRing Bcris] [Field BdR] [Algebra K₀ Bcris]
    [Algebra ℚ_[p] Bcris] [Algebra K BdR] [Algebra Bcris BdR] [Algebra Kbar BdR]
    (P : PeriodData p K₀ K Kbar G Bcris BdR) : Nontrivial Bcris := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  obtain ⟨g, hg⟩ := P.cocycle_not_coboundary 0
  exact hg (Subsingleton.elim _ _)

/-- `(ℚ_p ⊗ sign)^{G}` does not contain `1 ⊗ 1`: `D_{B,L}` sees `ρ`. -/
theorem one_tmul_one_not_mem_relInvariants :
    (1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (1 : ℚ_[p]) ∉ relInvariants p (trivAct p) ⊤ (signRep p) :=
  fun h ↦ map_neg_one_tmul_one p (h SignGrp.neg (Subgroup.mem_top _))

/-- With only `G` open, `P₀ = B^G`. -/
theorem mem_smoothSubalgebra_signGrp_iff {K₀ B : Type*} [Field K₀] [CommRing B] [Algebra K₀ B]
    (act : SignGrp → B →ₐ[K₀] B) (b : B) :
    b ∈ smoothSubalgebra act ↔ ∀ g, act g b = b :=
  ⟨fun ⟨U, hU⟩ g ↦ hU g (mem_openSubgroup U g), fun h ↦ ⟨⊤, fun g _ ↦ h g⟩⟩

/-- With only `G` open, `1 ⊗ 1 ∉ D_pst(sign)`: only open `G_L` count. -/
theorem one_tmul_one_not_mem_smoothVectors :
    (1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (1 : ℚ_[p]) ∉ smoothVectors p (trivAct p) (signRep p) :=
  fun ⟨U, hU⟩ ↦ map_neg_one_tmul_one p (hU SignGrp.neg (mem_openSubgroup U _))

section Generic

variable {Kbar : Type*} [NormedField Kbar] [NormedAlgebra ℚ_[p] Kbar] {Bcris : Type*}
  [CommRing Bcris] [Algebra ℚ_[p] Bcris] {K₀ K : Type*} [Field K₀] [Field K] [Algebra K₀ Bcris]
  [Algebra K₀ K] {G : Type} [Group G] [MulSemiringAction G Kbar] {BdR : Type*} [Field BdR]
  [Algebra Bcris BdR] [Algebra Kbar BdR] [Algebra K BdR] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] {V : Type*}
  [AddCommGroup V] [Module ℚ_[p] V] [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K]
  [IsScalarTower ℚ_[p] K BdR] [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar]
  [IsScalarTower K Kbar BdR] [IsScalarTower ℚ_[p] K Kbar]

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR]
  [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar] [IsScalarTower K Kbar BdR]
  [IsScalarTower ℚ_[p] K Kbar] in
/-- `D_st,L(V) ⊆ D_pst(V)` for every finite `L`. -/
theorem relInvariants_subset_smoothVectors [TopologicalSpace G]
    (P : PeriodData p K₀ K Kbar G Bcris BdR) (ρ : Representation ℚ_[p] G V) (U : OpenSubgroup G)
    (x : Bst Bcris ⊗[ℚ_[p]] V) (hx : x ∈ relInvariants p (P.bstAction p) (U : Subgroup G) ρ) :
    x ∈ smoothVectors p (P.bstAction p) ρ :=
  ⟨U, hx⟩

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR]
  [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar] [IsScalarTower K Kbar BdR]
  [IsScalarTower ℚ_[p] K Kbar] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] in
/-- For discrete `G` (`L = K̄` allowed), `P₀ = B_cris`. -/
theorem mem_smoothSubalgebra_of_discrete [TopologicalSpace G] [DiscreteTopology G]
    (P : PeriodData p K₀ K Kbar G Bcris BdR) (b : Bcris) : b ∈ smoothSubalgebra P.act :=
  ⟨{ toSubgroup := ⊥, isOpen' := isOpen_discrete _ }, fun h hh ↦ by
    rw [show h = 1 from Subgroup.mem_bot.1 hh, P.act_one, AlgHom.id_apply]⟩

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR]
  [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar] [IsScalarTower K Kbar BdR]
  [IsScalarTower ℚ_[p] K Kbar] in
/-- For discrete `G` (`L = K̄` allowed), `D_pcris(V) = B_cris ⊗ V`. -/
theorem mem_smoothVectors_of_discrete [TopologicalSpace G] [DiscreteTopology G]
    (P : PeriodData p K₀ K Kbar G Bcris BdR) (ρ : Representation ℚ_[p] G V)
    (x : Bcris ⊗[ℚ_[p]] V) : x ∈ smoothVectors p P.act ρ :=
  ⟨{ toSubgroup := ⊥, isOpen' := isOpen_discrete _ }, fun h hh ↦ by
    have h1 : h = 1 := Subgroup.mem_bot.1 hh
    rw [h1, P.act_one, map_one]
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b w => simp only [AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply,
        AlgHom.id_apply, Module.End.one_apply]
    | add y z hy hz => rw [map_add, hy, hz]⟩

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [IsScalarTower K₀ K BdR] [Algebra ℚ_[p] K₀]
  [IsScalarTower ℚ_[p] K₀ Bcris] [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR]
  [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar] [IsScalarTower K Kbar BdR]
  [IsScalarTower ℚ_[p] K Kbar] in
/-- `g` on `B_dR` moves `ℓ = log([p̃]/p)` by `κ(g)`. -/
theorem actDRAlgHom_logQuot (P : PeriodData p K₀ K Kbar G Bcris BdR) (g : G) :
    P.actDRAlgHom p g P.logQuot = P.logQuot + algebraMap Bcris BdR (P.cocycle g) :=
  P.actDR_logQuot g

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [IsScalarTower K₀ K BdR] [Algebra ℚ_[p] K₀]
  [IsScalarTower ℚ_[p] K₀ Bcris] [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR]
  [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar] [IsScalarTower K Kbar BdR]
  [IsScalarTower ℚ_[p] K Kbar] in
/-- `g` on `B_dR` extends `g` on `B_cris`. -/
theorem actDRAlgHom_algebraMap (P : PeriodData p K₀ K Kbar G Bcris BdR) (g : G) (b : Bcris) :
    P.actDRAlgHom p g (algebraMap Bcris BdR b) = algebraMap Bcris BdR (P.act g b) :=
  P.actDR_algebraMap_bcris g b

/-- `N(θ x) = θ((N_v ⊗ 1)_K x)`. -/
theorem ddrMonodromy_apply (P : PeriodData p K₀ K Kbar G Bcris BdR) (v : KbarValuation p Kbar)
    (log : GaloisLogarithm p Kbar G) (ρ : Representation ℚ_[p] G V)
    (hθ : Function.Injective ((dstToDeRham p P log ρ).liftBaseChange K))
    (x : K ⊗[K₀] PeriodData.invariants p (P.bstAction p) ρ) :
    (ddrMonodromy p P v log ρ hθ ⟨_, LinearMap.mem_range_self _ x⟩ : BdR ⊗[ℚ_[p]] V) =
      (dstToDeRham p P log ρ).liftBaseChange K ((dstMonodromy p P v ρ).baseChange K x) := by
  have e : (⟨_, LinearMap.mem_range_self _ x⟩ :
      LinearMap.range ((dstToDeRham p P log ρ).liftBaseChange K)) =
      LinearEquiv.ofInjective _ hθ x := Subtype.ext (by rw [LinearEquiv.ofInjective_apply])
  rw [e]
  simp only [ddrMonodromy, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearEquiv.ofInjective_apply]

/-- `N` kills `θ(1 ⊗ d)` for `d ∈ D_st(V)` with `N d = 0` (e.g. `d ∈ D_cris(V)`). -/
theorem ddrMonodromy_tmul_eq_zero (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (v : KbarValuation p Kbar) (log : GaloisLogarithm p Kbar G) (ρ : Representation ℚ_[p] G V)
    (hθ : Function.Injective ((dstToDeRham p P log ρ).liftBaseChange K))
    (d : PeriodData.invariants p (P.bstAction p) ρ) (hd : dstMonodromy p P v ρ d = 0) :
    ddrMonodromy p P v log ρ hθ ⟨_, LinearMap.mem_range_self _ ((1 : K) ⊗ₜ d)⟩ = 0 := by
  apply Subtype.ext
  rw [ddrMonodromy_apply, LinearMap.baseChange_tmul, hd, tmul_zero, map_zero]
  rfl

omit [Algebra K₀ K] [IsScalarTower K₀ K BdR] [IsScalarTower ℚ_[p] K BdR] in
/-- `φ(ι(d)) = ι(φ d)` on the `K₀`-structure. -/
theorem ddrFrobenius_apply (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (log : GaloisLogarithm p Kbar G) (ρ : Representation ℚ_[p] G V)
    (hι : Function.Injective (dstToDeRham p P log ρ))
    (d : PeriodData.invariants p (P.bstAction p) ρ) :
    (ddrFrobenius p P log ρ hι ⟨_, LinearMap.mem_range_self _ d⟩ : BdR ⊗[ℚ_[p]] V) =
      dstToDeRham p P log ρ (dstFrobenius p P ρ d) := by
  have e : (⟨_, LinearMap.mem_range_self _ d⟩ : LinearMap.range (dstToDeRham p P log ρ)) =
      LinearEquiv.ofInjective _ hι d := Subtype.ext (by rw [LinearEquiv.ofInjective_apply])
  rw [e]
  simp only [ddrFrobenius, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearEquiv.ofInjective_apply]

/-- Change of `v`: if `v(p) = a v₀(p)` then `N = a N₀` on `D_dR(V)`. -/
theorem ddrMonodromy_change_v (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (v v₀ : KbarValuation p Kbar) (log : GaloisLogarithm p Kbar G) (ρ : Representation ℚ_[p] G V)
    (hθ : Function.Injective ((dstToDeRham p P log ρ).liftBaseChange K)) (a : ℚ)
    (ha : (v.toAddValuation (p : Kbar)).untopD 0 = a * (v₀.toAddValuation (p : Kbar)).untopD 0) :
    ddrMonodromy p P v log ρ hθ = (a : K) • ddrMonodromy p P v₀ log ρ hθ := by
  have hN : ∀ f : Bst Bcris, Bst.monodromy p v f = (a : K₀) • Bst.monodromy p v₀ f := fun f ↦ by
    rw [← map_ratCast (algebraMap ℚ_[p] K₀), algebraMap_smul, ← algebraMap_smul Bcris (a : ℚ_[p])]
    simp only [Bst.monodromy, LinearMap.smul_apply, ha, Rat.cast_mul, map_mul, neg_smul, mul_smul,
      smul_neg]
  have hD : dstMonodromy p P v ρ = (a : K₀) • dstMonodromy p P v₀ ρ :=
    LinearMap.ext fun x ↦ Subtype.ext <| by
      rw [LinearMap.smul_apply, Submodule.coe_smul]
      simp only [dstMonodromy, LinearMap.coe_restrict_apply]
      generalize (x : Bst Bcris ⊗[ℚ_[p]] V) = y
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, smul_zero]
      | tmul b w =>
        rw [AlgebraTensorModule.map_tmul, AlgebraTensorModule.map_tmul, smul_tmul',
          LinearMap.coe_restrictScalars, LinearMap.coe_restrictScalars, hN]
      | add y z hy hz => rw [map_add, map_add, smul_add, hy, hz]
  refine LinearMap.ext fun ⟨_, x, hx⟩ ↦ Subtype.ext ?_
  subst hx
  rw [LinearMap.smul_apply, Submodule.coe_smul, ddrMonodromy_apply, ddrMonodromy_apply, hD,
    LinearMap.baseChange_smul, LinearMap.smul_apply, ← algebraMap_smul K, map_ratCast, map_smul]

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR]
  [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar] [IsScalarTower K Kbar BdR]
  [IsScalarTower ℚ_[p] K Kbar] in
/-- `1 ⊗ v ∈ D_st(V)` for trivial `V`. -/
theorem one_tmul_mem_invariants (P : PeriodData p K₀ K Kbar G Bcris BdR) (w : V) :
    (1 : Bst Bcris) ⊗ₜ[ℚ_[p]] w ∈
      PeriodData.invariants p (P.bstAction p) (Representation.trivial ℚ_[p] G V) := by
  simp [PeriodData.invariants]

/-- The vector `1 ⊗ v` of `D_st(V)` for trivial `V`. -/
def unitVec (P : PeriodData p K₀ K Kbar G Bcris BdR) (w : V) :
    PeriodData.invariants p (P.bstAction p) (Representation.trivial ℚ_[p] G V) :=
  ⟨1 ⊗ₜ w, one_tmul_mem_invariants p P w⟩

omit [Algebra K₀ K] [IsScalarTower K₀ K BdR] [IsScalarTower ℚ_[p] K BdR] in
/-- For trivial `V`, `φ` fixes `ι_log(1 ⊗ v)` (`φ(1) = 1` on `B_st`). -/
theorem ddrFrobenius_unitVec (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (log : GaloisLogarithm p Kbar G) (w : V)
    (hι : Function.Injective (dstToDeRham p P log (Representation.trivial ℚ_[p] G V))) :
    ddrFrobenius p P log (Representation.trivial ℚ_[p] G V) hι
      ⟨dstToDeRham p P log _ (unitVec p P w), LinearMap.mem_range_self _ _⟩ =
      ⟨dstToDeRham p P log _ (unitVec p P w), LinearMap.mem_range_self _ _⟩ := by
  have key : dstFrobenius p P (Representation.trivial ℚ_[p] G V) (unitVec p P w) =
      unitVec p P w := by
    apply Subtype.ext
    simp [dstFrobenius, unitVec]
  exact Subtype.ext (by rw [ddrFrobenius_apply, key])

variable [TopologicalSpace G]

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR]
  [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar] [IsScalarTower K Kbar BdR]
  [IsScalarTower ℚ_[p] K Kbar] in
/-- The zero representation is semi-stable over every `L`. -/
theorem isSemistableOver_zero (P : PeriodData p K₀ K Kbar G Bcris BdR) (H : Subgroup G) :
    IsSemistableOver p P H (zeroRep p G) := by
  refine ⟨isContinuousRep_zeroRep p G, ?_⟩
  have : Subsingleton (relInvariants p (P.bstAction p) H (zeroRep p G).ρ) :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  have : Subsingleton (zeroRep p G) := inferInstanceAs (Subsingleton PUnit)
  have := bcris_nontrivial p P
  rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR]
  [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar] [IsScalarTower K Kbar BdR]
  [IsScalarTower ℚ_[p] K Kbar] in
/-- The zero representation has good reduction over every `L`. -/
theorem hasGoodReductionOver_zero (P : PeriodData p K₀ K Kbar G Bcris BdR) (H : Subgroup G) :
    HasGoodReductionOver p P H (zeroRep p G) := by
  refine ⟨isContinuousRep_zeroRep p G, ?_⟩
  have : Subsingleton (relInvariants p P.act H (zeroRep p G).ρ) :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  have : Subsingleton (zeroRep p G) := inferInstanceAs (Subsingleton PUnit)
  have := bcris_nontrivial p P
  rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR]
  [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar] [IsScalarTower K Kbar BdR]
  [IsScalarTower ℚ_[p] K Kbar] in
/-- The zero representation is potentially crystalline. -/
theorem isPotentiallyCrystalline_zero (P : PeriodData p K₀ K Kbar G Bcris BdR) :
    IsPotentiallyCrystalline p P (zeroRep p G) := by
  refine ⟨isContinuousRep_zeroRep p G, ?_⟩
  have : Subsingleton (smoothVectors p P.act (zeroRep p G).ρ) :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  have : Subsingleton (zeroRep p G) := inferInstanceAs (Subsingleton PUnit)
  have := bcris_nontrivial p P
  rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR]
  [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar] [IsScalarTower K Kbar BdR]
  [IsScalarTower ℚ_[p] K Kbar] in
/-- The zero representation is potentially semi-stable. -/
theorem isPotentiallySemistable_zero (P : PeriodData p K₀ K Kbar G Bcris BdR) :
    IsPotentiallySemistable p P (zeroRep p G) := by
  refine ⟨isContinuousRep_zeroRep p G, ?_⟩
  have : Subsingleton (smoothVectors p (P.bstAction p) (zeroRep p G).ρ) :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  have : Subsingleton (zeroRep p G) := inferInstanceAs (Subsingleton PUnit)
  have := bcris_nontrivial p P
  rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR]
  [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar] [IsScalarTower K Kbar BdR]
  [IsScalarTower ℚ_[p] K Kbar] in
/-- The trivial `ℚ_p` is semi-stable over every `L` (`dim_{L₀} (B_st ⊗ ℚ_p)^{G_L} = 1`). -/
theorem isSemistableOver_oneRep (P : PeriodData p K₀ K Kbar G Bcris BdR) (H : Subgroup G) :
    IsSemistableOver p P H (oneRep p G) := by
  have := bcris_nontrivial p P
  exact ⟨isContinuousRep_oneRep p G, (finrank_relInvariants_one p (P.bstAction p) H).trans
    (finrank_oneRep p G).symm⟩

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR]
  [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar] [IsScalarTower K Kbar BdR]
  [IsScalarTower ℚ_[p] K Kbar] in
/-- The trivial `ℚ_p` has good reduction over every `L` (`dim_{L₀} (B_cris ⊗ ℚ_p)^{G_L} = 1`). -/
theorem hasGoodReductionOver_oneRep (P : PeriodData p K₀ K Kbar G Bcris BdR) (H : Subgroup G) :
    HasGoodReductionOver p P H (oneRep p G) := by
  have := bcris_nontrivial p P
  exact ⟨isContinuousRep_oneRep p G, (finrank_relInvariants_one p P.act H).trans
    (finrank_oneRep p G).symm⟩

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR]
  [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar] [IsScalarTower K Kbar BdR]
  [IsScalarTower ℚ_[p] K Kbar] in
/-- The trivial `ℚ_p` is potentially crystalline (`dim_{P₀} D_pcris(ℚ_p) = 1`). -/
theorem isPotentiallyCrystalline_oneRep (P : PeriodData p K₀ K Kbar G Bcris BdR) :
    IsPotentiallyCrystalline p P (oneRep p G) := by
  have := bcris_nontrivial p P
  exact ⟨isContinuousRep_oneRep p G, (finrank_smoothVectors_one p P.act).trans
    (finrank_oneRep p G).symm⟩

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR]
  [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar] [IsScalarTower K Kbar BdR]
  [IsScalarTower ℚ_[p] K Kbar] in
/-- The trivial `ℚ_p` is potentially semi-stable (`dim_{P₀} D_pst(ℚ_p) = 1`). -/
theorem isPotentiallySemistable_oneRep (P : PeriodData p K₀ K Kbar G Bcris BdR) :
    IsPotentiallySemistable p P (oneRep p G) := by
  have := bcris_nontrivial p P
  exact ⟨isContinuousRep_oneRep p G, (finrank_smoothVectors_one p (P.bstAction p)).trans
    (finrank_oneRep p G).symm⟩

variable {L₀ L D : Type*} [Field L₀] [Field L] [Algebra L₀ L] [Algebra L₀ Bcris] [Algebra L BdR]
  [Algebra L₀ BdR] [IsScalarTower L₀ L BdR] [IsScalarTower L₀ Bcris BdR] {σ : L₀ →+* L₀}
  [RingHomSurjective σ] [MulSemiringAction G L₀] [MulSemiringAction G L]
  {hG : ∀ (g : G) (a : L₀), algebraMap L₀ L (g • a) = g • algebraMap L₀ L a} [AddCommGroup D]
  [Module L₀ D] [Algebra ℚ_[p] L₀] [IsScalarTower ℚ_[p] L₀ Bcris]

omit [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR]
  [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K]
  [IsScalarTower ℚ_[p] K BdR] [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar]
  [IsScalarTower K Kbar BdR] [IsScalarTower ℚ_[p] K Kbar] [TopologicalSpace G]
  [RingHomSurjective σ] in
/-- `1 ⊗ d ∉ V_st,L(D)` when `φ d ≠ d`, since `φ(1 ⊗ d) = φ(1) ⊗ φ d = 1 ⊗ φ d`. -/
theorem one_tmul_not_mem_vstRel_of_phi (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (v : KbarValuation p Kbar) (ι : Bst Bcris →ₐ[Bcris] BdR) (M : FilteredPhiNModule p σ G L hG D)
    (hσ : ∀ a, P.frobenius (algebraMap L₀ Bcris a) = algebraMap L₀ Bcris (σ a)) (d : D)
    (hd : M.phi d ≠ d) : (1 : Bst Bcris) ⊗ₜ[L₀] d ∉ vstRel p P v ι M hσ := by
  intro hx
  have h1 := hx.2.1
  simp only [TensorProduct.map_tmul, LinearMap.coe_mk, AddHom.coe_mk, map_one] at h1
  have := bcris_nontrivial p P
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual L₀ (Bst Bcris), φ 1 ≠ 0 := by
    by_contra hcon
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff L₀ (1 : Bst Bcris)).1
      fun φ ↦ not_not.1 fun hφ ↦ hcon ⟨φ, hφ⟩)
  have h2 := congrArg (fun z ↦ TensorProduct.lid L₀ D (LinearMap.rTensor D φ z)) h1
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h2
  exact hd (smul_right_injective D hφ h2)

omit [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR]
  [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K]
  [IsScalarTower ℚ_[p] K BdR] [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar]
  [IsScalarTower K Kbar BdR] [IsScalarTower ℚ_[p] K Kbar] [TopologicalSpace G]
  [RingHomSurjective σ] in
/-- `V_st,L(D) = 0` when `Fil^0 D_L = 0` and `ι_L⁻¹(L · Fil^1 B_dR) = 0`: then
`Fil^0 ((B_st)_L ⊗ D_L) = 0`, and the `Fil^0` conjunct alone excludes every `x ≠ 0`. -/
theorem vstRel_eq_bot_of_fil (P : PeriodData p K₀ K Kbar G Bcris BdR) (v : KbarValuation p Kbar)
    (ι : Bst Bcris →ₐ[Bcris] BdR) (M : FilteredPhiNModule p σ G L hG D)
    (hσ : ∀ a, P.frobenius (algebraMap L₀ Bcris a) = algebraMap L₀ Bcris (σ a))
    (hM : M.fil 0 = ⊥)
    (hι : (Submodule.span L (P.fil 1 : Set BdR)).comap
      ((ι.restrictScalars L₀).toLinearMap.liftBaseChange L) = ⊥) :
    vstRel p P v ι M hσ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  by_contra hx0
  have hbot : FilteredPhiNModule.tensorFil (fun i ↦ (Submodule.span L (P.fil i : Set BdR)).comap
      ((ι.restrictScalars L₀).toLinearMap.liftBaseChange L)) M.fil 0 = ⊥ := by
    refine iSup_eq_bot.2 fun a ↦ ?_
    beta_reduce
    rcases le_or_gt a 0 with ha | ha
    · rw [eq_bot_iff.2 ((M.fil_antitone (by omega : (0 : ℤ) ≤ 0 - a)).trans hM.le),
        Submodule.map₂_bot_right]
    · rw [eq_bot_iff.2 ((Submodule.comap_mono (Submodule.span_mono
        (SetLike.coe_subset_coe.2 (P.fil_antitone (by omega : (1 : ℤ) ≤ a))))).trans hι.le),
        Submodule.map₂_bot_left]
  have hfil := hx.2.2
  rw [hbot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hfil
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual L₀ (Bst Bcris ⊗[L₀] D), f x ≠ 0 := by
    by_contra hcon
    exact hx0 ((Module.forall_dual_apply_eq_zero_iff L₀ x).1
      fun f ↦ not_not.1 fun hf ↦ hcon ⟨f, hf⟩)
  have h2 := congrArg (fun z ↦ TensorProduct.rid L₀ L (LinearMap.lTensor L f z)) hfil
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero] at h2
  exact hf ((smul_eq_zero.1 h2).resolve_right one_ne_zero)

omit [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR]
  [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K]
  [IsScalarTower ℚ_[p] K BdR] [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar]
  [IsScalarTower K Kbar BdR] [IsScalarTower ℚ_[p] K Kbar] [TopologicalSpace G]
  [RingHomSurjective σ] in
/-- `1 ⊗ d ∉ V_st,L(D)` when `N d ≠ 0`, since `N(1 ⊗ d) = 1 ⊗ N d`. -/
theorem one_tmul_not_mem_vstRel (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (v : KbarValuation p Kbar) (ι : Bst Bcris →ₐ[Bcris] BdR) (M : FilteredPhiNModule p σ G L hG D)
    (hσ : ∀ a, P.frobenius (algebraMap L₀ Bcris a) = algebraMap L₀ Bcris (σ a)) (d : D)
    (hd : M.monodromy d ≠ 0) : (1 : Bst Bcris) ⊗ₜ[L₀] d ∉ vstRel p P v ι M hσ := by
  intro hx
  have h1 := hx.1
  simp [Bst.monodromy] at h1
  have := bcris_nontrivial p P
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual L₀ (Bst Bcris), φ 1 ≠ 0 := by
    by_contra hcon
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff L₀ (1 : Bst Bcris)).1
      fun φ ↦ not_not.1 fun hφ ↦ hcon ⟨φ, hφ⟩)
  have h2 := congrArg (fun z ↦ TensorProduct.lid L₀ D (LinearMap.rTensor D φ z)) h1
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_zero] at h2
  exact hd ((smul_eq_zero.1 h2).resolve_left hφ)

omit [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR]
  [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K]
  [IsScalarTower ℚ_[p] K BdR] [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar]
  [IsScalarTower K Kbar BdR] [IsScalarTower ℚ_[p] K Kbar] [TopologicalSpace G]
  [RingHomSurjective σ] in
/-- `1 ⊗ d ∈ V_st,L(D)` when `φ d = d`, `N d = 0`, `1 ⊗ d ∈ Fil^0 D_L` and `1 ∈ Fil^0 B_dR` (for
the unit object `L₀` and `d = 1`: `V_st,L(L₀) ∋ 1 ⊗ 1`). -/
theorem one_tmul_mem_vstRel (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (v : KbarValuation p Kbar) (ι : Bst Bcris →ₐ[Bcris] BdR) (M : FilteredPhiNModule p σ G L hG D)
    (hσ : ∀ a, P.frobenius (algebraMap L₀ Bcris a) = algebraMap L₀ Bcris (σ a)) (d : D)
    (hφ : M.phi d = d) (hN : M.monodromy d = 0) (hF : (1 : L) ⊗ₜ[L₀] d ∈ M.fil 0)
    (h1 : (1 : BdR) ∈ P.fil 0) : (1 : Bst Bcris) ⊗ₜ[L₀] d ∈ vstRel p P v ι M hσ := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.coe_restrictScalars,
      Bst.monodromy, LinearMap.smul_apply, derivative_one, smul_zero, zero_tmul, LinearMap.id_coe,
      id_eq, hN, tmul_zero, add_zero]
  · simp only [TensorProduct.map_tmul, LinearMap.coe_mk, AddHom.coe_mk, map_one, hφ]
  · rw [AlgebraTensorModule.distribBaseChange_tmul]
    refine Submodule.mem_iSup_of_mem 0 (Submodule.apply_mem_map₂ _ ?_ ?_)
    · rw [Submodule.mem_comap, LinearMap.liftBaseChange_tmul, AlgHom.toLinearMap_apply,
        AlgHom.coe_restrictScalars', map_one, one_smul]
      exact Submodule.subset_span h1
    · rw [sub_self]
      exact hF

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] [Algebra ℚ_[p] BdR]
  [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR] [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar]
  [IsScalarTower K Kbar BdR] [IsScalarTower ℚ_[p] K Kbar] [TopologicalSpace G] [Algebra L BdR]
  [Algebra L₀ BdR] [IsScalarTower L₀ L BdR] [IsScalarTower L₀ Bcris BdR] [RingHomSurjective σ]
  [Algebra ℚ_[p] L₀] [IsScalarTower ℚ_[p] L₀ Bcris] in
/-- `g(1 ⊗ d) = 1 ⊗ g d`: the diagonal action sees the action on `D`. -/
theorem vstAction_one_tmul (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (M : FilteredPhiNModule p σ G L hG D)
    (hact : ∀ g a, P.act g (algebraMap L₀ Bcris a) = algebraMap L₀ Bcris (g • a)) (g : G) (d : D) :
    vstAction p P M hact g ((1 : Bst Bcris) ⊗ₜ d) = 1 ⊗ₜ M.act g d := by
  simp only [vstAction, TensorProduct.map_tmul, LinearMap.coe_mk, AddHom.coe_mk, map_one]

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] [Algebra ℚ_[p] BdR]
  [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR] [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar]
  [IsScalarTower K Kbar BdR] [IsScalarTower ℚ_[p] K Kbar] [TopologicalSpace G] [Algebra L BdR]
  [Algebra L₀ BdR] [IsScalarTower L₀ L BdR] [IsScalarTower L₀ Bcris BdR] [RingHomSurjective σ]
  [Algebra ℚ_[p] L₀] [IsScalarTower ℚ_[p] L₀ Bcris] in
/-- `g = 1` acts as the identity: `1` fixes `B_cris` and `D`, and `κ(1) = 0`. -/
theorem vstAction_one (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (M : FilteredPhiNModule p σ G L hG D)
    (hact : ∀ g a, P.act g (algebraMap L₀ Bcris a) = algebraMap L₀ Bcris (g • a))
    (x : Bst Bcris ⊗[L₀] D) : vstAction p P M hact 1 x = x := by
  have hκ : P.cocycle 1 = 0 := by
    have h := P.cocycle_mul 1 1
    rw [mul_one, P.act_one, AlgHom.id_apply] at h
    exact left_eq_add.1 h
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul b d =>
    simp only [vstAction, TensorProduct.map_tmul, LinearMap.coe_mk, AddHom.coe_mk, M.act_one,
      PeriodData.bstAction, P.act_one, hκ, map_zero, add_zero, AlgHom.coe_comp,
      AlgHom.coe_restrictScalars', coe_mapAlgHom, Function.comp_apply, aeval_X_left,
      AlgHom.id_apply, AlgHom.id_toRingHom, Polynomial.map_id]
  | add y z hy hz => rw [map_add, hy, hz]

omit [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR]
  [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K]
  [IsScalarTower ℚ_[p] K BdR] [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar]
  [IsScalarTower K Kbar BdR] [IsScalarTower ℚ_[p] K Kbar] [TopologicalSpace G]
  [RingHomSurjective σ] in
/-- On `V_st,L(D)`, `(N_v ⊗ 1) x = −(1 ⊗ N) x`: the monodromy of `B_st ⊗ D` is `N ⊗ 1 + 1 ⊗ N`. -/
theorem vstRel_monodromy (P : PeriodData p K₀ K Kbar G Bcris BdR) (v : KbarValuation p Kbar)
    (ι : Bst Bcris →ₐ[Bcris] BdR) (M : FilteredPhiNModule p σ G L hG D)
    (hσ : ∀ a, P.frobenius (algebraMap L₀ Bcris a) = algebraMap L₀ Bcris (σ a))
    (x : Bst Bcris ⊗[L₀] D) (hx : x ∈ vstRel p P v ι M hσ) :
    TensorProduct.map ((Bst.monodromy p v).restrictScalars L₀) LinearMap.id x =
      -TensorProduct.map LinearMap.id M.monodromy x :=
  eq_neg_of_add_eq_zero_left hx.1

variable [IsScalarTower ℚ_[p] L₀ BdR]

omit [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR]
  [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR] [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar]
  [IsScalarTower K Kbar BdR] [IsScalarTower ℚ_[p] K Kbar] [TopologicalSpace G]
  [RingHomSurjective σ] in
/-- A nonzero `D` has no period embedding onto `{0}`. -/
theorem not_isPeriodEmbedding_zero [Nontrivial D] (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (v : KbarValuation p Kbar) (log : GaloisLogarithm p Kbar G)
    (M : FilteredPhiNModule p σ G L hG D) (W : FDRep ℚ_[p] G)
    (e : D →ₗ[L₀] Bst Bcris ⊗[ℚ_[p]] W) : ¬ M.IsPeriodEmbedding p P v log W {0} e := by
  rintro ⟨hinj, hrange, -⟩
  obtain ⟨d, hd⟩ := exists_ne (0 : D)
  have h1 : e d ∈ ({0} : Set (Bst Bcris ⊗[ℚ_[p]] W)) := hrange ▸ Set.mem_range_self d
  exact hd (hinj (by rw [Set.mem_singleton_iff.1 h1, map_zero]))

omit [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR]
  [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR] [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar]
  [IsScalarTower K Kbar BdR] [IsScalarTower ℚ_[p] K Kbar] [TopologicalSpace G]
  [RingHomSurjective σ] in
/-- A period embedding carries `N` to `N_v ⊗ 1`. -/
theorem IsPeriodEmbedding.monodromy (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (v : KbarValuation p Kbar) (log : GaloisLogarithm p Kbar G)
    (M : FilteredPhiNModule p σ G L hG D) (W : FDRep ℚ_[p] G) (X : Set (Bst Bcris ⊗[ℚ_[p]] W))
    (e : D →ₗ[L₀] Bst Bcris ⊗[ℚ_[p]] W) (he : M.IsPeriodEmbedding p P v log W X e) (d : D) :
    e (M.monodromy d) = bstTensorMonodromy (K₀ := K₀) (V := W) p v (e d) :=
  he.2.2.2.1 d

omit [Algebra K₀ K] [IsScalarTower K₀ K BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR]
  [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar] [IsScalarTower K Kbar BdR]
  [IsScalarTower ℚ_[p] K Kbar] [RingHomSurjective σ] in
/-- If some `h ∈ G_L` moves `D`, then `D ∉ MF^ad_{L/K}(φ, N)`. -/
theorem not_isAdmissibleOver_of_act (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (v : KbarValuation p Kbar) (log : GaloisLogarithm p Kbar G) (H : Subgroup G)
    (M : FilteredPhiNModule p σ G L hG D) (h : G) (hh : h ∈ H) (d : D) (hd : M.act h d ≠ d) :
    ¬ M.IsAdmissibleOver p P v log H :=
  fun hM ↦ hd (hM.2.2.1 h hh d)

omit [Algebra K₀ K] [IsScalarTower K₀ K BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR]
  [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar] [IsScalarTower K Kbar BdR]
  [IsScalarTower ℚ_[p] K Kbar] [RingHomSurjective σ] in
/-- If `L₀ ≠ B_cris^{G_L}`, then `D ∉ MF^ad_{L/K}(φ, N)`. -/
theorem not_isAdmissibleOver_of_coeff (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (v : KbarValuation p Kbar) (log : GaloisLogarithm p Kbar G) (H : Subgroup G)
    (M : FilteredPhiNModule p σ G L hG D) (b : Bcris) (hb : b ∈ fixedSubalgebra P.act H)
    (hb' : b ∉ Set.range (algebraMap L₀ Bcris)) : ¬ M.IsAdmissibleOver p P v log H :=
  fun hM ↦ hb' ((hM.1 b).2 hb)

omit [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR]
  [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR] [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar]
  [IsScalarTower K Kbar BdR] [IsScalarTower ℚ_[p] K Kbar] [RingHomSurjective σ] in
/-- A non-discrete `D` is not an admissible discrete module. -/
theorem not_isAdmissibleDiscrete_of_not_isOpen (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (v : KbarValuation p Kbar) (log : GaloisLogarithm p Kbar G)
    (M : FilteredPhiNModule p σ G L hG D) (d : D) (hd : ¬ IsOpen {g : G | M.act g d = d}) :
    ¬ M.IsAdmissibleDiscrete p P v log :=
  fun hM ↦ hd (hM.2.2.1 d)

omit [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR]
  [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR] [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar]
  [IsScalarTower K Kbar BdR] [IsScalarTower ℚ_[p] K Kbar] [RingHomSurjective σ] in
/-- If `L₀ ≠ P₀`, then `D ∉ MF^ad_{K/K}(φ, N)`. -/
theorem not_isAdmissibleDiscrete_of_coeff (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (v : KbarValuation p Kbar) (log : GaloisLogarithm p Kbar G)
    (M : FilteredPhiNModule p σ G L hG D) (b : Bcris) (hb : b ∈ smoothSubalgebra P.act)
    (hb' : b ∉ Set.range (algebraMap L₀ Bcris)) : ¬ M.IsAdmissibleDiscrete p P v log :=
  fun hM ↦ hb' ((hM.1 b).2 hb)

end Generic

section ZeroModule

variable {Kbar : Type*} [NormedField Kbar] [NormedAlgebra ℚ_[p] Kbar] {Bcris : Type*}
  [CommRing Bcris] [Algebra ℚ_[p] Bcris] {K₀ K : Type*} [Field K₀] [Field K] [Algebra K₀ Bcris]
  [Algebra K₀ K] {G : Type} [Group G] [MulSemiringAction G Kbar] {BdR : Type*} [Field BdR]
  [Algebra Bcris BdR] [Algebra Kbar BdR] [Algebra K BdR] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris]
  [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR] [IsScalarTower ℚ_[p] K₀ BdR]
  [Algebra K Kbar] [IsScalarTower K Kbar BdR] [IsScalarTower ℚ_[p] K Kbar] [TopologicalSpace G]
  {L₀ L : Type*} [Field L₀] [Field L] [Algebra L₀ L] [Algebra L₀ Bcris] [Algebra L BdR]
  [Algebra L₀ BdR] [IsScalarTower L₀ L BdR] [IsScalarTower L₀ Bcris BdR] {σ : L₀ →+* L₀}
  [RingHomSurjective σ] [MulSemiringAction G L₀] [MulSemiringAction G L]
  {hG : ∀ (g : G) (a : L₀), algebraMap L₀ L (g • a) = g • algebraMap L₀ L a}
  [Algebra ℚ_[p] L₀] [IsScalarTower ℚ_[p] L₀ Bcris] [IsScalarTower ℚ_[p] L₀ BdR]

/-- The zero filtered `(φ, N, G)`-module on `PUnit`. -/
def zeroPhiN : FilteredPhiNModule p σ G L hG PUnit where
  phi := 0
  phi_injective := fun _ _ _ ↦ Subsingleton.elim _ _
  monodromy := 0
  monodromy_phi := fun _ ↦ Subsingleton.elim _ _
  act := fun _ ↦ 0
  act_one := fun _ ↦ Subsingleton.elim _ _
  act_mul := fun _ _ _ ↦ Subsingleton.elim _ _
  act_phi := fun _ _ ↦ Subsingleton.elim _ _
  act_monodromy := fun _ _ ↦ Subsingleton.elim _ _
  fil := fun _ ↦ ⊥
  fil_antitone := fun _ _ _ ↦ le_rfl
  iSup_fil := ((Submodule.subsingleton_iff L).2 inferInstance).elim _ _
  iInf_fil := ((Submodule.subsingleton_iff L).2 inferInstance).elim _ _
  map_mem_fil := fun _ _ x _ ↦ by rw [Subsingleton.elim x 0, map_zero]; exact zero_mem _

omit [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR]
  [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR] [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar]
  [IsScalarTower K Kbar BdR] [IsScalarTower ℚ_[p] K Kbar] [TopologicalSpace G]
  [RingHomSurjective σ] in
/-- `0 : 0 → B_st ⊗ 0` is a period embedding onto any `X ∋ 0`. -/
theorem zeroPhiN_isPeriodEmbedding (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (v : KbarValuation p Kbar) (log : GaloisLogarithm p Kbar G)
    (X : Set (Bst Bcris ⊗[ℚ_[p]] zeroRep p G)) (hX : 0 ∈ X) :
    (zeroPhiN p (σ := σ) (L := L) (hG := hG)).IsPeriodEmbedding p P v log (zeroRep p G) X 0 := by
  have : Subsingleton (zeroRep p G) := inferInstanceAs (Subsingleton PUnit)
  refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, Set.ext fun x ↦ ?_, fun _ ↦ Subsingleton.elim _ _,
    fun _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _,
    fun _ ↦ ((Submodule.subsingleton_iff L).2 inferInstance).elim _ _⟩
  rw [Subsingleton.elim x 0]
  exact ⟨fun _ ↦ hX, fun _ ↦ ⟨PUnit.unit, LinearMap.zero_apply _⟩⟩

omit [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR] [Algebra K Kbar] [IsScalarTower K Kbar BdR]
  [IsScalarTower ℚ_[p] K Kbar] in
/-- `0 ∈ MF^ad_{K/K}(φ, N)` over `(L₀, L) = (K₀, K)` (`H = G`), given `K = B_dR^G`. -/
theorem zeroPhiN_isAdmissibleOver_top [MulSemiringAction G K₀] [MulSemiringAction G K]
    {σ₀ : K₀ →+* K₀} [RingHomSurjective σ₀]
    {hG₀ : ∀ (g : G) (a : K₀), algebraMap K₀ K (g • a) = g • algebraMap K₀ K a}
    (P : PeriodData p K₀ K Kbar G Bcris BdR) (v : KbarValuation p Kbar)
    (log : GaloisLogarithm p Kbar G)
    (hK : ∀ b, b ∈ Set.range (algebraMap K BdR) ↔ b ∈ fixedSubalgebra (P.actDRAlgHom p) ⊤) :
    (zeroPhiN p (σ := σ₀) (L := K) (hG := hG₀)).IsAdmissibleOver p P v log ⊤ :=
  ⟨fun b ↦ (mem_fixedSubalgebra_top_iff p P b).symm, hK, fun _ _ _ ↦ Subsingleton.elim _ _,
    zeroRep p G, 0, isSemistableOver_zero p P ⊤,
    zeroPhiN_isPeriodEmbedding p P v log _ (zero_mem _)⟩

omit [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR]
  [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR] [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar]
  [IsScalarTower K Kbar BdR] [IsScalarTower ℚ_[p] K Kbar] [RingHomSurjective σ] in
/-- `0 ∈ MF^ad_{K/K}(φ, N)` as a discrete module over `(L₀, L) = (P₀, K̄)`. -/
theorem zeroPhiN_isAdmissibleDiscrete [Algebra L₀ Kbar] [IsScalarTower L₀ Kbar BdR]
    {hGbar : ∀ (g : G) (a : L₀), algebraMap L₀ Kbar (g • a) = g • algebraMap L₀ Kbar a}
    (P : PeriodData p K₀ K Kbar G Bcris BdR) (v : KbarValuation p Kbar)
    (log : GaloisLogarithm p Kbar G)
    (hP₀ : ∀ b, b ∈ Set.range (algebraMap L₀ Bcris) ↔ b ∈ smoothSubalgebra P.act) :
    (zeroPhiN p (σ := σ) (L := Kbar) (hG := hGbar)).IsAdmissibleDiscrete p P v log :=
  ⟨hP₀, fun _ ↦ Iff.rfl, fun _ ↦ by
    convert isOpen_univ
    exact Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _,
    zeroRep p G, 0, isPotentiallySemistable_zero p P,
    zeroPhiN_isPeriodEmbedding p P v log _ (zero_mem _)⟩

end ZeroModule

section Sign

variable {Kbar : Type*} [NormedField Kbar] {Bcris : Type*} [CommRing Bcris] [Algebra ℚ_[p] Bcris]
  {K₀ K : Type*} [Field K₀] [Field K] [Algebra K₀ Bcris] [MulSemiringAction SignGrp Kbar]
  {BdR : Type*} [Field BdR] [Algebra Bcris BdR] [Algebra Kbar BdR] [Algebra K BdR]
  [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris]

/-- The discontinuous sign representation is not semi-stable over any `L`. -/
theorem not_isSemistableOver_signRep (P : PeriodData p K₀ K Kbar SignGrp Bcris BdR)
    (H : Subgroup SignGrp) : ¬ IsSemistableOver p P H (FDRep.of (signRep p)) :=
  fun h ↦ not_isContinuousRep_signRep p h.1

/-- The discontinuous sign representation has good reduction over no `L`. -/
theorem not_hasGoodReductionOver_signRep (P : PeriodData p K₀ K Kbar SignGrp Bcris BdR)
    (H : Subgroup SignGrp) : ¬ HasGoodReductionOver p P H (FDRep.of (signRep p)) :=
  fun h ↦ not_isContinuousRep_signRep p h.1

/-- The discontinuous sign representation is not potentially crystalline. -/
theorem not_isPotentiallyCrystalline_signRep (P : PeriodData p K₀ K Kbar SignGrp Bcris BdR) :
    ¬ IsPotentiallyCrystalline p P (FDRep.of (signRep p)) :=
  fun h ↦ not_isContinuousRep_signRep p h.1

/-- The discontinuous sign representation is not potentially semi-stable. -/
theorem not_isPotentiallySemistable_signRep (P : PeriodData p K₀ K Kbar SignGrp Bcris BdR) :
    ¬ IsPotentiallySemistable p P (FDRep.of (signRep p)) :=
  fun h ↦ not_isContinuousRep_signRep p h.1

end Sign

/-- No realization takes the discontinuous sign representation as a value. -/
theorem not_exists_pAdicRealization_signRep :
    ¬ ∃ R : PAdicRealization p SignGrp (Discrete Unit),
      R.functor.obj ⟨()⟩ = FDRep.of (signRep p) := by
  rintro ⟨R, hR⟩
  have h := R.isContinuous ⟨()⟩
  rw [hR] at h
  exact not_isContinuousRep_signRep p h

/-- Every category of motives has a realization (the constant functor at `0`). -/
theorem nonempty_pAdicRealization (G : Type) [Group G] [TopologicalSpace G] (𝓜 : Type*)
    [Category 𝓜] : Nonempty (PAdicRealization p G 𝓜) :=
  ⟨{ functor := (Functor.const 𝓜).obj (zeroRep p G)
     isContinuous := fun _ ↦ isContinuousRep_zeroRep p G }⟩

end PotentiallySemistableSanity
