import Canon.NumberTheory.PAdicHodge.Crystalline
import Canon.NumberTheory.PAdicHodge.SemistablePeriodRing.Sanity

open Polynomial TensorProduct CategoryTheory PAdicHodge

noncomputable section

namespace CrystallineSanity

variable (p : ℕ) [Fact p.Prime]

/-- The sign representation of `ℤˣ` on `ℚ_p`. -/
def signRep : Representation ℚ_[p] ℤˣ ℚ_[p] :=
  (algebraMap ℤ (Module.End ℚ_[p] ℚ_[p])).toMonoidHom.comp (Units.coeHom ℤ)

theorem signRep_neg (x : ℚ_[p]) : signRep p (-1) x = -x := by
  show (((((-1 : ℤˣ) : ℤ) : Module.End ℚ_[p] ℚ_[p])) x) = -x
  simp only [Units.val_neg, Units.val_one, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    LinearMap.neg_apply, Module.End.one_apply]

/-- The trivial action of `ℤˣ` on `B = ℚ_p`. -/
def trivAct : ℤˣ → ℚ_[p] →ₐ[ℚ_[p]] ℚ_[p] := fun _ ↦ AlgHom.id ℚ_[p] ℚ_[p]

/-- The trivial representation `ℚ_p` of `G`. -/
abbrev oneRep (G : Type) [Group G] : FDRep ℚ_[p] G :=
  FDRep.of (Representation.trivial ℚ_[p] G ℚ_[p])

/-- The Tate twist `ℚ_p(i)` attached to a character `χ : G → ℚ_p^×`: `g` acts by `χ(g)^i`. -/
def tateTwist {G : Type} [Group G] (χ : G →* ℚ_[p]ˣ) (i : ℤ) : Representation ℚ_[p] G ℚ_[p] :=
  (Algebra.lsmul ℚ_[p] ℚ_[p] ℚ_[p]).toMonoidHom.comp
    ((Units.coeHom ℚ_[p]).comp ((zpowGroupHom i).comp χ))

/-- `D_B(sign) = 0` for `B = ℚ_p` with the trivial action: `G` acts on `B ⊗ V` diagonally, so the
sign twist kills every invariant (a `D_B` ignoring the action on `V` would give `ℚ_p`). -/
theorem subsingleton_invariantsFunctor_signRep :
    Subsingleton ((invariantsFunctor p (trivAct p)).obj (FDRep.of (signRep p))) := by
  suffices h : ∀ x : PeriodData.invariants p (trivAct p) (signRep p), x = 0 from
    ⟨fun x y ↦ (h x).trans (h y).symm⟩
  intro x
  have hx := x.2
  simp only [PeriodData.invariants, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_coe,
    id_eq] at hx
  have key : ∀ y : ℚ_[p] ⊗[ℚ_[p]] ℚ_[p],
      AlgebraTensorModule.map (trivAct p (-1)).toLinearMap (signRep p (-1)) y = -y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, neg_zero]
    | tmul b w =>
      simp only [AlgebraTensorModule.map_tmul, trivAct, AlgHom.toLinearMap_apply, AlgHom.coe_id,
        id_eq, signRep_neg, tmul_neg]
    | add y z hy hz => rw [map_add, hy, hz, neg_add]
  have h := hx (-1)
  rw [key] at h
  have h2 := congrArg (TensorProduct.lid ℚ_[p] ℚ_[p]) h
  rw [map_neg] at h2
  have h4 : TensorProduct.lid ℚ_[p] ℚ_[p] x.1 + TensorProduct.lid ℚ_[p] ℚ_[p] x.1 = 0 := by
    nth_rewrite 1 [← h2]
    exact neg_add_cancel _
  have h3 : TensorProduct.lid ℚ_[p] ℚ_[p] x.1 = 0 :=
    (mul_eq_zero.1 ((two_mul _).trans h4)).resolve_left two_ne_zero
  exact Subtype.ext ((TensorProduct.lid ℚ_[p] ℚ_[p]).injective
    (by rw [h3, ZeroMemClass.coe_zero, map_zero]))

section Generic

variable {Kbar : Type*} [NormedField Kbar] {G : Type} [Group G]
  [MulSemiringAction G Kbar] {Bcris BdR K₀ K : Type*} [CommRing Bcris] [Algebra ℚ_[p] Bcris]
  [Field BdR] [Field K₀] [Field K] [Algebra Bcris BdR] [Algebra Kbar BdR] [Algebra K₀ Bcris]
  [Algebra K BdR] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris]
  (P : PeriodData p K₀ K Kbar G Bcris BdR)

omit [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] in
include P in
/-- Period data force `B_cris ≠ 0` (`κ` is not a coboundary). -/
theorem nontrivial_bcris : Nontrivial Bcris := by
  obtain ⟨g, hg⟩ := P.cocycle_not_coboundary 0
  exact nontrivial_of_ne _ _ hg

theorem map_trivial_eq (g : G) (y : Bcris ⊗[ℚ_[p]] ℚ_[p]) :
    AlgebraTensorModule.map (P.act g).toLinearMap (Representation.trivial ℚ_[p] G ℚ_[p] g) y =
      (TensorProduct.rid ℚ_[p] Bcris).symm (P.act g (TensorProduct.rid ℚ_[p] Bcris y)) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b c =>
    rw [AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply, Representation.trivial_apply,
      rid_tmul, AlgHom.map_smul_of_tower, rid_symm_apply, smul_tmul, smul_eq_mul, mul_one]
  | add y z hy hz => rw [map_add, hy, hz, map_add, map_add, map_add]

theorem mem_invariants_trivial_iff (x : Bcris ⊗[ℚ_[p]] ℚ_[p]) :
    x ∈ PeriodData.invariants p P.act (Representation.trivial ℚ_[p] G ℚ_[p]) ↔
      ∃ a : K₀, x = algebraMap K₀ Bcris a ⊗ₜ 1 := by
  simp only [PeriodData.invariants, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_coe,
    id_eq, map_trivial_eq]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (P.mem_range_iff_forall_act _).2 fun g ↦ by
      have h2 := congrArg (TensorProduct.rid ℚ_[p] Bcris) (h g)
      rwa [LinearEquiv.apply_symm_apply] at h2
    refine ⟨a, ?_⟩
    rw [ha, ← rid_symm_apply, LinearEquiv.symm_apply_apply]
  · rintro ⟨a, rfl⟩ g
    rw [rid_tmul, one_smul, AlgHom.commutes, rid_symm_apply]

theorem one_tmul_one_mem_invariants :
    (1 : Bcris) ⊗ₜ[ℚ_[p]] (1 : ℚ_[p]) ∈
      PeriodData.invariants p P.act (Representation.trivial ℚ_[p] G ℚ_[p]) :=
  (mem_invariants_trivial_iff p P _).2 ⟨1, by rw [map_one]⟩

/-- `D_cris(ℚ_p) = K₀`, one-dimensional (`B_cris^{G_K} = K₀`). -/
theorem finrank_dcrisFunctor_oneRep :
    Module.finrank K₀ ((dcrisFunctor p P).obj (oneRep p G)) = 1 := by
  have := nontrivial_bcris p P
  change Module.finrank K₀
    (PeriodData.invariants p P.act (Representation.trivial ℚ_[p] G ℚ_[p])) = 1
  have hne : (⟨_, one_tmul_one_mem_invariants p P⟩ :
      PeriodData.invariants p P.act (Representation.trivial ℚ_[p] G ℚ_[p])) ≠ 0 := by
    intro h
    have h2 := congrArg (fun y ↦ TensorProduct.rid ℚ_[p] Bcris (Subtype.val y)) h
    simp only [rid_tmul, one_smul, ZeroMemClass.coe_zero, map_zero] at h2
    exact one_ne_zero h2
  refine (finrank_eq_one_iff_of_nonzero' (K := K₀)
    (V := PeriodData.invariants p P.act (Representation.trivial ℚ_[p] G ℚ_[p])) _ hne).2 fun w ↦ ?_
  obtain ⟨a, ha⟩ := (mem_invariants_trivial_iff p P w.1).1 w.2
  refine ⟨a, Subtype.ext ?_⟩
  change a • ((1 : Bcris) ⊗ₜ[ℚ_[p]] (1 : ℚ_[p])) = w.1
  rw [ha, smul_tmul', Algebra.smul_def, mul_one]

/-- Test (`φ` half): on `D_cris(ℚ_p) = K₀ · (1 ⊗ 1)`, the Frobenius is `σ`:
`φ(a · (1 ⊗ 1)) = σ(a) · (1 ⊗ 1)` (with `finrank_dcrisFunctor_oneRep`, `D_cris(ℚ_p) = (K₀, σ)`). -/
theorem dcrisFrobenius_smul_one_tmul_one (a : K₀) :
    dcrisFrobenius p P (Representation.trivial ℚ_[p] G ℚ_[p])
        (a • ⟨_, one_tmul_one_mem_invariants p P⟩) =
      P.sigma a • ⟨_, one_tmul_one_mem_invariants p P⟩ := by
  rw [map_smulₛₗ]
  congr 1
  refine Subtype.ext ?_
  change P.frobenius.toLinearMap.rTensor ℚ_[p] ((1 : Bcris) ⊗ₜ[ℚ_[p]] (1 : ℚ_[p])) = 1 ⊗ₜ 1
  rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]

variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]

/-- `α_cris(1 ⊗ d) = d`: on `1 ⊗ D_cris(V)`, `α_cris` is the inclusion `D_cris(V) ⊆ B_cris ⊗ V`. -/
theorem alphaCris_one_tmul (ρ : Representation ℚ_[p] G V)
    (d : PeriodData.invariants p P.act ρ) : alphaCris p P ρ (1 ⊗ₜ d) = d.1 := by
  rw [alphaCris, LinearMap.liftBaseChange_tmul, one_smul, Submodule.subtype_apply]

/-- `α_cris(ℚ_p) : B_cris ⊗_{K₀} D_cris(ℚ_p) → B_cris ⊗_{ℚ_p} ℚ_p` is bijective. -/
theorem bijective_alphaCris_trivial :
    Function.Bijective (alphaCris p P (Representation.trivial ℚ_[p] G ℚ_[p])) := by
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : PeriodData.invariants p P.act (Representation.trivial ℚ_[p] G ℚ_[p]),
      d₀.1 = 1 ⊗ₜ 1 := ⟨⟨_, one_tmul_one_mem_invariants p P⟩, rfl⟩
  have hβ : Function.LeftInverse (fun z ↦ TensorProduct.rid ℚ_[p] Bcris z ⊗ₜ[K₀] d₀)
      (alphaCris p P (Representation.trivial ℚ_[p] G ℚ_[p])) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero =>
      show TensorProduct.rid ℚ_[p] Bcris (alphaCris p P _ 0) ⊗ₜ[K₀] d₀ = 0
      rw [map_zero, map_zero, zero_tmul]
    | tmul b d =>
      obtain ⟨a, ha⟩ := (mem_invariants_trivial_iff p P d.1).1 d.2
      have hd : d = a • d₀ := Subtype.ext (by
        rw [Submodule.coe_smul, hd₀, ha, smul_tmul', Algebra.smul_def, mul_one])
      subst hd
      show TensorProduct.rid ℚ_[p] Bcris (b • (a • d₀).1) ⊗ₜ[K₀] d₀ = b ⊗ₜ[K₀] (a • d₀)
      rw [Submodule.coe_smul, hd₀, ← smul_tmul, smul_tmul', smul_tmul', rid_tmul, one_smul,
        smul_eq_mul, Algebra.smul_def, Algebra.smul_def, mul_one, mul_comm]
    | add x y hx hy =>
      simp only [map_add, add_tmul] at hx hy ⊢
      rw [hx, hy]
  refine ⟨hβ.injective, fun z ↦ ⟨TensorProduct.rid ℚ_[p] Bcris z ⊗ₜ d₀, ?_⟩⟩
  show TensorProduct.rid ℚ_[p] Bcris z • d₀.1 = z
  rw [hd₀, smul_tmul', smul_eq_mul, mul_one, ← rid_symm_apply, LinearEquiv.symm_apply_apply]

/-- The trivial representation `ℚ_p` is crystalline. -/
theorem repCris_oneRep [TopologicalSpace G] : repCris p P (oneRep p G) := by
  classical
  refine ⟨fun v ↦ @Continuous.mk G _ _ (moduleTopology ℚ_[p] _) _ fun s _ ↦ ?_,
    bijective_alphaCris_trivial p P⟩
  show IsOpen ((fun _ : G ↦ v) ⁻¹' s)
  rw [Set.preimage_const]
  split_ifs
  · exact isOpen_univ
  · exact isOpen_empty

/-- For a rank-one `ρ` (`g` acting by `ψ(g)`) with a unit `s ∈ B_cris` satisfying `g(s) ψ(g) = s`,
`D_cris(ρ) = K₀ · (s ⊗ 1)`. -/
theorem mem_invariants_of_unit_iff (ρ : Representation ℚ_[p] G ℚ_[p]) (ψ : G → ℚ_[p])
    (hρ : ∀ g x, ρ g x = ψ g * x) (s : Bcrisˣ)
    (hs : ∀ g, P.act g s * algebraMap ℚ_[p] Bcris (ψ g) = s) (x : Bcris ⊗[ℚ_[p]] ℚ_[p]) :
    x ∈ PeriodData.invariants p P.act ρ ↔ ∃ a : K₀, x = (algebraMap K₀ Bcris a * s) ⊗ₜ 1 := by
  obtain ⟨b, rfl⟩ : ∃ b : Bcris, x = b ⊗ₜ 1 :=
    ⟨TensorProduct.rid ℚ_[p] Bcris x, by rw [← rid_symm_apply, LinearEquiv.symm_apply_apply]⟩
  have hmap : ∀ g, AlgebraTensorModule.map (P.act g).toLinearMap (ρ g) (b ⊗ₜ[ℚ_[p]] 1) =
      (P.act g b * algebraMap ℚ_[p] Bcris (ψ g)) ⊗ₜ 1 := fun g ↦ by
    rw [AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply, hρ, mul_one, mul_comm,
      ← Algebra.smul_def, smul_tmul, smul_eq_mul, mul_one]
  have hinj : ∀ c c' : Bcris, c ⊗ₜ[ℚ_[p]] (1 : ℚ_[p]) = c' ⊗ₜ 1 ↔ c = c' := fun c c' ↦
    ⟨fun h ↦ by simpa only [rid_tmul, one_smul] using congrArg (TensorProduct.rid ℚ_[p] Bcris) h,
      fun h ↦ h ▸ rfl⟩
  simp only [PeriodData.invariants, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_coe,
    id_eq, hmap, hinj]
  constructor
  · intro h
    have hc : ∀ g, P.act g (b * ↑s⁻¹) = b * ↑s⁻¹ := fun g ↦ by
      refine (Units.mul_left_inj s).1 ?_
      rw [Units.inv_mul_cancel_right, ← hs g, ← mul_assoc, ← map_mul, Units.inv_mul_cancel_right,
        h g]
    obtain ⟨a, ha⟩ := (P.mem_range_iff_forall_act _).2 hc
    exact ⟨a, by rw [ha, Units.inv_mul_cancel_right]⟩
  · rintro ⟨a, rfl⟩ g
    rw [map_mul, AlgHom.commutes, mul_assoc, hs]

/-- `α_cris` is bijective on a rank-one `ρ` with a unit period `s` (`g(s) ψ(g) = s`). -/
theorem bijective_alphaCris_of_unit (ρ : Representation ℚ_[p] G ℚ_[p]) (ψ : G → ℚ_[p])
    (hρ : ∀ g x, ρ g x = ψ g * x) (s : Bcrisˣ)
    (hs : ∀ g, P.act g s * algebraMap ℚ_[p] Bcris (ψ g) = s) :
    Function.Bijective (alphaCris p P ρ) := by
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : PeriodData.invariants p P.act ρ, d₀.1 = (s : Bcris) ⊗ₜ 1 :=
    ⟨⟨(s : Bcris) ⊗ₜ 1, (mem_invariants_of_unit_iff p P ρ ψ hρ s hs _).2
      ⟨1, by rw [map_one, one_mul]⟩⟩, rfl⟩
  have hβ : Function.LeftInverse
      (fun z ↦ (TensorProduct.rid ℚ_[p] Bcris z * ↑s⁻¹) ⊗ₜ[K₀] d₀) (alphaCris p P ρ) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero =>
      show (TensorProduct.rid ℚ_[p] Bcris (alphaCris p P ρ 0) * ↑s⁻¹) ⊗ₜ[K₀] d₀ = 0
      rw [map_zero, map_zero, zero_mul, zero_tmul]
    | tmul b d =>
      obtain ⟨a, ha⟩ := (mem_invariants_of_unit_iff p P ρ ψ hρ s hs d.1).1 d.2
      have hd : d = a • d₀ := Subtype.ext (by
        rw [Submodule.coe_smul, hd₀, ha, smul_tmul', Algebra.smul_def])
      subst hd
      show (TensorProduct.rid ℚ_[p] Bcris (b • (a • d₀).1) * ↑s⁻¹) ⊗ₜ[K₀] d₀ = b ⊗ₜ[K₀] (a • d₀)
      rw [Submodule.coe_smul, hd₀, smul_tmul', smul_tmul', rid_tmul, one_smul, smul_eq_mul,
        Algebra.smul_def, ← mul_assoc, Units.mul_inv_cancel_right, ← smul_tmul, Algebra.smul_def,
        mul_comm]
    | add x y hx hy =>
      simp only [map_add, add_mul, add_tmul] at hx hy ⊢
      rw [hx, hy]
  refine ⟨hβ.injective, fun z ↦ ⟨(TensorProduct.rid ℚ_[p] Bcris z * ↑s⁻¹) ⊗ₜ d₀, ?_⟩⟩
  show (TensorProduct.rid ℚ_[p] Bcris z * ↑s⁻¹) • d₀.1 = z
  rw [hd₀, smul_tmul', smul_eq_mul, Units.inv_mul_cancel_right, ← rid_symm_apply,
    LinearEquiv.symm_apply_apply]

/-- The Tate twists `ℚ_p(i)` are crystalline, in hypothesis form: `χ` a continuous
character, `t ∈ B_cris^×` with `g t = χ(g) t` (the period `t`), so that
`D_cris(ℚ_p(i)) = K₀ · (t^{-i} ⊗ 1)`. -/
theorem tateTwist_mem_repCris [TopologicalSpace G] (χ : G →* ℚ_[p]ˣ)
    (hχ : Continuous fun g ↦ (χ g : ℚ_[p])) (t : Bcris) (ht : IsUnit t)
    (hact : ∀ g, P.act g t = algebraMap ℚ_[p] Bcris (χ g) * t) (i : ℤ) :
    repCris p P (FDRep.of (tateTwist p χ i)) := by
  refine ⟨fun v ↦ ?_, ?_⟩
  · show @Continuous G ℚ_[p] _ (moduleTopology ℚ_[p] ℚ_[p]) fun g ↦ tateTwist p χ i g v
    rw [← eq_moduleTopology ℚ_[p] ℚ_[p]]
    change Continuous fun g ↦ ((χ g ^ i : ℚ_[p]ˣ) : ℚ_[p]) * v
    simp only [Units.val_zpow_eq_zpow_val]
    exact (hχ.zpow₀ i fun g ↦ Or.inl (χ g).ne_zero).mul continuous_const
  · set u := ht.unit
    refine bijective_alphaCris_of_unit p P _ (fun g ↦ ((χ g ^ i : ℚ_[p]ˣ) : ℚ_[p]))
      (fun _ _ ↦ rfl) (u ^ (-i)) fun g ↦ ?_
    set c : Bcrisˣ := Units.map (algebraMap ℚ_[p] Bcris : ℚ_[p] →* Bcris) (χ g)
    have hu : Units.map ((P.act g : Bcris →+* Bcris) : Bcris →* Bcris) u = c * u :=
      Units.ext (by
        rw [Units.coe_map, Units.val_mul, Units.coe_map, IsUnit.unit_spec]
        exact hact g)
    have h1 : P.act g ↑(u ^ (-i)) = ↑((c * u) ^ (-i)) := by
      rw [← hu, ← map_zpow, Units.coe_map]
      rfl
    have h2 : algebraMap ℚ_[p] Bcris ↑(χ g ^ i) = ↑(c ^ i) := by
      rw [show c ^ i = Units.map (algebraMap ℚ_[p] Bcris : ℚ_[p] →* Bcris) (χ g ^ i) from
        (map_zpow _ (χ g) i).symm, Units.coe_map]
      rfl
    rw [h1, h2, ← Units.val_mul, mul_zpow, mul_right_comm, ← zpow_add, neg_add_cancel, zpow_zero,
      one_mul]

variable [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR]
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ K₀] [MulSemiringAction Γ K]
  {hΓ : ∀ (g : Γ) (a : K₀), algebraMap K₀ K (g • a) = g • algebraMap K₀ K a}
  {D : Type*} [AddCommGroup D] [Module K₀ D]

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] [Algebra K₀ K]
  [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR] in
/-- `G` acts on `B_st ⊗ D`: `(gh)(x) = g(h(x))` (the action on `B_st` is a left action). -/
theorem bstTensorDAction_mul (g h : G) (x : Bst Bcris ⊗[K₀] D) :
    P.bstTensorDAction p D (g * h) x = P.bstTensorDAction p D g (P.bstTensorDAction p D h x) := by
  have key : P.bstAction p (g * h) = (P.bstAction p g).comp (P.bstAction p h) := by
    refine Polynomial.algHom_ext' (AlgHom.ext fun b ↦ ?_) ?_
    · simp only [PeriodData.bstAction, P.act_mul, AlgHom.coe_comp, AlgHom.coe_restrictScalars',
        coe_mapAlgHom, Function.comp_apply, CAlgHom_apply, map_C, RingHom.coe_coe, aeval_C,
        algebraMap_eq]
    · simp only [PeriodData.bstAction, P.cocycle_mul, map_add, AlgHom.coe_comp,
        AlgHom.coe_restrictScalars', coe_mapAlgHom, Function.comp_apply, map_X, aeval_X,
        Polynomial.map_add, map_C, RingHom.coe_coe, aeval_C, algebraMap_eq, add_assoc]
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b d =>
    simp only [PeriodData.bstTensorDAction, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, key,
      AlgHom.comp_apply]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

omit [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR] in
/-- The `G`-action on `B_st ⊗ D` commutes with `N = N_v ⊗ 1 + 1 ⊗ N`. -/
theorem bstTensorDAction_monodromy (v : KbarValuation p Kbar)
    (M : FilteredPhiNModule p P.sigma Γ K hΓ D) (g : G) (x : Bst Bcris ⊗[K₀] D) :
    P.bstTensorDAction p D g (bstTensorDMonodromy p Bcris v M x) =
      bstTensorDMonodromy p Bcris v M (P.bstTensorDAction p D g x) := by
  have hN : ∀ f, Bst.monodromy p v (P.bstAction p g f) = P.bstAction p g (Bst.monodromy p v f) :=
    fun f ↦ by
      simp only [Bst.monodromy, PeriodData.bstAction, AlgHom.coe_comp,
        AlgHom.coe_restrictScalars', coe_mapAlgHom, Function.comp_apply, ← comp_eq_aeval,
        LinearMap.smul_apply, smul_eq_C_mul, derivative_C, Polynomial.map_neg, neg_comp,
        derivative_comp, derivative_add, derivative_X, add_zero, one_mul, derivative_map,
        Polynomial.map_mul, map_C, mul_comp, C_comp, RingHom.coe_coe, map_neg,
        IsScalarTower.algebraMap_apply ℚ_[p] K₀ Bcris, AlgHom.commutes]
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b d =>
    simp only [bstTensorDMonodromy, PeriodData.bstTensorDAction, LinearMap.add_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.coe_restrictScalars,
      AlgHom.toLinearMap_apply, map_add, hN]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] in
/-- `Fil^•(K ⊗ (B_st ⊗ D))` is decreasing. -/
theorem bstTensorDFil_antitone (M : FilteredPhiNModule p P.sigma Γ K hΓ D)
    (ι : Bst Bcris →ₐ[Bcris] BdR) : Antitone (P.bstTensorDFil p M ι) := fun i j hij ↦
  Submodule.comap_mono (iSup_mono fun _ ↦
    Submodule.map₂_le_map₂ le_rfl (M.fil_antitone (by omega)))

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] [Algebra K₀ BdR]
  [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR] in
/-- On the unit object (`φ = σ`), `φ(u ⊗ 1) = p u ⊗ 1`: `φ ⊗ φ`, with `φ(u) = p u` on `B_st`. -/
theorem bstTensorDFrobenius_X_tmul_one [Subsingleton Γ] [RingHomSurjective P.sigma] :
    P.bstTensorDFrobenius p (FilteredPhiNModule.unit p P.sigma Γ K hΓ)
      ((X : Bst Bcris) ⊗ₜ[K₀] (1 : K₀)) = (C (p : Bcris) * X) ⊗ₜ[K₀] (1 : K₀) := by
  simp only [PeriodData.bstTensorDFrobenius, PeriodData.bstFrobenius, map_natCast, AlgHom.coe_comp,
    AlgHom.coe_restrictScalars', coe_mapAlgHom, FilteredPhiNModule.unit, FilteredPhiNModule.rankOne,
    FilteredPhiNModule.mkTrivial, one_mul, map_tmul, LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_apply, map_X, aeval_X, map_one]

/-- Agreement: `V_st(D)` of Definition 6.52 is the kernel `V_st(D)` of the fundamental complex. -/
theorem mem_vStSubmodule_iff_mem_vSt (M : FilteredPhiNModule p P.sigma Γ K hΓ D)
    (v : KbarValuation p Kbar) (ι : Bst Bcris →ₐ[Bcris] BdR) (x : Bst Bcris ⊗[K₀] D) :
    x ∈ P.vStSubmodule p M v ι ↔ x ∈ P.vSt p M v ι := by
  have hF : (1 : K) ⊗ₜ[K₀] x ∈ P.bstTensorDFil p M ι 0 ↔ x ∈ (P.fundamentalMap p M ι).ker := by
    rw [AddMonoidHom.mem_ker, PeriodData.bstTensorDFil, Submodule.mem_comap, LinearMap.comp_apply,
      LinearMap.liftBaseChange_tmul, one_smul, PeriodData.fundamentalMap]
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
      LinearEquiv.coe_coe, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact AddSubgroup.mem_inf.2 ⟨AddSubgroup.mem_inf.2 ⟨h2, h1⟩, hF.1 h3⟩
  · intro h
    obtain ⟨h0, h3⟩ := AddSubgroup.mem_inf.1 h
    obtain ⟨h2, h1⟩ := AddSubgroup.mem_inf.1 h0
    exact ⟨h1, h2, hF.2 h3⟩

/-- `1 ⊗ 1 ∈ V_st(K₀)` for the unit object: `ℚ_p ⊆ V_st(K₀)`. -/
theorem one_tmul_one_mem_vStSubmodule_unit [Subsingleton Γ] [RingHomSurjective P.sigma]
    (v : KbarValuation p Kbar) (ι : Bst Bcris →ₐ[Bcris] BdR) :
    (1 : Bst Bcris) ⊗ₜ[K₀] (1 : K₀) ∈
      P.vStSubmodule p (FilteredPhiNModule.unit p P.sigma Γ K hΓ) v ι := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [PeriodData.bstTensorDFrobenius, PeriodData.bstFrobenius, map_natCast,
      AlgHom.coe_comp, AlgHom.coe_restrictScalars', coe_mapAlgHom, FilteredPhiNModule.unit,
      FilteredPhiNModule.rankOne, FilteredPhiNModule.mkTrivial, one_mul, map_tmul, LinearMap.coe_mk,
      AddHom.coe_mk, Function.comp_apply, Polynomial.map_one, map_one]
  · simp only [bstTensorDMonodromy, Bst.monodromy, LinearMap.restrictScalars_smul,
      FilteredPhiNModule.unit, FilteredPhiNModule.rankOne, FilteredPhiNModule.mkTrivial, one_mul,
      LinearMap.lTensor_zero, add_zero, LinearMap.rTensor_tmul, LinearMap.smul_apply,
      LinearMap.coe_restrictScalars, derivative_one, smul_zero, zero_tmul]
  · rw [PeriodData.bstTensorDFil, Submodule.mem_comap, LinearMap.comp_apply,
      LinearMap.liftBaseChange_tmul, one_smul]
    simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one, LinearMap.id_apply,
      LinearEquiv.coe_coe, AlgebraTensorModule.cancelBaseChange_symm_tmul]
    exact Submodule.mem_iSup_of_mem 0 (Submodule.apply_mem_map₂ _ P.one_mem_fil_zero (by
      simp only [FilteredPhiNModule.unit, FilteredPhiNModule.rankOne, FilteredPhiNModule.mkTrivial,
        one_mul, sub_self, Std.le_refl, ↓reduceIte, Submodule.mem_top]))

/-- Exclusion: `u ⊗ 1 ∉ V_st(K₀)` for the unit object, since `N(u ⊗ 1) = -v(p) ⊗ 1 ≠ 0`
(`v(p) > 0`, `B_cris ≠ 0`): `V_st(D)` is not all of `(B_st ⊗ D)^{φ = 1}`. -/
theorem X_tmul_one_not_mem_vStSubmodule_unit [Subsingleton Γ] [RingHomSurjective P.sigma]
    (v : KbarValuation p Kbar) (ι : Bst Bcris →ₐ[Bcris] BdR) :
    (X : Bst Bcris) ⊗ₜ[K₀] (1 : K₀) ∉
      P.vStSubmodule p (FilteredPhiNModule.unit p P.sigma Γ K hΓ) v ι := by
  rintro ⟨-, h2, -⟩
  have := nontrivial_bcris p P
  set q : ℚ := (v.toAddValuation (p : Kbar)).untopD 0 with hq
  have hN : bstTensorDMonodromy p Bcris v (FilteredPhiNModule.unit p P.sigma Γ K hΓ)
      ((X : Bst Bcris) ⊗ₜ[K₀] (1 : K₀)) = (-C (algebraMap ℚ_[p] Bcris (q : ℚ_[p]))) ⊗ₜ 1 := by
    rw [← SemistablePeriodRingSanity.monodromy_X]
    simp only [bstTensorDMonodromy, FilteredPhiNModule.unit, FilteredPhiNModule.rankOne,
      FilteredPhiNModule.mkTrivial, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.coe_restrictScalars, LinearMap.lTensor_tmul, LinearMap.zero_apply, tmul_zero,
      add_zero]
  rw [hN] at h2
  have h3 := congrArg (TensorProduct.rid K₀ (Bst Bcris)) h2
  rw [rid_tmul, one_smul, map_zero, neg_eq_zero, C_eq_zero,
    map_eq_zero_iff _ (algebraMap ℚ_[p] Bcris).injective, Rat.cast_eq_zero] at h3
  have hpos := SemistablePeriodRingSanity.valuation_p_pos p v
  have hne : v.toAddValuation (p : Kbar) ≠ ⊤ := by
    rw [Ne, AddValuation.top_iff]
    rw [← map_natCast (algebraMap ℚ_[p] Kbar)]
    exact (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne
  rw [← hr, WithTop.coe_pos] at hpos
  rw [hq, ← hr, WithTop.untopD_coe] at h3
  exact hpos.ne' h3

/-- Agreement: the action of `g` on `V_st(D)` is the restriction of `bstTensorDAction g = g ⊗ 1`. -/
theorem vStRep_apply (M : FilteredPhiNModule p P.sigma Γ K hΓ D) (v : KbarValuation p Kbar)
    (ι : Bst Bcris →ₐ[Bcris] BdR)
    (hι : ∀ g f, ι (P.bstAction p g f) = P.actDR g (ι f)) (g : G) (x : P.vStSubmodule p M v ι) :
    (P.vStRep p M v ι hι g x).1 = P.bstTensorDAction p D g x.1 :=
  rfl

/-- `ℚ_p (1 ⊗ 1) ⊆ V_st(K₀)` is a trivial subrepresentation: `g (1 ⊗ 1) = 1 ⊗ 1` for every `g`. -/
theorem vStRep_one_tmul_one_unit [Subsingleton Γ] [RingHomSurjective P.sigma]
    (v : KbarValuation p Kbar) (ι : Bst Bcris →ₐ[Bcris] BdR)
    (hι : ∀ g f, ι (P.bstAction p g f) = P.actDR g (ι f)) (g : G) :
    P.vStRep p (FilteredPhiNModule.unit p P.sigma Γ K hΓ) v ι hι g
        ⟨_, one_tmul_one_mem_vStSubmodule_unit p P v ι⟩ =
      ⟨_, one_tmul_one_mem_vStSubmodule_unit p P v ι⟩ := by
  refine Subtype.ext ?_
  change (P.bstAction p g).toLinearMap.rTensor K₀ ((1 : Bst Bcris) ⊗ₜ[K₀] (1 : K₀)) = 1 ⊗ₜ 1
  rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]

/-- `V_st` preserves identities: `V_st(id_D) = id`. -/
theorem vStMap_id (M : FilteredPhiNModule p P.sigma Γ K hΓ D) (v : KbarValuation p Kbar)
    (ι : Bst Bcris →ₐ[Bcris] BdR) (x : P.vStSubmodule p M v ι) :
    P.vStMap p v ι (⟨LinearMap.id, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
      fun _ _ hx ↦ by rw [LinearMap.baseChange_id]; exact hx⟩ : M.Hom M) x = x := by
  refine Subtype.ext ?_
  change (LinearMap.id : D →ₗ[K₀] D).lTensor (Bst Bcris) x.1 = x.1
  rw [LinearMap.lTensor_id, LinearMap.id_apply]

/-- `V_st(f)` is `G`-equivariant: `V_st(f)(g x) = g (V_st(f) x)`, so `D ↦ V_st(D)` is a functor
into `ℚ_p`-representations of `G` (for a `G`-equivariant `ι`). -/
theorem vStMap_vStRep {D₁ D₂ : Type*} [AddCommGroup D₁] [Module K₀ D₁] [AddCommGroup D₂]
    [Module K₀ D₂] {M₁ : FilteredPhiNModule p P.sigma Γ K hΓ D₁}
    {M₂ : FilteredPhiNModule p P.sigma Γ K hΓ D₂} (v : KbarValuation p Kbar)
    (ι : Bst Bcris →ₐ[Bcris] BdR)
    (hι : ∀ g f, ι (P.bstAction p g f) = P.actDR g (ι f)) (f : M₁.Hom M₂) (g : G)
    (x : P.vStSubmodule p M₁ v ι) :
    P.vStMap p v ι f (P.vStRep p M₁ v ι hι g x) =
      P.vStRep p M₂ v ι hι g (P.vStMap p v ι f x) := by
  refine Subtype.ext ?_
  change f.toLinearMap.lTensor (Bst Bcris) ((P.bstAction p g).toLinearMap.rTensor D₁ x.1) =
    (P.bstAction p g).toLinearMap.rTensor D₂ (f.toLinearMap.lTensor (Bst Bcris) x.1)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

/-- `V_st` preserves composition: `V_st(h) = V_st(f') ∘ V_st(f)` whenever `h = f' ∘ f`. -/
theorem vStMap_comp {D₁ D₂ D₃ : Type*} [AddCommGroup D₁] [Module K₀ D₁] [AddCommGroup D₂]
    [Module K₀ D₂] [AddCommGroup D₃] [Module K₀ D₃] {M₁ : FilteredPhiNModule p P.sigma Γ K hΓ D₁}
    {M₂ : FilteredPhiNModule p P.sigma Γ K hΓ D₂} {M₃ : FilteredPhiNModule p P.sigma Γ K hΓ D₃}
    (v : KbarValuation p Kbar) (ι : Bst Bcris →ₐ[Bcris] BdR) (f : M₁.Hom M₂) (f' : M₂.Hom M₃)
    (h : M₁.Hom M₃) (hh : h.toLinearMap = f'.toLinearMap ∘ₗ f.toLinearMap)
    (x : P.vStSubmodule p M₁ v ι) :
    P.vStMap p v ι h x = P.vStMap p v ι f' (P.vStMap p v ι f x) := by
  refine Subtype.ext ?_
  change h.toLinearMap.lTensor (Bst Bcris) x.1 =
    f'.toLinearMap.lTensor (Bst Bcris) (f.toLinearMap.lTensor (Bst Bcris) x.1)
  rw [hh, LinearMap.lTensor_comp, LinearMap.comp_apply]

end Generic

end CrystallineSanity
