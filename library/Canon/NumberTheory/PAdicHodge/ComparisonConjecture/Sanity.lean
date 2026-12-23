import Canon.NumberTheory.PAdicHodge.ComparisonConjecture
import Canon.NumberTheory.PAdicHodge.SemistablePeriodRing.Sanity
import Canon.NumberTheory.PAdicHodge.PotentiallySemistable.Sanity

open TensorProduct CategoryTheory PAdicHodge

noncomputable section

namespace ComparisonConjectureSanity

/-- The group `{±1}`. -/
abbrev Sgn := PotentiallySemistableSanity.SignGrp

/-- `{±1}` acting trivially on `ℚ`. -/
abbrev sgnTrivAction : MulSemiringAction Sgn ℚ :=
  MulSemiringAction.compHom ℚ (1 : Sgn →* (ℚ ≃ₐ[ℚ] ℚ))

attribute [local instance] sgnTrivAction

theorem sgn_smul (g : Sgn) (a : ℚ) : g • a = a := rfl

/-- The sign `±1 ∈ ℚ` of `g`. -/
def sgnVal (g : Sgn) : ℚ := (((show ℤˣ from g) : ℤ) : ℚ)

theorem sgnVal_one : sgnVal 1 = 1 := by
  simp [sgnVal]; rfl

theorem sgnVal_mul (g h : Sgn) : sgnVal (g * h) = sgnVal g * sgnVal h := by
  change ((((show ℤˣ from g) * (show ℤˣ from h) : ℤˣ) : ℤ) : ℚ) = _
  rw [Units.val_mul, Int.cast_mul]
  rfl

theorem sgnVal_neg : sgnVal PotentiallySemistableSanity.SignGrp.neg = -1 := by
  simp [sgnVal, PotentiallySemistableSanity.SignGrp.neg]

/-- `-1` acting on `ℚ³` by `diag(1, 1, -1)` (semilinear for the trivial action on `ℚ`). -/
def toyAct (g : Sgn) : (Fin 3 → ℚ) →ₛₗ[MulSemiringAction.toRingHom Sgn ℚ g] (Fin 3 → ℚ) where
  toFun d := ![d 0, d 1, sgnVal g * d 2]
  map_add' d d' := by ext i; fin_cases i <;> simp; ring
  map_smul' a d := by
    ext i
    fin_cases i
    · simp
    · simp
    · simp; ring

/-- The toy `(φ, N, {±1})`-module `ℚ³` (see the module docstring). -/
def toyPhiN : PhiNGModule 2 (RingHom.id ℚ) Sgn (Fin 3 → ℚ) where
  phi := { toFun := fun d ↦ ![d 0, 2 * d 1, d 2]
           map_add' := fun d d' ↦ by ext i; fin_cases i <;> simp; ring
           map_smul' := fun a d ↦ by ext i; fin_cases i <;> simp; ring }
  phi_injective d d' h := by
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    simp at h0 h1 h2
    ext i; fin_cases i <;> simp [h0, h1, h2]
  monodromy := { toFun := fun d ↦ ![d 1, 0, 0]
                 map_add' := fun d d' ↦ by ext i; fin_cases i <;> simp
                 map_smul' := fun a d ↦ by ext i; fin_cases i <;> simp }
  monodromy_phi d := by ext i; fin_cases i <;> simp
  act := toyAct
  act_one d := by ext i; fin_cases i <;> simp [toyAct, sgnVal_one]
  act_mul g h d := by ext i; fin_cases i <;> simp [toyAct, sgnVal_mul]; ring
  act_phi g d := by ext i; fin_cases i <;> simp [toyAct]
  act_monodromy g d := by ext i; fin_cases i <;> simp [toyAct]

theorem toy_hG (g : Sgn) (a : ℚ) : algebraMap ℚ ℚ (g • a) = g • algebraMap ℚ ℚ a := rfl

theorem toy_hK (g : Sgn) (a : ℚ) : g • algebraMap ℚ ℚ a = algebraMap ℚ ℚ a := rfl

/-- The basis vector `e_i` of `ℚ³`. -/
abbrev e (i : Fin 3) : Fin 3 → ℚ := Pi.single i 1

theorem toy_map_tmul (g : Sgn) (d : Fin 3 → ℚ) :
    TensorProduct.map (PhiNGModule.galoisSemilinear ℚ toy_hG g) (toyPhiN.act g) ((1 : ℚ) ⊗ₜ d) =
      (1 : ℚ) ⊗ₜ ![d 0, d 1, sgnVal g * d 2] := by
  rw [map_tmul]
  rfl

/-- `1 ⊗ e₀` is `G`-invariant.
Catalogue: nt-con-the-induced-monodromy-operator-n-on-de-rham-cohomology. -/
theorem one_tmul_e0_mem :
    (1 : ℚ) ⊗ₜ e 0 ∈ toyPhiN.galoisInvariants ℚ toy_hG ℚ toy_hK := by
  intro g
  rw [toy_map_tmul]
  congr 1
  ext i; fin_cases i <;> simp

/-- `1 ⊗ e₁` is `G`-invariant. -/
theorem one_tmul_e1_mem :
    (1 : ℚ) ⊗ₜ e 1 ∈ toyPhiN.galoisInvariants ℚ toy_hG ℚ toy_hK := by
  intro g
  rw [toy_map_tmul]
  congr 1
  ext i; fin_cases i <;> simp

/-- Non-instance: `1 ⊗ e₂` is not `G`-invariant (`-1` negates it), so the invariants are not all
of `L ⊗ D`.
Catalogue: nt-con-the-induced-monodromy-operator-n-on-de-rham-cohomology. -/
theorem one_tmul_e2_not_mem :
    (1 : ℚ) ⊗ₜ e 2 ∉ toyPhiN.galoisInvariants ℚ toy_hG ℚ toy_hK := by
  intro h
  have h1 := h PotentiallySemistableSanity.SignGrp.neg
  rw [toy_map_tmul, sgnVal_neg] at h1
  have h2 := congrFun (congrArg (TensorProduct.lid ℚ (Fin 3 → ℚ)) h1) 2
  simp at h2
  norm_num at h2

/-- The induced `N` on `(ℚ ⊗ D)^G` sends `1 ⊗ e₁` to `1 ⊗ e₀` (it is not zero).
Catalogue: nt-con-the-induced-monodromy-operator-n-on-de-rham-cohomology. -/
theorem invariantsMonodromy_e1 :
    (toyPhiN.invariantsMonodromy ℚ toy_hG ℚ toy_hK ⟨_, one_tmul_e1_mem⟩ : ℚ ⊗[ℚ] (Fin 3 → ℚ)) =
      (1 : ℚ) ⊗ₜ e 0 := by
  simp only [PhiNGModule.invariantsMonodromy, LinearMap.coe_restrict_apply,
    LinearMap.restrictScalars_apply, LinearMap.baseChange_tmul]
  congr 1
  ext i; fin_cases i <;> rfl

section DeRham

open AlgebraicGeometry

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Scheme.{0}} {f : X ⟶ Spec (.of K)}
  [IsProper f] [Smooth f] {L₀ : Type} [Field L₀] {σ : L₀ →+* L₀}
  [MulSemiringAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) L₀]
  [Algebra L₀ (AlgebraicClosure K)] [SMulCommClass L₀ K (AlgebraicClosure K)]
  {hG : ∀ (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (a : L₀),
    algebraMap L₀ (AlgebraicClosure K) (g • a) = g • algebraMap L₀ (AlgebraicClosure K) a}
  {D : Type} [AddCommGroup D] [Module L₀ D]

/-- Good reduction side: if `N = 0` on `H^m_st(X)`, the induced `N` on `H^m_dR(X)` is zero.
Catalogue: nt-con-the-induced-monodromy-operator-n-on-de-rham-cohomology. -/
theorem monodromy_eq_zero (H : DeRhamEtaleCohomology p f) (m : ℕ)
    (M : FilteredPhiNModule p σ (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (AlgebraicClosure K) hG D)
    (e : H.deRham m ≃ₗ[K] M.galoisInvariants (AlgebraicClosure K) hG K fun g a ↦ g.commutes a)
    (he : ∀ i x, x ∈ H.hodgeFil m i ↔ (e x : AlgebraicClosure K ⊗[L₀] D) ∈ M.fil i)
    (hN : M.monodromy = 0) : H.monodromy m M e he = 0 := by
  ext x
  apply e.injective
  apply Subtype.ext
  simp [DeRhamEtaleCohomology.monodromy, PhiNGModule.invariantsMonodromy, hN]

/-- Nilpotence descends: if `N^k = 0` on `(K̄ ⊗ H^m_st(X))^{G_K}`, then `N^k = 0` on `H^m_dR(X)`.
Catalogue: nt-con-the-induced-monodromy-operator-n-on-de-rham-cohomology. -/
theorem monodromy_pow_eq_zero (H : DeRhamEtaleCohomology p f) (m : ℕ)
    (M : FilteredPhiNModule p σ (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (AlgebraicClosure K) hG D)
    (e : H.deRham m ≃ₗ[K] M.galoisInvariants (AlgebraicClosure K) hG K fun g a ↦ g.commutes a)
    (he : ∀ i x, x ∈ H.hodgeFil m i ↔ (e x : AlgebraicClosure K ⊗[L₀] D) ∈ M.fil i) (k : ℕ)
    (hk : M.invariantsMonodromy (AlgebraicClosure K) hG K (fun g a ↦ g.commutes a) ^ k = 0) :
    H.monodromy m M e he ^ k = 0 := by
  have key : ∀ n (x : H.deRham m), (H.monodromy m M e he ^ n) x =
      e.symm ((M.invariantsMonodromy (AlgebraicClosure K) hG K (fun g a ↦ g.commutes a) ^ n)
        (e x)) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
      simp [DeRhamEtaleCohomology.monodromy]
  ext x
  rw [key, hk]
  simp

/-- A nonzero induced `N` on `(K̄ ⊗ H^m_st(X))^{G_K}` gives a nonzero `N` on `H^m_dR(X)`: the de
Rham operator is the conjugate of `1 ⊗ N`, not `0`.
Catalogue: nt-con-the-induced-monodromy-operator-n-on-de-rham-cohomology. -/
theorem monodromy_ne_zero (H : DeRhamEtaleCohomology p f) (m : ℕ)
    (M : FilteredPhiNModule p σ (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (AlgebraicClosure K) hG D)
    (e : H.deRham m ≃ₗ[K] M.galoisInvariants (AlgebraicClosure K) hG K fun g a ↦ g.commutes a)
    (he : ∀ i x, x ∈ H.hodgeFil m i ↔ (e x : AlgebraicClosure K ⊗[L₀] D) ∈ M.fil i)
    (hN : M.invariantsMonodromy (AlgebraicClosure K) hG K (fun g a ↦ g.commutes a) ≠ 0) :
    H.monodromy m M e he ≠ 0 := by
  intro h
  apply hN
  refine LinearMap.ext fun y ↦ ?_
  have hy := congrArg (fun φ ↦ e (φ (e.symm y))) h
  simpa [DeRhamEtaleCohomology.monodromy] using hy

end DeRham

variable (p : ℕ) [Fact p.Prime]

/-- The realization on `Discrete PUnit` whose one object has `H_p = V`. -/
def constRealization {G : Type} [Group G] [TopologicalSpace G] (V : FDRep ℚ_[p] G)
    (hV : IsContinuousRep p V) : PAdicRealization p G (Discrete PUnit) where
  functor := Discrete.functor fun _ ↦ V
  isContinuous _ := hV

/-- The object `*` of `Discrete PUnit`. -/
abbrev pt : Discrete PUnit := ⟨⟨⟩⟩

/-- The unit motive: `H_p = ℚ_p` with the trivial action. -/
abbrev unitRealization (G : Type) [Group G] [TopologicalSpace G] :=
  constRealization p (FDRep.of (SemistablePeriodRingSanity.trivRep p G))
    (SemistablePeriodRingSanity.isContinuousRep_trivRep p)

section Unit

variable {G : Type} [Group G] [TopologicalSpace G] {Kbar : Type*} [NormedField Kbar]
  {Bcris : Type*} [CommRing Bcris] [Algebra ℚ_[p] Bcris] {K₀ K : Type*} [Field K₀] [Field K]
  [Algebra K₀ Bcris] [MulSemiringAction G Kbar] {BdR : Type*} [Field BdR] [Algebra Bcris BdR]
  [Algebra Kbar BdR] [Algebra K BdR] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris]

/-- The unit motive is potentially semi-stable, for all period data.
Catalogue: nt-def-potentially-semi-stable-semi-stable-good-reduction-and-poten. -/
theorem unit_isPotentiallySemistable (P : PeriodData p K₀ K Kbar G Bcris BdR) :
    (unitRealization p G).IsPotentiallySemistable P pt :=
  PotentiallySemistableSanity.isPotentiallySemistable_oneRep p P

/-- The unit motive is semi-stable, for all period data.
Catalogue: nt-def-potentially-semi-stable-semi-stable-good-reduction-and-poten. -/
theorem unit_isSemistable (P : PeriodData p K₀ K Kbar G Bcris BdR) :
    (unitRealization p G).IsSemistable P pt :=
  SemistablePeriodRingSanity.trivRep_mem_repSt p P

/-- The unit motive has good reduction, for all period data.
Catalogue: nt-def-potentially-semi-stable-semi-stable-good-reduction-and-poten. -/
theorem unit_hasGoodReduction (P : PeriodData p K₀ K Kbar G Bcris BdR) :
    (unitRealization p G).HasGoodReduction P pt :=
  SemistablePeriodRingSanity.trivRep_mem_repCris p P

/-- The unit motive has potentially good reduction, for all period data.
Catalogue: nt-def-potentially-semi-stable-semi-stable-good-reduction-and-poten. -/
theorem unit_hasPotentiallyGoodReduction (P : PeriodData p K₀ K Kbar G Bcris BdR) :
    (unitRealization p G).HasPotentiallyGoodReduction P pt :=
  PotentiallySemistableSanity.isPotentiallyCrystalline_oneRep p P

end Unit

section Sign

open SemistablePeriodRingSanity

attribute [local instance] affTopology affTrivAction

instance : DiscreteTopology (Aff p) := ⟨rfl⟩

/-- For discrete `G`, `⋃_L (B ⊗ ℚ_p)^{G_L} ≅ P₀ = B` for every action on `ℚ_p`. -/
def smoothVectorsLineEquiv {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {K₀ B : Type*} [Field K₀] [CommRing B] [Algebra K₀ B] [Algebra ℚ_[p] B] [Algebra ℚ_[p] K₀]
    [IsScalarTower ℚ_[p] K₀ B] (act : G → B →ₐ[K₀] B) (hact : act 1 = AlgHom.id K₀ B)
    (ρ : Representation ℚ_[p] G ℚ_[p]) :
    smoothVectors p act ρ ≃ₗ[smoothSubalgebra act] smoothSubalgebra act where
  toFun x := ⟨AlgebraTensorModule.rid ℚ_[p] B B x,
    ⟨⟨⊥, isOpen_discrete _⟩, fun h hh ↦ by rw [Subgroup.mem_bot.1 hh, hact, AlgHom.id_apply]⟩⟩
  invFun s := ⟨(s : B) ⊗ₜ 1, ⟨⟨⊥, isOpen_discrete _⟩, fun h hh ↦ by
    rw [Subgroup.mem_bot.1 hh, hact, map_one]
    simp only [AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply, AlgHom.id_apply,
      Module.End.one_apply]⟩⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' s x := Subtype.ext (map_smul (AlgebraTensorModule.rid ℚ_[p] B B) (s : B) x.1)
  left_inv x := Subtype.ext ((AlgebraTensorModule.rid ℚ_[p] B B).symm_apply_apply x.1)
  right_inv s := Subtype.ext (by simp only [AlgebraTensorModule.rid_tmul, one_smul])

theorem isContinuousRep_affSign : IsContinuousRep p (FDRep.of (affSign p)) := fun _ ↦ by
  let _ : TopologicalSpace (FDRep.of (affSign p)) := moduleTopology ℚ_[p] _
  exact continuous_of_discreteTopology

/-- The sign motive of the group `Aff`: `H_p` is the sign character. -/
abbrev signRealization : PAdicRealization p (Aff p) (Discrete PUnit) :=
  constRealization p (FDRep.of (affSign p)) (isContinuousRep_affSign p)

/-- The sign motive is potentially semi-stable for the toy data (`G` discrete, so `L = K̄`).
Catalogue: nt-def-potentially-semi-stable-semi-stable-good-reduction-and-poten. -/
theorem sign_isPotentiallySemistable :
    (signRealization p).IsPotentiallySemistable (toyData p) pt :=
  ⟨isContinuousRep_affSign p, ((smoothVectorsLineEquiv p ((toyData p).bstAction p)
    (bstAction_one p (toyData p)) (affSign p)).finrank_eq.trans (Module.finrank_self _)).trans
    (Module.finrank_self ℚ_[p]).symm⟩

/-- The sign motive has potentially good reduction for the toy data.
Catalogue: nt-def-potentially-semi-stable-semi-stable-good-reduction-and-poten. -/
theorem sign_hasPotentiallyGoodReduction :
    (signRealization p).HasPotentiallyGoodReduction (toyData p) pt :=
  ⟨isContinuousRep_affSign p, ((smoothVectorsLineEquiv p (toyData p).act (toyData p).act_one
    (affSign p)).finrank_eq.trans (Module.finrank_self _)).trans
    (Module.finrank_self ℚ_[p]).symm⟩

/-- Non-instance: the sign motive is not semi-stable for the toy data.
Catalogue: nt-def-potentially-semi-stable-semi-stable-good-reduction-and-poten. -/
theorem sign_not_isSemistable : ¬ (signRealization p).IsSemistable (toyData p) pt :=
  affSign_not_mem_repSt p

/-- Non-instance: the sign motive does not have good reduction for the toy data.
Catalogue: nt-def-potentially-semi-stable-semi-stable-good-reduction-and-poten. -/
theorem sign_not_hasGoodReduction : ¬ (signRealization p).HasGoodReduction (toyData p) pt :=
  affSign_not_mem_repCris p

end Sign

end ComparisonConjectureSanity
