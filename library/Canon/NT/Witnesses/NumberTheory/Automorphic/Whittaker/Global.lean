import Canon.NumberTheory.Automorphic.Whittaker.Global
import Canon.NumberTheory.Automorphic.Whittaker.Global.Sanity

open Filter RestrictedProduct AutomorphicForm.GLTwo RestrictedTensorProduct
open WhittakerGlobalSanity.DegenerateTheta
open scoped RestrictedProduct

noncomputable section

namespace NT.Witnesses.NumberTheory.Automorphic.Whittaker.Global

/-- `E_v = ℂ^(ℕ)`. -/
abbrev Ev : Type := ℕ →₀ ℂ

/-- `H_v = End_ℂ(E_v)`. -/
abbrev Hv : Type := Module.End ℂ Ev

/-- The discrete topology on `H_v`. -/
instance topHv : TopologicalSpace Hv := ⊥

instance : DiscreteTopology Hv := ⟨rfl⟩

/-- The family `v ↦ E_v`. -/
abbrev Efam (_ : Unit) : Type := Ev

/-- The family `v ↦ H_v`. -/
abbrev Hfam (_ : Unit) : Type := Hv

/-- The rank-one projection `ε_v = δ_0 ⊗ δ_0^*` onto `ℂ e_v`. -/
def proj0 : Hv := Finsupp.lsingle 0 ∘ₗ Finsupp.lapply 0

theorem proj0_apply (y : Ev) : proj0 y = Finsupp.single 0 (y 0) := rfl

theorem proj0_idem : IsIdempotentElem proj0 :=
  LinearMap.ext fun y => by simp [proj0_apply]

/-- `ε_v`. -/
def εfam (_ : Unit) : Hfam () := proj0

instance : Fact (∀ᶠ v in cofinite, IsIdempotentElem (εfam v)) :=
  ⟨Eventually.of_forall fun _ => proj0_idem⟩

/-- The places off `S = ∅`: the one place. -/
abbrev Off : Type := {v : Unit // v ∉ (∅ : Finset Unit)}

/-- The place. -/
def o0 : Off := ⟨(), Finset.notMem_empty _⟩

theorem eventually_off (p : Off → Prop) : ∀ᶠ v in cofinite, p v := by
  rw [Filter.cofinite_eq_bot]; exact Filter.eventually_bot

section OnePlace

variable {X : Type*} [AddCommGroup X] [Module ℂ X] (e : Off → X)

/-- The tuple with value `y` at the place. -/
def tup (y : X) : Tuple e := ⟨fun _ => y, eventually_off _⟩

omit [AddCommGroup X] [Module ℂ X] in
theorem tup_eq (t : Tuple e) : t = tup e (t.1 o0) :=
  Subtype.ext (funext fun i => by rw [Subsingleton.elim i o0]; rfl)

/-- `y ↦ ⊗ y`, `X → ⊗_{e} X`. -/
def tl : X →ₗ[ℂ] RestrictedTensorProduct ℂ (fun _ : Off => X) e where
  toFun y := tprod ℂ e (tup e y)
  map_add' y y' := by
    have := (tprod ℂ e).map_relation (tup e (y + y')) (tup e y) (tup e y') o0 1 1
      (fun i hi => absurd (Subsingleton.elim i o0) hi) (by simp [tup])
    simpa using this
  map_smul' c y := by
    have := (tprod ℂ e).map_relation (tup e (c • y)) (tup e y) (tup e y) o0 c 0
      (fun i hi => absurd (Subsingleton.elim i o0) hi) (by simp [tup])
    simpa using this

/-- Evaluation at the place, `⊗_{e} X → X`. -/
def ev : RestrictedTensorProduct ℂ (fun _ : Off => X) e →ₗ[ℂ] X :=
  lift ⟨fun x => x.1 o0, fun x y z μ a b _ hμ => by
    rw [Subsingleton.elim μ o0] at hμ; exact hμ⟩

theorem ev_tl (y : X) : ev e (tl e y) = y := by
  simp only [ev, tl, LinearMap.coe_mk, AddHom.coe_mk, lift_tprod,
    RestrictedMultilinearMap.coe_mk]
  rfl

theorem tprod_eq_tl (t : Tuple e) : tprod ℂ e t = tl e (t.1 o0) := by
  conv_lhs => rw [tup_eq e t]
  rfl

theorem exists_tl (w : RestrictedTensorProduct ℂ (fun _ : Off => X) e) : ∃ y, tl e y = w := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, by rw [map_zero]; rfl⟩
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩
  | single t c =>
    refine ⟨c • t.1 o0, ?_⟩
    rw [map_smul, ← tprod_eq_tl, ← Finsupp.smul_single_one, Submodule.Quotient.mk_smul]
    rfl

end OnePlace

/-- `π = ⊗_{v ∉ ∅} π_v`, `π_v` the defining representation, `e_v = δ_0`. -/
def repData : GlobalHeckeAlgebra.LocalRepData (H := fun v : Off => Hfam v.1) (fun v => εfam v.1)
    fun v : Off => Efam v.1 where
  rep _ := NonUnitalAlgHom.id ℂ Hv
  vec _ := Finsupp.single 0 1
  rep_vec := Eventually.of_forall fun _ => by
    change proj0 (Finsupp.single 0 1) = _
    simp [proj0_apply]
  vec_ne_zero := Eventually.of_forall fun _ => Finsupp.single_ne_zero.2 one_ne_zero
  finrank_range := Eventually.of_forall fun _ => by
    change Module.finrank ℂ (LinearMap.range proj0) = 1
    have : LinearMap.range proj0 = ℂ ∙ (Finsupp.single 0 1 : Ev) := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_span_singleton, proj0_apply]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨x 0, by simp⟩
      · rintro ⟨c, rfl⟩; exact ⟨Finsupp.single 0 c, by simp⟩
    rw [this, finrank_span_singleton (Finsupp.single_ne_zero.2 one_ne_zero)]

/-- The global space `⊗_{e} E_v`. -/
abbrev Wsp : Type := RestrictedTensorProduct ℂ (fun v : Off => Efam v.1) repData.vec

theorem tensorRep_tl (x : Tuple fun v : Off => εfam v.1) (y : Ev) :
    repData.tensorRep (tprod ℂ _ x) (tl repData.vec y) = tl repData.vec (x.1 o0 y) := by
  change RestrictedTensorProduct.actionₗ repData.rep repData.rep_vec _ _ = _
  simp only [RestrictedTensorProduct.actionₗ, RestrictedTensorProduct.map₂,
    RestrictedTensorProduct.map₂Aux, tl, LinearMap.coe_mk, AddHom.coe_mk,
    RestrictedTensorProduct.lift_tprod, RestrictedMultilinearMap.coe_mk]
  exact congrArg _ (Subtype.ext (funext fun i => by rw [Subsingleton.elim i o0]; rfl))

theorem tl_ne_zero {y : Ev} (hy : y ≠ 0) : tl repData.vec y ≠ 0 := fun h =>
  hy (by rw [← ev_tl repData.vec y, h, map_zero])

/-- A linear map `E_v → E_v` sending `y ≠ 0` to `y'`. -/
theorem exists_map (y y' : Ev) (hy : y ≠ 0) : ∃ f : Hv, f y = y' := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ Ev, φ y ≠ 0 := by
    by_contra! h
    exact hy ((Module.forall_dual_apply_eq_zero_iff ℂ y).1 h)
  exact ⟨(φ y)⁻¹ • LinearMap.smulRight φ y', by simp [smul_smul, inv_mul_cancel₀ hφ]⟩

theorem Ev_not_finiteDimensional : ¬ FiniteDimensional ℂ Ev := fun _ => by
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℂ) (ι := ℕ))
  exact not_finite ℕ

/-- Generalized theta-series data with `S = ∅`, `D = 0`, `a_α = â_α = 1`, `ε = ε̂ = η = 1` over
one archimedean place (`K_v = O_v = ℂ`, `F = ℚ`, `ψ(x) = e(Im x)`): `π = π_v` is the defining
representation of `H_v = End_ℂ(ℂ^(ℕ))` on `ℂ^(ℕ)`, `ε_v` the projection onto `δ_0`, irreducible,
admissible (elementary idempotents: the finite-rank idempotents) and infinite-dimensional.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §11 (data for Lemma 11.4, the case
`S = ∅`), p. 191.
Catalogue: nt-con-generalized-data-d-s-a-for-the-generalized-theta-series-cons. -/
def thetaDatumEmptyS : GeneralizedThetaData Kc Oc ℚ Efam Hfam εfam
    (fun _ f => IsIdempotentElem f ∧ FiniteDimensional ℂ (LinearMap.range f)) (fun _ => ⊤)
    Set.univ (fun _ _ => LinearMap.id) (fun _ _ _ _ => True) absC (fun _ => 1) where
  D := 0
  S := ∅
  support_subset := by simp
  disjoint_arch := by simp
  ψ := psiC
  ψ_spec := psiC_spec
  ε := 1
  εhat := 1
  ε_spec := fun _ _ => ⟨rfl, rfl⟩
  a := fun _ => 1
  ahat := fun _ => 1
  bdd := ⟨1, fun _ => by simp⟩
  π := repData
  irreducible := by
    refine ⟨nontrivial_of_ne _ 0 (tl_ne_zero (y := Finsupp.single 0 1)
      (Finsupp.single_ne_zero.2 one_ne_zero)),
      fun U hU => ?_⟩
    rcases eq_or_ne U ⊥ with h | h
    · exact Or.inl h
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨y, rfl⟩ := exists_tl repData.vec u
    have hy : y ≠ 0 := fun hy => hu0 (by rw [hy, map_zero])
    refine Or.inr (eq_top_iff.2 fun w _ => ?_)
    obtain ⟨y', rfl⟩ := exists_tl repData.vec w
    obtain ⟨f, hf⟩ := exists_map y y' hy
    have := hU (tprod ℂ _ (tup (fun v : Off => εfam v.1) f)) _ hu
    rw [tensorRep_tl] at this
    exact hf ▸ this
  admissible := by
    refine ⟨fun w => ?_, ?_, fun v₀ _ x _ w φ => continuous_of_discreteTopology⟩
    · obtain ⟨y, rfl⟩ := exists_tl repData.vec w
      refine Submodule.subset_span ⟨_, Submodule.subset_span
        ⟨tup (fun v : Off => εfam v.1) (1 : Hv), fun _ => Submodule.mem_top, rfl⟩, _,
        tensorRep_tl _ y⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hfd := (hx o0).2
      have : LinearMap.range (repData.tensorRep (tprod ℂ _ x)) =
          (LinearMap.range (x.1 o0 : Hv)).map (tl repData.vec) := by
        ext w
        simp only [LinearMap.mem_range, Submodule.mem_map]
        constructor
        · rintro ⟨w', rfl⟩
          obtain ⟨y, rfl⟩ := exists_tl repData.vec w'
          exact ⟨_, ⟨y, rfl⟩, (tensorRep_tl x y).symm⟩
        · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
          exact ⟨tl repData.vec y, tensorRep_tl x y⟩
      rw [this]
      infer_instance
  η := ⟨1, fun _ => rfl⟩
  swap := fun _ _ _ _ _ _ => rfl
  mul := fun _ _ _ _ _ => by simp
  conductor := fun _ _ v hv => absurd hv (Finset.notMem_empty v)
  central_mem := fun v hv => absurd hv (Finset.notMem_empty v)
  central := fun _ _ _ _ _ f => by simp
  uniformizer := fun v _ hv => absurd (Set.mem_univ v) hv
  absv_uniformizer := fun v _ hv => absurd (Set.mem_univ v) hv
  bound := ⟨0, fun v hv => absurd (Set.mem_univ v.1) hv⟩
  infinite_dim := fun _ => Ev_not_finiteDimensional

/-- `GeneralizedThetaData` is inhabited by the `S = ∅` datum. -/
theorem generalizedThetaData_nonempty : Nonempty (GeneralizedThetaData Kc Oc ℚ Efam Hfam εfam
    (fun _ f => IsIdempotentElem f ∧ FiniteDimensional ℂ (LinearMap.range f)) (fun _ => ⊤)
    Set.univ (fun _ _ => LinearMap.id) (fun _ _ _ _ => True) absC (fun _ => 1)) :=
  ⟨thetaDatumEmptyS⟩

end NT.Witnesses.NumberTheory.Automorphic.Whittaker.Global
