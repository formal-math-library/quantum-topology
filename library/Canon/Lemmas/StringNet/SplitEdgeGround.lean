import Canon.Lemmas.Supplements.LevinWen.HalvedGenus
import Canon.Lemmas.Supplements.LevinWen.SplitIsometry
import Canon.Lemmas.FurtherNotions.LevinWen.FixedStates

/-!
# The ground state of the Levin–Wen model on the sphere

In a unitary fusion category with its canonical spherical structure, for orthonormal frames at
the vertices, the ground states of the Levin–Wen model on the sphere satisfy every constraint. So
the ground space is the line of the vector whose amplitude at a configuration is the complex
conjugate of the value, at the string net of the configuration, of a non-zero functional that
removes loops around the plaquettes at the price of their dimensions. For split links these are the
string nets on the graph with a vertex in the middle of every link.

## Main definitions

* `StringNet.conjAmplitudes`: the vector of the conjugate amplitudes of a functional.

## Main results

* `Supplements.LevinWen.exists_loops_functional`: such a functional exists.
* `StringNet.groundSpace_latticeHamiltonian_eq_span`: with split links the ground space is the line
  of the conjugate amplitudes.
* `StringNet.exists_groundSpace_latticeHamiltonian_eq_span`: the ground space is a line of states of
  energy zero, with whole and with split links.
-/

universe v u

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB FurtherNotions.LevinWen
  Supplements.LevinWen
open scoped Classical ComplexConjugate ComplexOrder Matrix

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] {D V E F : Type} [Fintype D] {Γ : CombinatorialMapB D V E F}
  {o : Orientation Γ.dual} {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}

/-- On the sphere a non-zero functional removes loops around the plaquettes at the price of their
dimensions. -/
theorem _root_.Supplements.LevinWen.exists_loops_functional [DaggerCategory C]
    [IsUnitarySphericalFusion C] (hΓ : Γ.HasGenus 0) :
    ∃ φ : space ℂ C Γ.dual o (fun v => Γ.flip (first.1 v)) →ₗ[ℂ] ℂ, φ ≠ 0 ∧ ∀ (p : F) (X : C),
      φ ∘ₗ loops ℂ Γ.dual o _ (loopAt p X) = PivotalCategoryB.scalarDim ℂ X • φ := by
  have hbase : ∀ v, Γ.dual.face (Γ.flip (first.1 v)) = v := fun v =>
    (congrArg Γ.vert (Γ.flip_flip (first.1 v))).trans (first.2 v)
  have : Finite F := Finite.of_surjective _ Γ.face_surjective
  have hfin : Module.finrank ℂ (closedSpace ℂ C Γ.dual o fun v => Γ.flip (first.1 v)) = 1 :=
    finrank_closedSpace_of_hasGenus_zero ℂ (base := ⟨_, hbase⟩) hΓ.dual
  obtain ⟨x, hx, -⟩ := finrank_eq_one_iff'.1 hfin
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hx
  obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ x
  refine ⟨f ∘ₗ toClosed ℂ C Γ.dual o _, fun h => hf ((congrArg f hy).symm.trans
    (LinearMap.congr_fun h y)), fun p X => LinearMap.ext fun z => ?_⟩
  have h : toClosed ℂ C Γ.dual o _ (loops ℂ Γ.dual o _ (loopAt p X) z) =
      toClosed ℂ C Γ.dual o _ (PivotalCategoryB.scalarDim ℂ X • z) :=
    (Submodule.Quotient.eq _).2 (loopRelations_le_crossRelations ℂ C Γ.dual o _
      IsFusion.unit_end hbase (loops_apply_sub_smul_mem ℂ Γ.dual o _ p X z))
  exact (congrArg f h).trans (map_smul (f ∘ₗ toClosed ℂ C Γ.dual o _) _ z)

variable [Fintype E]

variable (Γ o first) in
/-- The vector whose amplitudes are the complex conjugates of the values of a functional at the
string nets of the configurations. -/
noncomputable def conjAmplitudes (B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W))
    (φ : space ℂ C Γ.dual o (fun v => Γ.flip (first.1 v)) →ₗ[ℂ] ℂ) :
    EuclideanSpace ℂ (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) :=
  WithLp.toLp 2 fun c => conj (φ (netState Γ o first B (halfConfig false c)))

/-- If the amplitude of a configuration is not zero, all spins are stable. -/
theorem _root_.Supplements.LevinWen.isStable_of_conjAmplitudes_ne_zero
    {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W)}
    {φ : space ℂ C Γ.dual o (fun v => Γ.flip (first.1 v)) →ₗ[ℂ] ℂ}
    {c : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s}
    (h : conjAmplitudes Γ o first B φ c ≠ 0) (v : V) : IsStable c v :=
  isNet_halfConfig_iff.1 (by_contra fun hc => h (by simp [conjAmplitudes, netState, dif_neg hc])) v

variable [Fintype V] [DaggerCategory C] [IsUnitarySphericalFusion C]
  (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
    ∀ W, IsOrthonormalFamily (B W)})

/-- A non-zero functional has a conjugate amplitude that is not zero. -/
theorem _root_.Supplements.LevinWen.exists_conjAmplitudes_ne_zero
    {φ : space ℂ C Γ.dual o (fun v => Γ.flip (first.1 v)) →ₗ[ℂ] ℂ} (hφ : φ ≠ 0) :
    ∃ c, conjAmplitudes Γ o first B.1 φ c ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 (conj_apply_netState_ne_zero B.1
    (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
    (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)) hφ)
  by_cases h : IsNet x
  · obtain ⟨c, rfl⟩ := exists_halfConfig_eq h
    exact ⟨c, hx⟩
  · exact (hx (by simp [netState, dif_neg h])).elim

variable [Fintype F] (hΓ : Γ.HasGenus 0)

section Whole

variable {φ : space ℂ C Γ.dual o (fun v => Γ.flip (first.1 v)) →ₗ[ℂ] ℂ} (h0 : φ ≠ 0)
  (hφ : ∀ (p : F) (X : C),
    φ ∘ₗ loops ℂ Γ.dual o _ (loopAt p X) = PivotalCategoryB.scalarDim ℂ X • φ)
include hΓ h0 hφ

/-- On the sphere the states of whole links of energy zero are the multiples of the conjugate
amplitudes. -/
theorem _root_.Supplements.LevinWen.latticeHamiltonian_false_eq_zero_iff
    (ψ : EuclideanSpace ℂ (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s)) :
    latticeHamiltonian Γ o first B false ψ = 0 ↔
      ∃ t : ℂ, t • conjAmplitudes Γ o first B.1 φ = ψ := by
  have hd := scalarDim_re_pos (C := C) IsUnitarySphericalFusion.isUnitaryPivotal
  have hB := fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)
  have hχ : IsFixed B fun c => conj (φ (netState Γ o first B.1 c)) :=
    ⟨fun c hc => by simp [netState, dif_neg hc], fun p => plaquetteMatrix_mulVec_conj B.1 hd hB
      (fun p c c' => (conj_plaquetteColumn IsUnitarySphericalFusion.isUnitaryPivotal B.1 B.2 p c
        c').symm) φ p (hφ p)⟩
  refine Iff.trans ⟨congrArg WithLp.ofLp, congrArg (WithLp.toLp 2)⟩
    ((exists_isFixed_iff B ψ.ofLp).symm.trans ?_)
  constructor
  · rintro ⟨a, ha, hψ⟩
    obtain ⟨t, rfl⟩ := exists_smul_eq_of_fixed B.1 hd hB hΓ ha.1 ha.2 hχ.1 hχ.2
      (conj_apply_netState_ne_zero B.1 hd hB h0)
    exact ⟨t, PiLp.ext fun c => (hψ c).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, hχ.smul t, fun _ => rfl⟩

end Whole

section Split

variable {φ : space ℂ C (halved Γ).dual (halvedOrientation o)
    (fun v => (halved Γ).flip ((halvedFirst o first).1 v)) →ₗ[ℂ] ℂ} (h0 : φ ≠ 0)
  (hφ : ∀ (p : F) (X : C), φ ∘ₗ loops ℂ (halved Γ).dual (halvedOrientation o) _ (loopAt p X) =
    PivotalCategoryB.scalarDim ℂ X • φ)
include hΓ h0 hφ

/-- On the sphere the states of split links of energy zero are the multiples of the conjugate
amplitudes on the graph with a vertex in the middle of every link. -/
theorem _root_.Supplements.LevinWen.latticeHamiltonian_true_eq_zero_iff
    (ψ : EuclideanSpace ℂ (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s)) :
    latticeHamiltonian Γ o first B true ψ = 0 ↔
      ∃ t : ℂ, t • WithLp.toLp 2 (fun c => conjAmplitudes (halved Γ) (halvedOrientation o)
        (halvedFirst o first) B.1 φ (halvedConfig c)) = ψ := by
  have hext (χ : (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) → ℂ) (c) :
      Function.extend halvedConfig χ 0 (halvedConfig c) = χ c :=
    halvedConfig_injective.extend_apply χ 0 c
  have h := latticeHamiltonian_false_eq_zero_iff B (hasGenus_halved hΓ) h0 hφ
    (WithLp.toLp 2 (Function.extend halvedConfig ψ 0))
  rw [latticeHamiltonian_extend] at h
  constructor
  · intro hψ
    obtain ⟨t, ht⟩ := h.1 (by rw [hψ]; exact congrArg (WithLp.toLp 2) (Function.extend_zero _))
    exact ⟨t, PiLp.ext fun c => (congrFun (congrArg WithLp.ofLp ht) (halvedConfig c)).trans
      (hext _ c)⟩
  · rintro ⟨t, rfl⟩
    refine PiLp.ext fun c => (hext _ c).symm.trans (congrFun (congrArg WithLp.ofLp
      (h.2 ⟨t, PiLp.ext fun x => ?_⟩)) _)
    by_cases hx : x ∈ Set.range halvedConfig
    · obtain ⟨c, rfl⟩ := hx
      exact (hext (WithLp.ofLp (t • WithLp.toLp 2 fun c => conjAmplitudes (halved Γ)
        (halvedOrientation o) (halvedFirst o first) B.1 φ (halvedConfig c))) c).symm
    · refine Eq.trans ?_ (Function.extend_apply' _ _ _ hx).symm
      exact mul_eq_zero_of_right t (by_contra fun h =>
        hx (mem_range_halvedConfig_of_isStable (isStable_of_conjAmplitudes_ne_zero h)))

omit hΓ hφ [Fintype F] in
/-- The conjugate amplitudes of configurations of split links are not all zero. -/
theorem _root_.Supplements.LevinWen.conjAmplitudes_halvedConfig_ne_zero :
    WithLp.toLp 2 (fun c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s => conjAmplitudes
      (halved Γ) (halvedOrientation o) (halvedFirst o first) B.1 φ (halvedConfig c)) ≠ 0 :=
  fun h => by
    obtain ⟨c, hc⟩ := exists_conjAmplitudes_ne_zero B h0
    obtain ⟨c, rfl⟩ := mem_range_halvedConfig_of_isStable (isStable_of_conjAmplitudes_ne_zero hc)
    exact hc (congrFun (congrArg WithLp.ofLp h) c)

/-- On the sphere the ground space of the Levin–Wen model with split links in orthonormal bases is
the line of the conjugate amplitudes of any non-zero functional that removes loops around the
plaquettes at the price of their dimensions. -/
theorem groundSpace_latticeHamiltonian_eq_span
    [fi : Fintype (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s)] :
    Quantum.groundSpace (latticeHamiltonian Γ o first B true) =
      ℂ ∙ WithLp.toLp 2 fun c => conjAmplitudes (halved Γ) (halvedOrientation o)
        (halvedFirst o first) B.1 φ (halvedConfig c) := by
  obtain rfl : fi = Pi.instFintype := Subsingleton.elim _ _
  exact Supplements.Quantum.groundSpace_toEuclideanCLM_eq_span
    ((posSemidef_hamiltonianMatrix B).submatrix halvedConfig)
      (conjAmplitudes_halvedConfig_ne_zero B h0) (latticeHamiltonian_true_eq_zero_iff B hΓ h0 hφ)

end Split

/-- **On the sphere the ground state is unique up to a factor and has energy zero**, with whole and
with split links. -/
theorem exists_groundSpace_latticeHamiltonian_eq_span (hΓ : Γ.HasGenus 0) {split : Bool}
    [fi : Fintype (∀ s, SplitEdgeSite C Γ o first split s)] :
    ∃ ψ ≠ 0, latticeHamiltonian Γ o first B split ψ = 0 ∧
      Quantum.groundSpace (latticeHamiltonian Γ o first B split) = ℂ ∙ ψ := by
  cases split <;> obtain rfl : fi = Pi.instFintype := Subsingleton.elim _ _
  · obtain ⟨φ, h0, hφ⟩ := exists_loops_functional (C := C) (o := o) (first := first) hΓ
    have h := latticeHamiltonian_false_eq_zero_iff B hΓ h0 hφ
    have hne : conjAmplitudes Γ o first B.1 φ ≠ 0 := fun h => by
      obtain ⟨c, hc⟩ := exists_conjAmplitudes_ne_zero B h0
      exact hc (congrFun (congrArg WithLp.ofLp h) c)
    exact ⟨_, hne, (h _).2 ⟨1, one_smul _ _⟩,
      Supplements.Quantum.groundSpace_toEuclideanCLM_eq_span (posSemidef_hamiltonianMatrix B)
        hne h⟩
  · obtain ⟨φ, h0, hφ⟩ := exists_loops_functional (C := C) (o := halvedOrientation o)
      (first := halvedFirst o first) (hasGenus_halved hΓ)
    exact ⟨_, conjAmplitudes_halvedConfig_ne_zero B h0,
      (latticeHamiltonian_true_eq_zero_iff B hΓ h0 hφ _).2 ⟨1, one_smul _ _⟩,
        groundSpace_latticeHamiltonian_eq_span B hΓ h0 hφ⟩

end StringNet
