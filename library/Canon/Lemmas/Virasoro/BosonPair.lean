/-
Two highest weight modules of a free boson and the primary field that maps each to the other.
-/
import Canon.Lemmas.Virasoro.BosonVertex

/-!
# A pair of primary states of a free boson

For a real charge `μ` the state space is the sum of the submodules that the vacua generate in the
Fock modules of momenta `0` and `μ`; the first copy of the Virasoro algebra acts by the oscillator
operators, the second by zero.  The vertex operators of charges `μ` and `-μ`, followed by the
orthogonal projections, make one field of weights `(μ²/2, 0)` that sends each sector to the other.

## Main definitions and results

* `VirasoroAlgebra.BosonPair.Space μ`, `state μ i`: the state space and its primary states.
* `VirasoroAlgebra.BosonPair.charged μ`: the field, `isPrimaryField_charged`.
* `VirasoroAlgebra.BosonPair.linearIndependent_state`, `isCompl_state`, `lieSpan_state`: the
  primary states span a complement of the images of the lowering modes and generate.
-/

noncomputable section

namespace VirasoroAlgebra

open Virasoro Virasoro.Oscillator

namespace BosonPair

/-- The submodule that the vacuum generates in the Fock module of momentum `μ`. -/
abbrev Sector (μ : ℝ) : Type :=
  LieSubmodule.lieSpan ℂ VirasoroAlgebra {OscillatorModule.vacuum (μ : ℂ)}

/-- A state of a sector as a polynomial. -/
def poly (μ : ℝ) : Sector μ →ₗ[ℂ] Fock :=
  (OscillatorModule.of (μ : ℂ)).symm.toLinearMap ∘ₗ
    (LieSubmodule.incl (LieSubmodule.lieSpan ℂ VirasoroAlgebra
      {OscillatorModule.vacuum (μ : ℂ)})).toLinearMap

/-- A state is determined by its polynomial. -/
theorem poly_injective (μ : ℝ) : Function.Injective (poly μ) :=
  (OscillatorModule.of (μ : ℂ)).symm.injective.comp Subtype.val_injective

/-- The polynomial of a state lies in the span of the descendants. -/
theorem poly_mem (μ : ℝ) (v : Sector μ) : poly μ v ∈ cyclicSpan (μ : ℂ) := by
  rw [← of_mem_lieSpan_iff, poly, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  exact v.2

/-- The Virasoro operators on a sector. -/
theorem poly_lie (μ : ℝ) (n : ℤ) (v : Sector μ) :
    poly μ ⁅L n, v⁆ = Oscillator.L (μ : ℂ) n (poly μ v) := by
  refine (OscillatorModule.of (μ : ℂ)).injective ?_
  rw [← OscillatorModule.lie_L_of]
  simp only [poly, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LieModuleHom.coe_toLinearMap, LieModuleHom.map_lie]

/-- The projection of a polynomial to a sector. -/
def project (μ : ℝ) : Fock →ₗ[ℂ] Sector μ where
  toFun p := ⟨OscillatorModule.of (μ : ℂ) (cyclicProjection μ p),
    (of_mem_lieSpan_iff _ _).2 (cyclicProjection_mem μ p)⟩
  map_add' p q := Subtype.ext (by simp)
  map_smul' t p := Subtype.ext (by simp)

/-- The polynomial of a projection. -/
theorem poly_project (μ : ℝ) (p : Fock) : poly μ (project μ p) = cyclicProjection μ p :=
  (OscillatorModule.of (μ : ℂ)).symm_apply_apply _

/-- The projection fixes the sector. -/
theorem project_poly (μ : ℝ) (v : Sector μ) : project μ (poly μ v) = v :=
  poly_injective μ (by rw [poly_project, cyclicProjection_of_mem μ (poly_mem μ v)])

/-- The projection commutes with the Virasoro operators. -/
theorem lie_project (μ : ℝ) (n : ℤ) (p : Fock) :
    ⁅L n, project μ p⁆ = project μ (Oscillator.L (μ : ℂ) n p) :=
  poly_injective μ (by rw [poly_lie, poly_project, poly_project, cyclicProjection_L])

/-- The vacuum of a sector. -/
def vac (μ : ℝ) : Sector μ :=
  ⟨OscillatorModule.vacuum (μ : ℂ), LieSubmodule.subset_lieSpan rfl⟩

/-- The polynomial of the vacuum is `1`. -/
theorem poly_vac (μ : ℝ) : poly μ (vac μ) = 1 :=
  (OscillatorModule.of (μ : ℂ)).symm_apply_apply _

/-- The vacuum is the projection of `1`. -/
theorem project_one (μ : ℝ) : project μ 1 = vac μ := by rw [← poly_vac, project_poly]

/-- A descendant of the vacuum of a sector as a polynomial. -/
theorem poly_descendant (μ : ℝ) (l : List ℕ) :
    poly μ (descendant (vac μ) l) = vacuumDescendant (μ : ℂ) l := by
  induction l with
  | nil => exact poly_vac μ
  | cons n l ih => rw [descendant_cons, poly_lie, ih]; rfl

/-- A subspace of a sector with the vacuum and every `L_{-k} u` for `k > 0` is everything. -/
theorem mem_of_vac_of_lowering (μ : ℝ) (P : Submodule ℂ (Sector μ)) (hv : vac μ ∈ P)
    (hl : ∀ k : ℤ, 0 < k → ∀ u : Sector μ, ⁅L (-k), u⁆ ∈ P) (v : Sector μ) : v ∈ P := by
  suffices cyclicSpan (μ : ℂ) ≤ P.map (poly μ) by
    obtain ⟨u, hu, he⟩ := this (poly_mem μ v)
    exact poly_injective μ he ▸ hu
  refine Submodule.span_le.2 ?_
  rintro _ ⟨l, rfl⟩
  refine ⟨_, ?_, poly_descendant μ l⟩
  obtain _ | ⟨n, l⟩ := l
  · exact hv
  · rw [descendant_cons]
    exact hl _ (by omega) _

/-- The constant term of a state of a sector. -/
def constantTerm (μ : ℝ) : Sector μ →ₗ[ℂ] ℂ := form 1 ∘ₗ poly μ

/-- The constant term of the vacuum. -/
theorem constantTerm_vac (μ : ℝ) : constantTerm μ (vac μ) = 1 := by
  rw [constantTerm, LinearMap.comp_apply, poly_vac, form_one_left, MvPolynomial.coeff_zero_one]

/-- Lowering modes have no constant term. -/
theorem constantTerm_lie_neg (μ : ℝ) {k : ℤ} (hk : 0 < k) (v : Sector μ) :
    constantTerm μ ⁅L (-k), v⁆ = 0 := by
  rw [constantTerm, LinearMap.comp_apply, poly_lie, form_comm, form_L_left, neg_neg,
    L_apply_one_of_pos _ hk, map_zero]

/-- The coefficient of `z^j` of the vertex operator from momentum `ν` to momentum `ρ`. -/
def between (ν ρ : ℝ) (j : ℤ) : Sector ν →ₗ[ℂ] Sector ρ :=
  project ρ ∘ₗ vertexCoeff ((ρ - ν : ℝ) : ℂ) j ∘ₗ poly ν

/-- The commutator of the vertex operator with `L n`. -/
theorem lie_between (ν ρ : ℝ) (n j : ℤ) (v : Sector ν) :
    ⁅L n, between ν ρ j v⁆ - between ν ρ j ⁅L n, v⁆ =
      ((((j - n : ℤ) : ℝ) + (ρ - ν) * ν + ((n : ℝ) + 1) * (ρ - ν) ^ 2 / 2 : ℝ) : ℂ) •
        between ν ρ (j - n) v := by
  simp only [between, LinearMap.comp_apply, lie_project, poly_lie]
  have h := L_vertexCoeff ((ρ - ν : ℝ) : ℂ) (ν : ℂ) n j (poly ν v)
  rw [show (ν : ℂ) + ((ρ - ν : ℝ) : ℂ) = (ρ : ℂ) by push_cast; ring] at h
  rw [← map_sub, h, map_smul]
  congr 1
  push_cast
  ring

/-- The value at a real exponent of a family indexed by integers: zero off the integers. -/
def atInt {M : Type*} [Zero M] (f : ℤ → M) (x : ℝ) : M := if (⌊x⌋ : ℝ) = x then f ⌊x⌋ else 0

/-- The value at an integer. -/
theorem atInt_intCast {M : Type*} [Zero M] (f : ℤ → M) (j : ℤ) : atInt f (j : ℝ) = f j := by
  simp [atInt]

/-- The commutator of the vertex operator at real exponents: `x` is the power of `z` minus the
shift `(ρ - ν) ν`. -/
theorem lie_atInt_between (ν ρ : ℝ) (n : ℤ) (x : ℝ) (v : Sector ν) :
    ⁅L n, atInt (between ν ρ) x v⁆ - atInt (between ν ρ) x ⁅L n, v⁆ =
      ((x - n + (ρ - ν) * ν + ((n : ℝ) + 1) * (ρ - ν) ^ 2 / 2 : ℝ) : ℂ) •
        atInt (between ν ρ) (x - n) v := by
  by_cases hx : (⌊x⌋ : ℝ) = x
  · obtain ⟨j, rfl⟩ : ∃ j : ℤ, x = (j : ℝ) := ⟨_, hx.symm⟩
    rw [← Int.cast_sub, atInt_intCast, atInt_intCast, lie_between]
  · simp [atInt, hx]

/-! ### The state space -/

/-- The state space: the sectors of momenta `0` and `μ`. -/
def Space (μ : ℝ) : Type := Sector 0 × Sector μ

variable (μ : ℝ)

instance : AddCommGroup (Space μ) := inferInstanceAs (AddCommGroup (Sector 0 × Sector μ))

instance : Module ℂ (Space μ) := inferInstanceAs (Module ℂ (Sector 0 × Sector μ))

instance : LieRingModule (VirasoroAlgebra × VirasoroAlgebra) (Space μ) where
  bracket x v := (⁅x.1, v.1⁆, ⁅x.1, v.2⁆)
  add_lie _ _ _ := Prod.ext (add_lie _ _ _) (add_lie _ _ _)
  lie_add _ _ _ := Prod.ext (lie_add _ _ _) (lie_add _ _ _)
  leibniz_lie _ _ _ := Prod.ext (leibniz_lie _ _ _) (leibniz_lie _ _ _)

instance : LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) (Space μ) where
  smul_lie _ _ _ := Prod.ext (smul_lie _ _ _) (smul_lie _ _ _)
  lie_smul _ _ _ := Prod.ext (lie_smul _ _ _) (lie_smul _ _ _)

/-- The first copy acts on both sectors. -/
theorem lie_left (x : VirasoroAlgebra) (v : Space μ) :
    ⁅((x, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ = (⁅x, v.1⁆, ⁅x, v.2⁆) :=
  rfl

/-- The second copy acts by zero. -/
theorem lie_right (x : VirasoroAlgebra) (v : Space μ) :
    ⁅((0, x) : VirasoroAlgebra × VirasoroAlgebra), v⁆ = 0 :=
  Prod.ext (zero_lie _) (zero_lie _)

/-- The inclusion of a pair of sector states. -/
def mk : (Sector 0 × Sector μ) ≃ₗ[ℂ] Space μ where
  toFun p := p
  invFun p := p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The first copy acts on the entries of a pair. -/
theorem lie_mk (x : VirasoroAlgebra) (v : Sector 0) (w : Sector μ) :
    ⁅((x, 0) : VirasoroAlgebra × VirasoroAlgebra), mk μ (v, w)⁆ = mk μ (⁅x, v⁆, ⁅x, w⁆) :=
  rfl

/-- The primary states: the vacua of the two sectors. -/
def state (i : Fin 2) : Space μ := ![mk μ (vac 0, 0), mk μ (0, vac μ)] i

/-- The weights of the primary states. -/
def weight (i : Fin 2) : ℝ := ![0, μ ^ 2 / 2] i

/-- The first central element acts by `1`. -/
theorem lie_C_left (v : Space μ) : ⁅((C, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ = v := by
  rw [lie_left]
  exact Prod.ext
    (((OscillatorModule.hasCentralCharge ((0 : ℝ) : ℂ)).lieSubmodule _ v.1).trans (one_smul _ _))
    (((OscillatorModule.hasCentralCharge (μ : ℂ)).lieSubmodule _ v.2).trans (one_smul _ _))

/-- The vacuum of a sector is an eigenvector of `L 0` that the raising modes kill. -/
theorem lie_vac (ν : ℝ) :
    ⁅L 0, vac ν⁆ = ((ν ^ 2 / 2 : ℝ) : ℂ) • vac ν ∧ ∀ k : ℤ, 0 < k → ⁅L k, vac ν⁆ = 0 := by
  refine ⟨poly_injective ν ?_, fun k hk => poly_injective ν ?_⟩
  · rw [poly_lie, map_smul, poly_vac, L_zero_apply_one]
    push_cast
    rfl
  · rw [poly_lie, map_zero, poly_vac, L_apply_one_of_pos _ hk]

/-- The weights of the primary states under the first copy. -/
theorem lie_zero_state (i : Fin 2) :
    ⁅((L 0, 0) : VirasoroAlgebra × VirasoroAlgebra), state μ i⁆ =
      (weight μ i : ℂ) • state μ i := by
  fin_cases i <;> simp [state, weight, lie_mk, (lie_vac _).1, ← map_smul, Prod.smul_mk]

/-- The raising modes kill the primary states. -/
theorem lie_pos_state (i : Fin 2) {k : ℤ} (hk : 0 < k) :
    ⁅((L k, 0) : VirasoroAlgebra × VirasoroAlgebra), state μ i⁆ = 0 := by
  fin_cases i <;> simp [state, lie_mk, (lie_vac _).2 k hk]

/-- The constant terms of the two sectors. -/
def component : Space μ →ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearMap.pi ![constantTerm 0 ∘ₗ LinearMap.fst ℂ _ _, constantTerm μ ∘ₗ LinearMap.snd ℂ _ _]

/-- The components of a pair. -/
theorem component_mk (v : Sector 0) (w : Sector μ) :
    component μ (mk μ (v, w)) = ![constantTerm 0 v, constantTerm μ w] := by
  funext i
  fin_cases i <;> rfl

/-- The components of the primary states. -/
theorem component_state (i : Fin 2) : component μ (state μ i) = Pi.single i 1 := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [state, component_mk, constantTerm_vac]

/-- The components of a combination of primary states are its coefficients. -/
theorem component_combination (f : Fin 2 →₀ ℂ) :
    component μ (Finsupp.linearCombination ℂ (state μ) f) = f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]; rfl
  | single i t =>
    rw [Finsupp.linearCombination_single, map_smul, component_state, Finsupp.single_eq_pi_single]
    funext j
    simp [Pi.single_apply]

/-- The primary states are linearly independent. -/
theorem linearIndependent_state : LinearIndependent ℂ (state μ) :=
  linearIndependent_iff.2 fun f hf => Finsupp.ext fun i => by
    have h := congrFun (component_combination μ f) i
    rw [hf, map_zero] at h
    exact h.symm

/-- The images of the lowering modes. -/
def lowering : Submodule ℂ (Space μ) :=
  Submodule.span ℂ {x | ∃ n : ℤ, 0 < n ∧ ∃ v : Space μ,
    x = ⁅((L (-n), 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ ∨
      x = ⁅((0, L (-n)) : VirasoroAlgebra × VirasoroAlgebra), v⁆}

/-- The images of the lowering modes have no components. -/
theorem component_eq_zero_of_mem_lowering {x : Space μ} (hx : x ∈ lowering μ) :
    component μ x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, v, rfl | rfl⟩ := hx
    · rw [lie_left]
      funext i
      fin_cases i
      · exact constantTerm_lie_neg 0 hk v.1
      · exact constantTerm_lie_neg μ hk v.2
    · rw [lie_right, map_zero]
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul t a _ ha => rw [map_smul, ha, smul_zero]

/-- A subspace with both primary states and every lowering image is everything. -/
theorem eq_top_of_state_of_lowering (P : Submodule ℂ (Space μ)) (hs : ∀ i, state μ i ∈ P)
    (hl : ∀ k : ℤ, 0 < k → ∀ v : Space μ,
      ⁅((L (-k), 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ ∈ P) : P = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨⟨v, w⟩, rfl⟩ := (mk μ).surjective x
  have h1 : mk μ (v, 0) ∈ P :=
    mem_of_vac_of_lowering 0 (P.comap ((mk μ).toLinearMap ∘ₗ LinearMap.inl ℂ _ _)) (hs 0)
      (fun k hk u => by
        have h := hl k hk (mk μ (u, 0))
        rwa [lie_mk, lie_zero] at h) v
  have h2 : mk μ (0, w) ∈ P :=
    mem_of_vac_of_lowering μ (P.comap ((mk μ).toLinearMap ∘ₗ LinearMap.inr ℂ _ _)) (hs 1)
      (fun k hk u => by
        have h := hl k hk (mk μ (0, u))
        rwa [lie_mk, lie_zero] at h) w
  simpa [← map_add] using P.add_mem h1 h2

/-- The primary states span a complement of the lowering images. -/
theorem isCompl_state : IsCompl (Submodule.span ℂ (Set.range (state μ))) (lowering μ) := by
  refine ⟨Submodule.disjoint_def.2 fun x hx hx' => ?_, codisjoint_iff.2 ?_⟩
  · obtain ⟨f, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
    have h := component_eq_zero_of_mem_lowering μ hx'
    rw [← Finsupp.linearCombination_apply] at h ⊢
    rw [component_combination] at h
    rw [show f = 0 from Finsupp.ext fun i => congrFun h i, map_zero]
  · exact eq_top_of_state_of_lowering μ _
      (fun i => Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩))
      fun k hk v => Submodule.mem_sup_right (Submodule.subset_span ⟨k, hk, v, Or.inl rfl⟩)

/-- The primary states generate. -/
theorem lieSpan_state :
    LieSubmodule.lieSpan ℂ (VirasoroAlgebra × VirasoroAlgebra) (Set.range (state μ)) = ⊤ := by
  let S := LieSubmodule.lieSpan ℂ (VirasoroAlgebra × VirasoroAlgebra) (Set.range (state μ))
  have hS : ∀ i, state μ i ∈ S := fun i => LieSubmodule.subset_lieSpan ⟨i, rfl⟩
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨⟨v, w⟩, rfl⟩ := (mk μ).surjective x
  have key : ∀ l, mk μ (descendant (vac 0) l, 0) ∈ S ∧ mk μ (0, descendant (vac μ) l) ∈ S := by
    intro l
    induction l with
    | nil => exact ⟨hS 0, hS 1⟩
    | cons n l ih =>
      have h1 := S.lie_mem (x := (L (-((n : ℤ) + 1)), 0)) ih.1
      have h2 := S.lie_mem (x := (L (-((n : ℤ) + 1)), 0)) ih.2
      rw [lie_mk, lie_zero] at h1 h2
      simp only [descendant_cons]
      exact ⟨h1, h2⟩
  have h1 : mk μ (v, 0) ∈ S := by
    suffices cyclicSpan ((0 : ℝ) : ℂ) ≤
        ((S : Submodule ℂ (Space μ)).comap
          ((mk μ).toLinearMap ∘ₗ LinearMap.inl ℂ _ _)).map (poly 0) by
      obtain ⟨u, hu, he⟩ := this (poly_mem 0 v)
      exact poly_injective 0 he ▸ hu
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    exact ⟨_, (key l).1, poly_descendant 0 l⟩
  have h2 : mk μ (0, w) ∈ S := by
    suffices cyclicSpan (μ : ℂ) ≤
        ((S : Submodule ℂ (Space μ)).comap
          ((mk μ).toLinearMap ∘ₗ LinearMap.inr ℂ _ _)).map (poly μ) by
      obtain ⟨u, hu, he⟩ := this (poly_mem μ w)
      exact poly_injective μ he ▸ hu
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    exact ⟨_, (key l).2, poly_descendant μ l⟩
  simpa [← map_add] using add_mem h1 h2

/-- The coefficient of `z^a z̄^b` of the charged field: the charge `μ` from momentum `0` to
momentum `μ`, the charge `-μ` back, the powers shifted by the products of charge and momentum. -/
def charged (a b : ℝ) : Module.End ℂ (Space μ) :=
  if b = 0 then
    (mk μ).toLinearMap ∘ₗ LinearMap.prod (atInt (between μ 0) (a + μ ^ 2) ∘ₗ LinearMap.snd ℂ _ _)
      (atInt (between 0 μ) a ∘ₗ LinearMap.fst ℂ _ _) ∘ₗ (mk μ).symm.toLinearMap
  else 0

/-- The charged field on a pair. -/
theorem charged_mk (a b : ℝ) (v : Sector 0) (w : Sector μ) :
    charged μ a b (mk μ (v, w)) = if b = 0 then
      mk μ (atInt (between μ 0) (a + μ ^ 2) w, atInt (between 0 μ) a v) else 0 := by
  rw [charged]
  split_ifs <;> simp

/-- The first commutator of the charged field. -/
theorem lie_charged (m : ℤ) (a b : ℝ) (x : Space μ) :
    ⁅((L m, 0) : VirasoroAlgebra × VirasoroAlgebra), charged μ a b x⁆ -
        charged μ a b ⁅((L m, 0) : VirasoroAlgebra × VirasoroAlgebra), x⁆ =
      ((a - m + μ ^ 2 / 2 * (m + 1) : ℝ) : ℂ) • charged μ (a - m) b x := by
  obtain ⟨⟨v, w⟩, rfl⟩ := (mk μ).surjective x
  have hl : ∀ (v : Sector 0) (w : Sector μ),
      ⁅((L m, 0) : VirasoroAlgebra × VirasoroAlgebra), mk μ (v, w)⁆ =
        mk μ (⁅L m, v⁆, ⁅L m, w⁆) := fun _ _ => rfl
  rw [hl, charged_mk, charged_mk, charged_mk]
  by_cases hb : b = 0
  · simp only [if_pos hb]
    rw [hl, ← map_sub, ← map_smul]
    congr 1
    refine Prod.ext ?_ ?_
    · change ⁅L m, _⁆ - _ = _ • _
      rw [lie_atInt_between, show a - m + μ ^ 2 = a + μ ^ 2 - m by ring]
      congr 2
      ring
    · change ⁅L m, _⁆ - _ = _ • _
      rw [lie_atInt_between]
      congr 2
      ring
  · simp only [if_neg hb, lie_zero, sub_zero, smul_zero]

/-- The charged field is primary of weights `(μ²/2, 0)`. -/
theorem isPrimaryField_charged : IsPrimaryField (charged μ) (μ ^ 2 / 2) 0 := by
  intro m a b
  dsimp only
  refine ⟨LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_⟩
  · simp only [LinearMap.sub_apply, Module.End.mul_apply, LieModule.toEnd_apply_apply,
      LinearMap.smul_apply]
    exact lie_charged μ m a b x
  · simp only [LinearMap.sub_apply, Module.End.mul_apply, LieModule.toEnd_apply_apply,
      LinearMap.smul_apply, lie_right, map_zero, sub_zero]
    by_cases hb : b = (m : ℝ)
    · simp [hb]
    · rw [charged, if_neg (sub_ne_zero.2 hb), LinearMap.zero_apply, smul_zero]

/-- The vertex operator from the vacuum gives `L_{-1}^j / j!` of the charged vacuum. -/
theorem between_vac (j : ℕ) :
    (j.factorial : ℂ) • between 0 μ (j : ℤ) (vac 0) =
      ((LieModule.toEnd ℂ VirasoroAlgebra (Sector μ) (L (-1))) ^ j) (vac μ) := by
  have h : ∀ j : ℤ, between 0 μ j (vac 0) = project μ (creationCoeff (μ : ℂ) j) := fun j => by
    rw [between, LinearMap.comp_apply, LinearMap.comp_apply, poly_vac, vertexCoeff_one, sub_zero]
  induction j with
  | zero => simp [h, creationCoeff_zero, project_one]
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ← ih, LieModule.toEnd_apply_apply, lie_smul, h, h,
      lie_project, L_neg_one_creationCoeff, map_smul, smul_smul, Nat.factorial_succ]
    push_cast
    ring_nf

/-- The vertex operator from the vacuum has no negative powers. -/
theorem between_vac_of_neg {j : ℤ} (hj : j < 0) : between 0 μ j (vac 0) = 0 := by
  rw [between, LinearMap.comp_apply, LinearMap.comp_apply, poly_vac, vertexCoeff_one,
    creationCoeff_of_neg _ hj, map_zero]

/-- The charge `-μ` takes the charged vacuum to the vacuum at the power `z^0`. -/
theorem between_back_zero : between μ 0 0 (vac μ) = vac 0 := by
  rw [between, LinearMap.comp_apply, LinearMap.comp_apply, poly_vac, vertexCoeff_one,
    creationCoeff_zero, project_one]

end BosonPair

end VirasoroAlgebra
