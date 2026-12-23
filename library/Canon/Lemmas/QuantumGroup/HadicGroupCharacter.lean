/-
The characters of a reductive group as representations of its h-adic quantum group.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Canon.Lemmas.LinearAlgebraicGroup.Differential
import Canon.Lemmas.LinearAlgebraicGroup.SplitDatum
import Canon.Lemmas.QuantumGroup.HadicDiagRep

/-!
# Characters of a reductive group as representations of its quantum group

Let `G` be a reductive group, `T` a maximal torus and `κ` a nondegenerate invariant symmetric form
on the Lie algebra of `G`.  The differential of a character of `G` vanishes on brackets, so its
restriction to the Lie algebra of `T` is orthogonal to the roots in the form induced by `κ`.  The
character is therefore an object of rank one of the category of weight representations of the
quantum group of `G`.

## Main results

* `Lie.SplitReductive.IsDatum.dualForm_eq_zero_of_lie_eq_zero`: a linear form that vanishes on
  brackets is orthogonal to the roots.
* `LinearAlgebraicGroup.exists_differential_of_character`: the differential of a character.
* `QuantumGroup.HadicWeightRep.exists_of_lie_eq_zero`: a linear form on the Lie algebra that
  vanishes on brackets and is integral on the torus is the weight of an object of rank one.
* `QuantumGroup.HadicWeightRep.exists_of_character`: every character of `G` is an object.
* `QuantumGroup.HadicWeightRep.exists_det`: the determinant is the object whose weight is the
  trace.
-/

open PowerSeries

open scoped Matrix.Norms.L2Operator Topology

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

/-- In the form induced by an invariant form the restriction of a linear form that vanishes on all
brackets is orthogonal to every root. -/
theorem Lie.SplitReductive.IsDatum.dualForm_eq_zero_of_lie_eq_zero {g : Type*} [LieRing g]
    [LieAlgebra ℂ g] [Module.Finite ℂ g] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {H : LieSubalgebra ℂ g} {κ : LinearMap.BilinForm ℂ g} {ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
    (S : IsDatum H κ ρ) {χ : g →ₗ[ℂ] ℂ} (hχ : ∀ x y : g, χ ⁅x, y⁆ = 0) {β : Module.Dual ℂ H}
    {x : g} (hx : x ∈ rootVectors H β) (hx0 : x ≠ 0) :
    H.dualForm κ (χ ∘ₗ (H.incl : H →ₗ[ℂ] g)) β = 0 := by
  obtain ⟨y, hy, hne⟩ := S.exists_apply_ne_zero hx hx0
  have h := hχ x y
  rw [S.lie_eq hx hy, map_smul, smul_eq_mul, mul_eq_zero] at h
  rw [S.dualForm_eq]
  exact h.resolve_left hne

namespace LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}

/-- A multiplicative function of a real variable with derivative `c` at `0` is `t ↦ exp (c t)`. -/
theorem eq_exp_of_map_add {φ : ℝ → ℂ} (h0 : φ 0 = 1) (hadd : ∀ s t, φ (s + t) = φ s * φ t) {c : ℂ}
    (hc : HasDerivAt φ c 0) (t : ℝ) : φ t = Complex.exp (t * c) := by
  have hd : ∀ t, HasDerivAt φ (φ t * c) t := fun t => by
    have h1 : HasDerivAt (fun s => φ t * φ (s - t)) (φ t * c) t := by
      refine HasDerivAt.const_mul _ ?_
      have h2 : HasDerivAt φ c (t - t) := by rwa [sub_self]
      simpa using h2.comp_sub_const t t
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    change φ s = φ t * φ (s - t)
    rw [← hadd, add_sub_cancel]
  have he : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (-(t * c)))
      (Complex.exp (-(t * c)) * -c) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => -((t : ℂ) * c)) (-(1 * c)) t :=
      (Complex.ofRealCLM.hasDerivAt.mul_const c).neg
    simpa using h1.cexp
  have hconst : ∀ t : ℝ, φ t * Complex.exp (-(t * c)) = 1 := fun t => by
    have h := is_const_of_deriv_eq_zero
      (f := fun t : ℝ => φ t * Complex.exp (-(t * c)))
      (fun t => ((hd t).mul (he t)).differentiableAt)
      (fun t => ((hd t).mul (he t)).deriv.trans (by ring)) t 0
    simpa [h0] using h
  have h := hconst t
  rw [Complex.exp_neg, mul_inv_eq_one₀ (Complex.exp_ne_zero _)] at h
  exact h

/-- **The differential of a character.** A character of a Zariski closed group that is given by a
regular function has a differential, a linear form on the Lie algebra that vanishes on brackets,
and its value at an exponential is the exponential of the differential. -/
theorem exists_differential_of_character (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ)))
    (χ : G →* ℂˣ) {f : GL n ℂ → ℂ} (hf : f ∈ regularFunctions n ℂ) (hχ : ∀ g : G, f g = χ g) :
    ∃ l : lieAlgebra G →ₗ[ℂ] ℂ, (∀ A B : lieAlgebra G, l ⁅A, B⁆ = 0) ∧
      ∀ (A : lieAlgebra G) (g : G),
        ((g : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (A : Matrix n n ℂ) →
          (χ g : ℂ) = Complex.exp (l A) := by
  let R : Representation ℂ G ℂ :=
    { toFun := fun g => (χ g : ℂ) • LinearMap.id
      map_one' := by simp; rfl
      map_mul' := fun a b => LinearMap.ext fun v => by simp [mul_left_comm, mul_assoc] }
  have hR : IsRational G R := fun v φ => by
    refine ⟨φ v • f, Subalgebra.smul_mem _ hf _, fun g => ?_⟩
    change φ ((χ g : ℂ) • v) = φ v • f g
    rw [map_smul, hχ, smul_eq_mul, smul_eq_mul, mul_comm]
  obtain ⟨ρ, hρ⟩ := IsRational.exists_lieHom_isDifferential hG hR
  have hval : ∀ (u : Module.End ℂ ℂ) (v : ℂ), u v = v * u 1 := fun u v => by
    conv_lhs => rw [← mul_one v, ← smul_eq_mul, map_smul, smul_eq_mul]
  refine ⟨(LinearMap.applyₗ (1 : ℂ)) ∘ₗ (ρ : lieAlgebra G →ₗ[ℂ] Module.End ℂ ℂ), fun A B => ?_,
    fun A g hg => ?_⟩
  · change ρ ⁅A, B⁆ 1 = 0
    rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, hval _ (ρ B 1), hval _ (ρ A 1), mul_comm, sub_self]
  · obtain ⟨γ, hγ⟩ := exists_oneParameter_of_isClosed_zariski hG A
    have h := eq_exp_of_map_add (φ := fun t => (χ (γ t) : ℂ))
      (by rw [oneParameter_zero _ γ hγ, map_one, Units.val_one])
      (fun s t => by rw [oneParameter_add _ γ hγ, map_mul, Units.val_mul]) (c := ρ A 1) (by
        have h1 := hρ A γ hγ 1 LinearMap.id
        simpa [R] using h1) 1
    have e : γ 1 = g := Subtype.ext (Units.ext (by rw [hγ, one_smul, hg]))
    rw [e] at h
    rw [h, Complex.ofReal_one, one_mul]
    rfl

end LinearAlgebraicGroup

namespace QuantumGroup.HadicWeightRep

open LinearAlgebraicGroup Lie.SplitReductive

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
  {G T : Subgroup (GL n ℂ)} {κ : LinearMap.BilinForm ℂ (lieAlgebra G)}
  {α : ι → Module.Dual ℂ (lieSubalgebra G T)}

/-- **A linear form on the Lie algebra that vanishes on brackets is an object of rank one**, if its
restriction to the torus lies in the character lattice: the restriction is orthogonal to the simple
roots for the form induced by any invariant form. -/
theorem exists_of_lie_eq_zero (hG : IsReductive G) (hT : IsMaximalTorus G T)
    (hκ : κ.Nondegenerate) (hsymm : κ.IsSymm) (hinv : κ.lieInvariant (lieAlgebra G))
    (hα : (lieSubalgebra G T).IsRootBase α) [IsCartanForm ((lieSubalgebra G T).dualForm κ) α]
    [Fact (∀ i, α i ∈ characterLattice G T)] {l : lieAlgebra G →ₗ[ℂ] ℂ}
    (hl : ∀ x y : lieAlgebra G, l ⁅x, y⁆ = 0)
    (hw : l ∘ₗ ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G) ∈
      characterLattice G T) :
    (∀ i, (lieSubalgebra G T).dualForm κ (α i)
      (l ∘ₗ ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)) = 0) ∧
      ∃ M : HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm κ) α,
        Module.finrank ℂ⟦X⟧ M.M = 1 ∧ ∀ (x : lieSubalgebra G T) (v : M.M),
          M.H x v = C (l x) • v := by
  have S := hT.isDatum hG hκ hsymm hinv
  have h0 : ∀ i, (lieSubalgebra G T).dualForm κ (α i)
      (l ∘ₗ ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)) = 0 := fun i => by
    obtain ⟨-, e, -, he0, he⟩ := hα.2.1 i
    rw [S.dualForm_comm]
    exact S.dualForm_eq_zero_of_lie_eq_zero hl (mem_rootVectors.2 he) he0
  refine ⟨h0, diagRep (fun _ : Unit => _) (fun _ => hw) (fun _ i => ?_), ?_, fun x v => ?_⟩
  · rw [pairing, h0, S.dualForm_comm, h0, add_zero, zero_div]
  · exact (Module.finrank_pi ℂ⟦X⟧).trans Fintype.card_unit
  · exact funext fun s => diagRep_H_apply (fun _ : Unit => _) (fun _ => hw) _ x v s

/-- **Every character of a reductive group is an object of the category of its quantum group.**
The weight of the object is the differential `l` of the character `χ`. -/
theorem exists_of_character (hG : IsReductive G) (hT : IsMaximalTorus G T)
    (hκ : κ.Nondegenerate) (hsymm : κ.IsSymm) (hinv : κ.lieInvariant (lieAlgebra G))
    (hα : (lieSubalgebra G T).IsRootBase α) [IsCartanForm ((lieSubalgebra G T).dualForm κ) α]
    [Fact (∀ i, α i ∈ characterLattice G T)] (χ : G →* ℂˣ) {f : GL n ℂ → ℂ}
    (hf : f ∈ regularFunctions n ℂ) (hχ : ∀ g : G, f g = χ g) :
    ∃ l : lieAlgebra G →ₗ[ℂ] ℂ,
      (∀ (x : lieAlgebra G) (g : G),
        ((g : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (x : Matrix n n ℂ) →
          (χ g : ℂ) = Complex.exp (l x)) ∧
      ∃ M : HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm κ) α,
        Module.finrank ℂ⟦X⟧ M.M = 1 ∧ ∀ (x : lieSubalgebra G T) (v : M.M),
          M.H x v = C (l x) • v := by
  obtain ⟨l, hl, hexp⟩ := exists_differential_of_character hG.1 χ hf hχ
  refine ⟨l, hexp, (exists_of_lie_eq_zero hG hT hκ hsymm hinv hα hl ?_).2⟩
  refine ⟨f, hf, _, inverse_mem_regularFunctions hf, fun a ha b hb => ?_, fun a ha => ?_,
    fun x u hu hx => ?_⟩
  · have h := congrArg Units.val (map_mul χ ⟨a, hT.2.1 ha⟩ ⟨b, hT.2.1 hb⟩)
    rw [Units.val_mul, ← hχ, ← hχ, ← hχ] at h
    exact h
  · have h := congrArg Units.val (map_mul χ ⟨a, hT.2.1 ha⟩ ⟨a, hT.2.1 ha⟩⁻¹)
    rw [mul_inv_cancel, map_one, Units.val_mul, ← hχ, ← hχ, Units.val_one] at h
    exact h.symm
  · exact (hχ ⟨u, hT.2.1 hu⟩).trans (hexp x ⟨u, hT.2.1 hu⟩ hx)

/-- **The determinant is an object**: it is the object of rank one whose weight is the trace. -/
theorem exists_det (hG : IsReductive G) (hT : IsMaximalTorus G T)
    (hκ : κ.Nondegenerate) (hsymm : κ.IsSymm) (hinv : κ.lieInvariant (lieAlgebra G))
    (hα : (lieSubalgebra G T).IsRootBase α) [IsCartanForm ((lieSubalgebra G T).dualForm κ) α]
    [Fact (∀ i, α i ∈ characterLattice G T)] :
    ∃ M : HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm κ) α,
      Module.finrank ℂ⟦X⟧ M.M = 1 ∧ ∀ (x : lieSubalgebra G T) (v : M.M),
        M.H x v = C ((x : lieAlgebra G) : Matrix n n ℂ).trace • v := by
  obtain ⟨P, hP⟩ := hT.1.2.2
  let l : lieAlgebra G →ₗ[ℂ] ℂ :=
    Matrix.traceLinearMap n ℂ ℂ ∘ₗ ((lieAlgebra G).incl : lieAlgebra G →ₗ[ℂ] Matrix n n ℂ)
  refine (exists_of_lie_eq_zero hG hT hκ hsymm hinv hα (l := l) (fun x y => ?_) ?_).2
  · change ((⁅x, y⁆ : lieAlgebra G) : Matrix n n ℂ).trace = 0
    rw [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  · have e : l ∘ₗ ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G) =
        ∑ a, torusWeight G T P a := by
      refine LinearMap.ext fun x => ?_
      rw [LinearMap.sum_apply]
      simp only [torusWeight_apply, diagEntry_apply]
      change ((x : lieAlgebra G) : Matrix n n ℂ).trace = Matrix.trace _
      rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
    rw [e]
    exact sum_mem fun a _ => torusWeight_mem_characterLattice G hP hT.1.1 a

end QuantumGroup.HadicWeightRep
