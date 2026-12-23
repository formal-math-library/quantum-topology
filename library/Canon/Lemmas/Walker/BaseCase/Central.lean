/-
Near the trivial representation a perturbed pair of handlebodies has no common representation.
-/
import Canon.Lemmas.SU2Rep.GaugeSlice
import Canon.Lemmas.SU2Rep.RepSpaceTopology
import Canon.Lemmas.Walker.BaseCase.ClassFamily
import Canon.Lemmas.Walker.BaseCase.IsolatedZero

/-!
# Isolation of the trivial representation

Let `j₁` and `j₂` be homomorphisms of a group `Γ` to free groups `G₁` and `G₂` such that no
homomorphism of `Γ` to the real numbers but `0` factors through both.  Let `f t` be a smooth family
of maps from `Hom(G₁, SU(2))` to `Hom(Γ, SU(2))` that restricts every reducible representation along
`j₁`.  The derivative of `f t` at the trivial representation is then that of the restriction, since
the reducible directions span.  So near the trivial representations no `f t σ` is the restriction of
a representation of `G₂`, except for the trivial ones.

## Main results

* `ComparisonTheorems.Walker.eventually_eq_one_of_meeting`
-/

open Matrix SU2Rep Topology Filter
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

attribute [local instance] homTopology

section Family

variable {ι G : Type*} [Group G]

/-- The homomorphism to the real numbers with given values on a free basis. -/
def valueHom (x : FreeGroupBasis ι G) (c : ι → ℝ) : G →* Multiplicative ℝ :=
  (FreeGroup.lift fun k => Multiplicative.ofAdd (c k)).comp x.repr.toMonoidHom

/-- The value of `valueHom` at an element of the basis. -/
theorem valueHom_basis (x : FreeGroupBasis ι G) (c : ι → ℝ) (k : ι) :
    valueHom x c (x k) = Multiplicative.ofAdd (c k) := by
  simp [valueHom]

/-- `valueHom` of the values `0` is trivial. -/
theorem valueHom_zero (x : FreeGroupBasis ι G) (w : G) : valueHom x (fun _ => 0) w = 1 := by
  have h : valueHom x (fun _ => 0) = 1 := x.ext_hom _ _ fun k => by
    rw [valueHom_basis]
    rfl
  rw [h, MonoidHom.one_apply]

/-- The representations of a free group near the trivial one, with a parameter in `su(2)` for each
element of a basis. -/
def nearTrivial (x : FreeGroupBasis ι G) (ξ : ι × Fin 3 → ℝ) : G →* specialUnitaryGroup (Fin 2) ℂ :=
  (wordFamily (fun _ => 1) ξ).comp x.repr.toMonoidHom

/-- The parameter `0` belongs to the trivial representation. -/
theorem nearTrivial_zero (x : FreeGroupBasis ι G) : nearTrivial x 0 = 1 := by
  have h := wordFamily_zero (1 : FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ)
  ext1 w
  exact DFunLike.congr_fun h (x.repr w)

/-- The matrix entries are smooth in the parameter. -/
theorem contDiff_nearTrivial [Fintype ι] (x : FreeGroupBasis ι G) (w : G) (p q : Fin 2) :
    ContDiff ℝ ∞ fun ξ : ι × Fin 3 → ℝ => (nearTrivial x ξ w).1 p q :=
  contDiff_wordFamily _ (x.repr w) p q

/-- The crossed homomorphism of the trivial representation with given values on the letters has the
sums of the exponents as coordinates. -/
theorem freeCocycle_one_su2Family (ξ : ι × Fin 3 → ℝ) (w : FreeGroup ι) :
    freeCocycle 1 (su2Family ι ξ) w = su2Mat
      (Multiplicative.toAdd (FreeGroup.lift (fun k => Multiplicative.ofAdd (ξ (k, 0))) w))
      (Multiplicative.toAdd (FreeGroup.lift (fun k => Multiplicative.ofAdd (ξ (k, 1))) w))
      (Multiplicative.toAdd (FreeGroup.lift (fun k => Multiplicative.ofAdd (ξ (k, 2))) w)) := by
  have hmul : ∀ v w : FreeGroup ι, freeCocycle 1 (su2Family ι ξ) (v * w) =
      freeCocycle 1 (su2Family ι ξ) v + freeCocycle 1 (su2Family ι ξ) w := fun v w => by
    rw [freeCocycle_mul]
    simp
  induction w using FreeGroup.induction_on with
  | C1 =>
    rw [freeCocycle_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su2Mat]
  | of k =>
    rw [freeCocycle_of]
    simp [su2Family_apply]
  | inv_of k ih =>
    have h := hmul (FreeGroup.of k)⁻¹ (FreeGroup.of k)
    rw [inv_mul_cancel, freeCocycle_one] at h
    rw [eq_neg_of_add_eq_zero_left h.symm, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su2Mat] <;> ring
  | mul v w hv hw =>
    rw [hmul, hv, hw, su2Mat_add]
    simp

/-- The velocity of the family along a line through the trivial representation. -/
theorem hasDerivAt_nearTrivial (x : FreeGroupBasis ι G) (ξ : ι × Fin 3 → ℝ) (w : G)
    (p q : Fin 2) :
    HasDerivAt (fun s : ℝ => (nearTrivial x (s • ξ) w).1 p q)
      (su2Mat (Multiplicative.toAdd (valueHom x (fun k => ξ (k, 0)) w))
        (Multiplicative.toAdd (valueHom x (fun k => ξ (k, 1)) w))
        (Multiplicative.toAdd (valueHom x (fun k => ξ (k, 2)) w)) p q) 0 := by
  have h := hasDerivAt_wordFamily_smul (1 : FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ) ξ
    (x.repr w) p q
  rw [freeCocycle_one_su2Family, MonoidHom.one_apply, OneMemClass.coe_one, mul_one] at h
  exact h

/-- With parameters on one axis of `su(2)` the representations are reducible. -/
theorem not_isIrreducible_nearTrivial (x : FreeGroupBasis ι G) {ξ : ι × Fin 3 → ℝ} (i : Fin 3)
    (h : ∀ k j, j ≠ i → ξ (k, j) = 0) : ¬IsIrreducible (nearTrivial x ξ) := by
  intro hirr
  obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute _).1 hirr
  refine hne ?_
  have hmat : ∀ k l : ι, su2Mat (ξ (k, 0)) (ξ (k, 1)) (ξ (k, 2)) *
      su2Mat (ξ (l, 0)) (ξ (l, 1)) (ξ (l, 2)) =
        su2Mat (ξ (l, 0)) (ξ (l, 1)) (ξ (l, 2)) * su2Mat (ξ (k, 0)) (ξ (k, 1)) (ξ (k, 2)) := by
    intro k l
    have hk := h k
    have hl := h l
    fin_cases i
    · rw [hk 1 (by decide), hk 2 (by decide), hl 1 (by decide), hl 2 (by decide)]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · rw [hk 0 (by decide), hk 2 (by decide), hl 0 (by decide), hl 2 (by decide)]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · rw [hk 0 (by decide), hk 1 (by decide), hl 0 (by decide), hl 1 (by decide)]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hletters : ∀ k l : ι, wordFamily (fun _ => 1) ξ (FreeGroup.of k) *
      wordFamily (fun _ => 1) ξ (FreeGroup.of l) = wordFamily (fun _ => 1) ξ (FreeGroup.of l) *
        wordFamily (fun _ => 1) ξ (FreeGroup.of k) := by
    intro k l
    rw [wordFamily_of, wordFamily_of, mul_one, mul_one]
    refine Subtype.ext ?_
    rw [Submonoid.coe_mul, Submonoid.coe_mul, su2Curve_coe, su2Curve_coe, smul_mul_smul_comm,
      smul_mul_smul_comm, mul_comm (Complex.ofReal _)]
    congr 1
    simp only [Complex.ofReal_one, one_smul, mul_add, add_mul, one_mul, mul_one, hmat k l]
    abel
  exact commute_map_freeGroup (wordFamily (fun _ => 1) ξ) (wordFamily (fun _ => 1) ξ (x.repr γ))
    (fun k => (commute_map_freeGroup (wordFamily (fun _ => 1) ξ) _ (hletters k) (x.repr γ)).symm)
    (x.repr δ)

/-- The parameter of a representation near the trivial one. -/
def trivialChart (x : FreeGroupBasis ι G) (σ : G →* specialUnitaryGroup (Fin 2) ℂ) :
    ι × Fin 3 → ℝ :=
  tupleChart (fun _ => 1) fun k => σ (x k)

/-- Representations near the trivial one belong to the family, with a small parameter. -/
theorem tendsto_trivialChart [Finite ι] (x : FreeGroupBasis ι G) :
    Tendsto (trivialChart x) (𝓝 1) (𝓝 0) ∧ ∀ᶠ σ in 𝓝 1, nearTrivial x (trivialChart x σ) = σ := by
  have hc : Continuous fun (σ : G →* specialUnitaryGroup (Fin 2) ℂ) k => σ (x k) :=
    continuous_pi fun k => continuous_hom_apply (x k)
  have hopen := isOpen_setOf_forall_re_pos (ι := ι) fun _ => 1
  have hmem : (fun k => (1 : G →* specialUnitaryGroup (Fin 2) ℂ) (x k)) ∈
      {B : ι → specialUnitaryGroup (Fin 2) ℂ |
        ∀ k, 0 < ((B k * ((fun _ => 1 : ι → specialUnitaryGroup (Fin 2) ℂ) k)⁻¹).1 0 0).re} := by
    intro k
    simp
  refine ⟨?_, ?_⟩
  · have h1 : ContinuousAt (tupleChart fun _ : ι => (1 : specialUnitaryGroup (Fin 2) ℂ))
        (fun k => (1 : G →* specialUnitaryGroup (Fin 2) ℂ) (x k)) :=
      (continuousOn_tupleChart _).continuousAt (hopen.mem_nhds hmem)
    have h2 : tupleChart (fun _ : ι => (1 : specialUnitaryGroup (Fin 2) ℂ))
        (fun k => (1 : G →* specialUnitaryGroup (Fin 2) ℂ) (x k)) = 0 := by
      have h := tupleChart_genFamily (fun _ : ι => (1 : specialUnitaryGroup (Fin 2) ℂ)) 0
      rwa [genFamily_zero] at h
    have h3 := h1.tendsto.comp (hc.tendsto 1)
    rwa [h2] at h3
  · filter_upwards [(hopen.preimage hc).mem_nhds hmem] with σ hσ
    refine x.ext_hom _ _ fun k => ?_
    have h := congrFun
      (genFamily_tupleChart (fun _ : ι => (1 : specialUnitaryGroup (Fin 2) ℂ)) hσ) k
    simpa [nearTrivial, wordFamily, trivialChart] using h

end Family

/-- The part of a parameter on one axis of `su(2)`. -/
def onAxis {ι : Type*} (i : Fin 3) (ξ : ι × Fin 3 → ℝ) : ι × Fin 3 → ℝ :=
  fun k => if k.2 = i then ξ k else 0

/-- A parameter is the sum of its parts on the three axes. -/
theorem onAxis_add {ι : Type*} (ξ : ι × Fin 3 → ℝ) : onAxis 0 ξ + onAxis 1 ξ + onAxis 2 ξ = ξ := by
  funext ⟨k, i⟩
  fin_cases i <;> simp [onAxis]

/-- **The trivial representation is isolated.**  Let `f t` be a smooth family of maps of
representations that restricts reducible representations along `j₁`.  If no homomorphism to the real
numbers but the trivial one factors through both `j₁` and `j₂`, then near the trivial
representations no `f t σ` is the restriction along `j₂` of a representation, except for the trivial
ones. -/
theorem eventually_eq_one_of_meeting {ι₁ ι₂ Γ G₁ G₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Group Γ]
    [Group G₁] [Group G₂] (x₁ : FreeGroupBasis ι₁ G₁) (x₂ : FreeGroupBasis ι₂ G₂) {j₁ : Γ →* G₁}
    {j₂ : Γ →* G₂}
    {f : ℝ → (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
      (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ t σ, F (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f t σ γ).1 p q)
    (hred : ∀ t σ, ¬SU2Rep.IsIrreducible σ → f t σ = σ.comp j₁)
    (hj : ∀ (v : G₁ →* Multiplicative ℝ) (w : G₂ →* Multiplicative ℝ), v.comp j₁ = w.comp j₂ →
      v = 1 ∧ w = 1) (t₀ : ℝ) :
    ∀ᶠ z : ℝ × (G₁ →* specialUnitaryGroup (Fin 2) ℂ) × (G₂ →* specialUnitaryGroup (Fin 2) ℂ) in
      𝓝 (t₀, 1, 1), f z.1 z.2.1 = z.2.2.comp j₂ → z.2.1 = 1 ∧ z.2.2 = 1 := by
  classical
  let E := (ι₁ × Fin 3 → ℝ) × (ι₂ × Fin 3 → ℝ)
  let a : Γ → Fin 2 → Fin 2 → ℝ × E → ℂ := fun γ p q z => (f z.1 (nearTrivial x₁ z.2.1) γ).1 p q
  let b : Γ → Fin 2 → Fin 2 → ℝ × E → ℂ := fun γ p q z => (nearTrivial x₂ z.2.2 (j₂ γ)).1 p q
  have ha : ∀ γ p q, ContDiff ℝ ∞ (a γ p q) := fun γ p q => contDiffOn_univ.1
    (contDiffOn_smoothFamily hf contDiff_fst.contDiffOn (fun δ p q =>
      ((contDiff_nearTrivial x₁ δ p q).comp (contDiff_fst.comp contDiff_snd)).contDiffOn) γ p q)
  have hb : ∀ γ p q, ContDiff ℝ ∞ (b γ p q) := fun γ p q =>
    (contDiff_nearTrivial x₂ (j₂ γ) p q).comp (contDiff_snd.comp contDiff_snd)
  let h : Γ × Fin 2 × Fin 2 × (ℂ →L[ℝ] ℝ) → ℝ × E → ℝ := fun w z =>
    w.2.2.2 (a w.1 w.2.1 w.2.2.1 z - b w.1 w.2.1 w.2.2.1 z)
  have hh : ∀ w, ContDiff ℝ ∞ (h w) := fun w => w.2.2.2.contDiff.comp ((ha _ _ _).sub (hb _ _ _))
  have hone : ∀ t, f t 1 = 1 := fun t => by
    refine (hred t 1 fun h => ?_).trans rfl
    obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute _).1 h
    exact hne rfl
  have key := eventually_eq_zero_of_fderiv (h := h) (t₀ := t₀)
    (fun w => (hh w).contDiffAt.of_le (by simp)) (fun w t => ?_) fun v hv => ?_
  · obtain ⟨hc₁, he₁⟩ := tendsto_trivialChart x₁
    obtain ⟨hc₂, he₂⟩ := tendsto_trivialChart x₂
    have ht : Tendsto (fun z : ℝ × (G₁ →* specialUnitaryGroup (Fin 2) ℂ) ×
        (G₂ →* specialUnitaryGroup (Fin 2) ℂ) =>
          (z.1, ((trivialChart x₁ z.2.1, trivialChart x₂ z.2.2) : E))) (𝓝 (t₀, 1, 1))
        (𝓝 (t₀, 0)) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact tendsto_fst.prodMk_nhds ((hc₁.comp (tendsto_fst.comp tendsto_snd)).prodMk_nhds
        (hc₂.comp (tendsto_snd.comp tendsto_snd)))
    have he : ∀ᶠ z : ℝ × (G₁ →* specialUnitaryGroup (Fin 2) ℂ) ×
        (G₂ →* specialUnitaryGroup (Fin 2) ℂ) in 𝓝 (t₀, 1, 1),
          nearTrivial x₁ (trivialChart x₁ z.2.1) = z.2.1 ∧
            nearTrivial x₂ (trivialChart x₂ z.2.2) = z.2.2 := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact ((tendsto_fst.comp tendsto_snd).eventually he₁).and
        ((tendsto_snd.comp tendsto_snd).eventually he₂)
    filter_upwards [ht.eventually key, he] with z hz ⟨e₁, e₂⟩ hmeet
    have h0 := hz fun w => by
      simp only [h, a, b, e₁, e₂, hmeet, MonoidHom.comp_apply, sub_self, map_zero]
    have h1 : trivialChart x₁ z.2.1 = 0 := congrArg Prod.fst h0
    have h2 : trivialChart x₂ z.2.2 = 0 := congrArg Prod.snd h0
    rw [h1, nearTrivial_zero] at e₁
    rw [h2, nearTrivial_zero] at e₂
    exact ⟨e₁.symm, e₂.symm⟩
  · simp [h, a, b, nearTrivial_zero, hone]
  · obtain ⟨ξ, η⟩ := v
    have hline : ∀ w (u : E) (m : ℝ), HasDerivAt (fun s : ℝ => h w (t₀, s • u)) m 0 →
        fderiv ℝ (h w) (t₀, 0) (0, u) = m := by
      intro w u m hm
      refine fderiv_apply_eq_of_hasDerivAt_line ((hh w).differentiable (by simp) _) ?_
      simpa using hm
    let A : Fin 3 → Γ → ℝ := fun i γ =>
      Multiplicative.toAdd (valueHom x₁ (fun k => ξ (k, i)) (j₁ γ))
    let B : Fin 3 → Γ → ℝ := fun i γ =>
      Multiplicative.toAdd (valueHom x₂ (fun k => η (k, i)) (j₂ γ))
    have haxis : ∀ w (i : Fin 3), fderiv ℝ (h w) (t₀, 0) (0, ((onAxis i ξ, 0) : E)) =
        w.2.2.2 (su2Mat (if 0 = i then A 0 w.1 else 0) (if 1 = i then A 1 w.1 else 0)
          (if 2 = i then A 2 w.1 else 0) w.2.1 w.2.2.1) := by
      intro w i
      refine hline w _ _ ?_
      have h1 := hasDerivAt_nearTrivial x₁ (onAxis i ξ) (j₁ w.1) w.2.1 w.2.2.1
      have h2 : ∀ j : Fin 3, Multiplicative.toAdd (valueHom x₁ (fun k => onAxis i ξ (k, j))
          (j₁ w.1)) = if j = i then A j w.1 else 0 := by
        intro j
        split_ifs with hji
        · simp only [onAxis, hji, if_true, A]
        · simp only [onAxis, hji, if_false, valueHom_zero, toAdd_one]
      rw [h2, h2, h2] at h1
      have h3 : (fun s : ℝ => h w (t₀, s • ((onAxis i ξ, 0) : E))) = fun s =>
          w.2.2.2 ((nearTrivial x₁ (s • onAxis i ξ) (j₁ w.1)).1 w.2.1 w.2.2.1 -
            (1 : Matrix (Fin 2) (Fin 2) ℂ) w.2.1 w.2.2.1) := by
        funext s
        have hs : f t₀ (nearTrivial x₁ (s • onAxis i ξ)) =
            (nearTrivial x₁ (s • onAxis i ξ)).comp j₁ :=
          hred _ _ (not_isIrreducible_nearTrivial x₁ i fun k j hji => by simp [onAxis, hji])
        simp only [h, a, b, Prod.smul_mk, smul_zero, nearTrivial_zero, hs, MonoidHom.comp_apply,
          MonoidHom.one_apply, OneMemClass.coe_one]
      rw [h3]
      exact (w.2.2.2.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1.sub_const _))
    have hsnd : ∀ w, fderiv ℝ (h w) (t₀, 0) (0, ((0, η) : E)) =
        -w.2.2.2 (su2Mat (B 0 w.1) (B 1 w.1) (B 2 w.1) w.2.1 w.2.2.1) := by
      intro w
      refine hline w _ _ ?_
      have h1 := hasDerivAt_nearTrivial x₂ η (j₂ w.1) w.2.1 w.2.2.1
      have h3 : (fun s : ℝ => h w (t₀, s • ((0, η) : E))) = fun s =>
          w.2.2.2 ((1 : Matrix (Fin 2) (Fin 2) ℂ) w.2.1 w.2.2.1 -
            (nearTrivial x₂ (s • η) (j₂ w.1)).1 w.2.1 w.2.2.1) := by
        funext s
        simp only [h, a, b, Prod.smul_mk, smul_zero, nearTrivial_zero, hone,
          MonoidHom.one_apply, OneMemClass.coe_one]
      rw [h3, ← map_neg]
      exact (w.2.2.2.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1.const_sub _))
    have hsum : ((0 : ℝ), ((ξ, η) : E)) = (0, ((onAxis 0 ξ, 0) : E)) + (0, ((onAxis 1 ξ, 0) : E)) +
        (0, ((onAxis 2 ξ, 0) : E)) + (0, ((0, η) : E)) := by
      simp only [Prod.mk_add_mk, add_zero, zero_add, onAxis_add]
    have hAB : ∀ γ i, A i γ = B i γ := by
      intro γ
      have hmat : su2Mat (A 0 γ) (A 1 γ) (A 2 γ) = su2Mat (B 0 γ) (B 1 γ) (B 2 γ) := by
        ext p q
        have hφ : ∀ φ : ℂ →L[ℝ] ℝ, φ (su2Mat (A 0 γ) (A 1 γ) (A 2 γ) p q) =
            φ (su2Mat (B 0 γ) (B 1 γ) (B 2 γ) p q) := by
          intro φ
          have h1 := hv (γ, p, q, φ)
          rw [hsum, map_add, map_add, map_add, haxis, haxis, haxis, hsnd, ← map_add, ← map_add,
            ← sub_eq_add_neg, sub_eq_zero, ← Matrix.add_apply, ← Matrix.add_apply, su2Mat_add,
            su2Mat_add] at h1
          simpa using h1
        exact Complex.ext (hφ Complex.reCLM) (hφ Complex.imCLM)
      have h1 := congrArg su2Coord hmat
      rw [su2Coord_su2Mat, su2Coord_su2Mat] at h1
      intro i
      have h2 := congrFun h1 i
      fin_cases i <;> simpa using h2
    have hvw : ∀ i, valueHom x₁ (fun k => ξ (k, i)) = 1 ∧ valueHom x₂ (fun k => η (k, i)) = 1 :=
      fun i => hj _ _ (MonoidHom.ext fun γ => hAB γ i)
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · have h1 := DFunLike.congr_fun (hvw k.2).1 (x₁ k.1)
      rw [valueHom_basis] at h1
      exact h1
    · have h1 := DFunLike.congr_fun (hvw k.2).2 (x₂ k.1)
      rw [valueHom_basis] at h1
      exact h1

end ComparisonTheorems.Walker

end
