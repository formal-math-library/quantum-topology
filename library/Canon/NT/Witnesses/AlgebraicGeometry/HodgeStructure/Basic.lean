import Canon.AlgebraicGeometry.HodgeStructure.Basic
import Canon.AlgebraicGeometry.HodgeStructure.Basic.Sanity
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold

noncomputable section

open CategoryTheory TensorProduct TopologicalSpace HodgeStructure HodgeStructure.BasicSanity
open scoped Manifold

namespace NT.Witnesses.AlgebraicGeometry.HodgeStructure.Basic

/-- Between structures pure of the same type `(k, k)` every linear map is a Hodge morphism. -/
def pureHom {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] (k : ℤ)
    (f : V →ₗ[ℚ] W) : Hom (pureOfType ℚ V k) (pureOfType ℚ W k) where
  toLinearMap := f
  map_component pq x hx := by
    by_cases h : pq = (k, k)
    · rw [pureOfType_component, if_pos h]; exact Submodule.mem_top
    · rw [pureOfType_component, if_neg h, Submodule.mem_bot] at hx
      rw [hx, map_zero]; exact zero_mem _

/-- The diagonal `v ↦ (v, v)` of `ℚ(-1)` (pure of type `(1, 1)`) into `ℚ(-1)²`, a morphism of
Hodge structures. -/
def diagonalHom : Hom (pureOfType ℚ ℚ 1) (pureOfType ℚ (Fin 2 → ℚ) 1) :=
  pureHom 1 (LinearMap.pi fun _ => LinearMap.id)

/-- The diagonal Hodge morphism is injective, in particular nonzero. -/
theorem diagonalHom_injective : Function.Injective diagonalHom.toLinearMap :=
  fun _ _ hab => congrFun hab 0

/-- `ℂ`, as a topological space, charted by itself. -/
instance chartedSpaceComplex : ChartedSpace ℂ (TopCat.of ℂ) :=
  inferInstanceAs (ChartedSpace ℂ ℂ)

/-- `ℂ` is a complex manifold. -/
instance isManifoldComplex : IsManifold 𝓘(ℂ, ℂ) ⊤ (TopCat.of ℂ) :=
  inferInstanceAs (IsManifold 𝓘(ℂ, ℂ) ⊤ ℂ)

/-- The constant variation `ℤ(0)` on the complex manifold `ℂ`: the constant sheaf `ℤ`, every
stalk of type `(0, 0)`, weight `0`. -/
def constantVariation : VariationOfIntegralHodgeStructure 𝓘(ℂ, ℂ) (TopCat.of ℂ) :=
  (exists_constant_variation (I := 𝓘(ℂ, ℂ)) (S := TopCat.of ℂ) (ModuleCat.of ℤ ℤ) 0).choose

/-- The stalks of the constant variation are `ℤ`. -/
theorem constantVariation_stalk (s : TopCat.of ℂ) :
    Nonempty (constantVariation.sheaf.presheaf.stalk s ≅ ModuleCat.of ℤ ℤ) :=
  (exists_constant_variation (I := 𝓘(ℂ, ℂ)) (S := TopCat.of ℂ) (ModuleCat.of ℤ ℤ) 0
    ).choose_spec.2.2 s

/-- Two lines `ℂ(1, τ)`, `ℂ(1, σ)` with `τ ≠ σ` are complementary in `ℂ²`. -/
theorem isCompl_lines_of_ne {τ σ : ℂ} (hd : τ - σ ≠ 0) :
    IsCompl (ℂ ∙ ![(1 : ℂ), τ]) (ℂ ∙ ![1, σ]) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x h1 h2
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h2
    have h0 := congrFun hb 0
    have h1' := congrFun hb 1
    simp at h0 h1'
    subst h0
    have : b * (τ - σ) = 0 := by rw [mul_sub, h1', sub_self]
    rcases mul_eq_zero.1 this with ha | ha
    · rw [ha, zero_smul]
    · exact absurd ha hd
  · rw [codisjoint_iff, eq_top_iff]
    intro y _
    rw [Submodule.mem_sup]
    refine ⟨((y 1 - y 0 * σ) / (τ - σ)) • ![1, τ],
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      ((y 0 * τ - y 1) / (τ - σ)) • ![1, σ],
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    funext i
    fin_cases i
    · simp; field_simp; ring
    · simp; field_simp; ring

/-- `V^{1,0} = ℂ(1, i)`. -/
def holLine : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) := (ℂ ∙ ![1, Complex.I]).comap eC.toLinearMap

/-- `V^{0,1} = ℂ(1, -i)`. -/
def antiLine : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) := (ℂ ∙ ![1, -Complex.I]).comap eC.toLinearMap

/-- `ℂ(1, i)` and `ℂ(1, -i)` are complementary in `ℂ ⊗_ℚ ℚ²`. -/
theorem isCompl_holLine_antiLine : IsCompl holLine antiLine :=
  (OrderIso.isCompl_iff (Submodule.orderIsoMapComap eC).symm).1
    (isCompl_lines_of_ne (by rw [sub_neg_eq_add, ← two_mul]; simp))

/-- Membership in `ℂ(1, i)`. -/
theorem mem_holLine_iff (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    x ∈ holLine ↔ ∃ c : ℂ, c • ![1, Complex.I] = eC x := by
  change eC x ∈ ℂ ∙ _ ↔ _; exact Submodule.mem_span_singleton

/-- Membership in `ℂ(1, -i)`. -/
theorem mem_antiLine_iff (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    x ∈ antiLine ↔ ∃ c : ℂ, c • ![1, -Complex.I] = eC x := by
  change eC x ∈ ℂ ∙ _ ↔ _; exact Submodule.mem_span_singleton

/-- `ℂ(1, i) ≠ 0`. -/
theorem holLine_ne_bot : holLine ≠ ⊥ := by
  intro h
  have hm : eC.symm ![1, Complex.I] ∈ holLine :=
    (mem_holLine_iff _).2 ⟨1, by rw [LinearEquiv.apply_symm_apply, one_smul]⟩
  rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hm
  simpa using congrFun hm 0

/-- `ℂ(1, -i) ≠ 0`. -/
theorem antiLine_ne_bot : antiLine ≠ ⊥ := by
  intro h
  have hm : eC.symm ![1, -Complex.I] ∈ antiLine :=
    (mem_antiLine_iff _).2 ⟨1, by rw [LinearEquiv.apply_symm_apply, one_smul]⟩
  rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hm
  simpa using congrFun hm 0

/-- The components: `V^{1,0} = ℂ(1, i)`, `V^{0,1} = ℂ(1, -i)`, zero elsewhere. -/
def ellComponent (pq : ℤ × ℤ) : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) :=
  if pq = (1, 0) then holLine else if pq = (0, 1) then antiLine else ⊥

/-- The components other than `(1,0)` and `(0,1)` vanish. -/
theorem ellComponent_eq_bot {pq : ℤ × ℤ} (h1 : pq ≠ (1, 0)) (h2 : pq ≠ (0, 1)) :
    ellComponent pq = ⊥ := by
  rw [ellComponent, if_neg h1, if_neg h2]

/-- `V^{1,0} = ℂ(1, i)`. -/
theorem ellComponent_one_zero : ellComponent (1, 0) = holLine := by simp [ellComponent]

/-- `V^{0,1} = ℂ(1, -i)`. -/
theorem ellComponent_zero_one : ellComponent (0, 1) = antiLine := by simp [ellComponent]

/-- `ℂ ⊗_ℚ ℚ² = ℂ(1, i) ⊕ ℂ(1, -i)`. -/
theorem isInternal_ellComponent : DirectSum.IsInternal ellComponent := by
  rw [← DirectSum.isInternal_ne_bot_iff]
  have hi : ellComponent (1, 0) ≠ ⊥ := by rw [ellComponent_one_zero]; exact holLine_ne_bot
  have hj : ellComponent (0, 1) ≠ ⊥ := by rw [ellComponent_zero_one]; exact antiLine_ne_bot
  refine (DirectSum.isInternal_submodule_iff_isCompl _ (i := ⟨(1, 0), hi⟩) (j := ⟨(0, 1), hj⟩)
    (by simp) ?_).2 ?_
  · ext ⟨k, hk⟩
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq,
      true_iff]
    by_contra hne
    push Not at hne
    exact hk (ellComponent_eq_bot hne.1 hne.2)
  · rw [ellComponent_one_zero, ellComponent_zero_one]
    exact isCompl_holLine_antiLine

/-- Conjugation exchanges `ℂ(1, i)` and `ℂ(1, -i)`. -/
theorem conj_mem_antiLine {x} (hx : x ∈ holLine) :
    TensorProduct.complexConj ℚ (Fin 2 → ℚ) x ∈ antiLine := by
  obtain ⟨c, hc⟩ := (mem_holLine_iff x).1 hx
  refine (mem_antiLine_iff _).2 ⟨starRingEnd ℂ c, funext fun i => ?_⟩
  rw [eC_complexConj, ← hc]
  fin_cases i <;> simp

/-- Conjugation exchanges `ℂ(1, -i)` and `ℂ(1, i)`. -/
theorem conj_mem_holLine {x} (hx : x ∈ antiLine) :
    TensorProduct.complexConj ℚ (Fin 2 → ℚ) x ∈ holLine := by
  obtain ⟨c, hc⟩ := (mem_antiLine_iff x).1 hx
  refine (mem_holLine_iff _).2 ⟨starRingEnd ℂ c, funext fun i => ?_⟩
  rw [eC_complexConj, ← hc]
  fin_cases i <;> simp

/-- The Hodge structure of `H¹(ℂ/ℤ[i], ℚ) = ℚ²`: `V^{1,0} = ℂ(1, i)`, `V^{0,1} = ℂ(1, -i)`. -/
def ellHodge : HodgeStructure ℚ (Fin 2 → ℚ) where
  component := ellComponent
  isInternal := isInternal_ellComponent
  conj_mem p q x hx := by
    by_cases h1 : (p, q) = ((1 : ℤ), (0 : ℤ))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      rw [ellComponent_one_zero] at hx
      rw [ellComponent_zero_one]
      exact conj_mem_antiLine hx
    by_cases h2 : (p, q) = ((0 : ℤ), (1 : ℤ))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      rw [ellComponent_zero_one] at hx
      rw [ellComponent_one_zero]
      exact conj_mem_holLine hx
    rw [ellComponent_eq_bot h1 h2, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _

/-- Every vector lies in the weight-`1` part. -/
theorem top_le_ellWeightOne :
    (⊤ : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) ≤
      ⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = 1), ellHodge.component pq := by
  rw [← isCompl_holLine_antiLine.sup_eq_top]
  refine sup_le ?_ ?_
  · exact le_iSup₂_of_le (f := fun (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = 1) => ellHodge.component pq)
      (1, 0) (by norm_num) ellComponent_one_zero.ge
  · exact le_iSup₂_of_le (f := fun (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = 1) => ellHodge.component pq)
      (0, 1) (by norm_num) ellComponent_zero_one.ge

/-- The weight gradation: `ℚ²` in weight `1`, zero elsewhere. -/
theorem weightComponent_ellHodge (n : ℤ) :
    ellHodge.weightComponent n = if n = 1 then ⊤ else ⊥ := by
  split_ifs with hn
  · subst hn
    refine eq_top_iff.2 fun v _ => ?_
    simp only [HodgeStructure.weightComponent, Submodule.mem_comap,
      Submodule.restrictScalars_mem, TensorProduct.mk_apply]
    exact top_le_ellWeightOne Submodule.mem_top
  · refine eq_bot_iff.2 fun v hv => ?_
    have hbot : (⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = n), ellHodge.component pq) = ⊥ := by
      refine eq_bot_iff.2 (iSup₂_le fun pq hpq => ?_)
      have h1 : pq ≠ (1, 0) := by rintro rfl; exact hn (by simpa using hpq.symm)
      have h2 : pq ≠ (0, 1) := by rintro rfl; exact hn (by simpa using hpq.symm)
      exact (ellComponent_eq_bot h1 h2).le
    simp only [HodgeStructure.weightComponent, Submodule.mem_comap,
      Submodule.restrictScalars_mem, hbot, Submodule.mem_bot, TensorProduct.mk_apply] at hv
    rw [Submodule.mem_bot]
    funext i
    have := congrFun (eC_one_tmul v) i
    rw [hv, map_zero, Pi.zero_apply] at this
    rw [Pi.zero_apply]; exact_mod_cast this.symm

/-- The weight gradation of `ellHodge` is defined over `ℚ`. -/
theorem isInternal_weightComponent_ellHodge :
    DirectSum.IsInternal ellHodge.weightComponent := by
  rw [show ellHodge.weightComponent = fun j => if j = 1 then ⊤ else ⊥ from
      funext weightComponent_ellHodge,
    DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun i => ?_, eq_top_iff.2 (le_iSup_of_le 1 (by simp))⟩
  by_cases hi : i = 1
  · exact disjoint_bot_right.mono_right (iSup₂_le fun j hj => by simp [hi ▸ hj])
  · simp [hi]

/-- The Weil operator `C = h(i)` of `ellHodge` is the rotation `(a, b) ↦ (-b, a)`: it is `-i` on
`V^{1,0}` and `i` on `V^{0,1}`. -/
theorem eC_hodgeAction_I_ellHodge (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    eC ((ellHodge.hodgeAction (Units.mk0 Complex.I Complex.I_ne_zero) :
      Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) x) = ![-(eC x 1), eC x 0] := by
  have hx : x ∈ holLine ⊔ antiLine := by
    rw [isCompl_holLine_antiLine.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  have hy' : y ∈ ellHodge.component (1, 0) := by rwa [← ellComponent_one_zero] at hy
  have hz' : z ∈ ellHodge.component (0, 1) := by rwa [← ellComponent_zero_one] at hz
  obtain ⟨c, hc⟩ := (mem_holLine_iff y).1 hy
  obtain ⟨d, hd⟩ := (mem_antiLine_iff z).1 hz
  rw [map_add, hodgeAction_apply_of_mem _ _ hy', hodgeAction_apply_of_mem _ _ hz']
  simp only [map_add, map_smul, ← hc, ← hd, Units.val_mk0, Complex.conj_I]
  funext i
  fin_cases i
  · simp [zpow_neg, Complex.inv_I]; ring
  · simp [zpow_neg, Complex.inv_I]; ring_nf; simp [Complex.I_sq]

/-- The symplectic form `ψ(x, y) = x₀ y₁ - x₁ y₀` on `ℚ²`. -/
def sympForm : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => x 0 * y 1 - x 1 * y 0) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

/-- The complexified symplectic form in coordinates. -/
theorem sympForm_baseChange (x y : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    sympForm.baseChange ℂ x y = eC x 0 * eC y 1 - eC x 1 * eC y 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', Pi.add_apply]; ring
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy', Pi.add_apply]; ring
    | tmul b w =>
      rw [LinearMap.BilinForm.baseChange_tmul, eC_tmul, eC_tmul]
      simp [sympForm, Rat.smul_def]; ring

/-- Elements of the components of `ellHodge`. -/
theorem mem_ellComponent {pq : ℤ × ℤ} {x : ℂ ⊗[ℚ] (Fin 2 → ℚ)} (hx : x ∈ ellHodge.component pq) :
    (pq = (1, 0) ∧ ∃ c : ℂ, c • ![1, Complex.I] = eC x) ∨
      (pq = (0, 1) ∧ ∃ c : ℂ, c • ![1, -Complex.I] = eC x) ∨ x = 0 := by
  by_cases h1 : pq = (1, 0)
  · subst h1
    exact Or.inl ⟨rfl, (mem_holLine_iff x).1 (by rwa [← ellComponent_one_zero])⟩
  by_cases h2 : pq = (0, 1)
  · subst h2
    exact Or.inr (Or.inl ⟨rfl, (mem_antiLine_iff x).1 (by rwa [← ellComponent_zero_one])⟩)
  change x ∈ ellComponent pq at hx
  rw [ellComponent_eq_bot h1 h2, Submodule.mem_bot] at hx
  exact Or.inr (Or.inr hx)

/-- `ψ(x, y) = x₀ y₁ - x₁ y₀` polarizes `ellHodge` (in every weight). -/
theorem isPolarization_ellHodge (n : ℤ) : ellHodge.IsPolarization n sympForm := by
  dsimp only [HodgeStructure.IsPolarization]
  refine ⟨?_, ?_, ?_⟩
  · intro p q p' q' x y _ _ hx hy hne
    rw [sympForm_baseChange]
    rcases mem_ellComponent hx with ⟨h1, c, hc⟩ | ⟨h1, c, hc⟩ | rfl
    · rcases mem_ellComponent hy with ⟨h2, d, hd⟩ | ⟨h2, d, hd⟩ | rfl
      · rw [← hc, ← hd]; simp; ring
      · simp only [Prod.mk.injEq] at h1 h2; omega
      · simp
    · rcases mem_ellComponent hy with ⟨h2, d, hd⟩ | ⟨h2, d, hd⟩ | rfl
      · simp only [Prod.mk.injEq] at h1 h2; omega
      · rw [← hc, ← hd]; simp; ring
      · simp
    · simp
  · intro x _ y _
    rw [sympForm_baseChange, sympForm_baseChange, eC_hodgeAction_I_ellHodge,
      eC_hodgeAction_I_ellHodge]
    simp; ring
  · intro x _ hconj hx0
    rw [sympForm_baseChange, eC_hodgeAction_I_ellHodge]
    have hr : ∀ i, starRingEnd ℂ (eC x i) = eC x i := fun i => by
      rw [← eC_complexConj, hconj]
    obtain ⟨a, ha⟩ : ∃ a : ℝ, (a : ℂ) = eC x 0 := ⟨_, Complex.conj_eq_iff_re.1 (hr 0)⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, (b : ℂ) = eC x 1 := ⟨_, Complex.conj_eq_iff_re.1 (hr 1)⟩
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h
      push Not at h
      apply hx0
      apply eC.injective
      funext i
      fin_cases i
      · simp [← ha, h.1]
      · simp [← hb, h.2]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ← ha, ← hb]
    refine ⟨by simp [Complex.mul_im], ?_⟩
    have : ((a : ℂ) * a - b * -b).re = a * a + b * b := by simp [Complex.mul_re]
    rw [this]
    rcases hab with h | h
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg b]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg a]

/-- `H¹(ℂ/ℤ[i], ℚ)`, the rational Hodge structure `ℚ²` of type `{(1,0), (0,1)}` with
`V^{1,0} = ℂ(1, i)`. -/
abbrev ellRational : RationalHodgeStructure.{0} :=
  { carrier := Fin 2 → ℚ, hodge := ellHodge,
    isInternal_weight := isInternal_weightComponent_ellHodge }

/-- `H¹(ℂ/ℤ[i], ℚ)` as an object of `Hod(ℚ)`, polarized by the intersection form. -/
abbrev ellObj : PolarizableRationalHodgeStructure.{0} :=
  ⟨ellRational, fun n => ⟨sympForm, isPolarization_ellHodge n⟩⟩

/-- `H¹(ℂ/ℤ[i], ℚ)` has type `{(1, 0), (0, 1)}`. -/
theorem ellHodge_type_subset : ellHodge.type ⊆ {(1, 0), (0, 1)} := by
  intro pq hpq
  by_contra h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  exact hpq (ellComponent_eq_bot h.1 h.2)

/-- `⋀ ℚ²`. -/
abbrev Ext2 : Type := ExteriorAlgebra ℚ (Fin 2 → ℚ)

/-- `⊕_{pt} ⋀ ℚ²`, the cohomology of the one-component variety `ℂ/ℤ[i]`. -/
abbrev CohSum : Type := DirectSum Unit fun _ => Ext2

/-- `e₀ ∈ ℚ²`. -/
abbrev e0 : Fin 2 → ℚ := Pi.single 0 1

/-- `e₁ ∈ ℚ²`. -/
abbrev e1 : Fin 2 → ℚ := Pi.single 1 1

/-- `ι_ℂ : ℂ ⊗ ℚ² → ℂ ⊗ ⋀ ℚ²`. -/
abbrev ιC : ℂ ⊗[ℚ] (Fin 2 → ℚ) →ₗ[ℂ] ℂ ⊗[ℚ] Ext2 := (ExteriorAlgebra.ι ℚ).baseChange ℂ

/-- The images of `ι_ℂ` anticommute. -/
theorem ιC_anticomm (x y : ℂ ⊗[ℚ] (Fin 2 → ℚ)) : ιC x * ιC y + ιC y * ιC x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => rw [map_add, add_mul, mul_add, add_add_add_comm, hx, hx', add_zero]
  | tmul a m =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => rw [map_add, mul_add, add_mul, add_add_add_comm, hy, hy', add_zero]
    | tmul b n =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm b a,
        ← TensorProduct.tmul_add, ExteriorAlgebra.ι_add_mul_swap, TensorProduct.tmul_zero]

/-- The images of `ι_ℂ` square to zero. -/
theorem ιC_sq (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) : ιC x * ιC x = 0 := by
  have h := ιC_anticomm x x
  rw [← two_smul ℂ (ιC x * ιC x)] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- `ι e₁ ι e₀ = -ι e₀ ι e₁`. -/
theorem ι_e1_mul_ι_e0 :
    ExteriorAlgebra.ι ℚ e1 * ExteriorAlgebra.ι ℚ e0 =
      -(ExteriorAlgebra.ι ℚ e0 * ExteriorAlgebra.ι ℚ e1) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap e1 e0)

/-- `u = e₀ + i e₁`, spanning `V^{1,0}`. -/
def uVec : ℂ ⊗[ℚ] (Fin 2 → ℚ) := (1 : ℂ) ⊗ₜ e0 + Complex.I ⊗ₜ e1

/-- `ū = e₀ - i e₁`, spanning `V^{0,1}`. -/
def vVec : ℂ ⊗[ℚ] (Fin 2 → ℚ) := (1 : ℂ) ⊗ₜ e0 + (-Complex.I) ⊗ₜ e1

theorem eC_uVec : eC uVec = ![1, Complex.I] := by
  funext i; fin_cases i <;> simp [uVec]

theorem eC_vVec : eC vVec = ![1, -Complex.I] := by
  funext i; fin_cases i <;> simp [vVec]

/-- `z ⊗ w = z • (1 ⊗ w)`. -/
theorem tmul_eq_smul_one_tmul {W : Type*} [AddCommGroup W] [Module ℚ W] (z : ℂ) (w : W) :
    z ⊗ₜ[ℚ] w = z • ((1 : ℂ) ⊗ₜ[ℚ] w) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- `ι_ℂ(u) = 1 ⊗ ι e₀ + i (1 ⊗ ι e₁)`. -/
theorem ιC_uVec : ιC uVec = (1 : ℂ) ⊗ₜ ExteriorAlgebra.ι ℚ e0 +
    Complex.I • ((1 : ℂ) ⊗ₜ ExteriorAlgebra.ι ℚ e1) := by
  rw [uVec, map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
    tmul_eq_smul_one_tmul Complex.I]

/-- `ι_ℂ(ū) = 1 ⊗ ι e₀ - i (1 ⊗ ι e₁)`. -/
theorem ιC_vVec : ιC vVec = (1 : ℂ) ⊗ₜ ExteriorAlgebra.ι ℚ e0 +
    (-Complex.I) • ((1 : ℂ) ⊗ₜ ExteriorAlgebra.ι ℚ e1) := by
  rw [vVec, map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
    tmul_eq_smul_one_tmul (-Complex.I)]

/-- `ι_ℂ(u) ι_ℂ(ū) = -2i (1 ⊗ ι e₀ ι e₁)`. -/
theorem ιC_uVec_mul_vVec : ιC uVec * ιC vVec =
    (-2 * Complex.I) • ((1 : ℂ) ⊗ₜ (ExteriorAlgebra.ι ℚ e0 * ExteriorAlgebra.ι ℚ e1)) := by
  rw [ιC_uVec, ιC_vVec]
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, ExteriorAlgebra.ι_sq_zero,
    TensorProduct.tmul_zero, smul_zero, zero_add, add_zero, ι_e1_mul_ι_e0,
    TensorProduct.tmul_neg, smul_neg]
  module

/-- The left-multiplication matrix of `m ∈ ℚ²` on `⋀ ℚ²`, in the basis `1, e₀, e₁, e₀e₁`. -/
def extMat : (Fin 2 → ℚ) →ₗ[ℚ] Matrix (Fin 4) (Fin 4) ℚ where
  toFun m := !![0, 0, 0, 0; m 0, 0, 0, 0; m 1, 0, 0, 0; 0, -m 1, m 0, 0]
  map_add' x y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  map_smul' c x := by
    ext i j; fin_cases i <;> fin_cases j <;> simp

theorem extMat_sq (m : Fin 2 → ℚ) : extMat m * extMat m = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [extMat, Matrix.mul_apply, Fin.sum_univ_four]; ring

/-- The left regular representation of `⋀ ℚ²` on itself, as `4 × 4` matrices. -/
def extRep : Ext2 →ₐ[ℚ] Matrix (Fin 4) (Fin 4) ℚ := ExteriorAlgebra.lift ℚ ⟨extMat, extMat_sq⟩

/-- The coordinates of `w ∈ ⋀ ℚ²` in the basis `1, e₀, e₁, e₀e₁`: the first column of `extRep w`.
-/
def coord : Ext2 →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun w k := extRep w k 0
  map_add' x y := by ext k; simp
  map_smul' c x := by ext k; simp

theorem coord_one : coord 1 = ![1, 0, 0, 0] := by
  ext k; fin_cases k <;> simp [coord]

theorem coord_ι (m : Fin 2 → ℚ) : coord (ExteriorAlgebra.ι ℚ m) = ![0, m 0, m 1, 0] := by
  ext k; fin_cases k <;> simp [coord, extRep, ExteriorAlgebra.lift_ι_apply, extMat]

theorem coord_ι_mul_ι (m n : Fin 2 → ℚ) :
    coord (ExteriorAlgebra.ι ℚ m * ExteriorAlgebra.ι ℚ n) = ![0, 0, 0, m 0 * n 1 - m 1 * n 0] := by
  ext k; fin_cases k <;>
    simp [coord, extRep, ExteriorAlgebra.lift_ι_apply, extMat, Matrix.mul_apply, Fin.sum_univ_four]
  ring

/-- The class `1 ⊗ w ∈ ℂ ⊗ (⊕_{pt} ⋀ ℚ²)` of `w ∈ ⋀ ℚ²`. -/
abbrev yv (w : Ext2) : ℂ ⊗[ℚ] CohSum := (1 : ℂ) ⊗ₜ DirectSum.lof ℚ Unit (fun _ => Ext2) () w

/-- `L = (lof)_ℂ : ℂ ⊗ ⋀ ℚ² → ℂ ⊗ (⊕_{pt} ⋀ ℚ²)`. -/
abbrev lofC : ℂ ⊗[ℚ] Ext2 →ₗ[ℂ] ℂ ⊗[ℚ] CohSum :=
  (DirectSum.lof ℚ Unit (fun _ => Ext2) ()).baseChange ℂ

theorem lofC_one_tmul (w : Ext2) : lofC ((1 : ℂ) ⊗ₜ w) = yv w := LinearMap.baseChange_tmul _ _ _

/-- The complex coordinates `θ : ℂ ⊗ (⊕_{pt} ⋀ ℚ²) → ℂ⁴`. -/
def theta : ℂ ⊗[ℚ] CohSum →ₗ[ℂ] (Fin 4 → ℂ) :=
  (TensorProduct.piScalarRight ℚ ℂ ℂ (Fin 4)).toLinearMap ∘ₗ
    (coord ∘ₗ DirectSum.component ℚ Unit (fun _ => Ext2) ()).baseChange ℂ

theorem theta_yv (w : Ext2) : theta (yv w) = fun k => (coord w k : ℂ) := by
  ext k
  simp [theta, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
    DirectSum.component.lof_self, Rat.smul_def]

/-- The spanning classes: `1` in `(0,0)`, `u` in `(1,0)`, `ū` in `(0,1)`, `uū` in `(1,1)`. -/
def gA (pq : ℤ × ℤ) : ℂ ⊗[ℚ] Ext2 :=
  if pq = (0, 0) then 1 else if pq = (1, 0) then ιC uVec else if pq = (0, 1) then ιC vVec
  else if pq = (1, 1) then ιC uVec * ιC vVec else 0

theorem gA_zero : gA 0 = 1 := if_pos rfl
theorem gA_one_zero : gA (1, 0) = ιC uVec := by simp [gA]
theorem gA_zero_one : gA (0, 1) = ιC vVec := by simp [gA]
theorem gA_one_one : gA (1, 1) = ιC uVec * ιC vVec := by simp [gA]
theorem gA_of_ne {pq : ℤ × ℤ} (h0 : pq ≠ (0, 0)) (h1 : pq ≠ (1, 0)) (h2 : pq ≠ (0, 1))
    (h3 : pq ≠ (1, 1)) : gA pq = 0 := by
  simp [gA, h0, h1, h2, h3]

/-- `ℤ × ℤ` splits into the four types of `⋀ H¹` and the rest. -/
theorem cases_pq (pq : ℤ × ℤ) : pq = (0, 0) ∨ pq = (1, 0) ∨ pq = (0, 1) ∨ pq = (1, 1) ∨
    (pq ≠ (0, 0) ∧ pq ≠ (1, 0) ∧ pq ≠ (0, 1) ∧ pq ≠ (1, 1)) := by
  tauto

/-- `ι_ℂ(ū) ι_ℂ(u) = -ι_ℂ(u) ι_ℂ(ū)`. -/
theorem ιC_vVec_mul_uVec : ιC vVec * ιC uVec = -(ιC uVec * ιC vVec) :=
  eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact ιC_anticomm uVec vVec)

/-- Multiplying by `u` or `ū` moves the spanning classes along the types. -/
theorem gA_mul_mem {a : ℤ × ℤ} (ha : a = (1, 0) ∨ a = (0, 1)) (s : ℤ × ℤ) :
    gA a * gA s ∈ ℂ ∙ gA (a + s) := by
  rcases ha with rfl | rfl <;>
  rcases cases_pq s with rfl | rfl | rfl | rfl | ⟨h0, h1, h2, h3⟩
  · simp [gA]
  · rw [gA_one_zero, ιC_sq]; exact zero_mem _
  · rw [gA_one_zero, gA_zero_one, show ((1, 0) + (0, 1) : ℤ × ℤ) = (1, 1) by rfl, gA_one_one]
    exact Submodule.mem_span_singleton_self _
  · rw [gA_one_zero, gA_one_one, ← mul_assoc, ιC_sq, zero_mul]; exact zero_mem _
  · rw [gA_of_ne h0 h1 h2 h3, mul_zero]; exact zero_mem _
  · simp [gA]
  · rw [gA_one_zero, gA_zero_one, show ((0, 1) + (1, 0) : ℤ × ℤ) = (1, 1) by rfl, gA_one_one,
      ιC_vVec_mul_uVec]
    exact neg_mem (Submodule.mem_span_singleton_self _)
  · rw [gA_zero_one, ιC_sq]; exact zero_mem _
  · rw [gA_zero_one, gA_one_one, ← mul_assoc, ιC_vVec_mul_uVec, neg_mul, mul_assoc, ιC_sq,
      mul_zero, neg_zero]; exact zero_mem _
  · rw [gA_of_ne h0 h1 h2 h3, mul_zero]; exact zero_mem _

/-- A product of classes of types `(pⱼ, qⱼ)` in `⋀ H¹(ℂ)` lies on the line of type `Σ (pⱼ, qⱼ)`. -/
theorem prod_mem_span (l : List ((ℤ × ℤ) × (ℂ ⊗[ℚ] (Fin 2 → ℚ))))
    (hl : ∀ a ∈ l, a.2 ∈ ellHodge.component a.1) :
    (l.map fun a => ιC a.2).prod ∈ ℂ ∙ gA (l.map Prod.fst).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil, gA_zero]
    exact Submodule.mem_span_singleton_self _
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    obtain ⟨d, hd⟩ :=
      Submodule.mem_span_singleton.1 (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
    rcases mem_ellComponent (hl a List.mem_cons_self) with ⟨h1, c, hc⟩ | ⟨h1, c, hc⟩ | h0
    · have ha : a.2 = c • uVec := eC.injective (by rw [← hc, map_smul, eC_uVec])
      rw [ha, map_smul, ← hd, smul_mul_smul_comm]
      refine Submodule.smul_mem _ _ ?_
      rw [← gA_one_zero, ← h1]
      exact gA_mul_mem (Or.inl h1) _
    · have ha : a.2 = c • vVec := eC.injective (by rw [← hc, map_smul, eC_vVec])
      rw [ha, map_smul, ← hd, smul_mul_smul_comm]
      refine Submodule.smul_mem _ _ ?_
      rw [← gA_zero_one, ← h1]
      exact gA_mul_mem (Or.inr h1) _
    · rw [h0, map_zero, zero_mul]; exact zero_mem _

theorem gA_zero_zero : gA (0, 0) = 1 := if_pos rfl

/-- Lines spanned by a family `G` with a dual family `π` form an internal direct sum once they
span. -/
theorem isInternal_span_of_dual {κ N : Type*} [DecidableEq κ] [AddCommGroup N] [Module ℂ N]
    (G : κ → N) (π : κ → N →ₗ[ℂ] ℂ) (h0 : ∀ i j, i ≠ j → π i (G j) = 0)
    (h1 : ∀ i, G i = 0 ∨ π i (G i) = 1) (hspan : ⊤ ≤ ⨆ i, ℂ ∙ G i) :
    DirectSum.IsInternal fun i => ℂ ∙ G i := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun i => ?_, eq_top_iff.2 hspan⟩
  rw [Submodule.disjoint_def]
  intro x hx hx'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have hker : (⨆ (j) (_ : j ≠ i), ℂ ∙ G j) ≤ LinearMap.ker (π i) :=
    iSup₂_le fun j hj => (Submodule.span_singleton_le_iff_mem _ _).2 (h0 i j (Ne.symm hj))
  have hc := hker hx'
  rw [LinearMap.mem_ker, map_smul] at hc
  rcases h1 i with hG | hG
  · rw [hG, smul_zero]
  · rw [hG, smul_eq_mul, mul_one] at hc
    rw [hc, zero_smul]

theorem lofC_gA_zero_zero : lofC (gA (0, 0)) = yv 1 := by
  rw [gA_zero_zero, Algebra.TensorProduct.one_def, lofC_one_tmul]

theorem lofC_gA_one_zero : lofC (gA (1, 0)) =
    yv (ExteriorAlgebra.ι ℚ e0) + Complex.I • yv (ExteriorAlgebra.ι ℚ e1) := by
  rw [gA_one_zero, ιC_uVec, map_add, map_smul, lofC_one_tmul, lofC_one_tmul]

theorem lofC_gA_zero_one : lofC (gA (0, 1)) =
    yv (ExteriorAlgebra.ι ℚ e0) + (-Complex.I) • yv (ExteriorAlgebra.ι ℚ e1) := by
  rw [gA_zero_one, ιC_vVec, map_add, map_smul, lofC_one_tmul, lofC_one_tmul]

theorem lofC_gA_one_one : lofC (gA (1, 1)) =
    (-2 * Complex.I) • yv (ExteriorAlgebra.ι ℚ e0 * ExteriorAlgebra.ι ℚ e1) := by
  rw [gA_one_one, ιC_uVec_mul_vVec, map_smul, lofC_one_tmul]

theorem theta_gA_zero_zero : theta (lofC (gA (0, 0))) = ![1, 0, 0, 0] := by
  rw [lofC_gA_zero_zero, theta_yv, coord_one]
  ext k; fin_cases k <;> simp

theorem theta_gA_one_zero : theta (lofC (gA (1, 0))) = ![0, 1, Complex.I, 0] := by
  rw [lofC_gA_one_zero, map_add, map_smul, theta_yv, theta_yv, coord_ι, coord_ι]
  ext k; fin_cases k <;> simp

theorem theta_gA_zero_one : theta (lofC (gA (0, 1))) = ![0, 1, -Complex.I, 0] := by
  rw [lofC_gA_zero_one, map_add, map_smul, theta_yv, theta_yv, coord_ι, coord_ι]
  ext k; fin_cases k <;> simp

theorem theta_gA_one_one : theta (lofC (gA (1, 1))) = ![0, 0, 0, -2 * Complex.I] := by
  rw [lofC_gA_one_one, map_smul, theta_yv, coord_ι_mul_ι]
  ext k; fin_cases k <;> simp

/-- The coordinate functionals dual to the spanning classes. -/
def rho (pq : ℤ × ℤ) : (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
  if pq = (0, 0) then LinearMap.proj 0
  else if pq = (1, 0) then (1 / 2 : ℂ) • (LinearMap.proj 1 - Complex.I • LinearMap.proj 2)
  else if pq = (0, 1) then (1 / 2 : ℂ) • (LinearMap.proj 1 + Complex.I • LinearMap.proj 2)
  else if pq = (1, 1) then (Complex.I / 2) • LinearMap.proj 3 else 0

theorem rho_gA_ne (i j : ℤ × ℤ) (hij : i ≠ j) : rho i (theta (lofC (gA j))) = 0 := by
  rcases cases_pq j with rfl | rfl | rfl | rfl | ⟨j0, j1, j2, j3⟩
  · rw [theta_gA_zero_zero]
    rcases cases_pq i with rfl | rfl | rfl | rfl | ⟨i0, i1, i2, i3⟩ <;> simp_all [rho]
  · rw [theta_gA_one_zero]
    rcases cases_pq i with rfl | rfl | rfl | rfl | ⟨i0, i1, i2, i3⟩ <;> simp_all [rho]
  · rw [theta_gA_zero_one]
    rcases cases_pq i with rfl | rfl | rfl | rfl | ⟨i0, i1, i2, i3⟩ <;> simp_all [rho]
  · rw [theta_gA_one_one]
    rcases cases_pq i with rfl | rfl | rfl | rfl | ⟨i0, i1, i2, i3⟩ <;> simp_all [rho]
  · rw [gA_of_ne j0 j1 j2 j3, map_zero, map_zero, map_zero]

theorem rho_gA_self (i : ℤ × ℤ) : lofC (gA i) = 0 ∨ rho i (theta (lofC (gA i))) = 1 := by
  rcases cases_pq i with rfl | rfl | rfl | rfl | ⟨i0, i1, i2, i3⟩
  · right; rw [theta_gA_zero_zero]; simp [rho]
  · right; rw [theta_gA_one_zero]; simp [rho]; norm_num
  · right; rw [theta_gA_zero_one]; simp [rho]; norm_num
  · right; rw [theta_gA_one_one]; simp [rho]; ring_nf; rw [Complex.I_sq]; ring
  · left; rw [gA_of_ne i0 i1 i2 i3, map_zero]

/-- `1, ι e₀, ι e₁, ι e₀ ι e₁`. -/
abbrev extGens : Set Ext2 :=
  {1, ExteriorAlgebra.ι ℚ e0, ExteriorAlgebra.ι ℚ e1,
    ExteriorAlgebra.ι ℚ e0 * ExteriorAlgebra.ι ℚ e1}

/-- The span of `1, ι e₀, ι e₁, ι e₀ ι e₁` is stable under left multiplication by `ι e₀`, `ι e₁`. -/
theorem ι_mul_mem_span {k : Fin 2 → ℚ} (hk : k = e0 ∨ k = e1) {x : Ext2}
    (hx : x ∈ Submodule.span ℚ extGens) :
    ExteriorAlgebra.ι ℚ k * x ∈ Submodule.span ℚ extGens := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl
    · rw [mul_one]; exact Submodule.subset_span (by simp)
    · rw [mul_one]; exact Submodule.subset_span (by simp)
    · rw [ExteriorAlgebra.ι_sq_zero]; exact zero_mem _
    · rw [ι_e1_mul_ι_e0]; exact neg_mem (Submodule.subset_span (by simp))
    · exact Submodule.subset_span (by simp)
    · rw [ExteriorAlgebra.ι_sq_zero]; exact zero_mem _
    · rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]; exact zero_mem _
    · rw [← mul_assoc, ι_e1_mul_ι_e0, neg_mul, mul_assoc, ExteriorAlgebra.ι_sq_zero, mul_zero,
        neg_zero]
      exact zero_mem _
  | zero => rw [mul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy

/-- `⋀ ℚ²` is spanned by `1, ι e₀, ι e₁, ι e₀ ι e₁`. -/
theorem mem_span_extGens (w : Ext2) : w ∈ Submodule.span ℚ extGens := by
  induction w using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  | add x y hx hy => exact add_mem hx hy
  | ι_mul x m hx =>
    change ExteriorAlgebra.ι ℚ m * x ∈ _
    have hm : m = m 0 • e0 + m 1 • e1 := by
      ext i; fin_cases i <;> simp
    rw [hm, map_add, map_smul, map_smul, add_mul, smul_mul_assoc, smul_mul_assoc]
    exact add_mem (Submodule.smul_mem _ _ (ι_mul_mem_span (Or.inl rfl) hx))
      (Submodule.smul_mem _ _ (ι_mul_mem_span (Or.inr rfl) hx))

/-- The sum of the lines `ℂ · L(g_{pq})`. -/
abbrev cohLines : Submodule ℂ (ℂ ⊗[ℚ] CohSum) := ⨆ pq, ℂ ∙ lofC (gA pq)

theorem lofC_gA_mem (pq : ℤ × ℤ) : lofC (gA pq) ∈ cohLines :=
  Submodule.mem_iSup_of_mem pq (Submodule.mem_span_singleton_self _)

theorem yv_mem_cohLines (w : Ext2) : yv w ∈ cohLines := by
  let f : Ext2 →ₗ[ℚ] ℂ ⊗[ℚ] CohSum :=
    TensorProduct.mk ℚ ℂ CohSum 1 ∘ₗ DirectSum.lof ℚ Unit (fun _ => Ext2) ()
  have key : Submodule.span ℚ extGens ≤ (cohLines.restrictScalars ℚ).comap f := by
    rw [Submodule.span_le]
    rintro _ (rfl | rfl | rfl | rfl)
    · change yv 1 ∈ cohLines
      rw [← lofC_gA_zero_zero]; exact lofC_gA_mem _
    · change yv _ ∈ cohLines
      have h : (2 : ℂ) • yv (ExteriorAlgebra.ι ℚ e0) = lofC (gA (1, 0)) + lofC (gA (0, 1)) := by
        rw [lofC_gA_one_zero, lofC_gA_zero_one]; module
      rw [← Submodule.smul_mem_iff _ (two_ne_zero : (2 : ℂ) ≠ 0), h]
      exact add_mem (lofC_gA_mem _) (lofC_gA_mem _)
    · change yv _ ∈ cohLines
      have h : (2 * Complex.I) • yv (ExteriorAlgebra.ι ℚ e1) =
          lofC (gA (1, 0)) - lofC (gA (0, 1)) := by
        rw [lofC_gA_one_zero, lofC_gA_zero_one]; module
      rw [← Submodule.smul_mem_iff _ (by simp : (2 * Complex.I) ≠ 0), h]
      exact sub_mem (lofC_gA_mem _) (lofC_gA_mem _)
    · change yv _ ∈ cohLines
      rw [← Submodule.smul_mem_iff _ (by simp : (-2 * Complex.I) ≠ 0), ← lofC_gA_one_one]
      exact lofC_gA_mem _
  exact key (mem_span_extGens w)

theorem top_le_cohLines : (⊤ : Submodule ℂ (ℂ ⊗[ℚ] CohSum)) ≤ cohLines := by
  intro x hx
  clear hx
  induction x using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul z n =>
    rw [tmul_eq_smul_one_tmul]
    refine Submodule.smul_mem _ _ ?_
    induction n using DirectSum.induction_on with
    | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
    | of i w =>
      cases i
      rw [← DirectSum.lof_eq_of ℚ]
      exact yv_mem_cohLines w
    | add a b ha hb => rw [TensorProduct.tmul_add]; exact add_mem ha hb

/-- Conjugation on `ℂ ⊗ (⊕_{pt} ⋀ ℚ²)` is semilinear. -/
theorem complexConj_smul (c : ℂ) (x : ℂ ⊗[ℚ] CohSum) :
    TensorProduct.complexConj ℚ CohSum (c • x) =
      starRingEnd ℂ c • TensorProduct.complexConj ℚ CohSum x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul z n =>
    simp [TensorProduct.complexConj, TensorProduct.smul_tmul', AlgEquiv.restrictScalars_apply,
      Complex.conjAe_coe]

/-- Conjugation fixes the rational classes `1 ⊗ w`. -/
theorem complexConj_yv (w : Ext2) : TensorProduct.complexConj ℚ CohSum (yv w) = yv w := by
  simp [TensorProduct.complexConj, AlgEquiv.restrictScalars_apply, Complex.conjAe_coe]

/-- Conjugation carries the line of type `(p, q)` to the line of type `(q, p)`. -/
theorem complexConj_lofC_gA_mem (p q : ℤ) :
    TensorProduct.complexConj ℚ CohSum (lofC (gA (p, q))) ∈ ℂ ∙ lofC (gA (q, p)) := by
  rcases cases_pq (p, q) with h | h | h | h | ⟨h0, h1, h2, h3⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [lofC_gA_zero_zero, complexConj_yv]; exact Submodule.mem_span_singleton_self _
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [lofC_gA_one_zero, map_add, complexConj_smul, complexConj_yv, complexConj_yv,
      lofC_gA_zero_one, Complex.conj_I]
    exact Submodule.mem_span_singleton_self _
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [lofC_gA_zero_one, map_add, complexConj_smul, complexConj_yv, complexConj_yv,
      lofC_gA_one_zero, map_neg, Complex.conj_I, neg_neg]
    exact Submodule.mem_span_singleton_self _
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [lofC_gA_one_one, complexConj_smul, complexConj_yv]
    refine Submodule.mem_span_singleton.2 ⟨-1, ?_⟩
    simp [smul_smul, map_ofNat]
  · rw [gA_of_ne h0 h1 h2 h3, map_zero, map_zero]; exact zero_mem _

/-- The Hodge structure on `H*(ℂ/ℤ[i], ℚ) = ⋀ ℚ²`: `ℂ` in types `(0,0)`, `(1,0)`, `(0,1)`,
`(1,1)`, spanned by `1, u, ū, uū` (`u = e₀ + i e₁`). -/
def ellCohHodge : HodgeStructure ℚ CohSum where
  component pq := ℂ ∙ lofC (gA pq)
  isInternal := isInternal_span_of_dual _ (fun pq => rho pq ∘ₗ theta) rho_gA_ne rho_gA_self
    top_le_cohLines
  conj_mem p q x hx := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [complexConj_smul]
    exact Submodule.smul_mem _ _ (complexConj_lofC_gA_mem p q)

/-- `H*(E, ℚ) = ⋀ H¹(E, ℚ)` with its Hodge structure, for `E = ℂ/ℤ[i]` the elliptic curve with
complex multiplication by `ℤ[i]`: `H¹(E)` is `ℚ²` with `H^{1,0} = ℂ(1, i)`, polarized by the
intersection form, and `H*(E)^{p,q}` is spanned by the products of classes of `H¹(E)` of types
summing to `(p, q)`. Milne, *Introduction to Shimura Varieties*, §9, p. 90, with `V = E`. -/
def ellipticCohomology : AbelianVarietyCohomology.{0} Unit where
  cohomologyOne _ := ellObj
  type_subset _ := ellHodge_type_subset
  hodge := ellCohHodge
  component_eq pq := by
    refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) (Submodule.span_le.2 ?_)
    · rcases cases_pq pq with rfl | rfl | rfl | rfl | ⟨h0, h1, h2, h3⟩
      · exact Submodule.subset_span ⟨(), [], by simp, rfl, by simp [gA_zero_zero]⟩
      · refine Submodule.subset_span ⟨(), [((1, 0), uVec)], ?_, by simp, by simp [gA_one_zero]⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
        change uVec ∈ ellComponent (1, 0)
        rw [ellComponent_one_zero, mem_holLine_iff]
        exact ⟨1, by rw [eC_uVec, one_smul]⟩
      · refine Submodule.subset_span ⟨(), [((0, 1), vVec)], ?_, by simp, by simp [gA_zero_one]⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
        change vVec ∈ ellComponent (0, 1)
        rw [ellComponent_zero_one, mem_antiLine_iff]
        exact ⟨1, by rw [eC_vVec, one_smul]⟩
      · refine Submodule.subset_span ⟨(), [((1, 0), uVec), ((0, 1), vVec)], ?_, by simp,
          by simp [gA_one_one]⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨?_, ?_⟩
        · change uVec ∈ ellComponent (1, 0)
          rw [ellComponent_one_zero, mem_holLine_iff]
          exact ⟨1, by rw [eC_uVec, one_smul]⟩
        · change vVec ∈ ellComponent (0, 1)
          rw [ellComponent_zero_one, mem_antiLine_iff]
          exact ⟨1, by rw [eC_vVec, one_smul]⟩
      · change lofC (gA _) ∈ _
        rw [gA_of_ne h0 h1 h2 h3, map_zero]; exact zero_mem _
    · rintro x ⟨i, l, hl, hsum, rfl⟩
      cases i
      have hmem := prod_mem_span l hl
      rw [hsum] at hmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
      change lofC _ ∈ ℂ ∙ lofC (gA pq)
      rw [← hc, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- `ellipticCohomology` is not degenerate: the index `Unit` is the one connected component
`V = E`, and its `H¹(E, ℚ)` is `ℚ²`, of dimension `2 = 2g` for `g = 1`. -/
theorem finrank_ellipticCohomology_cohomologyOne :
    Module.finrank ℚ (ellipticCohomology.cohomologyOne ()).obj = 2 := by
  change Module.finrank ℚ (Fin 2 → ℚ) = 2
  simp

/-- `ellipticCohomology` is not degenerate: `H¹(E)^{1,0} = ℂ(1, i)` is nonzero. -/
theorem ellipticCohomology_cohomologyOne_component_one_zero_ne_bot :
    (ellipticCohomology.cohomologyOne ()).obj.hodge.component (1, 0) ≠ ⊥ := by
  change ellComponent (1, 0) ≠ ⊥
  rw [ellComponent_one_zero]
  exact holLine_ne_bot

end NT.Witnesses.AlgebraicGeometry.HodgeStructure.Basic
