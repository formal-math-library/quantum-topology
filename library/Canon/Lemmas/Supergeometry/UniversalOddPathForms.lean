/-
The forms of the functions on the base of a universal family of odd lines.
-/
import Canon.Supergeometry.PiTangent
import Canon.Lemmas.Supergeometry.OddPathGlobal
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold.SuperPoint.Pullback
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# The forms of functions on a universal base

Only the axioms of `Supermanifold.UniversalOddPath` are used. Near each point of `X` a function on
the base is a finite sum of monomials, so the parity is that of the degree and the identification
with forms is natural in `X`.

## Main results

* `Supermanifold.UniversalOddPath.forms_monomial`: a monomial is the form `f dg₁ ∧ ⋯ ∧ dgₖ`.
* `Supermanifold.UniversalOddPath.exists_eq_sum_monomial`: the local representation by monomials.
* `Supermanifold.UniversalOddPath.forms_parity`: the parity is that of the degree.
* `Supermanifold.UniversalOddPath.forms_onGlobal`: naturality in the manifold.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Supermanifold.UniversalOddPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  (U : UniversalOddPath I X) {k : ℕ}

/-- A function is determined by its forms. -/
theorem ext_forms {a b : U.base.functions ⊤} (h : ∀ q, (U.forms a).1 q = (U.forms b).1 q) :
    a = b :=
  U.forms.injective (Subtype.ext (funext h))

/-- The unit has no differentials: its forms are the constant one in degree zero. -/
theorem forms_one_eq :
    (U.forms 1).1 = Pi.single 0 (Manifold.diffWedge I (Fin.elim0 : Fin 0 → C^∞⟮I, X; ℝ⟯)) := by
  funext q
  cases q with
  | zero => rw [Pi.single_eq_same, U.forms_one.1]; rfl
  | succ q => rw [Pi.single_eq_of_ne (Nat.succ_ne_zero q), U.forms_one.2]

/-- The differential of a function wedged with `dg₁ ∧ ⋯ ∧ dgₖ`. -/
theorem differential_wedge_diffWedge (f : C^∞⟮I, X; ℝ⟯) (g : Fin k → C^∞⟮I, X; ℝ⟯) :
    Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (Manifold.differential I f)
      (Manifold.diffWedge I g) = Manifold.diffWedge I (Fin.cons f g) := by
  have h := Manifold.extDeriv_fun_smul f.contMDiff (Manifold.isSmoothForm_diffWedge (I := I) g)
  rw [Manifold.extDeriv_smul_diffWedge, Manifold.extDeriv_diffWedge] at h
  rw [h]
  funext x
  simp

/-- A product of differential parts has the form `dg₁ ∧ ⋯ ∧ dgₖ`. -/
theorem forms_prod_coeff : ∀ {k : ℕ} (g : Fin k → C^∞⟮I, X; ℝ⟯),
    (U.forms (List.ofFn fun i => (U.eval.onGlobal (g i)).coeff).prod).1 =
      Pi.single k (Manifold.diffWedge I g)
  | 0, g => by
    rw [List.ofFn_zero, List.prod_nil, U.forms_one_eq, Subsingleton.elim g Fin.elim0]
  | k + 1, g => by
    have ih := forms_prod_coeff fun i => g i.succ
    rw [List.ofFn_succ, List.prod_cons]
    funext q
    cases q with
    | zero => rw [(U.forms_coeff_mul _ _).1, Pi.single_eq_of_ne (Nat.succ_ne_zero k).symm]
    | succ q =>
      rw [(U.forms_coeff_mul _ _).2, ih]
      by_cases hq : q = k
      · subst hq
        rw [Pi.single_eq_same, Pi.single_eq_same]
        refine (differential_wedge_diffWedge (g 0) fun i => g i.succ).trans ?_
        exact congrArg _ (Fin.cons_self_tail g)
      · rw [Pi.single_eq_of_ne hq, Pi.single_eq_of_ne (by simpa using hq)]
        have h0 := Manifold.wedgeOne_smul_right (I := I) (ContinuousLinearMap.mul ℝ ℝ)
          (Manifold.extDeriv I (zeroForm (g 0))) (0 : ℝ)
          (0 : (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)
        rwa [zero_smul, zero_smul] at h0

/-- A monomial is the form `f dg₁ ∧ ⋯ ∧ dgₖ`. -/
theorem forms_monomial (f : C^∞⟮I, X; ℝ⟯) (g : Fin k → C^∞⟮I, X; ℝ⟯) :
    (U.forms (U.eval.monomial f g)).1 =
      Pi.single k (fun x => f x • Manifold.diffWedge I g x) := by
  funext q x
  rw [OddPath.monomial, U.forms_const_mul, U.forms_prod_coeff]
  by_cases hq : q = k
  · subst hq
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hq, Pi.single_eq_of_ne hq]
    exact smul_zero _

omit [IsManifold I ∞ X] in
/-- A form of a degree above the dimension is zero. -/
theorem form_eq_zero_of_finrank_lt [FiniteDimensional ℝ E] {q : ℕ}
    (hq : Module.finrank ℝ E < q) (η : (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) : η = 0 := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (η x).toAlternatingMap.map_linearDependent v fun hv => ?_
  have h := LinearIndependent.fintype_card_le_finrank (R := ℝ) (M := E) hv
  rw [Fintype.card_fin] at h
  exact absurd h (not_le.2 hq)

/-- The monomials representing a function near a point: one degree after another. -/
structure Representation (a : U.base.functions ⊤) (χ : C^∞⟮I, X; ℝ⟯) where
  /-- The degrees in use are below this bound. -/
  bound : ℕ
  /-- The number of monomials of a degree. -/
  size : ℕ → ℕ
  /-- The functions. -/
  factor : ∀ q, Fin (size q) → C^∞⟮I, X; ℝ⟯
  /-- The functions under the differentials. -/
  args : ∀ q, Fin (size q) → Fin q → C^∞⟮I, X; ℝ⟯
  size_eq_zero : ∀ q, (U.forms a).1 q = 0 → size q = 0
  eq_sum : (U.eval.onGlobal χ).const * a =
    ∑ q ∈ Finset.range bound, ∑ s, U.eval.monomial (factor q s) (args q s)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X]

/-- **Near each point a function is a sum of monomials**, with only the degrees of its forms. -/
theorem exists_eq_sum_monomial (a : U.base.functions ⊤) (x : X) :
    ∃ χ : C^∞⟮I, X; ℝ⟯, ⇑χ =ᶠ[𝓝 x] 1 ∧ Nonempty (U.Representation a χ) := by
  classical
  have hloc : ∀ q, ∃ (N : ℕ) (f : Fin N → C^∞⟮I, X; ℝ⟯) (g : Fin N → Fin q → C^∞⟮I, X; ℝ⟯),
      ((U.forms a).1 q = 0 → N = 0) ∧ ∀ᶠ y in 𝓝 x, (U.forms a).1 q y =
        ∑ s, f s y • Manifold.diffWedge I (g s) y := by
    intro q
    by_cases h0 : (U.forms a).1 q = 0
    · exact ⟨0, Fin.elim0, Fin.elim0, fun _ => rfl, Filter.Eventually.of_forall fun y => by
        rw [h0]; exact Finset.sum_empty.symm⟩
    · obtain ⟨f, g, hfg⟩ := Manifold.SuperPoint.exists_eventually_eq_sum_monomial I x
        ((U.forms a).2 q)
      let e := (Fintype.equivFin (Fin q → Fin (Module.finrank ℝ E))).symm
      refine ⟨_, f ∘ e, g ∘ e, fun h => absurd h h0, hfg.mono fun y hy => ?_⟩
      refine ContinuousAlternatingMap.ext fun v => (hy v).trans ?_
      rw [ContinuousAlternatingMap.sum_apply]
      exact (e.sum_comp fun s => f s y * Manifold.diffWedge I (g s) y v).symm
  choose N f g hN hev using hloc
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1
    ((Finset.range (Module.finrank ℝ E + 1)).eventually_all.2 fun q _ => hev q)
  obtain ⟨φ, -, hφ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (hWo.mem_nhds hxW)
  let χ : C^∞⟮I, X; ℝ⟯ := ⟨φ, φ.contMDiff⟩
  refine ⟨χ, φ.eventuallyEq_one, ⟨⟨Module.finrank ℝ E + 1, N, fun q s => χ * f q s, g, hN, ?_⟩⟩⟩
  refine U.ext_forms fun q => ?_
  simp only [map_sum, Submodule.coe_sum, Finset.sum_apply, U.forms_monomial]
  funext y
  rw [U.forms_const_mul]
  by_cases hq : q ∈ Finset.range (Module.finrank ℝ E + 1)
  · rw [Finset.sum_eq_single q (fun b _ hb => Finset.sum_eq_zero fun s _ =>
      Pi.single_eq_of_ne (Ne.symm hb) _) (fun h => absurd hq h), Finset.sum_apply]
    simp only [Pi.single_eq_same]
    by_cases hy : y ∈ W
    · rw [hW y hy q hq, Finset.smul_sum]
      exact Finset.sum_congr rfl fun s _ => smul_smul _ _ _
    · have hχ : χ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hφ h)
      refine (by rw [hχ, zero_smul] : χ y • (U.forms a).1 q y = 0).trans
        (Finset.sum_eq_zero fun s _ => ?_).symm
      show (χ y * f q s y) • _ = _
      rw [hχ, zero_mul, zero_smul]
  · have hlt : Module.finrank ℝ E < q := by rw [Finset.mem_range] at hq; omega
    rw [form_eq_zero_of_finrank_lt hlt ((U.forms a).1 q), Finset.sum_eq_zero fun b hb =>
      Finset.sum_eq_zero fun s _ => Pi.single_eq_of_ne (fun h : q = b => hq (h ▸ hb)) _]
    exact smul_zero _

/-- **The parity is that of the degree.** -/
theorem forms_parity (a : U.base.functions ⊤) (q : ℕ) :
    (U.forms ((U.base.functions ⊤).parity a)).1 q = ((-1 : ℝ) ^ q) • (U.forms a).1 q := by
  funext y
  obtain ⟨χ, hχ, ⟨R⟩⟩ := U.exists_eq_sum_monomial a y
  have h := congrArg (fun b => (U.forms ((U.base.functions ⊤).parity b)).1 q) R.eq_sum
  have h' := congrArg (fun b => ((-1 : ℝ) ^ q) • (U.forms b).1 q) R.eq_sum
  simp only [map_mul, map_sum, map_smul, (U.eval.parity_onGlobal χ).1, U.eval.parity_monomial,
    Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum] at h h'
  have hs : ∀ p s, ((-1 : ℝ) ^ p) • (U.forms (U.eval.monomial (R.factor p s) (R.args p s))).1 q =
      ((-1 : ℝ) ^ q) • (U.forms (U.eval.monomial (R.factor p s) (R.args p s))).1 q := by
    intro p s
    by_cases hp : q = p
    · rw [hp]
    · rw [U.forms_monomial, Pi.single_eq_of_ne hp, smul_zero, smul_zero]
  simp only [hs] at h
  have key := congrFun (h.trans h'.symm) y
  simp only [Pi.smul_apply] at key
  rw [U.forms_const_mul, U.forms_const_mul, hχ.eq_of_nhds, Pi.one_apply, one_smul, one_smul]
    at key
  exact key

/-- A function whose forms vanish outside a parity has that parity. -/
theorem parity_eq_smul {n : ℤ} {a : U.base.functions ⊤}
    (h : ∀ q : ℕ, ¬Even ((q : ℤ) - n) → (U.forms a).1 q = 0) :
    (U.base.functions ⊤).parity a = ((-1 : ℝ) ^ n) • a := by
  refine U.ext_forms fun q => ?_
  rw [U.forms_parity, map_smul, Submodule.coe_smul, Pi.smul_apply]
  by_cases hq : Even ((q : ℤ) - n)
  · congr 1
    obtain ⟨m, hm⟩ := hq
    rw [← zpow_natCast, show (q : ℤ) = n + 2 * m by omega, zpow_add₀ (by norm_num), zpow_mul]
    norm_num
  · rw [h q hq, smul_zero, smul_zero]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y]

/-- **Naturality**: the morphism of bases classifying the composite of the universal family over
`Y` with a map `g` pulls forms back along `g`. -/
theorem forms_onGlobal (V : UniversalOddPath J Y) (g : C^∞⟮J, Y; I, X⟯)
    (φ : Supermanifold.Hom V.base U.base) (hφ : U.eval.comp φ = V.eval.push g)
    (a : U.base.functions ⊤) :
    (V.forms (φ.onGlobal a)).1 = pullbackForms g (U.forms a).1 := by
  funext q y
  obtain ⟨χ, hχ, ⟨R⟩⟩ := U.exists_eq_sum_monomial a (g y)
  have hV := congrArg (fun b => (V.forms (φ.onGlobal.toAlgHom b)).1 q y) R.eq_sum
  have hU := congrArg (fun b => (U.forms b).1 q (g y)) R.eq_sum
  have hc : φ.onGlobal.toAlgHom (U.eval.onGlobal χ).const =
      (V.eval.onGlobal (χ.comp g)).const := by
    rw [← (U.eval.comp_onGlobal φ χ).1, hφ]
    rfl
  simp only [map_mul, map_sum, Submodule.coe_sum, Finset.sum_apply, hc,
    U.eval.onGlobal_monomial φ, hφ,
    OddPath.monomial_push] at hV hU
  simp only [U.forms_const_mul, V.forms_const_mul, U.forms_monomial,
    V.forms_monomial, hχ.eq_of_nhds, Pi.one_apply, one_smul, ContMDiffMap.comp_apply] at hV hU
  refine hV.trans ?_
  refine ContinuousAlternatingMap.ext fun v => ?_
  show _ = (U.forms a).1 q (g y) fun i => mfderiv J I g y (v i)
  rw [hU]
  simp only [ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases hp : q = p
  · subst hp
    simp only [Pi.single_eq_same, ContinuousAlternatingMap.smul_apply]
    exact congrArg _ (Manifold.SuperPoint.diffWedge_compSmoothHom g (R.args q s) y v)
  · rw [Pi.single_eq_of_ne hp, Pi.single_eq_of_ne hp]
    rfl

end Supermanifold.UniversalOddPath
