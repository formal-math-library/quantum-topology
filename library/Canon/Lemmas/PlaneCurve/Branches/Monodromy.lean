/-
Local sheets of roots over a punctured disc make finitely many one-parameter families.
-/
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Monodromy of the sheets

Over the half plane of the logarithm of `x` the local sheets are global functions, which the
translation by `2πi` permutes.  A cycle of length `k` of this permutation gives a holomorphic
function `φ` of `t` on a disc, with `φ 0 = 0`, whose values are sheets over `x = t ^ k`; different
cycles give disjoint families, and these exhaust the sheets.

## Main results

* `PlaneCurve.exists_parametrisations`.
-/

open Metric Filter Topology Set
open scoped Real

namespace PlaneCurve

/-- A relation with finitely many continuous local sheets over a simply connected space has
global sheets, and a continuous selection is the sheet through any one of its values. -/
theorem exists_global_sheets {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {P : X → ℂ → Prop} {e : ℕ}
    (h : ∀ x₀ : X, ∃ V ∈ 𝓝 x₀, ∃ β : Fin e → X → ℂ, (∀ i, ContinuousOn (β i) V) ∧
      (∀ x ∈ V, Function.Injective (β · x)) ∧ ∀ x ∈ V, ∀ y, P x y ↔ ∃ i, β i x = y) :
    ∃ s : Fin e → X → ℂ, (∀ i, Continuous (s i)) ∧ (∀ x, Function.Injective (s · x)) ∧
      (∀ x y, P x y ↔ ∃ i, s i x = y) ∧
      ∀ q : X → ℂ, Continuous q → (∀ x, P x (q x)) → ∀ i x₀, q x₀ = s i x₀ → q = s i := by
  classical
  let p : {z : X × ℂ // P z.1 z.2} → X := fun z => z.1.1
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  have hcov : IsCoveringMap p := by
    intro x₀
    obtain ⟨V', hV', β, hβ, hinj, hiff⟩ := h x₀
    obtain ⟨V, hVV', hV, hxV⟩ := mem_nhds_iff.1 hV'
    refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Fin e)
      ⟨inferInstance, V, hxV, hV, hV.preimage hp, ?_⟩
    have hidx : ∀ z : p ⁻¹' V, ∃ i, β i z.1.1.1 = z.1.1.2 := fun z =>
      (hiff _ (hVV' z.2) _).1 z.1.2
    choose idx hidx using hidx
    have hclosed : ∀ i, IsClosed {z : p ⁻¹' V | β i z.1.1.1 = z.1.1.2} := fun i =>
      isClosed_eq ((hβ i).comp_continuous (by fun_prop) fun z => hVV' z.2) (by fun_prop)
    have hfib : ∀ i, idx ⁻¹' {i} = (⋃ j ∈ ({i}ᶜ : Set (Fin e)),
        {z : p ⁻¹' V | β j z.1.1.1 = z.1.1.2})ᶜ := fun i => by
      ext z
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq,
        not_exists]
      exact ⟨fun hz j hj hjz => hj (by rw [← hz]; exact hinj _ (hVV' z.2) (hjz.trans (hidx z).symm)),
        fun hz => by_contra fun hne => hz (idx z) hne (hidx z)⟩
    have hcont : Continuous idx := continuous_discrete_rng.2 fun i => by
      rw [hfib]
      exact ((Set.toFinite _).isClosed_biUnion fun j _ => hclosed j).isOpen_compl
    exact ⟨{ toFun := fun z => (⟨p z.1, z.2⟩, idx z)
             invFun := fun u => ⟨⟨(u.1.1, β u.2 u.1.1),
               (hiff _ (hVV' u.1.2) _).2 ⟨u.2, rfl⟩⟩, u.1.2⟩
             left_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext rfl (hidx z)))
             right_inv := fun u => Prod.ext rfl (hinj _ (hVV' u.1.2) (hidx _))
             continuous_toFun := ((hp.comp continuous_subtype_val).subtype_mk _).prodMk hcont
             continuous_invFun := by
               refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk
                 (continuous_subtype_val.comp continuous_fst) ?_) _) _
               refine continuous_prod_of_discrete_right.2 fun i => ?_
               exact (hβ i).comp_continuous continuous_subtype_val fun v => hVV' v.2 },
      fun _ => rfl⟩
  obtain ⟨b⟩ : Nonempty X := inferInstance
  obtain ⟨Vb, hVb, βb, -, hinjb, hiffb⟩ := h b
  have hb := mem_of_mem_nhds hVb
  have hlift : ∀ i, ∃ F : C(X, {z : X × ℂ // P z.1 z.2}), (F b).1.2 = βb i b ∧
      ∀ x, p (F x) = x := fun i => by
    obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id X) b
      ⟨(b, βb i b), (hiffb b hb _).2 ⟨i, rfl⟩⟩ rfl
    exact ⟨F, by rw [hF0], fun x => congrFun hF x⟩
  choose F hF0 hF using hlift
  have huniq : ∀ (G G' : X → {z : X × ℂ // P z.1 z.2}), Continuous G → Continuous G' →
      (∀ x, p (G x) = x) → (∀ x, p (G' x) = x) → ∀ x₀, G x₀ = G' x₀ → G = G' :=
    fun G G' hG hG' h h' x₀ h₀ =>
      hcov.eq_of_comp_eq hG hG' (funext fun x => (h x).trans (h' x).symm) x₀ h₀
  have hext : ∀ (G G' : X → {z : X × ℂ // P z.1 z.2}) (x : X), p (G x) = x → p (G' x) = x →
      (G x).1.2 = (G' x).1.2 → G x = G' x :=
    fun G G' x h h' h2 => Subtype.ext (Prod.ext (h.trans h'.symm) h2)
  have hinj : ∀ x, Function.Injective fun i => (F i x).1.2 := fun x i j hij => by
    refine hinjb b hb ((hF0 i).symm.trans (Eq.trans ?_ (hF0 j)))
    rw [huniq (F i) (F j) (F i).continuous (F j).continuous (hF i) (hF j) x
      (hext _ _ x (hF i x) (hF j x) hij)]
  have hmem : ∀ i x, P x (F i x).1.2 := fun i x => by
    have := (F i x).2
    rwa [show (F i x).1.1 = x from hF i x] at this
  refine ⟨fun i x => (F i x).1.2, fun i => by fun_prop, hinj,
    fun x y => ⟨fun hy => ?_, by rintro ⟨i, rfl⟩; exact hmem i x⟩,
    fun q hq hPq i x₀ h₀ => ?_⟩
  · obtain ⟨V, hV, β, -, -, hiff⟩ := h x
    have hx := mem_of_mem_nhds hV
    choose τ hτ using fun i => (hiff x hx _).1 (hmem i x)
    have hτinj : Function.Injective τ := fun i j hij => hinj x (by simp only; rw [← hτ i, hij, hτ j])
    obtain ⟨j, rfl⟩ := (hiff x hx y).1 hy
    obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.1 hτinj) j
    exact ⟨i, (hτ i).symm⟩
  · funext x
    exact congrArg (fun z : {z : X × ℂ // P z.1 z.2} => z.1.2)
      (congrFun (huniq (fun x => ⟨(x, q x), hPq x⟩) (F i) (by fun_prop) (F i).continuous
        (fun _ => rfl) (hF i) x₀
        (hext (fun x => ⟨(x, q x), hPq x⟩) (F i) x₀ rfl (hF i x₀) h₀)) x)

/-- Local holomorphic sheets over a punctured disc whose values tend to `0` are swept out by
finitely many disjoint holomorphic families over `x = t ^ k`. -/
theorem exists_parametrisations {g : ℂ → ℂ → ℂ} {ρ δ : ℝ} {e : ℕ} (hδ : 0 < δ)
    (hsheet : ∀ x₀ : ℂ, x₀ ≠ 0 → ‖x₀‖ < δ → ∃ V ∈ 𝓝 x₀, ∃ β : Fin e → ℂ → ℂ,
      (∀ i, DifferentiableOn ℂ (β i) V) ∧ (∀ x ∈ V, Function.Injective (β · x)) ∧
      ∀ x ∈ V, ∀ y, y ∈ ball (0 : ℂ) ρ ∧ g x y = 0 ↔ ∃ i, β i x = y)
    (hto0 : ∀ ρ' > 0, ∃ δ' > 0,
      ∀ x : ℂ, ‖x‖ < δ' → ∀ y ∈ ball (0 : ℂ) ρ, g x y = 0 → ‖y‖ < ρ') :
    ∃ (n : ℕ) (k : Fin n → ℕ) (φ : Fin n → ℂ → ℂ) (r : ℝ), 0 < r ∧ r ≤ δ ∧
      (1 ≤ e → 1 ≤ n) ∧ (∀ i, 1 ≤ k i) ∧ (∀ i, DifferentiableOn ℂ (φ i) (ball 0 r)) ∧
      (∀ i, φ i 0 = 0) ∧
      (∀ i, ∀ t ∈ ball (0 : ℂ) r, t ≠ 0 → ‖t ^ k i‖ < r ∧ φ i t ∈ ball (0 : ℂ) ρ ∧
        g (t ^ k i) (φ i t) = 0) ∧
      (∀ i j, ∀ s ∈ ball (0 : ℂ) r, ∀ t ∈ ball (0 : ℂ) r, s ≠ 0 → s ^ k i = t ^ k j →
        φ i s = φ j t → i = j ∧ s = t) ∧
      ∀ ρ' > 0, ∃ δ' > 0, ∀ x : ℂ, x ≠ 0 → ‖x‖ < δ' → ∀ y ∈ ball (0 : ℂ) ρ, g x y = 0 →
        ∃ i t, ‖t‖ < ρ' ∧ t ^ k i = x ∧ φ i t = y := by
  classical
  set H : Set ℂ := {ζ | ζ.re < Real.log δ} with hH_def
  have hH : IsOpen H := isOpen_lt Complex.continuous_re continuous_const
  have hexpH : ∀ ζ ∈ H, ‖Complex.exp ζ‖ < δ := fun ζ hζ => by
    rw [Complex.norm_exp, ← Real.exp_log hδ]
    exact Real.exp_lt_exp.2 hζ
  have : ContractibleSpace H := (convex_halfSpace_re_lt (Real.log δ)).contractibleSpace
    ⟨((Real.log δ - 1 : ℝ) : ℂ), by simp⟩
  have : LocallyPathConnectedSpace H := hH.locallyPathConnectedSpace
  obtain ⟨F, hFc, hFinj, hFiff, hFuniq⟩ := exists_global_sheets (X := H)
    (P := fun ζ y => y ∈ ball (0 : ℂ) ρ ∧ g (Complex.exp ζ) y = 0) (e := e) fun ζ₀ => by
      obtain ⟨V, hV, β, hβ, hinj, hiff⟩ := hsheet _ (Complex.exp_ne_zero ζ₀.1) (hexpH _ ζ₀.2)
      refine ⟨(fun ζ : H => Complex.exp ζ) ⁻¹' V,
        (Complex.continuous_exp.comp continuous_subtype_val).continuousAt.preimage_mem_nhds hV,
        fun i ζ => β i (Complex.exp ζ), fun i => (hβ i).continuousOn.comp (by fun_prop)
          (mapsTo_preimage _ _), fun ζ hζ => hinj _ hζ, fun ζ hζ y => hiff _ hζ y⟩
  set R : Fin e → ℂ → ℂ := fun i ζ => if h : ζ ∈ H then F i ⟨ζ, h⟩ else 0 with hR_def
  have hRF : ∀ i (ζ : H), R i ζ = F i ζ := fun i ζ => dif_pos ζ.2
  have hRc : ∀ i, ContinuousOn (R i) H := fun i => continuousOn_iff_continuous_domRestrict.2
    ((hFc i).congr fun ζ => (hRF i ζ).symm)
  have hRinj : ∀ ζ ∈ H, Function.Injective (R · ζ) := fun ζ hζ i j hij => by
    refine hFinj ⟨ζ, hζ⟩ ?_
    simpa only [R, dif_pos hζ] using hij
  have hRiff : ∀ ζ ∈ H, ∀ y, y ∈ ball (0 : ℂ) ρ ∧ g (Complex.exp ζ) y = 0 ↔ ∃ i, R i ζ = y :=
    fun ζ hζ y => by simpa only [R, dif_pos hζ] using hFiff ⟨ζ, hζ⟩ y
  have hRd : ∀ i, DifferentiableOn ℂ (R i) H := by
    intro i ζ₀ hζ₀
    obtain ⟨V, hV, β, hβ, hinj, hiff⟩ := hsheet _ (Complex.exp_ne_zero ζ₀) (hexpH _ hζ₀)
    have hV₀ := mem_of_mem_nhds hV
    obtain ⟨j, hj⟩ := (hiff _ hV₀ _).1 ((hRiff ζ₀ hζ₀ _).2 ⟨i, rfl⟩)
    have hpre : Complex.exp ⁻¹' V ∈ 𝓝 ζ₀ := Complex.continuous_exp.continuousAt.preimage_mem_nhds hV
    have hcomp : ∀ l, ContinuousAt (fun ζ => β l (Complex.exp ζ)) ζ₀ := fun l =>
      ((hβ l).differentiableAt hV).continuousAt.comp Complex.continuous_exp.continuousAt
    have hother : ∀ l, ∀ᶠ ζ in 𝓝 ζ₀, l ≠ j → β l (Complex.exp ζ) ≠ R i ζ := by
      intro l
      rcases eq_or_ne l j with rfl | hlj
      · exact Eventually.of_forall fun _ h => absurd rfl h
      · filter_upwards [((hcomp l).sub ((hRc i).continuousAt (hH.mem_nhds hζ₀))).eventually_ne
          (sub_ne_zero.2 fun h => hlj (hinj _ hV₀ (h.trans hj.symm)))] with ζ hζ _
        exact sub_ne_zero.1 hζ
    have heq : (fun ζ => β j (Complex.exp ζ)) =ᶠ[𝓝 ζ₀] R i := by
      filter_upwards [hH.mem_nhds hζ₀, hpre, eventually_all.2 hother] with ζ hζ hζV hne
      obtain ⟨l, hl⟩ := (hiff _ hζV _).1 ((hRiff ζ hζ _).2 ⟨i, rfl⟩)
      obtain rfl : l = j := by_contra fun h => hne l h hl
      exact hl
    exact ((((hβ j).differentiableAt hV).comp ζ₀ Complex.differentiableAt_exp).congr_of_eventuallyEq
      heq.symm).differentiableWithinAt
  -- the translation by `2πi` permutes the sheets
  have hper : ∀ ζ : ℂ, Complex.exp (ζ + 2 * π * Complex.I) = Complex.exp ζ := fun ζ => by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have htrans : ∀ (M : ℤ) (ζ : ℂ), ζ ∈ H → ζ + M * (2 * π * Complex.I) ∈ H := fun M ζ hζ => by
    simpa [H] using hζ
  have hstep : ∀ i, ∃ j, ∀ ζ ∈ H, R i (ζ + 2 * π * Complex.I) = R j ζ := by
    intro i
    obtain ⟨⟨b, hb⟩⟩ : Nonempty H := inferInstance
    have hmem : ∀ ζ ∈ H, ζ + 2 * π * Complex.I ∈ H := fun ζ hζ => by simpa using htrans 1 ζ hζ
    have hP : ∀ ζ ∈ H, R i (ζ + 2 * π * Complex.I) ∈ ball (0 : ℂ) ρ ∧
        g (Complex.exp ζ) (R i (ζ + 2 * π * Complex.I)) = 0 := fun ζ hζ => by
      simpa only [hper] using (hRiff _ (hmem ζ hζ) _).2 ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := (hRiff b hb _).1 (hP b hb)
    refine ⟨j, fun ζ hζ => ?_⟩
    have := hFuniq (fun z : H => R i (z + 2 * π * Complex.I))
      ((hRc i).comp_continuous (by fun_prop) fun z => hmem z z.2) (fun z => hP z z.2) j ⟨b, hb⟩
      (by rw [← hRF]; exact hj.symm)
    exact (congrFun this ⟨ζ, hζ⟩).trans (hRF j ⟨ζ, hζ⟩).symm
  choose σ₀ hσ₀ using hstep
  have hσinj : Function.Injective σ₀ := fun i j hij => by
    obtain ⟨⟨b, hb⟩⟩ : Nonempty H := inferInstance
    refine hRinj (b + 2 * π * Complex.I) (by simpa using htrans 1 b hb) ?_
    simp only [hσ₀ i b hb, hσ₀ j b hb, hij]
  set σ : Equiv.Perm (Fin e) := Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.1 hσinj)
  have hσ : ∀ (M : ℤ) i, ∀ ζ ∈ H, R i (ζ + M * (2 * π * Complex.I)) = R ((σ ^ M) i) ζ := by
    intro M
    induction M using Int.induction_on with
    | zero => simp
    | succ M ih =>
      intro i ζ hζ
      have h1 := hσ₀ i _ (htrans M ζ hζ)
      rw [ih (σ₀ i) ζ hζ] at h1
      rw [zpow_add_one, Equiv.Perm.mul_apply]
      rw [show ζ + (((M : ℤ) + 1 : ℤ) : ℂ) * (2 * π * Complex.I) =
        ζ + ((M : ℤ) : ℂ) * (2 * π * Complex.I) + 2 * π * Complex.I by push_cast; ring]
      exact h1
    | pred M ih =>
      intro i ζ hζ
      have h1 := hσ₀ (σ.symm i) _ (htrans (-(M : ℤ) - 1) ζ hζ)
      rw [show σ₀ (σ.symm i) = i from Equiv.ofBijective_apply_symm_apply _ _ _,
        show ζ + ((-(M : ℤ) - 1 : ℤ) : ℂ) * (2 * π * Complex.I) + 2 * π * Complex.I =
          ζ + ((-(M : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
        ih (σ.symm i) ζ hζ] at h1
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ← h1]
      rfl
  -- the length of the cycle through each sheet
  have hk : ∀ i : Fin e, ∃ k : ℕ, 0 < k ∧ (σ ^ (k : ℤ)) i = i := fun i =>
    ⟨orderOf σ, orderOf_pos σ, by rw [zpow_natCast, pow_orderOf_eq_one]; rfl⟩
  set k : Fin e → ℕ := fun i => Nat.find (hk i) with hk_def
  have hk1 : ∀ i, 0 < k i := fun i => (Nat.find_spec (hk i)).1
  have hkfix : ∀ i (M : ℤ), (σ ^ ((k i : ℤ) * M)) i = i := fun i M => by
    rw [zpow_mul]
    exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (Nat.find_spec (hk i)).2 M
  have hkdvd : ∀ i (M : ℤ), (σ ^ M) i = i → (k i : ℤ) ∣ M := fun i M hM => by
    have h0 : (0 : ℤ) < k i := by exact_mod_cast hk1 i
    have h1 : (σ ^ (M % k i)) i = i := by
      conv_lhs => rw [show M % k i = M + (k i : ℤ) * (-(M / k i)) by
        rw [Int.emod_def]; ring, zpow_add, Equiv.Perm.mul_apply, hkfix, hM]
    by_contra hndvd
    have h2 : 0 < (M % k i).toNat := by
      have : M % k i ≠ 0 := fun h => hndvd (Int.dvd_of_emod_eq_zero h)
      have := Int.emod_nonneg M h0.ne'
      omega
    have h3 : (σ ^ ((M % k i).toNat : ℤ)) i = i := by
      rwa [Int.toNat_of_nonneg (Int.emod_nonneg M h0.ne')]
    have h4 : (M % k i).toNat < k i := by
      have := Int.emod_lt_of_pos M h0
      have := Int.emod_nonneg M h0.ne'
      omega
    exact Nat.find_min (hk i) h4 ⟨h2, h3⟩
  -- one sheet in each cycle
  set reps : Finset (Fin e) := Finset.univ.filter fun i => ∀ M : ℤ, i ≤ (σ ^ M) i with hreps
  have horbit : ∀ j, ∃ (i : Fin e) (M : ℤ), i ∈ reps ∧ (σ ^ M) i = j := by
    intro j
    set O := Finset.univ.filter fun i => ∃ M : ℤ, (σ ^ M) j = i with hO
    have hOne : O.Nonempty := ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, by simp⟩⟩
    obtain ⟨M, hM⟩ := (Finset.mem_filter.1 (O.min'_mem hOne)).2
    refine ⟨O.min' hOne, -M, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun M' => ?_⟩, ?_⟩
    · exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, M' + M, by
        rw [zpow_add, Equiv.Perm.mul_apply, hM]⟩)
    · rw [← hM, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]
      rfl
  have hreps_eq : ∀ i ∈ reps, ∀ j ∈ reps, ∀ M : ℤ, (σ ^ M) i = j → i = j := by
    intro i hi j hj M hM
    have h1 := (Finset.mem_filter.1 hj).2 (-M)
    rw [← hM, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero] at h1
    exact le_antisymm (hM ▸ (Finset.mem_filter.1 hi).2 M) (hM ▸ h1)
  set r := min δ 1 with hr_def
  have hr : 0 < r := lt_min hδ one_pos
  have hpowlt : ∀ i, ∀ t ∈ ball (0 : ℂ) r, ‖t ^ k i‖ ≤ ‖t‖ := fun i t ht => by
    rw [norm_pow]
    exact pow_le_of_le_one (norm_nonneg _)
      ((mem_ball_zero_iff.1 ht).le.trans (min_le_right _ _)) (hk1 i).ne'
  have hmemH : ∀ i, ∀ t ∈ ball (0 : ℂ) r, t ≠ 0 → ∀ L : ℂ, Complex.exp L = t →
      (k i : ℂ) * L ∈ H := fun i t ht ht0 L hL => by
    show _ < Real.log δ
    rw [← Real.exp_lt_exp, Real.exp_log hδ, ← Complex.norm_exp, Complex.exp_nat_mul, hL]
    exact ((hpowlt i t ht).trans_lt (mem_ball_zero_iff.1 ht)).trans_le (min_le_left _ _)
  set φ₀ : Fin e → ℂ → ℂ :=
    fun i t => if t = 0 then 0 else R i ((k i : ℂ) * Complex.log t) with hφ₀
  have hφ₀_eq : ∀ i, ∀ t ∈ ball (0 : ℂ) r, t ≠ 0 → ∀ L : ℂ, Complex.exp L = t →
      φ₀ i t = R i ((k i : ℂ) * L) := by
    intro i t ht ht0 L hL
    obtain ⟨M, hM⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hL.trans (Complex.exp_log ht0).symm)
    rw [hM, mul_add, ← mul_assoc ((k i : ℂ)), ← Int.cast_natCast (k i), ← Int.cast_mul,
      hσ _ _ _ (by simpa using hmemH i t ht ht0 _ (Complex.exp_log ht0)), hkfix,
      Int.cast_natCast]
    simp [φ₀, ht0]
  have hφ₀_root : ∀ i, ∀ t ∈ ball (0 : ℂ) r, t ≠ 0 →
      φ₀ i t ∈ ball (0 : ℂ) ρ ∧ g (t ^ k i) (φ₀ i t) = 0 := fun i t ht ht0 => by
    have := (hRiff _ (hmemH i t ht ht0 _ (Complex.exp_log ht0)) _).2 ⟨i, rfl⟩
    rw [Complex.exp_nat_mul, Complex.exp_log ht0] at this
    simpa [φ₀, ht0] using this
  have hφ₀d : ∀ i, DifferentiableOn ℂ (φ₀ i) (ball 0 r) := by
    intro i
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (ball_mem_nhds 0 hr)).1 ⟨fun t₀ ⟨ht₀, ht₀0⟩ => ?_, ?_⟩
    · set L : ℂ → ℂ := fun t => Complex.log (t / t₀) + Complex.log t₀ with hL
      have hLd : DifferentiableAt ℂ (fun t => (k i : ℂ) * L t) t₀ := by
        refine ((DifferentiableAt.clog (by fun_prop) ?_).add_const _).const_mul _
        simp [div_self ht₀0, Complex.mem_slitPlane_iff]
      have hL0 : (k i : ℂ) * L t₀ = (k i : ℂ) * Complex.log t₀ := by simp [L, div_self ht₀0]
      have hmem : (k i : ℂ) * L t₀ ∈ H := by
        rw [hL0]
        exact hmemH i t₀ ht₀ ht₀0 _ (Complex.exp_log ht₀0)
      refine (DifferentiableAt.congr_of_eventuallyEq
        (((hRd i).differentiableAt (hH.mem_nhds hmem)).comp t₀ hLd) ?_).differentiableWithinAt
      filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds
        (show t₀ ∈ ball (0 : ℂ) r \ {0} from ⟨ht₀, ht₀0⟩)] with t ⟨ht, ht0⟩
      refine hφ₀_eq i t ht ht0 (L t) ?_
      rw [Complex.exp_add, Complex.exp_log (div_ne_zero ht0 ht₀0), Complex.exp_log ht₀0,
        div_mul_cancel₀ _ ht₀0]
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ', hδ', hsmall⟩ := hto0 ε hε
      refine ⟨min r δ', lt_min hr hδ', fun {t} ht => ?_⟩
      rcases eq_or_ne t 0 with rfl | ht0
      · simpa using hε
      · rw [dist_zero_right] at ht
        have htr : t ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 (ht.trans_le (min_le_left _ _))
        obtain ⟨hb, hz⟩ := hφ₀_root i t htr ht0
        rw [show φ₀ i 0 = 0 by simp [φ₀], dist_zero_right]
        exact hsmall _ ((hpowlt i t htr).trans_lt (ht.trans_le (min_le_right _ _))) _ hb hz
  set enum : Fin reps.card ≃ reps := reps.equivFin.symm
  refine ⟨reps.card, fun i => k (enum i), fun i => φ₀ (enum i), r, hr, min_le_left _ _,
    fun he => ?_, fun i => hk1 _, fun i => hφ₀d _, fun i => by simp [φ₀],
    fun i t ht ht0 => ⟨(hpowlt _ t ht).trans_lt (mem_ball_zero_iff.1 ht), hφ₀_root _ t ht ht0⟩,
    fun i j s hs t ht hs0 hpow hφ => ?_, fun ρ' hρ' => ?_⟩
  · obtain ⟨i, M, hi, -⟩ := horbit ⟨0, he⟩
    exact Finset.card_pos.2 ⟨i, hi⟩
  · have ht0 : t ≠ 0 := fun h => by
      rw [h, zero_pow (hk1 _).ne'] at hpow
      exact pow_ne_zero _ hs0 hpow
    set a := (enum i : Fin e)
    set b := (enum j : Fin e)
    change φ₀ a s = φ₀ b t at hφ
    obtain ⟨M, hM⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (show Complex.exp ((k a : ℂ) * Complex.log s) = Complex.exp ((k b : ℂ) * Complex.log t) by
        rwa [Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_log hs0, Complex.exp_log ht0])
    have hHt := hmemH b t ht ht0 _ (Complex.exp_log ht0)
    have h1 : R ((σ ^ M) a) ((k b : ℂ) * Complex.log t) = R b ((k b : ℂ) * Complex.log t) := by
      rw [← hσ M a _ hHt, ← hM, ← hφ₀_eq a s hs hs0 _ (Complex.exp_log hs0), hφ,
        hφ₀_eq b t ht ht0 _ (Complex.exp_log ht0)]
    have h2 : (σ ^ M) a = b := hRinj _ hHt h1
    have hab : a = b := hreps_eq a (enum i).2 b (enum j).2 M h2
    obtain ⟨q, rfl⟩ := hkdvd a M (hab ▸ h2)
    refine ⟨enum.injective (Subtype.ext hab), ?_⟩
    rw [← hab] at hM
    push_cast at hM
    have hM' : Complex.log s = Complex.log t + q * (2 * π * Complex.I) :=
      mul_left_cancel₀ (Nat.cast_ne_zero.2 (hk1 a).ne') (by linear_combination hM)
    rw [← Complex.exp_log hs0, ← Complex.exp_log ht0]
    exact Complex.exp_eq_exp_iff_exists_int.2 ⟨q, hM'⟩
  · set σ' := min ρ' r with hσ'
    have hσ'pos : 0 < σ' := lt_min hρ' hr
    have hev : ∀ᶠ x : ℂ in 𝓝 0, ‖x‖ < δ ∧ ∀ i, ‖x‖ < σ' ^ k i :=
      ((tendsto_norm_zero.eventually (eventually_lt_nhds hδ))).and (eventually_all.2 fun i =>
        tendsto_norm_zero.eventually (eventually_lt_nhds (pow_pos hσ'pos _)))
    obtain ⟨δ', hδ', hδ''⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ', hδ', fun x hx0 hx y hy hy0 => ?_⟩
    obtain ⟨hxδ, hxk⟩ := hδ'' (by simpa using hx)
    have hζ : Complex.log x ∈ H := by
      show _ < Real.log δ
      rw [Complex.log_re]
      exact Real.log_lt_log (norm_pos_iff.2 hx0) hxδ
    obtain ⟨j, hj⟩ := (hRiff _ hζ y).1 ⟨hy, by rwa [Complex.exp_log hx0]⟩
    obtain ⟨a, M, ha, hM⟩ := horbit j
    set L : ℂ := (Complex.log x + M * (2 * π * Complex.I)) / k a with hL
    have hkL : (k a : ℂ) * L = Complex.log x + M * (2 * π * Complex.I) :=
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (hk1 a).ne')
    have hpow : Complex.exp L ^ k a = x := by
      rw [← Complex.exp_nat_mul, hkL, Complex.exp_add, Complex.exp_log hx0,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hlt : ‖Complex.exp L‖ < σ' := by
      refine lt_of_pow_lt_pow_left₀ (k a) hσ'pos.le ?_
      rw [← norm_pow, hpow]
      exact hxk a
    refine ⟨enum.symm ⟨a, ha⟩, Complex.exp L, hlt.trans_le (min_le_left _ _), ?_, ?_⟩
    · simpa using hpow
    · simp only [Equiv.apply_symm_apply]
      rw [hφ₀_eq a _ (mem_ball_zero_iff.2 (hlt.trans_le (min_le_right _ _)))
        (Complex.exp_ne_zero L) L rfl, hkL, hσ M a _ hζ, hM, hj]

end PlaneCurve
