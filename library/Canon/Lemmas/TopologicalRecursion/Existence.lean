/-
The invariants of a spectral curve of genus zero exist and extend to test functions.
-/
import Canon.Lemmas.TopologicalRecursion.Expansion
import Canon.Lemmas.TopologicalRecursion.Uniqueness

/-!
# Existence of the invariants

For a finite set `R` at which `dx` and `dy` are analytic and at each of which a conjugation `σ a`
is given, the recursion is solved for test functions in the place of the points: the test
function of the point `p` is `z ↦ (p - z)⁻¹`, the bidifferential at a point `z` and a test
function `e` is `e' z`, and in the kernel `(p - σ z)⁻¹ - (p - z)⁻¹` becomes `e (σ z) - e z`.
Every stable invariant is then a finite combination of products of one Taylor coefficient at `R`
of each test function.  At the test functions of points this gives the invariants; at the test
functions `z ↦ φ (p ↦ (p - z)⁻¹)` of linear functionals `φ` it gives the image of the invariants
under the product of the functionals, which satisfies the same recursion.

## Main results

* `TopologicalRecursion.testInvariant_eq_sum_residue`: the recursion at test functions.
* `TopologicalRecursion.exists_testInvariant_eq_monomial`: the structure of the invariants.
* `TopologicalRecursion.isGenusZeroInvariants_pointInvariant`: existence.
* `TopologicalRecursion.IsGenusZeroInvariants.apply_eq_testInvariant`: any invariants are the
  values at the test functions of points.
-/

noncomputable section

namespace TopologicalRecursion

open Filter Metric
open scoped Topology

/-! ### The recursion at test functions -/

/-- An invariant with a point in the first place: the bidifferential, or `Ω` at its test
function. -/
def pointed (Ω : ℕ → (m : ℕ) → (Fin m → ℂ → ℂ) → ℂ) (g : ℕ) {n : ℕ} (z : ℂ)
    (E : Fin n → ℂ → ℂ) : ℂ :=
  if g = 0 ∧ n = 1 then ∑ i, deriv (E i) z else Ω g (n + 1) (Fin.cons (pointTest z) E)

open Classical in
/-- The bracket of the recursion at test functions. -/
def testBracket (Ω : ℕ → (m : ℕ) → (Fin m → ℂ → ℂ) → ℂ) (g : ℕ) {n : ℕ} (E : Fin n → ℂ → ℂ)
    (z w : ℂ) : ℂ :=
  (if g = 0 then 0 else pointed Ω (g - 1) z (Fin.cons (pointTest w) E)) +
    ∑ m ∈ Finset.range (g + 1), ∑ J : Finset (Fin n),
      if (m = 0 ∧ J = ∅) ∨ (m = g ∧ J = Finset.univ) then 0
      else pointed Ω m z (E ∘ J.orderEmbOfFin rfl) *
        pointed Ω (g - m) w (E ∘ Jᶜ.orderEmbOfFin rfl)

/-- The integrand of the recursion at test functions, the first one standing in the kernel. -/
def testIntegrand (dx dy : ℂ → ℂ) (σ : ℂ → ℂ) (Ω : ℕ → (m : ℕ) → (Fin m → ℂ → ℂ) → ℂ) (g : ℕ)
    {n : ℕ} (E : Fin (n + 1) → ℂ → ℂ) (z : ℂ) : ℂ :=
  (E 0 (σ z) - E 0 z) / (2 * (valueDiff dy z (σ z) * dx z)) * deriv σ z *
    testBracket Ω g (Fin.tail E) z (σ z)

variable (dx dy : ℂ → ℂ) (R : Finset ℂ) (σ : ℂ → ℂ → ℂ)

/-- The invariants at test functions up to the level `k + 1`, the level of `(g, n + 1)` being
`2 g + n`. -/
def testStage : ℕ → ℕ → (n : ℕ) → (Fin n → ℂ → ℂ) → ℂ
  | 0, _, _, _ => 0
  | _ + 1, _, 0, _ => 0
  | k + 1, g, n + 1, E =>
    if 2 * g + n = k + 2 then ∑ a ∈ R, residue (testIntegrand dx dy (σ a) (testStage k) g E) a
    else testStage k g (n + 1) E

/-- The stable invariants of the curve at test functions. -/
def testInvariant (g n : ℕ) (E : Fin n → ℂ → ℂ) : ℂ :=
  testStage dx dy R σ (2 * g + n) g n E

/-- The invariants of the curve at points. -/
def pointInvariant : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ
  | 0, 2, p => 1 / (p 0 - p 1) ^ 2
  | g, n, p => testInvariant dx dy R σ g n (pointTest ∘ p)

variable {dx dy R σ}

/-- Later stages keep the values of the earlier ones. -/
theorem testStage_stable {g n k j : ℕ} (hk : 2 * g + n ≤ k + 1) (hj : k ≤ j) :
    testStage dx dy R σ j g (n + 1) = testStage dx dy R σ k g (n + 1) := by
  induction hj with
  | refl => rfl
  | @step m hm ih =>
    funext E
    have hne : ¬ 2 * g + n = m + 2 := fun h => absurd (h ▸ hk) (by have : k ≤ m := hm; omega)
    rw [testStage, if_neg hne, ih]

/-- The bracket at test functions sees only the stable invariants of lower level. -/
theorem testBracket_congr {Ω Ω' : ℕ → (m : ℕ) → (Fin m → ℂ → ℂ) → ℂ} {g n : ℕ}
    (h : ∀ g' n', 2 ≤ 2 * g' + n' → 2 * g' + n' + 1 ≤ 2 * g + n → Ω g' (n' + 1) = Ω' g' (n' + 1))
    (E : Fin n → ℂ → ℂ) (z w : ℂ) : testBracket Ω g E z w = testBracket Ω' g E z w := by
  classical
  have hp : ∀ g' n', 1 ≤ 2 * g' + n' → 2 * g' + n' + 1 ≤ 2 * g + n →
      ∀ (x : ℂ) (E' : Fin n' → ℂ → ℂ), pointed Ω g' x E' = pointed Ω' g' x E' := by
    intro g' n' h1 h2 x E'
    unfold pointed
    split_ifs with hc
    · rfl
    · rw [h g' n' (by omega) h2]
  unfold testBracket
  congr 1
  · split_ifs with hg
    · rfl
    · exact hp (g - 1) (n + 1) (by omega) (by omega) _ _
  · refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun J _ => ?_
    split_ifs with hc
    · rfl
    · rw [not_or, not_and, not_and] at hc
      have hm' : m ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      have hsum : J.card + Jᶜ.card = n := by simp
      have h0 : m = 0 → J.card ≠ 0 := fun hm0 hJ => hc.1 hm0 (Finset.card_eq_zero.1 hJ)
      have hg : m = g → J.card ≠ n := fun hmg hJ =>
        hc.2 hmg (Finset.eq_univ_of_card J (by simpa using hJ))
      rw [hp m J.card (by omega) (by omega), hp (g - m) Jᶜ.card (by omega) (by omega)]

/-- **The recursion at test functions.** -/
theorem testInvariant_eq_sum_residue {g n : ℕ} (h : 2 ≤ 2 * g + n) (E : Fin (n + 1) → ℂ → ℂ) :
    testInvariant dx dy R σ g (n + 1) E =
      ∑ a ∈ R, residue (testIntegrand dx dy (σ a) (testInvariant dx dy R σ) g E) a := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * g + n = k + 2 := ⟨2 * g + n - 2, by omega⟩
  rw [testInvariant, testStage_stable (k := k + 1) (by omega) (by omega), testStage, if_pos hk]
  refine Finset.sum_congr rfl fun a _ => congrArg (residue · a) (funext fun z => ?_)
  unfold testIntegrand
  congr 1
  refine testBracket_congr (fun g' n' h1 h2 => funext fun E' => ?_) _ _ _
  rw [testInvariant]
  rcases le_total k (2 * g' + (n' + 1)) with hle | hle
  · exact congrFun (testStage_stable (g := g') (n := n') (k := k) (by omega)
      hle).symm E'
  · exact congrFun (testStage_stable (g := g') (n := n') (k := 2 * g' + (n' + 1)) (by omega)
      hle) E'

/-! ### The structure of the invariants -/

/-- The difference of `y` is the difference of a primitive of `dy`, near a point where `dy` is
analytic. -/
theorem exists_valueDiff_eq_sub {a : ℂ} (hdy : AnalyticAt ℂ dy a) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G a ∧ deriv G =ᶠ[𝓝 a] dy ∧
      ∀ᶠ x : ℂ × ℂ in 𝓝 (a, a), valueDiff dy x.1 x.2 = G x.1 - G x.2 := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hdy.eventually_analyticAt
  have hd : DifferentiableOn ℂ dy (ball a ε) := fun z hz =>
    (hb (mem_ball.1 hz)).differentiableAt.differentiableWithinAt
  obtain ⟨G, hG⟩ := hd.isExactOn_ball
  refine ⟨G, Complex.analyticAt_iff_eventually_differentiableAt.2 (by
    filter_upwards [ball_mem_nhds a hε] with z hz using (hG z hz).differentiableAt),
    by filter_upwards [ball_mem_nhds a hε] with z hz using (hG z hz).deriv, ?_⟩
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds
    (⟨mem_ball_self hε, mem_ball_self hε⟩ : (a, a) ∈ ball a ε ×ˢ ball a ε)] with x hx
  have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, x.2 + (t : ℂ) * (x.1 - x.2) ∈ ball a ε := fun t ht => by
    rw [Set.uIcc_of_le zero_le_one] at ht
    simpa [Complex.real_smul] using (convex_ball a ε).add_smul_sub_mem hx.2 hx.1 ht
  have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => G (x.2 + (s : ℂ) * (x.1 - x.2)))
        (dy (x.2 + (t : ℂ) * (x.1 - x.2)) * (x.1 - x.2)) t := fun t ht => by
    have h1 : HasDerivAt (fun s : ℂ => x.2 + s * (x.1 - x.2)) (x.1 - x.2) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const (x.1 - x.2)).const_add x.2
    exact ((hG _ (hseg t ht)).comp (t : ℂ) h1).comp_ofReal
  have hc : ContinuousOn (fun t : ℝ => dy (x.2 + (t : ℂ) * (x.1 - x.2))) (Set.uIcc 0 1) :=
    hd.continuousOn.comp (Continuous.continuousOn (by fun_prop)) hseg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((hc.mul continuousOn_const).intervalIntegrable)
  rw [intervalIntegral.integral_mul_const] at h
  rw [valueDiff, mul_comm, h]
  simp

variable (hdx : ∀ a ∈ R, AnalyticAt ℂ dx a) (hdy : ∀ a ∈ R, AnalyticAt ℂ dy a)
  (hσ : ∀ a ∈ R, IsDeckInvolution dx a (σ a))

/-- The invariants at test functions up to the level `L` are monomials in their Taylor
coefficients. -/
def IsStructured (R : Finset ℂ) (Ω : ℕ → (m : ℕ) → (Fin m → ℂ → ℂ) → ℂ) (L : ℕ) : Prop :=
  ∀ g n, 2 ≤ 2 * g + n → 2 * g + n ≤ L →
    ∃ u ∈ monomialSpan R Finset.univ, ∀ E, IsAdmissible R E → Ω g (n + 1) E = u E

variable {Ω : ℕ → (m : ℕ) → (Fin m → ℂ → ℂ) → ℂ} {L : ℕ}

/-- The derivative of the test function of a point, at any argument. -/
theorem deriv_pointTest (p z : ℂ) : deriv (pointTest p) z = ((p - z) ^ 2)⁻¹ := by
  unfold pointTest
  rw [deriv_comp_const_sub (fun x : ℂ => x⁻¹), deriv_inv, neg_neg]

/-- One factor of the bracket, at a moving point and some of the test functions. -/
theorem hasExpansion_pointed {ι : Type*} [DecidableEq ι] (hΩ : IsStructured R Ω L) {a : ℂ}
    (ha : a ∈ R) {τ : ℂ → ℂ} (hτ : AnalyticAt ℂ τ a) (hτa : τ a = a)
    (hτR : ∀ᶠ z in 𝓝[≠] a, τ z ∉ R) {g c : ℕ} (h1 : 1 ≤ 2 * g + c) (h2 : 2 * g + c ≤ L)
    {j : Fin c → ι} (hj : Function.Injective j) :
    HasExpansion R a (Finset.univ.image j) fun z E => pointed Ω g (τ z) (E ∘ j) := by
  by_cases hc : g = 0 ∧ c = 1
  · obtain ⟨rfl, rfl⟩ := hc
    simpa [pointed] using hasExpansion_deriv (j 0) ha hτ hτa
  obtain ⟨u, hu, hΩu⟩ := hΩ g c (by omega) h2
  have h := hasExpansion_comp (a := a) hu
    (T := fun x z (E : ι → ℂ → ℂ) => (Fin.cons (pointTest (τ z)) (E ∘ j) : Fin (c + 1) → ℂ → ℂ) x)
    (Js := Fin.cons ∅ fun i => {j i}) (fun x y hxy => ?_) (fun x b hb k => ?_)
  · have hJ : Finset.univ.biUnion (Fin.cons ∅ fun i => {j i} : Fin (c + 1) → Finset ι) =
        Finset.univ.image j := by
      ext i
      simp [Fin.exists_fin_succ, eq_comm]
    rw [hJ] at h
    refine h.congr fun E hE => ?_
    filter_upwards [hτR] with z hz
    rw [pointed, if_neg hc]
    exact hΩu _ (Fin.cases (fun b hb => analyticAt_pointTest fun e => hz (e ▸ hb))
      fun i => hE (j i))
  · cases x using Fin.cases <;> cases y using Fin.cases <;>
      simp_all [Fin.cons_zero, Fin.cons_succ, hj.eq_iff]
  · cases x using Fin.cases with
    | zero => simpa using hasExpansion_taylorCoeff_pointTest hτ hτR hb k
    | succ i => simpa using hasExpansion_taylorCoeff (j i) hb k

/-- The term of lower genus in the bracket. -/
theorem hasExpansion_pointed_cons (hΩ : IsStructured R Ω L) {a : ℂ} {τ : ℂ → ℂ}
    (hτ : AnalyticAt ℂ τ a) (hR : ∀ᶠ z in 𝓝[≠] a, z ∉ R ∧ τ z ∉ R) {g n : ℕ}
    (h2 : 2 * g + n + 1 ≤ L) :
    HasExpansion R a (Finset.univ.image (Fin.succ : Fin n → Fin (n + 1))) fun z E =>
      pointed Ω g z (Fin.cons (pointTest (τ z)) (Fin.tail E)) := by
  by_cases hc : g = 0 ∧ n + 1 = 1
  · obtain ⟨rfl, hn⟩ := hc
    obtain rfl : n = 0 := by omega
    refine (hasExpansion_meromorphicAt (c := fun z => ((τ z - z) ^ 2)⁻¹) (by fun_prop)).congr
      fun E _ => Eventually.of_forall fun z => ?_
    simp [pointed, deriv_pointTest]
  obtain ⟨u, hu, hΩu⟩ := hΩ g (n + 1) (by omega) (by omega)
  have h := hasExpansion_comp (a := a) hu
    (T := fun x z (E : Fin (n + 1) → ℂ → ℂ) =>
      (Fin.cons (pointTest z) (Fin.cons (pointTest (τ z)) (Fin.tail E)) : Fin (n + 2) → ℂ → ℂ) x)
    (Js := Fin.cons ∅ (Fin.cons ∅ fun i => {Fin.succ i})) (fun x y hxy => ?_) (fun x b hb k => ?_)
  · have hJ : Finset.univ.biUnion (Fin.cons ∅ (Fin.cons ∅ fun i => {Fin.succ i}) :
        Fin (n + 2) → Finset (Fin (n + 1))) = Finset.univ.image Fin.succ := by
      ext i
      simp [Fin.exists_fin_succ, ← Fin.exists_succ_eq, eq_comm]
    rw [hJ] at h
    refine h.congr fun E hE => ?_
    filter_upwards [hR] with z hz
    rw [pointed, if_neg hc]
    exact hΩu _ (Fin.cases (fun b hb => analyticAt_pointTest fun e => hz.1 (e ▸ hb))
      (Fin.cases (fun b hb => analyticAt_pointTest fun e => hz.2 (e ▸ hb)) fun i => hE i.succ))
  · induction x using Fin.cases with
    | zero => simp
    | succ x =>
      induction y using Fin.cases with
      | zero => simp
      | succ y =>
        induction x using Fin.cases <;> induction y using Fin.cases <;> simp_all
  · induction x using Fin.cases with
    | zero =>
      simpa using hasExpansion_taylorCoeff_pointTest analyticAt_id (hR.mono fun _ h => h.1) hb k
    | succ x =>
      induction x using Fin.cases with
      | zero => simpa using hasExpansion_taylorCoeff_pointTest hτ (hR.mono fun _ h => h.2) hb k
      | succ i => simpa [Fin.tail] using hasExpansion_taylorCoeff i.succ hb k

include hdx hdy hσ in
/-- The integrand of the recursion has an expansion. -/
theorem hasExpansion_testIntegrand (hΩ : IsStructured R Ω L) {a : ℂ} (ha : a ∈ R) {g n : ℕ}
    (hl : 2 * g + n ≤ L + 1) :
    HasExpansion R a Finset.univ fun z (E : Fin (n + 1) → ℂ → ℂ) =>
      testIntegrand dx dy (σ a) Ω g E z := by
  classical
  have hs := hσ a ha
  have hR := hs.eventually_notMem R
  have hB : HasExpansion R a (Finset.univ.image (Fin.succ : Fin n → Fin (n + 1))) fun z E =>
      testBracket Ω g (Fin.tail E) z (σ a z) := by
    unfold testBracket
    refine HasExpansion.add ?_ (HasExpansion.sum _ fun m hm => HasExpansion.sum _ fun J _ => ?_)
    · split_ifs with hg
      · exact hasExpansion_zero
      · exact hasExpansion_pointed_cons hΩ hs.2.1 hR (by omega)
    · split_ifs with hc
      · exact hasExpansion_zero
      rw [not_or, not_and, not_and] at hc
      have hm' : m ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      have hsum : J.card + Jᶜ.card = n := by simp
      have a1 : m = 0 → J.card ≠ 0 := fun hm0 hJ => hc.1 hm0 (Finset.card_eq_zero.1 hJ)
      have a2 : m = g → J.card ≠ n := fun hmg hJ =>
        hc.2 hmg (Finset.eq_univ_of_card J (by simpa using hJ))
      have e1 := hasExpansion_pointed hΩ ha analyticAt_id rfl (hR.mono fun _ h => h.1)
        (g := m) (c := J.card) (by omega) (by omega) (j := fun i => (J.orderEmbOfFin rfl i).succ)
        ((Fin.succ_injective n).comp (J.orderEmbOfFin rfl).injective)
      have e2 := hasExpansion_pointed hΩ ha hs.2.1 hs.1 (hR.mono fun _ h => h.2)
        (g := g - m) (c := Jᶜ.card) (by omega) (by omega)
        (j := fun i => (Jᶜ.orderEmbOfFin rfl i).succ)
        ((Fin.succ_injective n).comp (Jᶜ.orderEmbOfFin rfl).injective)
      have him : ∀ S : Finset (Fin n),
          Finset.univ.image (fun i => (S.orderEmbOfFin rfl i).succ) = S.image Fin.succ := fun S =>
        (Finset.image_image (f := S.orderEmbOfFin rfl) (g := Fin.succ)).symm.trans
          (congrArg (Finset.image Fin.succ) (Finset.image_orderEmbOfFin_univ S rfl))
      rw [him] at e1 e2
      have e := e1.mul (Finset.disjoint_image (Fin.succ_injective n) |>.2 disjoint_compl_right) e2
      rwa [← Finset.image_union, Finset.union_compl] at e
  obtain ⟨G, hG, -, hGe⟩ := exists_valueDiff_eq_sub (hdy a ha)
  have hlim : Tendsto (σ a) (𝓝 a) (𝓝 a) := by
    have := hs.2.1.continuousAt.tendsto
    rwa [hs.1] at this
  have hGσ : MeromorphicAt (fun z => G z - G (σ a z)) a :=
    (hG.sub (AnalyticAt.fun_comp (by rwa [hs.1]) hs.2.1)).meromorphicAt
  have hM : MeromorphicAt
      (fun z => deriv (σ a) z / (2 * (valueDiff dy z (σ a z) * dx z))) a := by
    refine hs.2.1.deriv.meromorphicAt.div
      ((MeromorphicAt.const 2 a).mul ((hGσ.congr ?_).mul (hdx a ha).meromorphicAt))
    have hev := (tendsto_id.prodMk_nhds hlim).eventually hGe
    filter_upwards [mem_nhdsWithin_of_mem_nhds hev] with z hz using hz.symm
  have hE : HasExpansion R a {0} fun z (E : Fin (n + 1) → ℂ → ℂ) =>
      E 0 (σ a z) + (-1) * E 0 z :=
    (hasExpansion_apply 0 ha hs.2.1 hs.1).add
      ((hasExpansion_apply 0 ha analyticAt_id rfl).const_mul (-1))
  have h := ((hasExpansion_meromorphicAt hM).mul (Finset.disjoint_empty_left _) hE).mul
    (by simp) hB
  have huniv : (∅ ∪ {0}) ∪ Finset.univ.image Fin.succ = (Finset.univ : Finset (Fin (n + 1))) := by
    ext i
    cases i using Fin.cases <;> simp
  rw [huniv] at h
  refine h.congr fun E _ => Eventually.of_forall fun z => ?_
  simp only [testIntegrand]
  ring

include hdx hdy hσ in
/-- Every level of the invariants is structured. -/
theorem isStructured_testInvariant : ∀ L, IsStructured R (testInvariant dx dy R σ) L := by
  intro L
  induction L with
  | zero => exact fun g n h1 h2 => absurd h2 (by omega)
  | succ L ih =>
    intro g n h1 h2
    by_cases he : 2 * g + n ≤ L
    · exact ih g n h1 he
    choose! u hu hres using fun a (ha : a ∈ R) =>
      (hasExpansion_testIntegrand hdx hdy hσ ih ha (g := g) (n := n) h2).exists_residue_eq
    refine ⟨∑ a ∈ R, u a, sum_mem hu, fun E hE => ?_⟩
    rw [testInvariant_eq_sum_residue h1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a ha => (hres a ha E hE).2

include hdx hdy hσ in
/-- **The structure of the invariants**: at admissible test functions a stable invariant is a
finite combination of products of Taylor coefficients. -/
theorem exists_testInvariant_eq_monomial {g n : ℕ} (h : 2 ≤ 2 * g + n) :
    ∃ u ∈ monomialSpan R Finset.univ, ∀ E, IsAdmissible R E →
      testInvariant dx dy R σ g (n + 1) E = u E :=
  isStructured_testInvariant hdx hdy hσ _ g n h le_rfl

include hdx hdy hσ in
/-- The integrand of the recursion at admissible test functions is meromorphic. -/
theorem meromorphicAt_testIntegrand {a : ℂ} (ha : a ∈ R) (g : ℕ) {n : ℕ}
    {E : Fin (n + 1) → ℂ → ℂ} (hE : IsAdmissible R E) :
    MeromorphicAt (testIntegrand dx dy (σ a) (testInvariant dx dy R σ) g E) a := by
  obtain ⟨u, -, hu⟩ := (hasExpansion_testIntegrand hdx hdy hσ
    (isStructured_testInvariant hdx hdy hσ (2 * g + n)) ha (g := g) (n := n)
    (Nat.le_succ _)).exists_residue_eq
  exact (hu E hE).1

/-! ### The invariants at points -/

/-- A stable invariant at points is the invariant at their test functions. -/
theorem pointInvariant_eq_testInvariant {g n : ℕ} (h : 2 ≤ 2 * g + n) (p : Fin (n + 1) → ℂ) :
    pointInvariant dx dy R σ g (n + 1) p = testInvariant dx dy R σ g (n + 1) (pointTest ∘ p) := by
  rcases g with _ | g
  · rcases n with _ | _ | n
    · omega
    · omega
    · rfl
  · rfl

/-- The bracket at points is the bracket at their test functions. -/
theorem bracket_pointInvariant (g : ℕ) {n : ℕ} (p : Fin n → ℂ) (z w : ℂ) :
    bracket (pointInvariant dx dy R σ) g p z w =
      testBracket (testInvariant dx dy R σ) g (pointTest ∘ p) z w := by
  classical
  have hp : ∀ g' c, 1 ≤ 2 * g' + c → ∀ (x : ℂ) (q : Fin c → ℂ),
      pointInvariant dx dy R σ g' (c + 1) (Fin.cons x q) =
        pointed (testInvariant dx dy R σ) g' x (pointTest ∘ q) := by
    intro g' c h x q
    unfold pointed
    split_ifs with hc
    · obtain ⟨rfl, rfl⟩ := hc
      simp [pointInvariant, deriv_pointTest, one_div, sub_sq_comm x]
    · rw [pointInvariant_eq_testInvariant (by omega), Fin.comp_cons]
  unfold bracket testBracket
  congr 1
  · split_ifs with hg
    · rfl
    · rw [hp _ _ (by omega), Fin.comp_cons]
  · refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun J _ => ?_
    split_ifs with hc
    · rfl
    · rw [not_or, not_and, not_and] at hc
      have hm' : m ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      have hsum : J.card + Jᶜ.card = n := by simp
      have a1 : m = 0 → J.card ≠ 0 := fun hm0 hJ => hc.1 hm0 (Finset.card_eq_zero.1 hJ)
      have a2 : m = g → J.card ≠ n := fun hmg hJ =>
        hc.2 hmg (Finset.eq_univ_of_card J (by simpa using hJ))
      rw [hp _ _ (by omega), hp _ _ (by omega)]
      rfl

/-- The test functions of points outside `R` are admissible. -/
theorem isAdmissible_pointTest {n : ℕ} {p : Fin n → ℂ} (hp : ∀ i, p i ∉ R) :
    IsAdmissible R (pointTest ∘ p) :=
  fun i _ hb => analyticAt_pointTest fun e => hp i (e ▸ hb)

include hdx hdy hσ in
/-- **Existence** of the invariants. -/
theorem isGenusZeroInvariants_pointInvariant (hR : ∀ a, a ∈ R ↔ AnalyticAt ℂ dx a ∧ dx a = 0)
    (hy : ∀ a ∈ R, dy a ≠ 0) (hi : ¬ Tendsto (fun s => s ^ 2 * dx s) (Bornology.cobounded ℂ) (𝓝 0)) :
    IsGenusZeroInvariants dx dy R σ (pointInvariant dx dy R σ) := by
  refine ⟨⟨hR, fun a ha => ⟨hdy a ha, hy a ha⟩, hi⟩, hσ, fun p _ => rfl, fun g n h p hp => ?_⟩
  refine ⟨fun a => residue
    (testIntegrand dx dy (σ a) (testInvariant dx dy R σ) g (pointTest ∘ p)) a,
    fun a ha => (hasResidue_residue (meromorphicAt_testIntegrand hdx hdy hσ ha g
      (isAdmissible_pointTest hp))).congr (Eventually.of_forall fun z => ?_), ?_⟩
  · have htail : Fin.tail (pointTest ∘ p) = pointTest ∘ Fin.tail p := rfl
    simp only [testIntegrand, kernel, Function.comp_apply, bracket_pointInvariant, htail]
    simp [pointTest]
  · rw [pointInvariant_eq_testInvariant h, testInvariant_eq_sum_residue h]

include hdx hdy hσ in
/-- Any invariants of the curve are the values at the test functions of points. -/
theorem IsGenusZeroInvariants.apply_eq_testInvariant
    {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ} (hω : IsGenusZeroInvariants dx dy R σ ω) {g n : ℕ}
    (h : 2 ≤ 2 * g + n) {p : Fin (n + 1) → ℂ} (hp : ∀ i, p i ∉ R) :
    ω g (n + 1) p = testInvariant dx dy R σ g (n + 1) (pointTest ∘ p) := by
  rw [hω.apply_eq (isGenusZeroInvariants_pointInvariant hdx hdy hσ hω.1.1
    (fun a ha => (hω.1.2.1 a ha).2) hω.1.2.2) (fun _ _ => EventuallyEq.rfl)
    g n (by omega) p hp (fun e => absurd e (by omega)), pointInvariant_eq_testInvariant h]

end TopologicalRecursion
