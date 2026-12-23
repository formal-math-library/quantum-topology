/-
Weight modules as functors on the idempotented quantum group and on its integral form.
-/
import Canon.Lemmas.QuantumGroup.Idempotented
import Canon.Lemmas.QuantumGroup.IdempotentedCommutation
import Canon.Lemmas.QuantumGroup.GenericParameter
import Mathlib.Algebra.DirectSum.Module

/-!
# Weight modules as functors on `U̇` and on `AU̇`

Let the free algebra on the letters `E_i`, `F_i` act on a vector space `M` with a family of
subspaces `V μ` such that the letters shift the subspaces by their weights and the relations of
`U̇ 1_lam` kill `V lam`.  Then `1_mu U̇ 1_lam` acts by linear maps `V lam → V mu`, the
idempotents act as the identity and products act as composites.  Restricted to the integral
form, and with the spaces `V lam` regarded as modules over the Laurent polynomials, this is the
raw datum of a representation of `AU̇`.

* `QuantumGroup.UdotOver.weightAct`, `weightAct_one`, `weightAct_comp`, `coe_weightAct_divWord`:
  the action of `U̇` on a weight module.
* `QuantumGroup.AUdotOver.Restrict`: a vector space over `k` as a module over `ℤ[T, T⁻¹]`.
* `QuantumGroup.AUdotOver.weightAct`, `weightAct_one`, `weightAct_comp`: the action of `AU̇`.
* `QuantumGroup.Ladder.wtSubOn`, `QuantumGroup.AUdotOver.ladder_step`, `ladder_rel`: truncated
  ladder modules in rank one are weight modules; `coe_weightAct_ladder_E`,
  `coe_weightAct_ladder_F`, `weightAct_ladder_E_ne_zero`, `weightAct_ladder_F_ne_zero`: the
  divided powers on their delta functions.
* `DirectSum.toModule_lof_comp_apply`, `DirectSum.toModule_lof_comp_eq_zero_iff`: a map of direct
  sums that sends the summand at `i` to the summand at `σ i`, for `σ` injective.
* `DirectSum.exists_forall_ge_forall`: conditions that hold eventually of each component hold
  eventually of all components.
-/

namespace DirectSum

variable {R : Type*} [Semiring R] {ι : Type*} [DecidableEq ι] {V : ι → Type*}
  [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)] (σ : ι → ι)
  (f : ∀ i, V i →ₗ[R] V (σ i))

/-- The component at `σ i` of the image of `x` under the map of direct sums that sends the
summand at `i` to the summand at `σ i` by `f i`, for `σ` injective: it is `f i (x i)`. -/
theorem toModule_lof_comp_apply (hσ : Function.Injective σ) (x : ⨁ i, V i) (i : ι) :
    toModule R ι (⨁ i, V i) (fun j => (lof R ι V (σ j)).comp (f j)) x (σ i) = f i (x i) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j y =>
    rw [← lof_eq_of R, toModule_lof, LinearMap.comp_apply]
    by_cases hji : j = i
    · subst hji
      rw [lof_apply, lof_apply]
    · rw [lof_eq_of, lof_eq_of, of_eq_of_ne _ _ _ (fun h' => hji (hσ h').symm),
        of_eq_of_ne _ _ _ (fun h' => hji h'.symm), map_zero]
  | add x y hx hy =>
    rw [map_add, add_apply, hx, hy, add_apply, map_add]

/-- The components outside the range of `σ` of the image of `x` under the map of direct sums that
sends the summand at `i` to the summand at `σ i` vanish. -/
theorem toModule_lof_comp_apply_of_notMem (x : ⨁ i, V i) (j : ι) (hj : ∀ i, σ i ≠ j) :
    toModule R ι (⨁ i, V i) (fun j => (lof R ι V (σ j)).comp (f j)) x j = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i y =>
    rw [← lof_eq_of R, toModule_lof, LinearMap.comp_apply, lof_eq_of,
      of_eq_of_ne _ _ _ (fun h' => hj i h'.symm)]
  | add x y hx hy =>
    rw [map_add, add_apply, hx, hy, add_zero]

/-- The map of direct sums that sends the summand at `i` to the summand at `σ i` by `f i`, for
`σ` injective, kills `x` exactly when each `f i` kills the component of `x` at `i`. -/
theorem toModule_lof_comp_eq_zero_iff (hσ : Function.Injective σ) (x : ⨁ i, V i) :
    toModule R ι (⨁ i, V i) (fun j => (lof R ι V (σ j)).comp (f j)) x = 0 ↔
      ∀ i, f i (x i) = 0 := by
  constructor
  · intro h0 i
    rw [← toModule_lof_comp_apply σ f hσ x i, h0, zero_apply]
  · intro h0
    ext j
    by_cases hj : ∃ i, σ i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [toModule_lof_comp_apply σ f hσ x i, h0, zero_apply]
    · rw [toModule_lof_comp_apply_of_notMem σ f x j (fun i hi => hj ⟨i, hi⟩), zero_apply]

/-- A family of conditions `P n i`, each of which holds of the zero vector, that holds of every
component of `x` for all large `n` holds of all components at once for all large `n`: only
finitely many components of `x` are not zero. -/
theorem exists_forall_ge_forall {ι : Type*} {V : ι → Type*} [∀ i, AddCommMonoid (V i)]
    (P : ℕ → ∀ i, V i → Prop) (hP : ∀ n i, P n i 0) (x : ⨁ i, V i)
    (hx : ∀ i, ∃ n₀ : ℕ, ∀ n ≥ n₀, P n i (x i)) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ i, P n i (x i) := by
  classical
  choose N hN using hx
  refine ⟨(DFinsupp.support x).sup N, fun n hn i => ?_⟩
  by_cases hxi : x i = 0
  · rw [hxi]
    exact hP n i
  · exact hN i n (le_trans (Finset.le_sup (DFinsupp.mem_support_iff.2 hxi)) hn)

end DirectSum

namespace QuantumGroup

open Udot (wtDiv)

namespace UdotOver

section WeightFunctor

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X}
  {h : I → X →+ ℤ} {k : Type*} [Field k] {q : kˣ} {M : Type*} [AddCommGroup M] [Module k M]
  (φ : FreeAlgebra k (ℤˣ × I) →ₐ[k] Module.End k M) (V : X → Submodule k M)

/-- A combination of words of weight `ν` maps `V μ` to `V (μ + ν)`, when the letters shift the
subspaces by their weights. -/
theorem rep_apply_mem_of_mem_wtSpan
    (hstep : ∀ (s : ℤˣ × I) (μ : X) (v : M), v ∈ V μ →
      φ (FreeAlgebra.ι k s) v ∈ V (μ + ((s.1 : ℤˣ) : ℤ) • α s.2))
    {ν : X} {a : FreeAlgebra k (ℤˣ × I)} (ha : a ∈ wtSpan α k ν) (μ : X) {v : M}
    (hv : v ∈ V μ) : φ a v ∈ V (μ + ν) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [← hw]
    exact rep_word_apply_mem φ V hstep w μ v hv
  | zero => rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c ha

/-- Evaluation of `U̇ 1_lam` on a vector that the relations kill is additive in the vector. -/
theorem evalFrom_add_vec (lam : X) (v v' : M)
    (hv : ∀ a ∈ relIdeal C α h k q lam, φ a v = 0)
    (hv' : ∀ a ∈ relIdeal C α h k q lam, φ a v' = 0)
    (hvv' : ∀ a ∈ relIdeal C α h k q lam, φ a (v + v') = 0) (y : From C α h k q lam) :
    evalFrom φ lam (v + v') hvv' y = evalFrom φ lam v hv y + evalFrom φ lam v' hv' y := by
  obtain ⟨a, rfl⟩ := mkFrom_surjective C α h k q lam y
  rw [evalFrom_mkFrom, evalFrom_mkFrom, evalFrom_mkFrom, map_add]

/-- Evaluation of `U̇ 1_lam` on a vector that the relations kill commutes with multiplication of the
vector by a scalar. -/
theorem evalFrom_smul_vec (lam : X) (c : k) (v : M)
    (hv : ∀ a ∈ relIdeal C α h k q lam, φ a v = 0)
    (hcv : ∀ a ∈ relIdeal C α h k q lam, φ a (c • v) = 0) (y : From C α h k q lam) :
    evalFrom φ lam (c • v) hcv y = c • evalFrom φ lam v hv y := by
  obtain ⟨a, rfl⟩ := mkFrom_surjective C α h k q lam y
  rw [evalFrom_mkFrom, evalFrom_mkFrom, map_smul]

/-- When the letters shift the subspaces `V μ` by their weights, an element of `1_mu U̇ 1_lam`
evaluated on a vector of `V lam` that the relations kill lies in `V mu`. -/
theorem evalFrom_valₗ_mem
    (hstep : ∀ (s : ℤˣ × I) (μ : X) (v : M), v ∈ V μ →
      φ (FreeAlgebra.ι k s) v ∈ V (μ + ((s.1 : ℤˣ) : ℤ) • α s.2))
    (lam mu : X) (x : Hom C α h k q lam mu) {v : M} (hv : v ∈ V lam)
    (hrel : ∀ a ∈ relIdeal C α h k q lam, φ a v = 0) :
    evalFrom φ lam v hrel (valₗ C α h k q lam mu x) ∈ V mu := by
  obtain ⟨a, rfl⟩ := mk_surjective C α h k q lam mu (mu - lam) (by abel) x
  rw [valₗ_mk, evalFrom_mkFrom]
  have hmem := rep_apply_mem_of_mem_wtSpan φ V hstep a.2 lam hv
  rwa [show lam + (mu - lam) = mu by abel] at hmem

/-- **The action of `U̇` on a weight module.**  Let the letters shift a family of subspaces
`V μ` by their weights, and let the relations of `U̇ 1_lam` kill `V lam` for every `lam`.  Then
an element of `1_mu U̇ 1_lam`, the class of `a`, acts by the linear map `V lam → V mu`,
`v ↦ a v`. -/
noncomputable def weightAct
    (hstep : ∀ (s : ℤˣ × I) (μ : X) (v : M), v ∈ V μ →
      φ (FreeAlgebra.ι k s) v ∈ V (μ + ((s.1 : ℤˣ) : ℤ) • α s.2))
    (hrel : ∀ (lam : X) (v : M), v ∈ V lam → ∀ a ∈ relIdeal C α h k q lam, φ a v = 0)
    (lam mu : X) : Hom C α h k q lam mu →ₗ[k] V lam →ₗ[k] V mu :=
  LinearMap.mk₂ k
    (fun x v => ⟨evalFrom φ lam v.1 (hrel lam v.1 v.2) (valₗ C α h k q lam mu x),
      evalFrom_valₗ_mem φ V hstep lam mu x v.2 (hrel lam v.1 v.2)⟩)
    (fun x x' v => Subtype.ext (by simp only [map_add, Submodule.coe_add]))
    (fun c x v => Subtype.ext (by simp only [map_smul, Submodule.coe_smul]))
    (fun x v v' => Subtype.ext (evalFrom_add_vec φ lam v.1 v'.1 _ _ _ _))
    (fun c x v => Subtype.ext (evalFrom_smul_vec φ lam c v.1 _ _ _))

variable (hstep : ∀ (s : ℤˣ × I) (μ : X) (v : M), v ∈ V μ →
      φ (FreeAlgebra.ι k s) v ∈ V (μ + ((s.1 : ℤˣ) : ℤ) • α s.2))
    (hrel : ∀ (lam : X) (v : M), v ∈ V lam → ∀ a ∈ relIdeal C α h k q lam, φ a v = 0)

/-- The class of `a` acts as `a`. -/
theorem coe_weightAct_mk (lam mu ν : X) (hν : lam + ν = mu) (a : wtSpan α k ν) (v : V lam) :
    ((weightAct φ V hstep hrel lam mu (mk C α h k q lam mu ν hν a) v : V mu) : M) =
      φ a.1 v.1 :=
  rfl

/-- The idempotent `1_lam` acts as the identity of `V lam`. -/
theorem weightAct_one (lam : X) (v : V lam) :
    weightAct φ V hstep hrel lam lam (one C α h k q lam) v = v := by
  apply Subtype.ext
  rw [one_eq_mk, coe_weightAct_mk, map_one, Module.End.one_apply]

/-- A product acts as the composite. -/
theorem weightAct_comp (lam mu nu : X) (x : Hom C α h k q mu nu) (y : Hom C α h k q lam mu)
    (v : V lam) :
    weightAct φ V hstep hrel lam nu (comp C α h k q lam mu nu x y) v =
      weightAct φ V hstep hrel mu nu x (weightAct φ V hstep hrel lam mu y v) := by
  obtain ⟨a, rfl⟩ := mk_surjective C α h k q mu nu (nu - mu) (by abel) x
  obtain ⟨b, rfl⟩ := mk_surjective C α h k q lam mu (mu - lam) (by abel) y
  apply Subtype.ext
  rw [comp_mk, coe_weightAct_mk, coe_weightAct_mk, coe_weightAct_mk, map_mul,
    Module.End.mul_apply]

/-- A product of divided powers acts as the product of the divided powers of the operators. -/
theorem coe_weightAct_divWord (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + wtDiv α w = mu)
    (v : V lam) :
    ((weightAct φ V hstep hrel lam mu (divWord C α h k q w lam mu hw) v : V mu) : M) =
      φ (divWordFree C k q w) v.1 :=
  rfl

/-- A divided power acts as the power of the operator divided by the quantum factorial. -/
theorem coe_weightAct_dividedPower (e : ℤˣ) (i : I) (n : ℕ) (lam mu : X)
    (hw : lam + wtDiv α [(e, i, n)] = mu) (v : V lam) :
    ((weightAct φ V hstep hrel lam mu (divWord C α h k q [(e, i, n)] lam mu hw) v : V mu) : M) =
      Ring.inverse (qFactorial (q ^ C.d i) n) • (φ (FreeAlgebra.ι k (e, i)) ^ n) v.1 := by
  rw [coe_weightAct_divWord, divWordFree_singleton, dividedPowerB, map_smul, map_pow,
    LinearMap.smul_apply]

end WeightFunctor

end UdotOver

namespace AUdotOver

/-- A vector space over `k` regarded as a module over the Laurent polynomials `ℤ[T, T⁻¹]`, with
`T` acting as the unit `q` of `k`. -/
def Restrict (k : Type*) [Field k] (_q : kˣ) (W : Type*) : Type _ :=
  W

section Restrict

variable {k : Type*} [Field k] {q : kˣ} {W : Type*}

/-- A vector of `W` as an element of `Restrict k q W`. -/
def Restrict.mk (w : W) : Restrict k q W :=
  w

/-- The vector of `W` underlying an element of `Restrict k q W`. -/
def Restrict.out (w : Restrict k q W) : W :=
  w

/-- The vector underlying `Restrict.mk w` is `w`. -/
@[simp]
theorem Restrict.out_mk (w : W) : (Restrict.mk w : Restrict k q W).out = w :=
  rfl

/-- An element of `Restrict k q W` is `Restrict.mk` of its underlying vector. -/
@[simp]
theorem Restrict.mk_out (w : Restrict k q W) : Restrict.mk w.out = w :=
  rfl

/-- The map `Restrict.out` is injective. -/
theorem Restrict.out_injective : Function.Injective (Restrict.out : Restrict k q W → W) :=
  fun _ _ h' => h'

variable [AddCommGroup W]

/-- `Restrict k q W` is an additive commutative group, with the structure of `W`. -/
instance : AddCommGroup (Restrict k q W) :=
  inferInstanceAs (AddCommGroup W)

/-- The vector underlying the zero of `Restrict k q W` is zero. -/
@[simp]
theorem Restrict.out_zero : (0 : Restrict k q W).out = 0 :=
  rfl

variable [Module k W]

/-- `Restrict k q W` is a module over `k`, with the structure of `W`. -/
instance : Module k (Restrict k q W) :=
  inferInstanceAs (Module k W)

/-- `Restrict k q W` is a module over the Laurent polynomials `ℤ[T, T⁻¹]`, with `T` acting as the
unit `q` of `k`. -/
noncomputable instance : Module (LaurentPolynomial ℤ) (Restrict k q W) :=
  Module.compHom W (UdotOver.laurentEval k q)

/-- A Laurent polynomial `c` acts on `Restrict k q W` as the scalar `UdotOver.laurentEval k q c`. -/
theorem Restrict.laurent_smul_def (c : LaurentPolynomial ℤ) (w : Restrict k q W) :
    c • w = (UdotOver.laurentEval k q c • w : Restrict k q W) :=
  rfl

end Restrict

section WeightFunctor

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X}
  {h : I → X →+ ℤ} {k : Type*} [Field k] {q : kˣ} {M : Type*} [AddCommGroup M] [Module k M]
  (φ : FreeAlgebra k (ℤˣ × I) →ₐ[k] Module.End k M) (V : X → Submodule k M)
  (hstep : ∀ (s : ℤˣ × I) (μ : X) (v : M), v ∈ V μ →
      φ (FreeAlgebra.ι k s) v ∈ V (μ + ((s.1 : ℤˣ) : ℤ) • α s.2))
  (hrel : ∀ (lam : X) (v : M), v ∈ V lam →
      ∀ a ∈ UdotOver.relIdeal C α h k q lam, φ a v = 0)

/-- **The action of the integral form `AU̇` on a weight module**: the restriction of
`QuantumGroup.UdotOver.weightAct`, with the subspaces `V lam` regarded as modules over the
Laurent polynomials. -/
noncomputable def weightAct (lam mu : X) :
    Hom C α h k q lam mu →ₗ[LaurentPolynomial ℤ]
      Restrict k q (V lam) →ₗ[LaurentPolynomial ℤ] Restrict k q (V mu) :=
  LinearMap.mk₂ (LaurentPolynomial ℤ)
    (fun x v => UdotOver.weightAct φ V hstep hrel lam mu x.1 v)
    (fun x x' v => by
      change UdotOver.weightAct φ V hstep hrel lam mu (x.1 + x'.1) v = _
      rw [map_add]; rfl)
    (fun c x v => by
      change UdotOver.weightAct φ V hstep hrel lam mu (c • x.1) v = _
      rw [laurent_smul_def, map_smul]; rfl)
    (fun x v v' => map_add (UdotOver.weightAct φ V hstep hrel lam mu x.1) v v')
    (fun c x v => map_smul (UdotOver.weightAct φ V hstep hrel lam mu x.1)
      (UdotOver.laurentEval k q c) v)

/-- The action of an element of the integral form on a vector is the action `UdotOver.weightAct` of
its underlying element of `1_mu U̇ 1_lam`. -/
theorem weightAct_apply (lam mu : X) (x : Hom C α h k q lam mu) (v : Restrict k q (V lam)) :
    weightAct φ V hstep hrel lam mu x v = UdotOver.weightAct φ V hstep hrel lam mu x.1 v :=
  rfl

/-- The idempotent `1_lam` of `AU̇` acts as the identity. -/
theorem weightAct_one (lam : X) :
    weightAct φ V hstep hrel lam lam (one C α h k q lam) = LinearMap.id :=
  LinearMap.ext fun v => UdotOver.weightAct_one φ V hstep hrel lam v

/-- A product in `AU̇` acts as the composite. -/
theorem weightAct_comp (lam mu nu : X) (x : Hom C α h k q mu nu) (y : Hom C α h k q lam mu) :
    weightAct φ V hstep hrel lam nu (comp C α h k q lam mu nu x y) =
      (weightAct φ V hstep hrel mu nu x).comp (weightAct φ V hstep hrel lam mu y) :=
  LinearMap.ext fun v => UdotOver.weightAct_comp φ V hstep hrel lam mu nu x.1 y.1 v

/-- A divided power in `AU̇` acts as the power of the operator divided by the quantum
factorial. -/
theorem coe_weightAct_dividedPower (e : ℤˣ) (i : I) (n : ℕ) (lam mu : X)
    (hw : lam + wtDiv α [(e, i, n)] = mu) (v : Restrict k q (V lam)) :
    (weightAct φ V hstep hrel lam mu (divWord C α h k q [(e, i, n)] lam mu hw) v).out.1 =
      Ring.inverse (qFactorial (q ^ C.d i) n) • (φ (FreeAlgebra.ι k (e, i)) ^ n) v.out.1 :=
  UdotOver.coe_weightAct_dividedPower φ V hstep hrel e i n lam mu hw v

end WeightFunctor

end AUdotOver

namespace Ladder

variable {k : Type*} [CommRing k]

/-- The functions on the positions that vanish outside the positions of a set `S` at which the
weight function `ω` takes the value `μ`. -/
def wtSubOn {X : Type*} (ω : ℤ → X) (S : Set ℤ) (μ : X) : Submodule k (ℤ → k) where
  carrier := {f | ∀ m, (ω m ≠ μ ∨ m ∉ S) → f m = 0}
  add_mem' hf hg m hm := by simp [hf m hm, hg m hm]
  zero_mem' _ _ := rfl
  smul_mem' a f hf m hm := by simp [hf m hm]

/-- The function `Pi.single m x` supported at a position `m` of `S` lies in `wtSubOn ω S (ω m)`. -/
theorem single_mem_wtSubOn {X : Type*} (ω : ℤ → X) (S : Set ℤ) {m : ℤ} (hm : m ∈ S) (x : k) :
    Pi.single m x ∈ wtSubOn ω S (ω m) := by
  rintro n (hn | hn)
  · exact Pi.single_eq_of_ne (fun h' => hn (congrArg ω h')) _
  · exact Pi.single_eq_of_ne (fun h' => hn (by rw [h']; exact hm)) _

/-- A function of weight `μ` vanishes if no position of `S` has weight `μ`. -/
theorem eq_zero_of_mem_wtSubOn {X : Type*} (ω : ℤ → X) (S : Set ℤ) {μ : X}
    (hS : ∀ m ∈ S, ω m ≠ μ) {f : ℤ → k} (hf : f ∈ wtSubOn ω S μ) : f = 0 := by
  funext m
  by_cases hm : m ∈ S
  · exact hf m (Or.inl (hS m hm))
  · exact hf m (Or.inr hm)

/-- A function of weight `ω m₀`, for an injective weight function, is a multiple of the delta
function at `m₀`. -/
theorem eq_single_of_mem_wtSubOn {X : Type*} (ω : ℤ → X) (hω : Function.Injective ω)
    (S : Set ℤ) (m₀ : ℤ) {f : ℤ → k} (hf : f ∈ wtSubOn ω S (ω m₀)) :
    f = Pi.single m₀ (f m₀) := by
  funext m
  by_cases hm : m = m₀
  · subst hm
    rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hm]
    exact hf m (Or.inl fun h' => hm (hω h'))

end Ladder

namespace AUdotOver

section Ladder

variable {k : Type*} [Field k] (q : kˣ) (C : CartanDatum (Fin 1)) (c d : ℤ → k) (Λ : ℤ)
  (S : Set ℤ)

/-- In a ladder module whose raising coefficient vanishes at the positions of `S` whose
predecessor is not in `S` and whose lowering coefficient vanishes at the positions of `S` whose
successor is not in `S`, the letters shift the functions supported in `S` by their weights:
`E` by `2` and `F` by `-2`, the delta function at `m` having weight `Λ - 2 m`. -/
theorem ladder_step (hc : ∀ m ∈ S, m - 1 ∉ S → c m = 0) (hd : ∀ m ∈ S, m + 1 ∉ S → d m = 0)
    (s : ℤˣ × Fin 1) (μ : ℤ) (f : ℤ → k)
    (hf : f ∈ Ladder.wtSubOn (fun m : ℤ => Λ - 2 * m) S μ) :
    Ladder.rep c d (FreeAlgebra.ι k s) f ∈
      Ladder.wtSubOn (fun m : ℤ => Λ - 2 * m) S
        (μ + ((s.1 : ℤˣ) : ℤ) • (fun _ : Fin 1 => (2 : ℤ)) s.2) := by
  obtain ⟨e, i⟩ := s
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [Ladder.rep_ι_one]
    intro m hm
    rw [Ladder.eOp_apply]
    by_cases hm1 : m + 1 ∈ S
    · by_cases hmS : m ∈ S
      · rw [hf (m + 1) (Or.inl ?_), mul_zero]
        rcases hm with hm | hm
        · have hm' : Λ - 2 * m ≠ μ + 2 := by simpa using hm
          intro h'
          apply hm'
          simp only at h'
          omega
        · exact absurd hmS hm
      · rw [hc (m + 1) hm1 (by rwa [add_sub_cancel_right]), zero_mul]
    · rw [hf (m + 1) (Or.inr hm1), mul_zero]
  · rw [Ladder.rep_ι_neg_one]
    intro m hm
    rw [Ladder.fOp_apply]
    by_cases hm1 : m - 1 ∈ S
    · by_cases hmS : m ∈ S
      · rw [hf (m - 1) (Or.inl ?_), mul_zero]
        rcases hm with hm | hm
        · have hm' : Λ - 2 * m ≠ μ + -2 := by simpa using hm
          intro h'
          apply hm'
          simp only at h'
          omega
        · exact absurd hmS hm
      · rw [hd (m - 1) hm1 (by rwa [sub_add_cancel]), zero_mul]
    · rw [hf (m - 1) (Or.inr hm1), mul_zero]

/-- In a ladder module of `U̇` in rank one, the relations of `U̇ 1_lam` kill the functions of
weight `lam`. -/
theorem ladder_rel
    (hcd : ∀ m, c (m + 1) * d m - d (m - 1) * c m = qInt (q ^ C.d 0) (Λ - 2 * m))
    (lam : ℤ) (f : ℤ → k) (hf : f ∈ Ladder.wtSubOn (fun m : ℤ => Λ - 2 * m) S lam)
    (a : FreeAlgebra k (ℤˣ × Fin 1))
    (ha : a ∈ UdotOver.relIdeal C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q lam) :
    Ladder.rep c d a f = 0 := by
  have hω : Function.Injective fun m : ℤ => Λ - 2 * m := fun m m' hmm => by
    simp only at hmm
    omega
  by_cases hex : ∃ m₀ : ℤ, Λ - 2 * m₀ = lam
  · obtain ⟨m₀, rfl⟩ := hex
    rw [Ladder.eq_single_of_mem_wtSubOn (fun m : ℤ => Λ - 2 * m) hω S m₀ hf]
    exact UdotOver.rankOne_ladder_apply_eq_zero q C c d Λ hcd m₀ (f m₀) ha
  · rw [Ladder.eq_zero_of_mem_wtSubOn (fun m : ℤ => Λ - 2 * m) S
      (fun m _ hm => hex ⟨m, hm⟩) hf, map_zero]

/-- The divided power `E^(n)` acts on a delta function of a truncated ladder module as the
`n`-th power of the raising operator divided by the quantum factorial. -/
theorem coe_weightAct_ladder_E
    (hcd : ∀ m, c (m + 1) * d m - d (m - 1) * c m = qInt (q ^ C.d 0) (Λ - 2 * m))
    (hc : ∀ m ∈ S, m - 1 ∉ S → c m = 0) (hd : ∀ m ∈ S, m + 1 ∉ S → d m = 0) (n : ℕ)
    (lam mu : ℤ) (hw : lam + wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1), n)] = mu)
    (m : ℤ) (x : k) (hmem : Pi.single m x ∈ Ladder.wtSubOn (fun m : ℤ => Λ - 2 * m) S lam) :
    (weightAct (Ladder.rep c d) (Ladder.wtSubOn (fun m : ℤ => Λ - 2 * m) S)
        (ladder_step c d Λ S hc hd) (ladder_rel q C c d Λ S hcd) lam mu
        (divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q [(1, 0, n)] lam mu hw)
        (Restrict.mk ⟨Pi.single m x, hmem⟩)).out.1 =
      Ring.inverse (qFactorial (q ^ C.d 0) n) •
        Pi.single (m - n) ((∏ j ∈ Finset.range n, c (m - j)) * x) := by
  refine (coe_weightAct_dividedPower (Ladder.rep c d) _ (ladder_step c d Λ S hc hd)
    (ladder_rel q C c d Λ S hcd) 1 0 n lam mu hw _).trans ?_
  rw [Restrict.out_mk, ← map_pow, Ladder.rep_ι_one_pow_single]

/-- The divided power `F^(n)` acts on a delta function of a truncated ladder module as the
`n`-th power of the lowering operator divided by the quantum factorial. -/
theorem coe_weightAct_ladder_F
    (hcd : ∀ m, c (m + 1) * d m - d (m - 1) * c m = qInt (q ^ C.d 0) (Λ - 2 * m))
    (hc : ∀ m ∈ S, m - 1 ∉ S → c m = 0) (hd : ∀ m ∈ S, m + 1 ∉ S → d m = 0) (n : ℕ)
    (lam mu : ℤ)
    (hw : lam + wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((-1 : ℤˣ), (0 : Fin 1), n)] = mu)
    (m : ℤ) (x : k) (hmem : Pi.single m x ∈ Ladder.wtSubOn (fun m : ℤ => Λ - 2 * m) S lam) :
    (weightAct (Ladder.rep c d) (Ladder.wtSubOn (fun m : ℤ => Λ - 2 * m) S)
        (ladder_step c d Λ S hc hd) (ladder_rel q C c d Λ S hcd) lam mu
        (divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q [(-1, 0, n)] lam mu hw)
        (Restrict.mk ⟨Pi.single m x, hmem⟩)).out.1 =
      Ring.inverse (qFactorial (q ^ C.d 0) n) •
        Pi.single (m + n) ((∏ j ∈ Finset.range n, d (m + j)) * x) := by
  refine (coe_weightAct_dividedPower (Ladder.rep c d) _ (ladder_step c d Λ S hc hd)
    (ladder_rel q C c d Λ S hcd) (-1) 0 n lam mu hw _).trans ?_
  rw [Restrict.out_mk, ← map_pow, Ladder.rep_ι_neg_one_pow_single]

/-- `E^(n) δ_m ≠ 0` in a truncated ladder module when none of the coefficients
`c m, …, c (m - n + 1)` vanishes and `q` is not a root of unity. -/
theorem weightAct_ladder_E_ne_zero (hq : ∀ n : ℤ, q ^ n = 1 → n = 0)
    (hcd : ∀ m, c (m + 1) * d m - d (m - 1) * c m = qInt (q ^ C.d 0) (Λ - 2 * m))
    (hc : ∀ m ∈ S, m - 1 ∉ S → c m = 0) (hd : ∀ m ∈ S, m + 1 ∉ S → d m = 0) (n : ℕ)
    (lam mu : ℤ) (hw : lam + wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1), n)] = mu)
    (m : ℤ) (hmem : Pi.single m (1 : k) ∈ Ladder.wtSubOn (fun m : ℤ => Λ - 2 * m) S lam)
    (hcn : ∀ j ∈ Finset.range n, c (m - j) ≠ 0) :
    weightAct (Ladder.rep c d) (Ladder.wtSubOn (fun m : ℤ => Λ - 2 * m) S)
        (ladder_step c d Λ S hc hd) (ladder_rel q C c d Λ S hcd) lam mu
        (divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q [(1, 0, n)] lam mu hw)
        (Restrict.mk ⟨Pi.single m 1, hmem⟩) ≠ 0 := by
  intro h0
  have key := coe_weightAct_ladder_E q C c d Λ S hcd hc hd n lam mu hw m 1 hmem
  rw [h0, Restrict.out_zero, Submodule.coe_zero, mul_one] at key
  have h1 := congrFun key (m - n)
  rw [Pi.zero_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, Ring.inverse_eq_inv'] at h1
  exact mul_ne_zero (inv_ne_zero (qFactorial_ne_zero _ (pow_zpow_eq_one _ hq (C.d_pos 0).ne') n))
    (Finset.prod_ne_zero_iff.2 hcn) h1.symm

/-- `F^(n) δ_m ≠ 0` in a truncated ladder module when none of the coefficients
`d m, …, d (m + n - 1)` vanishes and `q` is not a root of unity. -/
theorem weightAct_ladder_F_ne_zero (hq : ∀ n : ℤ, q ^ n = 1 → n = 0)
    (hcd : ∀ m, c (m + 1) * d m - d (m - 1) * c m = qInt (q ^ C.d 0) (Λ - 2 * m))
    (hc : ∀ m ∈ S, m - 1 ∉ S → c m = 0) (hd : ∀ m ∈ S, m + 1 ∉ S → d m = 0) (n : ℕ)
    (lam mu : ℤ)
    (hw : lam + wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((-1 : ℤˣ), (0 : Fin 1), n)] = mu)
    (m : ℤ) (hmem : Pi.single m (1 : k) ∈ Ladder.wtSubOn (fun m : ℤ => Λ - 2 * m) S lam)
    (hdn : ∀ j ∈ Finset.range n, d (m + j) ≠ 0) :
    weightAct (Ladder.rep c d) (Ladder.wtSubOn (fun m : ℤ => Λ - 2 * m) S)
        (ladder_step c d Λ S hc hd) (ladder_rel q C c d Λ S hcd) lam mu
        (divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q [(-1, 0, n)] lam mu hw)
        (Restrict.mk ⟨Pi.single m 1, hmem⟩) ≠ 0 := by
  intro h0
  have key := coe_weightAct_ladder_F q C c d Λ S hcd hc hd n lam mu hw m 1 hmem
  rw [h0, Restrict.out_zero, Submodule.coe_zero, mul_one] at key
  have h1 := congrFun key (m + n)
  rw [Pi.zero_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, Ring.inverse_eq_inv'] at h1
  exact mul_ne_zero (inv_ne_zero (qFactorial_ne_zero _ (pow_zpow_eq_one _ hq (C.d_pos 0).ne') n))
    (Finset.prod_ne_zero_iff.2 hdn) h1.symm

/-- The module of a weight that no position of `S` has is zero. -/
theorem subsingleton_restrict_wtSubOn {X : Type*} (ω : ℤ → X) {μ : X}
    (hS : ∀ m ∈ S, ω m ≠ μ) : Subsingleton (Restrict k q (Ladder.wtSubOn (k := k) ω S μ)) := by
  refine ⟨fun x y => Restrict.out_injective (Subtype.ext ?_)⟩
  rw [Ladder.eq_zero_of_mem_wtSubOn ω S hS x.out.2, Ladder.eq_zero_of_mem_wtSubOn ω S hS y.out.2]

end Ladder

/-- The weight of `E^(n)` and of `F^(n)` in rank one with simple root `2`: `2 n` and `-2 n`. -/
theorem wtDiv_singleton_rankOne (e : ℤˣ) (i : Fin 1) (n : ℕ) :
    wtDiv (fun _ : Fin 1 => (2 : ℤ)) [(e, i, n)] = (n : ℤ) * (e : ℤ) * 2 := by
  simp [wtDiv]

end AUdotOver

end QuantumGroup
