/-
The first order parts of elements of the De Concini–Kac form on a lattice.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.FormLattice

/-!
# The calculus of first order parts

Let `T` be a lattice over the functions regular at `q` that reduces to the pull-back of a classical
representation `L`.  The first order part of an element of the De Concini–Kac form on `L` is
compatible with sums, multiples and products.  Elements that vanish at `q` have the first order part
zero, and a divided commutator has the commutator as its first order part.

## Main results

* `StatementNotions.AzumayaFibre.FormLattice.red_act`: the form acts on the reduction by its counit.
* `StatementNotions.AzumayaFibre.FormLattice.IsFirstOrder.mul`: the Leibniz rule.
* `StatementNotions.AzumayaFibre.FormLattice.IsFirstOrder.of_mk_eq_zero`: elements that vanish at `q`.
* `StatementNotions.AzumayaFibre.FormLattice.IsFirstOrder.lie`: divided commutators.
-/

open QuantumGroup ReductiveDatum envelopingAlgebra
open ChainFactorization.IsFrobeniusMap (pullFree)

noncomputable section

namespace StatementNotions.AzumayaFibre

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- Induction on the De Concini–Kac form over the regular functions. -/
theorem dckLocalForm_induction {P : Uq.dckLocalForm ℂ G.cartan q → Prop}
    (hs : ∀ s, P (Uq.localSMul s 1)) (hE : ∀ i, P (Uq.localE G.cartan q i))
    (hF : ∀ i, P (Uq.localF G.cartan q i)) (hK : ∀ μ, P (Uq.localK G.cartan q μ))
    (hadd : ∀ u u', P u → P u' → P (u + u')) (hmul : ∀ u u', P u → P u' → P (u * u'))
    (u : Uq.dckLocalForm ℂ G.cartan q) : P u := by
  obtain ⟨u, hu⟩ := u
  have hu' := hu
  rw [Subalgebra.mem_restrictScalars] at hu'
  induction hu' using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨i, rfl⟩ | ⟨μ, rfl⟩) | ⟨i, rfl⟩
    · exact hF i
    · exact hK μ
    · exact hE i
  | algebraMap s =>
    convert hs s using 1
    refine Subtype.ext ?_
    rw [Uq.coe_localSMul]
    exact Algebra.algebraMap_eq_smul_one (A := Uq (RatFunc ℂ) (genericParameter ℂ) _)
      (s : RatFunc ℂ)
  | add x y hx hy h1 h2 => exact hadd ⟨x, hx⟩ ⟨y, hy⟩ (h1 hx) (h2 hy)
  | mul x y hx hy h1 h2 => exact hmul ⟨x, hx⟩ ⟨y, hy⟩ (h1 hx) (h2 hy)

/-- The value at `q` of the counit of the form. -/
theorem evalAt_formCounit (u : Uq.dckLocalForm ℂ G.cartan q) :
    evalAt ℂ (q : ℂ) (formCounit u) = Uq.counitLocal ℂ G.cartan q u :=
  (Uq.counitLocal_eq u rfl).symm

/-- `v - q` vanishes at `q`. -/
theorem evalAt_parameterSub : evalAt ℂ (q : ℂ) (parameterSub q) = 0 :=
  Uq.evalAt_paramSub

/-- The counit is additive. -/
theorem formCounit_add (u u' : Uq.dckLocalForm ℂ G.cartan q) :
    formCounit (u + u') = formCounit u + formCounit u' :=
  Subtype.ext (map_add (Uq.counit _ _ _) _ _)

/-- The counit is multiplicative. -/
theorem formCounit_mul (u u' : Uq.dckLocalForm ℂ G.cartan q) :
    formCounit (u * u') = formCounit u * formCounit u' :=
  Subtype.ext (map_mul (Uq.counit _ _ _) _ _)

/-- The counit is linear. -/
theorem formCounit_localSMul (s : regularAt ℂ (q : ℂ)) (u : Uq.dckLocalForm ℂ G.cartan q) :
    formCounit (Uq.localSMul s u) = s * formCounit u :=
  Subtype.ext (map_smul (Uq.counit _ _ _) (s : RatFunc ℂ) _)

namespace FormLattice

variable {hq : G.IsFrobeniusOrder q} {L : ClassicalRep G ℂ} [Module.Finite ℂ L.V]
  (T : FormLattice hq L)

/-- The reduction is semilinear. -/
theorem red_smul (s : regularAt ℂ (q : ℂ)) (x : T.X.V) :
    T.red (s • x) = evalAt ℂ (q : ℂ) s • T.red x :=
  map_smulₛₗ _ s x

/-- The reduction commutes with the divided powers of `E_i`. -/
theorem red_E (i : I) (r : ℕ) (x : T.X.V) :
    T.red (T.X.ρ (RestrictedUq.E G.latticeDatum _ _ i r) x) =
      L.ρ (G.quantumFrobenius q (RestrictedUq.E G.latticeDatum ℂ q i r)) (T.red x) :=
  T.isReduction.map_rho ⟨_, Uq.dividedPower_E_mem_lusztigForm i r⟩ x

/-- The reduction commutes with the divided powers of `F_i`. -/
theorem red_F (i : I) (r : ℕ) (x : T.X.V) :
    T.red (T.X.ρ (RestrictedUq.F G.latticeDatum _ _ i r) x) =
      L.ρ (G.quantumFrobenius q (RestrictedUq.F G.latticeDatum ℂ q i r)) (T.red x) :=
  T.isReduction.map_rho ⟨_, Uq.dividedPower_F_mem_lusztigForm i r⟩ x

/-- The elements `K_μ` act trivially on the reduction. -/
theorem red_K (μ : Λ →+ ℤ) (x : T.X.V) :
    T.red (T.X.ρ (RestrictedUq.K G.latticeDatum _ _ μ) x) = T.red x :=
  (T.isReduction.map_rho ⟨_, Uq.K_mem_lusztigForm μ⟩ x).trans
    (IsQuantumFrobenius.pullback_K_apply L.ρ (G.quantumFrobenius q) μ (T.red x))

/-- The form acts on the reduction by the counit. -/
theorem red_act (u : Uq.dckLocalForm ℂ G.cartan q) (x : T.X.V) :
    T.red (T.act u x) = Uq.counitLocal ℂ G.cartan q u • T.red x := by
  have hFr := isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq
  induction u using dckLocalForm_induction generalizing x with
  | hs s =>
    rw [T.act_smul, map_one, LinearMap.smul_apply, Module.End.one_apply, red_smul,
      ← Uq.counitSpec_mk, Uq.dckLocalMk_localSMul, map_one, map_smul, map_one, smul_eq_mul, mul_one]
  | hE i =>
    rw [T.act_E, red_E, hFr.map_E_one_eq_zero hq, ← Uq.counitSpec_mk, Uq.dckLocalMk_localE,
      Uq.counitSpec_E, map_zero, LinearMap.zero_apply, zero_smul]
  | hF i =>
    rw [T.act_F, red_F, hFr.map_F_one_eq_zero hq, ← Uq.counitSpec_mk, Uq.dckLocalMk_localF,
      Uq.counitSpec_F, map_zero, LinearMap.zero_apply, zero_smul]
  | hK μ =>
    rw [T.act_K, red_K, ← Uq.counitSpec_mk, Uq.dckLocalMk_localK, Uq.counitSpec_K, one_smul]
  | hadd u u' h h' => rw [map_add, LinearMap.add_apply, map_add, h, h', map_add, add_smul]
  | hmul u u' h h' => rw [map_mul, Module.End.mul_apply, h, h', map_mul, mul_smul]

/-- `v - q` is injective on the lattice. -/
theorem eq_of_smul_eq {x y : T.X.V} (h : parameterSub q • x = parameterSub q • y) : x = y := by
  have := T.free
  exact smul_right_injective T.X.V
    (r := parameterSub q) (fun h0 => Uq.paramSub_ne_zero (congrArg Subtype.val h0)) h

variable {T}

namespace IsFirstOrder

variable {u u' : Uq.dckLocalForm ℂ G.cartan q} {t t' : Module.End ℂ L.V}

/-- The first order part of a sum. -/
theorem add (h : T.IsFirstOrder u t) (h' : T.IsFirstOrder u' t') :
    T.IsFirstOrder (u + u') (t + t') := fun x => by
  obtain ⟨y, hy, hyt⟩ := h x
  obtain ⟨y', hy', hyt'⟩ := h' x
  refine ⟨y + y', ?_, ?_⟩
  · rw [smul_add, ← hy, ← hy', map_add, LinearMap.add_apply, formCounit_add, add_smul]
    abel
  · rw [map_add, hyt, hyt', LinearMap.add_apply]

/-- The first order part of a multiple. -/
theorem smul (h : T.IsFirstOrder u t) (s : regularAt ℂ (q : ℂ)) :
    T.IsFirstOrder (Uq.localSMul s u) (evalAt ℂ (q : ℂ) s • t) := fun x => by
  obtain ⟨y, hy, hyt⟩ := h x
  refine ⟨s • y, ?_, ?_⟩
  · rw [smul_comm, ← hy, T.act_smul, formCounit_localSMul, smul_sub, mul_smul, LinearMap.smul_apply]
  · rw [red_smul, hyt, LinearMap.smul_apply]

/-- The first order part of a product. -/
theorem mul (h : T.IsFirstOrder u t) (h' : T.IsFirstOrder u' t') :
    T.IsFirstOrder (u * u')
      (Uq.counitLocal ℂ G.cartan q u • t' + Uq.counitLocal ℂ G.cartan q u' • t) := fun x => by
  obtain ⟨y, hy, hyt⟩ := h x
  obtain ⟨y', hy', hyt'⟩ := h' x
  refine ⟨T.act u y' + formCounit u' • y, ?_, ?_⟩
  · rw [smul_add, ← map_smul, ← hy', smul_comm, ← hy, map_mul, Module.End.mul_apply, map_sub,
      map_smul, formCounit_mul, smul_sub, mul_smul, smul_comm (formCounit u)]
    abel
  · rw [map_add, red_act, red_smul, hyt, hyt', evalAt_formCounit]
    rfl

/-- Elements that vanish at `q` have the first order part zero. -/
theorem of_mk_eq_zero (h : Uq.dckLocalMk ℂ G.cartan q u = 0) : T.IsFirstOrder u 0 := fun x => by
  obtain ⟨w, hw, hu⟩ := Uq.exists_eq_smul_of_dckLocalMk_eq_zero h
  have hu' : u = Uq.localSMul (parameterSub q) ⟨w, hw⟩ := Subtype.ext hu
  refine ⟨T.act ⟨w, hw⟩ x - formCounit ⟨w, hw⟩ • x, ?_, ?_⟩
  · rw [hu', T.act_smul, formCounit_localSMul, smul_sub, mul_smul, LinearMap.smul_apply]
  · rw [map_sub, red_act, red_smul, evalAt_formCounit, sub_self, LinearMap.zero_apply]

/-- The first order part of a divided commutator is the commutator. -/
theorem lie (h : T.IsFirstOrder u t) (h' : T.IsFirstOrder u' t')
    {w : Uq.dckLocalForm ℂ G.cartan q} (hw : u * u' - u' * u = Uq.localSMul (parameterSub q) w) :
    T.IsFirstOrder w (t * t' - t' * t) := fun x => by
  choose y hy hyt using h
  choose y' hy' hyt' using h'
  have hw0 : formCounit w = 0 := by
    have h := congrArg formCounit (sub_eq_iff_eq_add.1 hw)
    rw [formCounit_add, formCounit_localSMul, formCounit_mul, formCounit_mul, mul_comm,
      right_eq_add] at h
    exact (mul_eq_zero.1 h).resolve_left fun h0 => Uq.paramSub_ne_zero (congrArg Subtype.val h0)
  refine ⟨y (y' x) - y' (y x), ?_, ?_⟩
  · rw [hw0, zero_smul, sub_zero]
    refine T.eq_of_smul_eq ?_
    rw [← LinearMap.smul_apply, ← T.act_smul, ← hw, smul_sub, smul_sub, ← hy, ← hy', smul_sub,
      smul_sub, ← map_smul, ← map_smul, smul_comm _ (formCounit u), smul_comm _ (formCounit u'),
      ← hy, ← hy', map_sub, map_sub, map_sub, map_mul, map_mul, map_smul, map_smul, smul_sub,
      smul_sub, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      smul_comm (formCounit u)]
    abel
  · rw [map_sub, hyt, hyt', hyt', hyt]
    rfl

end IsFirstOrder

end FormLattice

end StatementNotions.AzumayaFibre

end
