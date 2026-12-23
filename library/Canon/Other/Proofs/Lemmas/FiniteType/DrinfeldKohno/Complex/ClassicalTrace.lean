import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FullTwist
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ComplexTaylor
import Mathlib.LinearAlgebra.Trace

/-!
# Traces of words in the braid operators of the associator

A word in the braid operators of the associator on a tensor power and in fixed operators is
holomorphic in the parameter where no block sum is resonant, and its Taylor series at zero is the
same word in the exchanges after the bracketed exchanges of the KZ associator. So its trace on
every subspace that it preserves is a holomorphic function with a known Taylor series.

## Main definitions

* `Canon.FiniteType.KZ.wordOperator`: the value of a word.
* `Canon.FiniteType.KZ.wordSeries`: the series of a word.

## Main results

* `Canon.FiniteType.KZ.commute_diagonal_wordOperator`: words commute with the diagonal action.
* `Canon.FiniteType.KZ.exists_trace_restrict_wordOperator`: the trace on a preserved subspace.
-/

open scoped TensorProduct
open Set
open Canon.LinearExpansion (mat)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Canon.Jet.completeSpace_matrix

noncomputable section

namespace Canon.FiniteType.KZ

universe u

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type u} [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] {n : ℕ} {κ : Type*} {t : g ⊗[ℂ] g}
  {c : κ → Module.End ℂ (⨂[ℂ] _ : Fin (n + 1), V)}

/-- The exchange commutes with the diagonal action. -/
theorem commute_diagonal_exchange (i : Fin (n - 1)) (x : g) :
    Commute (∑ a, placeLie g V a x) (exchange V i) :=
  Commute.symm <| by
    rw [Commute, SemiconjBy, Finset.mul_sum, Finset.sum_mul]
    simp only [placeLie_apply, exchange_mul_placeEnd]
    exact Equiv.sum_comp (Equiv.swap (BraidGroup.left i) (BraidGroup.right i))
      fun a => placeEnd V a (LieModule.toEnd ℂ g V x) * exchange V i

/-- The chords of a symmetric invariant tensor commute with the diagonal action. -/
theorem commute_diagonal_chord (ht : IsQuasitriangularTensor t) (a b : Fin n) (x : g) :
    Commute (∑ a, placeLie g V a x) (chord V t a b) := by
  rw [chord]
  split_ifs with h
  · rw [map_zero]; exact Commute.zero_right _
  · have := ((EnvelopingPower.isInvariant_placeTwo_of_ne ht h) x).map (placeAction g V)
    simpa [placeAction] using this

variable [FiniteDimensional ℂ V] {ℏ : ℂ}

/-- The braid operators of the associator commute with the diagonal action. -/
theorem commute_diagonal_assocBraidFrom (ht : IsQuasitriangularTensor t)
    (hℏ : ℏ ∈ braidDomain V n t) {S : Finset (Fin n)} {i : Fin (n - 1)}
    (hS : BraidGroup.left i ∉ S) (x : g) :
    Commute (∑ a, placeLie g V a x) (assocBraidFrom V t S i ℏ) :=
  commute_assocBraidFrom hℏ hS (commute_diagonal_exchange i x)
    (Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
      commute_diagonal_chord ht a b x)
    (commute_diagonal_chord ht _ _ x)

/-- The value at `ℏ` of a word in the braid operators of the associator and fixed operators. -/
def wordOperator (t : g ⊗[ℂ] g) (c : κ → Module.End ℂ (⨂[ℂ] _ : Fin (n + 1), V))
    (w : List (Fin n ⊕ κ)) (ℏ : ℂ) : Module.End ℂ (⨂[ℂ] _ : Fin (n + 1), V) :=
  (w.map (Sum.elim (fun i => assocBraid (n := n + 1) V t i ℏ) c)).prod

/-- The series of a word, its braid letters read as the exchanges after the bracketed exchanges. -/
def wordSeries (c : κ → Module.End ℂ (⨂[ℂ] _ : Fin (n + 1), V))
    (Φ : (PowerSeries (EnvelopingPower ℂ g 3))ˣ) (E : (PowerSeries (EnvelopingPower ℂ g 2))ˣ)
    (w : List (Fin n ⊕ κ)) : PowerSeries (Module.End ℂ (⨂[ℂ] _ : Fin (n + 1), V)) :=
  (w.map (Sum.elim (fun i => PowerSeries.C (exchange V (n := n + 1) i) *
      seriesAction V (n + 1) (bracketedExchange Φ E (n + 1) i).val)
    fun a => PowerSeries.C (c a))).prod

/-- Words commute with what commutes with the diagonal action and with their letters. -/
theorem commute_diagonal_wordOperator (ht : IsQuasitriangularTensor t)
    (hℏ : ℏ ∈ braidDomain V (n + 1) t) (x : g)
    (hc : ∀ a, Commute (∑ b, placeLie g V b x) (c a)) (w : List (Fin n ⊕ κ)) :
    Commute (∑ b, placeLie g V b x) (wordOperator t c w ℏ) := by
  refine Commute.list_prod_right _ _ fun y hy => ?_
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
  rcases l with i | a
  · exact commute_diagonal_assocBraidFrom ht hℏ (by simp) x
  · exact hc a

/-- A braid letter in matrices is holomorphic on the domain. -/
theorem differentiableOn_mat_assocBraid (i : Fin n) :
    DifferentiableOn ℂ (fun z => mat _ (assocBraid (n := n + 1) V t i z))
      (braidDomain V (n + 1) t) :=
  differentiableOn_assocBraidFrom (by simp)

/-- Words in matrices are holomorphic on the domain. -/
theorem differentiableOn_mat_wordOperator (w : List (Fin n ⊕ κ)) :
    DifferentiableOn ℂ (fun z => mat _ (wordOperator t c w z)) (braidDomain V (n + 1) t) := by
  induction w with
  | nil => simp [wordOperator]
  | cons l w ih =>
    simp only [wordOperator, List.map_cons, List.prod_cons, map_mul] at ih ⊢
    rcases l with i | a
    · exact (differentiableOn_mat_assocBraid i).mul ih
    · exact DifferentiableOn.const_mul ih (mat _ (c a))

/-- The Taylor series of a word is its series. -/
theorem mk_taylor_mat_wordOperator {Φ : (PowerSeries (EnvelopingPower ℂ g 3))ˣ}
    (hΦ : Φ.val = associatorAt t kzSeries) {E : (PowerSeries (EnvelopingPower ℂ g 2))ˣ}
    (hE : E.val = halfExp t) (w : List (Fin n ⊕ κ)) :
    PowerSeries.mk (Jet.taylor fun z => mat _ (wordOperator t c w z)) =
      PowerSeries.map (mat (⨂[ℂ] _ : Fin (n + 1), V)).toAlgHom.toRingHom
        (wordSeries c Φ E w) := by
  have hU := isOpen_braidDomain (V := V) (n := n + 1) (t := t) |>.mem_nhds zero_mem_braidDomain
  induction w with
  | nil => simp [wordOperator, wordSeries, Jet.mk_taylor_const]
  | cons l w ih =>
    have hw := (differentiableOn_mat_wordOperator (t := t) (c := c) w).analyticAt hU
    simp only [wordOperator, wordSeries, List.map_cons, List.prod_cons, map_mul] at ih hw ⊢
    rcases l with i | a
    · simp only [Sum.elim_inl]
      rw [Jet.mk_taylor_mul ((differentiableOn_mat_assocBraid i).analyticAt hU) hw, ih]
      congr 1
      refine PowerSeries.ext fun k => ?_
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_C_mul,
        coeff_seriesAction]
      exact taylor_mat_assocBraid hΦ hE i k
    · simp only [Sum.elim_inr]
      rw [Jet.mk_taylor_mul analyticAt_const hw, ih, Jet.mk_taylor_const, PowerSeries.map_C]
      rfl

variable {Φ : (PowerSeries (EnvelopingPower ℂ g 3))ˣ}
  {E : (PowerSeries (EnvelopingPower ℂ g 2))ˣ}

/-- A linear function of a word is holomorphic on the domain. -/
theorem differentiableOn_linear_wordOperator
    (L : Module.End ℂ (⨂[ℂ] _ : Fin (n + 1), V) →ₗ[ℂ] ℂ) (w : List (Fin n ⊕ κ)) :
    DifferentiableOn ℂ (fun z => L (wordOperator t c w z)) (braidDomain V (n + 1) t) :=
  (differentiableOn_linearMap (L ∘ₗ (mat _).symm.toLinearEquiv.toLinearMap)
    (differentiableOn_mat_wordOperator (t := t) (c := c) w)).congr fun _ _ => by simp

/-- The Taylor coefficients of a linear function of a word are its values on the series. -/
theorem taylor_linear_wordOperator (hΦ : Φ.val = associatorAt t kzSeries)
    (hE : E.val = halfExp t) (L : Module.End ℂ (⨂[ℂ] _ : Fin (n + 1), V) →ₗ[ℂ] ℂ)
    (w : List (Fin n ⊕ κ)) (k : ℕ) :
    Jet.taylor (fun z => L (wordOperator t c w z)) k =
      L (PowerSeries.coeff k (wordSeries c Φ E w)) := by
  let L' := LinearMap.toContinuousLinearMap (L ∘ₗ (mat (⨂[ℂ] _ : Fin (n + 1),
      V)).symm.toLinearEquiv.toLinearMap)
  have hL : ∀ y, L' y = L ((mat _).symm y) := fun _ => rfl
  have hfun : (fun z => L (wordOperator t c w z)) = fun z => L' (mat _ (wordOperator t c w z)) :=
    funext fun z => ((hL _).trans (congrArg L (AlgEquiv.symm_apply_apply (mat _) _))).symm
  have h := congrArg (fun f => PowerSeries.coeff k f)
    (mk_taylor_mat_wordOperator (c := c) hΦ hE w)
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_map] at h
  refine ((congrArg (Jet.taylor · k) hfun).trans (Jet.taylor_clm L'
    ((differentiableOn_mat_wordOperator (t := t) (c := c) w).analyticAt
      (isOpen_braidDomain.mem_nhds zero_mem_braidDomain)) k)).trans ?_
  exact (hL _).trans ((congrArg (fun y => L ((mat _).symm y)) h).trans
    (congrArg L (AlgEquiv.symm_apply_apply (mat _) _)))

/-- On a subspace preserved by a word at every parameter of the domain, the coefficients of its
series preserve the subspace too. -/
theorem coeff_wordSeries_mem (hΦ : Φ.val = associatorAt t kzSeries) (hE : E.val = halfExp t)
    (S : Submodule ℂ (⨂[ℂ] _ : Fin (n + 1), V)) (w : List (Fin n ⊕ κ))
    (h : ∀ z ∈ braidDomain V (n + 1) t, ∀ v ∈ S, wordOperator t c w z v ∈ S) (k : ℕ) :
    ∀ v ∈ S, PowerSeries.coeff k (wordSeries c Φ E w) v ∈ S := fun v hv => by
  refine (Submodule.Quotient.mk_eq_zero S).1 <|
    (Module.forall_dual_apply_eq_zero_iff ℂ (Submodule.Quotient.mk (p := S) _)).1 fun φ => ?_
  have := taylor_linear_wordOperator (c := c) hΦ hE (φ ∘ₗ S.mkQ ∘ₗ LinearMap.applyₗ v) w k
  refine this.symm.trans ?_
  rw [Jet.taylor_congr (g := fun _ => (0 : ℂ)) ?_]
  · simp [Jet.taylor]
  · filter_upwards [(isOpen_braidDomain (V := V) (n := n + 1) (t := t)).mem_nhds
      zero_mem_braidDomain] with z hz
    simp only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero S).2 (h z hz v hv), map_zero]

/-- The trace of a word on a subspace that it preserves is holomorphic on the domain, with the
traces of the coefficients of its series as Taylor coefficients. -/
theorem exists_trace_restrict_wordOperator (hΦ : Φ.val = associatorAt t kzSeries)
    (hE : E.val = halfExp t) (S : Submodule ℂ (⨂[ℂ] _ : Fin (n + 1), V))
    (w : List (Fin n ⊕ κ)) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (braidDomain V (n + 1) t) ∧
      (∀ z (h : ∀ v ∈ S, wordOperator t c w z v ∈ S),
        f z = LinearMap.trace ℂ S ((wordOperator t c w z).restrict h)) ∧
      ∀ k (h : ∀ v ∈ S, PowerSeries.coeff k (wordSeries c Φ E w) v ∈ S),
        Jet.taylor f k =
          LinearMap.trace ℂ S ((PowerSeries.coeff k (wordSeries c Φ E w)).restrict h) := by
  obtain ⟨q, hq⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let L : Module.End ℂ (⨂[ℂ] _ : Fin (n + 1), V) →ₗ[ℂ] ℂ := LinearMap.trace ℂ S ∘ₗ
    LinearMap.llcomp ℂ S (⨂[ℂ] _ : Fin (n + 1), V) S q ∘ₗ LinearMap.lcomp ℂ _ S.subtype
  have hres : ∀ (f : Module.End ℂ (⨂[ℂ] _ : Fin (n + 1), V)) (h : ∀ v ∈ S, f v ∈ S),
      L f = LinearMap.trace ℂ S (f.restrict h) := fun f h => by
    refine congrArg (LinearMap.trace ℂ S) (LinearMap.ext fun v => ?_)
    exact LinearMap.congr_fun hq (f.restrict h v)
  exact ⟨fun z => L (wordOperator t c w z), differentiableOn_linear_wordOperator L w,
    fun z h => hres _ h, fun k h => (taylor_linear_wordOperator hΦ hE L w k).trans (hres _ h)⟩

end Canon.FiniteType.KZ
