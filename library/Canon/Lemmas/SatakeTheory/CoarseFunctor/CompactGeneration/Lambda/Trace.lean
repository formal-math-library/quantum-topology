/-
The trace of an endomorphism of a vector bundle on a curve on the cohomology.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Restrict
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.CohomologyMap
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Order
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Traces on the cohomology of a vector bundle

The trace of an endomorphism of a vector bundle on a curve on the sections, minus the trace on the
first cohomology.  If the endomorphism acts on the pieces of a filtration by subbundles by integers,
the trace is the sum of these integers with the Euler characteristics of the pieces as weights.

## Main definitions

* `SatakeTheory.CoarseFunctor.Lambda.endomorphisms`: the endomorphisms of a bundle.
* `SatakeTheory.CoarseFunctor.Lambda.eulerTrace`: the trace on the cohomology.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.eulerTrace_eq_sum`
-/

open AlgebraicSet CurveField Module Polynomial SatakeTheory.CoarseFunctor.Point

namespace SatakeTheory.CoarseFunctor.Lambda

section Ring

variable {R A : Type*} [AddCommGroup R] [Ring A]

/-- A telescoping sum over an interval of integers. -/
theorem sum_Ico_sub (f : ℤ → R) {a b : ℤ} (h : a ≤ b) :
    ∑ u ∈ Finset.Ico a b, (f u - f (u + 1)) = f a - f b := by
  induction b, h using Int.leInduction with
  | base => rw [Finset.Ico_self, Finset.sum_empty, sub_self]
  | succ b h ih =>
    rw [← Finset.insert_Ico_right_eq_Ico_add_one h, Finset.sum_insert Finset.right_notMem_Ico, ih]
    abel

/-- **The trace of an element that acts on the pieces of a filtration by integers**, for the
filtration by the images of idempotents. -/
theorem trace_eq_sum_of_forall_mul {t : A →+ R} (ht : ∀ x y, t (x * y) = t (y * x)) {h : A}
    {e : ℤ → A} (he : ∀ u, e u * e (u + 1) = e (u + 1))
    (hh : ∀ u : ℤ, e (u + 1) * ((h - u) * e u) = (h - u) * e u) {a b : ℤ} (hab : a ≤ b)
    (ha : e a = 1) (hb : e b = 0) :
    t h = ∑ u ∈ Finset.Ico a b, u • (t (e u) - t (e (u + 1))) := by
  have h1 := sum_Ico_sub (fun u => t (h * e u)) hab
  rw [ha, mul_one, hb, mul_zero, map_zero, sub_zero] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h2 := congrArg t (hh u)
  rw [ht, mul_assoc, he, sub_mul, sub_mul, map_sub, map_sub, ← zsmul_eq_mul, ← zsmul_eq_mul,
    map_zsmul, map_zsmul] at h2
  rw [smul_sub, sub_eq_sub_iff_sub_eq_sub]
  exact h2.symm

end Ring

section Filtration

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V]

/-- The operators `T - a` for `a` in a list, as a polynomial in `T`. -/
theorem aeval_prod_apply (T : End K V) (l : List ℤ) (v : V) :
    aeval T (l.map fun a : ℤ => (X - C (a : k))).prod v = applyRoots (T : V →+ V) l v := by
  induction l generalizing v with
  | nil => simp [applyRoots]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, mul_comm, map_mul, End.mul_apply, ih]
    simp [applyRoots]

variable [CharZero k]

/-- Products of linear polynomials without common roots are coprime. -/
theorem isCoprime_prod_of_disjoint {l l' : List ℤ} (h : l.Disjoint l') :
    IsCoprime (l.map fun a : ℤ => (X - C (a : k))).prod
      (l'.map fun a : ℤ => (X - C (a : k))).prod := by
  have key : ∀ a : ℤ, a ∉ l' → IsCoprime (X - C (a : k))
      (l'.map fun a : ℤ => (X - C (a : k))).prod := fun a ha => by
    clear h
    induction l' with
    | nil => exact isCoprime_one_right
    | cons b l' ih =>
      rw [List.mem_cons, not_or] at ha
      rw [List.map_cons, List.prod_cons]
      exact (isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.2 (Int.cast_injective.ne ha.1)).isUnit).mul_right (ih ha.2)
  induction l with
  | nil => exact isCoprime_one_left
  | cons a l ih =>
    rw [List.disjoint_cons_left] at h
    rw [List.map_cons, List.prod_cons]
    exact (key a h.1).mul_left (ih h.2)

/-- **The members of a filtration are images of idempotents** that are polynomials in an operator,
if it acts on the pieces by different integers. -/
theorem exists_isProj_aeval {F : ℤ → Submodule K V} (hF : Antitone F) {h : End K V}
    (hh : ∀ u, ∀ v ∈ F u, h v - u • v ∈ F (u + 1)) {a b : ℤ} (ha : F a = ⊤) (hb : F b = ⊥)
    (c : ℤ) : ∃ p : k[X], LinearMap.IsProj (F c) (aeval h p) := by
  obtain ⟨l, hl, h1⟩ := exists_applyRoots_mem (F := fun u => (F u).toAddSubgroup)
    (T := (h : V →+ V)) hh (min_le_right a c)
  obtain ⟨l', hl', h2⟩ := exists_applyRoots_mem (F := fun u => (F u).toAddSubgroup)
    (T := (h : V →+ V)) hh (le_max_right b c)
  obtain ⟨p, q, hpq⟩ := isCoprime_prod_of_disjoint (k := k) (l := l) (l' := l')
    fun x hx hx' => (hl x hx).2.not_ge (hl' x hx').1
  refine ⟨(l.map fun a : ℤ => (X - C (a : k))).prod * p, fun v => ?_, fun v hv => ?_⟩
  · rw [map_mul, End.mul_apply, aeval_prod_apply]
    exact h1 _ (hF (min_le_left a c) (ha ▸ Submodule.mem_top))
  · have h3 : aeval h (l'.map fun a : ℤ => (X - C (a : k))).prod v = 0 := by
      rw [aeval_prod_apply]
      exact (Submodule.mem_bot K).1 (hb ▸ hF (le_max_left b c) (h2 v hv))
    have h4 := DFunLike.congr_fun (congrArg (aeval h) hpq) v
    rwa [map_add, map_mul _ q, LinearMap.add_apply, End.mul_apply, h3, map_zero, add_zero,
      map_one, mul_comm] at h4

end Filtration

section Bundle

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V]

/-- The endomorphisms of a vector bundle. -/
def endomorphisms (L : Place k K → Submodule k V) : Subalgebra k (End K V) where
  carrier := {h | ∀ x, h ∈ homLattice L L x}
  mul_mem' ha hb x v hv := ha x _ (hb x v hv)
  add_mem' ha hb x := add_mem (ha x) (hb x)
  algebraMap_mem' c x _ hv := (L x).smul_mem c hv

variable {L : Place k K → Submodule k V}

variable (L) in
/-- The action on the sections. -/
def onH0 : endomorphisms L →ₐ[k] End k (H0 L) :=
  AlgHom.ofLinearMap
    { toFun h := mapH0 h.1 h.2
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } rfl fun _ _ => rfl

variable (L) in
/-- The action on the first cohomology. -/
def onH1 : endomorphisms L →ₐ[k] End k (H1 L) :=
  AlgHom.ofLinearMap
    { toFun h := mapH1 h.1 h.2
      map_add' _ _ := Submodule.linearMap_qext _ rfl
      map_smul' _ _ := Submodule.linearMap_qext _ rfl } (Submodule.linearMap_qext _ rfl)
    fun _ _ => Submodule.linearMap_qext _ rfl

variable (L) in
/-- The trace on the sections minus the trace on the first cohomology. -/
noncomputable def eulerTrace : endomorphisms L →ₗ[k] k :=
  LinearMap.trace k (H0 L) ∘ₗ (onH0 L).toLinearMap -
    LinearMap.trace k (H1 L) ∘ₗ (onH1 L).toLinearMap

theorem eulerTrace_apply (h : endomorphisms L) : eulerTrace L h =
    LinearMap.trace k (H0 L) (onH0 L h) - LinearMap.trace k (H1 L) (onH1 L h) :=
  rfl

theorem eulerTrace_mul_comm (h h' : endomorphisms L) :
    eulerTrace L (h * h') = eulerTrace L (h' * h) := by
  rw [eulerTrace_apply, eulerTrace_apply, map_mul (onH0 L), map_mul (onH1 L), map_mul (onH0 L),
    map_mul (onH1 L), LinearMap.trace_mul_comm, LinearMap.trace_mul_comm k (onH1 L h)]

variable [IsAlgClosed k] [IsCurveField k K] [FiniteDimensional K V]

/-- **The trace of a projection to a subbundle** is the Euler characteristic of the subbundle. -/
theorem eulerTrace_of_isProj (hL : IsLatticeFamily L) {U : Submodule K V} {e : endomorphisms L}
    (he : LinearMap.IsProj U e.1) : eulerTrace L e = chi (restrict L U) := by
  have := (hL.restrict U).isFiniteFamily.1
  have := (hL.restrict U).isFiniteFamily.2
  have := hL.isFiniteFamily.1
  have := hL.isFiniteFamily.2
  have hf : ∀ x, he.codRestrict ∈ homLattice L (restrict L U) x := e.2
  have hg : ∀ x, U.subtype ∈ homLattice (restrict L U) L x := fun x v hv => hv
  have h0 : onH0 L e = mapH0 U.subtype hg ∘ₗ mapH0 he.codRestrict hf := rfl
  have h1 : onH1 L e = mapH1 U.subtype hg ∘ₗ mapH1 he.codRestrict hf :=
    Submodule.linearMap_qext _ rfl
  have h2 : mapH0 he.codRestrict hf ∘ₗ mapH0 U.subtype hg = LinearMap.id :=
    LinearMap.ext fun v => Subtype.ext (he.codRestrict_apply_cod _)
  have h3 : mapH1 he.codRestrict hf ∘ₗ mapH1 U.subtype hg = LinearMap.id :=
    Submodule.linearMap_qext _ <| LinearMap.ext fun a => congrArg Submodule.Quotient.mk <|
      Subtype.ext <| funext fun x => he.codRestrict_apply_cod _
  rw [eulerTrace_apply, h0, h1, LinearMap.trace_comp_comm' (mapH0 _ hf),
    LinearMap.trace_comp_comm' (mapH1 _ hf), h2, h3, LinearMap.trace_id, LinearMap.trace_id, chi]
  push_cast
  rfl

/-- **The trace of an endomorphism that acts on the pieces of a filtration by integers.** -/
theorem eulerTrace_eq_sum [CharZero k] (hL : IsLatticeFamily L) (h : endomorphisms L)
    {F : ℤ → Submodule K V} (hF : Antitone F) (hh : ∀ u, ∀ v ∈ F u, h.1 v - u • v ∈ F (u + 1))
    {a b : ℤ} (hab : a ≤ b) (ha : F a = ⊤) (hb : F b = ⊥) :
    eulerTrace L h =
      (∑ u ∈ Finset.Ico a b, u * (chi (restrict L (F u)) - chi (restrict L (F (u + 1)))) : ℤ) := by
  choose p hp using exists_isProj_aeval (k := k) hF hh ha hb
  let e (u : ℤ) : endomorphisms L := aeval h (p u)
  have he : ∀ u, LinearMap.IsProj (F u) (e u).1 := fun u => by
    have := hp u
    rwa [← Subalgebra.coe_val (endomorphisms L), aeval_algHom_apply] at this
  have hsucc : ∀ u, F (u + 1) ≤ F u := fun u => hF (by omega)
  have h1 : ∀ u, e u * e (u + 1) = e (u + 1) := fun u => Subtype.ext <| LinearMap.ext fun v =>
    (he u).map_id _ (hsucc u ((he _).map_mem v))
  have h2 : ∀ u : ℤ, e (u + 1) * ((h - u) * e u) = (h - u) * e u := fun u =>
    Subtype.ext <| LinearMap.ext fun v => (he (u + 1)).map_id _ <| by
      have := hh u _ ((he u).map_mem v)
      simpa using this
  have h3 : e a = 1 := Subtype.ext <| LinearMap.ext fun v =>
    (he a).map_id v (ha ▸ Submodule.mem_top)
  have h4 : e b = 0 := Subtype.ext <| LinearMap.ext fun v =>
    (Submodule.mem_bot K).1 (hb ▸ (he _).map_mem v)
  refine (trace_eq_sum_of_forall_mul (t := (eulerTrace L).toAddMonoidHom) eulerTrace_mul_comm h1 h2
    hab h3 h4).trans ?_
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.toAddMonoidHom_coe, eulerTrace_of_isProj hL (he _),
    eulerTrace_of_isProj hL (he _), zsmul_eq_mul]

end Bundle

end SatakeTheory.CoarseFunctor.Lambda
