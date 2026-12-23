/-
Functionals with logarithmic corners, sorted by the partition of the fields among the points.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.FreePoints.Integrals
import Canon.Lemmas.FieldTheoryResults.BVBFV.PermutationIntegral

/-!
# The partition of the fields among the points

The place of the fields of a term divides them into classes, those which sit at one point.  The
points may be renumbered, so the real part of a functional with logarithmic corners is a sum over
the partitions and degrees, with one real form for each.

## Main definitions

* `QuantisationTheory.BVBFV.classNumber`, `QuantisationTheory.BVBFV.classPlace`: the points of a
  partition.

## Main results

* `QuantisationTheory.BVBFV.exists_partition_kernels`: **one real form for each partition.**

This file contains lemmas and auxiliary definitions only.
-/

open Function MeasureTheory
open scoped Manifold ContDiff ComplexConjugate
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n m d k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}
  {oN : Manifold.Orientation (𝓡 n) N}

/-- The integral of a real form is real. -/
theorem conj_configurationIntegral (F : (Fin 0 → Empty) → (Fin m → N) →
      (Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) → ℝ) :
    conj (configurationIntegral (emptyOrientation n) oN fun x y w => (F x y w : ℂ)) =
      configurationIntegral (emptyOrientation n) oN fun x y w => (F x y w : ℂ) := by
  rw [configurationIntegral]
  split_ifs
  swap
  · exact map_zero _
  refine ((starRingEnd ℂ).toAddMonoidHom.map_finsum_of_injective star_injective _).trans
    (finsum_congr fun ce => ?_)
  refine integral_conj.symm.trans (integral_congr_ae (.of_forall fun u => ?_))
  simp only [configurationIntegrand, ← Complex.ofReal_mul]
  exact Complex.conj_ofReal _

/-- The integral of a form with fields is real. -/
theorem placedValue_im (p : Fin k → Fin m)
    (γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) (c : Fin k → WordKind ι) (q : Fin k → ℕ)
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) : (placedValue oN p γ c q β).im = 0 := by
  refine Complex.conj_eq_iff_im.1 ?_
  rw [placedValue, map_mul, conj_configurationIntegral, map_intCast]

/-- The integral is linear in the form. -/
theorem placedValue_smul (p : Fin k → Fin m) (z : ℝ)
    (γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) (c : Fin k → WordKind ι) (q : Fin k → ℕ)
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    placedValue oN p (z • γ) c q β = z * placedValue oN p γ c q β := by
  rw [placedValue, placedValue, mul_left_comm]
  refine congrArg (_ * ·) (Eq.trans (congrArg (configurationIntegral (emptyOrientation n) oN)
    (funext fun _ => funext fun y => funext fun w => ?_))
      (_root_.BVBFV.configurationIntegral_mul_left _ _ _ _))
  exact (congrArg Complex.ofReal (wedgeValue_smul [] _ z _ _)).trans (Complex.ofReal_mul _ _)

/-- **The points may be renumbered.** -/
theorem placedValue_comp (e : Equiv.Perm (Fin m)) (p : Fin k → Fin m)
    (γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) (c : Fin k → WordKind ι) :
    placedValue (aPart := aPart) oN (e ∘ p) γ c =
      placedValue oN p ((((Equiv.Perm.sign e ^ n : ℤˣ) : ℤ) : ℝ) • pointsPullback e.symm γ) c := by
  funext q β
  rw [placedValue_smul, placedValue, placedValue, mul_left_comm]
  refine congrArg (_ * ·) ?_
  set F : (Fin 0 → Empty) → (Fin m → N) →
      (Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) → ℂ := fun _ y w =>
    (wedgeValue (⟨d, pointsPullback e.symm γ y⟩ :: List.ofFn fun a =>
      (⟨q a, pointForm (p a) (β a).1 y⟩ : HomForm (PowerVector n m)))
        (fun a => (w a).2) : ℂ) with hF
  have hperm := configurationIntegral_permute (emptyOrientation n) oN e F fun x y π w => by
    simp only [F]
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul]
    exact congrArg _ (wedgeValue_comp_perm _ π fun a => (w a).2)
  refine Eq.trans ?_ (hperm.trans ?_)
  · refine (_root_.BVBFV.configurationIntegral_congr fun x y _ _ _ w => ?_).2
    let P : PowerVector n m →L[ℝ] PowerVector n m :=
      ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (e a)
    show _ = (Complex.ofReal (wedgeValue _ (⇑P ∘ fun a => (w a).2)))
    rw [← wedgeValue_map_comp, List.map_cons, List.map_ofFn]
    refine congrArg (fun l : List (HomForm (PowerVector n m)) =>
      Complex.ofReal (wedgeValue l _)) (congrArg₂ List.cons ?_ rfl)
    refine congrArg (Sigma.mk d) (ContinuousAlternatingMap.ext fun z => ?_)
    show γ y z = γ ((y ∘ e) ∘ e.symm) fun b i => z b (e (e.symm i))
    simp [Function.comp_def]
  · rw [Complex.ofReal_intCast]

/-- The points of a form with logarithmic corners may be renumbered. -/
theorem exists_placedValue_comp {m' : ℕ} (e : Fin m ≃ Fin m') (p : Fin k → Fin m)
    {γ : (Fin m' → N) → PowerVector n m' [⋀^Fin d]→L[ℝ] ℝ} (hγ : IsLogForm γ) :
    ∃ δ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ, IsLogForm δ ∧
      ∀ c : Fin k → WordKind ι,
        placedValue (aPart := aPart) oN (e ∘ p) γ c = placedValue oN p δ c := by
  obtain rfl : m = m' := by simpa using Fintype.card_congr e
  exact ⟨_, (hγ.pointsPullback e.symm.injective).smul _, placedValue_comp e p γ⟩

/-- The number of classes of fields that sit at one point. -/
def classNumber (s : Setoid (Fin k)) : ℕ := Nat.card (Quotient s)

/-- The point of each field, for a division of the fields into classes. -/
def classPlace (s : Setoid (Fin k)) (a : Fin k) : Fin (classNumber s) :=
  Finite.equivFin (Quotient s) (Quotient.mk s a)

/-- Fields sit at one point if they are in one class. -/
theorem classPlace_eq_iff {s : Setoid (Fin k)} {a b : Fin k} :
    classPlace s a = classPlace s b ↔ s a b :=
  (Finite.equivFin (Quotient s)).injective.eq_iff.trans Quotient.eq

/-- Every point carries a field. -/
theorem surjective_classPlace (s : Setoid (Fin k)) : Surjective (classPlace s) :=
  (Finite.equivFin (Quotient s)).surjective.comp Quotient.mk_surjective

/-- The places of the fields are those of a partition, up to the numbers of the points. -/
theorem exists_equiv_classPlace {p : Fin k → Fin m} (hp : Surjective p) :
    ∃ e : Fin (classNumber (Setoid.ker p)) ≃ Fin m, e ∘ classPlace (Setoid.ker p) = p :=
  ⟨(Finite.equivFin _).symm.trans (Setoid.quotientKerEquivOfSurjective p hp), funext fun _ =>
    congrArg (Setoid.quotientKerEquivOfSurjective p hp) (Equiv.symm_apply_apply _ _)⟩

/-- There are finitely many partitions. -/
@[reducible] def fintypePartition : Fintype (Setoid (Fin k)) :=
  have : Finite (Setoid (Fin k)) := Finite.of_injective (fun s : Setoid (Fin k) => s.r) fun _ _ h =>
    Setoid.ext fun a b => iff_of_eq (congrFun₂ h a b)
  Fintype.ofFinite _

attribute [local instance] fintypePartition

/-- One form in each degree on the configurations of the classes. -/
abbrev ClassKernel (n : ℕ) (N : Type) (s : Setoid (Fin k)) : Type :=
  ∀ d : ℕ, (Fin (classNumber s) → N) → PowerVector n (classNumber s) [⋀^Fin d]→L[ℝ] ℝ

variable (oN) in
/-- The sum of the integrals of the forms of all degrees with fields at their classes. -/
def classValue {s : Setoid (Fin k)} (K : ClassKernel n N s) (c : Fin k → WordKind ι) :
    FieldFunction n N aPart c := fun q β =>
  ∑ d ∈ Finset.range (classNumber s * n + 1), placedValue oN (classPlace s) (K d) c q β

/-- The integral of the form zero. -/
theorem placedValue_zero (p : Fin k → Fin m) (c : Fin k → WordKind ι) (q : Fin k → ℕ)
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    placedValue oN p (0 : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) c q β = 0 := by
  have h := placedValue_smul (oN := oN) p 0
    (0 : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) c q β
  rwa [smul_zero, Complex.ofReal_zero, zero_mul] at h

/-- On fields of given degrees only the form of the complementary degree counts. -/
theorem classValue_eq {s : Setoid (Fin k)} (K : ClassKernel n N s) (c : Fin k → WordKind ι)
    {q : Fin k → ℕ} (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a)))
    (hd : d + ∑ a, q a = classNumber s * n) :
    classValue oN K c q β = placedValue oN (classPlace s) (K d) c q β :=
  Finset.sum_eq_single_of_mem d (Finset.mem_range.2 (by omega)) fun e _ he =>
    placedValue_eq_zero_of_degree_ne _ _ _ _ _ fun h => he (by omega)

/-- The value of a single form. -/
theorem classValue_single (s : Setoid (Fin k)) (δ : (Fin (classNumber s) → N) →
    PowerVector n (classNumber s) [⋀^Fin d]→L[ℝ] ℝ) (c : Fin k → WordKind ι) (q : Fin k → ℕ)
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    classValue oN (Pi.single d δ) c q β = placedValue oN (classPlace s) δ c q β := by
  by_cases hd : d + ∑ a, q a = classNumber s * n
  · rw [classValue_eq _ _ _ hd, Pi.single_eq_same]
  · rw [placedValue_eq_zero_of_degree_ne _ _ _ _ _ hd]
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases he : e = d
    · subst he
      exact placedValue_eq_zero_of_degree_ne _ _ _ _ _ hd
    · rw [Pi.single_eq_of_ne he]
      exact placedValue_zero _ _ _ _

/-- The value is additive in forms with logarithmic corners. -/
theorem classValue_add {s : Setoid (Fin k)} {K L : ClassKernel n N s} (hK : ∀ d, IsLogForm (K d))
    (hL : ∀ d, IsLogForm (L d)) (c : Fin k → WordKind ι) (q : Fin k → ℕ)
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    classValue oN (K + L) c q β = classValue oN K c q β + classValue oN L c q β := by
  rw [classValue, classValue, classValue, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => congrFun₂ (placedValue_add _ (hK d) (hL d) c) q β

/-- **One real form for each partition** of the fields and each degree. -/
theorem exists_partition_kernels {c : Fin k → WordKind ι} {Φ : FieldFunction n N aPart c}
    (h : IsLogSum oN c Φ) : ∃ K : ∀ s : Setoid (Fin k), ClassKernel n N s,
      (∀ s d, IsLogForm (K s d)) ∧
        ∀ q β, ((Φ q β).re : ℂ) = ∑ s, classValue oN (K s) c q β := by
  classical
  obtain ⟨ts, hts, hv⟩ := h
  simp only [hv]
  clear hv
  induction ts with
  | nil => exact ⟨0, fun _ _ => isLogForm_zero, fun q β => by
      simp only [List.map_nil, List.sum_nil, Complex.zero_re, Complex.ofReal_zero]
      exact (Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun d _ =>
        placedValue_zero _ _ _ _).symm⟩
  | cons t ts ih =>
    obtain ⟨K, hK, hv⟩ := ih fun u hu => hts u (List.mem_cons_of_mem _ hu)
    obtain ⟨e, he⟩ := exists_equiv_classPlace t.surjective_place
    have ht : IsLogForm t.kernel := ⟨(hts t List.mem_cons_self).1, (hts t List.mem_cons_self).2.1⟩
    obtain ⟨δ, hδ, hval⟩ := exists_placedValue_comp (aPart := aPart) (oN := oN) (ι := ι) e
      (classPlace (Setoid.ker t.place)) ht
    rw [he] at hval
    set L : ∀ s : Setoid (Fin k), ClassKernel n N s :=
      Pi.single (Setoid.ker t.place) (Pi.single t.degree (t.weight.re • δ)) with hL
    have hLlog : ∀ s d, IsLogForm (L s d) := fun s d => by
      by_cases hs : s = Setoid.ker t.place
      · subst hs
        rw [hL, Pi.single_eq_same]
        by_cases hd : d = t.degree
        · subst hd
          rw [Pi.single_eq_same]
          exact hδ.smul _
        · rw [Pi.single_eq_of_ne hd]
          exact isLogForm_zero
      · rw [hL, Pi.single_eq_of_ne hs]
        exact isLogForm_zero
    refine ⟨K + L, fun s d => (hK s d).add (hLlog s d), fun q β => ?_⟩
    simp only [List.map_cons, List.sum_cons, Complex.add_re, Complex.ofReal_add, hv, Pi.add_apply,
      classValue_add (hK _) (hLlog _), Finset.sum_add_distrib]
    rw [add_comm]
    refine congrArg (_ + ·) ?_
    rw [Finset.sum_eq_single_of_mem (Setoid.ker t.place) (Finset.mem_univ _) fun s _ hs => ?_, hL,
      Pi.single_eq_same, classValue_single, placedValue_smul, ← hval]
    · have him := placedValue_im (oN := oN) t.place t.kernel c q β
      rw [show t.value oN c q β = t.weight * placedValue oN t.place t.kernel c q β from
        mul_assoc _ _ _, Complex.mul_re, him, mul_zero, sub_zero, Complex.ofReal_mul]
      exact congrArg (_ * ·) (Complex.ext rfl (by simpa using him.symm))
    · rw [hL, Pi.single_eq_of_ne hs]
      exact Finset.sum_eq_zero fun d _ => placedValue_zero _ _ _ _

end QuantisationTheory.BVBFV

end
