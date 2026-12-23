/-
Translations of classical observables on Euclidean space.
-/
import Canon.FieldTheory.ConvenientSpace
import Canon.Lemmas.FieldTheory.BV.Convenient.Value
import Canon.Lemmas.FieldTheory.BV.PolyOperator
import Canon.Lemmas.RefinedNotions.LocalConstancy.ApplyFamily
import Canon.Lemmas.RefinedNotions.LocalConstancy.Pushforward

/-!
# Translations of observables

On `ℝⁿ` arrays and sequences of coefficients are moved by translations.  When the projectors of the
bundle are constant, the translate of an observable on `U` is one on the translate of `U`, and
translations respect the product, the unit and, for translation invariant brackets, the
Chevalley–Eilenberg differential.

## Main definitions

* `BVTheory.translateKernel`, `BVTheory.translateJet`: translations of arrays and of coefficients.

## Main results

* `BVTheory.translateJet_mem`: observables go to observables.
* `BVTheory.translateJet_observableMul`, `BVTheory.LInfinityTheory.translateJet_ceDifferential`.
-/

open scoped Manifold ContDiff Topology
open Set MeasureTheory

noncomputable section

namespace BVTheory

variable {n k l : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}
  {v w : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ}

/-- The translate of an array: `v` is added to each of the points. -/
def translateKernel (v : EuclideanSpace ℝ (Fin n)) (s : Kernel E k) : Kernel E k :=
  fun y α => s (fun i => y i + v) α

/-- The translation by `v` of sequences of coefficients. -/
def translateJet (v : EuclideanSpace ℝ (Fin n)) : Jet E →ₗ[ℝ] Jet E where
  toFun O := fun _ s => O _ (translateKernel v s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem translateJet_apply (O : Jet E) (s : Kernel E k) :
    translateJet v O k s = O k (translateKernel v s) :=
  rfl

@[simp]
theorem translateKernel_translateKernel (s : Kernel E k) :
    translateKernel v (translateKernel w s) = translateKernel (v + w) s :=
  funext fun y => funext fun α => by simp [translateKernel, add_assoc]

@[simp]
theorem translateKernel_zero (s : Kernel E k) : translateKernel 0 s = s :=
  funext fun y => funext fun α => by simp [translateKernel]

/-- The translation of the powers of Euclidean space is smooth. -/
theorem contDiff_translate : ContDiff ℝ ∞ fun (y : Fin k → EuclideanSpace ℝ (Fin n)) i => y i + v :=
  contDiff_pi.2 fun i => (contDiff_apply ℝ _ i).add contDiff_const

/-- Translates of smooth arrays are smooth. -/
theorem IsSmoothKernel.translateKernel {s : Kernel E k} (hs : IsSmoothKernel s)
    (v : EuclideanSpace ℝ (Fin n)) : IsSmoothKernel (translateKernel v s) :=
  isSmoothKernel_iff_contDiff.2 (contDiff_pi.2 fun α =>
    (contDiff_pi.1 (isSmoothKernel_iff_contDiff.1 hs) α).comp contDiff_translate)

/-- An array is smooth when a translate is. -/
theorem isSmoothKernel_translateKernel {s : Kernel E k} :
    IsSmoothKernel (translateKernel v s) ↔ IsSmoothKernel s :=
  ⟨fun h => by simpa using h.translateKernel (-v), fun h => h.translateKernel v⟩

/-- The translate of an appended tuple. -/
theorem append_add_const (x : Fin k → EuclideanSpace ℝ (Fin n))
    (y : Fin l → EuclideanSpace ℝ (Fin n)) :
    (fun i => Fin.append x y i + v) = Fin.append (fun i => x i + v) fun i => y i + v :=
  funext fun i => Fin.addCases (fun i => by simp) (fun i => by simp) i

/-- **The translate of an observable** on `U` is an observable on the translate of `U`. -/
theorem translateJet_mem (hE : ∀ x y, E.proj x = E.proj y) {O : Jet E}
    (hO : IsClassicalObservable U d O) :
    IsClassicalObservable ((fun y => y - v) ⁻¹' U) d (translateJet v O) := by
  have e : translateJet v O = pushJet (· + v) 1 O := funext fun k => funext fun s => by
    have h : translateKernel v s = pullKernel (· + v) 1 s := by
      rw [← pullKernel_id (translateKernel v s)]
      rfl
    by_cases hs : IsSmoothKernel s
    · rw [pushJet_apply _ hs, translateJet_apply, h]
    · rw [pushJet_of_not _ hs]
      exact (hO.isDistribution k).apply_of_not_isAdmissible _ fun h =>
        hs (isSmoothKernel_translateKernel.1 h.1)
  rw [e]
  exact pushJet_mem (contDiff_id.add contDiff_const).contMDiff
    (fun a b h => Matrix.one_apply_ne fun h' => h (congrArg E.degree h'))
    (fun x => by rw [one_mul, mul_one, hE]) (fun y hy => by simpa using hy) hO

/-- Translations keep the unit. -/
theorem translateJet_observableOne : translateJet v (observableOne E) = observableOne E := by
  funext k s
  cases k with
  | zero => exact congrFun (congrArg s (Subsingleton.elim _ _)) _
  | succ k => rfl

/-- Functions zero off smooth arrays under translations. -/
theorem onSmooth_translateKernel (F : Functional E k) (s : Kernel E k) :
    onSmooth F (translateKernel v s) = onSmooth (fun s => F (translateKernel v s)) s := by
  by_cases hs : IsSmoothKernel s
  · rw [onSmooth_apply _ hs, onSmooth_apply _ (hs.translateKernel v)]
  · rw [onSmooth_of_not _ hs, onSmooth_of_not _ fun h => hs (isSmoothKernel_translateKernel.1 h)]

/-- **Translations respect the product.** -/
theorem translateJet_observableMul (A B : Jet E) :
    translateJet v (observableMul A B) = observableMul (translateJet v A) (translateJet v B) := by
  funext m s
  rw [translateJet_apply, observableMul, onSmooth_translateKernel, observableMul]
  refine congrFun (onSmooth_congr fun s _ => ?_) s
  simp only [jetMul, Finset.sum_apply, castFunctional, shuffleProduct, tensor, translateJet_apply]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun π _ =>
    congrArg (A _) (funext fun x => funext fun α => ?_)
  refine congrArg (B _) (funext fun y => funext fun β => ?_)
  simp only [translateKernel, reindex, castKernel, ← append_add_const]
  rfl

/-- The translate of a section over the translate of an open set. -/
def SectionOver.translate (a : SectionOver E ((fun y => y - v) ⁻¹' U)) : SectionOver E U where
  degree := a.degree
  kernel := translateKernel v a.kernel
  contMDiffOn := by
    have h : ContMDiff (powModel n a.degree) (powModel n a.degree) ∞
        fun (y : Fin a.degree → EuclideanSpace ℝ (Fin n)) i => y i + v :=
      contMDiff_pow_iff.2 fun i =>
        (contDiff_id.add contDiff_const).contMDiff.comp (contMDiff_pow_apply i)
    refine contMDiffOn_pi_space.2 fun α => (contMDiffOn_pi_space.1 a.contMDiffOn α).comp
      h.contMDiffOn fun x hx i hi => ?_
    simpa using hx i hi

/-- **The pairing of a translate** with a section is that of the observable with the translated
section. -/
theorem observableValue_translateJet (hE : ∀ x y, E.proj x = E.proj y) (hU : IsOpen U) {O : Jet E}
    (hO : IsClassicalObservable U d O) (a : SectionOver E ((fun y => y - v) ⁻¹' U)) :
    observableValue ((fun y => y - v) ⁻¹' U) a (translateJet v O) =
      observableValue U a.translate O := by
  have hV : IsOpen ((fun y => y - v) ⁻¹' U) := hU.preimage (continuous_id.sub continuous_const)
  have h1 := (hO.hasCompactSupportIn a.degree)
  have h2 := (translateJet_mem (v := v) hE hO).hasCompactSupportIn a.degree
  have hc := (contDiff_translate (k := a.degree) (v := v)).continuous
  obtain ⟨t, ht, W, hW, hKW, he⟩ := exists_isSmoothKernel_eqOn a.contMDiffOn hV
    (h2.isCompact_distSupport.union (h1.isCompact_distSupport.image hc))
    (union_subset h2.distSupport_subset (by
      rintro _ ⟨x, hx, rfl⟩ i hi
      simpa using h1.distSupport_subset hx i hi))
  rw [observableValue_eq hV a ((translateJet_mem hE hO).isDistribution _) h2.isCompact_distSupport
      h2.distSupport_subset ht fun x hx => he.eventuallyEq_of_mem (hW.mem_nhds (hKW (.inl hx))),
    observableValue_eq (t := translateKernel v t) hU a.translate (hO.isDistribution _)
      h1.isCompact_distSupport h1.distSupport_subset (ht.translateKernel v) fun x hx => ?_]
  · rfl
  · filter_upwards [hc.continuousAt.preimage_mem_nhds (hW.mem_nhds (hKW (.inr ⟨x, hx, rfl⟩)))]
      with y hy
    exact he hy

/-- Translations take bounded sets of observables to bounded sets. -/
theorem isScalarlyBoundedMap_translateJet (hE : ∀ x y, E.proj x = E.proj y) (hU : IsOpen U) :
    IsScalarlyBoundedMap (observableValue U) (observableValue ((fun y => y - v) ⁻¹' U))
      {O : Jet E | IsClassicalObservable U d O} (translateJet v) := fun B hBS hB a => by
  obtain ⟨c, hc⟩ := hB a.translate
  refine ⟨c, ?_⟩
  rintro _ ⟨O, hO, rfl⟩
  exact (observableValue_translateJet hE hU (hBS hO) a).symm ▸ hc O hO

/-- A translation invariant operator in the first places commutes with translations. -/
theorem applyFirst_translateKernel {B : MultiOp E k}
    (hB : ∀ s, IsSmoothKernel s → ∀ y, B (translateKernel v s) y = B s (y + v))
    {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    applyFirst B (translateKernel v s) = translateKernel v (applyFirst B s) := by
  funext y γ
  refine Eq.trans ?_ (congrFun (hB _ (hs.firstSlice (fun i => y (Fin.natAdd 1 i) + v)
    (γ ∘ Fin.natAdd 1)) (y (Fin.castAdd l 0))) (γ (Fin.castAdd l 0)))
  rw [applyFirst_eq]
  refine congrFun (congrFun (congrArg B (funext fun x => funext fun α => ?_)) _) _
  simp only [firstSlice, translateKernel, append_add_const]
  rfl

/-- **Translations commute with the Chevalley–Eilenberg differential** of translation invariant
brackets. -/
theorem LInfinityTheory.translateJet_ceDifferential
    (T : LInfinityTheory n (EuclideanSpace ℝ (Fin n)))
    (hT : ∀ k s, IsSmoothKernel s →
      ∀ y, T.bracket k (translateKernel v s) y = T.bracket k s (y + v))
    (O : Jet T.bundle) :
    translateJet v (T.ceDifferential O) = T.ceDifferential (translateJet v O) := by
  funext m s
  rw [translateJet_apply, ceDifferential, onSmooth_translateKernel, ceDifferential]
  refine congrFun (onSmooth_congr fun s hs => ?_) s
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun π _ => ?_
  rw [translateJet_apply, ← applyFirst_translateKernel (hT _) ((hs.parity.castKernel _).reindex π)]
  rfl

end BVTheory
