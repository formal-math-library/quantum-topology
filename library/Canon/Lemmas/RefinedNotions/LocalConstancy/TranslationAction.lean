/-
The natural action of translations on the classical observables of a translation invariant theory.
-/
import Canon.FieldTheory.TranslationAction
import Canon.Lemmas.FieldTheory.BV.ObservableFactorization
import Canon.Lemmas.RefinedNotions.LocalConstancy.ElementDerivation
import Canon.Lemmas.RefinedNotions.LocalConstancy.LocalRepresentative
import Canon.Lemmas.RefinedNotions.LocalConstancy.Partial
import Canon.Lemmas.RefinedNotions.LocalConstancy.ValueProbe

/-!
# Translations act on the observables of a translation invariant theory

For a theory on `ℝⁿ` with a trivial bundle and translation invariant brackets the translations of
observables are a smooth action on the prefactorization algebra of classical observables, with the
derivatives of the fields as infinitesimal translations.

## Main results

* `BVTheory.LInfinityTheory.exists_translationAction`
-/

open TopologicalSpace CategoryTheory PrefactorizationAlgebra Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace PrefactorizationAlgebra

variable {R : Type*} [CommRing R] {X : Type*} [TopologicalSpace X] {V : Type*} [AddCommGroup V]
  [Module R V] {F : PrefactorizationAlgebra R X} {e : ∀ U p, (F.obj U).X p →ₗ[R] V}
  {S : Opens X → ℤ → Set V} {one : V} {mul : V → V → V} {d : V → V}

/-- Products of several elements are the products of the elements of the module. -/
theorem IsAlgebraOfElements.map_prod (hF : F.IsAlgebraOfElements e S one mul d) {k : ℕ}
    (U : Fin k → Opens X) {W : Opens X} (hU : ∀ i, U i ≤ W)
    (h : Pairwise fun i j => Disjoint (U i) (U j)) {p : Fin k → ℤ} {r : ℤ} (hr : ∑ i, p i = r)
    (a : ∀ i, (F.obj (U i)).X (p i)) :
    e W r (F.prod U hU h hr a) = (List.ofFn fun i => e (U i) (p i) (a i)).foldr mul one := by
  induction k generalizing W r with
  | zero =>
    obtain rfl : (0 : ℤ) = r := by simpa using hr
    have hone : ((F.obj ⊥).XIsoOfEq (rfl : (0 : ℤ) = 0)).hom F.one = F.one := by simp
    simp only [PrefactorizationAlgebra.prod, List.ofFn_zero, List.foldr_nil]
    rw [hF.map_extend, hone, hF.map_one]
  | succ k ih =>
    simp only [PrefactorizationAlgebra.prod, List.ofFn_succ, List.foldr_cons]
    rw [hF.map_mul]
    exact congrArg (mul _) (ih _ _ _ _ _)

end PrefactorizationAlgebra

namespace BVTheory

variable {n : ℕ}

section Derivative

variable {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n)}

/-- The derivative of a field at a point has support in that point. -/
theorem exists_compact_partialFamily (v : EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) : ∃ C ⊆ U, IsCompact C ∧ ∀ z c,
      distSupport (evalFunctional (partialFamily v k : MultiOp E k) z c) ⊆
        univ.pi fun _ => insert z C := by
  rcases eq_or_ne k 1 with rfl | hk
  · exact (isPolyDifferentialOperator_partialFamily_one v).exists_compact
  · refine ⟨∅, empty_subset U, isCompact_empty, fun z c => ?_⟩
    have h : evalFunctional (partialFamily v k : MultiOp E k) z c = 0 := funext fun s => by
      have h0 : (partialFamily v k : MultiOp E k) = 0 := by
        rcases k with _ | _ | k
        exacts [rfl, absurd rfl hk, rfl]
      by_cases hs : IsSmoothKernel s
      · simp [evalFunctional, onSmooth_apply _ hs, h0]
      · simp [evalFunctional, onSmooth_of_not _ hs]
    rw [h, distSupport_zero]
    exact empty_subset _

/-- **The derivative of the translates of an observable** along a line. -/
theorem hasJetDeriv_translateJet {U : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ} {O : Jet E}
    (hO : IsClassicalObservable U d O) (w : EuclideanSpace ℝ (Fin n)) :
    HasJetDeriv (fun t => translateJet (w + t • v) O)
      fun t => translateJet (w + t • v) (coderivation 0 (partialFamily v) O) := by
  intro m s hs t
  have hs' := isSmoothKernel_iff_contDiff.1 hs
  simp only [translateJet_apply]
  rw [coderivation_partialFamily v hO (hs.translateKernel _)]
  refine ((hO.isDistribution m).hasDerivAt_apply
    (hO.hasCompactSupportIn m).isCompact_distSupport
    (σ := fun t : ℝ => translateKernel (w + t • v) s) ?_ t).congr_deriv
    (congrArg (O m) (funext fun y => funext fun α => ?_))
  · exact hs'.comp (contDiff_pi.2 fun i => ((contDiff_apply ℝ _ i).comp contDiff_snd).add
      (contDiff_const.add (contDiff_fst.smul contDiff_const)))
  · rw [(hs.translateKernel _).fderiv_apply]
    have hα : Differentiable ℝ fun z => s z α := (contDiff_pi.1 hs' α).differentiable (by simp)
    have h1 : HasDerivAt (fun (t : ℝ) (i : Fin m) => y i + (w + t • v)) (fun _ => v) t :=
      hasDerivAt_pi.2 fun i => by
        simpa using (((hasDerivAt_id t).smul_const v).const_add w).const_add (y i)
    have h2 : HasFDerivAt (fun (z : Fin m → EuclideanSpace ℝ (Fin n)) i => z i + (w + t • v))
        (ContinuousLinearMap.id ℝ (Fin m → EuclideanSpace ℝ (Fin n))) y :=
      hasFDerivAt_pi'.2 fun i => by
        simpa using (hasFDerivAt_apply (𝕜 := ℝ) i y).add_const (w + t • v)
    refine ((hα _).hasFDerivAt.comp_hasDerivAt t h1).deriv.trans ?_
    exact (congrArg (fun L => L fun _ => v) ((hα _).hasFDerivAt.comp y h2).fderiv).symm

/-- At time zero the translates along a line are the observable itself. -/
theorem translateJet_zero_add_smul (O : Jet E) :
    translateJet ((0 : EuclideanSpace ℝ (Fin n)) + (0 : ℝ) • v) O = O :=
  funext fun k => funext fun s => by simp

/-- Infinitesimal translations respect the coefficients up to a degree. -/
theorem coderivation_partialFamily_truncateJet {U : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ}
    {O : Jet E} (hO : IsClassicalObservable U d O) {m : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsClassicalObservable C d (truncateJet m O)) :
    coderivation 0 (partialFamily v) (truncateJet m O) =
      truncateJet m (coderivation 0 (partialFamily v) O) := by
  funext l s
  by_cases hs : IsSmoothKernel s
  · rw [coderivation_partialFamily v hC hs]
    by_cases hl : l ≤ m
    · rw [truncateJet_of_le hl, truncateJet_of_le hl, coderivation_partialFamily v hO hs]
    · simp [truncateJet, hl]
  · by_cases hl : l ≤ m
    · rw [truncateJet_of_le hl]
      simp [coderivation, onSmooth_of_not _ hs]
    · simp [coderivation, onSmooth_of_not _ hs, truncateJet, hl]

/-- Infinitesimal translations of observables are observables. -/
theorem coderivation_partialFamily_mem (hE : ∀ x, E.proj x = 1)
    {U : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ} {O : Jet E} (hO : IsClassicalObservable U d O) :
    IsClassicalObservable U d (coderivation 0 (partialFamily v) O) := by
  simpa using coderivation_mem (isInsertion_partialFamily v hE)
    (exists_compact_partialFamily v U) hO

/-- Infinitesimal translations commute with one another. -/
theorem coderivation_partialFamily_comm (hE : ∀ x, E.proj x = 1)
    (v w : EuclideanSpace ℝ (Fin n)) {U : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ} {O : Jet E}
    (hO : IsClassicalObservable U d O) :
    coderivation 0 (partialFamily v) (coderivation 0 (partialFamily w) O) =
      coderivation 0 (partialFamily w) (coderivation 0 (partialFamily v) O) := by
  funext m s
  by_cases hs : IsSmoothKernel s
  · have hE' : ∀ x y, E.proj x = E.proj y := fun x y => by rw [hE, hE]
    have hw : IsSmoothKernel fun y => fderiv ℝ s y fun _ => w :=
      isSmoothKernel_iff_contDiff.2 (((isSmoothKernel_iff_contDiff.1 hs).fderiv_right
        (m := ∞) (by simp)).clm_apply contDiff_const)
    have h1 := hasJetDeriv_translateJet (v := v) (coderivation_partialFamily_mem (v := w) hE hO)
      0 m s hs 0
    have h2 := hasJetDeriv_translateJet (v := v) hO 0 m _ hw 0
    simp only [translateJet_zero_add_smul] at h1 h2
    rw [coderivation_partialFamily w (coderivation_partialFamily_mem hE hO) hs]
    refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
    simp only [translateJet_apply]
    rw [coderivation_partialFamily w hO (hs.translateKernel _)]
    refine congrArg (O m) (funext fun y => ?_)
    exact congrArg (fun L => L fun _ => w) (fderiv_comp_add_right (𝕜 := ℝ) (f := s)
      (fun _ => 0 + t • v) (x := y))
  · simp [coderivation, onSmooth_of_not _ hs]

/-- Translations respect the coefficients up to a degree. -/
theorem translateJet_truncateJet (m : ℕ) (O : Jet E) :
    translateJet v (truncateJet m O) = truncateJet m (translateJet v O) := by
  funext l s
  by_cases hl : l ≤ m <;> simp [truncateJet, hl]

/-- **Products of translated observables depend smoothly on the translations**, with the
infinitesimal translations of the factors as derivatives. -/
theorem contDiffAt_observableValue_jetProd (hE : ∀ x, E.proj x = 1) {k : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (a : SectionOver E W)
    {U : Fin k → Set (EuclideanSpace ℝ (Fin n))} {p : Fin k → ℤ} {O : Fin k → Jet E}
    (hO : ∀ j, IsClassicalObservable (U j) (p j) (O j)) {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (h : ∀ j, ∀ y ∈ U j, y + x j ∈ W) :
    ContDiffAt ℝ ∞ (fun x => observableValue W a (jetProd fun j => translateJet (x j) (O j))) x ∧
      ∀ j v, fderiv ℝ (fun x => observableValue W a (jetProd fun j => translateJet (x j) (O j))) x
        (Pi.single j v) = observableValue W a (jetProd fun l => translateJet (x l)
          (Function.update O j (coderivation 0 (partialFamily v) (O j)) l)) := by
  have hE' : ∀ x y, E.proj x = E.proj y := fun x y => by rw [hE, hE]
  choose C hCU hC hCO using fun j => exists_compact_truncateJet (hO j) a.degree
  obtain ⟨t, ht, hrep⟩ := exists_representative_jetProd hE' hW a hC fun j y hy => h j y (hCU j hy)
  have hcut : ∀ (O : Fin k → Jet E) (x : Fin k → EuclideanSpace ℝ (Fin n)),
      observableValue W a (jetProd fun j => translateJet (x j) (O j)) =
        observableValue W a (jetProd fun j => translateJet (x j) (truncateJet a.degree (O j))) :=
    fun O x => observableValue_congr (by
      simp only [translateJet_truncateJet]
      exact (jetProd_truncateJet _ le_rfl).symm)
  have hG : (fun x => observableValue W a (jetProd fun j => translateJet (x j) (O j))) =ᶠ[𝓝 x]
      fun x => jetProd (fun j => translateJet (x j) (truncateJet a.degree (O j))) a.degree t :=
    hrep.mono fun y hy => (hcut O y).trans (hy _ p hCO)
  have hd : ∀ j l, IsDistribution (truncateJet a.degree (O j) l) := fun j => (hCO j).isDistribution
  have hc : ∀ j l, IsCompact (distSupport (truncateJet a.degree (O j) l)) := fun j l =>
    ((hCO j).hasCompactSupportIn l).isCompact_distSupport
  have hs : ContDiff ℝ ∞ fun x : Fin k → EuclideanSpace ℝ (Fin n) =>
      jetProd (fun j => translateJet (x j) (truncateJet a.degree (O j))) a.degree t :=
    (isSmoothJetFamily_jetProd (fun j => isSmoothJetFamily_translateJet (hd j) (hc j)
      (contDiff_apply ℝ (EuclideanSpace ℝ (Fin n)) j)) a.degree ℝ (fun _ => t)
        ((isSmoothKernel_iff_contDiff.1 ht).comp contDiff_snd)).comp
      (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))
  refine ⟨hs.contDiffAt.congr_of_eventuallyEq hG, fun j v => ?_⟩
  have hm := fun l => translateJet_mem (v := x l) hE' (hCO l)
  have h1 := hasJetDeriv_jetProd (fun l => (hm l).isDistribution)
    (fun l i => ((hm l).hasCompactSupportIn i).isCompact_distSupport) j
    (isSmoothJetFamily_translateJet (hd j) (hc j) (L := fun s : ℝ => x j + s • v)
      (contDiff_const.add (contDiff_id.smul contDiff_const)))
    (hasJetDeriv_translateJet (hCO j) (x j)) a.degree t ht 0
  have h2 := (hs.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (Pi.single j v)
  have h3 : ∀ (B : Fin k → Jet E) (s : ℝ), (fun l => translateJet
      ((x + s • (Pi.single j v : Fin k → EuclideanSpace ℝ (Fin n))) l) (B l)) =
        Function.update (fun l => translateJet (x l) (B l)) j (translateJet (x j + s • v) (B j)) :=
    fun B s => funext fun l => by
      rcases eq_or_ne l j with rfl | hl
      · simp
      · simp [hl]
  rw [hG.fderiv_eq]
  unfold HasLineDerivAt at h2
  simp only [h3] at h2
  rw [h2.unique h1, hcut, hrep.self_of_nhds _ p fun l => ?_]
  · refine congrFun (congrFun (congrArg jetProd (funext fun l => ?_)) _) t
    rcases eq_or_ne l j with rfl | hl
    · simp [coderivation_partialFamily_truncateJet (hO l) (hCO l)]
    · simp [hl]
  · rcases eq_or_ne l j with rfl | hl
    · rw [Function.update_self, ← coderivation_partialFamily_truncateJet (hO l) (hCO l)]
      exact coderivation_partialFamily_mem hE (hCO l)
    · rw [Function.update_of_ne hl]
      exact hCO l

end Derivative

namespace LInfinityTheory

variable {T : LInfinityTheory n (EuclideanSpace ℝ (Fin n))}

/-- Infinitesimal translations commute with the Chevalley–Eilenberg differential of translation
invariant brackets. -/
theorem coderivation_partialFamily_ceDifferential
    (hT : ∀ v k s, IsSmoothKernel s →
      ∀ y, T.bracket k (translateKernel v s) y = T.bracket k s (y + v))
    (v : EuclideanSpace ℝ (Fin n)) {U : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ}
    {O : Jet T.bundle} (hO : IsClassicalObservable U d O) :
    coderivation 0 (partialFamily v) (T.ceDifferential O) =
      T.ceDifferential (coderivation 0 (partialFamily v) O) := by
  funext m s
  by_cases hs : IsSmoothKernel s
  · have h1 := hasJetDeriv_translateJet (v := v) (T.ceDifferential_mem hO) 0 m s hs 0
    have h2 : HasDerivAt (fun t : ℝ => T.ceDifferential (translateJet (0 + t • v) O) m s)
        (T.ceDifferential (translateJet ((0 : EuclideanSpace ℝ (Fin n)) + (0 : ℝ) • v)
          (coderivation 0 (partialFamily v) O)) m s) 0 := by
      simp only [T.ceDifferential_apply _ hs]
      exact HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun π _ =>
        hasJetDeriv_translateJet hO 0 _ _
          (T.isSmoothKernel_ceArray (Finset.mem_antidiagonal.mp p.2) π hs) 0
    simp only [T.translateJet_ceDifferential (hT _)] at h1
    rw [translateJet_zero_add_smul] at h1 h2
    exact h1.unique h2
  · simp [coderivation, LInfinityTheory.ceDifferential, onSmooth_of_not _ hs]

variable {F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))}
  {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle}

/-- **Translations act on the observables of a translation invariant theory**, with the derivatives
of the fields as infinitesimal translations. -/
theorem exists_translationAction (hE : ∀ x, T.bundle.proj x = 1)
    (hT : ∀ v k s, IsSmoothKernel s →
      ∀ y, T.bracket k (translateKernel v s) y = T.bracket k s (y + v))
    (hF : T.IsObservablesAlgebra F e) :
    ∃ τ : F.TranslationAction fun U p =>
        {φ | ∃ s, φ = fun a => observableValue (U : Set (EuclideanSpace ℝ (Fin n))) s (e U p a)},
      ∀ i U p a, e U p ((τ.deriv i).app U (add_zero p) a) =
        coderivation 0 (partialFamily (EuclideanSpace.single i 1)) (e U p a) := by
  have hE' : ∀ x y, T.bundle.proj x = T.bundle.proj y := fun x y => by rw [hE, hE]
  have hmem : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) p a,
      IsClassicalObservable (U : Set (EuclideanSpace ℝ (Fin n))) p (e U p a) :=
    fun U p a => hF.apply_mem a
  -- translations
  have htmem : ∀ {x U V} (_ : translateOpens x U = V) p, ∀ O ∈ T.observables U p,
      translateJet x O ∈ T.observables V p := by
    rintro x U _ rfl p O hO
    exact translateJet_mem hE' hO
  let tr : ∀ {x U V} (_ : translateOpens x U = V), F.obj U ⟶ F.obj V := fun {x U V} h =>
    hF.chainMap (translateJet x) (htmem h) fun p O _ => T.translateJet_ceDifferential (hT x) O
  have htr : ∀ {x U V} (h : translateOpens x U = V) p a,
      e V p ((tr h).f p a) = translateJet x (e U p a) := fun h p a =>
    hF.apply_chainMap _ (htmem h) _ p a
  -- infinitesimal translations
  let P : Fin n → (k : ℕ) → MultiOp T.bundle k := fun i => partialFamily (EuclideanSpace.single i 1)
  have hP : ∀ i k, IsInsertion 0 (P i k) := fun i => isInsertion_partialFamily _ hE
  have hPU : ∀ i (U : Set (EuclideanSpace ℝ (Fin n))) k, ∃ C ⊆ U, IsCompact C ∧ ∀ z c,
      distSupport (evalFunctional (P i k) z c) ⊆ univ.pi fun _ => insert z C := fun i =>
    exists_compact_partialFamily _
  let der : Fin n → F.Derivation 0 := fun i => hF.derivation 0 (coderivationLinear 0 (P i))
    (fun U p O hO => coderivation_mem (hP i) (hPU i U) hO)
    fun U p q A hA B hB => coderivation_observableMul (hP i) (hPU i U) hA hB
  have hder : ∀ i (U : Opens (EuclideanSpace ℝ (Fin n))) {p q : ℤ} (h : p + 0 = q) a,
      e U q ((der i).app U h a) = coderivation 0 (P i) (e U p a) :=
    fun i U p q h a => hF.apply_derivation 0 _ _ _ U h a
  have hhom : ∀ {U V : Opens (EuclideanSpace ℝ (Fin n))} {f g : F.obj U ⟶ F.obj V},
      (∀ p a, e V p (f.f p a) = e V p (g.f p a)) → f = g := fun h =>
    HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext (LinearMap.ext fun a =>
      hF.injective _ p (h p a))
  refine ⟨{
    isConvenientOn := isConvenientOn_valueProbe hF
    isScalarlyBoundedMap_d := fun U p q => ?_
    isScalarlyBounded_mul := fun {U V W} hU hV hd {p q r} hr A B hA hB => ?_
    translate := tr
    isScalarlyBoundedMap_translate := fun {x U V} h p => ?_
    translate_zero := fun h => hhom fun p a => ?_
    translate_add := fun h h' h'' => hhom fun p a => ?_
    translate_extend := fun h h' hU hV => hhom fun p a => ?_
    translate_mul := fun hx hy hz hU hV hd hU' hV' hd' p q r hr a b => hF.injective _ r ?_
    translate_one := fun h => hF.injective _ 0 ?_
    deriv := der
    isScalarlyBoundedMap_deriv := fun i U p => ?_
    deriv_d := fun i U p a => hF.injective _ _ ?_
    deriv_comm := fun i j U p a => hF.injective _ _ ?_
    smooth := fun {k} U W {p r} hr a φ hφ => ?_ }, fun i U p a => hder i U _ a⟩
  · rcases eq_or_ne (p + 1) q with rfl | hpq
    · exact isScalarlyBoundedMap_valueProbe (hmem U p) (hF.map_d U p)
        (T.isScalarlyBoundedMap_ceDifferential U.isOpen)
    · rw [(F.obj U).shape p q hpq]
      rintro B - - ⟨_, s, rfl⟩
      refine ⟨0, ?_⟩
      rintro _ ⟨a, -, rfl⟩
      refine (congrArg abs (observableValue_of_coeff_eq_zero ?_)).trans_le abs_zero.le
      simp
  · have h1 := isScalarlyBoundedMap_id U.isOpen W.isOpen hU (e U p '' A)
      (by rintro _ ⟨a, -, rfl⟩; exact hmem U p a) (isScalarlyBounded_valueProbe.1 hA)
    have h2 := isScalarlyBoundedMap_id V.isOpen W.isOpen hV (e V q '' B)
      (by rintro _ ⟨a, -, rfl⟩; exact hmem V q a) (isScalarlyBounded_valueProbe.1 hB)
    rw [image_id] at h1 h2
    have h3 := isScalarlyBounded_image2_observableMul W.isOpen
      (by rintro _ ⟨a, -, rfl⟩; exact hF.elements_mono hU p (hmem U p a))
      (by rintro _ ⟨a, -, rfl⟩; exact hF.elements_mono hV q (hmem V q a)) h1 h2
    refine isScalarlyBounded_valueProbe.2 ?_
    rw [image2_image_left, image2_image_right] at h3
    simpa only [image_image2, hF.map_mul] using h3
  · subst h
    exact isScalarlyBoundedMap_valueProbe (hmem U p) (htr rfl p)
      (isScalarlyBoundedMap_translateJet hE' U.isOpen)
  · rw [htr h]
    exact funext fun k => funext fun s => by simp
  · refine (htr h' p ((tr h).f p a)).trans ?_
    rw [htr h, htr h'']
    exact funext fun k => funext fun s => by simp
  · refine (hF.map_extend hV p _).trans ((htr h p a).trans ?_)
    exact ((htr h' p ((F.extend hU).f p a)).trans (by rw [hF.map_extend])).symm
  · rw [htr hz, hF.map_mul, hF.map_mul, htr hx, htr hy]
    exact translateJet_observableMul _ _
  · rw [htr h, hF.map_one]
    exact translateJet_observableOne
  · exact isScalarlyBoundedMap_valueProbe (hmem U p) (hder i U _)
      (isScalarlyBoundedMap_coderivation U.isOpen (hP i) (hPU i))
  · rw [hder, hF.map_d, hF.map_d, hder]
    exact coderivation_partialFamily_ceDifferential hT _ (hmem U p a)
  · rw [hder, hder, hder, hder]
    exact coderivation_partialFamily_comm hE _ _ (hmem U p a)
  · obtain ⟨s, rfl⟩ := hφ
    have hU : ∀ x ∈ translationDomain U W, ∀ j, ∀ y ∈ U j, y + x j ∈ W := fun x hx j y hy =>
      hx.1 j (by simpa [translateOpens] using hy)
    refine ⟨fun x => observableValue (W : Set (EuclideanSpace ℝ (Fin n))) s
      (jetProd fun j => translateJet (x j) (e (U j) (p j) (a j))), fun x hx => ?_, fun x hx => ?_,
        fun x hx j i => ?_⟩
    · refine congrArg (observableValue (W : Set (EuclideanSpace ℝ (Fin n))) s) ?_
      refine (congrArg jetProd (funext fun j => ?_)).trans (hF.map_prod _ hx.1 hx.2 hr _).symm
      exact (htr rfl (p j) (a j)).symm
    · exact (contDiffAt_observableValue_jetProd hE W.isOpen s (fun j => hmem (U j) (p j) (a j))
        (hU x (interior_subset hx))).1.contDiffWithinAt
    · rw [(contDiffAt_observableValue_jetProd hE W.isOpen s (fun j => hmem (U j) (p j) (a j))
        (hU x (interior_subset hx))).2]
      refine congrArg (observableValue (W : Set (EuclideanSpace ℝ (Fin n))) s) ?_
      refine (congrArg jetProd (funext fun l => ?_)).trans
        (hF.map_prod _ (interior_subset hx).1 (interior_subset hx).2 hr _).symm
      refine ((htr rfl (p l) _).trans ?_).symm
      rcases eq_or_ne l j with rfl | hl
      · rw [Function.update_self, Function.update_self, hder]
      · rw [Function.update_of_ne hl, Function.update_of_ne hl]

end LInfinityTheory

end BVTheory
