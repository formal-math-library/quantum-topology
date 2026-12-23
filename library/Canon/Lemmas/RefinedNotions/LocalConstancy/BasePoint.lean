/-
Trivialised translations keep the order of observables at the zero field.
-/
import Canon.Lemmas.FieldTheory.LocalConstancy.ClassicalAction
import Canon.Lemmas.FieldTheory.LocalConstancy.LinearLifting
import Canon.Lemmas.RefinedNotions.LocalConstancy.PointDensity
import Canon.Lemmas.RefinedNotions.LocalConstancy.PointValues
import Canon.Lemmas.RefinedNotions.LocalConstancy.ValueProbe

/-!
# The order of observables at the zero field

An observable has order `k` when its coefficients below degree `k` vanish.  A bounded linear map of
observables keeps the order when it does so for products of evaluations at distinct points.  Such a
product is one of observables on disjoint opens, so translations and the homotopies that trivialise
them keep the order as soon as the homotopies keep the observables without constant term.

## Main results

* `BVTheory.coeff_map_eq_zero`: bounded linear maps and the order.
* `BVTheory.LInfinityTheory.translate_coeff_eq_zero`: translations keep the order.
* `BVTheory.LInfinityTheory.η_coeff_eq_zero`: so do the homotopies.
* `BVTheory.LInfinityTheory.shrinksOnBalls_of_trivialisingHomotopy`: the linear functionals shrink
  on balls.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory TopologicalSpace Set Function PrefactorizationAlgebra

noncomputable section

namespace BVTheory

variable {n : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}
  {U : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ} {k : ℕ}

section Order

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {e : X →ₗ[ℝ] Jet E} {L : X →ₗ[ℝ] ℝ}

/-- A bounded linear form on observables sees finitely many coefficients. -/
theorem exists_eq_zero_of_coeff
    (hL : ∀ B : Set X, (∀ s : SectionOver E U, ∃ c, ∀ a ∈ B, |observableValue U s (e a)| ≤ c) →
      ∃ c, ∀ a ∈ B, |L a| ≤ c) : ∃ J : ℕ, ∀ a, (∀ j < J, e a j = 0) → L a = 0 := by
  by_contra! h
  choose a ha hLa using h
  let b : ℕ → X := fun J => ((J : ℝ) / L (a J)) • a J
  obtain ⟨c, hc⟩ := hL (range b) fun s => by
    refine ⟨∑ J ∈ Finset.range (s.degree + 1), |observableValue U s (e (b J))|, ?_⟩
    rintro _ ⟨J, rfl⟩
    by_cases hJ : J < s.degree + 1
    · exact Finset.single_le_sum (f := fun J => |observableValue U s (e (b J))|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hJ)
    · have h0 : e (b J) s.degree = 0 := by
        rw [map_smul, Pi.smul_apply, ha J _ (by omega), smul_zero]
      rw [observableValue_of_coeff_eq_zero h0, abs_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨J, hJ⟩ := exists_nat_gt c
  have h := hc _ ⟨J, rfl⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (hLa J), Nat.abs_cast] at h
  exact absurd h hJ.not_ge

/-- **A bounded linear form vanishes on the observables of order `k`** when it does so on the
products of evaluations at `k` or more distinct points. -/
theorem apply_eq_zero_of_pointTerm (hn : 0 < n) (hU : IsOpen U) (he : Injective e)
    (hr : range e = {O | IsClassicalObservable U d O})
    (hL : ∀ B : Set X, (∀ s : SectionOver E U, ∃ c, ∀ a ∈ B, |observableValue U s (e a)| ≤ c) →
      ∃ c, ∀ a ∈ B, |L a| ≤ c)
    (h0 : ∀ j, k ≤ j → ∀ (y : Fin j → EuclideanSpace ℝ (Fin n)) (α : Fin j → Fin E.size),
      (∀ i, y i ∈ U) → E.wordDegree α + d = 0 → Injective y →
        ∀ a, e a = Pi.single j (pointTerm y α) → L a = 0)
    {a : X} (ha : ∀ j < k, e a j = 0) : L a = 0 := by
  obtain ⟨J, hJ⟩ := exists_eq_zero_of_coeff hL
  rcases le_total J k with h | h
  · exact hJ a fun j hj => ha j (by omega)
  induction h using Nat.decreasingInduction generalizing a with
  | self => exact hJ a ha
  | of_succ m hm ih =>
    have hex : ∀ G : observableTerms E m U d, ∃ b, e b = Pi.single m (G : Functional E m) :=
      fun G => hr.superset (isClassicalObservable_single G.2)
    choose lift hlift using hex
    let Λ : observableTerms E m U d →ₗ[ℝ] ℝ :=
      { toFun := fun G => L (lift G)
        map_add' := fun G G' => by
          rw [← map_add]
          exact congrArg L (he (by simp [hlift, Pi.single_add]))
        map_smul' := fun c G => by
          rw [RingHom.id_apply, ← map_smul]
          exact congrArg L (he (by simp [hlift, Pi.single_smul])) }
    have hΛ : Λ = 0 := by
      refine eq_zero_of_pointTerm hn hU (fun C hCU hC B hB hbd => ?_) fun y α hy hα hi =>
        h0 m le_rfl y α hy hα hi _ (hlift _)
      obtain ⟨c, hc⟩ := hL (lift '' B) fun s => by
        by_cases hs : s.degree = m
        · subst hs
          obtain ⟨t, ht, hrep⟩ := exists_representative hU s (K := univ.pi fun _ => C)
            (isCompact_univ_pi fun _ => hC) (pi_mono fun _ _ => hCU)
          obtain ⟨c, hc⟩ := hbd t ht
          refine ⟨c, ?_⟩
          rintro _ ⟨G, hG, rfl⟩
          have h1 : e (lift G) s.degree = G := by rw [hlift, Pi.single_eq_same]
          rw [hrep _ (h1 ▸ G.2.1) (h1 ▸ hB G hG), h1]
          exact hc G hG
        · refine ⟨0, ?_⟩
          rintro _ ⟨G, hG, rfl⟩
          have h1 : e (lift G) s.degree = 0 := by rw [hlift, Pi.single_eq_of_ne hs]
          rw [observableValue_of_coeff_eq_zero h1, abs_zero]
      exact ⟨c, fun G hG => hc _ ⟨G, hG, rfl⟩⟩
    have hO : IsClassicalObservable U d (e a) := hr.subset ⟨a, rfl⟩
    have h1 : L (lift ⟨e a m, hO.coeff m⟩) = 0 := LinearMap.congr_fun hΛ _
    rw [← sub_add_cancel a (lift ⟨e a m, hO.coeff m⟩), map_add, h1, add_zero]
    refine ih (fun j hj => h0 j (by omega)) fun j hj => ?_
    rw [map_sub, Pi.sub_apply, hlift]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [ha j hj, Pi.single_eq_of_ne hj.ne, sub_zero]
    · rw [Pi.single_eq_same, sub_self]

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {e' : Y →ₗ[ℝ] Jet E} {D : X →ₗ[ℝ] Y}
  {V : Set (EuclideanSpace ℝ (Fin n))} {d' : ℤ}

/-- **A bounded linear map keeps the order of observables** when it does so for products of
evaluations at distinct points. -/
theorem coeff_map_eq_zero (hn : 0 < n) (hU : IsOpen U) (hV : IsOpen V) (he : Injective e)
    (hr : range e = {O | IsClassicalObservable U d O})
    (hr' : ∀ b, IsClassicalObservable V d' (e' b))
    (hD : ∀ B : Set X, (∀ s : SectionOver E U, ∃ c, ∀ a ∈ B, |observableValue U s (e a)| ≤ c) →
      ∀ s : SectionOver E V, ∃ c, ∀ a ∈ B, |observableValue V s (e' (D a))| ≤ c)
    (h0 : ∀ j (y : Fin j → EuclideanSpace ℝ (Fin n)) (α : Fin j → Fin E.size),
      (∀ i, y i ∈ U) → E.wordDegree α + d = 0 → Injective y →
        ∀ a, e a = Pi.single j (pointTerm y α) → ∀ i < j, e' (D a) i = 0)
    {a : X} (ha : ∀ j < k, e a j = 0) {j : ℕ} (hj : j < k) : e' (D a) j = 0 := by
  refine ((hr' (D a)).isDistribution j).ext_testKernel ((observableTerms E j V d').zero_mem.1)
    ((hr' (D a)).hasCompactSupportIn j).isCompact_distSupport (by simp [distSupport_zero])
    fun s hs => ?_
  let L : X →ₗ[ℝ] ℝ :=
    { toFun := fun a => e' (D a) j s
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  have hval : ∀ a, observableValue V ⟨j, s, hs.1.contMDiffOn⟩ (e' (D a)) = L a := fun a =>
    observableValue_smooth hV (hr' (D a)) hs.1
  refine apply_eq_zero_of_pointTerm (L := L) hn hU he hr (fun B hB => ?_)
    (fun i hi y α hy hα hy' a ha => ?_) ha
  · obtain ⟨c, hc⟩ := hD B hB ⟨j, s, hs.1.contMDiffOn⟩
    exact ⟨c, fun a ha => hval a ▸ hc a ha⟩
  · exact congrFun (h0 i y α hy hα hy' a ha j (by omega)) s

end Order

/-- The product of two observables with one coefficient each. -/
theorem observableMul_single {l : ℕ} {P : Functional E k} (hP : IsDistribution P)
    (hPc : IsCompact (distSupport P)) (Q : Functional E l) :
    observableMul (Pi.single k P) (Pi.single l Q) = Pi.single (k + l) (mulTerm (k + l) P Q) := by
  funext m
  rw [observableMul_eq_sum]
  have h0 : ∀ p ∈ Finset.antidiagonal m, p ≠ (k, l) →
      mulTerm m ((Pi.single k P : Jet E) p.1) ((Pi.single l Q : Jet E) p.2) = 0 := by
    rintro ⟨i, j⟩ - hp
    by_cases hi : i = k
    · subst hi
      have hj : j ≠ l := fun h => hp (by rw [h])
      simpa [Pi.single_eq_of_ne hj] using mulTerm_sum_right (m := m) hP hPc (∅ : Finset ℕ)
        (G := fun _ => (0 : Functional E j)) (by simp) (by simp)
    · simpa [Pi.single_eq_of_ne hi] using mulTerm_smul_left (m := m) 0 (0 : Functional E i)
        ((Pi.single l Q : Jet E) j)
  by_cases hm : k + l = m
  · subst hm
    rw [Finset.sum_eq_single_of_mem (k, l) (Finset.mem_antidiagonal.2 rfl) h0]
    simp
  · rw [Pi.single_eq_of_ne (Ne.symm hm)]
    exact Finset.sum_eq_zero fun p hp => h0 p hp fun h => hm (by simpa [h] using hp)

namespace LInfinityTheory

variable (T : LInfinityTheory n (EuclideanSpace ℝ (Fin n)))

/-- The differential of an observable has no constant term. -/
theorem ceDifferential_coeff_zero {O : Jet T.bundle} (hO : IsClassicalObservable U d O) :
    T.ceDifferential O 0 = 0 := by
  rw [T.ceDifferential_leading hO fun j hj => absurd hj j.not_lt_zero]
  funext w
  rw [opDerivationSmooth_apply _ _ (isSmoothKernel_zero_power w), opDerivation]
  simp

variable {F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))}
  {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle}

/-- **A product of evaluations at distinct points** is the product of two observables on disjoint
opens, one of them linear. -/
theorem exists_mul_eq_of_pointTerm
    (hF : F.IsAlgebraOfElements e T.observables (observableOne T.bundle) observableMul
      T.ceDifferential) {U : Opens (EuclideanSpace ℝ (Fin n))} {p : ℤ} {j : ℕ}
    {y : Fin (j + 1) → EuclideanSpace ℝ (Fin n)} {α : Fin (j + 1) → Fin T.bundle.size}
    (hy : ∀ i, y i ∈ U) (hα : T.bundle.wordDegree α + p = 0) (hi : Injective y)
    {a : (F.obj U).X p} (ha : e U p a = Pi.single (j + 1) (pointTerm y α)) :
    ∃ (V W : Opens (EuclideanSpace ℝ (Fin n))) (hV : V ≤ U) (hW : W ≤ U) (hd : Disjoint V W)
      (q r : ℤ) (hqr : q + r = p) (b : (F.obj V).X q) (c : (F.obj W).X r),
      (∀ i, Fin.init y i ∈ V) ∧ T.bundle.wordDegree (Fin.init α) + q = 0 ∧
      e V q b = Pi.single j (pointTerm (Fin.init y) (Fin.init α)) ∧ e W r c 0 = 0 ∧
      ∃ ε : ℝ, a = ε • F.mul hV hW hd hqr b c := by
  have hz : y (Fin.last j) ∉ range (Fin.init y) := by
    rintro ⟨i, h⟩
    exact (Fin.castSucc_lt_last i).ne (hi h)
  obtain ⟨V, W, hV, hW, hyV, hzW, hd⟩ := SeparatedNhds.of_isCompact_isCompact
    (finite_range (Fin.init y)).isCompact isCompact_singleton (disjoint_singleton_right.2 hz)
  have hα' : T.bundle.wordDegree (Fin.init α) + T.bundle.degree (α (Fin.last j)) + p = 0 := by
    rw [← hα, FieldBundle.wordDegree, FieldBundle.wordDegree, Fin.sum_univ_castSucc]
    rfl
  have hP : pointTerm (Fin.init y) (Fin.init α) ∈ observableTerms T.bundle j
      ((⟨V, hV⟩ ⊓ U : Opens _) : Set (EuclideanSpace ℝ (Fin n)))
      (-T.bundle.wordDegree (Fin.init α)) :=
    pointTerm_mem (fun i => ⟨hyV (mem_range_self i), hy _⟩) (add_neg_cancel _)
  have hQ : pointTerm (fun _ : Fin 1 => y (Fin.last j)) (fun _ => α (Fin.last j)) ∈
      observableTerms T.bundle 1 ((⟨W, hW⟩ ⊓ U : Opens _) : Set (EuclideanSpace ℝ (Fin n)))
      (-T.bundle.degree (α (Fin.last j))) :=
    pointTerm_mem (fun _ => ⟨hzW rfl, hy _⟩) (by simp [FieldBundle.wordDegree])
  obtain ⟨b, hb⟩ := (hF.range_eq (⟨V, hV⟩ ⊓ U) _).superset (isClassicalObservable_single hP)
  obtain ⟨c, hc⟩ := (hF.range_eq (⟨W, hW⟩ ⊓ U) _).superset (isClassicalObservable_single hQ)
  have hdis : Disjoint ((⟨V, hV⟩ : Opens (EuclideanSpace ℝ (Fin n))) ⊓ U) (⟨W, hW⟩ ⊓ U) :=
    Disjoint.mono inf_le_left inf_le_left (Opens.coe_disjoint.1 hd)
  refine ⟨_, _, inf_le_right, inf_le_right, hdis, _, _, by omega, b, c,
    fun i => ⟨hyV (mem_range_self i), hy _⟩, add_neg_cancel _, hb,
    by rw [hc, Pi.single_eq_of_ne zero_ne_one],
    (-1) ^ (T.bundle.wordDegree (Fin.init α) * T.bundle.wordDegree fun _ : Fin 1 => α (Fin.last j)),
    hF.injective _ _ ?_⟩
  rw [map_smul, hF.map_mul, hb, hc, observableMul_single hP.1 hP.2.1.isCompact_distSupport,
    mulTerm_pointTerm, Fin.append_right_eq_snoc, Fin.append_right_eq_snoc, Fin.snoc_init_self,
    Fin.snoc_init_self, ha, ← Pi.single_smul, smul_smul, ← mul_zpow, neg_mul_neg, mul_one,
    one_zpow, one_smul]

/-- **Linear maps that are compatible with products keep the order** of products of evaluations at
distinct points when they do so for observables without constant term. -/
theorem coeff_eq_zero_of_pointTerm
    (hF : F.IsAlgebraOfElements e T.observables (observableOne T.bundle) observableMul
      T.ceDifferential)
    (D : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), (F.obj U).X p →ₗ[ℝ] Jet T.bundle)
    (h0 : ∀ U p a, e U p a 0 = 0 → D U p a 0 = 0)
    (hD : ∀ {U V W : Opens (EuclideanSpace ℝ (Fin n))} (hU : U ≤ W) (hV : V ≤ W)
      (hd : Disjoint U V) {p q r : ℤ} (hr : p + q = r) (a : (F.obj U).X p) (b : (F.obj V).X q)
      (k : ℕ), (∀ j < k, e U p a j = 0) → (∀ j < k, D U p a j = 0) → e V q b 0 = 0 →
        D V q b 0 = 0 → ∀ j < k + 1, D W r (F.mul hU hV hd hr a b) j = 0)
    {U : Opens (EuclideanSpace ℝ (Fin n))} {p : ℤ} {j : ℕ}
    {y : Fin j → EuclideanSpace ℝ (Fin n)} {α : Fin j → Fin T.bundle.size}
    (hy : ∀ i, y i ∈ U) (hα : T.bundle.wordDegree α + p = 0) (hi : Injective y)
    {a : (F.obj U).X p} (ha : e U p a = Pi.single j (pointTerm y α)) :
    ∀ i < j, D U p a i = 0 := by
  induction j generalizing U p with
  | zero => exact fun i hi => absurd hi i.not_lt_zero
  | succ j ih =>
    obtain ⟨V, W, hV, hW, hd, q, r, hqr, b, c, hyV, hαV, hb, hc, ε, rfl⟩ :=
      T.exists_mul_eq_of_pointTerm hF hy hα hi ha
    intro i hij
    rw [map_smul, Pi.smul_apply, hD hV hW hd hqr b c j
      (fun i hi => by rw [hb, Pi.single_eq_of_ne hi.ne])
      (ih hyV hαV (hi.comp (Fin.castSucc_injective j)) hb) hc (h0 _ _ _ hc) i hij, smul_zero]

variable (τ : F.TranslationAction (valueProbe e)) (H : τ.TrivialisingHomotopy)

/-- The infinitesimal translations have no constant term, if the homotopies keep the observables
without one. -/
theorem deriv_coeff_zero
    (hF : F.IsAlgebraOfElements e T.observables (observableOne T.bundle) observableMul
      T.ceDifferential)
    (h0 : ∀ i U p q (h : p + -1 = q) a, e U p a 0 = 0 → e U q ((H.η i).app U h a) 0 = 0)
    (i : Fin n) (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) (a : (F.obj U).X p) :
    e U p ((τ.deriv i).app U (add_zero p) a) 0 = 0 := by
  have hd : ∀ q r (hr : q + 1 = r) (b : (F.obj U).X q), e U r ((F.obj U).d q r b) 0 = 0 := by
    rintro q _ rfl b
    rw [hF.map_d]
    exact T.ceDifferential_coeff_zero (T.isClassicalObservable_elements hF U q b)
  rw [← H.η_d i U (sub_eq_add_neg p 1).symm (add_neg_cancel_right p 1) a, map_add, Pi.add_apply,
    hd _ _ (sub_add_cancel p 1), h0 _ _ _ _ _ _ (hd _ _ rfl a), add_zero]

/-- **Translations keep the constant term.** -/
theorem translate_coeff_zero
    (hF : F.IsAlgebraOfElements e T.observables (observableOne T.bundle) observableMul
      T.ceDifferential)
    (h0 : ∀ i U p q (h : p + -1 = q) a, e U p a 0 = 0 → e U q ((H.η i).app U h a) 0 = 0)
    {x : EuclideanSpace ℝ (Fin n)} {U V : Opens (EuclideanSpace ℝ (Fin n))}
    (h : translateOpens x U = V) (p : ℤ) (a : (F.obj U).X p) :
    e V p ((τ.translate h).f p a) 0 = e U p a 0 := by
  subst h
  funext s
  have htop : ∀ b, observableValue ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)
      ⟨0, s, (isSmoothKernel_zero_power s).contMDiffOn⟩ (e ⊤ p b) = e ⊤ p b 0 s := fun b =>
    observableValue_smooth isOpen_univ (T.isClassicalObservable_elements hF ⊤ p b)
      (isSmoothKernel_zero_power s)
  have hzero : ∀ {U V : Opens (EuclideanSpace ℝ (Fin n))} (h : translateOpens 0 U = V) b,
      e V p ((τ.translate h).f p b) = e U p b := by
    intro U V h b
    obtain rfl : U = V := by rw [← h]; ext; simp [translateOpens]
    rw [τ.translate_zero h]
    rfl
  -- the derivative at zero
  have key : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (b : (F.obj U).X p),
      HasFDerivAt (fun x => e (translateOpens x U) p ((τ.translate rfl).f p b) 0 s)
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := fun U b => by
    obtain ⟨g, hg, hgs, hgd⟩ := τ.smooth (fun _ : Fin 1 => U) ⊤ (p := fun _ => p) (r := p)
      (by simp) (fun _ => b) _ ⟨⟨0, s, (isSmoothKernel_zero_power s).contMDiffOn⟩, rfl⟩
    have hdom : translationDomain (fun _ : Fin 1 => U) ⊤ = univ :=
      eq_univ_of_forall fun x => ⟨fun _ => le_top, fun i j h => (h (Subsingleton.elim i j)).elim⟩
    have hgT : ∀ x, g x = e (translateOpens (x 0) U) p ((τ.translate rfl).f p b) 0 s := fun x =>
      (hg x (hdom ▸ mem_univ x)).trans ((htop _).trans (by rw [hF.map_prod_one]))
    have hgD : ∀ i, fderiv ℝ g 0 (Pi.single 0 (EuclideanSpace.single i 1)) = 0 := fun i => by
      refine (hgd 0 (by rw [hdom, interior_univ]; trivial) 0 i).trans ((htop _).trans ?_)
      rw [hF.map_prod_one, Pi.zero_apply, hzero, Function.update_self,
        T.deriv_coeff_zero τ H hF h0, Pi.zero_apply]
    rw [hdom, interior_univ] at hgs
    let ι : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin 1 → EuclideanSpace ℝ (Fin n) :=
      ContinuousLinearMap.pi fun _ => .id ℝ _
    have hgf : HasFDerivAt g (fderiv ℝ g (ι 0)) (ι 0) :=
      ((hgs.differentiableOn (by simp)).differentiableAt Filter.univ_mem).hasFDerivAt
    have hG := hgf.comp (0 : EuclideanSpace ℝ (Fin n)) ι.hasFDerivAt
    rw [show g ∘ ι = fun x => e (translateOpens x U) p ((τ.translate rfl).f p b) 0 s from
      funext fun x => hgT _] at hG
    refine hG.congr_fderiv (ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun i => ?_))
    have hι : ∀ v, ι v = Pi.single 0 v := fun v =>
      funext fun j => by rw [Subsingleton.elim j 0, Pi.single_eq_same]; rfl
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact (congrArg _ (hι _)).trans ((congrArg (fun z => fderiv ℝ g z _) (map_zero ι)).trans (hgD i))
  -- the derivative elsewhere
  have hall : ∀ x, HasFDerivAt (fun x => e (translateOpens x U) p ((τ.translate rfl).f p a) 0 s)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x := fun x => by
    rw [← add_zero x, ← hasFDerivAt_comp_add_left]
    refine (key (translateOpens x U) ((τ.translate rfl).f p a)).congr_of_eventuallyEq
      (.of_forall fun y => ?_)
    have hxy : translateOpens (x + y) U = translateOpens y (translateOpens x U) := by
      ext z; simp [translateOpens, sub_sub, add_comm x y]
    have hc := congr($(τ.translate_add rfl rfl hxy).f p a)
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at hc
    have hcongr : ∀ {W} (h : translateOpens (x + y) U = W), e W p ((τ.translate h).f p a) =
        e _ p ((τ.translate (rfl : translateOpens (x + y) U = _)).f p a) := by
      rintro W rfl; rfl
    exact congrFun (congrFun ((hcongr hxy).symm.trans (congrArg _ hc.symm)) 0) s
  exact (is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun x => (hall x).differentiableAt)
    (fun x => (hall x).fderiv) x 0).trans (by rw [hzero])

/-- **Translations keep the order at the zero field**, if the homotopies keep the observables
without constant term. -/
theorem translate_coeff_eq_zero (hn : 0 < n)
    (hF : F.IsAlgebraOfElements e T.observables (observableOne T.bundle) observableMul
      T.ceDifferential)
    (h0 : ∀ i U p q (h : p + -1 = q) a, e U p a 0 = 0 → e U q ((H.η i).app U h a) 0 = 0)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (U V : Opens (EuclideanSpace ℝ (Fin n)))
    (h : translateOpens x U = V) (p : ℤ) (a : (F.obj U).X p) (ha : ∀ j < k, e U p a j = 0) :
    ∀ j < k, e V p ((τ.translate h).f p a) j = 0 := by
  subst h
  have hobs := fun U p a => T.isClassicalObservable_elements hF U p a
  intro j hj
  refine coeff_map_eq_zero (D := ((τ.translate rfl).f p).hom) hn U.2 (translateOpens x U).2
    (hF.injective U p) (hF.range_eq U p) (hobs _ p) (fun B hB s => ?_)
    (fun j y α hy hα hi a ha => T.coeff_eq_zero_of_pointTerm hF
      (fun U p => e (translateOpens x U) p ∘ₗ ((τ.translate rfl).f p).hom)
      (fun U p a ha => (T.translate_coeff_zero τ H hF h0 rfl p a).trans ha) ?_ hy hα hi ha) ha hj
  · obtain ⟨c, hc⟩ := τ.isScalarlyBoundedMap_translate rfl p B (subset_univ _)
      (fun ⟨φ, s, hs⟩ => by subst hs; exact hB s) ⟨_, s, rfl⟩
    exact ⟨c, fun a ha => hc _ ⟨a, ha, rfl⟩⟩
  · intro U V W hU hV hd p q r hr a b k ha hDa hb hDb j hj
    have hdis : Disjoint (translateOpens x U) (translateOpens x V) :=
      Opens.coe_disjoint.1 ((Opens.coe_disjoint.2 hd).preimage fun y => y - x)
    have hle : ∀ {A B : Opens (EuclideanSpace ℝ (Fin n))}, A ≤ B →
        translateOpens x A ≤ translateOpens x B := fun h _ hy => h hy
    show e _ r ((τ.translate rfl).f r (F.mul hU hV hd hr a b)) j = 0
    rw [τ.translate_mul rfl rfl rfl hU hV hd (hle hU) (hle hV) hdis hr a b, hF.map_mul]
    exact observableMul_eq_zero_of_lt (hobs _ _ _) hDa (j := 1)
      (fun i hi => by rwa [Nat.lt_one_iff.1 hi]) hj

/-- **The homotopies keep the order at the zero field** if they keep the observables without
constant term. -/
theorem η_coeff_eq_zero (hn : 0 < n)
    (hF : F.IsAlgebraOfElements e T.observables (observableOne T.bundle) observableMul
      T.ceDifferential)
    (h0 : ∀ i U p q (h : p + -1 = q) a, e U p a 0 = 0 → e U q ((H.η i).app U h a) 0 = 0)
    (k : ℕ) (i : Fin n) (U : Opens (EuclideanSpace ℝ (Fin n))) (p q : ℤ) (h : p + -1 = q)
    (a : (F.obj U).X p) (ha : ∀ j < k, e U p a j = 0) :
    ∀ j < k, e U q ((H.η i).app U h a) j = 0 := by
  subst h
  have hobs := fun U p a => T.isClassicalObservable_elements hF U p a
  intro j hj
  refine coeff_map_eq_zero (D := (H.η i).app U rfl) hn U.2 U.2
    (hF.injective U p) (hF.range_eq U p) (hobs _ _) (fun B hB s => ?_)
    (fun j y α hy hα hi a ha => T.coeff_eq_zero_of_pointTerm hF
      (fun U p => e U (p + -1) ∘ₗ (H.η i).app U rfl)
      (fun U p a ha => h0 i U p _ rfl a ha) ?_ hy hα hi ha) ha hj
  · obtain ⟨c, hc⟩ := H.isScalarlyBoundedMap_η i U rfl B (subset_univ _)
      (fun ⟨φ, s, hs⟩ => by subst hs; exact hB s) ⟨_, s, rfl⟩
    exact ⟨c, fun a ha => hc _ ⟨a, ha, rfl⟩⟩
  · intro U V W hU hV hd p q r hr a b k ha hDa hb hDb j hj
    replace hDb : e V _ ((H.η i).app V rfl b) 0 = 0 := hDb
    show e _ _ ((H.η i).app W rfl (F.mul hU hV hd hr a b)) j = 0
    have h1 : ∀ {O : Jet T.bundle}, O 0 = 0 → ∀ i < 1, O i = 0 := fun h i hi => by
      rwa [Nat.lt_one_iff.1 hi]
    rw [(H.η i).app_mul hU hV hd hr rfl, map_add, Pi.add_apply, hF.map_mul,
      observableMul_eq_zero_of_lt (hobs _ _ _) hDa (h1 hb) hj, zero_add,
      Units.smul_def, map_zsmul, Pi.smul_apply, hF.map_mul,
      observableMul_eq_zero_of_lt (hobs _ _ _) ha (h1 hDb) hj, smul_zero]

/-- **The linear functionals shrink on balls** when the translations of observables are trivial up
to homotopies that keep the observables without constant term. -/
theorem shrinksOnBalls_of_trivialisingHomotopy (hn : 0 < n) (hF : T.IsObservablesAlgebra F e)
    (h0 : ∀ i U p q (h : p + -1 = q) a, e U p a 0 = 0 → e U q ((H.η i).app U h a) 0 = 0) :
    IsConstantOnBalls (T.bracket 1).toFieldOp := by
  obtain ⟨A, η, hA⟩ := T.exists_isTrivialisedAction hF τ H (T.translate_coeff_eq_zero τ H hn hF h0)
    (T.η_coeff_eq_zero τ H hn hF h0)
  exact hA.isConstantOnBalls T.isEllipticComplex.apply_apply

end LInfinityTheory

end BVTheory
