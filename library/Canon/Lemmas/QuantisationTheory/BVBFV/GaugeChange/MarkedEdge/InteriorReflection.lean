/-
Collapses of at least three points with one edge into each point and a mark on one edge.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorMarkSum
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFaces.MovingPoint
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.HiddenIntegral

/-!
# A marked edge where each point is the head of at most one edge

Let at least three points collapse and let each be the second end of at most one edge.  A point
whose edges all go to one other point may be moved alone and every marking vanishes.  Otherwise a
point has one edge on either side; its reflection exchanges them, so the markings away from it
vanish and the two markings at it cancel.

## Main results

* `QuantisationTheory.BVBFV.markedFace_eq_zero_of_moving`: moving a point.
* `QuantisationTheory.BVBFV.markedFace_reflection`: exchanging the edges at a point.
* `QuantisationTheory.BVBFV.markedTotal_eq_zero_of_nodup`: **the markings add up to zero.**
-/

open Set Filter Function Module MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

/-- Exchanging two neighbouring factors. -/
theorem wedgeValue_swap_middle {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (pre post : List (HomForm V)) (a b : HomForm V) {N : ℕ} (z : Fin N → V) :
    wedgeValue (pre ++ a :: b :: post) z =
      (-1) ^ (a.1 * b.1) * wedgeValue (pre ++ b :: a :: post) z := by
  induction pre generalizing N with
  | nil => exact wedgeValue_swap a b post z
  | cons x pre ih =>
    exact wedgeValue_cons_congr x (by simp only [degreeSum_append, degreeSum]; omega)
      (fun M w => ih w) z

/-- Of a list of edges without loops, each point being the second end of at most one, either some
point meets only edges to one other point, or the point `i + 2` has one edge on either side, to
two different points, and no other. -/
theorem exists_moving_or_reflecting {j : ℕ} (hj : 1 ≤ j)
    {es : List (Fin (j + 2) × Fin (j + 2))} (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (hsnd : (es.map Prod.snd).Nodup) :
    (∃ v a, a ≠ v ∧ ∀ e ∈ es, (e.1 = v → e.2 = a) ∧ (e.2 = v → e.1 = a)) ∨
      ∃ (i : Fin j) (a c : Fin (j + 2)) (rest : List (Fin (j + 2) × Fin (j + 2))),
        a ≠ i.succ.succ ∧ c ≠ i.succ.succ ∧
          (∀ e ∈ rest, e.1 ≠ i.succ.succ ∧ e.2 ≠ i.succ.succ) ∧
          es.Perm ((a, i.succ.succ) :: (i.succ.succ, c) :: rest) := by
  classical
  have hunique : ∀ (f : Fin (j + 2) × Fin (j + 2) → Fin (j + 2)) (w : Fin (j + 2)),
      (es.map f).count w ≤ 1 → ∀ e ∈ es, ∀ e' ∈ es, f e = w → f e' = w → e = e' := by
    intro f w hw e he e' he' hfe hfe'
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter] at hw
    have h1 : e ∈ es.filter ((fun x => x == w) ∘ f) := List.mem_filter.2 ⟨he, by simp [hfe]⟩
    have h2 : e' ∈ es.filter ((fun x => x == w) ∘ f) := List.mem_filter.2 ⟨he', by simp [hfe']⟩
    rcases hl : es.filter ((fun x => x == w) ∘ f) with _ | ⟨x, _ | ⟨y, l⟩⟩
    · simp [hl] at h1
    · rw [hl, List.mem_singleton] at h1 h2
      rw [h1, h2]
    · simp [hl] at hw
  have hpos : ∀ (f : Fin (j + 2) × Fin (j + 2) → Fin (j + 2)) (e : Fin (j + 2) × Fin (j + 2)),
      e ∈ es → 0 < (es.map f).count (f e) := fun f e he =>
    List.count_pos_iff.2 (List.mem_map_of_mem he)
  rcases exists_count_le_one_or_nodup hsnd with ⟨v, hv⟩ | hall
  · refine Or.inl ⟨v, ?_⟩
    by_cases hex : ∃ e ∈ es, e.1 = v ∨ e.2 = v
    · obtain ⟨e₀, he₀, rfl | rfl⟩ := hex
      · refine ⟨e₀.2, (hloop e₀ he₀).symm, fun e he => ⟨fun h => ?_, fun h => ?_⟩⟩
        · rw [hunique Prod.fst e₀.1 (by omega) e he e₀ he₀ h rfl]
        · have h1 := hpos Prod.fst e₀ he₀
          have h2 := hpos Prod.snd e he
          rw [h] at h2
          omega
      · refine ⟨e₀.1, hloop e₀ he₀, fun e he => ⟨fun h => ?_, fun h => ?_⟩⟩
        · have h1 := hpos Prod.snd e₀ he₀
          have h2 := hpos Prod.fst e he
          rw [h] at h2
          omega
        · rw [hunique Prod.snd e₀.2 (by omega) e he e₀ he₀ h rfl]
    · obtain ⟨a, ha⟩ := exists_ne v
      exact ⟨a, ha, fun e he => ⟨fun h => absurd ⟨e, he, Or.inl h⟩ hex,
        fun h => absurd ⟨e, he, Or.inr h⟩ hex⟩⟩
  set i : Fin j := ⟨0, hj⟩
  set b := i.succ.succ
  have hmem : ∀ (f : Fin (j + 2) × Fin (j + 2) → Fin (j + 2)) (w : Fin (j + 2)),
      (es.map f).count w = 1 → ∃ e ∈ es, f e = w := fun f w hw =>
    List.mem_map.1 (List.count_pos_iff.1 (by omega))
  obtain ⟨⟨a, b'⟩, he₁, hb₁ : b' = b⟩ := hmem Prod.snd b (hall b).2
  obtain ⟨⟨b'', c⟩, he₂, hb₂ : b'' = b⟩ := hmem Prod.fst b (hall b).1
  subst hb₁ hb₂
  have hab : a ≠ b := hloop _ he₁
  by_cases hac : a = c
  · subst hac
    refine Or.inl ⟨b, a, hab, fun e he => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [hunique Prod.fst b (hall b).1.le e he _ he₂ h rfl]
    · rw [hunique Prod.snd b (hall b).2.le e he _ he₁ h rfl]
  refine Or.inr ⟨i, a, c, (es.erase (a, b)).erase (b, c), hab, (hloop _ he₂).symm, fun e he => ?_,
    (List.perm_cons_erase he₁).trans ((List.perm_cons_erase ((List.mem_erase_of_ne
      fun h => hab (congrArg Prod.fst h).symm).2 he₂)).cons _)⟩
  have hnd : es.Nodup := hsnd.of_map _
  obtain ⟨h2, he'⟩ := (hnd.erase _).mem_erase_iff.1 he
  obtain ⟨h1, he''⟩ := hnd.mem_erase_iff.1 he'
  exact ⟨fun h => h2 (hunique Prod.fst b (hall b).1.le e he'' _ he₂ h rfl),
    fun h => h1 (hunique Prod.snd b (hall b).2.le e he'' _ he₁ h rfl)⟩

variable {n j q d : ℕ}
  {μ : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
  (A : List (HomForm (EuclideanSpace ℝ (Fin (n + 1)))))
  (v : Fin d → EuclideanSpace ℝ (Fin (n + 1)))

/-- **A point whose edges all go to one other point**: every marking vanishes. -/
theorem markedFace_eq_zero_of_moving
    (hμ : ∀ w, w ≠ 0 → ∀ (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) (i : Fin q) (c : ℝ), v i = (0, c • w) → μ w v = 0)
    (hα : ∀ w, w ≠ 0 → ∀ (v : Fin n → EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) (c : ℝ), v i = (0, c • w) → α w v = 0)
    (hj : 1 ≤ j) {v₀ a : Fin (j + 2)} (ha : a ≠ v₀)
    {L : List (Bool × (Fin (j + 2) × Fin (j + 2)))} (hloop : ∀ e ∈ L, e.2.1 ≠ e.2.2)
    (h : ∀ e ∈ L, (e.2.1 = v₀ → e.2.2 = a) ∧ (e.2.2 = v₀ → e.2.1 = a)) :
    markedFace μ α A L v = 0 := by
  have hpoint : ∀ ε : ℝ, ε ≠ 0 → ∀ u : ConfigurationVector n j 1,
      Injective (interiorRelative ε u) → markedValue μ α A L v ε u = 0 := fun ε hε u hu => by
    refine wedgeValue_eq_zero_of_moving hε hj hu v₀
      (x := interiorRelative ε u a - interiorRelative ε u v₀) (sub_ne_zero.2 (hu.ne ha))
      (fun b hb => ?_) v
    rcases List.mem_append.1 hb with hb | hb <;> obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
    · exact Or.inl ⟨e.1, e.2, rfl⟩
    obtain ⟨h1, h2⟩ := h e he
    have hne := hloop e he
    have hc : ∃ c : ℝ, (if e.2.2 = v₀ then interiorRelative ε u a - interiorRelative ε u v₀
          else 0) -
        (if e.2.1 = v₀ then interiorRelative ε u a - interiorRelative ε u v₀ else 0) =
          c • (interiorRelative ε u e.2.2 - interiorRelative ε u e.2.1) := by
      by_cases k1 : e.2.1 = v₀
      · refine ⟨-1, ?_⟩
        rw [if_pos k1, if_neg fun k2 => hne (k1.trans k2.symm), h1 k1, k1]
        simp
      · by_cases k2 : e.2.2 = v₀
        · refine ⟨-1, ?_⟩
          rw [if_neg k1, if_pos k2, h2 k2, k2]
          simp
        · exact ⟨0, by simp [k1, k2]⟩
    rcases e with ⟨_ | _, e⟩
    · exact Or.inr ⟨n, α, hα, e, rfl, hne, hc⟩
    · exact Or.inr ⟨q, μ, hμ, e, rfl, hne, hc⟩
  rw [markedFace, setIntegral_eq_zero_of_forall_eq_zero
      (fun u (hu : u ∈ interiorDomain 1) => hpoint 1 one_ne_zero u hu),
    setIntegral_eq_zero_of_forall_eq_zero
      (fun u (hu : u ∈ interiorDomain (-1)) => hpoint (-1) (neg_ne_zero.2 one_ne_zero) u hu),
    sub_zero]

variable (μ α)

/-- **Reflecting a point exchanges the forms of its two edges.** -/
theorem markedFace_reflection {i : Fin j} {a c : Fin (j + 2)} (ha : a ≠ i.succ.succ)
    (hc : c ≠ i.succ.succ) (s t : Bool) {R : List (Bool × (Fin (j + 2) × Fin (j + 2)))}
    (hR : ∀ e ∈ R, e.2.1 ≠ i.succ.succ ∧ e.2.2 ≠ i.succ.succ) :
    markedFace μ α A ((s, (i.succ.succ, c)) :: (t, (a, i.succ.succ)) :: R) v =
      (-1) ^ (n + 1) *
        markedFace μ α A ((s, (a, i.succ.succ)) :: (t, (i.succ.succ, c)) :: R) v := by
  set b := i.succ.succ with hb
  suffices key : ∀ ε : ℝ, ε ≠ 0 →
      (∫ u in interiorDomain ε, markedValue μ α A ((s, (b, c)) :: (t, (a, b)) :: R) v ε u) =
        (-1) ^ (n + 1) *
          ∫ u in interiorDomain ε, markedValue μ α A ((s, (a, b)) :: (t, (b, c)) :: R) v ε u by
    rw [markedFace, markedFace, key 1 one_ne_zero, key (-1) (neg_ne_zero.2 one_ne_zero), mul_sub]
  intro ε hε
  rw [setIntegral_congr_set (interiorDomain_ae_eq_univ hε), setIntegral_univ,
    setIntegral_congr_set (interiorDomain_ae_eq_univ hε), setIntegral_univ]
  have hinv : Involutive (pointReflection (n := n) i a c ε) := fun u => by
    refine Prod.ext (funext fun w => ?_) rfl
    by_cases hw : w = i
    · subst hw
      simp only [pointReflection, Function.update_self]
      rw [← pointReflection, interiorRelative_pointReflection u ha,
        interiorRelative_pointReflection u hc]
      abel
    · simp [pointReflection, hw]
  let E := MeasurableEquiv.ofInvolutive _ hinv
    (measurePreserving_pointReflection (n := n) ha hc ε).measurable
  have h1 := MeasurePreserving.integral_comp' (f := E)
    (measurePreserving_pointReflection (n := n) ha hc ε)
    (markedValue μ α A ((s, (a, b)) :: (t, (b, c)) :: R) v ε)
  rw [← h1, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  show markedValue μ α A ((s, (b, c)) :: (t, (a, b)) :: R) v ε u =
    (-1) ^ (n + 1) *
      markedValue μ α A ((s, (a, b)) :: (t, (b, c)) :: R) v ε (pointReflection i a c ε u)
  set u' := pointReflection i a c ε u with hu'
  set Λ := pointReflectionLinear (n := n) i a c with hΛ
  let T : InteriorSpace n j →L[ℝ] InteriorSpace n j :=
    (ContinuousLinearMap.fst ℝ _ _).prod (Λ.comp (ContinuousLinearMap.snd ℝ _ _))
  have hrb : interiorRelative ε u' b =
      interiorRelative ε u a + interiorRelative ε u c - interiorRelative ε u b := by
    simp [u', b, interiorRelative, pointReflection]
  have hra := interiorRelative_pointReflection (a := a) (c := c) (ε := ε) u ha
  have hrc := interiorRelative_pointReflection (a := a) (c := c) (ε := ε) u hc
  have hedge : ∀ (k : Bool) (e e' : Fin (j + 2) × Fin (j + 2)),
      interiorRelative ε u' e.2 - interiorRelative ε u' e.1 =
        interiorRelative ε u e'.2 - interiorRelative ε u e'.1 →
      (∀ h, interiorRelativeDeriv e.2 (Λ h) - interiorRelativeDeriv e.1 (Λ h) =
        interiorRelativeDeriv e'.2 h - interiorRelativeDeriv e'.1 h) →
      (markedItemForm μ α ε u' (k, e)).comp T = markedItemForm μ α ε u (k, e') := by
    intro k e e' h h'
    have hform : ∀ {m : ℕ} (β : EuclideanSpace ℝ (Fin (n + 1)) →
        (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ),
        (edgeTerm β ε u' e).compContinuousLinearMap T = edgeTerm β ε u e' := fun β => by
      rw [edgeTerm, edgeTerm, h]
      ext z
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      congr 1
      funext l
      exact Prod.ext rfl (h' _)
    cases k <;> exact Sigma.ext rfl (heq_of_eq (hform _))
  have hfix : ∀ w, w ≠ b → ∀ h, interiorRelativeDeriv w (Λ h) = interiorRelativeDeriv w h :=
    fun w hw h => by rw [hΛ, interiorRelativeDeriv_pointReflectionLinear, if_neg hw]
  have hbΛ : ∀ h, interiorRelativeDeriv b (Λ h) =
      interiorRelativeDeriv a h + interiorRelativeDeriv c h - interiorRelativeDeriv b h :=
    fun h => by rw [hΛ, interiorRelativeDeriv_pointReflectionLinear, if_pos rfl]
  set fr := Fin.append (fun l => ((v l, 0) : InteriorSpace n j))
    fun l => (0, interiorFrame n j l) with hfr
  have hlist : (A.map (·.comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n j 1))) ++
        ((s, (a, b)) :: (t, (b, c)) :: R).map (markedItemForm μ α ε u')).map (·.comp T) =
      A.map (·.comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n j 1))) ++
        ((s, (b, c)) :: (t, (a, b)) :: R).map (markedItemForm μ α ε u) := by
    simp only [List.map_append, List.map_cons, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun x _ => rfl) ?_
    simp only [List.cons.injEq]
    refine ⟨hedge _ _ _ (by rw [hrb, hra]; abel) fun h => by rw [hbΛ, hfix _ ha]; abel,
      hedge _ _ _ (by rw [hrb, hrc]; abel) fun h => by rw [hbΛ, hfix _ hc]; abel,
      List.map_congr_left fun e he => hedge e.1 e.2 e.2 ?_ fun h => ?_⟩
    · rw [interiorRelative_pointReflection u (hR e he).1,
        interiorRelative_pointReflection u (hR e he).2]
    · rw [hfix _ (hR e he).1, hfix _ (hR e he).2]
  have hT : (T : InteriorSpace n j → InteriorSpace n j) ∘ fr =
      Fin.append (fun l => ((v l, 0) : InteriorSpace n j))
        (LinearMap.inr ℝ (EuclideanSpace ℝ (Fin (n + 1))) (ConfigurationVector n j 1) ∘
          Λ.toLinearMap ∘ coordinateBasis n j 1) := by
    funext l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simp [T, fr]
    · simp [T, fr, coordinateBasis_eq_interiorFrame]
  have h2 := wedgeValue_map_comp (A.map (·.comp (ContinuousLinearMap.fst ℝ _ _)) ++
    ((s, (a, b)) :: (t, (b, c)) :: R).map (markedItemForm μ α ε u')) T fr
  rw [hlist, hT] at h2
  refine h2.trans ?_
  rw [← wedgeForm_apply (N := d + (j * (n + 1) + 1 * n)), apply_append_eq_det_mul,
    det_pointReflectionLinear ha hc, coordinateBasis_eq_interiorFrame, wedgeForm_apply]
  rfl

variable {μ α}

/-- **Each point the head of at most one edge**: the markings add up to zero. -/
theorem markedTotal_eq_zero_of_nodup (hq : q + 1 = n)
    (hμ : ∀ w, w ≠ 0 → ∀ (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) (i : Fin q) (c : ℝ), v i = (0, c • w) → μ w v = 0)
    (hα : ∀ w, w ≠ 0 → ∀ (v : Fin n → EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) (c : ℝ), v i = (0, c • w) → α w v = 0)
    (hj : 1 ≤ j) {es : List (Fin (j + 2) × Fin (j + 2))} (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (hsnd : (es.map Prod.snd).Nodup) : markedTotal μ α A es v = 0 := by
  have hc : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hff : ∀ (pre post : List (Bool × (Fin (j + 2) × Fin (j + 2)))) x y,
      markedFace μ α A (pre ++ (false, x) :: (false, y) :: post) v =
        (-1) ^ n * markedFace μ α A (pre ++ (false, y) :: (false, x) :: post) v := by
    intro pre post x y
    have hsq : (-1 : ℝ) ^ (n * n) = (-1) ^ n :=
      neg_one_pow_congr (by rw [Nat.even_mul, or_self])
    have hval : ∀ ε (u : ConfigurationVector n j 1),
        markedValue μ α A (pre ++ (false, x) :: (false, y) :: post) v ε u =
          (-1) ^ n * markedValue μ α A (pre ++ (false, y) :: (false, x) :: post) v ε u := by
      intro ε u
      simp only [markedValue, List.map_append, List.map_cons, ← List.append_assoc]
      rw [wedgeValue_swap_middle, show (-1 : ℝ) ^ ((markedItemForm μ α ε u (false, x)).1 *
        (markedItemForm μ α ε u (false, y)).1) = (-1) ^ n from hsq]
    simp only [markedFace, hval, integral_const_mul, mul_sub]
  have hgf : ∀ (pre post : List (Bool × (Fin (j + 2) × Fin (j + 2)))) x y,
      markedFace μ α A (pre ++ (true, x) :: (false, y) :: post) v =
        markedFace μ α A (pre ++ (false, y) :: (true, x) :: post) v := by
    intro pre post x y
    have heven : (-1 : ℝ) ^ (q * n) = 1 := by
      refine Even.neg_one_pow ?_
      rw [← hq]
      exact Nat.even_mul_succ_self q
    have hval : ∀ ε (u : ConfigurationVector n j 1),
        markedValue μ α A (pre ++ (true, x) :: (false, y) :: post) v ε u =
          markedValue μ α A (pre ++ (false, y) :: (true, x) :: post) v ε u := by
      intro ε u
      simp only [markedValue, List.map_append, List.map_cons, ← List.append_assoc]
      rw [wedgeValue_swap_middle, show (-1 : ℝ) ^ ((markedItemForm μ α ε u (true, x)).1 *
        (markedItemForm μ α ε u (false, y)).1) = 1 from heven, one_mul]
    simp only [markedFace, hval]
  set Φ := fun L => markedFace μ α A L v
  have htotal : markedTotal μ α A es v =
      (-1) ^ degreeSum A * markSum ((-1) ^ n) Φ (Prod.mk false) (Prod.mk true) [] es := by
    rw [markSum_eq_sum, markedTotal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add, Nat.mul_comm k.1, pow_mul, mul_assoc]
    rfl
  rw [htotal]
  refine mul_eq_zero_of_right _ ?_
  rcases exists_moving_or_reflecting hj hloop hsnd with
    ⟨v₀, a, ha, h⟩ | ⟨i, a, c, rest, ha, hcb, hrest, hperm⟩
  · rw [markSum_eq_sum]
    refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_
    exact markedFace_eq_zero_of_moving A v hμ hα hj ha
      (fun e he => hloop _ (mem_markedList he)) fun e he => h _ (mem_markedList he)
  obtain ⟨σ, -, hσ⟩ := exists_markSum_perm (Φ := Φ) (g := Prod.mk true) hc hff hgf hperm
  rw [hσ]
  refine mul_eq_zero_of_right _ ?_
  -- the markings away from the point
  have haway : markSum ((-1) ^ n) Φ (Prod.mk false) (Prod.mk true)
      [(false, (a, i.succ.succ)), (false, (i.succ.succ, c))] rest = 0 := by
    rw [markSum_eq_sum]
    refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_
    have h1 := markedFace_reflection μ α A v ha hcb false false
      (R := markedList rest k) fun e he => hrest _ (mem_markedList he)
    have h2 := hff [] (markedList rest k) (i.succ.succ, c) (a, i.succ.succ)
    rw [List.nil_append, List.nil_append, h1, pow_succ] at h2
    rcases neg_one_pow_eq_or ℝ n with hs | hs <;>
    · rw [hs] at h2
      show markedFace μ α A ((false, (a, i.succ.succ)) :: (false, (i.succ.succ, c)) ::
        markedList rest k) v = 0
      linarith
  simp only [markSum, List.nil_append, List.cons_append, List.map_cons, haway, mul_zero, add_zero]
  have h3 := markedFace_reflection μ α A v ha hcb false true (R := rest.map (Prod.mk false))
    fun e he => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      exact hrest x hx
  have h4 := hgf [] (rest.map (Prod.mk false)) (a, i.succ.succ) (i.succ.succ, c)
  rw [List.nil_append, List.nil_append] at h4
  show markedFace μ α A _ v + (-1) ^ n * markedFace μ α A _ v = 0
  rw [h4, h3, pow_succ]
  ring

end QuantisationTheory.BVBFV
