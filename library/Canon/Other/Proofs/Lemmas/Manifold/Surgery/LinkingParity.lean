import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HandleSlideLinking
import Mathlib.Data.ZMod.Basic

/-!
# The linking matrix modulo two under Kirby moves

Whether the linking matrix is singular modulo two does not change under isotopy, blow-ups and
handle slides, so it separates Kirby equivalence classes.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon.SpatialFramedLink

/-- An entry of the linking matrix modulo two. -/
def linkingParity (L : SpatialFramedLink) (i k : Fin L.numComponents) : ZMod 2 :=
  L.linkingMatrix i k

/-- The linking matrix is singular modulo two. -/
def HasOddKernel (L : SpatialFramedLink) : Prop :=
  ∃ x : Fin L.numComponents → ZMod 2, x ≠ 0 ∧ ∀ i, ∑ k, L.linkingParity i k * x k = 0

lemma linkingParity_self (L : SpatialFramedLink) (i : Fin L.numComponents) :
    L.linkingParity i i = L.framingNumber i := by
  simp [linkingParity, linkingMatrix]

lemma linkingParity_of_ne (L : SpatialFramedLink) {i k : Fin L.numComponents} (h : i ≠ k) :
    L.linkingParity i k = L.toLink.linkingNumber h := by
  simp [linkingParity, linkingMatrix, h]

lemma intCast_units_eq_one (a : ℤˣ) : ((a : ℤ) : ZMod 2) = 1 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> decide

lemma linkingParity_comm (L : SpatialFramedLink) (i k : Fin L.numComponents) :
    L.linkingParity i k = L.linkingParity k i := by
  rcases eq_or_ne i k with rfl | h
  · rfl
  · rw [linkingParity_of_ne L h, linkingParity_of_ne L h.symm, Link.linkingNumber,
      Link.linkingNumber, ← linkingNumber_comm (L.toLink.areDisjointLoops h)]

/-- A renumbering that keeps the matrix modulo two keeps singularity. -/
lemma hasOddKernel_iff_of_equiv {L L' : SpatialFramedLink}
    (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (h : ∀ i k, L'.linkingParity (e i) (e k) = L.linkingParity i k) :
    L.HasOddKernel ↔ L'.HasOddKernel := by
  constructor
  · rintro ⟨x, hx, hs⟩
    refine ⟨x ∘ e.symm, fun h0 => hx ?_, fun i => ?_⟩
    · funext k; simpa using congrFun h0 (e k)
    · obtain ⟨i, rfl⟩ := e.surjective i
      rw [← e.sum_comp]
      simpa [h] using hs i
  · rintro ⟨x, hx, hs⟩
    refine ⟨x ∘ e, fun h0 => hx ?_, fun i => ?_⟩
    · funext k; simpa using congrFun h0 (e.symm k)
    · have := hs (e i)
      rw [← e.sum_comp] at this
      simpa [h] using this

lemma linkingParity_reverseComponents (L : SpatialFramedLink) (r : Fin L.numComponents → Bool)
    (i k : Fin L.numComponents) :
    (L.reverseComponents r).linkingParity i k = L.linkingParity i k := by
  rcases eq_or_ne i k with rfl | h
  · exact (linkingParity_self (L.reverseComponents r) i).trans
      ((congrArg _ (framingNumber_reverseComponents L r i)).trans (linkingParity_self L i).symm)
  obtain ⟨σ, hσ⟩ := L.exists_linkingNumber_reverseComponents r h
  refine ((L.reverseComponents r).linkingParity_of_ne h).trans ?_
  rw [L.linkingParity_of_ne h, hσ, Int.cast_mul, intCast_units_eq_one, one_mul]

lemma hasOddKernel_iff_of_isIsotopic {A L' : SpatialFramedLink} (h : A.IsIsotopic L') :
    A.HasOddKernel ↔ L'.HasOddKernel := by
  obtain ⟨e, ψ, g, H, K⟩ := h
  refine hasOddKernel_iff_of_equiv e fun i k => ?_
  rcases eq_or_ne i k with rfl | hik
  · rw [linkingParity_self, linkingParity_self, framingNumber_eq_of_isotopy e ψ g H K i]
  · rw [linkingParity_of_ne _ (e.injective.ne hik), linkingParity_of_ne _ hik,
      Link.linkingNumber_eq_of_isotopy e ψ g H hik]

lemma hasOddKernel_reverseComponents (L : SpatialFramedLink) (r : Fin L.numComponents → Bool) :
    L.HasOddKernel ↔ (L.reverseComponents r).HasOddKernel :=
  @hasOddKernel_iff_of_equiv L (L.reverseComponents r) (Equiv.refl (Fin L.numComponents))
    (linkingParity_reverseComponents L r)

lemma hasOddKernel_iff_of_isotopy {L L' : SpatialFramedLink} (h : L.IsIsotopicUnoriented L') :
    L.HasOddKernel ↔ L'.HasOddKernel :=
  let ⟨r, hr⟩ := h
  (hasOddKernel_reverseComponents L r).trans (hasOddKernel_iff_of_isIsotopic hr)

lemma linkingParity_eq_of_curves {L L' : SpatialFramedLink} {i k : Fin L.numComponents}
    {i' k' : Fin L'.numComponents} (hiff : i = k ↔ i' = k') (hi : L'.curve i' = L.curve i)
    (hk : L'.curve k' = L.curve k) (hv : L'.framing i' = L.framing i) :
    L'.linkingParity i' k' = L.linkingParity i k :=
  congrArg _ (linkingMatrix_eq_of_curves hiff hi hk hv)

/-- Loops separated by a ball are unlinked. -/
lemma linkingNumber_eq_zero_of_ball {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : AreDisjointLoops γ δ) {R : ℝ} (hγ : ∀ t, R < ‖γ t‖) (hδ : ∀ t, ‖δ t‖ ≤ R) :
    linkingNumber h = 0 := by
  have hn : ∀ w t s, γ s ≠ (1 - Real.smoothTransition w) • δ t := fun w t s e => by
    have h1 := hγ s
    rw [e, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one w))] at h1
    nlinarith [hδ t, norm_nonneg (δ t), Real.smoothTransition.nonneg w]
  refine linkingNumber_eq_of_hasLogShift h ?_
  have := hasLogShift_of_homotopy (a := 1) (k := 0)
    (F := fun w t => gaussPhase γ ((1 - Real.smoothTransition w) • δ t))
    (continuous_gaussPhase_comp h.contDiff_left h.periodic_left
      ((continuous_const.sub (Real.smoothTransition.continuous.comp continuous_fst)).smul
        (h.contDiff_right.continuous.comp continuous_snd)) fun p s => hn p.1 p.2 s)
    (fun w t => by simp [h.periodic_right t]) (fun w t => gaussPhase_ne_zero _ _)
    ⟨fun _ => Complex.log (gaussPhase γ 0), continuous_const, fun t => by
      simp [Complex.exp_log (gaussPhase_ne_zero γ 0)], fun t => by simp⟩ 0
  simpa using this

/-- A blow-up keeps singularity modulo two. -/
lemma hasOddKernel_iff_of_isUnitCircleAdded {A B : SpatialFramedLink}
    (h : A.IsUnitCircleAdded B) : A.HasOddKernel ↔ B.HasOddKernel := by
  obtain ⟨e, hK, hf, hk⟩ := h
  have hcirc : ∀ t, ‖B.curve (e none) t‖ ≤ 2 := fun t => by
    have h1 : B.curve (e none) t ∈ horizontalUnitCircle := hK ▸ mem_range_self t
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, h1.1, h1.2]
    norm_num
  have hone : B.linkingParity (e none) (e none) = 1 := by
    rw [linkingParity_self]
    rcases hf with h | h <;> simp [h]
  have hzero : ∀ k, B.linkingParity (e (some k)) (e none) = 0 := fun k => by
    rw [linkingParity_of_ne _ (e.injective.ne (Option.some_ne_none k)), Link.linkingNumber,
      linkingNumber_eq_zero_of_ball _ (R := 2) (fun t => by rw [(hk k).1]; exact (hk k).2.2 t)
        hcirc, Int.cast_zero]
  have hzero' : ∀ k, B.linkingParity (e none) (e (some k)) = 0 := fun k => by
    rw [linkingParity_comm, hzero]
  have hsame : ∀ i k, B.linkingParity (e (some i)) (e (some k)) = A.linkingParity i k := fun i k =>
    linkingParity_eq_of_curves (by simp [e.injective.eq_iff]) (hk i).1 (hk k).1 (hk i).2.1
  constructor
  · rintro ⟨x, hx, hs⟩
    refine ⟨fun b => (e.symm b).elim 0 x, fun h0 => hx ?_, fun b => ?_⟩
    · funext k; simpa using congrFun h0 (e (some k))
    · rw [← e.sum_comp, Fintype.sum_option]
      obtain ⟨o, rfl⟩ := e.surjective b
      cases o with
      | none => simp [hzero']
      | some i => simpa [hsame] using hs i
  · rintro ⟨y, hy, hs⟩
    have hy0 : y (e none) = 0 := by
      have := hs (e none)
      rw [← e.sum_comp, Fintype.sum_option] at this
      simpa [hone, hzero'] using this
    refine ⟨fun k => y (e (some k)), fun h0 => hy ?_, fun i => ?_⟩
    · funext b
      obtain ⟨o, rfl⟩ := e.surjective b
      cases o with
      | none => simpa using hy0
      | some k => simpa using congrFun h0 k
    · have := hs (e (some i))
      rw [← e.sum_comp, Fintype.sum_option] at this
      simpa [hsame, hzero] using this

/-- The effect of a slide of `i` over `j` on the matrix modulo two. -/
lemma hasOddKernel_iff_of_slide {L L' : SpatialFramedLink}
    (e : Fin L.numComponents ≃ Fin L'.numComponents) {i j : Fin L.numComponents} (hij : i ≠ j)
    (h₀ : ∀ k l, k ≠ i → l ≠ i → L'.linkingParity (e k) (e l) = L.linkingParity k l)
    (h₁ : ∀ k, k ≠ i → L'.linkingParity (e k) (e i) = L.linkingParity k i + L.linkingParity k j)
    (h₂ : L'.linkingParity (e i) (e i) = L.linkingParity i i + L.linkingParity j j) :
    L.HasOddKernel ↔ L'.HasOddKernel := by
  have h22 : ∀ a : ZMod 2, a + a = 0 := by decide
  have full : ∀ k l, L'.linkingParity (e k) (e l) = L.linkingParity k l +
      (if k = i then L.linkingParity j l else 0) + (if l = i then L.linkingParity k j else 0) +
      if k = i ∧ l = i then L.linkingParity j j else 0 := by
    intro k l
    by_cases hk : k = i <;> by_cases hl : l = i <;>
      simp only [hk, hl, if_true, if_false, and_self, and_false, false_and, add_zero]
    · rw [h₂, linkingParity_comm L j i]
      linear_combination -(h22 (L.linkingParity i j))
    · rw [linkingParity_comm, h₁ l hl, linkingParity_comm L l i, linkingParity_comm L l j]
    · exact h₁ k hk
    · exact h₀ k l hk hl
  -- Row `k` of the new matrix at the transformed vector, in the old one.
  set T : (Fin L.numComponents → ZMod 2) → Fin L.numComponents → ZMod 2 :=
    fun x l => x l + if l = j then x i else 0 with hT
  have row : ∀ (x : Fin L.numComponents → ZMod 2) (k : Fin L.numComponents),
      ∑ l, L'.linkingParity (e k) (e l) * T x l =
        (∑ l, L.linkingParity k l * x l) +
          if k = i then ∑ l, L.linkingParity j l * x l else 0 := by
    intro x k
    by_cases hk : k = i <;>
      simp only [hT, full, hk, if_true, if_false, true_and, false_and, add_mul, mul_add, ite_mul,
        zero_mul, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        hij.symm, add_zero]
    · linear_combination h22 (L.linkingParity j j * x i) + h22 (L.linkingParity i j * x i)
    · linear_combination h22 (L.linkingParity k j * x i)
  have hTT : ∀ x, T (T x) = x := fun x => by
    funext l
    simp only [hT, hij, if_false, add_zero]
    by_cases hl : l = j <;> simp [hl, add_assoc, h22]
  have hT0 : ∀ x, T x = 0 → x = 0 := fun x hx => by
    rw [← hTT x, hx]
    funext l
    simp [hT]
  constructor
  · rintro ⟨x, hx, hs⟩
    refine ⟨T x ∘ e.symm, fun h0 => hx (hT0 x ?_), fun b => ?_⟩
    · funext k; simpa using congrFun h0 (e k)
    · obtain ⟨b, rfl⟩ := e.surjective b
      rw [← e.sum_comp]
      simp only [Function.comp_apply, Equiv.symm_apply_apply, row, hs]
      simp
  · rintro ⟨y, hy, hs⟩
    refine ⟨T (y ∘ e), fun h0 => hy ?_, fun k => ?_⟩
    · funext b; simpa using congrFun (hT0 _ h0) (e.symm b)
    · have hr : ∀ m, (∑ l, L.linkingParity m l * T (y ∘ e) l) +
          (if m = i then ∑ l, L.linkingParity j l * T (y ∘ e) l else 0) = 0 := fun m => by
        rw [← row, hTT]
        have := hs (e m)
        rw [← e.sum_comp] at this
        simpa using this
      have hj := hr j
      rw [if_neg hij.symm, add_zero] at hj
      have hk := hr k
      rw [hj] at hk
      simpa using hk

/-- A handle slide in standard position keeps singularity modulo two. -/
lemma hasOddKernel_iff_of_isBandSlide {L L' : SpatialFramedLink} (h : L.IsBandSlide L') :
    L.HasOddKernel ↔ L'.HasOddKernel := by
  obtain ⟨e, i, j, a, b, hij, h₀, h₁, h₂⟩ := exists_linkingMatrix_of_isBandSlide h
  have two : (2 : ZMod 2) = 0 := by decide
  refine hasOddKernel_iff_of_slide e hij (fun k l hk hl => congrArg _ (h₀ k l hk hl))
    (fun k hk => ?_) ?_
  · simp [linkingParity, h₁ k hk, intCast_units_eq_one]
  · simp [linkingParity, h₂, two]

/-- Kirby equivalent links are singular modulo two together. -/
theorem hasOddKernel_iff_of_isKirbyEquivalent {L L' : SpatialFramedLink}
    (h : L.IsKirbyEquivalent L') : L.HasOddKernel ↔ L'.HasOddKernel := by
  induction h with
  | rel A B h =>
    rcases h with h | ⟨A', B', hA, hAB, hB⟩ | ⟨A', B', hA, hAB, hB⟩ | ⟨A', B', hA, hAB, hB⟩
    · exact hasOddKernel_iff_of_isotopy h
    · exact ((hasOddKernel_iff_of_isotopy hA).trans
        (hasOddKernel_iff_of_isUnitCircleAdded hAB)).trans (hasOddKernel_iff_of_isotopy hB)
    · exact (((hasOddKernel_iff_of_isotopy hA).trans
        (hasOddKernel_iff_of_isUnitCircleAdded hAB)).trans (hasOddKernel_iff_of_isotopy hB)).symm
    · exact ((hasOddKernel_iff_of_isotopy hA).trans
        (hasOddKernel_iff_of_isBandSlide hAB)).trans (hasOddKernel_iff_of_isotopy hB)
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Canon.SpatialFramedLink
