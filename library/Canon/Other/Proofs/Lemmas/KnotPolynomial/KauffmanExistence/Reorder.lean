import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanExistence.Crossover
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanExistence.Splitting

/-!
# Reordering the circles above a closed set

A circle just above a union of circles may be moved over all the others. A circle that crosses
itself is cut by a curl into two parts, one moved after the other; a simple one is pushed through
the others level by level.
-/

open Finset Function

namespace Canon

namespace UnorientedDiagram

open SkeinState (IsSkeinFamilyOn)

variable (D : UnorientedDiagram)

/-- A unimodal height with the passages of `W` lowest, ordered as by `h`. -/
def IsContinuation (π : Fin D.numCrossings → Fin 3) (W : Finset (Fin D.numCrossings × Fin 4))
    (h g : Fin D.numCrossings × Fin 4 → ℕ) : Prop :=
  D.IsUnimodalOn π univ g ∧ (∀ x ∈ W, ∀ y ∉ W, g x < g y) ∧
    ∀ x ∈ W, ∀ y ∈ W, (g x < g y ↔ h x < h y)

variable {D} {R : Type*} [CommRing R] [IsDomain R] {a : Rˣ} {ε z δ : R}
  {π : Fin D.numCrossings → Fin 3}
  {F : (Fin D.numCrossings → Fin 3) → (Fin D.numCrossings → Bool) → R}
  {W : Finset (Fin D.numCrossings × Fin 4)} {h : Fin D.numCrossings × Fin 4 → ℕ}

/-- A simple circle above `W` moves over the others. -/
theorem exists_continuation_iff_of_simple (hD : D.IsPlanar) (hε : ε * ε = 1)
    (hrel : (a : R) + ε * (↑a⁻¹ : R) = z * (δ + ε)) (hδε : δ + ε ≠ 0)
    (hF : IsSkeinFamilyOn ε z univ (fun _ => 2) F)
    (ih : ∀ π' : Fin D.numCrossings → Fin 3,
      (univ.filter (π' · = 2)).card < (univ.filter (π · = 2)).card →
      ∀ h, D.IsUnimodalOn π' univ h → D.HasStackValue a δ F π' h)
    (hW : D.IsCircleUnion π W) (hh : D.IsUnimodalOn π W h)
    {P : Finset (Fin D.numCrossings × Fin 4)} (hP : D.IsCircleUnion π P)
    (hconn : ∀ x ∈ P, ∀ y ∈ P, D.resolveSetoid π x y)
    (hsimple : ∀ d, π d = 2 → ¬ ((d, 0) ∈ P ∧ (d, 1) ∈ P)) (hWP : Disjoint W P)
    {x x' : Fin D.numCrossings × Fin 4} (hx : x ∈ P) (hx'W : x' ∉ W) (hx'P : x' ∉ P) :
    ∃ g g', D.IsContinuation π W h g ∧ D.IsContinuation π W h g' ∧
      (∀ y ∉ W, g x ≤ g y) ∧ (∀ y ∉ W, g' x' ≤ g' y) ∧
      (D.HasStackValue a δ F π g ↔ D.HasStackValue a δ F π g') := by
  have hR := ((IsCircleUnion.univ (D := D) π).sdiff hP).sdiff hW
  set Rr := (univ \ P) \ W with hRr
  obtain ⟨hP', hhP, hPfirst, -⟩ := exists_isUnimodalOn_start hP hx
  obtain ⟨hR', hhR, hRfirst, -⟩ := exists_isUnimodalOn_start hR (x := x')
      (by simp [hRr, hx'W, hx'P])
  set hK := D.stack W h hR' with hKdef
  have hWR : Disjoint W Rr := disjoint_sdiff
  have hK' : D.IsUnimodalOn π Pᶜ hK := by
    have := hh.union hhR hW hR hWR
    rwa [hRr, union_sdiff_of_subset, ← compl_eq_univ_sdiff] at this
    exact fun y hy => mem_sdiff.2 ⟨mem_univ _, disjoint_left.1 hWP hy⟩
  have hKc : D.IsCircleUnion π Pᶜ := by
    simpa [compl_eq_univ_sdiff] using (IsCircleUnion.univ (D := D) π).sdiff hP
  set g := D.stack (W ∪ P) (D.stack W h hP') hR' with hg
  set g' := D.stack Pᶜ hK hP' with hg'
  have hgu : D.IsUnimodalOn π univ g := by
    have := (hh.union hhP hW hP hWP).union hhR (hW.union hP) hR
      (disjoint_left.2 fun y hy hy' => by simp [hRr] at hy' hy; tauto)
    rwa [show W ∪ P ∪ Rr = univ from eq_univ_of_forall fun y => by simp [hRr]; tauto] at this
  have hgu' : D.IsUnimodalOn π univ g' := by
    have := hK'.union hhP hKc hP disjoint_compl_left
    rwa [show Pᶜ ∪ P = univ from eq_univ_of_forall fun y => by simp; tauto] at this
  have gW : ∀ y ∈ W, g y = h y := fun y hy => by
    rw [hg, stack_of_mem (mem_union_left _ hy), stack_of_mem hy]
  have gP : ∀ y ∈ P, g y = W.sup h + 1 + hP' y := fun y hy => by
    rw [hg, stack_of_mem (mem_union_right _ hy), stack_of_notMem (disjoint_right.1 hWP hy)]
  have gR : ∀ y, y ∉ W → y ∉ P → g y = (W ∪ P).sup (D.stack W h hP') + 1 + hR' y :=
    fun y h1 h2 => stack_of_notMem (by simp [h1, h2])
  have gWlt : ∀ y ∈ W, ∀ z ∉ W, g y < g z := fun y hy z hz => by
    by_cases hzP : z ∈ P
    · have := le_sup (f := h) hy; rw [gW y hy, gP z hzP]; omega
    · exact stack_lt (mem_union_left _ hy) (by simp [hz, hzP])
  have gPR : ∀ y ∈ P, ∀ z, z ∉ W → z ∉ P → g y < g z := fun y hy z h1 h2 =>
    stack_lt (mem_union_right _ hy) (by simp [h1, h2])
  have g'K : ∀ y, y ∉ P → g' y = hK y := fun y hy => stack_of_mem (by simp [hy])
  have g'P : ∀ y ∈ P, ∀ z, z ∉ P → g' z < g' y := fun y hy z hz =>
    stack_lt (by simp [hz]) (by simp [hy])
  have hKW : ∀ y ∈ W, hK y = h y := fun y hy => stack_of_mem hy
  have hKR : ∀ y, y ∉ W → hK y = W.sup h + 1 + hR' y := fun y hy => stack_of_notMem hy
  have gK : ∀ y z, y ∉ P → z ∉ P → (g y < g z ↔ hK y < hK z) := fun y z hy hz => by
    by_cases hyW : y ∈ W <;> by_cases hzW : z ∈ W
    · rw [gW y hyW, gW z hzW, hKW y hyW, hKW z hzW]
    · have := gWlt y hyW z hzW
      have : hK y < hK z := stack_lt hyW hzW
      omega
    · have := gWlt z hzW y hyW
      have : hK z < hK y := stack_lt hzW hyW
      omega
    · rw [gR y hyW hy, gR z hzW hz, hKR y hyW, hKR z hzW]; omega
  have hWsup : ∀ y ∈ W, hK y < W.sup h + 1 := fun y hy => by
    rw [hKW y hy]; have := le_sup (f := h) hy; omega
  refine ⟨g, g', ⟨hgu, gWlt, fun y hy z hz => by rw [gW y hy, gW z hz]⟩,
    ⟨hgu', fun y hy z hz => ?_, fun y hy z hz => ?_⟩, fun y hy => ?_, fun y hy => ?_,
    HasStackValue.crossover hD hε hrel hδε hF ih hP hconn hsimple hK'
      (t := W.sup h + 1) (t' := Pᶜ.sup hK + 1) hgu hgu' (fun d hd => ?_) fun d hd => ?_⟩
  · have hyP := disjoint_left.1 hWP hy
    by_cases hzP : z ∈ P
    · exact g'P z hzP y hyP
    · rw [g'K y hyP, g'K z hzP]; exact stack_lt hy hz
  · rw [g'K y (disjoint_left.1 hWP hy), g'K z (disjoint_left.1 hWP hz), hKW y hy, hKW z hz]
  · by_cases hyP : y ∈ P
    · have := hPfirst y hyP; rw [gP x hx, gP y hyP]; omega
    · exact (gPR x hx y hy hyP).le
  · by_cases hyP : y ∈ P
    · exact (g'P y hyP x' hx'P).le
    · have := hRfirst y (by simp [hRr, hy, hyP])
      rw [g'K x' hx'P, g'K y hyP, hKR x' hx'W, hKR y hy]; omega
  · refine decide_eq_decide.2 ?_
    have := hsimple d hd
    simp only [levelHeight]
    by_cases h0 : (d, 0) ∈ P <;> by_cases h1 : (d, 1) ∈ P
    · exact absurd ⟨h0, h1⟩ this
    all_goals simp only [h0, h1, if_true, if_false]
    · by_cases hw : (d, 1) ∈ W
      · have := gWlt _ hw _ (disjoint_right.1 hWP h0); have := hWsup _ hw; omega
      · have := gPR _ h0 _ hw h1; rw [hKR _ hw]; omega
    · by_cases hw : (d, 0) ∈ W
      · have := gWlt _ hw _ (disjoint_right.1 hWP h1); have := hWsup _ hw; omega
      · have := gPR _ h1 _ hw h0; rw [hKR _ hw]; omega
    · rw [gK _ _ h1 h0]; omega
  · refine decide_eq_decide.2 ?_
    have := hsimple d hd
    simp only [levelHeight]
    by_cases h0 : (d, 0) ∈ P <;> by_cases h1 : (d, 1) ∈ P
    · exact absurd ⟨h0, h1⟩ this
    all_goals simp only [h0, h1, if_true, if_false]
    · have := g'P _ h0 _ h1
      have := le_sup (f := hK) (mem_compl.2 h1)
      omega
    · have := g'P _ h1 _ h0
      have := le_sup (f := hK) (mem_compl.2 h0)
      omega
    · rw [g'K _ h0, g'K _ h1]; omega

/-- A height that differs at `c` alone from a continuation is one. -/
theorem isContinuation_of_eq_off {c : Fin D.numCrossings} {g H : Fin D.numCrossings × Fin 4 → ℕ}
    (hu : D.IsUnimodalOn π univ g) (hcW : ∀ v, (c, v) ∉ W)
    (hoff : ∀ y : Fin D.numCrossings × Fin 4, y.1 ≠ c → g y = H y)
    (hv : ∀ v, g (c, v) = H (c, 0) ∨ g (c, v) = H (c, 2)) (hHW : ∀ y ∈ W, H y = h y)
    (hlow : ∀ y ∈ W, ∀ w ∉ W, H y < H w) : D.IsContinuation π W h g := by
  have hsame : ∀ y ∈ W, g y = H y := fun y hy => hoff y fun e => hcW y.2 (by rw [← e]; exact hy)
  refine ⟨hu, fun y hy w hw => ?_, fun y hy w hw => ?_⟩
  · rw [hsame y hy]
    by_cases hwc : w.1 = c
    · obtain ⟨d, v⟩ := w
      obtain rfl : d = c := hwc
      rcases hv v with e | e <;> rw [e] <;> exact hlow y hy _ (hcW _)
    · rw [hoff w hwc]; exact hlow y hy w hw
  · rw [hsame y hy, hsame w hw, hHW y hy, hHW w hw]

/-- A split height with the crossing undone, and what its value says. -/
theorem exists_split_height (hD : D.IsPlanar) (hδ : δ ≠ 0)
    (hF : IsSkeinFamilyOn ε z univ (fun _ => 2) F)
    (ih : ∀ π' : Fin D.numCrossings → Fin 3,
      (univ.filter (π' · = 2)).card < (univ.filter (π · = 2)).card →
      ∀ h, D.IsUnimodalOn π' univ h → D.HasStackValue a δ F π' h)
    {c : Fin D.numCrossings} (hc : π c = 2) {i : Fin 3} (hi : i ≠ 2)
    (hsep : ¬ D.resolveSetoid (update π c i) (c, 0) (c, 2))
    {M : Finset (Fin D.numCrossings × Fin 4)} (hM : D.IsCircleUnion (update π c i) M)
    {k k' : Fin D.numCrossings × Fin 4 → ℕ} (hk : D.IsUnimodalOn (update π c i) M k)
    (hk' : D.IsUnimodalOn (update π c i) Mᶜ k') (hc₀ : (c, 0) ∈ M) (hc₂ : (c, 2) ∉ M)
    (hlast : ∀ y ∈ M, k y ≤ k (c, 0)) (hfirst : ∀ y ∉ M, k' (c, 2) ≤ k' y) :
    ∃ g, D.IsUnimodalOn π univ g ∧ D.heightPattern g c = false ∧
      (∀ y : Fin D.numCrossings × Fin 4, y.1 ≠ c → g y = D.stack M k k' y) ∧
      (∀ v, g (c, v) = D.stack M k k' (c, 0) ∨ g (c, v) = D.stack M k k' (c, 2)) ∧
      IsSplitAt π M c (D.heightPattern g) ∧
      (D.HasStackValue a δ F π g ↔ δ * F π (D.heightPattern g) =
        (↑(a ^ (if decide (i = 0) ^^ D.heightPattern g c then (1 : ℤ) else -1)) : R) *
          F (update π c i) (D.heightPattern g)) := by
  have hMc : D.IsCircleUnion (update π c i) Mᶜ := by
    simpa [compl_eq_univ_sdiff] using (IsCircleUnion.univ (D := D) _).sdiff hM
  have hu : D.IsUnimodalOn (update π c i) univ (D.stack M k k') := by
    have := hk.union hk' hM hMc disjoint_compl_right
    rwa [union_compl] at this
  have h₁ : ∀ y ∈ M, D.stack M k k' y ≤ D.stack M k k' (c, 0) := fun y hy => by
    rw [stack_of_mem hy, stack_of_mem hc₀]; exact hlast y hy
  have h₂ : ∀ y ∉ M, D.stack M k k' (c, 2) ≤ D.stack M k k' y := fun y hy => by
    rw [stack_of_notMem hy, stack_of_notMem hc₂]; have := hfirst y hy; omega
  obtain ⟨g, hg, hgc, hoff, hv⟩ := hu.unsmooth (u := 0) hi (update_self ..) (Or.inl rfl)
    (stack_lt hc₀ hc₂)
    (fun y ⟨e, e'⟩ => by
      by_cases hy : y ∈ M
      · exact absurd e (h₁ y hy).not_gt
      · exact absurd e' (h₂ y hy).not_gt)
    (by
      rw [show univ.filter (fun x => D.stack M k k' x < D.stack M k k' (c, 0) + 1) = M from ?_]
      · exact cutCard_eq_zero.2 fun y hy => (hM y hy).1
      ext y
      by_cases hy : y ∈ M
      · have := h₁ y hy; simp [hy]; omega
      · have : D.stack M k k' (c, 0) < D.stack M k k' y := stack_lt hc₀ hy; simp [hy]; omega)
    false
  rw [update_idem, ← hc, update_eq_self] at hg
  refine ⟨g, hg, hgc, hoff, hv, fun d hd hne => ?_, hasStackValue_iff_mul_eq (a := a) hD hδ hF hi hc
    hsep (ih _ (SkeinState.card_filter_update_lt hc hi) _ hu) hg
    (fun d _ hd => by simp [heightPattern, hoff, hd]) fun _ _ => rfl⟩
  have := IsSplitAt.of_lt (M := M) (c := c) (π := π) (fun y hy w hw =>
      stack_lt (h₁ := k) (h₂ := k') hy hw)
    d hd hne
  simpa [heightPattern, hoff (d, 0) hne, hoff (d, 1) hne] using this

/-- A circle with a crossing of its own moves over the others. -/
theorem exists_continuation_iff_of_self (hD : D.IsPlanar) (hε : ε * ε = 1) (hδ : δ ≠ 0)
    (hF : IsSkeinFamilyOn ε z univ (fun _ => 2) F)
    (ih : ∀ π' : Fin D.numCrossings → Fin 3,
      (univ.filter (π' · = 2)).card < (univ.filter (π · = 2)).card →
      ∀ h, D.IsUnimodalOn π' univ h → D.HasStackValue a δ F π' h)
    (hW : D.IsCircleUnion π W) (hh : D.IsUnimodalOn π W h)
    {P : Finset (Fin D.numCrossings × Fin 4)} (hP : D.IsCircleUnion π P)
    {c : Fin D.numCrossings} (hc : π c = 2) (hc₀ : (c, 0) ∈ P) (hc₁ : (c, 1) ∈ P)
    (hself : D.resolveSetoid π (c, 0) (c, 1)) (hWP : Disjoint W P)
    {x' : Fin D.numCrossings × Fin 4} (hx'W : x' ∉ W) (hx'P : x' ∉ P) :
    ∃ g g' y₀, D.IsContinuation π W h g ∧ D.IsContinuation π W h g' ∧ y₀ ∈ P ∧
      (∀ y ∉ W, g y₀ ≤ g y) ∧ (∀ y ∉ W, g' x' ≤ g' y) ∧
      (D.HasStackValue a δ F π g ↔ D.HasStackValue a δ F π g') := by
  classical
  obtain ⟨col, hcol⟩ := D.exists_isOrientation π
  set i := D.orientedPairing col c with hidef
  have hi : i ≠ 2 := D.orientedPairing_ne_two col c
  have hsep := not_rel_update_orientedPairing hcol hc hself
  rw [← hidef] at hsep
  set π' := update π c i with hπ'
  have hπ'lt := SkeinState.card_filter_update_lt hc hi
  have hPc : ∀ v, (c, v) ∈ P := fun v => by
    have hr : ∀ s, D.resolve π (c, s) = (c, pairing 2 s) := fun s => by
      simp [UnorientedDiagram.resolve, hc]
    have h2 : (c, 2) ∈ P := by have := (hP _ hc₀).2; rwa [hr] at this
    have h3 : (c, 3) ∈ P := by have := (hP _ hc₁).2; rwa [hr] at this
    fin_cases v <;> assumption
  have hcW : ∀ v, (c, v) ∉ W := fun v => disjoint_right.1 hWP (hPc v)
  have hres : ∀ y : Fin D.numCrossings × Fin 4, y.1 ≠ c → D.resolve π' y = D.resolve π y :=
    fun y hy => by simp [hπ', UnorientedDiagram.resolve, hy]
  have hP' : D.IsCircleUnion π' P := hP.congr_resolve fun y hy => by
    by_cases hyc : y.1 = c
    · obtain ⟨d, v⟩ := y
      obtain rfl : d = c := hyc
      exact hPc _
    · rw [hres y hyc]; exact (hP y hy).2
  have hW' : D.IsCircleUnion π' W := hW.congr_resolve fun y hy => by
    rw [hres y fun e => hcW y.2 (by rw [← e]; exact hy)]; exact (hW y hy).2
  have hh' : D.IsUnimodalOn π' W h := hh.congr_resolve fun y hy =>
    hres y fun e => hcW y.2 (by rw [← e]; exact hy)
  obtain ⟨P₁, -, hP₁c, hcP₁, hP₁rel, -, -, -, -⟩ := exists_isUnimodalOn_circle π' (c, 0)
  have hP₁P : P₁ ⊆ P := fun y hy => (hP'.mem_iff_of_rel (hP₁rel y hy)).1 hc₀
  have hc₂ : (c, 2) ∉ P₁ := fun e => hsep (hP₁rel _ e)
  set P₂ := P \ P₁ with hP₂
  have hP₂c : D.IsCircleUnion π' P₂ := hP'.sdiff hP₁c
  set Rr := (univ \ P) \ W with hRr
  have hRc : D.IsCircleUnion π' Rr := ((IsCircleUnion.univ (D := D) π').sdiff hP').sdiff hW'
  obtain ⟨k₁, hk₁, hk₁first, -⟩ := exists_isUnimodalOn_start hP₁c hcP₁
  obtain ⟨k₂, hk₂, hk₂first, -⟩ := exists_isUnimodalOn_start hP₂c (x := (c, 2))
    (mem_sdiff.2 ⟨hPc 2, hc₂⟩)
  obtain ⟨r, hr, hrfirst, -⟩ := exists_isUnimodalOn_start hRc (x := x') (by simp [hRr, hx'W, hx'P])
  set ρ := fun y => P₁.sup k₁ - k₁ y with hρdef
  have hρ := hk₁.reverse hP₁c
  have dWP₁ : Disjoint W P₁ := hWP.mono_right hP₁P
  have dWR : Disjoint W Rr := disjoint_sdiff
  have dP₁R : Disjoint P₁ Rr := disjoint_left.2 fun y hy hy' => by
    simp [hRr] at hy'; exact hy'.1 (hP₁P hy)
  have dP₂R : Disjoint P₂ Rr := disjoint_left.2 fun y hy hy' => by
    simp [hRr] at hy'; exact hy'.1 (mem_sdiff.1 hy).1
  -- all but the upper part lowest, or `W` and the lower part
  set M₁ := W ∪ Rr ∪ P₁ with hM₁
  set M₂ := W ∪ P₁ with hM₂
  have hM₁c : D.IsCircleUnion π' M₁ := (hW'.union hRc).union hP₁c
  have hM₂c : D.IsCircleUnion π' M₂ := hW'.union hP₁c
  have hnM₁ : ∀ y, y ∉ M₁ ↔ y ∈ P₂ := fun y => by
    simp only [hM₁, hRr, hP₂, mem_union, mem_sdiff, mem_univ, true_and]
    by_cases hw : y ∈ W
    · simp [hw, disjoint_left.1 hWP hw]
    · by_cases hp : y ∈ P
      · simp [hw, hp]
      · simp [hw, hp]
  have hnM₂ : ∀ y, y ∉ M₂ ↔ y ∈ P₂ ∪ Rr := fun y => by
    simp only [hM₂, hRr, hP₂, mem_union, mem_sdiff, mem_univ, true_and]
    by_cases hw : y ∈ W
    · simp [hw, disjoint_left.1 hWP hw]
    · by_cases hp : y ∈ P
      · simp [hw, hp]
      · have : y ∉ P₁ := fun h => hp (hP₁P h)
        simp [hw, hp, this]
  have d₁ : Disjoint (W ∪ Rr) P₁ := disjoint_union_left.2 ⟨dWP₁, dP₁R.symm⟩
  have d₁' : Disjoint M₁ P₂ := disjoint_right.2 fun y hy => (hnM₁ y).2 hy
  have d₂' : Disjoint M₂ (P₂ ∪ Rr) := disjoint_right.2 fun y hy => (hnM₂ y).2 hy
  have hM₁c' : M₁ᶜ = P₂ := Finset.ext fun y => by rw [mem_compl, hnM₁]
  have hM₂c' : M₂ᶜ = P₂ ∪ Rr := Finset.ext fun y => by rw [mem_compl, hnM₂]
  have hρlast : ∀ y ∈ P₁, ρ y ≤ ρ (c, 0) := fun y hy => by
    have := hk₁first y hy
    simp only [hρdef]; omega
  have hc0W : (c, 0) ∉ W := hcW 0
  have hc0R : (c, 0) ∉ W ∪ Rr := by simp [hRr, hc0W, hc₀]
  have hc0M₁ : (c, 0) ∈ M₁ := mem_union_right _ hcP₁
  have hc0M₂ : (c, 0) ∈ M₂ := mem_union_right _ hcP₁
  have hc2P₂ : (c, 2) ∈ P₂ := mem_sdiff.2 ⟨hPc 2, hc₂⟩
  have hc2M₁ : (c, 2) ∉ M₁ := (hnM₁ _).2 hc2P₂
  have hc2M₂ : (c, 2) ∉ M₂ := (hnM₂ _).2 (mem_union_left _ hc2P₂)
  set kA := D.stack (W ∪ Rr) (D.stack W h r) ρ with hkA
  set kC := D.stack W h ρ with hkC
  set lC := D.stack P₂ k₂ r with hlC
  obtain ⟨gA, hgA, hgAc, hgAoff, hgAv, sA, hiffA⟩ := exists_split_height (a := a) hD hδ hF ih hc hi
    hsep hM₁c ((hh'.union hr hW' hRc dWR).union hρ (hW'.union hRc) hP₁c d₁) (hM₁c' ▸ hk₂)
    hc0M₁ hc2M₁
    (fun y hy => by
      by_cases hy' : y ∈ W ∪ Rr
      · exact (stack_lt hy' hc0R).le
      · rw [stack_of_notMem hy', stack_of_notMem (x := (c, 0)) hc0R]
        have := hρlast y ((mem_union.1 hy).resolve_left hy')
        simp only [hρdef] at this ⊢
        omega)
    (fun y hy => hk₂first y ((hnM₁ y).1 hy))
  obtain ⟨gC, hgC, hgCc, hgCoff, hgCv, sC, hiffC⟩ := exists_split_height (a := a) hD hδ hF ih hc hi
    hsep hM₂c (hh'.union hρ hW' hP₁c dWP₁) (hM₂c' ▸ hk₂.union hr hP₂c hRc dP₂R)
    hc0M₂ hc2M₂
    (fun y hy => by
      by_cases hy' : y ∈ W
      · exact (stack_lt hy' hc0W).le
      · rw [stack_of_notMem hy', stack_of_notMem (x := (c, 0)) hc0W]
        have := hρlast y ((mem_union.1 hy).resolve_left hy')
        simp only [hρdef] at this ⊢
        omega)
    (fun y hy => by
      by_cases hy' : y ∈ P₂
      · rw [stack_of_mem (x := (c, 2)) hc2P₂, stack_of_mem hy']; exact hk₂first y hy'
      · exact (stack_lt hc2P₂ hy').le)
  -- the middle pattern has the upper part over all, and the others over `M₂`
  set oB : Fin D.numCrossings → Bool := update
    (D.heightPattern fun y => if y ∈ M₂ then 0 else if y ∈ M₁ then 1 else 2) c false with hoB
  have hsB : ∀ {M : Finset (Fin D.numCrossings × Fin 4)}, M = M₁ ∨ M = M₂ →
      IsSplitAt π M c oB := fun {M} hM d hd hne => by
    rw [hoB, update_of_ne hne]
    refine IsSplitAt.of_lt (c := c) (π := π) (fun y hy w hw => ?_) d hd hne
    have hsub : M₂ ⊆ M₁ :=
      union_subset_union_left subset_union_left
    have := @hsub y
    rcases hM with rfl | rfl
    · have : w ∉ M₂ := fun h => hw (hsub h)
      simp [hy, hw, this]; split <;> omega
    · simp [hy, hw]; split <;> omega
  have hBc : oB c = false := update_self ..
  have move : ∀ {M : Finset (Fin D.numCrossings × Fin 4)}, D.IsCircleUnion π' M → (c, 0) ∈ M →
      (c, 2) ∉ M → ∀ {o o'}, IsSplitAt π M c o → IsSplitAt π M c o' → o c = o' c → _ → _ :=
    fun {M} hM h0 h2 {o o'} so so' hoo heq =>
      mul_eq_of_isSplitAt (a := a) hD hε hδ hF ih hc hi hM (u := 0) (Or.inl rfl) h0
        (by rw [show (0 : Fin 4) + 2 = 2 from rfl]; exact h2) so so' hoo heq
  have hvA : D.HasStackValue a δ F π gC ↔ D.HasStackValue a δ F π gA := by
    rw [hiffA, hiffC]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · exact move hM₁c hc0M₁ hc2M₁ (hsB (Or.inl rfl)) sA (hBc.trans hgAc.symm)
        (move hM₂c hc0M₂ hc2M₂ sC (hsB (Or.inr rfl)) (hgCc.trans hBc.symm) e)
    · exact move hM₂c hc0M₂ hc2M₂ (hsB (Or.inr rfl)) sC (hBc.trans hgCc.symm)
        (move hM₁c hc0M₁ hc2M₁ sA (hsB (Or.inl rfl)) (hgAc.trans hBc.symm) e)
  set A := D.stack M₁ kA k₂ with hA
  set C := D.stack M₂ kC lC with hC
  have hAW : ∀ y ∈ W, A y = h y := fun y hy => by
    rw [hA, stack_of_mem (mem_union_left _ (mem_union_left _ hy)), hkA,
      stack_of_mem (mem_union_left _ hy), stack_of_mem hy]
  have hCW : ∀ y ∈ W, C y = h y := fun y hy => by
    rw [hC, stack_of_mem (mem_union_left _ hy), hkC, stack_of_mem hy]
  have hAlow : ∀ y ∈ W, ∀ w ∉ W, A y < A w := fun y hy w hw =>
    stack_lt_of_subset (subset_union_left.trans subset_union_left)
      (fun y hy w _ hw => stack_lt_of_subset subset_union_left
        (fun y hy w _ hw => stack_lt hy hw) hy hw) hy hw
  have hClow : ∀ y ∈ W, ∀ w ∉ W, C y < C w := fun y hy w hw =>
    stack_lt_of_subset subset_union_left (fun y hy w _ hw => stack_lt hy hw) hy hw
  obtain ⟨y₀, hy₀, hy₀min⟩ := exists_min_image (univ.filter (· ∉ W)) gC
    ⟨(c, 0), by simp [hc0W]⟩
  refine ⟨gC, gA, y₀, isContinuation_of_eq_off hgC hcW hgCoff hgCv hCW hClow,
    isContinuation_of_eq_off hgA hcW hgAoff hgAv hAW hAlow, ?_,
    fun y hy => hy₀min y (by simp [hy]), fun y hy => ?_, hvA⟩
  · -- the circles of `P` come below the others in `gC`
    by_contra hy₀P
    have hy₀W : y₀ ∉ W := (mem_filter.1 hy₀).2
    have hy₀R : y₀ ∈ Rr := by simp [hRr, hy₀P, hy₀W]
    have hy₀c : y₀.1 ≠ c := fun e => hy₀P (by
      obtain ⟨d, v⟩ := y₀; obtain rfl : d = c := e; exact hPc v)
    have h1 := hy₀min (c, 0) (by simp [hc0W])
    rw [hgCoff y₀ hy₀c] at h1
    have h2 : C (c, 2) < C y₀ := by
      rw [hC, stack_of_notMem (x := (c, 2)) hc2M₂,
        stack_of_notMem (x := y₀) ((hnM₂ _).2 (mem_union_right _ hy₀R)), hlC]
      have := stack_lt (h₁ := k₂) (h₂ := r) hc2P₂ (disjoint_right.1 dP₂R hy₀R)
      omega
    have h3 : C (c, 0) < C (c, 2) := stack_lt hc0M₂ hc2M₂
    rcases hgCv 0 with e | e <;> rw [e] at h1 <;> omega
  · have hx'R : x' ∈ Rr := by simp [hRr, hx'W, hx'P]
    have hx'c : x'.1 ≠ c := fun e => hx'P (by
      obtain ⟨d, v⟩ := x'; obtain rfl : d = c := e; exact hPc v)
    have hx'M : x' ∈ M₁ := mem_union_left _ (mem_union_right _ hx'R)
    have key : ∀ w, w ∉ W → A x' ≤ A w := fun w hw => stack_le_of_mem hx'M
      (fun w _ hw => stack_le_of_mem (mem_union_right _ hx'R) (fun w hw₂ hw => by
        rw [stack_of_notMem hw, stack_of_notMem (x := x') hx'W]
        have := hrfirst w ((mem_union.1 hw₂).resolve_left hw)
        omega) hw) hw
    rw [hgAoff x' hx'c]
    by_cases hyc : y.1 = c
    · obtain ⟨d, v⟩ := y
      obtain rfl : d = c := hyc
      rcases hgAv v with e | e <;> rw [e] <;> exact key _ (hcW _)
    · rw [hgAoff y hyc]; exact key y hy

end UnorientedDiagram

end Canon
