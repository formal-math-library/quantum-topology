/-
A canonical coordinate of the classes high in the filtration of Lee homology vanishes when a
connected movie leads to a circle.
-/
import Canon.Lemmas.Lee.ConnectSumKnot
import Canon.Lemmas.Lee.PlaneMovieInvariance

/-!
# Lee classes of high grading along a connected movie to a circle

The maps of a connected movie carry the canonical class of the orientation to a nonzero multiple
of the canonical class of the orientation at the end, and all other canonical classes to
multiples of other ones.  So a class above the top grading of the end, shifted by the Euler
characteristic, has coordinate zero at that class.  This is the argument of Beliakova and Wehrli
for the bound of the Rasmussen invariant of links, read on the coordinates.

* `TopologicalFour.LeeBound.leeCoordEquiv_eq_zero_of_exactPatterns`
* `TopologicalFour.LeeBound.leeCoordEquiv_eq_zero_of_planeMovie`
* `TopologicalFour.LeeBound.leeCoordEquiv_eq_zero_of_presents`
-/

namespace TopologicalFour.LeeBound

open Diagram Diagram.PD KhovanovB

/-- Along steps with exact patterns, connected components and a history `x`, a class whose
grading, shifted by the steps, exceeds the greatest grading of the last diagram has coordinate
zero at `x 0`. -/
theorem leeCoordEquiv_eq_zero_of_exactPatterns {N : ℕ} {P : Fin (N + 1) → PD}
    (hP : ∀ k, (P k).IsPlanar) (o : ∀ k, (P k).Orientation)
    (Φ : ∀ k : Fin N, LeeHomology (P k.castSucc) →ₗ[ℚ] LeeHomology (P k.succ)) (δ : Fin N → ℤ)
    (hδ : ∀ (k : Fin N) (n : ℤ) (v : LeeHomology (P k.castSucc)),
      v ∈ leeFiltration (P k.castSucc) (o k.castSucc) n →
        Φ k v ∈ leeFiltration (P k.succ) (o k.succ) (n + δ k))
    (ρ : ∀ k : Fin N, (P k.castSucc).Component → (P k.succ).Component → Prop)
    (hM : ∀ k : Fin N, IsExactPattern (hP k.castSucc) (hP k.succ) (Φ k) (ρ k))
    (hconn : ∀ f : ∀ k, (P k).Component → ZMod 2,
      (∀ (k : Fin N) C C', ρ k C C' → f k.castSucc C = f k.succ C') →
      ∀ k C k' C', f k C = f k' C')
    (x : ∀ k, {x : EnhancedState (P k) // x.IsAlternating})
    (hx : ∀ k : Fin N, leeCoordEquiv (hP k.succ)
      (Φ k (leeCanonical (hP k.castSucc) (x k.castSucc))) (x k.succ) ≠ 0)
    [Nonempty (P 0).Component] [Nonempty (P (Fin.last N)).Component]
    {n : ℤ} (hn : sMax (P (Fin.last N)) (o (Fin.last N)) < n + ∑ k, δ k)
    {v : LeeHomology (P 0)} (hv : v ∈ leeFiltration (P 0) (o 0) n) :
    leeCoordEquiv (hP 0) v (x 0) = 0 := by
  classical
  have : ∀ k, Nonempty (P k).Component := Histories.nonempty_of_connected ρ hconn
  let A : Fin (N + 1) → Type := fun k => {x : EnhancedState (P k) // x.IsAlternating}
  let W : ∀ k : Fin N, A k.castSucc → A k.succ → ℚ := fun k a b =>
    leeCoordEquiv (hP k.succ) (Φ k (leeCanonical (hP k.castSucc) a)) b
  let R : ∀ k : Fin N, A k.castSucc → A k.succ → Prop := fun k a b => W k a b ≠ 0
  let c : ∀ k, A k → ℚ := fun k a =>
    leeCoordEquiv (hP (Fin.last N)) (stepsMap Φ k (leeCanonical (hP k) a)) (x (Fin.last N))
  have hc : ∀ (k : Fin N) (a : A k.castSucc), c k.castSucc a = ∑ b, W k a b * c k.succ b := by
    intro k a
    have e := eq_sum_leeCanonical (hP k.succ) (Φ k (leeCanonical (hP k.castSucc) a))
    simp only [c, stepsMap_castSucc, LinearMap.comp_apply]
    rw [e, map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
  have huniq : ∀ (k₀ : Fin (N + 1)) (h h' : ∀ k, A k), Histories.IsHistoryFrom R k₀ h →
      Histories.IsHistoryFrom R k₀ h' → h k₀ = h' k₀ → ∀ j, k₀ ≤ j → h j = h' j :=
    fun k₀ h h' hh hh' e j hj => Histories.eq_of_isHistoryFrom
      (C := fun k => (P k).Component)
      (fun k => altDiff (P k).isNumbering_edgeComponent)
      (fun k => altDiff_add (P k).isNumbering_edgeComponent)
      (fun k _ _ => eq_of_altDiff_eq_zero (P k).isNumbering_edgeComponent)
      ρ _ (fun k a b a' b' hab => (hM k).2 a b a' b' hab) hconn hh hh' e hj
  -- a nonzero entry of the composite comes from a history, and the entry of `x` is not zero
  have key : ∀ k, (∀ a, c k a ≠ 0 → ∃ h : ∀ k, A k, Histories.IsHistoryFrom R k h ∧ h k = a ∧
      h (Fin.last N) = x (Fin.last N)) ∧ c k (x k) ≠ 0 := by
    intro k
    induction k using Fin.reverseInduction with
    | last =>
      have hlast : ∀ a, c (Fin.last N) a = if x (Fin.last N) = a then 1 else 0 := fun a => by
        simp only [c, stepsMap_last, LinearMap.id_apply, leeCoordEquiv_leeCanonical,
          Pi.single_apply]
      refine ⟨fun a ha => ⟨x, fun k hk => absurd hk (not_le.2 (Fin.castSucc_lt_last k)), ?_, rfl⟩,
        ?_⟩
      · by_contra hne
        exact ha (by rw [hlast, if_neg hne])
      · rw [hlast, if_pos rfl]
        exact one_ne_zero
    | cast k ih =>
      obtain ⟨ih₁, ih₂⟩ := ih
      have hex : ∀ a b, W k a b ≠ 0 → c k.succ b ≠ 0 → ∃ h : ∀ k, A k,
          Histories.IsHistoryFrom R k.castSucc h ∧ h k.castSucc = a ∧ h k.succ = b ∧
            h (Fin.last N) = x (Fin.last N) := by
        intro a b hab hb
        obtain ⟨h, hh, e, hl⟩ := ih₁ b hb
        refine ⟨Function.update h k.castSucc a, hh.update (by rw [e]; exact hab),
          Function.update_self .., ?_, ?_⟩
        · rw [Function.update_of_ne (Fin.castSucc_lt_succ (i := k)).ne', e]
        · rw [Function.update_of_ne (Fin.castSucc_lt_last k).ne', hl]
      refine ⟨fun a ha => ?_, ?_⟩
      · rw [hc] at ha
        obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
        obtain ⟨h, hh, ea, -, hl⟩ := hex a b (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)
        exact ⟨h, hh, ea, hl⟩
      · rw [hc, Finset.sum_eq_single (x k.succ)]
        · exact mul_ne_zero (hx k) ih₂
        · intro b _ hb
          by_contra hne
          obtain ⟨h, hh, ea, eb, -⟩ :=
            hex _ b (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)
          exact hb (eb.symm.trans (huniq _ h x hh (fun j _ => hx j) ea k.succ
            (Fin.castSucc_lt_succ (i := k)).le))
        · exact fun h => absurd (Finset.mem_univ _) h
  -- histories with the same end are equal
  have hdown : ∀ a, c 0 a ≠ 0 → a = x 0 := by
    intro a ha
    obtain ⟨h, hh, rfl, hl⟩ := (key 0).1 a ha
    refine eq_of_altDiff_eq_zero (P 0).isNumbering_edgeComponent ?_
    funext C
    obtain ⟨CN⟩ := (inferInstance : Nonempty (P (Fin.last N)).Component)
    refine (hconn (fun k => altDiff (P k).isNumbering_edgeComponent (h k) (x k))
      (fun k C C' hCC => ((hM k).2 _ _ _ _ (hh k (Fin.zero_le _))).1 (hx k) C C' hCC)
      0 C (Fin.last N) CN).trans ?_
    change altDiff _ (h (Fin.last N)) (x (Fin.last N)) CN = 0
    rw [hl]
    have h2 := congrFun (altDiff_add (P (Fin.last N)).isNumbering_edgeComponent
      (x (Fin.last N)) (x (Fin.last N)) (x (Fin.last N))) CN
    rw [Pi.add_apply] at h2
    exact add_eq_left.1 h2
  have h0 : stepsMap Φ 0 v = 0 := by
    have h1 := stepsMap_mem_leeFiltration o Φ δ hδ 0 n v hv
    have he : Finset.univ.filter (fun j : Fin N => (0 : Fin (N + 1)) ≤ j.castSucc) =
        Finset.univ := Finset.filter_true_of_mem fun j _ => Fin.zero_le _
    rw [he, leeFiltration_eq_bot_of_sMax_lt _ hn] at h1
    exact (Submodule.mem_bot ℚ).1 h1
  have h2 : leeCoordEquiv (hP (Fin.last N)) (stepsMap Φ 0 v) (x (Fin.last N)) =
      leeCoordEquiv (hP 0) v (x 0) * c 0 (x 0) := by
    conv_lhs => rw [eq_sum_leeCanonical (hP 0) v]
    rw [map_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single (x 0)]
    · rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
    · intro a _ ha
      rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_eq_zero_of_right _ (not_not.1 fun hne => ha (hdown a hne))
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [h0, map_zero] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_right (key 0).2

/-- A movie of plane diagrams is followed on labelled codes from any code of its first level. -/
theorem exists_movieSteps_of_planeMovie (M : PlaneMovie)
    (hM : ∀ T : ∀ i, Fin (M.level i).1 → Bool,
      (∀ (i : Fin M.length) a b, (M.step i).Rel a b → T i.castSucc a = T i.succ b) →
      ∀ i a j b, T i a = T j b)
    {ℓ₀ : Fin (M.level 0).1 → ℕ} {X₀ : LabelledCode ℕ} (hℓ₀ : Function.Injective ℓ₀)
    (hX₀ : (M.level 0).2.IsCodeOf ℓ₀ X₀) :
    ∃ (X : Fin (M.length + 1) → LabelledCode ℕ) (κ : Fin M.length → StepKind ℕ), X 0 = X₀ ∧
      (∀ k, ∃ ℓ, Function.Injective ℓ ∧ (M.level k).2.IsCodeOf ℓ (X k)) ∧
      (∀ k, IsMovieStep (κ k) (X k.castSucc) (X k.succ)) ∧ ∑ k, (κ k).degree = M.euler ∧
      ∀ f : ∀ k, (X k).code.Component → ZMod 2,
        (∀ (k : Fin M.length) C C', (κ k).Rel ((X k.castSucc).label C) ((X k.succ).label C') →
          f k.castSucc C = f k.succ C') →
        ∀ k C k' C', f k C = f k' C' := by
  classical
  let S : Fin (M.length + 1) → Type := fun k =>
    {s : (Fin (M.level k).1 → ℕ) × LabelledCode ℕ //
      Function.Injective s.1 ∧ (M.level k).2.IsCodeOf s.1 s.2}
  have H : ∀ (k : Fin M.length) (s : S k.castSucc), ∃ (κ : StepKind ℕ) (s' : S k.succ),
      IsMovieStep κ s.1.2 s'.1.2 ∧ κ.degree = (M.step k).euler ∧
        ∀ i j, (M.step k).Rel i j → κ.Rel (s.1.1 i) (s'.1.1 j) := by
    rintro k ⟨⟨ℓ, X⟩, hinj, hcode⟩
    obtain ⟨b, hb⟩ := Set.Finite.exists_notMem (Set.finite_range ℓ)
    obtain ⟨κ, ℓ', Y, hinj', -, hY, hmv, hdeg, hrel⟩ :=
      exists_isMovieStep_of_planeStep (M.step k) ℓ X b hinj hcode hb
    exact ⟨κ, ⟨(ℓ', Y), hinj', hY⟩, hmv, hdeg, hrel⟩
  choose κ next hnext using H
  let st : ∀ k, S k := Fin.induction ⟨(ℓ₀, X₀), hℓ₀, hX₀⟩ next
  have hsts : ∀ k : Fin M.length, st k.succ = next k (st k.castSucc) := fun k =>
    Fin.induction_succ _ _ k
  refine ⟨fun k => (st k).1.2, fun k => κ k (st k.castSucc), rfl,
    fun k => ⟨_, (st k).2.1, (st k).2.2⟩, fun k => ?_, ?_, fun f hf => ?_⟩
  · change IsMovieStep _ _ (st k.succ).1.2
    rw [hsts k]
    exact (hnext k _).1
  · exact Finset.sum_congr rfl fun k _ => (hnext k _).2.1
  · choose e he using fun k => (st k).2.2.exists_equiv (st k).2.1
    have hS := hM (fun k a => decide (f k ((e k).symm a) = 1)) fun k a b hab => by
      have hl : ∀ k a, (st k).1.2.label ((e k).symm a) = (st k).1.1 a := fun k a => by
        rw [he, Equiv.apply_symm_apply]
      simp only [hf k ((e k.castSucc).symm a) ((e k.succ).symm b) (by
        rw [hl, hl, hsts k]
        exact (hnext k _).2.2 a b hab)]
    intro k C k' C'
    have h1 := hS k (e k C) k' (e k' C')
    simp only [Equiv.symm_apply_apply, decide_eq_decide] at h1
    generalize f k C = u, f k' C' = w at h1 ⊢
    revert u w
    decide

/-- **The movie bound.**  Let a connected movie of Euler characteristic `χ` lead from a diagram
with components to a circle without crossings.  Then a class of filtration degree `p > 1 - χ` of
a code of the first diagram has coordinate zero at the canonical classes of the oriented
state. -/
theorem leeCoordEquiv_eq_zero_of_planeMovie (M : PlaneMovie)
    (hM : ∀ T : ∀ i, Fin (M.level i).1 → Bool,
      (∀ (i : Fin M.length) a b, (M.step i).Rel a b → T i.castSucc a = T i.succ b) →
      ∀ i a j b, T i a = T j b)
    {D₁ : PlaneDiagram 1} (h0 : 0 < (M.level 0).1)
    (hN : M.level (Fin.last M.length) = ⟨1, D₁⟩) (hD₁ : D₁.crossings = ∅)
    {ℓ₀ : Fin (M.level 0).1 → ℕ} {X₀ : LabelledCode ℕ} (hℓ₀ : Function.Injective ℓ₀)
    (hX₀ : (M.level 0).2.IsCodeOf ℓ₀ X₀)
    (x : {x : EnhancedState X₀.code // x.IsAlternating})
    (hx : x.1.state = X₀.code.orientedState X₀.orient) {p : ℤ} (hp : 1 < p + M.euler)
    {v : LeeHomology X₀.code} (hv : v ∈ leeFiltration X₀.code X₀.orient p) :
    leeCoordEquiv hX₀.isPlanar v x = 0 := by
  classical
  obtain ⟨X, κ, rfl, hcode, hstep, hdeg, hconn⟩ := exists_movieSteps_of_planeMovie M hM hℓ₀ hX₀
  have hP : ∀ k, (X k).code.IsPlanar := fun k => by
    obtain ⟨ℓ, -, h⟩ := hcode k
    exact h.isPlanar
  choose z hz using fun k => exists_isAlternating_orientedState (hP k) (X k).orient
  let y : ∀ k, {x : EnhancedState (X k).code // x.IsAlternating} := Function.update z 0 x
  have hy : ∀ k, (y k).1.state = (X k).code.orientedState (X k).orient := fun k => by
    obtain rfl | hk := eq_or_ne k 0
    · simp only [y, Function.update_self]
      exact hx
    · simp only [y, Function.update_of_ne hk]
      exact hz k
  choose Φ hfilt hpat hne using fun k : Fin M.length =>
    exists_linearMap_of_isMovieStep (hstep k) (hP k.castSucc) (hP k.succ) (y k.castSucc)
      (y k.succ) (hy _) (hy _)
  have hcard : ∀ k, Fintype.card (X k).code.Component = (M.level k).1 := fun k => by
    obtain ⟨ℓ, -, h⟩ := hcode k
    exact (X k).code.card_component.trans h.numComponents_eq
  have hN1 : (M.level (Fin.last M.length)).1 = 1 := congrArg Sigma.fst hN
  have : Nonempty (X 0).code.Component := Fintype.card_pos_iff.1 (by rw [hcard]; exact h0)
  have : Nonempty (X (Fin.last M.length)).code.Component :=
    Fintype.card_pos_iff.1 (by rw [hcard, hN1]; exact one_pos)
  have hs : sMax (X (Fin.last M.length)).code (X (Fin.last M.length)).orient = 1 := by
    obtain ⟨ℓ, -, h⟩ := hcode (Fin.last M.length)
    have key : ∀ L : PlaneLevel, L = ⟨1, D₁⟩ → ∀ ℓ : Fin L.1 → ℕ,
        L.2.IsCodeOf ℓ (X (Fin.last M.length)) →
        (X (Fin.last M.length)).code.numCrossings = 0 := by
      rintro _ rfl ℓ h
      exact h.presents.numCrossings_eq.trans (D₁.crossingNumber_eq_zero_iff.2 hD₁)
    have h1 := rasmussenS_of_numCrossings_eq_zero (X (Fin.last M.length)).orient h.isPlanar
      (key _ hN ℓ h) (h.numComponents_eq.trans hN1)
    unfold rasmussenS at h1
    omega
  have hres := leeCoordEquiv_eq_zero_of_exactPatterns (P := fun k => (X k).code) hP
    (fun k => (X k).orient) Φ (fun k => (κ k).degree) hfilt _ hpat hconn y hne
    (by rw [hs, hdeg]; exact hp) hv
  simpa only [y, Function.update_self] using hres

/-- The movie bound for a code that presents the first level with the orientation `o`. -/
theorem leeCoordEquiv_eq_zero_of_presents {D : PD} (hD : D.IsPlanar) {o : D.Orientation} {m : ℕ}
    {P : PlaneDiagram m} (h : D.Presents o P) (hm : 0 < m) (M : PlaneMovie)
    (hM : ∀ T : ∀ i, Fin (M.level i).1 → Bool,
      (∀ (i : Fin M.length) a b, (M.step i).Rel a b → T i.castSucc a = T i.succ b) →
      ∀ i a j b, T i a = T j b)
    {D₁ : PlaneDiagram 1} (h0 : M.level 0 = ⟨m, P⟩)
    (hN : M.level (Fin.last M.length) = ⟨1, D₁⟩) (hD₁ : D₁.crossings = ∅)
    (x : {x : EnhancedState D // x.IsAlternating}) (hx : x.1.state = D.orientedState o)
    {p : ℤ} (hp : 1 < p + M.euler) {v : LeeHomology D} (hv : v ∈ leeFiltration D o p) :
    leeCoordEquiv hD v x = 0 := by
  obtain ⟨comp, par, hmk⟩ := h
  obtain ⟨e, he⟩ := hmk.exists_componentEquiv
  let X₀ : LabelledCode ℕ := ⟨D, o, Fin.val ∘ e, Fin.val_injective.comp e.injective⟩
  have hX₀ : P.IsCodeOf Fin.val X₀ :=
    ⟨comp, par, hmk, fun d => congrArg Fin.val (he d), e.surjective.range_comp Fin.val⟩
  have aux : ∀ L : PlaneLevel, L = ⟨m, P⟩ → ∃ ℓ : Fin L.1 → ℕ,
      Function.Injective ℓ ∧ L.2.IsCodeOf ℓ X₀ ∧ 0 < L.1 := by
    rintro _ rfl
    exact ⟨_, Fin.val_injective, hX₀, hm⟩
  obtain ⟨ℓ, hℓ, hc, hpos⟩ := aux _ h0
  exact leeCoordEquiv_eq_zero_of_planeMovie M hM hpos hN hD₁ hℓ hc x hx hp hv

end TopologicalFour.LeeBound
