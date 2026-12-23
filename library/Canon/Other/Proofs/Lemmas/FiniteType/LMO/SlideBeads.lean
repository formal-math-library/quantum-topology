import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.StrandBeads
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.SlideAlgebra

/-!
# The beads of a band slide

In the algebra of a band slide the inverse zigzags and the kink close to powers of the correction
by the hump and to a framing factor at the circles: the slid circle keeps its power, the other
circle of the band takes up that power and its framing changes by the opposite of the sign of the
crossing, and all further circles keep theirs.

## Main results

* `Canon.FiniteType.LMO.iotaSeries_glue_slide_beads`.
-/

noncomputable section

namespace Canon.FiniteType

open Gluing StrandBlocks Kontsevich ChordSeries

section Beads

variable {R : Type*} [CommRing R] {N k : ℕ} {p : Fin k → List (Fin N × Bool)}

/-- One more action on a circle multiplies into the action on that circle. -/
theorem CircleChordSeries.connectSumAt_foldr_circles (c : Fin k) (x : CircleChordSeries R)
    (z : Fin k → CircleChordSeries R) (Y : ∀ m, FramedChordSpace R (Skeleton.circles k) m) :
    connectSumAt (X := Skeleton.circles k) (.inl c) x
        ((List.finRange k).foldr (fun i => connectSumAt (.inl i) (z i)) Y) =
      (List.finRange k).foldr (fun i => connectSumAt (.inl i)
        (Function.update z c (z c * x) i)) Y := by
  rw [connectSumAt_foldr (fun i : Fin k => (Sum.inl i : (Skeleton.circles k).Component))
    Sum.inl_injective c x z (List.nodup_finRange _) (List.mem_finRange _)]
  refine List.foldr_ext _ _ _ fun i _ W => ?_
  congr 1
  by_cases h : i = c <;> simp [h]

/-- Series on strands of one circle act on it by the product of their closures. -/
theorem ChordSeries.glue_component_prod_strands_mul_circle {β : Type*} (hp : IsGluing p)
    (c : Fin k) (ι : β → Fin 1 ↪ Fin N) (z : β → ChordSeries R 1) (L : List β)
    (hL : ∀ s ∈ L, (ι s 0, true) ∈ p c) (x : ChordSeries R N) :
    (fun n => FramedChordSpace.glue hp (component R N n
        ((L.map fun s => extendStrands (ι s) (z s)).prod * x))) =
      CircleChordSeries.connectSumAt (.inl c)
        (L.map fun s => glueCircle (isGluing_single true) (z s)).prod
        fun n => FramedChordSpace.glue hp (component R N n x) := by
  induction L with
  | nil => simp [CircleChordSeries.connectSumAt_one]
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    rw [glue_component_strand_mul_of_mem hp (hL a (List.mem_cons_self ..)),
      ih fun s hs => hL s (List.mem_cons_of_mem _ hs)]
    have h := CircleChordSeries.foldr_connectSumAt_mul (X := Skeleton.circles k) (ι := Unit)
      (fun _ => Sum.inl c) (fun _ _ _ => rfl)
      (fun _ => (L.map fun s => glueCircle (isGluing_single true) (z s)).prod)
      (fun _ => glueCircle (isGluing_single true) (z a)) (List.nodup_singleton ())
      fun n => FramedChordSpace.glue hp (component R N n x)
    simp only [List.foldr_cons, List.foldr_nil] at h
    rw [h, mul_comm]

end Beads

namespace LMO

variable {k m m' n : ℕ} {p : Fin (k + 2) → List (Fin m × Bool)}
  {p' : Fin (k + 2) → List (Fin m' × Bool)}

/-- The further circles do not meet the first two. -/
theorem succ_succ_ne_zero_one (d : Fin k) :
    d.succ.succ ≠ (0 : Fin (k + 2)) ∧ d.succ.succ ≠ (1 : Fin (k + 2)) :=
  ⟨Fin.succ_ne_zero _, fun h =>
    Fin.succ_ne_zero d (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))⟩

/-- Series chosen for the further circles, sorted by circle. -/
theorem prod_map_filter_succ_succ {A : Type*} [CommMonoid A] (z : Fin k → A) (j : Fin (k + 2)) :
    (((List.finRange k).filter fun d => d.succ.succ = j).map z).prod =
      Fin.cases 1 (Fin.cases 1 z) j := by
  induction j using Fin.cases with
  | zero => simp [Fin.succ_ne_zero]
  | succ j =>
    induction j using Fin.cases with
    | zero =>
      rw [List.filter_eq_nil_iff.2 fun d _ => by simp [(succ_succ_ne_zero_one d).2]]
      rfl
    | succ d =>
      rw [filter_finRange_eq_singleton (s := d) fun t => by simp]
      simp

/-- Products of series on single strands are central. -/
theorem commute_prod_extendStrands_one {R : Type} [CommRing R] {N : ℕ} {β : Type*}
    (ι : β → Fin 1 ↪ Fin N) (z : β → ChordSeries R 1) (L : List β) (x : ChordSeries R N) :
    Commute (L.map fun s => extendStrands (ι s) (z s)).prod x :=
  Commute.list_prod_left _ _ fun y hy => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy
    exact commute_extendStrands_one _ _ _

/-- Series on strands of the first circle, of the second and of the further ones act on the three
kinds of circles by their closures. -/
theorem glue_component_beads {R : Type} [CommRing R] {N : ℕ}
    {q : Fin (k + 2) → List (Fin N × Bool)} (hq : IsGluing q) {β₀ β₁ : Type*}
    (ι₀ : β₀ → Fin 1 ↪ Fin N) (ι₁ : β₁ → Fin 1 ↪ Fin N) (ι : Fin k → Fin 1 ↪ Fin N)
    (L₀ : List β₀) (L₁ : List β₁) (h₀ : ∀ s ∈ L₀, (ι₀ s 0, true) ∈ q 0)
    (h₁ : ∀ s ∈ L₁, (ι₁ s 0, true) ∈ q 1) (h : ∀ d, (ι d 0, true) ∈ q d.succ.succ)
    (z₀ : β₀ → ChordSeries R 1) (z₁ : β₁ → ChordSeries R 1) (z : Fin k → ChordSeries R 1)
    (W : ChordSeries R N) :
    (fun d => FramedChordSpace.glue hq (component R N d (W *
        ((L₀.map fun s => extendStrands (ι₀ s) (z₀ s)).prod *
          (L₁.map fun s => extendStrands (ι₁ s) (z₁ s)).prod *
          ((List.finRange k).map fun d => extendStrands (ι d) (z d)).prod)))) =
      (List.finRange (k + 2)).foldr (fun j => CircleChordSeries.connectSumAt (.inl j)
        (Fin.cases (L₀.map fun s => glueCircle (isGluing_single true) (z₀ s)).prod
          (Fin.cases (L₁.map fun s => glueCircle (isGluing_single true) (z₁ s)).prod
            fun d => glueCircle (isGluing_single true) (z d)) j))
        fun d => FramedChordSpace.glue hq (component R N d W) := by
  simp only [← (((commute_prod_extendStrands_one ι₀ z₀ L₀ W).mul_left
    (commute_prod_extendStrands_one ι₁ z₁ L₁ W)).mul_left
    (commute_prod_extendStrands_one ι z (List.finRange k) W)).eq]
  simp only [mul_assoc]
  rw [glue_component_prod_strands_mul_circle hq 0 ι₀ z₀ L₀ h₀,
    glue_component_prod_strands_mul_circle hq 1 ι₁ z₁ L₁ h₁,
    glue_component_prod_strands_mul hq ι (fun d => d.succ.succ) (fun _ => true) h z
      (List.finRange k),
    CircleChordSeries.connectSumAt_foldr_circles, CircleChordSeries.connectSumAt_foldr_circles]
  refine List.foldr_ext _ _ _ fun j _ Y => ?_
  congr 1
  simp only [Function.update_apply, prod_map_filter_succ_succ]
  induction j using Fin.cases with
  | zero => simp
  | succ j =>
    induction j using Fin.cases with
    | zero =>
      simp only [← Fin.succ_zero_eq_one, Fin.cases_succ, Fin.cases_zero]
      simp
    | succ d => simp [(succ_succ_ne_zero_one d).1, (succ_succ_ne_zero_one d).2]

/-- The algebra of a band slide with the beads closed up: powers of the correction by the hump,
and a change of framing on the circle that takes up the slid one. -/
theorem iotaSeries_glue_slide_beads (hp : IsGluing p) (hp' : IsGluing p')
    {f : Fin m' → Fin m} {κ μ : Fin m → Fin m'}
    (hdouble : ∀ z ∈ p 0, κ z.1 ≠ μ z.1 ∧ ∀ x, f x = z.1 ↔ x = κ z.1 ∨ x = μ z.1)
    (hsingle : ∀ s, s ∉ (p 0).map Prod.fst → ∀ x, f x = s ↔ x = κ s)
    (h0 : p' 0 = (p 0).map (Prod.map κ id))
    (h1 : p' 1 = (p 0).map (Prod.map μ id) ++ (p 1).map (Prod.map κ id))
    (h2 : ∀ e : Fin k, p' e.succ.succ = (p e.succ.succ).map (Prod.map κ id))
    {c i : Fin m} {P₀ P₁ : List (Fin m × Bool)} (hc : p 0 = P₀ ++ [(c, true)])
    (hi : p 1 = P₁ ++ [(i, true)])
    (P : Fin m → Fin 2 ↪ Fin m') (hP : ∀ q, q ∈ (p 0).map Prod.fst → P q 0 = μ q ∧ P q 1 = κ q)
    (ι₃ : Fin 3 ↪ Fin m') (hι₃ : ι₃ 0 = κ i ∧ ι₃ 1 = μ c ∧ ι₃ 2 = κ c)
    (L : List (Fin m)) (hL : L.Nodup) (hLc : c ∉ L) (hLC : ∀ q ∈ L, (q, true) ∈ p 0)
    (s : Fin k → Fin m) (hs : ∀ d, (s d, true) ∈ p d.succ.succ) (b : ℕ) (r : Fin k → ℕ)
    {H : ∀ l, ChordSpace ℂ Skeleton.circle l} {ν : UnframedCircleSeries ℂ}
    (hH : hump.IsKontsevichIntegral H) (hν : ν * UnframedCircleSeries.mk H = 1)
    {e : ℤ} (he : e = 1 ∨ e = -1) {F T W : ChordSeries ℂ m} (hTF : T * F = 1)
    {W' : ChordSeries ℂ m'}
    (hW' : ∀ Y : ChordSeries ℂ m', (∀ x, Commute Y x) → ∀ d,
      FramedChordSpace.glue hp' (component ℂ m' d (W' * Y)) =
        FramedChordSpace.glue hp' (component ℂ m' d
          (extendStrands (Equiv.swap (κ i) (μ c)).toEmbedding (pullStrands f T) *
            extendStrands ι₃ (extendStrands (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3)
                (capTurn kzSeries) * toChordSeries (blockCrossing {2} {0} {1} e kzSeries)) *
            pullStrands f F * (L.map fun q => extendStrands (P q) (capTurn kzSeries)).prod *
            pullStrands f W * (L.map fun q => extendStrands (P q) (cupTurn kzSeries)).prod *
            extendStrands (P c) (cupTurn kzSeries) * Y))) :
    iotaSeries n ((List.finRange (k + 2)).foldr (fun j => CircleChordSeries.connectSumAt (.inl j)
        (ν.deframe ^ (Fin.cases (L.length + 2) (Fin.cases (b + 1) r) j : ℕ)))
        fun d => FramedChordSpace.glue hp (component ℂ m d W)) =
      iotaSeries n ((List.finRange (k + 2)).foldr (fun j => CircleChordSeries.connectSumAt (.inl j)
        (ν.deframe ^ (Fin.cases (L.length + 2) (Fin.cases (L.length + b + 2) r) j : ℕ) *
          framingFactor (Fin.cases 0 (Fin.cases (-e) fun _ => 0) j)))
        fun d => FramedChordSpace.glue hp' (component ℂ m' d W')) := by
  obtain ⟨ν₁, hν₁⟩ := exists_mul_zigzagSeries_eq_one isDrinfeldSeries_kzSeries
  have hclose := glueCircle_eq_deframe_of_mul_zigzagSeries hH hν hν₁
  have h0e : GradedCompletion.component 0
      ((((-e : ℤ) : ℂ) / 2) • singleChord (R := ℂ) (0 : Fin 1) 0) = 0 := by
    simp [component_zero_singleChord]
  set X := GradedCompletion.exp _ h0e
  set K := join isGluing_zigzagPath (toChordSeries (assoc {2} {0} {1} kzSeries *
    halfBraid {0} {2} e * assoc {1} {2} {0} kzSeries)) with hKdef
  let one : Fin m → Fin 1 ↪ Fin m := fun q => ⟨fun _ => q, fun _ _ _ => Subsingleton.elim _ _⟩
  let one' : Fin m' → Fin 1 ↪ Fin m' := fun q => ⟨fun _ => q, fun _ _ _ => Subsingleton.elim _ _⟩
  -- the series further on the circles
  set V : ChordSeries ℂ m := extendStrands (one i) (ν₁ ^ (b + 2) * X) *
    ((List.finRange k).map fun d => extendStrands (one (s d)) (ν₁ ^ r d)).prod with hV
  have hfst : ∀ q ∈ L, q ∈ (p 0).map Prod.fst := fun q hq => List.mem_map_of_mem (hLC q hq)
  have key := iotaSeries_glue_slide (n := n) isDrinfeldSeries_kzSeries hp hp' hdouble hsingle h0
    h1 h2 hc hi one (fun _ => rfl) one' (fun _ => rfl) P hP ι₃ hι₃ L hL hLc hfst hν₁ e hTF W V
  have hc0 : (c, true) ∈ p 0 := by simp [hc]
  have hi1 : (i, true) ∈ p 1 := by simp [hi]
  have hin : i ∉ (p 0).map Prod.fst := fun h => by
    obtain ⟨⟨_, _⟩, hz, rfl⟩ := List.mem_map.1 h
    exact absurd (hp.eq_of_mem hz hi1) (by simp)
  have hsn : ∀ d, s d ∉ (p 0).map Prod.fst := fun d h => by
    obtain ⟨⟨q, o⟩, hz, rfl : q = s d⟩ := List.mem_map.1 h
    exact absurd (hp.eq_of_mem hz (hs d)) (Fin.succ_ne_zero _).symm
  -- the closures
  have hK : glueCircle (isGluing_single true) K * glueCircle (isGluing_single true)
      (ν₁ ^ (b + 2) * X) = ν.deframe ^ (b + 1) := by
    have h := deframe_mul_glueCircle_join_kink hH hν he
    rw [← hKdef] at h
    rw [glueCircle_single_mul, glueCircle_single_pow, hclose, glueCircle_exp_kink,
      show glueCircle (isGluing_single true) K * (ν.deframe ^ (b + 2) * framingFactor (-e)) =
        ν.deframe ^ (b + 1) * (ν.deframe * glueCircle (isGluing_single true) K *
          framingFactor (-e)) by ring,
      h, ← framingFactor_add, add_neg_cancel, framingFactor_zero, mul_one]
  have hAeq := glue_component_beads hp one (fun _ : Unit ⊕ Unit => one i)
    (fun d => one (s d)) (c :: c :: L) [.inl (), .inr ()]
    (by simpa [one] using ⟨hc0, hLC⟩) (fun _ _ => hi1) hs (fun _ => ν₁)
    (Sum.elim (fun _ => K) fun _ => ν₁ ^ (b + 2) * X) (fun d => ν₁ ^ r d) W
  have hA : (fun d => FramedChordSpace.glue hp (component ℂ m d
      (W * extendStrands (one c) (ν₁ * ν₁) * extendStrands (one i) K *
        (L.map fun q => extendStrands (one q) ν₁).prod * V))) =
      (List.finRange (k + 2)).foldr (fun j => CircleChordSeries.connectSumAt (.inl j)
        (ν.deframe ^ (Fin.cases (L.length + 2) (Fin.cases (b + 1) r) j : ℕ)))
        fun d => FramedChordSpace.glue hp (component ℂ m d W) := by
    refine Eq.trans ?_ (hAeq.trans (List.foldr_ext _ _ _ fun j _ Y => ?_))
    · have hKQ := (commute_extendStrands_one (one i) K
        (L.map fun q => extendStrands (one q) ν₁).prod).eq
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Sum.elim_inl,
        Sum.elim_inr, mul_one, hV, map_mul, mul_assoc]
      rw [← mul_assoc (extendStrands (one i) K)
        (L.map fun q => extendStrands (one q) ν₁).prod, hKQ, mul_assoc]
    · congr 1
      induction j using Fin.cases with
      | zero => simp [hclose, List.prod_replicate, pow_succ', mul_assoc]
      | succ j =>
        induction j using Fin.cases with
        | zero =>
          simp only [Fin.cases_succ, Fin.cases_zero, List.map_cons, List.map_nil, List.prod_cons,
            List.prod_nil, mul_one, Sum.elim_inl, Sum.elim_inr, hK]
        | succ d => simp [glueCircle_single_pow, hclose]
  have hVpull : pullStrands f V = extendStrands (one' (κ i)) (ν₁ ^ (b + 2) * X) *
      ((List.finRange k).map fun d => extendStrands (one' (κ (s d))) (ν₁ ^ r d)).prod := by
    have hpull : ∀ a, a ∉ (p 0).map Prod.fst → ∀ y : ChordSeries ℂ 1,
        pullStrands f (extendStrands (one a) y) =
        extendStrands (one' (κ a)) y := fun a ha y => by
      rw [pullStrands_extendStrands_of_fibres f (one a) (one' (κ a)) id
        (fun t => (hsingle a ha _).2 rfl)
        (fun x t hx => ⟨0, ((hsingle a ha x).1 hx).symm⟩), pullStrands_id]
    rw [hV, map_mul, hpull i hin, map_list_prod, List.map_map]
    exact congrArg (_ * List.prod ·) (List.map_congr_left fun d _ => hpull _ (hsn d) _)
  have hBeq := glue_component_beads hp' (fun q => one' (κ q))
    (Sum.elim (fun q => one' (μ q)) fun _ : Unit => one' (κ i)) (fun d => one' (κ (s d)))
    (c :: c :: L) (.inr () :: L.map .inl) (fun q hq => by
      rw [h0]
      exact List.mem_map.2 ⟨(q, true), by
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hc0
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hc0
        · exact hLC q hq, rfl⟩) (fun q hq => by
      rw [h1]
      rcases List.mem_cons.1 hq with rfl | hq
      · exact List.mem_append_right _ (List.mem_map.2 ⟨(i, true), hi1, rfl⟩)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
        exact List.mem_append_left _ (List.mem_map.2 ⟨(a, true), hLC a ha, rfl⟩))
    (fun d => by rw [h2]; exact List.mem_map.2 ⟨(s d, true), hs d, rfl⟩) (fun _ => ν₁)
    (Sum.elim (fun _ => ν₁) fun _ => ν₁ ^ (b + 2) * X) (fun d => ν₁ ^ r d) W'
  set Y := (L.map fun q => extendStrands (one' (μ q)) ν₁ * extendStrands (one' (κ q)) ν₁).prod *
    extendStrands (one' (κ c)) (ν₁ * ν₁) * pullStrands f V with hY
  have hYeq : Y = ((c :: c :: L).map fun q => extendStrands (one' (κ q)) ν₁).prod *
      ((Sum.inr () :: L.map Sum.inl).map fun q : Fin m ⊕ Unit => extendStrands
        (Sum.elim (fun q => one' (μ q)) (fun _ : Unit => one' (κ i)) q)
        (Sum.elim (fun _ => ν₁) (fun _ => ν₁ ^ (b + 2) * X) q)).prod *
      ((List.finRange k).map fun d => extendStrands (one' (κ (s d))) (ν₁ ^ r d)).prod := by
    have hsplit : ∀ l : List (Fin m),
        (l.map fun q => extendStrands (one' (μ q)) ν₁ * extendStrands (one' (κ q)) ν₁).prod =
        (l.map fun q => extendStrands (one' (κ q)) ν₁).prod *
          (l.map fun q => extendStrands (one' (μ q)) ν₁).prod := fun l => by
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.prod_cons, ih]
        rw [(commute_extendStrands_one (one' (μ a)) ν₁ (extendStrands (one' (κ a)) ν₁)).eq]
        exact (commute_extendStrands_one (one' (μ a)) ν₁ _).mul_mul_mul_comm _ _
    rw [hY, hVpull, hsplit]
    simp only [List.map_cons, List.map_map, Function.comp_def, List.prod_cons, Sum.elim_inl,
      Sum.elim_inr, map_mul, mul_assoc]
    set C := extendStrands (one' (κ c)) ν₁
    set A := (L.map fun q => extendStrands (one' (μ q)) ν₁).prod
    set B := (L.map fun q => extendStrands (one' (κ q)) ν₁).prod
    have hC : ∀ x, Commute C x := commute_extendStrands_one _ _
    have hI : ∀ (y : ChordSeries ℂ 1) x, Commute (extendStrands (one' (κ i)) y) x :=
      commute_extendStrands_one _
    rw [← mul_assoc B A, ← mul_assoc C C, ← mul_assoc (B * A) (C * C),
      ← (((hC (B * A)).mul_left (hC (B * A)))).eq]
    simp only [mul_assoc]
    rw [← mul_assoc A (extendStrands (one' (κ i)) (ν₁ ^ (b + 2))), ← (hI _ A).eq, mul_assoc,
      ← mul_assoc A (extendStrands (one' (κ i)) X), ← (hI _ A).eq, mul_assoc]
  have hB : (fun d => FramedChordSpace.glue hp' (component ℂ m' d (W' * Y))) =
      (List.finRange (k + 2)).foldr (fun j => CircleChordSeries.connectSumAt (.inl j)
        (ν.deframe ^ (Fin.cases (L.length + 2) (Fin.cases (L.length + b + 2) r) j : ℕ) *
          framingFactor (Fin.cases 0 (Fin.cases (-e) fun _ => 0) j)))
        fun d => FramedChordSpace.glue hp' (component ℂ m' d W') := by
    rw [hYeq]
    refine hBeq.trans (List.foldr_ext _ _ _ fun j _ Z => ?_)
    congr 1
    induction j using Fin.cases with
    | zero =>
      simp [hclose, List.prod_replicate, pow_succ', mul_assoc, framingFactor_zero]
    | succ j =>
      induction j using Fin.cases with
      | zero =>
        simp only [Fin.cases_succ, Fin.cases_zero, List.map_cons, List.map_map, Function.comp_def,
          Sum.elim_inl, Sum.elim_inr, List.prod_cons, glueCircle_single_mul, glueCircle_single_pow,
          hclose, X, glueCircle_exp_kink, List.map_const', List.prod_replicate]
        ring
      | succ d => simp [glueCircle_single_pow, hclose, framingFactor_zero]
  have hcen : ∀ x, Commute Y x := fun x => by
    have h : ∀ {β : Type} (ι : β → Fin 1 ↪ Fin m') (z : β → ChordSeries ℂ 1) (l : List β) y,
        Commute (l.map fun s => extendStrands (ι s) (z s)).prod y := fun ι z l y =>
      Commute.list_prod_left _ _ fun u hu => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hu
        exact commute_extendStrands_one _ _ _
    rw [hYeq]
    exact ((h _ _ _ x).mul_left (h _ _ _ x)).mul_left (h _ _ _ x)
  rw [← hA, ← hB, ← key]
  refine congrArg _ (funext fun d => ?_)
  rw [hW' _ hcen]
  simp only [hY, mul_assoc]

end LMO

end Canon.FiniteType

end
