import Canon.Other.Proofs.Knot.Tangle.Projection
import Canon.Other.Proofs.Lemmas.Knot.Tangle.KinkCodes
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Tilt

/-!
# Codes of small tangles

Two vertical strands, a strand with injective projection and a strand with one curl project to
their codes.
-/

noncomputable section

namespace Canon

namespace Tangle

open VirtualTangleDiagram
open scoped ContDiff

/-- A tangle without circles whose projection covers no point twice has a code without
crossings: one whose edges join the two ends of every arc, the initial end being inward. -/
theorem isProjectionOf_of_injOn {n m : ℕ} (T : Tangle n m) (D : VirtualTangleDiagram (n + m))
    (hT : T.IsGeneric)
    (hinj : ∀ p q, p.2 ∈ T.domain p.1 → q.2 ∈ T.domain q.1 → T.Meets p q → p = q)
    (hc : T.numCircles = 0)
    (hD : D.numCrossings = 0) (hf : D.numFreeCircles = 0)
    (hin : ∀ i, D.isInward i = true ↔ (T.boundaryParam i).2 = 0)
    (hedge : ∀ i, D.isInward i = true → ∃ j, D.edge (Sum.inr i) = Sum.inr j ∧
      (T.boundaryParam j).1 = (T.boundaryParam i).1 ∧ (T.boundaryParam j).2 = 1) :
    D.IsProjectionOf T := by
  have hnd : ∀ p, p.2 ∈ T.domain p.1 → ¬ T.IsDoublePoint p := by
    rintro p hp ⟨q, hq, hne, h⟩
    obtain rfl := hinj q p hq hp h
    exact hne ⟨rfl, 0, by simp⟩
  have hE : IsEmpty (Fin D.numCrossings) := by rw [hD]; infer_instance
  refine ⟨hT, fun x => isEmptyElim x.1, fun x => isEmptyElim x.1, fun p => ⟨?_, ?_⟩,
    fun c => isEmptyElim c, hin, ?_, ?_⟩
  · rintro ⟨x, -⟩
    exact isEmptyElim x.1
  · exact fun h => absurd h.2 (hnd p h.1)
  · intro pos x hx
    rcases x with x | i
    · exact isEmptyElim x.1
    · obtain ⟨j, he, h1, h2⟩ := hedge i hx
      rw [he]
      refine ⟨h1, 1, 0, one_pos, le_rfl, ?_, fun _ _ => rfl, fun u hu => hnd _ ?_⟩
      swap
      · have hu' : u ∈ Set.Ioo (0 : ℝ) (0 + 1) := by
          rwa [show (pos (Sum.inr i)).2 = 0 from (hin i).1 hx] at hu
        exact ⟨hu'.1.le, by linarith [hu'.2]⟩
      show (T.boundaryParam i).2 + 1 = (T.boundaryParam j).2 + ((0 : ℤ) : ℝ)
      rw [(hin i).1 hx, h2]
      norm_num
  · rw [hf, eq_comm, Nat.card_eq_zero]
    exact Or.inl ⟨fun i => (Fin.cast hc i.1).elim0⟩

/-- A tangle without circles whose curves project injectively, also beyond their ends, has a
code without crossings. -/
theorem isProjectionOf_of_injective {n m : ℕ} (T : Tangle n m) (D : VirtualTangleDiagram (n + m))
    (hT : T.IsGeneric) (hinj : ∀ p q, T.Meets p q → p = q) (hc : T.numCircles = 0)
    (hD : D.numCrossings = 0) (hf : D.numFreeCircles = 0)
    (hin : ∀ i, D.isInward i = true ↔ (T.boundaryParam i).2 = 0)
    (hedge : ∀ i, D.isInward i = true → ∃ j, D.edge (Sum.inr i) = Sum.inr j ∧
      (T.boundaryParam j).1 = (T.boundaryParam i).1 ∧ (T.boundaryParam j).2 = 1) :
    D.IsProjectionOf T :=
  isProjectionOf_of_injOn T D hT (fun p q _ _ => hinj p q) hc hD hf hin hedge

lemma vertical_meets (n : ℕ) {p q : (vertical n).Component × ℝ}
    (h : (vertical n).Meets p q) : p = q := by
  obtain ⟨a | a, u⟩ := p
  · obtain ⟨b | b, v⟩ := q
    · change ((vertical n).arc a u 0, (vertical n).arc a u 2) =
        ((vertical n).arc b v 0, (vertical n).arc b v 2) at h
      simp [vertical] at h
      exact Prod.ext (congrArg Sum.inl (Fin.ext h.1)) h.2
    · exact b.elim0
  · exact a.elim0

lemma boundaryParam_of_endpoint {n m : ℕ} (T : Tangle n m) (a : Fin T.numArcs) (b : Fin 2)
    {q : Fin (n + m)} (h : stripBoundaryEquiv n m (T.endpoint (a, b)) = q) :
    T.boundaryParam q = (Sum.inl a, ((b : ℕ) : ℝ)) := by
  subst h
  simp [boundaryParam]

lemma boundaryParam_vertical_one :
    (vertical 1).boundaryParam 0 = (Sum.inl (0 : Fin 1), 0) ∧
      (vertical 1).boundaryParam 1 = (Sum.inl (0 : Fin 1), 1) :=
  ⟨by rw [boundaryParam_of_endpoint (vertical 1) (0 : Fin 1) 0 (q := 0) (by decide)]; simp; rfl,
    by rw [boundaryParam_of_endpoint (vertical 1) (0 : Fin 1) 1 (q := 1) (by decide)]; simp; rfl⟩

theorem oneStrand_isProjectionOf_vertical : (oneStrand true).IsProjectionOf (vertical 1) :=
  isProjectionOf_of_injective _ _ (vertical_isGeneric 1) (fun _ _ => vertical_meets 1) rfl rfl rfl
    (fun i => by
      fin_cases i <;> simp [oneStrand, boundaryParam_vertical_one])
    (fun i hi => by
      fin_cases i <;> simp [oneStrand] at hi
      exact ⟨1, rfl, (by simp [boundaryParam_vertical_one]; rfl),
        by simp [boundaryParam_vertical_one]⟩)

theorem twoStrands_isProjectionOf_vertical : twoStrands.IsProjectionOf (vertical 2) := by
  have h0 : (vertical 2).boundaryParam 0 = (Sum.inl (0 : Fin 2), 0) := by
    rw [boundaryParam_of_endpoint (vertical 2) (0 : Fin 2) 0 (q := 0) (by decide)]; simp; rfl
  have h1 : (vertical 2).boundaryParam 1 = (Sum.inl (1 : Fin 2), 0) := by
    rw [boundaryParam_of_endpoint (vertical 2) (1 : Fin 2) 0 (q := 1) (by decide)]; simp; rfl
  have h2 : (vertical 2).boundaryParam 2 = (Sum.inl (1 : Fin 2), 1) := by
    rw [boundaryParam_of_endpoint (vertical 2) (1 : Fin 2) 1 (q := 2) (by decide)]; simp; rfl
  have h3 : (vertical 2).boundaryParam 3 = (Sum.inl (0 : Fin 2), 1) := by
    rw [boundaryParam_of_endpoint (vertical 2) (0 : Fin 2) 1 (q := 3) (by decide)]; simp; rfl
  refine isProjectionOf_of_injective _ _ (vertical_isGeneric 2) (fun _ _ => vertical_meets 2)
    rfl rfl rfl (fun i => by fin_cases i <;> simp [twoStrands, h0, h1, h2, h3]) (fun i hi => ?_)
  fin_cases i <;> simp [twoStrands] at hi
  · exact ⟨3, rfl, (by simp [h0, h3]; rfl), by simp [h3]⟩
  · exact ⟨2, rfl, (by simp [h1, h2]; rfl), by simp [h2]⟩

lemma ofArc_boundaryParam {f : ℝ → EuclideanSpace ℝ (Fin 3)} (hs hd hinj hslab h₀ h₁ hv) :
    (ofArc f hs hd hinj hslab h₀ h₁ hv).boundaryParam 0 = (Sum.inl (0 : Fin 1), 0) ∧
      (ofArc f hs hd hinj hslab h₀ h₁ hv).boundaryParam 1 = (Sum.inl (0 : Fin 1), 1) := by
  constructor
  · rw [boundaryParam_of_endpoint (ofArc f hs hd hinj hslab h₀ h₁ hv) (0 : Fin 1) 0 (q := 0)
      (show stripBoundaryEquiv 1 1 (if (0 : Fin 2) = 0 then Sum.inl 0 else Sum.inr 0) = 0 by decide)]
    simp; rfl
  · rw [boundaryParam_of_endpoint (ofArc f hs hd hinj hslab h₀ h₁ hv) (0 : Fin 1) 1 (q := 1)
      (show stripBoundaryEquiv 1 1 (if (1 : Fin 2) = 0 then Sum.inl 0 else Sum.inr 0) = 1 by decide)]
    simp; rfl

theorem oneStrand_isProjectionOf_tiltedStall : (oneStrand true).IsProjectionOf tiltedStall := by
  have h0 : tiltedStall.boundaryParam 0 = (Sum.inl (0 : Fin 1), 0) := (ofArc_boundaryParam ..).1
  have h1 : tiltedStall.boundaryParam 1 = (Sum.inl (0 : Fin 1), 1) := (ofArc_boundaryParam ..).2
  exact isProjectionOf_of_injective _ _ tiltedStall_isGeneric
    (fun _ _ => ofArc_meets_of_height rfl rfl tiltedStall_height_injective) rfl rfl rfl
    (fun i => by
      fin_cases i <;> simp [oneStrand, h0, h1])
    (fun i hi => by
      fin_cases i <;> simp [oneStrand] at hi
      exact ⟨1, rfl, (congrArg Prod.fst h1).trans (congrArg Prod.fst h0).symm,
        congrArg Prod.snd h1⟩)

lemma curl_boundaryParam (s : ℝ) (hs : s ≠ 0) :
    (curl s hs).boundaryParam 0 = (Sum.inl (0 : Fin 1), 0) ∧
      (curl s hs).boundaryParam 1 = (Sum.inl (0 : Fin 1), 1) :=
  ofArc_boundaryParam ..

lemma curl_isDoublePoint_iff (s : ℝ) (hs : s ≠ 0) {u₀ : ℝ} (hu : u₀ ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (hhalf : tangleBump u₀ = 1 / 2) (t : ℝ) :
    (curl s hs).IsDoublePoint (Sum.inl (0 : Fin 1), t) ↔ t = 1 / 2 - u₀ ∨ t = 1 / 2 + u₀ := by
  constructor
  · rintro ⟨q, -, hne, h⟩
    rcases curl_meets s hs h with e | ⟨-, ht, hne0, hb⟩
    · exact absurd ⟨congrArg Prod.fst e, 0, by simp [e]⟩ hne
    · have hb' : tangleBump (t - 1 / 2) = 1 / 2 := by
        dsimp only at ht
        rw [ht, tangleBump_neg, hb]
      rcases tangleBump_inj (hb'.trans hhalf.symm) with e | e | ⟨-, e⟩
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
      · rw [abs_of_pos hu.1] at e
        linarith [hu.2]
  · intro ht
    refine ⟨(Sum.inl (0 : Fin 1), 1 - t), ?_, ?_, ?_⟩
    · show 1 - t ∈ Set.Icc (0 : ℝ) 1
      rcases ht with rfl | rfl <;> constructor <;> linarith [hu.1, hu.2]
    · rintro ⟨-, k, hk⟩
      rcases ht with rfl | rfl
      · have h2 : (-1 : ℝ) < k ∧ (k : ℝ) < 0 := by constructor <;> linarith [hu.1, hu.2]
        obtain ⟨h3, h4⟩ := h2
        norm_cast at h3 h4
        omega
      · have h2 : (0 : ℝ) < k ∧ (k : ℝ) < 1 := by constructor <;> linarith [hu.1, hu.2]
        obtain ⟨h3, h4⟩ := h2
        norm_cast at h3 h4
        omega
    · show (curlCurve s (1 - t) 0, curlCurve s (1 - t) 2) = (curlCurve s t 0, curlCurve s t 2)
      have e : (1 - t - 1 / 2 : ℝ) = -(t - 1 / 2) := by ring
      have hb : tangleBump (t - 1 / 2) = 1 / 2 := by
        rcases ht with rfl | rfl <;> simp [hhalf]
      simp only [curlCurve, Matrix.cons_val, curlHeight, e, tangleBump_neg, hb, Prod.mk.injEq,
        true_and]
      ring

lemma kink_isProjectionOf_curl_aux (s : ℝ) (hs : s ≠ 0) (p : Bool) (hp : p = true ↔ 0 < s) :
    (kink p).IsProjectionOf (curl s hs) := by
  obtain ⟨u₀, hu, hhalf⟩ := exists_tangleBump_eq_half
  obtain ⟨b0, b1⟩ := curl_boundaryParam s hs
  let sd : Fin 1 × Bool → (curl s hs).Component × ℝ := fun x =>
    (Sum.inl (0 : Fin 1), if x.2 = p then 1 / 2 - u₀ else 1 / 2 + u₀)
  have hsd : ∀ x, (curl s hs).IsDoublePoint (sd x) := fun x =>
    (curl_isDoublePoint_iff s hs hu hhalf _).2 (by by_cases h : x.2 = p <;> simp [h])
  have hu0 := hu.1
  have hu1 := hu.2
  refine ⟨curl_isGeneric s hs, sd, fun x y h => ?_, fun q => ⟨?_, ?_⟩, fun c => ?_, fun i => ?_,
    ?_, ?_⟩
  · obtain ⟨c, b⟩ := x
    obtain ⟨c', b'⟩ := y
    obtain rfl : c = c' := Subsingleton.elim (α := Fin 1) _ _
    simp only [sd, Prod.mk.injEq, true_and] at h
    refine Prod.ext rfl ?_
    revert h
    cases b <;> cases b' <;> cases p <;> simp <;> intro h <;> linarith
  · rintro ⟨x, rfl⟩
    refine ⟨?_, hsd x⟩
    show (if x.2 = p then 1 / 2 - u₀ else 1 / 2 + u₀) ∈ Set.Icc (0 : ℝ) 1
    split_ifs <;> constructor <;> linarith
  · rintro ⟨-, h⟩
    obtain ⟨a | a, t⟩ := q
    · obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rcases (curl_isDoublePoint_iff s hs hu hhalf t).1 h with rfl | rfl
      · exact ⟨((0 : Fin 1), p), Prod.ext rfl (if_pos rfl)⟩
      · exact ⟨((0 : Fin 1), !p), Prod.ext rfl (if_neg (by simp))⟩
    · exact a.elim0
  · have hd : ∀ t, deriv ((curl s hs).shadow (Sum.inl (0 : Fin 1))) t =
        (deriv tangleBump (t - 1 / 2) / 8, deriv curlHeight (t - 1 / 2)) :=
      curl_velocity s hs _
    have hu' : |u₀| < 1 / 4 := by rwa [abs_of_pos hu0]
    have hD : deriv tangleBump u₀ < 0 := by
      rw [deriv_tangleBump hu']
      exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith)
        (by have : 0 < 1 / 16 - u₀ ^ 2 := by nlinarith
            positivity)) (tangleBump_pos hu')
    refine ⟨?_, ?_, ?_⟩
    · show (curlCurve s _ 0, curlCurve s _ 2) = (curlCurve s _ 0, curlCurve s _ 2)
      cases p <;> simp [sd, curlCurve, curlHeight, hhalf]
    · show curlCurve s _ 1 < curlCurve s _ 1
      cases p <;> simp [sd, curlCurve, hhalf]
      · nlinarith [lt_of_le_of_ne (not_lt.1 fun h => Bool.false_ne_true (hp.2 h)) hs]
      · nlinarith [hp.1 rfl]
    · cases p <;>
        simp [sd, hd, kink, Link.planeCross, (hasDerivAt_curlHeight _).deriv,
          deriv_tangleBump_neg, hhalf] <;>
        nlinarith [mul_pos hu0 (mul_pos_of_neg_of_neg hD hD)]
  · fin_cases i
    · show true = true ↔ _
      simp [b0]
    · show false = true ↔ _
      simp [b1]
  · intro pos x hx
    have hpos : ∀ x, (pos x).1 = Sum.inl (0 : Fin 1) := by
      rintro (y | i)
      · rfl
      · fin_cases i
        · exact congrArg Prod.fst b0
        · exact congrArg Prod.fst b1
    refine ⟨(hpos _).trans (hpos _).symm, ?_⟩
    let val : (Fin 1 × Fin 4) ⊕ Fin 2 → ℝ := Sum.elim
      (fun y => if decide ((y.2 : ℕ) % 2 = 1) = p then 1 / 2 - u₀ else 1 / 2 + u₀) ![0, 1]
    have hval : ∀ y, (pos y).2 = val y := by
      rintro (y | i)
      · rfl
      · fin_cases i
        · exact congrArg Prod.snd b0
        · exact congrArg Prod.snd b1
    suffices h : (pos x).2 < (pos ((kink p).edge x)).2 ∧
        0 ≤ (pos x).2 ∧ (pos ((kink p).edge x)).2 ≤ 1 ∧
        ∀ u ∈ Set.Ioo (pos x).2 (pos ((kink p).edge x)).2, u ≠ 1 / 2 - u₀ ∧ u ≠ 1 / 2 + u₀ by
      obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨(pos ((kink p).edge x)).2 - (pos x).2, 0, by linarith, by linarith,
        by simp, fun _ _ => rfl, fun u hu' => ?_⟩
      rw [hpos]
      obtain ⟨ha, hb⟩ := h4 u (by simpa using hu')
      exact fun hd => ((curl_isDoublePoint_iff s hs hu hhalf u).1 hd).elim ha hb
    rw [show (pos ((kink p).edge x)).2 = val (kinkEdge p x) from hval _, hval x]
    have key : ∀ y : (Fin 1 × Fin 4) ⊕ Fin 2,
        Sum.elim (fun z => ![false, p, true, !p] z.2) ![true, false] y = true →
        val y < val (kinkEdge p y) ∧ 0 ≤ val y ∧ val (kinkEdge p y) ≤ 1 ∧
        ∀ u ∈ Set.Ioo (val y) (val (kinkEdge p y)), u ≠ 1 / 2 - u₀ ∧ u ≠ 1 / 2 + u₀ := by
      rintro (⟨c, j⟩ | i) hy
      · obtain rfl : c = 0 := Subsingleton.elim _ _
        cases p <;> fin_cases j <;> simp at hy <;> simp [val, kinkEdge] <;>
          refine ⟨by linarith, by linarith, ?_⟩ <;>
          first
          | (intro u ha hb; constructor <;> linarith)
          | (refine ⟨by linarith, fun u ha hb => ⟨?_, ?_⟩⟩ <;> linarith)
      · fin_cases i <;> simp at hy
        cases p <;> simp [val, kinkEdge] <;> refine ⟨by linarith, by linarith, ?_⟩ <;>
          intro u ha hb <;> constructor <;> linarith
    exact key x hx
  · rw [eq_comm, Nat.card_eq_zero.2 (Or.inl ⟨fun i => i.1.elim0⟩)]
    rfl

/-- The curl projects to the kink that is positive exactly when `s` is. -/
theorem kink_isProjectionOf_curl (s : ℝ) (hs : s ≠ 0) :
    (kink (decide (0 < s))).IsProjectionOf (curl s hs) :=
  kink_isProjectionOf_curl_aux s hs _ decide_eq_true_iff

end Tangle

end Canon
