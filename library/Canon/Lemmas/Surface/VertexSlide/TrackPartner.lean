/-
Tracking the curves of two normal systems whose numbers of points differ by a slide: partners.
-/
import Canon.Lemmas.Surface.VertexSlide.States
import Canon.Lemmas.Surface.VertexSlide.CombPersist
import Canon.Lemmas.Surface.VertexSlide.CombNew

/-!
# Tracking a slide across a vertex: the partner of a cut curve

Let `C` and `C'` be two subsets of a triangulated surface whose numbers of points on the sides
of the faces differ by the slide of a run across a vertex (`Surface.IsSlideRun`,
`Surface.slideShift`), and let `C'` be swept out by a cut normal curve system.  A cut curve of
`C` which avoids the strand of the run is followed, piece by piece, by a curve of the second
system: the states of its pieces are the shifted states of the pieces of the first curve
(`Surface.slideState`).  The curve through the strand is followed in the same way outside the
strand, while its partner runs through the new block instead of the old one.

## Main definitions

* `Surface.IsKeptState`: a state of the old numbers whose point is not removed by the slide.

## Main statements

* `Surface.slideState_ne_slideNew`: the shift of a state of the old numbers is not
  a state of the new block.
* `Surface.IdealTriangulation.IsCutCurveOf.exists_partner`: the partner of a cut curve which
  avoids the strand of the run.
* `Surface.IdealTriangulation.IsNormalSystem.exists_isCutCurveOf_slideOld`: the curve of a cut
  normal system through the strand of the run, cut so that it starts with the old block.
* `Surface.IdealTriangulation.IsCutCurveOf.exists_partner_of_block`: the partner of the curve
  through the strand of the run.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

open IdealRealization

variable {F E : Type*}

/-- The shift of states is injective on the states whose shifted rank is not negative. -/
theorem slideState_injOn {σ : Equiv.Perm (F × Fin 3)} {c : F × Fin 3} {m : ℕ}
    {P Q : F × Fin 3 × ℕ} (hP : 0 ≤ (P.2.2 : ℤ) + slideShift σ c m (P.1, P.2.1))
    (hQ : 0 ≤ (Q.2.2 : ℤ) + slideShift σ c m (Q.1, Q.2.1))
    (h : slideState σ c m P = slideState σ c m Q) : P = Q := by
  obtain ⟨p1, p2, p3⟩ := P
  obtain ⟨q1, q2, q3⟩ := Q
  simp only [slideState, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, h3⟩ := h
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only at hP hQ h3 ⊢
  omega

/-- Two integers which differ by a multiple of a number larger than their distance are
equal. -/
theorem eq_of_eq_add_mul_of_abs_lt {M : ℕ} {j j' K : ℤ} (h : j' = j + K * M)
    (hlt : |j' - j| < M) : j' = j := by
  have h1 : (M : ℤ) ∣ j' - j := ⟨K, by rw [h]; ring⟩
  have h2 := Int.eq_zero_of_abs_lt_dvd h1 hlt
  omega

/-- Every integer is a natural number up to a multiple of a positive number. -/
theorem exists_natCast_eq_add_mul {M : ℕ} (hM : 0 < M) (j : ℤ) :
    ∃ (K : ℤ) (k : ℕ), (k : ℤ) = j + K * M := by
  have hm1 : (1 : ℤ) ≤ M := by exact_mod_cast hM
  have hnn : 0 ≤ j + |j| * M := by
    have h1 : |j| ≤ |j| * M := le_mul_of_one_le_right (abs_nonneg j) hm1
    have h2 := neg_abs_le j
    linarith
  exact ⟨|j|, (j + |j| * M).toNat, Int.toNat_of_nonneg hnn⟩

/-- Every integer is a natural number smaller than a given positive number, up to a multiple
of that number. -/
theorem exists_natCast_lt_eq_add_mul {M : ℕ} (hM : 0 < M) (j : ℤ) :
    ∃ (K : ℤ) (k : ℕ), k < M ∧ (k : ℤ) = j + K * M := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have h1 := Int.emod_nonneg j hM'.ne'
  have h2 := Int.emod_lt_of_pos j hM'
  have h3 := Int.emod_add_mul_ediv j M
  refine ⟨-(j / M), (j % M).toNat, ?_, ?_⟩
  · omega
  · rw [Int.toNat_of_nonneg h1]
    linarith

/-- The states of the strand of a run after its first state are different from the first. -/
theorem IsSlideRun.slideOld_ne_zero {σ : Equiv.Perm (F × Fin 3)} {x : F → Fin 3 → ℕ}
    {c : F × Fin 3} {m : ℕ} (hrun : IsSlideRun σ x c m) {i : ℕ} (h1 : 1 ≤ i)
    (hi : i ≤ m + 1) : slideOld σ x c i ≠ slideOld σ x c 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [slideOld_succ, slideOld_zero]
  intro heq
  have e1a : ((σ ^ k) c).1 = (σ⁻¹ c).1 := congrArg (fun P : F × Fin 3 × ℕ => P.1) heq
  have e1b : ((σ ^ k) c).2 = (σ⁻¹ c).2 + 1 := congrArg (fun P : F × Fin 3 × ℕ => P.2.1) heq
  have e1 : (σ ^ k) c = ((σ⁻¹ c).1, (σ⁻¹ c).2 + 1) := Prod.ext e1a e1b
  have e2 : 0 = x (σ⁻¹ c).1 ((σ⁻¹ c).2 + 1) :=
    congrArg (fun P : F × Fin 3 × ℕ => P.2.2) heq
  rcases Nat.lt_or_ge k m with hk | hk
  · have h3 := hrun.pos k hk
    rw [e1] at h3
    simp only at h3
    omega
  · have hkm : k = m := by omega
    subst hkm
    exact hrun.ne e1

/-- The rank of the first state of the strand of a run is smaller than the number of points
on its side. -/
theorem IsSlideRun.slideOld_zero_lt {σ : Equiv.Perm (F × Fin 3)} {x : F → Fin 3 → ℕ}
    {c : F × Fin 3} {m : ℕ} (hrun : IsSlideRun σ x c m) :
    (slideOld σ x c 0).2.2 <
      x (slideOld σ x c 0).1 (slideOld σ x c 0).2.1 +
        x (slideOld σ x c 0).1 ((slideOld σ x c 0).2.1 + 1) := by
  rw [slideOld_zero]
  have h1 := hrun.pos_enter
  have e : ∀ k : Fin 3, k + 1 + 1 = k + 2 := by decide
  simp only [e]
  omega

/-- A state of the old numbers is *kept* by the slide of a run: its rank is smaller than the
number of points on its side, and neither the state nor the same point seen from the other
side of its edge is one of the states `1, …, m + 1` of the strand of the run.  These are the
states of the points which the slide does not remove. -/
def IsKeptState (side : F → Fin 3 → E) (σ : Equiv.Perm (F × Fin 3)) (x : F → Fin 3 → ℕ)
    (c : F × Fin 3) (m : ℕ) (P : F × Fin 3 × ℕ) : Prop :=
  P.2.2 < x P.1 P.2.1 + x P.1 (P.2.1 + 1) ∧ ∀ i, 1 ≤ i → i ≤ m + 1 →
    P ≠ slideOld σ x c i ∧ stateRev side (fun f k => x f k + x f (k + 1)) P ≠ slideOld σ x c i

section Kept

variable {side : F → Fin 3 → E} (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
  {x : F → Fin 3 → ℕ}
  (hx : ∀ f j, x f j + x f (j + 1) =
    x (partner side f j).1 (partner side f j).2 + x (partner side f j).1 ((partner side f j).2 + 1))
  {c : F × Fin 3} {m : ℕ} (hrun : IsSlideRun (cornerPerm hs hb) x c m)
  {N' : F → Fin 3 → ℕ}
  (hN' : ∀ f k, (N' f k : ℤ) =
    (x f k + x f (k + 1) : ℕ) + slideShift (cornerPerm hs hb) c m (f, k) +
      slideShift (cornerPerm hs hb) c m (partner side f k))

include hs hb hx in
/-- A kept state, seen from the other side of its edge, is a kept state. -/
theorem IsKeptState.stateRev {σ : Equiv.Perm (F × Fin 3)} {P : F × Fin 3 × ℕ}
    (h : IsKeptState side σ x c m P) :
    IsKeptState side σ x c m (stateRev side (fun f k => x f k + x f (k + 1)) P) := by
  have hN : ∀ f k, (fun f k => x f k + x f (k + 1)) (partner side f k).1 (partner side f k).2 =
      (fun f k => x f k + x f (k + 1)) f k := fun f k => (hx f k).symm
  refine ⟨stateRev_lt hN h.1, fun i h1 hi => ⟨(h.2 i h1 hi).2, ?_⟩⟩
  rw [stateRev_stateRev hs hb hN h.1]
  exact (h.2 i h1 hi).1

include hN' in
/-- **The shifted states avoid the new block.**  The shift of a state of the old numbers, of
non-negative shifted rank, is not one of the states of the strand after the slide: on the side
of such a state the new number of points is one more than the shifted old number. -/
theorem slideState_ne_slideNew {P : F × Fin 3 × ℕ}
    (hP : P.2.2 < x P.1 P.2.1 + x P.1 (P.2.1 + 1))
    (hnn : 0 ≤ (P.2.2 : ℤ) + slideShift (cornerPerm hs hb) c m (P.1, P.2.1)) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k + m + 1 ≤ Function.minimalPeriod (cornerPerm hs hb) c) :
    slideState (cornerPerm hs hb) c m P ≠ slideNew (cornerPerm hs hb) N' c k := by
  intro heq
  obtain ⟨p1, p2, p3⟩ := P
  simp only [slideState, slideNew, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, h3⟩ := heq
  have hσq : partner side
      (((cornerPerm hs hb) ^ (Function.minimalPeriod (cornerPerm hs hb) c - 1 - k)) c).1
      ((((cornerPerm hs hb) ^ (Function.minimalPeriod (cornerPerm hs hb) c - 1 - k)) c).2 + 2) =
      ((cornerPerm hs hb) ^ (Function.minimalPeriod (cornerPerm hs hb) c - k)) c := by
    rw [← cornerPerm_apply hs hb, ← Equiv.Perm.mul_apply, ← pow_succ']
    congr 2
    omega
  have h1 := hN' (((cornerPerm hs hb) ^ (Function.minimalPeriod (cornerPerm hs hb) c - 1 - k)) c).1
    ((((cornerPerm hs hb) ^ (Function.minimalPeriod (cornerPerm hs hb) c - 1 - k)) c).2 + 2)
  rw [hσq, slideShift_pow_of_lt m (by omega) (by omega)] at h1
  simp only at hP hnn
  omega

end Kept

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {lam : IdealTriangulation S F E}
  (hb : ∀ f k, ¬ IsBoundarySide lam.side f k) {C C' : Set S} {x : F → Fin 3 → ℕ}
  {c : F × Fin 3} {m : ℕ}
  {δ δ' : ℝ → S} {M M' : ℕ} {t t' : ℤ → ℝ} {f f' : ℤ → F} {a b a' b' : ℤ → Fin 3}
  {y y' : ℤ → ℝ → Fin 3 → ℝ}

/-- The state after an itinerary step of the numbers of points of a subset has a rank smaller
than the number of points on its side. -/
theorem lt_of_isItineraryStep {P Q : F × Fin 3 × ℕ}
    (h : IsItineraryStep lam.side (fun g k => (lam.sideParams C g k).ncard) P Q) :
    Q.2.2 < (lam.sideParams C Q.1 Q.2.1).ncard := by
  obtain ⟨b, r, -, -, hside, hr⟩ := h
  dsimp only at hr
  have hN : (lam.sideParams C Q.1 Q.2.1).ncard = (lam.sideParams C P.1 b).ncard := by
    rw [ncard_sideParams, ncard_sideParams, hside]
  omega

include hb in
/-- The numbers of points on the two sides of an edge agree, in terms of corner numbers. -/
theorem add_eq_partner_of_ncard_eq
    (hx : ∀ g k, (lam.sideParams C g k).ncard = x g k + x g (k + 1)) (g : F) (k : Fin 3) :
    x g k + x g (k + 1) = x (partner lam.side g k).1 (partner lam.side g k).2 +
      x (partner lam.side g k).1 ((partner lam.side g k).2 + 1) := by
  rw [← hx, ← hx, ncard_sideParams, ncard_sideParams, (partner_spec (hb g k)).2]

/-- Two cut closed curves whose pieces lie in the same faces and enter them through the same
sides leave them through the same sides. -/
theorem IsCutStructure.b_eq_of_eq (h : lam.IsCutStructure δ M t f a b y)
    (h' : lam.IsCutStructure δ' M' t' f' a' b' y') (hf : ∀ j, f' j = f j)
    (ha : ∀ j, a' j = a j) (j : ℤ) : b' j = b j := by
  have h1 := h.side_eq j
  have h2 := h'.side_eq j
  have n1 := h.side_ne j
  have n2 := h'.side_ne j
  rw [hf, hf, ha] at h2 n2
  rcases lam.sideLeTwo (f j, b' j) (f (j + 1), a (j + 1)) (f j, b j) h2 h1.symm with e | e | e
  · exact absurd e n2
  · exact absurd e.symm n1
  · exact (Prod.mk.inj e).2

section Step

variable (hx : ∀ g k, (lam.sideParams C g k).ncard = x g k + x g (k + 1))
  (hrun : IsSlideRun (cornerPerm lam.sideLeTwo hb) x c m)
  (hx' : ∀ g k, ((lam.sideParams C' g k).ncard : ℤ) =
    (x g k + x g (k + 1) : ℕ) + slideShift (cornerPerm lam.sideLeTwo hb) c m (g, k) +
      slideShift (cornerPerm lam.sideLeTwo hb) c m (partner lam.side g k))

include hx hrun hx' in
/-- **One step of the tracking of a slide.**  Let a piece of a cut curve of the first subset
and a piece of a cut curve of the second have states which correspond by the shift of the
slide.  If the piece of the first curve is not a piece of the strand of the run, forwards or
backwards, then the states of the next pieces correspond. -/
theorem IsCutCurveOf.cutState_succ_eq_slideState (h : lam.IsCutCurveOf C δ M t f a b y)
    (h' : lam.IsCutCurveOf C' δ' M' t' f' a' b' y') {j j' : ℤ}
    (hst : lam.cutState C' t' f' a' y' j' =
      slideState (cornerPerm lam.sideLeTwo hb) c m (lam.cutState C t f a y j))
    (hP : ∀ i ≤ m + 1, lam.cutState C t f a y j ≠ slideOld (cornerPerm lam.sideLeTwo hb) x c i)
    (hQ : ∀ i ≤ m + 1, stateRev lam.side (fun g k => x g k + x g (k + 1))
      (lam.cutState C t f a y (j + 1)) ≠ slideOld (cornerPerm lam.sideLeTwo hb) x c i) :
    lam.cutState C' t' f' a' y' (j' + 1) =
      slideState (cornerPerm lam.sideLeTwo hb) c m (lam.cutState C t f a y (j + 1)) := by
  have hNx : (fun g k => (lam.sideParams C g k).ncard) = fun g k => x g k + x g (k + 1) :=
    funext fun g => funext fun k => hx g k
  have s1 := h.step j
  rw [hNx] at s1
  have s2 := (hrun.isItineraryStep_slideState lam.sideLeTwo hb
    (add_eq_partner_of_ncard_eq hb hx) hx' s1 hP hQ).1
  have s3 := h'.step j'
  rw [hst] at s3
  exact IsItineraryStep.unique lam.sideLeTwo s3 s2

include hx hrun hx' in
/-- **Tracking a slide along finitely many pieces.**  Let a piece of a cut curve of the first
subset and a piece of a cut curve of the second have states which correspond by the shift of
the slide.  If the next `R` pieces of the first curve are not pieces of the strand of the run,
forwards or backwards, then the states of the next `R` pieces correspond. -/
theorem IsCutCurveOf.cutState_add_eq_slideState (h : lam.IsCutCurveOf C δ M t f a b y)
    (h' : lam.IsCutCurveOf C' δ' M' t' f' a' b' y') {j j' : ℤ}
    (hst : lam.cutState C' t' f' a' y' j' =
      slideState (cornerPerm lam.sideLeTwo hb) c m (lam.cutState C t f a y j)) {R : ℕ}
    (hfree : ∀ k : ℕ, k < R → (∀ i ≤ m + 1,
        lam.cutState C t f a y (j + k) ≠ slideOld (cornerPerm lam.sideLeTwo hb) x c i) ∧
      ∀ i ≤ m + 1, stateRev lam.side (fun g k => x g k + x g (k + 1))
        (lam.cutState C t f a y (j + k + 1)) ≠ slideOld (cornerPerm lam.sideLeTwo hb) x c i)
    (k : ℕ) (hk : k ≤ R) :
    lam.cutState C' t' f' a' y' (j' + k) =
      slideState (cornerPerm lam.sideLeTwo hb) c m (lam.cutState C t f a y (j + k)) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, add_zero, add_zero]
    exact hst
  | succ k ih =>
    have h1 := IsCutCurveOf.cutState_succ_eq_slideState hb hx hrun hx' h h' (ih (by omega))
      (hfree k (by omega)).1 (hfree k (by omega)).2
    have e1 : j' + ((k + 1 : ℕ) : ℤ) = j' + k + 1 := by push_cast; ring
    have e2 : j + ((k + 1 : ℕ) : ℤ) = j + k + 1 := by push_cast; ring
    rw [e1, e2]
    exact h1

include hb hx in
/-- The states of the pieces after the strand of a run, of the curve through the strand, are
kept by the slide. -/
theorem IsCutCurveOf.isKeptState_cutState_of_block {σ : Equiv.Perm (F × Fin 3)} {R : ℕ}
    (h : lam.IsCutCurveOf C δ (m + 2 + R) t f a b y)
    (hold : ∀ i : ℕ, i ≤ m + 1 → lam.cutState C t f a y i = slideOld σ x c i) (k : ℕ)
    (hk : k ≤ R) : IsKeptState lam.side σ x c m (lam.cutState C t f a y (m + 2 + k : ℕ)) := by
  have hNx : (fun g k => (lam.sideParams C g k).ncard) = fun g k => x g k + x g (k + 1) :=
    funext fun g => funext fun k => hx g k
  refine ⟨?_, fun i h1 hi => ⟨fun heq => ?_, ?_⟩⟩
  · have h1 := h.cutState_lt (m + 2 + k : ℕ)
    rw [hx] at h1
    exact h1
  · rw [← hold i hi] at heq
    obtain ⟨K₁, hK₁⟩ := h.cut.exists_eq_add_mul_of_cutState_eq h.subset h.finite h.inj heq
    have h2 := eq_of_eq_add_mul_of_abs_lt hK₁ (by rw [abs_lt]; constructor <;> push_cast <;> omega)
    push_cast at h2
    omega
  · rw [← hold i hi, ← hNx]
    exact h.stateRev_cutState_ne hb _ _

end Step

section Partner

variable [ChartedSpace (EuclideanHalfSpace 2) S] {n n' : ℕ} {γ : Fin n → ℝ → S}
  {γ' : Fin n' → ℝ → S}
  {K : Fin n → ℕ} {T : Fin n → ℤ → ℝ} {G : Fin n → ℤ → F} {A B : Fin n → ℤ → Fin 3}
  {Y : Fin n → ℤ → ℝ → Fin 3 → ℝ}
  {K' : Fin n' → ℕ} {T' : Fin n' → ℤ → ℝ} {G' : Fin n' → ℤ → F} {A' B' : Fin n' → ℤ → Fin 3}
  {Y' : Fin n' → ℤ → ℝ → Fin 3 → ℝ}
  (hx : ∀ g k, (lam.sideParams C g k).ncard = x g k + x g (k + 1))
  (hrun : IsSlideRun (cornerPerm lam.sideLeTwo hb) x c m)
  (hx' : ∀ g k, ((lam.sideParams (⋃ i, range (γ' i)) g k).ncard : ℤ) =
    (x g k + x g (k + 1) : ℕ) + slideShift (cornerPerm lam.sideLeTwo hb) c m (g, k) +
      slideShift (cornerPerm lam.sideLeTwo hb) c m (partner lam.side g k))

include hx hrun hx' in
/-- **The partner of a curve which avoids the strand of a run.**  Let `δ` be a cut curve of a
subset `C` none of whose pieces is a piece of the strand of the run, forwards or backwards.
Then a curve of the second normal system, run forwards or backwards, is a cut curve with the
same number of pieces, in the same faces and through the same sides, whose states are the
shifted states of `δ`. -/
theorem IsCutCurveOf.exists_partner (hn' : lam.IsNormalSystem γ')
    (hcs' : ∀ i, lam.IsCutStructure (γ' i) (K' i) (T' i) (G' i) (A' i) (B' i) (Y' i))
    (h : lam.IsCutCurveOf C δ M t f a b y)
    (hfree : ∀ j, (∀ i ≤ m + 1,
        lam.cutState C t f a y j ≠ slideOld (cornerPerm lam.sideLeTwo hb) x c i) ∧
      ∀ i ≤ m + 1, stateRev lam.side (fun g k => x g k + x g (k + 1))
        (lam.cutState C t f a y (j + 1)) ≠ slideOld (cornerPerm lam.sideLeTwo hb) x c i) :
    ∃ (i' : Fin n') (ε : ℝ) (t' : ℤ → ℝ) (y' : ℤ → ℝ → Fin 3 → ℝ), (ε = 1 ∨ ε = -1) ∧
      lam.IsCutCurveOf (⋃ i, range (γ' i)) (fun s => γ' i' (ε * s)) M t' f a b y' ∧
      ∀ j, lam.cutState (⋃ i, range (γ' i)) t' f a y' j =
        slideState (cornerPerm lam.sideLeTwo hb) c m (lam.cutState C t f a y j) := by
  have hNx : (fun g k => (lam.sideParams C g k).ncard) = fun g k => x g k + x g (k + 1) :=
    funext fun g => funext fun k => hx g k
  -- the steps of `δ` are steps of the shifted states
  have key : ∀ j, IsItineraryStep lam.side
        (fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard)
        (slideState (cornerPerm lam.sideLeTwo hb) c m (lam.cutState C t f a y j))
        (slideState (cornerPerm lam.sideLeTwo hb) c m (lam.cutState C t f a y (j + 1))) ∧
      0 ≤ ((lam.cutState C t f a y j).2.2 : ℤ) + slideShift (cornerPerm lam.sideLeTwo hb) c m
        ((lam.cutState C t f a y j).1, (lam.cutState C t f a y j).2.1) := fun j => by
    have s1 := h.step j
    rw [hNx] at s1
    obtain ⟨s2, hn1, -⟩ := hrun.isItineraryStep_slideState lam.sideLeTwo hb
      (add_eq_partner_of_ncard_eq hb hx) hx' s1 (hfree j).1 (hfree j).2
    exact ⟨s2, hn1⟩
  -- the shifted state of the piece `0` is a state of the second system
  have hv := lt_of_isItineraryStep (key (-1)).1
  rw [show (-1 : ℤ) + 1 = 0 by norm_num] at hv
  obtain ⟨i', ε, t', f', a', b', y', hε, h', h0⟩ := hn'.exists_isCutCurveOf hcs' hv
  -- tracking along the pieces `0, 1, 2, …`
  have hnat : ∀ k : ℕ, lam.cutState (⋃ i, range (γ' i)) t' f' a' y' k =
      slideState (cornerPerm lam.sideLeTwo hb) c m (lam.cutState C t f a y k) := by
    intro k
    have h1 := IsCutCurveOf.cutState_add_eq_slideState hb hx hrun hx' h h' (j := 0) (j' := 0)
      h0 (R := k) (fun k _ => ⟨(hfree _).1, (hfree _).2⟩) k le_rfl
    rw [zero_add] at h1
    exact h1
  -- the numbers of pieces divide each other
  have e1 : lam.cutState (⋃ i, range (γ' i)) t' f' a' y' 0 =
      lam.cutState (⋃ i, range (γ' i)) t' f' a' y' M := by
    have h2 := h.cut.cutState_add_mul (C := C) 0 1
    rw [show (0 : ℤ) + 1 * M = M by ring] at h2
    rw [hnat M, h2]
    exact h0
  obtain ⟨K₁, hK₁⟩ := h'.cut.exists_eq_add_mul_of_cutState_eq h'.subset h'.finite h'.inj e1
  have e2 : lam.cutState C t f a y 0 = lam.cutState C t f a y (K' i') := by
    have h2 := h'.cut.cutState_add_mul (C := ⋃ i, range (γ' i)) 0 1
    rw [show (0 : ℤ) + 1 * (K' i' : ℕ) = (K' i' : ℕ) by ring, hnat (K' i')] at h2
    have h3 := hnat 0
    rw [Nat.cast_zero] at h3
    rw [h3] at h2
    exact (slideState_injOn (key _).2 (key _).2 h2).symm
  obtain ⟨K₂, hK₂⟩ := h.cut.exists_eq_add_mul_of_cutState_eq h.subset h.finite h.inj e2
  have hM : K' i' = M := by
    refine Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 ⟨K₁, ?_⟩)
      (Int.natCast_dvd_natCast.1 ⟨K₂, ?_⟩)
    · rw [hK₁]; ring
    · rw [hK₂]; ring
  rw [hM] at h'
  have hall : ∀ j, lam.cutState (⋃ i, range (γ' i)) t' f' a' y' j =
      slideState (cornerPerm lam.sideLeTwo hb) c m (lam.cutState C t f a y j) := fun j => by
    obtain ⟨K₀, k, hk⟩ := exists_natCast_eq_add_mul h.cut.pos j
    have h4 := hnat k
    rw [hk, h'.cut.cutState_add_mul, h.cut.cutState_add_mul] at h4
    exact h4
  -- the same faces and sides
  have hf : ∀ j, f' j = f j := fun j => congrArg Prod.fst (hall j)
  have ha : ∀ j, a' j = a j := fun j => congrArg (fun P : F × Fin 3 × ℕ => P.2.1) (hall j)
  have hbb : ∀ j, b' j = b j := h.cut.b_eq_of_eq h'.cut hf ha
  obtain rfl : f' = f := funext hf
  obtain rfl : a' = a := funext ha
  obtain rfl : b' = b := funext hbb
  exact ⟨i', ε, t', y', hε, h', hall⟩

include hb hrun in
/-- **The curve through the strand of a run.**  One of the curves of a cut normal system with a
run, run forwards or backwards, is a cut curve whose first `m + 2` pieces are the strand of
the run: the states of its pieces `0, …, m + 1` are the states of the strand, and the state of
its piece `m + 2` is the state at which the strand leaves the run. -/
theorem IsNormalSystem.exists_isCutCurveOf_slideOld (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (K i) (T i) (G i) (A i) (B i) (Y i))
    (hx : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1)) :
    ∃ (i₀ : Fin n) (ε : ℝ) (R : ℕ) (t : ℤ → ℝ) (f : ℤ → F) (a b : ℤ → Fin 3)
      (y : ℤ → ℝ → Fin 3 → ℝ), (ε = 1 ∨ ε = -1) ∧
      lam.IsCutCurveOf (⋃ i, range (γ i)) (fun s => γ i₀ (ε * s)) (m + 2 + R) t f a b y ∧
      (∀ i : ℕ, i ≤ m + 1 → lam.cutState (⋃ i, range (γ i)) t f a y i =
        slideOld (cornerPerm lam.sideLeTwo hb) x c i) ∧
      lam.cutState (⋃ i, range (γ i)) t f a y (m + 2 : ℕ) =
        slideOut lam.side (cornerPerm lam.sideLeTwo hb) x c m := by
  have hNx : (fun g k => (lam.sideParams (⋃ i, range (γ i)) g k).ncard) =
      fun g k => x g k + x g (k + 1) := funext fun g => funext fun k => hx g k
  have hv : (slideOld (cornerPerm lam.sideLeTwo hb) x c 0).2.2 <
      (lam.sideParams (⋃ i, range (γ i)) (slideOld (cornerPerm lam.sideLeTwo hb) x c 0).1
        (slideOld (cornerPerm lam.sideLeTwo hb) x c 0).2.1).ncard := by
    rw [hx]
    exact hrun.slideOld_zero_lt
  obtain ⟨i₀, ε, t, f, a, b, y, hε, h, h0⟩ := hn.exists_isCutCurveOf hcs hv
  obtain ⟨k1, k1'⟩ := hrun.isItineraryStep_slideOld lam.sideLeTwo hb
    (add_eq_partner_of_ncard_eq hb hx)
  have hst : ∀ i : ℕ, i ≤ m + 1 → lam.cutState (⋃ i, range (γ i)) t f a y i =
      slideOld (cornerPerm lam.sideLeTwo hb) x c i := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Nat.cast_zero]
      exact h0
    | succ i ih =>
      intro hi
      have s1 := h.step i
      rw [hNx, ih (by omega)] at s1
      rw [Nat.cast_succ]
      exact IsItineraryStep.unique lam.sideLeTwo s1 (k1 i (by omega))
  have hout : lam.cutState (⋃ i, range (γ i)) t f a y (m + 2 : ℕ) =
      slideOut lam.side (cornerPerm lam.sideLeTwo hb) x c m := by
    have s1 := h.step (m + 1 : ℕ)
    rw [hNx, hst (m + 1) le_rfl] at s1
    have e : ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at s1
    exact IsItineraryStep.unique lam.sideLeTwo s1 k1'
  have hM : m + 2 ≤ K i₀ := by
    by_contra hlt
    have h1 := hst (K i₀) (by omega)
    have h2 := h.cut.cutState_add_mul (C := ⋃ i, range (γ i)) 0 1
    rw [show (0 : ℤ) + 1 * (K i₀ : ℕ) = (K i₀ : ℕ) by ring, h0, h1] at h2
    exact hrun.slideOld_ne_zero h.cut.pos (by omega) h2
  obtain ⟨R, hR⟩ : ∃ R, K i₀ = m + 2 + R := ⟨K i₀ - (m + 2), by omega⟩
  rw [hR] at h
  exact ⟨i₀, ε, R, t, f, a, b, y, hε, h, hst, hout⟩

include hb hx hrun hx' in
/-- **The partner of the curve through the strand of a run.**  Let `δ` be a cut curve of `C`
whose first `m + 2` pieces are the strand of the run and which has `R` more pieces.  Then a
curve of the second normal system, run forwards or backwards, is a cut curve with `R + d - m`
pieces, `d` the number of corners at the vertex: the states of its pieces `0, …, R` are the
shifted states of the pieces `m + 2, …, m + 2 + R` of `δ`, and the states of its pieces
`R + 1, …, R + d - m - 1` are the states of the strand after the slide. -/
theorem IsCutCurveOf.exists_partner_of_block (hn' : lam.IsNormalSystem γ')
    (hcs' : ∀ i, lam.IsCutStructure (γ' i) (K' i) (T' i) (G' i) (A' i) (B' i) (Y' i)) {R : ℕ}
    (h : lam.IsCutCurveOf C δ (m + 2 + R) t f a b y)
    (hold : ∀ i : ℕ, i ≤ m + 1 →
      lam.cutState C t f a y i = slideOld (cornerPerm lam.sideLeTwo hb) x c i)
    (hout : lam.cutState C t f a y (m + 2 : ℕ) =
      slideOut lam.side (cornerPerm lam.sideLeTwo hb) x c m) :
    ∃ (i' : Fin n') (ε : ℝ) (t' : ℤ → ℝ) (f' : ℤ → F) (a' b' : ℤ → Fin 3)
      (y' : ℤ → ℝ → Fin 3 → ℝ), (ε = 1 ∨ ε = -1) ∧
      lam.IsCutCurveOf (⋃ i, range (γ' i)) (fun s => γ' i' (ε * s))
        (R + (Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c - m)) t' f' a' b' y' ∧
      (∀ k : ℕ, k ≤ R → lam.cutState (⋃ i, range (γ' i)) t' f' a' y' k =
        slideState (cornerPerm lam.sideLeTwo hb) c m
          (lam.cutState C t f a y (m + 2 + k : ℕ))) ∧
      ∀ k : ℕ, 1 ≤ k → k + m + 1 ≤ Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c →
        lam.cutState (⋃ i, range (γ' i)) t' f' a' y' (R + k : ℕ) =
          slideNew (cornerPerm lam.sideLeTwo hb)
            (fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard) c k := by
  have hNx : (fun g k => (lam.sideParams C g k).ncard) = fun g k => x g k + x g (k + 1) :=
    funext fun g => funext fun k => hx g k
  have hsym := add_eq_partner_of_ncard_eq hb hx
  obtain ⟨k3a, k3b, k3c⟩ := hrun.isItineraryStep_slideNew lam.sideLeTwo hb hsym hx'
  have hle := hrun.le
  have hkept : ∀ k : ℕ, k ≤ R → IsKeptState lam.side (cornerPerm lam.sideLeTwo hb) x c m
      (lam.cutState C t f a y (m + 2 + k : ℕ)) :=
    fun k hk => h.isKeptState_cutState_of_block hb hx hold k hk
  have hnn : ∀ k : ℕ, k ≤ R → 0 ≤ ((lam.cutState C t f a y (m + 2 + k : ℕ)).2.2 : ℤ) +
      slideShift (cornerPerm lam.sideLeTwo hb) c m ((lam.cutState C t f a y (m + 2 + k : ℕ)).1,
        (lam.cutState C t f a y (m + 2 + k : ℕ)).2.1) :=
    fun k hk => (hrun.stateRev_slideState lam.sideLeTwo hb hx' (hkept k hk).1 (hkept k hk).2).2
  have hk0 : IsKeptState lam.side (cornerPerm lam.sideLeTwo hb) x c m
      (lam.cutState C t f a y (m + 2 : ℕ)) := hkept 0 (Nat.zero_le _)
  have hnn0 : 0 ≤ ((lam.cutState C t f a y (m + 2 : ℕ)).2.2 : ℤ) +
      slideShift (cornerPerm lam.sideLeTwo hb) c m ((lam.cutState C t f a y (m + 2 : ℕ)).1,
        (lam.cutState C t f a y (m + 2 : ℕ)).2.1) := hnn 0 (Nat.zero_le _)
  -- the curve of the second system through the shifted state after the strand
  have hv := lt_of_isItineraryStep k3c
  obtain ⟨i', ε, t', f', a', b', y', hε, h', h0⟩ := hn'.exists_isCutCurveOf hcs' hv
  rw [← hout] at h0
  -- tracking along the pieces after the strand
  have hrest : ∀ k : ℕ, k ≤ R → lam.cutState (⋃ i, range (γ' i)) t' f' a' y' k =
      slideState (cornerPerm lam.sideLeTwo hb) c m (lam.cutState C t f a y (m + 2 + k : ℕ)) := by
    intro k hk
    have hfree : ∀ k : ℕ, k < R → (∀ i ≤ m + 1, lam.cutState C t f a y (((m + 2 : ℕ) : ℤ) + k) ≠
          slideOld (cornerPerm lam.sideLeTwo hb) x c i) ∧
        ∀ i ≤ m + 1, stateRev lam.side (fun g k => x g k + x g (k + 1))
          (lam.cutState C t f a y (((m + 2 : ℕ) : ℤ) + k + 1)) ≠
            slideOld (cornerPerm lam.sideLeTwo hb) x c i := by
      intro k hk
      constructor
      · intro i hi heq
        rw [← hold i hi] at heq
        obtain ⟨K₁, hK₁⟩ := h.cut.exists_eq_add_mul_of_cutState_eq h.subset h.finite h.inj heq
        have h2 := eq_of_eq_add_mul_of_abs_lt hK₁
          (by rw [abs_lt]; constructor <;> push_cast <;> omega)
        push_cast at h2
        omega
      · intro i hi
        rw [← hold i hi, ← hNx]
        exact h.stateRev_cutState_ne hb _ _
    have h1 := IsCutCurveOf.cutState_add_eq_slideState hb hx hrun hx' h h'
      (j := ((m + 2 : ℕ) : ℤ)) (j' := 0) h0 hfree k hk
    have e : ((m + 2 + k : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) + k := by push_cast; ring
    rw [zero_add] at h1
    rw [e]
    exact h1
  -- the pieces of the new block
  have hRst : lam.cutState (⋃ i, range (γ' i)) t' f' a' y' R =
      slideState (cornerPerm lam.sideLeTwo hb) c m
        (slideOld (cornerPerm lam.sideLeTwo hb) x c 0) := by
    rw [hrest R le_rfl]
    have h2 := h.cut.cutState_add_mul (C := C) 0 1
    rw [show (0 : ℤ) + 1 * ((m + 2 + R : ℕ) : ℤ) = ((m + 2 + R : ℕ) : ℤ) by ring] at h2
    have h3 := hold 0 (Nat.zero_le _)
    rw [Nat.cast_zero] at h3
    rw [h2, h3]
  generalize hd : Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c = d at k3b k3c hle ⊢
  have hnew : ∀ k : ℕ, 1 ≤ k → k + m + 1 ≤ d →
      lam.cutState (⋃ i, range (γ' i)) t' f' a' y' (R + k : ℕ) =
        slideNew (cornerPerm lam.sideLeTwo hb)
          (fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard) c k := by
    intro k
    induction k with
    | zero =>
      intro h1
      omega
    | succ k ih =>
      intro _ hk
      have s1 := h'.step ((R + k : ℕ) : ℤ)
      have e : ((R + k : ℕ) : ℤ) + 1 = ((R + (k + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [e] at s1
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [Nat.add_zero, hRst] at s1
        exact IsItineraryStep.unique lam.sideLeTwo s1 k3a
      · rw [ih hkpos (by omega)] at s1
        exact IsItineraryStep.unique lam.sideLeTwo s1 (k3b k hkpos (by omega))
  -- the curve closes up after the new block
  have hclose : lam.cutState (⋃ i, range (γ' i)) t' f' a' y' (R + (d - m) : ℕ) =
      lam.cutState (⋃ i, range (γ' i)) t' f' a' y' 0 := by
    have s1 := h'.step ((R + (d - m - 1) : ℕ) : ℤ)
    have e : ((R + (d - m - 1) : ℕ) : ℤ) + 1 = ((R + (d - m) : ℕ) : ℤ) := by
      have e' : d - m = d - m - 1 + 1 := by omega
      rw [e']
      push_cast
      ring
    rw [e, hnew (d - m - 1) (by omega) (by omega)] at s1
    rw [h0, hout]
    exact IsItineraryStep.unique lam.sideLeTwo s1 k3c
  -- the number of pieces
  obtain ⟨K₁, hK₁⟩ :=
    h'.cut.exists_eq_add_mul_of_cutState_eq h'.subset h'.finite h'.inj hclose.symm
  have hdiv : K' i' ∣ R + (d - m) := Int.natCast_dvd_natCast.1 ⟨K₁, by rw [hK₁]; ring⟩
  have hne : ∀ p : ℕ, 0 < p → p < R + (d - m) →
      lam.cutState (⋃ i, range (γ' i)) t' f' a' y' p ≠
        lam.cutState (⋃ i, range (γ' i)) t' f' a' y' 0 := by
    intro p hp0 hp heq
    rcases Nat.lt_or_ge R p with hRp | hpR
    · have h1 := hnew (p - R) (by omega) (by omega)
      rw [show R + (p - R) = p by omega] at h1
      rw [h1, h0] at heq
      exact slideState_ne_slideNew lam.sideLeTwo hb hx' hk0.1 hnn0 (k := p - R) (by omega)
        (by omega) heq.symm
    · have h1 := hrest p hpR
      rw [h1, h0] at heq
      have h3 := slideState_injOn (hnn p hpR) hnn0 heq
      obtain ⟨K₂, hK₂⟩ := h.cut.exists_eq_add_mul_of_cutState_eq h.subset h.finite h.inj h3
      have h4 := eq_of_eq_add_mul_of_abs_lt hK₂
        (by rw [abs_lt]; constructor <;> push_cast <;> omega)
      push_cast at h4
      omega
  have hM' : K' i' = R + (d - m) := by
    have hpos := h'.cut.pos
    have hle' := Nat.le_of_dvd (by omega) hdiv
    by_contra hne'
    have h2 := h'.cut.cutState_add_mul (C := ⋃ i, range (γ' i)) 0 1
    rw [show (0 : ℤ) + 1 * ((K' i' : ℕ) : ℤ) = ((K' i' : ℕ) : ℤ) by ring] at h2
    exact hne (K' i') hpos (by omega) h2
  rw [hM'] at h'
  exact ⟨i', ε, t', f', a', b', y', hε, h', hrest, hnew⟩

end Partner

end IdealTriangulation

end Surface
