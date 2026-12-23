/-
Tracking the curves of two normal systems whose numbers of points differ by a slide: the
partner relation.
-/
import Canon.Lemmas.Surface.VertexSlide.TrackPartner

/-!
# Tracking a slide across a vertex: the partner relation

Let two cut normal curve systems of a triangulated surface have numbers of points on the sides
of the faces which differ by the slide of a run across a vertex.  A curve of the second system
is a *partner* of a curve of the first (`Surface.IdealTriangulation.IsSlidePartner`) when the
shift of the slide carries the kept states of the first curve to states of the second, and
every state of the second is such a shifted state or a state of the strand after the slide.
Every curve of the first system has a partner; two curves with a common partner are equal, and
every curve of the second system is the only partner of some curve of the first.

## Main definitions

* `Surface.IdealTriangulation.IsSlidePartner`: the partner relation.

## Main statements

* `Surface.IdealTriangulation.IsSlidePartner.eq_of_partner`: two curves with a common partner
  are equal.
* `Surface.IdealTriangulation.IsNormalSystem.exists_forall_isSlidePartner_eq`: every curve of
  the second system is the only partner of some curve of the first.
* `Surface.IdealTriangulation.IsNormalSystem.exists_isSlidePartner_of_ne`: a curve which is
  not the curve through the strand of the run has a partner which runs through the same faces
  and sides.
* `Surface.IdealTriangulation.IsNormalSystem.exists_isSlidePartner_of_block`: the curve through
  the strand of the run has a partner which runs through the same faces and sides, except that
  it runs through the new block instead of the old one.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

open IdealRealization

variable {F E : Type*}

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {lam : IdealTriangulation S F E}
  {n n' : ℕ} {γ : Fin n → ℝ → S} {γ' : Fin n' → ℝ → S}

/-- The curve `γ' i'` of the second curve system is a *partner* of the curve `γ i` of the
first under the slide of the run `c, σ c, …, σ^(m-1) c` of the corner numbers `x`: the shift of
the slide carries the kept states in `γ i` to states in `γ' i'`; some state in `γ i` is kept;
every state in `γ' i'` is the shift of a kept state in `γ i`, or a state of the strand after
the slide, possibly seen from the other side of its edge; and if `γ i` is the curve through
the strand of the run, then the states of the strand after the slide are states in `γ' i'`. -/
structure IsSlidePartner (lam : IdealTriangulation S F E) (γ : Fin n → ℝ → S)
    (γ' : Fin n' → ℝ → S) (σ : Equiv.Perm (F × Fin 3)) (x : F → Fin 3 → ℕ) (c : F × Fin 3)
    (m : ℕ) (i : Fin n) (i' : Fin n') : Prop where
  map : ∀ P, IsKeptState lam.side σ x c m P →
    lam.IsStateIn (⋃ i, range (γ i)) (range (γ i)) P →
    lam.IsStateIn (⋃ i, range (γ' i)) (range (γ' i')) (slideState σ c m P)
  exists_kept : ∃ P, IsKeptState lam.side σ x c m P ∧
    lam.IsStateIn (⋃ i, range (γ i)) (range (γ i)) P
  comap : ∀ P', lam.IsStateIn (⋃ i, range (γ' i)) (range (γ' i')) P' →
    (∃ P, IsKeptState lam.side σ x c m P ∧ lam.IsStateIn (⋃ i, range (γ i)) (range (γ i)) P ∧
      slideState σ c m P = P') ∨
    ∃ k, 1 ≤ k ∧ k + m + 1 ≤ Function.minimalPeriod σ c ∧
      (P' = slideNew σ (fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard) c k ∨
        stateRev lam.side (fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard) P' =
          slideNew σ (fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard) c k)
  new : lam.IsStateIn (⋃ i, range (γ i)) (range (γ i)) (slideOld σ x c 0) →
    ∀ k, 1 ≤ k → k + m + 1 ≤ Function.minimalPeriod σ c →
      lam.IsStateIn (⋃ i, range (γ' i)) (range (γ' i'))
        (slideNew σ (fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard) c k)

variable (hb : ∀ f k, ¬ IsBoundarySide lam.side f k) {x : F → Fin 3 → ℕ} {c : F × Fin 3}
  {m : ℕ}
  (hx : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1))
  (hrun : IsSlideRun (cornerPerm lam.sideLeTwo hb) x c m)
  (hx' : ∀ g k, ((lam.sideParams (⋃ i, range (γ' i)) g k).ncard : ℤ) =
    (x g k + x g (k + 1) : ℕ) + slideShift (cornerPerm lam.sideLeTwo hb) c m (g, k) +
      slideShift (cornerPerm lam.sideLeTwo hb) c m (partner lam.side g k))

section Correspondence

variable {δ δ' : ℝ → S} {M M' : ℕ} {t t' : ℤ → ℝ} {f f' : ℤ → F} {a b a' b' : ℤ → Fin 3}
  {y y' : ℤ → ℝ → Fin 3 → ℝ}

include hx hrun hx' in
/-- **Partners from cut curves.**  Let `γ i` and `γ' i'`, run forwards or backwards, be cut
curves of the two systems such that every piece of the first is a piece of the strand of the
run or has a state whose shift is the state of a piece of the second, and every piece of the
second has a state which is the shift of the state of a piece of the first outside the strand,
or a state of the strand after the slide.  Then `γ' i'` is a partner of `γ i`. -/
theorem IsCutCurveOf.isSlidePartner {i : Fin n} {i' : Fin n'}
    (h : lam.IsCutCurveOf (⋃ i, range (γ i)) δ M t f a b y) (hr : range δ = range (γ i))
    (h' : lam.IsCutCurveOf (⋃ i, range (γ' i)) δ' M' t' f' a' b' y')
    (hr' : range δ' = range (γ' i'))
    (H0 : ∀ j k, 1 ≤ k → k ≤ m + 1 → stateRev lam.side (fun g k => x g k + x g (k + 1))
      (lam.cutState (⋃ i, range (γ i)) t f a y j) ≠
        slideOld (cornerPerm lam.sideLeTwo hb) x c k)
    (H1 : ∀ j, (∃ k, 1 ≤ k ∧ k ≤ m + 1 ∧ lam.cutState (⋃ i, range (γ i)) t f a y j =
        slideOld (cornerPerm lam.sideLeTwo hb) x c k) ∨
      ∃ j', lam.cutState (⋃ i, range (γ' i)) t' f' a' y' j' =
        slideState (cornerPerm lam.sideLeTwo hb) c m (lam.cutState (⋃ i, range (γ i)) t f a y j))
    (H2 : ∀ j', (∃ j, (∀ k, 1 ≤ k → k ≤ m + 1 → lam.cutState (⋃ i, range (γ i)) t f a y j ≠
          slideOld (cornerPerm lam.sideLeTwo hb) x c k) ∧
        lam.cutState (⋃ i, range (γ' i)) t' f' a' y' j' =
          slideState (cornerPerm lam.sideLeTwo hb) c m
            (lam.cutState (⋃ i, range (γ i)) t f a y j)) ∨
      ∃ k, 1 ≤ k ∧ k + m + 1 ≤ Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c ∧
        lam.cutState (⋃ i, range (γ' i)) t' f' a' y' j' =
          slideNew (cornerPerm lam.sideLeTwo hb)
            (fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard) c k)
    (H3 : ∃ j, ∀ k, 1 ≤ k → k ≤ m + 1 → lam.cutState (⋃ i, range (γ i)) t f a y j ≠
      slideOld (cornerPerm lam.sideLeTwo hb) x c k)
    (H4 : lam.IsStateIn (⋃ i, range (γ i)) (range (γ i))
        (slideOld (cornerPerm lam.sideLeTwo hb) x c 0) →
      ∀ k, 1 ≤ k → k + m + 1 ≤ Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c →
        ∃ j', lam.cutState (⋃ i, range (γ' i)) t' f' a' y' j' =
          slideNew (cornerPerm lam.sideLeTwo hb)
            (fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard) c k) :
    lam.IsSlidePartner γ γ' (cornerPerm lam.sideLeTwo hb) x c m i i' := by
  have hNx : (fun g k => (lam.sideParams (⋃ i, range (γ i)) g k).ncard) =
      fun g k => x g k + x g (k + 1) := funext fun g => funext fun k => hx g k
  have hsym := add_eq_partner_of_ncard_eq hb hx
  have hval : ∀ j, (lam.cutState (⋃ i, range (γ i)) t f a y j).2.2 <
      x (lam.cutState (⋃ i, range (γ i)) t f a y j).1
          (lam.cutState (⋃ i, range (γ i)) t f a y j).2.1 +
        x (lam.cutState (⋃ i, range (γ i)) t f a y j).1
          ((lam.cutState (⋃ i, range (γ i)) t f a y j).2.1 + 1) := fun j => by
    have h1 := h.cutState_lt j
    rw [hx] at h1
    exact h1
  have hkj : ∀ j, (∀ k, 1 ≤ k → k ≤ m + 1 → lam.cutState (⋃ i, range (γ i)) t f a y j ≠
      slideOld (cornerPerm lam.sideLeTwo hb) x c k) →
      IsKeptState lam.side (cornerPerm lam.sideLeTwo hb) x c m
        (lam.cutState (⋃ i, range (γ i)) t f a y j) :=
    fun j hj => ⟨hval j, fun k h1 hk => ⟨hj k h1 hk, H0 j k h1 hk⟩⟩
  have hK5 : ∀ P, IsKeptState lam.side (cornerPerm lam.sideLeTwo hb) x c m P →
      stateRev lam.side (fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard)
          (slideState (cornerPerm lam.sideLeTwo hb) c m P) =
        slideState (cornerPerm lam.sideLeTwo hb) c m
          (stateRev lam.side (fun g k => x g k + x g (k + 1)) P) :=
    fun P hP => (hrun.stateRev_slideState lam.sideLeTwo hb hx' hP.1 hP.2).1
  have hin : ∀ j, lam.IsStateIn (⋃ i, range (γ i)) (range (γ i))
      (lam.cutState (⋃ i, range (γ i)) t f a y j) := fun j => hr ▸ h.isStateIn_cutState j
  have hin' : ∀ j, lam.IsStateIn (⋃ i, range (γ' i)) (range (γ' i'))
      (lam.cutState (⋃ i, range (γ' i)) t' f' a' y' j) :=
    fun j => hr' ▸ h'.isStateIn_cutState j
  have hA : range (γ i) ⊆ ⋃ i, range (γ i) := subset_iUnion (fun i => range (γ i)) i
  have hA' : range (γ' i') ⊆ ⋃ i, range (γ' i) := subset_iUnion (fun i => range (γ' i)) i'
  have hrev : ∀ j, lam.IsStateIn (⋃ i, range (γ i)) (range (γ i))
      (stateRev lam.side (fun g k => x g k + x g (k + 1))
        (lam.cutState (⋃ i, range (γ i)) t f a y j)) := fun j => by
    have h1 := (hin j).stateRev hb hA h.finite
    rw [hNx] at h1
    exact h1
  have hrev' : ∀ j, lam.IsStateIn (⋃ i, range (γ' i)) (range (γ' i'))
      (stateRev lam.side (fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard)
        (lam.cutState (⋃ i, range (γ' i)) t' f' a' y' j)) :=
    fun j => (hin' j).stateRev hb hA' h'.finite
  refine ⟨fun P hP hPin => ?_, ?_, fun P' hPin => ?_, fun hPin k h1 hk => ?_⟩
  · -- the shift of a kept state of the first curve
    rw [← hr] at hPin
    obtain ⟨j, rfl | rfl⟩ := h.cut.exists_cutState_of_isStateIn h.subset h.finite hPin
    · rcases H1 j with ⟨k, h1, hk, e⟩ | ⟨j', e⟩
      · exact absurd e (hP.2 k h1 hk).1
      · rw [← e]
        exact hin' j'
    · rw [hNx] at hP ⊢
      have hQ : IsKeptState lam.side (cornerPerm lam.sideLeTwo hb) x c m
          (lam.cutState (⋃ i, range (γ i)) t f a y j) := by
        have h1 := hP.stateRev lam.sideLeTwo hb hsym
        rw [stateRev_stateRev lam.sideLeTwo hb (N := fun g k => x g k + x g (k + 1))
          (fun g k => (hsym g k).symm) (hval j)] at h1
        exact h1
      rcases H1 j with ⟨k, h1, hk, e⟩ | ⟨j', e⟩
      · exact absurd e (hQ.2 k h1 hk).1
      · rw [← hK5 _ hQ, ← e]
        exact hrev' j'
  · -- a kept state of the first curve
    obtain ⟨j, hj⟩ := H3
    exact ⟨_, hkj j hj, hin j⟩
  · -- the states of the second curve
    rw [← hr'] at hPin
    obtain ⟨j', rfl | rfl⟩ := h'.cut.exists_cutState_of_isStateIn h'.subset h'.finite hPin
    · rcases H2 j' with ⟨j, hj, e⟩ | ⟨k, h1, hk, e⟩
      · exact Or.inl ⟨_, hkj j hj, hin j, e.symm⟩
      · exact Or.inr ⟨k, h1, hk, Or.inl e⟩
    · rcases H2 j' with ⟨j, hj, e⟩ | ⟨k, h1, hk, e⟩
      · refine Or.inl ⟨_, (hkj j hj).stateRev lam.sideLeTwo hb hsym, hrev j, ?_⟩
        rw [e, hK5 _ (hkj j hj)]
      · refine Or.inr ⟨k, h1, hk, Or.inr ?_⟩
        rw [stateRev_stateRev lam.sideLeTwo hb
          (N := fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard)
          (ncard_sideParams_partner hb _) (h'.cutState_lt j')]
        exact e
  · -- the states of the strand after the slide
    obtain ⟨j', e⟩ := H4 hPin k h1 hk
    rw [← e]
    exact hin' j'

end Correspondence

variable [ChartedSpace (EuclideanHalfSpace 2) S]
  {K : Fin n → ℕ} {T : Fin n → ℤ → ℝ} {G : Fin n → ℤ → F} {A B : Fin n → ℤ → Fin 3}
  {Y : Fin n → ℤ → ℝ → Fin 3 → ℝ}
  {K' : Fin n' → ℕ} {T' : Fin n' → ℤ → ℝ} {G' : Fin n' → ℤ → F} {A' B' : Fin n' → ℤ → Fin 3}
  {Y' : Fin n' → ℤ → ℝ → Fin 3 → ℝ}

include hx hrun hx' in
/-- **Two curves with a common partner are equal.** -/
theorem IsSlidePartner.eq_of_partner (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (K i) (T i) (G i) (A i) (B i) (Y i))
    {i₁ i₂ : Fin n} {i' : Fin n'}
    (h₁ : lam.IsSlidePartner γ γ' (cornerPerm lam.sideLeTwo hb) x c m i₁ i')
    (h₂ : lam.IsSlidePartner γ γ' (cornerPerm lam.sideLeTwo hb) x c m i₂ i') : i₁ = i₂ := by
  obtain ⟨P₂, hk₂, hin₂⟩ := h₂.exists_kept
  have hK5₂ := hrun.stateRev_slideState lam.sideLeTwo hb hx' hk₂.1 hk₂.2
  rcases h₁.comap _ (h₂.map P₂ hk₂ hin₂) with ⟨P₁, hk₁, hin₁, e⟩ | ⟨k, h1, hk, e | e⟩
  · have hK5₁ := hrun.stateRev_slideState lam.sideLeTwo hb hx' hk₁.1 hk₁.2
    have hPP := slideState_injOn hK5₁.2 hK5₂.2 e
    subst hPP
    exact hn.eq_of_isStateIn hcs hin₁ hin₂
  · exact absurd e (slideState_ne_slideNew lam.sideLeTwo hb hx' hk₂.1 hK5₂.2 h1 hk)
  · rw [hK5₂.1] at e
    have hk₂' := hk₂.stateRev lam.sideLeTwo hb (add_eq_partner_of_ncard_eq hb hx)
    have hK5' := hrun.stateRev_slideState lam.sideLeTwo hb hx' hk₂'.1 hk₂'.2
    exact absurd e (slideState_ne_slideNew lam.sideLeTwo hb hx' hk₂'.1 hK5'.2 h1 hk)

include hx hrun hx' in
/-- **Every curve of the second system is the only partner of some curve of the first.** -/
theorem IsNormalSystem.exists_forall_isSlidePartner_eq (hn' : lam.IsNormalSystem γ')
    (hcs : ∀ i, lam.IsCutStructure (γ i) (K i) (T i) (G i) (A i) (B i) (Y i))
    (hcs' : ∀ i, lam.IsCutStructure (γ' i) (K' i) (T' i) (G' i) (A' i) (B' i) (Y' i))
    (i' : Fin n') :
    ∃ i, ∀ i'', lam.IsSlidePartner γ γ' (cornerPerm lam.sideLeTwo hb) x c m i i'' →
      i'' = i' := by
  have hsym := add_eq_partner_of_ncard_eq hb hx
  have hA' : range (γ' i') ⊆ ⋃ i, range (γ' i) := subset_iUnion (fun i => range (γ' i)) i'
  have hP' := (hcs' i').isStateIn_cutState (⋃ i, range (γ' i)) 0
  have hlt := hP'.lt hA' (IsNormalSystem.finite_sideParams hcs')
  rcases hrun.exists_slideState_eq lam.sideLeTwo hb hsym hx' hlt with
    ⟨P, hP, hrem, e⟩ | ⟨k, h1, hk, e⟩
  · have hPv : P.2.2 < (lam.sideParams (⋃ i, range (γ i)) P.1 P.2.1).ncard := by
      rw [hx]
      exact hP
    obtain ⟨i, hi⟩ := IsNormalSystem.exists_isStateIn hcs hPv
    refine ⟨i, fun i'' hpart => ?_⟩
    have h2 := hpart.map P ⟨hP, hrem⟩ hi
    rw [e] at h2
    exact hn'.eq_of_isStateIn hcs' h2 hP'
  · have hv : (slideOld (cornerPerm lam.sideLeTwo hb) x c 0).2.2 <
        (lam.sideParams (⋃ i, range (γ i)) (slideOld (cornerPerm lam.sideLeTwo hb) x c 0).1
          (slideOld (cornerPerm lam.sideLeTwo hb) x c 0).2.1).ncard := by
      rw [hx]
      exact hrun.slideOld_zero_lt
    obtain ⟨i, hi⟩ := IsNormalSystem.exists_isStateIn hcs hv
    refine ⟨i, fun i'' hpart => ?_⟩
    have h2 := hpart.new hi k h1 hk
    rcases e with e | e
    · rw [← e] at h2
      exact hn'.eq_of_isStateIn hcs' h2 hP'
    · rw [← e] at h2
      exact hn'.eq_of_isStateIn hcs' h2
        (hP'.stateRev hb hA' (IsNormalSystem.finite_sideParams hcs'))

include hx hrun hx' in
/-- **The partner of a curve which is not the curve through the strand.**  A curve of the
first system other than the curve through the strand of the run has a partner which, run
forwards or backwards, has a cut structure with the same number of pieces, in the same faces
and through the same sides. -/
theorem IsNormalSystem.exists_isSlidePartner_of_ne (hn : lam.IsNormalSystem γ)
    (hn' : lam.IsNormalSystem γ')
    (hcs : ∀ i, lam.IsCutStructure (γ i) (K i) (T i) (G i) (A i) (B i) (Y i))
    (hcs' : ∀ i, lam.IsCutStructure (γ' i) (K' i) (T' i) (G' i) (A' i) (B' i) (Y' i))
    {i₀ : Fin n} {ε₀ : ℝ} (hε₀ : ε₀ = 1 ∨ ε₀ = -1) {M₀ : ℕ} {t₀ : ℤ → ℝ} {f₀ : ℤ → F}
    {a₀ b₀ : ℤ → Fin 3} {y₀ : ℤ → ℝ → Fin 3 → ℝ}
    (h₀ : lam.IsCutCurveOf (⋃ i, range (γ i)) (fun s => γ i₀ (ε₀ * s)) M₀ t₀ f₀ a₀ b₀ y₀)
    (hold : ∀ k : ℕ, k ≤ m + 1 → lam.cutState (⋃ i, range (γ i)) t₀ f₀ a₀ y₀ k =
      slideOld (cornerPerm lam.sideLeTwo hb) x c k)
    {i : Fin n} (hi : i ≠ i₀) :
    ∃ (i' : Fin n') (ε : ℝ) (t' : ℤ → ℝ) (y' : ℤ → ℝ → Fin 3 → ℝ), (ε = 1 ∨ ε = -1) ∧
      lam.IsSlidePartner γ γ' (cornerPerm lam.sideLeTwo hb) x c m i i' ∧
      lam.IsCutStructure (fun s => γ' i' (ε * s)) (K i) t' (G i) (A i) (B i) y' := by
  have hNx : (fun g k => (lam.sideParams (⋃ i, range (γ i)) g k).ncard) =
      fun g k => x g k + x g (k + 1) := funext fun g => funext fun k => hx g k
  have h := hn.isCutCurveOf hcs i
  have hin₀ : ∀ k : ℕ, k ≤ m + 1 → lam.IsStateIn (⋃ i, range (γ i)) (range (γ i₀))
      (slideOld (cornerPerm lam.sideLeTwo hb) x c k) := fun k hk => by
    have e := range_mul_eq (γ := γ i₀) hε₀
    rw [← hold k hk, ← e]
    exact h₀.isStateIn_cutState k
  have hdisj : ∀ P, lam.IsStateIn (⋃ i, range (γ i)) (range (γ i)) P → ∀ k ≤ m + 1,
      P ≠ slideOld (cornerPerm lam.sideLeTwo hb) x c k := by
    intro P hP k hk e
    rw [e] at hP
    exact hi (hn.eq_of_isStateIn hcs hP (hin₀ k hk))
  have hrev : ∀ j, lam.IsStateIn (⋃ i, range (γ i)) (range (γ i))
      (stateRev lam.side (fun g k => x g k + x g (k + 1))
        (lam.cutState (⋃ i, range (γ i)) (T i) (G i) (A i) (Y i) j)) := fun j => by
    have h1 := (h.isStateIn_cutState j).stateRev hb h.subset h.finite
    rw [hNx] at h1
    exact h1
  obtain ⟨i', ε, t', y', hε, h', hst⟩ := h.exists_partner hb hx hrun hx' hn' hcs'
    (fun j => ⟨fun k hk => hdisj _ (h.isStateIn_cutState j) k hk,
      fun k hk => hdisj _ (hrev (j + 1)) k hk⟩)
  refine ⟨i', ε, t', y', hε, ?_, h'.cut⟩
  exact h.isSlidePartner hb hx hrun hx' rfl h' (range_mul_eq hε)
    (fun j k _ hk => hdisj _ (hrev j) k hk) (fun j => Or.inr ⟨j, hst j⟩)
    (fun j => Or.inl ⟨j, fun k _ hk => hdisj _ (h.isStateIn_cutState j) k hk, hst j⟩)
    ⟨0, fun k _ hk => hdisj _ (h.isStateIn_cutState 0) k hk⟩
    (fun hP => absurd (hn.eq_of_isStateIn hcs hP (hin₀ 0 (Nat.zero_le _))) hi)

include hx hrun hx' in
/-- **The partner of the curve through the strand.**  Let the curve `γ i₀` of the first
system, run forwards or backwards, be cut so that its first `m + 2` pieces are the strand of
the run, with `R` more pieces.  Then it has a partner which, run forwards or backwards, has a
cut structure with `R + d - m` pieces, `d` the number of corners at the vertex: its piece `0`
enters its face as the strand enters the run, its pieces `1, …, d - m - 1` enter their faces as
the strand after the slide, and its last `R` pieces enter their faces as the last `R` pieces
of `γ i₀`. -/
theorem IsNormalSystem.exists_isSlidePartner_of_block (hn' : lam.IsNormalSystem γ')
    (hcs' : ∀ i, lam.IsCutStructure (γ' i) (K' i) (T' i) (G' i) (A' i) (B' i) (Y' i))
    {i₀ : Fin n} {ε₀ : ℝ} (hε₀ : ε₀ = 1 ∨ ε₀ = -1) {R : ℕ} {t : ℤ → ℝ} {f : ℤ → F}
    {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}
    (h : lam.IsCutCurveOf (⋃ i, range (γ i)) (fun s => γ i₀ (ε₀ * s)) (m + 2 + R) t f a b y)
    (hold : ∀ k : ℕ, k ≤ m + 1 → lam.cutState (⋃ i, range (γ i)) t f a y k =
      slideOld (cornerPerm lam.sideLeTwo hb) x c k)
    (hout : lam.cutState (⋃ i, range (γ i)) t f a y (m + 2 : ℕ) =
      slideOut lam.side (cornerPerm lam.sideLeTwo hb) x c m) :
    ∃ (i' : Fin n') (ε : ℝ) (t' : ℤ → ℝ) (f' : ℤ → F) (a' b' : ℤ → Fin 3)
      (y' : ℤ → ℝ → Fin 3 → ℝ), (ε = 1 ∨ ε = -1) ∧
      lam.IsSlidePartner γ γ' (cornerPerm lam.sideLeTwo hb) x c m i₀ i' ∧
      lam.IsCutStructure (fun s => γ' i' (ε * s))
        (R + (Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c - m)) t' f' a' b' y' ∧
      (f' 0, a' 0) = ((slideOld (cornerPerm lam.sideLeTwo hb) x c 0).1,
        (slideOld (cornerPerm lam.sideLeTwo hb) x c 0).2.1) ∧
      (∀ k : ℕ, 1 ≤ k → k + m + 1 ≤ Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c →
        (f' k, a' k) = ((slideNew (cornerPerm lam.sideLeTwo hb)
            (fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard) c k).1,
          (slideNew (cornerPerm lam.sideLeTwo hb)
            (fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard) c k).2.1)) ∧
      ∀ k : ℕ, k < R → (f (m + 2 + k : ℕ), a (m + 2 + k : ℕ)) =
        (f' (Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c - m + k : ℕ),
          a' (Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c - m + k : ℕ)) := by
  have hNx : (fun g k => (lam.sideParams (⋃ i, range (γ i)) g k).ncard) =
      fun g k => x g k + x g (k + 1) := funext fun g => funext fun k => hx g k
  obtain ⟨i', ε, t', f', a', b', y', hε, h', hrest, hnew⟩ :=
    h.exists_partner_of_block hb hx hrun hx' hn' hcs' hold hout
  have hle := hrun.le
  have hper : lam.cutState (⋃ i, range (γ i)) t f a y (m + 2 + R : ℕ) =
      slideOld (cornerPerm lam.sideLeTwo hb) x c 0 := by
    have h2 := h.cut.cutState_add_mul (C := ⋃ i, range (γ i)) 0 1
    rw [show (0 : ℤ) + 1 * ((m + 2 + R : ℕ) : ℤ) = ((m + 2 + R : ℕ) : ℤ) by ring] at h2
    have h3 := hold 0 (Nat.zero_le _)
    rw [Nat.cast_zero] at h3
    rw [h2, h3]
  have hpart : lam.IsSlidePartner γ γ' (cornerPerm lam.sideLeTwo hb) x c m i₀ i' := by
    refine h.isSlidePartner hb hx hrun hx' (range_mul_eq hε₀) h' (range_mul_eq hε)
      (fun j k _ hk => ?_) (fun j => ?_) (fun j' => ?_) ?_ (fun _ k h1 hk => ?_)
    · rw [← hold k hk, ← hNx]
      exact h.stateRev_cutState_ne hb _ _
    · obtain ⟨K₀, p, hpM, hp⟩ := exists_natCast_lt_eq_add_mul h.cut.pos j
      have ej : lam.cutState (⋃ i, range (γ i)) t f a y j =
          lam.cutState (⋃ i, range (γ i)) t f a y p := by
        rw [hp, h.cut.cutState_add_mul]
      rcases Nat.eq_zero_or_pos p with rfl | hp0
      · refine Or.inr ⟨R, ?_⟩
        have h3 := hold 0 (Nat.zero_le _)
        rw [hrest R le_rfl, ej, hper, h3]
      · rcases Nat.lt_or_ge (m + 1) p with hp1 | hp1
        · refine Or.inr ⟨(p - (m + 2) : ℕ), ?_⟩
          rw [hrest (p - (m + 2)) (by omega), ej, show m + 2 + (p - (m + 2)) = p by omega]
        · exact Or.inl ⟨p, hp0, hp1, by rw [ej]; exact hold p hp1⟩
    · obtain ⟨K₀, p, hpM, hp⟩ := exists_natCast_lt_eq_add_mul h'.cut.pos j'
      have ej : lam.cutState (⋃ i, range (γ' i)) t' f' a' y' j' =
          lam.cutState (⋃ i, range (γ' i)) t' f' a' y' p := by
        rw [hp, h'.cut.cutState_add_mul]
      rcases Nat.lt_or_ge R p with hpR | hpR
      · refine Or.inr ⟨p - R, by omega, by omega, ?_⟩
        have h1 := hnew (p - R) (by omega) (by omega)
        rw [show R + (p - R) = p by omega] at h1
        rw [ej]
        exact h1
      · refine Or.inl ⟨((m + 2 + p : ℕ) : ℤ), fun k h1 hk =>
          ((h.isKeptState_cutState_of_block hb hx hold p hpR).2 k h1 hk).1, ?_⟩
        rw [ej]
        exact hrest p hpR
    · exact ⟨((m + 2 + 0 : ℕ) : ℤ), fun k h1 hk =>
        ((h.isKeptState_cutState_of_block hb hx hold 0 (Nat.zero_le _)).2 k h1 hk).1⟩
    · exact ⟨((R + k : ℕ) : ℤ), hnew k h1 hk⟩
  refine ⟨i', ε, fun j => t' (j + R), fun j => f' (j + R), fun j => a' (j + R),
    fun j => b' (j + R), fun j => y' (j + R), hε, hpart, h'.cut.shift R, ?_, fun k h1 hk => ?_,
    fun k hk => ?_⟩
  · have e := hrest R le_rfl
    rw [hper] at e
    have e1 : f' R = (slideOld (cornerPerm lam.sideLeTwo hb) x c 0).1 :=
      congrArg (fun P : F × Fin 3 × ℕ => P.1) e
    have e2 : a' R = (slideOld (cornerPerm lam.sideLeTwo hb) x c 0).2.1 :=
      congrArg (fun P : F × Fin 3 × ℕ => P.2.1) e
    have e0 : (0 : ℤ) + R = R := zero_add _
    rw [← e0] at e1 e2
    exact congrArg₂ Prod.mk e1 e2
  · have e := hnew k h1 hk
    have ek : ((R + k : ℕ) : ℤ) = (k : ℤ) + R := by push_cast; ring
    rw [ek] at e
    have e1 : f' ((k : ℤ) + R) = (slideNew (cornerPerm lam.sideLeTwo hb)
        (fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard) c k).1 :=
      congrArg (fun P : F × Fin 3 × ℕ => P.1) e
    have e2 : a' ((k : ℤ) + R) = (slideNew (cornerPerm lam.sideLeTwo hb)
        (fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard) c k).2.1 :=
      congrArg (fun P : F × Fin 3 × ℕ => P.2.1) e
    exact congrArg₂ Prod.mk e1 e2
  · have e := hrest k hk.le
    have h2 := h'.cut.cutState_add_mul (C := ⋃ i, range (γ' i)) k 1
    have ek : (k : ℤ) + 1 * ((R + (Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c - m) :
        ℕ) : ℤ) = ((Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c - m + k : ℕ) : ℤ) +
          R := by
      push_cast
      ring
    rw [ek, e] at h2
    have e1 : f' (((Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c - m + k : ℕ) : ℤ) +
        R) = f (m + 2 + k : ℕ) := congrArg (fun P : F × Fin 3 × ℕ => P.1) h2
    have e2 : a' (((Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c - m + k : ℕ) : ℤ) +
        R) = a (m + 2 + k : ℕ) := congrArg (fun P : F × Fin 3 × ℕ => P.2.1) h2
    exact (congrArg₂ Prod.mk e1 e2).symm

end IdealTriangulation

end Surface
