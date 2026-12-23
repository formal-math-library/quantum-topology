import Canon.Lemmas.TemperleyLieb.PairSum
import Canon.Lemmas.TemperleyLieb.TraceJonesWenzl
import Canon.Lemmas.Tangle.KauffmanSum
import Canon.Lemmas.Diagram.CableCircles

/-!
# Weights that act as a projector on pairings

A weight on the pairings of `2 N` end points of a strip acts as a Jones–Wenzl projector when it is
`1` on the vertical strands, is carried by pairings with a turn-back otherwise, and every closing
with a turn-back has value `0`.  Used in place of the projector this needs no planarity of the
closing.

* `TemperleyLiebB.IsProjectorWeight`: the property.
* `TemperleyLiebB.exists_projectorWeight`: the coefficients of a Jones–Wenzl projector.
-/

namespace TemperleyLiebB

open Sum StateCircles

variable {K : Type*} [CommRing K] {N : ℕ}

/-- Two neighbouring points on one side of the strip. -/
def IsTurnback (x y : Fin N ⊕ Fin N) : Prop :=
  ∃ i j : Fin N, ((j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) ∧
    ((x = inl i ∧ y = inl j) ∨ (x = inr i ∧ y = inr j))

/-- A weight that acts as the projector on `N` strands with loop value `δ`. -/
structure IsProjectorWeight (δ : K) (w : (Fin N ⊕ Fin N → Fin N ⊕ Fin N) → K) : Prop where
  /-- The vertical strands have weight `1`. -/
  swap : w Sum.swap = 1
  /-- Only crossingless diagrams have a weight. -/
  isDiagram : ∀ κ, w κ ≠ 0 → IsDiagram κ
  /-- Other pairings with a weight have a turn-back. -/
  exists_turnback : ∀ κ, w κ ≠ 0 → κ ≠ Sum.swap → ∃ x y, IsTurnback x y ∧ κ x = y
  /-- A closing with a turn-back has value `0`. -/
  killed : ∀ P, IsPairing P ∅ → ∀ x y, IsTurnback x y → P x = y →
    ∑ κ, w κ * δ ^ numCircles κ P = 0

/-- The cup under the cap at the same places is one loop and the vertical strands. -/
theorem compose_cupAt_capAt (δ : K) {n : ℕ} (j : ℕ) (hj : j ≤ n) :
    compose δ (Finsupp.single (Diagram.cupAt j hj) (1 : K))
        (Finsupp.single (Diagram.capAt j hj) 1) = Finsupp.single (Diagram.id n) δ := by
  have hf : (Diagram.cupAt j hj).1 = flipPartner (capAtPartner j hj) := rfl
  obtain ⟨g, hg, hs⟩ := exists_stack_capAtPartner hj (Diagram.cupAt j hj).isPairing
  have hJ : (Diagram.cupAt j hj).1 (inr ⟨j, by omega⟩) = inr ⟨j + 1, by omega⟩ := by
    rw [hf]
    simp [flipPartner, capAtPartner_inl_left hj]
  have hgid : g = idPartner n := by
    funext x
    refine sumMap_skipTwo_injective (j := j) ?_
    rw [hg]
    have h₁ := fun i : Fin n => skipTwo_ne_left j i
    have h₂ := fun i : Fin n => skipTwo_ne_right j i
    rcases x with i | i
    · have e : (Diagram.cupAt j hj).1 (inl i) = inr (skipTwo j i) := rfl
      simp [splice, e, idPartner, Fin.ext_iff, h₁, h₂]
    · have e : (Diagram.cupAt j hj).1 (inr (skipTwo j i)) = inl i := by
        rw [hf]
        simp [flipPartner, capAtPartner_inl_skipTwo hj]
      simp [splice, e, idPartner, Fin.ext_iff, h₁, h₂]
  rw [compose_single_single,
    show (Diagram.cupAt j hj).comp (Diagram.capAt j hj) = Diagram.id n from
      Subtype.ext ((congrArg Prod.fst hs).trans hgid),
    show (Diagram.cupAt j hj).loops (Diagram.capAt j hj) = 1 from
      (congrArg Prod.snd hs).trans (if_pos hJ)]
  simp

/-- **The coefficients of a Jones–Wenzl projector.**  Over a field with nonzero loop value and
Chebyshev values `Δ 0, …, Δ (N - 1)` there is a projector weight; closing a combination of
diagrams up by it gives the coefficient of the identity diagram times `Δ N`. -/
theorem exists_projectorWeight {K : Type*} [Field K] (δ : K) (hδ : δ ≠ 0) (N : ℕ)
    (hΔ : ∀ j : ℕ, j < N → IsUnit ((Polynomial.Chebyshev.S K j).eval δ)) :
    ∃ w, IsProjectorWeight δ w ∧ ∀ W : Diagram N N →₀ K,
      ∑ κ, w κ * pairSum δ κ W =
        TL.eps K δ N W * (Polynomial.Chebyshev.S K N).eval δ := by
  classical
  set f : Diagram N N →₀ K := jonesWenzl K δ N with hf
  let w : (Fin N ⊕ Fin N → Fin N ⊕ Fin N) → K := fun κ =>
    if h : IsDiagram κ then f ⟨κ, h⟩ else 0
  have hwD : ∀ d : Diagram N N, w d.1 = f d := fun d => dif_pos d.2
  have hwne : ∀ κ, w κ ≠ 0 → ∃ d : Diagram N N, d.1 = κ := fun κ h => by
    by_cases hκ : IsDiagram κ
    · exact ⟨⟨κ, hκ⟩, rfl⟩
    · exact absurd (dif_neg hκ) h
  have hsum : ∀ F : (Fin N ⊕ Fin N → Fin N ⊕ Fin N) → K,
      ∑ κ, w κ * F κ = ∑ d : Diagram N N, f d * F d.1 := by
    intro F
    refine (Fintype.sum_of_injective (fun d : Diagram N N => d.1) Subtype.val_injective _ _
      (fun κ hκ => ?_) fun d => (congrArg (· * F d.1) (hwD d)).symm).symm
    have : w κ = 0 := by
      by_contra h
      obtain ⟨d, rfl⟩ := hwne κ h
      exact hκ ⟨d, rfl⟩
    rw [this, zero_mul]
  have hflip : ∀ d : Diagram N N, f d.flip = f d := fun d => by
    have h := congrArg (fun y : Diagram N N →₀ K => y d.flip)
      (flip_jonesWenzl (k := K) (δ := δ) hΔ)
    refine h.symm.trans ?_
    show Finsupp.mapDomain Diagram.flip f d.flip = f d
    exact Finsupp.mapDomain_apply (Function.LeftInverse.injective Diagram.flip_flip) f d
  -- closings with a turn-back at the bottom
  have hbot : ∀ P : Fin N ⊕ Fin N → Fin N ⊕ Fin N, IsPairing P ∅ → ∀ (j : ℕ) (hj : j + 1 < N),
      P (inl ⟨j, by omega⟩) = inl ⟨j + 1, hj⟩ → pairSum δ P f = 0 := by
    intro P hP j hj hPj
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    have hjn : j ≤ n := by omega
    have hPj' : P (inl ⟨j + 1, hj⟩) = inl ⟨j, by omega⟩ := by rw [← hPj, hP.1]
    have hmap : ∀ x : Fin n ⊕ Fin (n + 2), ∃ y,
        P (Sum.map (skipTwo j) id x) = Sum.map (skipTwo j) id y := by
      intro x
      rcases sumMap_skipTwo_id_cases hjn (P (Sum.map (skipTwo j) id x)) with h | h | ⟨y, hy⟩
      · have := congrArg P h
        rw [hP.1, hPj] at this
        exact absurd this (sumMap_skipTwo_id_ne_right hjn x)
      · have := congrArg P h
        rw [hP.1, hPj'] at this
        exact absurd this (sumMap_skipTwo_id_ne_left hjn x)
      · exact ⟨y, hy⟩
    choose g hg using hmap
    have hgP : IsPairing g ∅ := ⟨fun x => sumMap_skipTwo_id_injective (j := j) (by
      rw [← hg, ← hg, hP.1]), fun x => by
        simp only [Set.mem_empty_iff_false, iff_false]
        intro e
        exact (Set.notMem_empty _) ((hP.2 _).1 ((hg x).trans (congrArg _ e)))⟩
    obtain ⟨h₁, h₂, h₃⟩ := capAtPartner_stack_spec hjn hgP
    have hst : (stack (capAtPartner j hjn) g).1 = P := by
      funext v
      rcases sumMap_skipTwo_id_cases hjn v with rfl | rfl | ⟨x, rfl⟩
      · rw [h₁, hPj]
      · have hst := (isPairing_stack (isPairing_capAtPartner hjn) hgP).1
        rw [hPj', ← h₁, hst]
      · rw [h₂, hg]
    have hcup : compose δ (Finsupp.single (Diagram.cupAt j hjn) (1 : K)) f = 0 := by
      have hgen : compose δ (Finsupp.single (Diagram.cupCap j hj) 1) f = 0 :=
        jonesWenzl_mul_gen hΔ j hj
      have h := congrArg (compose δ (Finsupp.single (Diagram.cupAt j hjn) (1 : K))) hgen
      rw [map_zero, ← compose_capAt_cupAt δ j hjn, compose_assoc, ← compose_assoc,
        compose_cupAt_capAt] at h
      rw [show Finsupp.single (Diagram.id n) δ = δ • Finsupp.single (Diagram.id n) (1 : K) by
        simp, map_smul, LinearMap.smul_apply, compose_id_left] at h
      exact (smul_eq_zero.1 h).resolve_left hδ
    have key := pairSum_compose_single_left δ (Diagram.cupAt j hjn) f hgP
    rw [hcup, map_zero, show flipPartner (Diagram.cupAt j hjn).1 = capAtPartner j hjn from
      flipPartner_flipPartner _, h₃, hst, pow_zero, one_mul] at key
    exact key.symm
  refine ⟨w, ⟨?_, fun κ h => ?_, fun κ h hne => ?_, fun P hP x y hxy hPxy => ?_⟩, fun W => ?_⟩
  · show w (Diagram.id N).1 = 1
    rw [hwD]
    exact eps_jonesWenzl δ N
  · obtain ⟨d, rfl⟩ := hwne κ h
    exact d.2
  · obtain ⟨d, rfl⟩ := hwne κ h
    obtain ⟨i, hi, harc⟩ := Diagram.exists_inr_succ_of_ne_id (a := d) fun e =>
      hne (congrArg Subtype.val e)
    exact ⟨_, _, ⟨⟨i, by omega⟩, ⟨i + 1, hi⟩, Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩, harc⟩
  · rw [hsum fun κ => δ ^ numCircles κ P, ← pairSum_eq_sum]
    have bottom : ∀ Q, IsPairing Q ∅ → ∀ i j : Fin N, ((j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) →
        Q (inl i) = inl j → pairSum δ Q f = 0 := by
      intro Q hQ i j hij hQij
      rcases hij with h | h
      · refine hbot Q hQ i (h ▸ j.isLt) ?_
        rw [show (⟨(i : ℕ), _⟩ : Fin N) = i from rfl, hQij]
        exact congrArg inl (Fin.ext h)
      · refine hbot Q hQ j (h ▸ i.isLt) ?_
        rw [show (⟨(j : ℕ), _⟩ : Fin N) = j from rfl, ← hQij, hQ.1]
        exact congrArg inl (Fin.ext h)
    obtain ⟨i, j, hij, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hxy
    · exact bottom P hP i j hij hPxy
    · have hfl : flipLin f = f := flip_jonesWenzl hΔ
      rw [← hfl, pairSum_flipLin]
      exact bottom _ (isPairing_flipPartner hP) i j hij (by simp [flipPartner, hPxy])
  · rw [hsum fun κ => pairSum δ κ W]
    have h₁ : markovTrace K δ N (compose δ f W) =
        TL.eps K δ N W * (Polynomial.Chebyshev.S K N).eval δ :=
      (congrArg (fun y : Diagram N N →₀ K => markovTrace K δ N y) (mul_jonesWenzl hΔ W)).trans
        (((markovTrace K δ N).map_smul (TL.eps K δ N W) f).trans
          (congrArg (fun y => TL.eps K δ N W * y) (markovTrace_jonesWenzl N hΔ)))
    refine Eq.trans ?_ ((markovTrace_eq_pairSum δ N (compose δ f W)).symm.trans h₁)
    conv_rhs => rw [← Finsupp.univ_sum_single f]
    simp only [map_sum, LinearMap.sum_apply]
    refine (Fintype.sum_equiv ⟨Diagram.flip, Diagram.flip, Diagram.flip_flip, Diagram.flip_flip⟩
      _ _ fun d => ?_).symm
    show pairSum δ Sum.swap (compose δ (Finsupp.single d (f d)) W) = f d.flip * pairSum δ d.flip.1 W
    rw [hflip, show Finsupp.single d (f d) = f d • Finsupp.single d (1 : K) by simp,
      map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul]
    obtain ⟨e₁, e₂⟩ := stack_idPartner_right (isPairing_flipPartner d.isPairing)
    have k := pairSum_compose_single_left δ d W (κ := idPartner N) (isPairing_idPartner N)
    rw [e₁, e₂, pow_zero, one_mul] at k
    exact congrArg (fun y => f d * y) k

end TemperleyLiebB
