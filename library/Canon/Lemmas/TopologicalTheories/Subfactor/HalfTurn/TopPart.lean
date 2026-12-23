import Canon.Lemmas.TopologicalTheories.Subfactor.HalfTurn.WalkSums
import Canon.Lemmas.SmallIndexSubfactors.Duality.Rotation
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.LowClick

/-!
# The new part of a level and the rotation

In a frame of the row `0` the walks to the vertices of depth `n` make the projection of `A 0 n`
off the ideal of `e (n - 1)`. At an even level the rotation fixes it. If each vertex of depth `n`
has one walk, and the weight of one of them is that of no other, then the rotation fixes the
projection of that vertex as well.

## Main definitions

* `FarTopology.Subfactor.endProj`: the projection of a vertex at a level.

## Main results

* `FarTopology.Subfactor.rotation_endProj_of_unique`: the sole vertex of its depth.
* `FarTopology.Subfactor.rotation_endProj_of_weight`: a vertex told apart by its weight.
-/

noncomputable section

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {G : GradedShape} (F : RowFrame L 0 G)

/-- The sum of the units of the walks of length `n` to a vertex. -/
def endProj (n : ℕ) (v : G.V) : 𝔄 :=
  ∑ p ∈ walks G n v, word F p * star (word F p)

/-- The projection of a vertex lies in the level and is self-adjoint. -/
theorem endProj_mem (n : ℕ) (v : G.V) : endProj F n v ∈ L.alg 0 n :=
  sum_mem fun p hp => by
    have h := (word_mem F hp).1
    rw [Nat.zero_add] at h
    exact mul_mem h (star_mem h)

/-- The projection of a vertex is self-adjoint. -/
theorem star_endProj (n : ℕ) (v : G.V) : star (endProj F n v) = endProj F n v := by
  simp only [endProj, star_sum, star_mul, star_star]

/-- The projections of the vertices are orthogonal idempotents. -/
theorem endProj_mul_endProj (n : ℕ) (v w : G.V) :
    endProj F n v * endProj F n w = if v = w then endProj F n v else 0 := by
  simp only [endProj, Finset.sum_mul]
  split_ifs with h
  · subst h
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single p]
    · rw [mul_assoc, ← mul_assoc (star (word F p)), star_word_mul_word F hp hp, if_pos rfl,
        proj_mul_star_word F hp]
    · intro q hq hqp
      rw [mul_assoc, ← mul_assoc (star (word F p)), star_word_mul_word F hp hq, if_neg hqp.symm,
        zero_mul, mul_zero]
    · exact fun h => absurd hp h
  · refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [mul_assoc, ← mul_assoc (star (word F p)), star_word_mul_word F hp hq,
      if_neg fun (e : p = q) => h (eq_of_mem_walks hp (e ▸ hq)), zero_mul, mul_zero]

/-- Elements of the level do not mix two vertices. -/
theorem endProj_mul_mul_endProj {n : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 n) {v w : G.V} (h : v ≠ w) :
    endProj F n v * x * endProj F n w = 0 := by
  simp only [endProj, Finset.sum_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [show word F p * star (word F p) * x * (word F q * star (word F q)) =
      word F p * (star (word F p) * x * word F q * star (word F q)) by simp only [mul_assoc],
    star_word_mul_mul_word F (by rwa [Nat.zero_add]) hp hq, if_neg h, zero_mul, mul_zero]

/-- With one walk the corner of the vertex is one-dimensional. -/
theorem exists_endProj_mul_mul_eq {n : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 n) {v : G.V} {p : List G.V}
    (hp : walks G n v = {p}) : ∃ c : ℂ, endProj F n v * x * endProj F n v = c • endProj F n v := by
  have hm : p ∈ walks G n v := hp ▸ Finset.mem_singleton_self p
  refine ⟨L.tr (x * (word F p * star (word F p))) / L.tr (F.proj v n), ?_⟩
  rw [endProj, hp, Finset.sum_singleton, show word F p * star (word F p) * x *
    (word F p * star (word F p)) =
      word F p * (star (word F p) * x * word F p) * star (word F p) by simp only [mul_assoc],
    star_word_mul_mul_word F (by rwa [Nat.zero_add]) hm hm, if_pos rfl, mul_smul_comm,
    smul_mul_assoc, (word_mem F hm).2]

/-- The trace of the projection of a vertex. -/
theorem tr_endProj (n : ℕ) (v : G.V) :
    L.tr (endProj F n v) = (walks G n v).card * L.tr (F.proj v n) := by
  rw [endProj, map_sum, Finset.sum_congr rfl fun p hp => by
    rw [L.tr_mul_comm, star_word_mul_word F hp hp, if_pos rfl], Finset.sum_const, nsmul_eq_mul]

/-- A vertex that is not new at a level has a projection in the ideal. -/
theorem endProj_mem_basicIdeal {n : ℕ} {v : G.V} (hv : G.depth v ≠ n) :
    endProj F n v ∈ L.basicIdeal n := by
  refine Submodule.sum_mem _ fun p hp => ?_
  obtain ⟨-, -, -, hat, -⟩ := exists_tail_of_mem_walks hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by obtain ⟨h₁, h₂⟩ := hat; omega⟩
  have hm := hat.of_add_two hv
  have hwm := (word_mem F hp).1
  rw [Nat.zero_add] at hwm
  have h : word F p * star (word F p) =
      word F p * F.proj v m * L.e (m + 2 - 1) * star (word F p) := by
    rw [show m + 2 - 1 = 0 + m + 1 by omega, mul_assoc (word F p) (F.proj v m),
      ← F.proj_succ_succ v m hm, (word_mem F hp).2]
  have hpm := F.proj_mem v m hm
  rw [Nat.zero_add] at hpm
  rw [h]
  exact Submodule.subset_span
    ⟨_, mul_mem hwm (L.mem_alg_zero_of_le (by omega) hpm), _, star_mem hwm, rfl⟩

/-- A new vertex of a level is killed by the Jones projection below it. -/
theorem e_mul_mul_proj_eq_zero {m : ℕ} {v : G.V} (hv : G.depth v = m + 2) {z : 𝔄}
    (hz : z ∈ L.alg 0 (m + 2)) : L.e (m + 1) * z * F.proj v (m + 2) = 0 := by
  rw [← mul_one (L.e (m + 1)), ← sum_word_mul_star F m, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨-, -, -, hat, -⟩ := exists_tail_of_mem_walks hp
  have hwm := (word_mem F hp).1
  rw [Nat.zero_add] at hwm
  have hc : L.e (m + 1) * word F p = word F p * L.e (m + 1) := L.e_mul_comm_of_mem le_rfl hwm
  have hne : a ≠ v := fun h => by
    obtain ⟨h₁, -⟩ := hat
    rw [h, hv] at h₁
    omega
  have hva : G.At v (m + 2) := ⟨by omega, by omega⟩
  have h0 := F.ortho a v (m + 2) hne hat.add_two hva (star (word F p) * z)
    (by rw [Nat.zero_add]; exact mul_mem (L.mem_alg_zero_of_le (by omega) (star_mem hwm)) hz)
  rw [F.proj_succ_succ a m hat, Nat.zero_add] at h0
  calc L.e (m + 1) * (word F p * star (word F p)) * z * F.proj v (m + 2)
      = L.e (m + 1) * (word F p * F.proj a m) * star (word F p) * z * F.proj v (m + 2) := by
        rw [(word_mem F hp).2]; simp only [mul_assoc]
    _ = word F p * (F.proj a m * L.e (m + 1) * (star (word F p) * z) * F.proj v (m + 2)) := by
        have hc' : L.e (m + 1) * F.proj a m = F.proj a m * L.e (m + 1) :=
          L.e_mul_comm_of_mem le_rfl (by simpa using F.proj_mem a m hat)
        simp only [← mul_assoc]
        rw [hc, mul_assoc (word F p) (L.e (m + 1)), hc', ← mul_assoc]
    _ = 0 := by rw [h0, mul_zero]

/-- The ideal kills a new vertex. -/
theorem mul_endProj_eq_zero {n : ℕ} {v : G.V} (hv : G.depth v = n) {j : 𝔄}
    (hj : j ∈ L.basicIdeal n) : j * endProj F n v = 0 := by
  induction hj using Submodule.span_induction with
  | mem j hj =>
    obtain ⟨x, -, y, hy, rfl⟩ := hj
    rcases n with _ | _ | m
    · simp [L.e_zero]
    · simp [L.e_zero]
    · rw [endProj, Finset.mul_sum]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hwm := (word_mem F hp).1
      rw [Nat.zero_add] at hwm
      have h0 := e_mul_mul_proj_eq_zero F hv (mul_mem hy hwm)
      rw [mul_assoc (L.e _), mul_assoc y, (word_mem F hp).2] at h0
      rw [show m + 1 + 1 - 1 = m + 1 by omega, mul_assoc x, mul_assoc x, ← mul_assoc (_ * y),
        mul_assoc (L.e _), h0, zero_mul, mul_zero]
  | zero => rw [zero_mul]
  | add a b _ _ ha hb => rw [add_mul, ha, hb, add_zero]
  | smul c a _ ha => rw [smul_mul_assoc, ha, smul_zero]

/-- The sum of the projections of the new vertices. -/
private def newPart (n : ℕ) : 𝔄 :=
  ∑ v with G.depth v = n, endProj F n v

/-- The rotation fixes the new part of an even level. -/
private theorem rotation_newPart (hst : L.IsStandard) {n : ℕ} (hn : Even n) :
    rotation L n (newPart F n) = newPart F n := by
  rcases n with _ | _ | m
  · obtain ⟨c, hc⟩ : ∃ c, newPart F 0 = c • (1 : 𝔄) := by
      have h : newPart F 0 ∈ L.alg 0 0 := sum_mem fun v _ => endProj_mem F 0 v
      rw [L.alg_eq_bot 0 0 le_rfl, StarSubalgebra.mem_bot] at h
      obtain ⟨c, hc⟩ := h
      exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩
    rw [hc, rotation_smul, rotation_eq]
    rw [reflect_eq_of_mul_multiJones_eq (one_mem _) rfl]
    rfl
  · exact absurd hn (by decide)
  · set n := m + 2 with hn'
    set C := newPart F n with hC
    have hCm : C ∈ L.alg 0 n := sum_mem fun v _ => endProj_mem F n v
    have hCs : star C = C := by
      simp only [hC, newPart, star_sum, star_endProj]
    have hCC : C * C = C := by
      simp only [hC, newPart, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single v (fun w _ hw => by
        rw [endProj_mul_endProj, if_neg hw.symm]) (fun h => absurd hv h), endProj_mul_endProj,
        if_pos rfl]
    have h1C : 1 - C ∈ L.basicIdeal n := by
      rw [← sum_word_mul_star F n, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        fun v => G.depth v = n, hC, newPart]
      change (∑ v with G.depth v = n, endProj F n v) + (∑ v with ¬G.depth v = n, endProj F n v) -
        (∑ v with G.depth v = n, endProj F n v) ∈ _
      rw [add_sub_cancel_left]
      exact Submodule.sum_mem _ fun v hv => endProj_mem_basicIdeal F (Finset.mem_filter.1 hv).2
    have hkill : ∀ j ∈ L.basicIdeal n, j * C = 0 := fun j hj => by
      rw [hC, newPart, Finset.mul_sum]
      exact Finset.sum_eq_zero fun v hv => mul_endProj_eq_zero F (Finset.mem_filter.1 hv).2 hj
    have hrot : ∀ j ∈ L.basicIdeal n, rotation L n j ∈ L.basicIdeal n := by
      intro j hj
      induction hj using Submodule.span_induction with
      | mem j hj =>
        obtain ⟨x, hx, y, hy, rfl⟩ := hj
        have he : L.e (n - 1) ∈ L.alg 0 n :=
          L.alg_mono _ _ _ _ (Nat.zero_le _) (by omega) (L.e_mem (n - 1) (by omega))
        have h2 : m % 2 + 1 = 1 := by
          have := Nat.even_iff.1 hn
          omega
        rw [rotation_mul hst (mul_mem hx he) hy, rotation_mul hst hx he, show n - 1 = m + 1 by
          omega, rotation_e_pred, h2]
        exact L.mul_mem_basicIdeal (rotation_mem_of_even hn y) (L.mul_mem_basicIdeal'
          (rotation_mem_of_even hn x) (e_mem_basicIdeal le_rfl (by omega)))
      | zero => rw [rotation_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [rotation_add]; exact add_mem ha hb
      | smul c a _ ha => rw [rotation_smul]; exact Submodule.smul_mem _ c ha
    have hone : rotation L n (1 : 𝔄) = 1 := by
      refine rotation_eq ?_
      rw [reflect_eq_of_mul_multiJones_eq (one_mem _) rfl]
      exact Function.iterate_fixed shift_one _
    have h2 : (1 - rotation L n C) * C = 0 := by
      refine hkill _ ?_
      have := hrot _ h1C
      rwa [show rotation L n (1 - C) = rotationLinear L n (1 - C) from rfl, map_sub,
        show rotationLinear L n 1 = 1 from hone] at this
    rw [sub_mul, one_mul, sub_eq_zero] at h2
    have hRm := rotation_mem_of_even (L := L) hn C
    have h3 := congrArg (rotation L n) h2
    rw [rotation_mul hst hRm hCm, rotation_rotation hst hn hCm, ← h2] at h3
    exact h3

/-- **The rotation fixes the sole vertex of an even depth.** -/
theorem rotation_endProj_of_unique (hst : L.IsStandard) {n : ℕ} (hn : Even n) {v : G.V}
    (hv : ∀ w, G.depth w = n ↔ w = v) : rotation L n (endProj F n v) = endProj F n v := by
  have h : newPart F n = endProj F n v := by
    rw [newPart, show Finset.univ.filter (fun w => G.depth w = n) = {v} by
      ext w; simp [hv w], Finset.sum_singleton]
  rw [← h]
  exact rotation_newPart F hst hn

/-- **The rotation fixes a vertex told apart by its weight, where each new vertex has one
walk.** -/
theorem rotation_endProj_of_weight (hst : L.IsStandard) {n : ℕ} (hn : Even n) {v : G.V}
    (hv : G.depth v = n) (hone : ∀ w, G.depth w = n → (walks G n w).card = 1)
    (hw : ∀ w, G.depth w = n → G.weight w = G.weight v → w = v) :
    rotation L n (endProj F n v) = endProj F n v := by
  set P := endProj F n v with hP
  set R := rotation L n P with hR
  set C := newPart F n with hC
  have hPm : P ∈ L.alg 0 n := endProj_mem F n v
  have hRm : R ∈ L.alg 0 n := rotation_mem_of_even hn P
  have hCm : C ∈ L.alg 0 n := sum_mem fun w _ => endProj_mem F n w
  have hrotC := rotation_newPart F hst hn
  have hPC : C * P = P := by
    rw [hC, newPart, Finset.sum_mul, Finset.sum_eq_single v (fun w _ hwv => by
      rw [hP, endProj_mul_endProj, if_neg hwv]) (fun h => absurd (by simp [hv]) h), hP,
      endProj_mul_endProj, if_pos rfl]
  have hCP : P * C = P := by
    have := congrArg star hPC
    rwa [star_mul, hP, star_endProj, show star C = C by
      simp only [hC, newPart, star_sum, star_endProj]] at this
  have hCR : C * R = R := by
    have := congrArg (rotation L n) hCP
    rwa [rotation_mul hst hPm hCm, hrotC] at this
  have hRC : R * C = R := by
    have := congrArg (rotation L n) hPC
    rwa [rotation_mul hst hCm hPm, hrotC] at this
  -- the rotation of the vertex is a combination of the new vertices
  have hex : ∀ w, G.depth w = n → ∀ x ∈ L.alg 0 n, ∃ c : ℂ,
      endProj F n w * x * endProj F n w = c • endProj F n w := by
    intro w hwd x hx
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (hone w hwd)
    exact exists_endProj_mul_mul_eq F hx hp
  choose! lam hlam using fun w (hwd : G.depth w = n) => hex w hwd R hRm
  have hsum : R = ∑ w with G.depth w = n, lam w • endProj F n w := by
    conv_lhs => rw [← hRC, ← hCR]
    simp only [hC, newPart, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hwd => ?_
    rw [Finset.sum_eq_single w (fun u _ hu => endProj_mul_mul_endProj F hRm hu)
      (fun h => absurd hwd h)]
    exact hlam w (Finset.mem_filter.1 hwd).2
  have hproj : ∀ u, G.depth u = n → R * endProj F n u = lam u • endProj F n u := by
    intro u hu
    rw [hsum, Finset.sum_mul, Finset.sum_eq_single u (fun w _ hw => by
      rw [smul_mul_assoc, endProj_mul_endProj, if_neg hw, smul_zero])
      (fun h => absurd (by simp [hu]) h), smul_mul_assoc, endProj_mul_endProj, if_pos rfl]
  have hne : ∀ u, G.depth u = n → endProj F n u ≠ 0 := fun u hu h0 => by
    have := tr_endProj F n u
    rw [h0, map_zero, hone u hu, Nat.cast_one, one_mul] at this
    exact F.tr_proj_ne_zero ⟨hu.le, by rw [hu, Nat.sub_self]⟩ this.symm
  have hRR : R * R = R := by
    rw [hR, ← rotation_mul hst hPm hPm, hP, endProj_mul_endProj, if_pos rfl]
  -- one coefficient is not zero, and then it is the only one
  obtain ⟨u, hu, hlu⟩ : ∃ u, G.depth u = n ∧ lam u ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : R = 0 := by
      rw [hsum]
      exact Finset.sum_eq_zero fun w hwd => by
        rw [hall w (Finset.mem_filter.1 hwd).2, zero_smul]
    have := congrArg L.tr h0
    rw [tr_rotation hPm, map_zero, hP, tr_endProj, hone v hv, Nat.cast_one, one_mul] at this
    exact F.tr_proj_ne_zero ⟨hv.le, by rw [hv, Nat.sub_self]⟩ this
  obtain ⟨c, hc⟩ : ∃ c : ℂ, R * endProj F n u * R = c • R := by
    obtain ⟨c, hc⟩ := hex v hv (rotation L n (endProj F n u)) (rotation_mem_of_even hn _)
    refine ⟨c, ?_⟩
    have h := congrArg (rotation L n) hc
    rw [rotation_mul hst (mul_mem hPm (rotation_mem_of_even hn _)) hPm, rotation_mul hst hPm
      (rotation_mem_of_even hn _), rotation_rotation hst hn (endProj_mem F n u), rotation_smul,
      ← hR, ← mul_assoc] at h
    exact h
  have hother : ∀ w, G.depth w = n → w ≠ u → lam w = 0 := by
    intro w hwd hwu
    have h1 := congrArg (fun z => z * endProj F n w) hc
    simp only [mul_assoc, smul_mul_assoc, hproj w hwd, mul_smul_comm] at h1
    rw [endProj_mul_endProj, if_neg hwu.symm, mul_zero, smul_zero, smul_smul] at h1
    rcases mul_eq_zero.1 ((smul_eq_zero.1 h1.symm).resolve_right (hne w hwd)) with h | h
    · exfalso
      have h2 := congrArg (fun z => z * endProj F n u) hc
      simp only [mul_assoc, smul_mul_assoc, hproj u hu, mul_smul_comm, endProj_mul_endProj,
        if_true, smul_smul, h, zero_mul, zero_smul] at h2
      exact mul_ne_zero hlu hlu ((smul_eq_zero.1 h2).resolve_right (hne u hu))
    · exact h
  have hRu : R = lam u • endProj F n u := by
    rw [hsum, Finset.sum_eq_single u (fun w hwd hwu => by
      rw [hother w (Finset.mem_filter.1 hwd).2 hwu, zero_smul]) (fun h => absurd (by simp [hu]) h)]
  have hl1 : lam u = 1 := by
    have h := hRR
    rw [hRu, smul_mul_smul_comm, endProj_mul_endProj, if_pos rfl] at h
    have := sub_eq_zero.2 h
    rw [← sub_smul] at this
    have h' := (smul_eq_zero.1 this).resolve_right (hne u hu)
    exact mul_left_cancel₀ hlu (by linear_combination h')
  rw [hRu, hl1, one_smul]
  have ht := congrArg L.tr hRu
  rw [hl1, one_smul, hR, tr_rotation hPm, hP, tr_endProj, tr_endProj, hone v hv, hone u hu,
    F.tr_proj v n ⟨hv.le, by rw [hv, Nat.sub_self]⟩,
    F.tr_proj u n ⟨hu.le, by rw [hu, Nat.sub_self]⟩] at ht
  have hwt : G.weight u = G.weight v := by
    have h' := Complex.ofReal_injective (mul_left_cancel₀ (by norm_num) ht)
    exact ((div_left_inj' (pow_ne_zero n L.modulus_pos.ne')).1 h').symm
  rw [hw u hu hwt, hP]

end FarTopology.Subfactor

end
