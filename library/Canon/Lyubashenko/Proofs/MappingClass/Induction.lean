/-
The products there and back along the handles.
-/
import Canon.Lyubashenko.Proofs.MappingClass.HandleTwists

/-!
# The products there and back

By induction on the number of handles the product there and back along the chain exchanges the two
sides of the last handle, carries the next joining curve to its other side, and with the twists
about the two sides squares to the twist round the block.

## Main results

* `Lyubashenko.MappingClass.HandleData.IsHandleTwists.swap`: the exchange and the square.
* `Lyubashenko.MappingClass.HandleData.IsHandleTwists.thereBack_mul_a`: the other side.
-/

namespace Lyubashenko.MappingClass.HandleData

variable {G : Type*} [Group G] {T : HandleData G} {g : ℕ}

/-- An element commuting with the members of the chain commutes with the product there and back. -/
theorem commute_thereBack_of {x : G} (hd : Commute x (T.d 1)) :
    ∀ {m : ℕ}, (∀ i, 1 ≤ i → i ≤ m → Commute x (T.b i)) →
      (∀ i, 1 ≤ i → i < m → Commute x (T.a i)) → Commute x (T.thereBack m)
  | 0, _, _ => Commute.one_right x
  | 1, hb, _ => ((hb 1 le_rfl le_rfl).mul_right (hd.mul_right hd)).mul_right (hb 1 le_rfl le_rfl)
  | m + 2, hb, ha => by
    have h := commute_thereBack_of (m := m + 1) hd (fun i hi hi' => hb i hi (by omega))
      (fun i hi hi' => ha i hi (by omega))
    exact ((hb (m + 2) (by omega) le_rfl).mul_right (((ha (m + 1) (by omega) (by omega)).mul_right
      h).mul_right (ha (m + 1) (by omega) (by omega)))).mul_right (hb (m + 2) (by omega) le_rfl)

/-- The half twist of the first `k` handles. -/
def blockHalf (T : HandleData G) (k : ℕ) : G := T.thereBack k * (T.e k * T.d k)

namespace IsHandleTwists

variable (h : T.IsHandleTwists g)
include h

/-- The chain of a meridian, a loop and a prefix. -/
theorem chain_prefix {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ g) :
    (T.d k * T.b k * T.e k) ^ 4 = T.z (k - 1) * T.z k := by
  have dd : Commute (T.d k * T.d k) (T.e k) :=
    (h.d_e hk hk' hk hk').mul_left (h.d_e hk hk' hk hk')
  have hz : Commute (T.d k * T.d k) (T.z (k - 1) * T.z k) :=
    ((h.d_z hk hk' (by omega)).mul_right (h.d_z hk hk' hk')).mul_left
      ((h.d_z hk hk' (by omega)).mul_right (h.d_z hk hk' hk'))
  have hL : Commute (T.d k * T.d k) (T.zL k) := (h.d_zL hk hk').mul_left (h.d_zL hk hk')
  have hbz : Commute (T.b k) (T.z (k - 1) * T.z k) :=
    (h.b_z hk hk' (by omega)).mul_right (h.b_z hk hk' hk')
  have hG : T.b k * (T.d k * T.d k) * T.b k * T.e k =
      T.flipPrefix k * (T.b k * (T.d k * T.d k) * T.b k) := by
    refine move (h.e_braid hk hk') (h.flipPrefix_braid hk hk') dd ?_
    rw [flipPrefix, show ((T.e k)⁻¹ * (T.zL k)⁻¹ * (T.d k * T.d k) * (T.z (k - 1) * T.z k))⁻¹ *
        (T.e k)⁻¹ * (T.d k * T.d k) = (T.z (k - 1) * T.z k)⁻¹ *
          ((T.d k * T.d k)⁻¹ * T.zL k * (T.d k * T.d k)) by group,
      mul_assoc _ (T.zL k), ← hL.eq, inv_mul_cancel_left]
    exact hbz.symm.inv_left.mul_left (h.b_zL hk hk' hk hk').symm
  have key : T.e k * T.flipPrefix k =
      (T.zL k)⁻¹ * (T.d k * T.d k) * (T.z (k - 1) * T.z k) := by rw [flipPrefix]; group
  have hgen : ∀ {x}, Commute (T.b k) x → Commute (T.d k * T.d k) x →
      Commute (T.b k * (T.d k * T.d k) * T.b k) x := fun hb hd =>
    (hb.mul_left hd).mul_left hb
  rw [chain_three (h.d_braid hk hk') (h.e_braid hk hk').symm (h.d_e hk hk' hk hk') hG, key,
    h.pow_six hk hk', show T.zL k * (T.d k * T.d k)⁻¹ * ((T.zL k)⁻¹ * (T.d k * T.d k) *
      (T.z (k - 1) * T.z k)) = T.zL k * ((T.d k * T.d k)⁻¹ * (T.zL k)⁻¹) * (T.d k * T.d k) *
        (T.z (k - 1) * T.z k) by group, hL.inv_inv.eq]
  · group
  · rw [key]
    exact ((hgen (h.b_zL hk hk' hk hk') hL).inv_right.mul_right
      ((commute_thereBack (h.d_braid hk hk')).mul_right
        (commute_thereBack (h.d_braid hk hk')))).mul_right (hgen hbz hz)

omit h in
/-- The product there and back of `m` handles commutes with what lies beyond them. -/
theorem commute_thereBack_beyond {m : ℕ} {x : G}
    (hd : Commute (T.d 1) x) (hb : ∀ i, 1 ≤ i → i ≤ m → Commute (T.b i) x)
    (ha : ∀ i, 1 ≤ i → i < m → Commute (T.a i) x) : Commute (T.thereBack m) x :=

  (commute_thereBack_of hd.symm (fun i hi hi' => (hb i hi hi').symm)
    fun i hi hi' => (ha i hi hi').symm).symm

/-- The product there and back commutes with the meridians beyond it. -/
theorem thereBack_d {m j : ℕ} (hm : 1 ≤ m) (hj : m < j) (hjg : j ≤ g) :
    Commute (T.thereBack m) (T.d j) :=
  commute_thereBack_beyond (h.d_d le_rfl (by omega) (by omega) hjg)
    (fun i hi hi' => h.b_d hi (by omega) (by omega) hjg (by omega))
    fun i hi hi' => (h.d_a (by omega) hjg hi (by omega)).symm

/-- The product there and back commutes with the prefixes beyond it. -/
theorem thereBack_e {m j : ℕ} (hm : 1 ≤ m) (hj : m < j) (hjg : j ≤ g) :
    Commute (T.thereBack m) (T.e j) :=
  commute_thereBack_beyond (h.d_e le_rfl (by omega) (by omega) hjg)
    (fun i hi hi' => h.b_e hi (by omega) (by omega) hjg (by omega))
    fun i hi hi' => (h.e_a (by omega) hjg hi (by omega)).symm

/-- The product there and back commutes with the joining curves beyond it. -/
theorem thereBack_a {m j : ℕ} (hm : 1 ≤ m) (hj : m < j) (hjg : j < g) :
    Commute (T.thereBack m) (T.a j) :=
  commute_thereBack_beyond (h.d_a le_rfl (by omega) (by omega) hjg)
    (fun i hi hi' => h.b_a hi (by omega) (by omega) hjg (by omega) (by omega))
    fun i hi hi' => h.a_a hi (by omega) (by omega) hjg

/-- The product there and back commutes with the loops beyond it. -/
theorem thereBack_b {m j : ℕ} (hm : 1 ≤ m) (hj : m < j) (hjg : j ≤ g) :
    Commute (T.thereBack m) (T.b j) :=
  commute_thereBack_beyond (h.b_d (by omega) hjg le_rfl (by omega) (by omega)).symm
    (fun i hi hi' => h.b_b hi (by omega) (by omega) hjg (by omega))
    fun i hi hi' => (h.b_a (by omega) hjg hi (by omega) (by omega) (by omega)).symm

omit h in
/-- The joining curve times its other side. -/
theorem a_mul_skipSide (k : ℕ) : T.a k * T.skipSide k =
    (T.z k)⁻¹ * (T.e k * T.d k * (T.d (k + 1) * T.e (k + 1))) := by
  rw [skipSide]; group

/-- The first product carries the first joining curve to its other side. -/
theorem thereBack_one_mul_a (hg : 1 < g) :
    T.thereBack 1 * T.a 1 = T.skipSide 1 * T.thereBack 1 := by
  refine move (h.a_braid le_rfl hg) (h.skipSide_braid le_rfl hg)
    ((h.d_a le_rfl (by omega) le_rfl hg).mul_left (h.d_a le_rfl (by omega) le_rfl hg)) ?_
  have hz : Commute (T.d 1 * T.d 1) (T.z 1) :=
    (h.d_z le_rfl (by omega) (by omega)).mul_left (h.d_z le_rfl (by omega) (by omega))
  rw [← mul_inv_rev, a_mul_skipSide, h.e_one, show ((T.z 1)⁻¹ * (T.d 1 * T.d 1 * (T.d (1 + 1) *
      T.e (1 + 1))))⁻¹ * (T.d 1 * T.d 1) = (T.d (1 + 1) * T.e (1 + 1))⁻¹ *
        ((T.d 1 * T.d 1)⁻¹ * T.z 1 * (T.d 1 * T.d 1)) by group,
    mul_assoc _ (T.z 1), ← hz.eq, inv_mul_cancel_left]
  exact ((h.b_d le_rfl (by omega) (by omega) (by omega) (by omega)).mul_right
    (h.b_e le_rfl (by omega) (by omega) (by omega) (by omega))).symm.inv_left.mul_left
      (h.b_z le_rfl (by omega) (by omega)).symm

/-- The first half twist. -/
theorem swap_one (hg : 1 ≤ g) : T.thereBack 1 * T.d 1 = T.e 1 * T.thereBack 1 ∧
    T.thereBack 1 * T.e 1 = T.d 1 * T.thereBack 1 ∧
    T.blockHalf 1 * T.blockHalf 1 = T.z 1 ∧ Commute (T.blockHalf 1) (T.b 1) := by
  have hc := (commute_thereBack (h.d_braid le_rfl hg)).eq
  have e6 : T.blockHalf 1 = (T.d 1 * T.b 1) ^ 3 := by
    rw [blockHalf, h.e_one, pair_pow_three (h.d_braid le_rfl hg)]; rfl
  have hb := h.d_braid le_rfl hg
  refine ⟨by rw [h.e_one]; exact hc, by rw [h.e_one]; exact hc, ?_, ?_⟩
  · rw [e6, ← pow_add, ← h.zL_one, ← h.pow_six le_rfl hg]
  · rw [e6]
    generalize T.d 1 = v, T.b 1 = b at hb
    show (v * b) ^ 3 * b = b * (v * b) ^ 3
    calc (v * b) ^ 3 * b = v * b * v * (b * v * b * b) := by simp only [pow_three]; group
      _ = v * b * v * (v * b * v * b) := by rw [← hb]
      _ = v * b * v * (v * (b * v * b)) := by group
      _ = v * b * v * (v * (v * b * v)) := by rw [← hb]
      _ = v * b * v * v * (v * b * v) := by group
      _ = b * v * b * v * (b * v * b) := by rw [hb]
      _ = b * (v * b) ^ 3 := by simp only [pow_three]; group

/-- One handle more: the product there and back through the smaller half twist. -/
theorem thereBack_succ {m : ℕ} (hm : 1 ≤ m) (hm' : m + 1 ≤ g)
    (hd : T.thereBack m * T.d m = T.e m * T.thereBack m)
    (he : T.thereBack m * T.e m = T.d m * T.thereBack m)
    (hsq : T.blockHalf m * T.blockHalf m = T.z m)
    (ha : T.thereBack m * T.a m = T.skipSide m * T.thereBack m) :
    T.thereBack (m + 1) = (T.blockHalf m)⁻¹ *
      (T.b (m + 1) * (T.d (m + 1) * T.e (m + 1)) * T.b (m + 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  show T.b (n + 2) * (T.a (n + 1) * T.thereBack (n + 1) * T.a (n + 1)) * T.b (n + 2) =
    (T.blockHalf (n + 1))⁻¹ * (T.b (n + 2) * (T.d (n + 2) * T.e (n + 2)) * T.b (n + 2))
  have hz := h.b_z (i := n + 2) (j := n + 1) (by omega) hm' (by omega)
  have hbe := h.b_e (i := n + 2) (j := n + 1) (by omega) hm' hm (by omega) (by omega)
  have hbd := h.b_d (i := n + 2) (j := n + 1) (by omega) hm' hm (by omega) (by omega)
  have hde : Commute (T.d (n + 2) * T.e (n + 2)) (T.thereBack (n + 1)) :=
    ((h.thereBack_d hm (by omega) hm').mul_right (h.thereBack_e hm (by omega) hm')).symm
  have hGb : Commute (T.thereBack (n + 1)) (T.b (n + 2)) := h.thereBack_b hm (by omega) hm'
  have hedG : T.e (n + 1) * T.d (n + 1) * T.thereBack (n + 1) =
      T.thereBack (n + 1) * (T.e (n + 1) * T.d (n + 1)) := by
    rw [mul_assoc, ← he, ← mul_assoc, ← hd, mul_assoc,
      (h.d_e hm (by omega) hm (by omega)).eq]
  have hinv : (T.blockHalf (n + 1))⁻¹ = (T.z (n + 1))⁻¹ * T.blockHalf (n + 1) := by
    rw [← hsq]; group
  have hzed : Commute (T.b (n + 2)) ((T.z (n + 1))⁻¹ * (T.e (n + 1) * T.d (n + 1))) :=
    hz.inv_right.mul_right (hbe.mul_right hbd)
  calc T.b (n + 2) * (T.a (n + 1) * T.thereBack (n + 1) * T.a (n + 1)) * T.b (n + 2)
      = T.b (n + 2) * (T.a (n + 1) * T.skipSide (n + 1) * T.thereBack (n + 1)) *
          T.b (n + 2) := by rw [mul_assoc (T.a (n + 1)) _ (T.a (n + 1)), ha]; group
    _ = T.b (n + 2) * ((T.z (n + 1))⁻¹ * (T.e (n + 1) * T.d (n + 1))) *
          (T.d (n + 2) * T.e (n + 2) * T.thereBack (n + 1)) * T.b (n + 2) := by
        rw [a_mul_skipSide]; group
    _ = (T.z (n + 1))⁻¹ * (T.e (n + 1) * T.d (n + 1)) * (T.b (n + 2) * T.thereBack (n + 1)) *
          (T.d (n + 2) * T.e (n + 2)) * T.b (n + 2) := by
        rw [hzed.eq, hde.eq]; group
    _ = (T.z (n + 1))⁻¹ * (T.e (n + 1) * T.d (n + 1) * T.thereBack (n + 1)) *
          (T.b (n + 2) * (T.d (n + 2) * T.e (n + 2)) * T.b (n + 2)) := by
        rw [← hGb.eq]; group
    _ = _ := by rw [hedG, hinv, blockHalf]

/-- The product there and back carries the joining curve to its other side, one handle more. -/
theorem thereBack_succ_mul_a {m : ℕ} (hm : 1 ≤ m) (hm' : m + 1 < g)
    (ha : T.thereBack m * T.a m = T.skipSide m * T.thereBack m) :
    T.thereBack (m + 1) * T.a (m + 1) = T.skipSide (m + 1) * T.thereBack (m + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hbz := fun j (hj : j ≤ g) => h.b_z (i := n + 2) (j := j) (by omega) (by omega) hj
  have hU : Commute (T.a (n + 1) * T.thereBack (n + 1) * T.a (n + 1)) (T.a (n + 2)) :=
    ((h.a_a hm (by omega) (by omega) hm').mul_left (h.thereBack_a hm (by omega) hm')).mul_left
      (h.a_a hm (by omega) (by omega) hm')
  have hP : Commute (T.e (n + 2) * T.d (n + 2))
      (T.z (n + 2) * (T.z (n + 1))⁻¹ * (T.e (n + 1) * T.d (n + 1))) := by
    refine Commute.mul_left ?_ ?_
    · exact ((h.e_z (by omega) (by omega) (by omega)).mul_right
        (h.e_z (by omega) (by omega) (by omega)).inv_right).mul_right
          ((h.e_e (by omega) (by omega) hm (by omega)).mul_right
            (h.d_e hm (by omega) (by omega) (by omega)).symm)
    · exact ((h.d_z (by omega) (by omega) (by omega)).mul_right
        (h.d_z (by omega) (by omega) (by omega)).inv_right).mul_right
          ((h.d_e (by omega) (by omega) hm (by omega)).mul_right
            (h.d_d (by omega) (by omega) hm (by omega)))
  refine move (h.a_braid (by omega) hm') (h.skipSide_braid (by omega) hm') hU ?_
  have e1 : T.a (n + 1) * T.thereBack (n + 1) * T.a (n + 1) = (T.z (n + 1))⁻¹ *
      (T.e (n + 1) * T.d (n + 1)) * (T.d (n + 2) * T.e (n + 2)) * T.thereBack (n + 1) := by
    rw [mul_assoc, ha, ← mul_assoc, a_mul_skipSide]; group
  rw [← mul_inv_rev, a_mul_skipSide, e1, show ((T.z (n + 2))⁻¹ * (T.e (n + 2) * T.d (n + 2) *
      (T.d (n + 2 + 1) * T.e (n + 2 + 1))))⁻¹ * ((T.z (n + 1))⁻¹ * (T.e (n + 1) * T.d (n + 1)) *
      (T.d (n + 2) * T.e (n + 2)) * T.thereBack (n + 1)) =
      (T.d (n + 2 + 1) * T.e (n + 2 + 1))⁻¹ * ((T.e (n + 2) * T.d (n + 2))⁻¹ *
        (T.z (n + 2) * (T.z (n + 1))⁻¹ * (T.e (n + 1) * T.d (n + 1)))) *
          (T.d (n + 2) * T.e (n + 2)) * T.thereBack (n + 1) by group,
    hP.inv_left.eq, ← (h.d_e (i := n + 2) (j := n + 2) (by omega) (by omega) (by omega)
      (by omega)).eq, show ∀ p q r x : G, p * (q * r⁻¹) * r * x = p * q * x from
        fun p q r x => by group]
  refine ((((h.b_d (by omega) (by omega) (by omega) (by omega) (by omega)).mul_right
    (h.b_e (by omega) (by omega) (by omega) (by omega) (by omega))).inv_right.mul_right
    (((hbz (n + 2) (by omega)).mul_right (hbz (n + 1) (by omega)).inv_right).mul_right
      ((h.b_e (by omega) (by omega) hm (by omega) (by omega)).mul_right
        (h.b_d (by omega) (by omega) hm (by omega) (by omega))))).mul_right
          (h.thereBack_b hm (by omega) (by omega)).symm).symm

/-- The half twists exchange the sides, square to the blocks and commute with the last loop. -/
theorem swap_and_side : ∀ {m : ℕ}, 1 ≤ m → m ≤ g →
    (T.thereBack m * T.d m = T.e m * T.thereBack m ∧
      T.thereBack m * T.e m = T.d m * T.thereBack m ∧
      T.blockHalf m * T.blockHalf m = T.z m ∧ Commute (T.blockHalf m) (T.b m)) ∧
      (m < g → T.thereBack m * T.a m = T.skipSide m * T.thereBack m)
  | 0, hm, _ => absurd hm (by omega)
  | 1, _, hg => ⟨h.swap_one hg, h.thereBack_one_mul_a⟩
  | n + 2, _, hg => by
    obtain ⟨⟨hd, he, hsq, -⟩, ha'⟩ := swap_and_side (m := n + 1) (by omega) (by omega)
    have ha := ha' (by omega)
    refine ⟨?_, fun hlt => h.thereBack_succ_mul_a (by omega) hlt ha⟩
    have hG := h.thereBack_succ (by omega) hg hd he hsq ha
    have hb := h.d_braid (k := n + 2) (by omega) hg
    have he' := h.e_braid (k := n + 2) (by omega) hg
    obtain ⟨hKb, hHd, hHe, hK⟩ := three_swap hb he'.symm
      (h.d_e (by omega) hg (by omega) hg)
    have hJ : ∀ {x : G}, Commute (T.thereBack (n + 1)) x → Commute (T.e (n + 1)) x →
        Commute (T.d (n + 1)) x → Commute (T.blockHalf (n + 1)) x := fun hG he hd =>
      hG.mul_left (he.mul_left hd)
    have hJd : Commute (T.blockHalf (n + 1)) (T.d (n + 2)) :=
      hJ (h.thereBack_d (by omega) (by omega) hg)
        (h.d_e (by omega) hg (by omega) (by omega)).symm
        (h.d_d (by omega) (by omega) (by omega) hg)
    have hJe : Commute (T.blockHalf (n + 1)) (T.e (n + 2)) :=
      hJ (h.thereBack_e (by omega) (by omega) hg)
        (h.e_e (by omega) (by omega) (by omega) hg)
        (h.d_e (by omega) (by omega) (by omega) hg)
    have hJb : Commute (T.blockHalf (n + 1)) (T.b (n + 2)) :=
      hJ (h.thereBack_b (by omega) (by omega) hg)
        (h.b_e (by omega) hg (by omega) (by omega) (by omega)).symm
        (h.b_d (by omega) hg (by omega) (by omega) (by omega)).symm
    have hJK := ((hJb.mul_right (hJd.mul_right hJe)).mul_right hJb).mul_right (hJe.mul_right hJd)
    have hhalf : T.blockHalf (n + 2) = (T.blockHalf (n + 1))⁻¹ *
        (T.b (n + 2) * (T.d (n + 2) * T.e (n + 2)) * T.b (n + 2) *
          (T.e (n + 2) * T.d (n + 2))) := by
      rw [blockHalf, hG]; group
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hG, mul_assoc, hHd, ← mul_assoc, hJe.inv_left.eq, mul_assoc]
    · rw [hG, mul_assoc, hHe, ← mul_assoc, hJd.inv_left.eq, mul_assoc]
    · rw [hhalf]
      generalize hKdef : T.b (n + 2) * (T.d (n + 2) * T.e (n + 2)) * T.b (n + 2) *
        (T.e (n + 2) * T.d (n + 2)) = K at hJK hK ⊢
      rw [mul_assoc, ← mul_assoc K, ← hJK.inv_left.eq, mul_assoc, hK,
        h.chain_prefix (by omega) hg, ← mul_assoc, ← mul_inv_rev, hsq,
        show n + 2 - 1 = n + 1 by omega, inv_mul_cancel_left]
    · rw [hhalf]
      exact hJb.inv_left.mul_left hKb

/-- The product there and back exchanges the sides of the last handle. -/
theorem swap {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ g) :
    T.thereBack m * T.d m = T.e m * T.thereBack m ∧
      T.thereBack m * T.e m = T.d m * T.thereBack m ∧
      T.blockHalf m * T.blockHalf m = T.z m ∧ Commute (T.blockHalf m) (T.b m) :=
  (h.swap_and_side hm hm').1

/-- The product there and back carries the joining curve to its other side. -/
theorem thereBack_mul_a {m : ℕ} (hm : 1 ≤ m) (hm' : m < g) :
    T.thereBack m * T.a m = T.skipSide m * T.thereBack m :=
  (h.swap_and_side hm hm'.le).2 hm'

end IsHandleTwists

end Lyubashenko.MappingClass.HandleData
