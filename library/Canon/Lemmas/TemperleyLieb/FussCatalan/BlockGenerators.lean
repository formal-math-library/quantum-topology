/-
The colour matrices of the generators between two blocks of a Fuss–Catalan algebra.
-/
import Canon.Lemmas.TemperleyLieb.FussCatalan.ArcMatrix
import Canon.Lemmas.TemperleyLieb.FussCatalan.ColourTrace

/-!
# The generators between two blocks in the colour matrices

The diagram with `r` nested arcs at the boundary of the blocks `j - 1`, `j` is, in each colour,
either a cup over a cap on these two blocks, when the colour has one of the `r` places next to
the boundary, or the identity.

## Main results

* `TemperleyLiebB.FussCatalan.exists_blockGen_eq_basis`: this description.
* `TemperleyLiebB.FussCatalan.prod_mul_markovTrace_mul_basis`: the Markov property for diagrams.
-/

namespace TemperleyLiebB.FussCatalan

open ColourModel ArcMatrix

universe u

variable {k : ℕ} [NeZero k] {n : ℕ}

/-- The colour `i` has one of the `r` places after the boundary of the blocks `j - 1`, `j`. -/
def IsInvolved (j r : ℕ) (i : Fin k) : Prop :=
  ∃ s, s < r ∧ colour k (j * k + s) = i

open Classical in
/-- The matrix of the generator with `r` nested arcs before the block `j` in the colour `i`. -/
noncomputable def genMat (n j r : ℕ) (i : Fin k) : Matrix (Fin n → Bool) (Fin n → Bool) ℤ :=
  if IsInvolved j r i then arcMat n (j - 1) else 1

/-- A place of colour `i` is among the `2 r` places at the boundary exactly when the colour is
involved and the place is in one of the two blocks. -/
theorem inside_iff {j r : ℕ} (hj : 1 ≤ j) (hr : r ≤ k) {i : Fin k} {t : ℕ}
    (ht : colour k t = i) :
    (j * k - r ≤ t ∧ t < j * k + r) ↔ IsInvolved j r i ∧ (t / k + 1 = j ∨ t / k = j) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hjk : k ≤ j * k := Nat.le_mul_of_pos_left k hj
  have hdl : ∀ s, s < k → (j * k - 1 - s) / k + 1 = j := fun s hs => by
    have e : j * k - 1 - s = (k - 1 - s) + (j - 1) * k := by
      rw [Nat.sub_mul, Nat.one_mul]; omega
    rw [e, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (by omega)]
    omega
  have hdr : ∀ s, s < k → (j * k + s) / k = j := fun s hs => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hs, Nat.zero_add]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_or_ge t (j * k) with h | h
    · obtain ⟨s, hs, rfl⟩ : ∃ s, s < r ∧ t = j * k - 1 - s :=
        ⟨j * k - 1 - t, by omega, by omega⟩
      exact ⟨⟨s, by omega, by rw [← colour_mirror hj (by omega : s < k), ht]⟩,
        Or.inl (hdl s (by omega))⟩
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨⟨s, by omega, ht⟩, Or.inr (hdr s (by omega))⟩
  · rintro ⟨⟨s, hs, hc⟩, h | h⟩
    · have e : t = j * k - 1 - s := colour_injOn_block k (by have := hdl s (by omega); omega)
        (by rw [ht, colour_mirror hj (by omega : s < k), hc])
      omega
    · have e : t = j * k + s := colour_injOn_block k (by rw [h, hdr s (by omega)])
        (by rw [ht, hc])
      omega

/-- The colourings constant on nested arcs on both edges. -/
theorem rel_nestedArcs (r : ℕ) (X Y : ℕ → Bool) :
    Rel (Diagram.nestedArcs r) X Y ↔
      ∀ t < r + r, X (r + r - 1 - t) = X t ∧ Y (r + r - 1 - t) = Y t := by
  have hrev : ∀ (Z : ℕ → Bool) (t : Fin (r + r)), Z (t.rev : Fin (r + r)) = Z (r + r - 1 - t) :=
    fun Z t => by congr 1; rw [Fin.val_rev]; omega
  constructor
  · intro h t ht
    exact ⟨(hrev X ⟨t, ht⟩).symm.trans (h (Sum.inl ⟨t, ht⟩)),
      (hrev Y ⟨t, ht⟩).symm.trans (h (Sum.inr ⟨t, ht⟩))⟩
  · rintro h (t | t)
    exacts [(hrev X t).trans (h t t.2).1, (hrev Y t).trans (h t t.2).2]

/-- The colourings constant on the arcs of a block diagram. -/
theorem rel_tensor_nestedArcs {p r q : ℕ} (X Y : ℕ → Bool) :
    Rel (((Diagram.id p).tensor (Diagram.nestedArcs r)).tensor (Diagram.id q)) X Y ↔
      ((∀ t < p, X t = Y t) ∧ ∀ t < r + r, X (p + (r + r - 1 - t)) = X (p + t) ∧
        Y (p + (r + r - 1 - t)) = Y (p + t)) ∧
      ∀ t < q, X (p + (r + r) + t) = Y (p + (r + r) + t) := by
  rw [rel_tensor, rel_tensor, rel_id, rel_id, rel_nestedArcs]

variable {K : Type u} [CommRing K] (a : Fin k → K)

/-- **The block generators in the colour matrices.** -/
theorem exists_blockGen_eq_basis {j r : ℕ} (hj : 1 ≤ j) (hjn : j < n) (hr : r ≤ k) :
    ∃ D : ColouredDiagram (colour k) (n * k) (n * k),
      blockGen a n j r hj hjn hr = basis K a n D ∧ D.1.flip = D.1 ∧
        ∀ i : Fin k, mat i n n D.1 = genMat n j r i := by
  classical
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hle : j * k + k ≤ n * k := Nat.succ_mul j k ▸ Nat.mul_le_mul_right k hjn
  have hjk : r ≤ j * k := hr.trans (Nat.le_mul_of_pos_left k hj)
  have he : j * k - r + (r + r) + (n * k - (j * k + r)) = n * k := by omega
  let D : ColouredDiagram (colour k) (n * k) (n * k) :=
    ColouredDiagram.cast he he ⟨_, isColoured_blockDiagram hj hr _⟩
  have hrel : ∀ X Y : ℕ → Bool, Rel D.1 X Y ↔
      (∀ t < r + r, X (j * k - r + (r + r - 1 - t)) = X (j * k - r + t) ∧
        Y (j * k - r + (r + r - 1 - t)) = Y (j * k - r + t)) ∧
      ∀ t < n * k, ¬ (j * k - r ≤ t ∧ t < j * k + r) → X t = Y t := fun X Y => by
    rw [rel_cast, rel_tensor_nestedArcs]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h2, fun t ht hout => ?_⟩
      rcases Nat.lt_or_ge t (j * k - r) with h | h
      · exact h1 t h
      · have h4 := h3 (t - (j * k + r)) (by omega)
        rwa [show j * k - r + (r + r) + (t - (j * k + r)) = t by omega] at h4
    · rintro ⟨h2, h3⟩
      exact ⟨⟨fun t ht => h3 t (by omega) (by omega), h2⟩,
        fun t ht => h3 _ (by omega) (by omega)⟩
  refine ⟨D, rfl, Subtype.ext (funext fun w => ?_), fun i => ?_⟩
  · -- both edges carry the same arcs
    have key : ∀ (p q r m : ℕ) (h : p + (r + r) + q = m) (hc : (((Diagram.id p).tensor
        (Diagram.nestedArcs r)).tensor (Diagram.id q)).IsColoured (colour k)),
        (ColouredDiagram.cast h h ⟨_, hc⟩).1.flip = (ColouredDiagram.cast h h ⟨_, hc⟩).1 := by
      intro p q r m h hc
      subst h
      refine Subtype.ext (colMatrix_injective ?_ ?_ ?_)
      · exact (Diagram.flip _).isPairing
      · exact (Diagram.isPairing _)
      · ext U V
        unfold colMatrix wt
        refine if_congr ?_ rfl rfl
        have h1 := rel_flip (((Diagram.id p).tensor (Diagram.nestedArcs r)).tensor (Diagram.id q))
          (colExt U) (colExt V)
        simp only [ColourModel.Rel, colRestr_colExt] at h1
        refine h1.trans ?_
        have h2 := rel_tensor_nestedArcs (p := p) (r := r) (q := q) (colExt V) (colExt U)
        have h3 := rel_tensor_nestedArcs (p := p) (r := r) (q := q) (colExt U) (colExt V)
        simp only [ColourModel.Rel, colRestr_colExt] at h2 h3
        rw [h2]
        refine Iff.trans ?_ h3.symm
        simp only [eq_comm (a := colExt U _) (b := colExt V _), and_comm (a := colExt V _ = _)]
    exact congrFun (congrArg Subtype.val (key _ _ r _ he _)) w
  · ext α β
    show (if Rel D.1 (ext i (colExt β)) (ext i (colExt α)) then (1 : ℤ) else 0) = _
    have hval : ∀ (γ : Fin n → Bool) t (ht : t < n * k), ext i (colExt γ) t =
        if colour k t = i then
          γ ⟨t / k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq ht (Nat.mul_comm n k))⟩
        else false := fun γ t ht => by
      rw [ext, colExt_apply]
    have hmir : ∀ t < r + r, colour k (j * k - r + (r + r - 1 - t)) = colour k (j * k - r + t) := by
      intro t ht
      rcases Nat.lt_or_ge t r with h | h
      · rw [show j * k - r + t = j * k - 1 - (r - 1 - t) by omega,
          colour_mirror hj (by omega : r - 1 - t < k)]
        congr 1; omega
      · rw [show j * k - r + t = j * k + (t - r) by omega,
          ← colour_mirror hj (by omega : t - r < k)]
        congr 1; omega
    have hplace : ∀ u : Fin n, ∃ t, t < n * k ∧ colour k t = i ∧ t / k = (u : ℕ) := fun u => by
      obtain ⟨s, hs, hc⟩ := exists_colour_eq i (u : ℕ)
      refine ⟨_, ?_, hc, ?_⟩
      · have h1 : ((u : ℕ) + 1) * k ≤ n * k := Nat.mul_le_mul_right k u.2
        rw [Nat.succ_mul] at h1
        omega
      · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hs, Nat.zero_add]
    -- the strands of colour `i` outside the two blocks, or everywhere
    have houtside : (∀ t < n * k, ¬ (j * k - r ≤ t ∧ t < j * k + r) →
        ext i (colExt β) t = ext i (colExt α) t) ↔
        ∀ u : Fin n, ¬ (IsInvolved j r i ∧ ((u : ℕ) + 1 = j ∨ (u : ℕ) = j)) → α u = β u := by
      constructor
      · intro h u hu
        obtain ⟨t, ht, hc, hd⟩ := hplace u
        have h1 := h t ht (by rw [inside_iff hj hr hc, hd]; exact hu)
        rw [hval β t ht, hval α t ht, if_pos hc, if_pos hc] at h1
        simpa only [hd, Fin.eta] using h1.symm
      · intro h t ht hout
        rw [hval β t ht, hval α t ht]
        split_ifs with hc
        · exact (h _ (by rw [← inside_iff hj hr hc]; exact hout)).symm
        · rfl
    have harcs : ∀ γ : Fin n → Bool, (∀ t < r + r, ext i (colExt γ) (j * k - r + (r + r - 1 - t)) =
        ext i (colExt γ) (j * k - r + t)) ↔
        (IsInvolved j r i → γ ⟨j - 1, by omega⟩ = γ ⟨j, hjn⟩) := by
      intro γ
      constructor
      · rintro h ⟨s, hs, hc⟩
        have h1 := h (r + s) (by omega)
        rw [hval γ _ (by omega), hval γ _ (by omega)] at h1
        simp only [show j * k - r + (r + r - 1 - (r + s)) = j * k - 1 - s by omega,
          show j * k - r + (r + s) = j * k + s by omega, colour_mirror hj (by omega : s < k), hc,
          if_true] at h1
        have hd : (j * k - 1 - s) / k = j - 1 ∧ (j * k + s) / k = j := by
          have g1 := (inside_iff hj hr (t := j * k - 1 - s) (i := i)
            (by rw [colour_mirror hj (by omega), hc])).1 ⟨by omega, by omega⟩
          have g2 := (inside_iff hj hr hc).1 ⟨by omega, by omega⟩
          have g3 : (j * k - 1 - s) / k < j :=
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm k]; omega)
          have g4 : j ≤ (j * k + s) / k := (Nat.le_div_iff_mul_le hk).2 (by omega)
          omega
        simpa only [hd.1, hd.2] using h1
      · intro h t ht
        rw [hval γ _ (by omega), hval γ _ (by omega), hmir t ht]
        by_cases hc : colour k (j * k - r + t) = i
        · rw [if_pos hc, if_pos hc]
          obtain ⟨hinv, g1⟩ := (inside_iff hj hr hc).1 ⟨by omega, by omega⟩
          have g2 := ((inside_iff hj hr ((hmir t ht).trans hc)).1 ⟨by omega, by omega⟩).2
          have h0 := h hinv
          have hv : ∀ (x : ℕ) (hx : x < n), (x + 1 = j ∨ x = j) → γ ⟨x, hx⟩ = γ ⟨j, hjn⟩ := by
            rintro x hx (g | g)
            · rw [← h0]; exact congrArg γ (Fin.ext (by simp only; omega))
            · exact congrArg γ (Fin.ext g)
          rw [hv _ _ g2, hv _ _ g1]
        · rw [if_neg hc, if_neg hc]
    have hR := hrel (ext i (colExt β)) (ext i (colExt α))
    rw [houtside, forall_congr' fun t => forall_and, forall_and, harcs, harcs] at hR
    unfold genMat
    by_cases hinv : IsInvolved j r i
    · rw [if_pos hinv]
      have harc := arcMat_apply (s := (⟨j - 1, by omega⟩ : Fin n)) (by simp only; omega) α β
      rw [harc]
      have ej : (⟨((⟨j - 1, by omega⟩ : Fin n) : ℕ) + 1, by simp only; omega⟩ : Fin n) = ⟨j, hjn⟩ :=
        Fin.ext (by simp only; omega)
      rw [ej]
      refine if_congr (hR.trans ⟨fun h => ⟨h.1.2 hinv, h.1.1 hinv, fun u h1 h2 => h.2 u ?_⟩,
        fun h => ⟨⟨fun _ => h.2.1, fun _ => h.1⟩, fun u hu => h.2.2 u ?_ ?_⟩⟩) rfl rfl
      · simp only at h1 h2; omega
      · simp only; exact fun g => hu ⟨hinv, Or.inl (by omega)⟩
      · simp only; exact fun g => hu ⟨hinv, Or.inr (by omega)⟩
    · rw [if_neg hinv, Matrix.one_apply]
      exact if_congr (hR.trans ⟨fun h => funext fun u => h.2 u fun g => hinv g.1,
        fun h => ⟨⟨fun g => absurd g hinv, fun g => absurd g hinv⟩, fun u _ => congrFun h u⟩⟩)
        rfl rfl

/-- One more block of strands keeps the matrices of a generator. -/
theorem genMat_succ_apply {j r : ℕ} (hj : 1 ≤ j) (hjn : j < n) (i : Fin k)
    (α β : Fin (n + 1) → Bool) :
    genMat (n + 1) j r i α β = if α (Fin.last n) = β (Fin.last n) then
      genMat n j r i (α ∘ Fin.castSucc) (β ∘ Fin.castSucc) else 0 := by
  classical
  unfold genMat
  split_ifs with hinv hl hl
  · refine if_congr ⟨fun h => ⟨fun t u ht hu => h.1 t.castSucc u.castSucc ht hu,
      fun t h1 h2 => h.2 t.castSucc h1 h2⟩, fun h => ⟨fun t u ht hu => ?_, fun t h1 h2 => ?_⟩⟩
      rfl rfl
    · exact h.1 ⟨t, by omega⟩ ⟨u, by omega⟩ ht hu
    · induction t using Fin.lastCases with
      | last => exact hl
      | cast t => exact h.2 t h1 h2
  · exact if_neg fun h => hl (h.2 _ (by simp only [Fin.val_last]; omega)
      (by simp only [Fin.val_last]; omega))
  · rw [Matrix.one_apply, Matrix.one_apply]
    refine if_congr ⟨fun h => by rw [h], fun h => funext fun t => ?_⟩ rfl rfl
    induction t using Fin.lastCases with
    | last => exact hl
    | cast t => exact congrFun h t
  · exact Matrix.one_apply_ne fun h => hl (by rw [h])

/-- Three basis diagrams multiply to a multiple of a product of two with proportional matrices. -/
theorem basis_mul_basis_mul_basis_congr {x y z p q : ColouredDiagram (colour k) (n * k) (n * k)}
    {e : Fin k → ℕ}
    (h : ∀ i, mat i n n x.1 * mat i n n y.1 * mat i n n z.1 =
      (2 : ℤ) ^ e i • (mat i n n p.1 * mat i n n q.1)) :
    basis K a n x * basis K a n y * basis K a n z =
      (∏ i, a i ^ e i) • (basis K a n p * basis K a n q) := by
  rw [basis_mul_basis p q, smul_smul, ← Finset.prod_mul_distrib]
  simp only [← pow_add]
  refine basis_mul_basis_mul_basis_of_mat fun i => ?_
  rw [h i, mat_comp i q.2 p.2, smul_smul, ← pow_add]
  rfl

open Classical in
/-- **The Markov property for diagrams.** If the matrices of `D` do not touch the block `j`, the
trace of its product with a generator at the boundary before that block, times the loop values of
the colours involved, is its trace. -/
theorem prod_mul_markovTrace_mul_basis {j r : ℕ} (hj : 1 ≤ j) (hjn : j < n)
    {D G : ColouredDiagram (colour k) (n * k) (n * k)}
    (hG : ∀ i : Fin k, mat i n n G.1 = genMat n j r i)
    (hD : ∀ i : Fin k, IsFreeAt ⟨j, hjn⟩ (mat i n n D.1)) :
    (∏ i, a i ^ if IsInvolved j r i then 1 else 0) *
        markovTrace a n (basis K a n D * basis K a n G) = markovTrace a n (basis K a n D) := by
  rw [basis_mul_basis, map_smul, markovTrace_basis_apply, markovTrace_basis_apply, smul_eq_mul,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, ← pow_add]
  refine congrArg _ (Nat.pow_right_injective le_rfl ?_)
  have h1 := congrArg Matrix.trace (mat_comp i G.2 D.2)
  rw [Matrix.trace_smul, trace_mat i (G.2.comp D.2), smul_eq_mul, ← pow_add, hG i] at h1
  have h2 : (2 : ℤ) ^ (if IsInvolved j r i then 1 else 0) *
      (mat i n n D.1 * genMat n j r i).trace = (mat i n n D.1).trace := by
    unfold genMat
    split_ifs with h
    · have e : (⟨((⟨j - 1, by omega⟩ : Fin n) : ℕ) + 1, by simp only; omega⟩ : Fin n) = ⟨j, hjn⟩ :=
        Fin.ext (by simp only; omega)
      rw [pow_one]
      exact two_mul_trace_mul_arcMat (s := (⟨j - 1, by omega⟩ : Fin n)) (by simp only; omega)
        (e.symm ▸ hD i)
    · rw [pow_zero, one_mul, mul_one]
  rw [h1, trace_mat i D.2, ← pow_add] at h2
  exact_mod_cast h2

end TemperleyLiebB.FussCatalan
