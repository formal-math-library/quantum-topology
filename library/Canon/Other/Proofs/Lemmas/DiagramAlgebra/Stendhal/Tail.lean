import Canon.Other.Proofs.Lemmas.Category.GradedProjective.InducedLocal
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Tail
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Juxtapose

/-!
# Corners of equal tails of Stendhal diagrams

`Stendhal.tailUnit P lam ν p n` is the sum of the vertical strands of the triples that end with
`n` copies of `p`, a black strand of one colour or a red strand. Diagrams in its corner are
diagrams that leave the tail apart, up to diagrams that pass through a longer tail. For one red
strand nothing passes through a longer tail.

## Main statements

* `Canon.Stendhal.tailUnit_mul_mem`: the decomposition of the corner.
* `Canon.TensorProductAlgebra.splitsModulo_appendBlack`: a tail of one colour.
* `Canon.TensorProductAlgebra.splitsModulo_appendRed`: a red tail.
-/

noncomputable section

namespace Canon

universe u v

open scoped TensorProduct
open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)

namespace Stendhal

open StendhalAlgebra (e x tau)
open IsCrossingFamily (strandSpan cycleProd)

variable {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (ν : I →₀ ℕ) (p : Option I) (n : ℕ)

/-- The sum of the idempotents of the triples that end with `n` copies of `p`. -/
def tailUnit : StendhalAlgebra P lam ν :=
  ∑ w : Triple ν ℓ with KLR.HasTail w.1 p n, e P lam w

/-- The elements made of generators that leave the tail apart, cut down to the tail. -/
def tailCorner : Submodule k (StendhalAlgebra P lam ν) :=
  (Subalgebra.toSubmodule (Algebra.adjoin k ((dotAlgebra P lam ν : Set (StendhalAlgebra P lam ν)) ∪
    tau P lam ν '' {a | a + 1 ≠ (KLR.size ν + ℓ - n)}))).map
    (LinearMap.mulRight k (tailUnit P lam ν p n))

variable {lam ν p n}

/-- The tail unit keeps the triples with the tail and kills the others. -/
lemma tailUnit_mul_e (w : Triple ν ℓ) :
    tailUnit P lam ν p n * e P lam w = if KLR.HasTail w.1 p n then e P lam w else 0 := by
  rw [tailUnit, Finset.sum_mul, Finset.sum_filter, Finset.sum_eq_single w]
  · split_ifs <;> simp [StendhalAlgebra.e_mul_self]
  · intro t _ h
    split_ifs
    · exact StendhalAlgebra.e_mul_of_ne P lam h
    · rfl
  · simp

/-- The tail unit keeps the triples with the tail and kills the others, from the right. -/
lemma e_mul_tailUnit (w : Triple ν ℓ) :
    e P lam w * tailUnit P lam ν p n = if KLR.HasTail w.1 p n then e P lam w else 0 := by
  rw [tailUnit, Finset.mul_sum, Finset.sum_filter, Finset.sum_eq_single w]
  · split_ifs <;> simp [StendhalAlgebra.e_mul_self]
  · intro t _ h
    split_ifs
    · exact StendhalAlgebra.e_mul_of_ne P lam h.symm
    · rfl
  · simp

/-- The tail unit is idempotent. -/
lemma tailUnit_mul_self :
    tailUnit P lam ν p n * tailUnit P lam ν p n = tailUnit P lam ν p n := by
  conv_lhs => enter [2]; rw [tailUnit]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w hw => by
    rw [tailUnit_mul_e, if_pos (Finset.mem_filter.1 hw).2]

/-- The tail unit has degree zero. -/
lemma tailUnit_mem_degreePiece :
    tailUnit P lam ν p n ∈ StendhalAlgebra.degreePiece P lam ν 0 :=
  sum_mem fun w _ => Submodule.subset_span (HasDegree.e w)


/-- A crossing away from the boundary keeps tails. -/
lemma hasTail_swap {a : ℕ} (ha : a + 1 ≠ (KLR.size ν + ℓ - n)) {w : Triple ν ℓ}
    (h : KLR.HasTail w.1 p n) : KLR.HasTail (w.swap a).1 p n := by
  refine ⟨by simpa using h.1, fun q h1 h2 => ?_⟩
  simp only [Triple.length_eq] at h1 h2
  rcases lt_or_ge (a + 1) (KLR.size ν + ℓ) with hN | hN
  swap
  · show (KLR.swapAt w.1 a)[q]? = _
    rw [KLR.swapAt_of_length_le (l := w.1) (by simpa using hN)]
    exact h.2 q (by simpa using h1) (by simpa using h2)
  obtain ⟨l₁, l₂, s, t, hw, hl⟩ := w.exists_split₂ hN
  have hget : ∀ q', (KLR.size ν + ℓ - n) ≤ q' → q' < KLR.size ν + ℓ → w.1[q']? = some p :=
    fun q' hq hq' => h.2 q' (by simpa using hq) (by simpa using hq')
  show (KLR.swapAt w.1 a)[q]? = _
  by_cases hqa : q = a
  · subst hqa
    rw [hw, hl, KLR.swapAt_append, ← hget (l₁.length + 1) (by omega) (by omega), hw]
    simp
  by_cases hqa' : q = a + 1
  · subst hqa'
    rw [hw, hl, KLR.swapAt_append, ← hget l₁.length (by omega) (by omega), hw]
    simp
  rw [KLR.swapAt_getElem? w.1 hqa hqa']
  exact hget q h1 h2

/-- A crossing that leaves the tail apart commutes with the tail unit. -/
lemma tau_commute_tailUnit {a : ℕ} (ha : a + 1 ≠ (KLR.size ν + ℓ - n)) :
    Commute (tau P lam ν a) (tailUnit P lam ν p n) := by
  rw [Commute, SemiconjBy, tailUnit, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_bij (fun w _ => w.swap a)
    (fun w hw => Finset.mem_filter.2
      ⟨Finset.mem_univ _, hasTail_swap ha (Finset.mem_filter.1 hw).2⟩)
    (fun w _ w' _ h => by simpa using congrArg (fun u : Triple ν ℓ => u.swap a) h)
    (fun w hw => ⟨w.swap a, Finset.mem_filter.2
      ⟨Finset.mem_univ _, hasTail_swap ha (Finset.mem_filter.1 hw).2⟩, Triple.swap_swap w a⟩)
    fun w _ => StendhalAlgebra.tau_mul_e P lam a w

/-- What leaves the tail apart commutes with the tail unit. -/
lemma commute_tailUnit_of_mem {d : StendhalAlgebra P lam ν}
    (hd : d ∈ Algebra.adjoin k ((dotAlgebra P lam ν : Set (StendhalAlgebra P lam ν)) ∪
      tau P lam ν '' {a | a + 1 ≠ (KLR.size ν + ℓ - n)})) :
    Commute d (tailUnit P lam ν p n) := by
  induction hd using Algebra.adjoin_induction with
  | mem d hd =>
    rcases hd with hd | ⟨a, ha, rfl⟩
    · induction hd using Algebra.adjoin_induction with
      | mem d hd =>
        rcases hd with ⟨a, rfl⟩ | ⟨w, rfl⟩
        · simp only [tailUnit, Commute, SemiconjBy, Finset.mul_sum, Finset.sum_mul,
            StendhalAlgebra.x_mul_e]
        · exact (e_mul_tailUnit P w).trans (tailUnit_mul_e P w).symm
      | algebraMap r => exact Algebra.commutes r _
      | add a b _ _ ha hb => exact ha.add_left hb
      | mul a b _ _ ha hb => exact ha.mul_left hb
    · exact tau_commute_tailUnit P ha
  | algebraMap r => exact Algebra.commutes r _
  | add a b _ _ ha hb => exact ha.add_left hb
  | mul a b _ _ ha hb => exact ha.mul_left hb

/-- The first strands keep the colours of the others. -/
lemma e_mul_mul_e_eq_zero {m q : ℕ} (hq : m ≤ q) {b : StendhalAlgebra P lam ν}
    (hb : b ∈ strandSpan (dotAlgebra P lam ν) (tau P lam ν) m) :
    ∀ t u : Triple ν ℓ, t.1[q]? ≠ u.1[q]? → e P lam t * b * e P lam u = 0 := by
  induction hb using Algebra.adjoin_induction with
  | mem b hb =>
    intro t u h
    have hne : t ≠ u := fun e => h (by rw [e])
    rcases hb with hb | ⟨a, ha, rfl⟩
    · have hc : Commute b (e P lam u) := by
        clear h hne t
        induction hb using Algebra.adjoin_induction with
        | mem d hd =>
          rcases hd with ⟨a, rfl⟩ | ⟨w, rfl⟩
          · exact StendhalAlgebra.x_mul_e P lam a u
          · rcases eq_or_ne w u with rfl | hwu
            · exact Commute.refl _
            · exact (StendhalAlgebra.e_mul_of_ne P lam hwu).trans
                (StendhalAlgebra.e_mul_of_ne P lam hwu.symm).symm
        | algebraMap r => exact Algebra.commutes r _
        | add a b _ _ ha hb => exact ha.add_left hb
        | mul a b _ _ ha hb => exact ha.mul_left hb
      rw [mul_assoc, hc.eq, ← mul_assoc, StendhalAlgebra.e_mul_of_ne P lam hne, zero_mul]
    · rw [mul_assoc, StendhalAlgebra.tau_mul_e, ← mul_assoc,
        StendhalAlgebra.e_mul_of_ne P lam, zero_mul]
      rintro rfl
      refine h ?_
      show (KLR.swapAt u.1 a)[q]? = _
      exact KLR.swapAt_getElem? u.1 (by simp at ha; omega) (by simp at ha; omega)
  | algebraMap r =>
    intro t u h
    rw [← Algebra.commutes, mul_assoc,
      StendhalAlgebra.e_mul_of_ne P lam (fun e => h (by rw [e])), mul_zero]
  | add a b _ _ ha hb => intro t u h; rw [mul_add, add_mul, ha t u h, hb t u h, add_zero]
  | mul a b _ _ ha hb =>
    intro t u h
    rw [← mul_one a, ← StendhalAlgebra.sum_e P lam, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_eq_zero fun w _ => ?_
    rcases eq_or_ne t.1[q]? w.1[q]? with hw | hw
    · rw [show e P lam t * (a * e P lam w * b) * e P lam u =
          e P lam t * a * (e P lam w * b * e P lam u) by
        simp only [mul_assoc], hb w u (hw ▸ h), mul_zero]
    · rw [show e P lam t * (a * e P lam w * b) * e P lam u =
          e P lam t * a * e P lam w * (b * e P lam u) by
        simp only [mul_assoc], ha t w hw, zero_mul]

/-- A cycle word moves a block of colours one step to the left. -/
lemma exists_cycleProd_mul_e {m : ℕ} (hm : m < KLR.size ν + ℓ) : ∀ l ≤ m, ∀ s : Triple ν ℓ,
    ∃ s' : Triple ν ℓ, cycleProd (tau P lam ν) m l * e P lam s =
        e P lam s' * cycleProd (tau P lam ν) m l ∧
      (∀ q, q < m - l → s'.1[q]? = s.1[q]?) ∧
      ∀ q, m - l ≤ q → q < m → s'.1[q]? = s.1[q + 1]? := by
  intro l hl
  induction l with
  | zero => exact fun s => ⟨s, by simp [cycleProd], fun q _ => rfl, fun q h1 h2 => by omega⟩
  | succ l ih =>
    intro s
    set a := m - 1 - l with ha
    obtain ⟨s', he, h0, h1⟩ := ih (by omega) (s.swap a)
    obtain ⟨l₁, l₂, c, d, hs, hla⟩ := s.exists_split₂ (a := a) (by omega)
    have hsa : (s.swap a).1[a]? = s.1[a + 1]? := by
      rw [Triple.swap_val_append hs hla, hs, hla]
      simp
    refine ⟨s', ?_, fun q hq => ?_, fun q hq hq' => ?_⟩
    · rw [cycleProd, mul_assoc, StendhalAlgebra.tau_mul_e, ← mul_assoc, he, mul_assoc]
    · rw [h0 q (by omega)]
      exact KLR.swapAt_getElem? s.1 (by omega) (by omega)
    · rcases eq_or_ne q a with rfl | hqa
      · rw [h0 _ (by omega), hsa]
      · rw [h1 q (by omega) hq']
        exact KLR.swapAt_getElem? s.1 (by omega) (by omega)

/-- A cycle word starts with its crossing nearest to the end. -/
lemma exists_cycleProd_eq {T : ℕ → StendhalAlgebra P lam ν} {m l : ℕ} (hl : 1 ≤ l) :
    ∃ y, cycleProd T m l = T (m - 1) * y := by
  induction l, hl using Nat.le_induction with
  | base => exact ⟨1, by simp [cycleProd]⟩
  | succ l _ ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨y * T (m - 1 - l), by rw [cycleProd, hy, mul_assoc]⟩

/-- The corner of a tail is made of what leaves the tail apart, up to what passes through a
longer tail by a crossing at the tail. -/
theorem tailUnit_mul_mem (J : Submodule k (StendhalAlgebra P lam ν))
    (hJ : ∀ (w : Triple ν ℓ) (a : ℕ) (y z : StendhalAlgebra P lam ν),
      KLR.HasTail w.1 p (n + 1) → (KLR.size ν + ℓ - n) ≤ a + 1 → a + 1 < KLR.size ν + ℓ →
        y * (e P lam w * tau P lam ν a) * z ∈ J)
    (hJr : ∀ y ∈ J, ∀ z, y * z ∈ J) (r : StendhalAlgebra P lam ν) :
    tailUnit P lam ν p n * r * tailUnit P lam ν p n ∈ tailCorner P lam ν p n ⊔ J := by
  set U := tailUnit P lam ν p n
  set A := Algebra.adjoin k ((dotAlgebra P lam ν : Set (StendhalAlgebra P lam ν)) ∪
    tau P lam ν '' {a | a + 1 ≠ (KLR.size ν + ℓ - n)})
  have hsub : ∀ m, (∀ a, a + 1 < m → a + 1 ≠ (KLR.size ν + ℓ - n)) →
      strandSpan (dotAlgebra P lam ν) (tau P lam ν) m ≤ A := fun m hm =>
    Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.image_mono fun a ha => hm a ha))
  suffices key : ∀ m, (KLR.size ν + ℓ - n) ≤ m → m ≤ KLR.size ν + ℓ →
      ∀ b ∈ strandSpan (dotAlgebra P lam ν) (tau P lam ν) m,
        U * b * U ∈ tailCorner P lam ν p n ⊔ J from
    key _ (Nat.sub_le _ _) le_rfl r (by
      rw [strandSpan_eq_top fun a ha => ⟨a, ha, rfl⟩]; exact Algebra.mem_top)
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro _ b hb
    have hb' := hsub _ (fun a ha => Nat.ne_of_lt ha) hb
    rw [← (commute_tailUnit_of_mem P hb').eq, mul_assoc, tailUnit_mul_self]
    exact Submodule.mem_sup_left ⟨b, hb', rfl⟩
  | succ m hm ih =>
    intro hm' b hb
    refine IsCrossingFamily.cycleSpan_induction
      (C := fun y => U * y * U ∈ tailCorner P lam ν p n ⊔ J)
      (IsCrossingFamily.span_succ_le (isCrossingFamily P lam ν) m hb) (fun b hb l hl => ?_)
      fun y z hy hz => by rw [mul_add, add_mul]; exact add_mem hy hz
    rcases le_or_gt ((KLR.size ν + ℓ - n) + l) m with hlm | hlm
    · have hz : cycleProd (tau P lam ν) m l ∈ A := by
        clear hl hb
        induction l with
        | zero => exact one_mem _
        | succ l ihl =>
          exact mul_mem (ihl (by omega))
            (Algebra.subset_adjoin (.inr ⟨m - 1 - l, by simp; omega, rfl⟩))
      have hc := commute_tailUnit_of_mem P (p := p) hz
      have hcU : cycleProd (tau P lam ν) m l * U = U * cycleProd (tau P lam ν) m l := hc
      rw [show U * (b * cycleProd (tau P lam ν) m l) * U = U * b * U * cycleProd
          (tau P lam ν) m l by
        simp only [mul_assoc]; rw [hcU]]
      obtain ⟨y, ⟨d, hd, rfl⟩, j, hj, hyj⟩ := Submodule.mem_sup.1 (ih (by omega) b hb)
      rw [← hyj, add_mul]
      refine add_mem (Submodule.mem_sup_left ⟨d * cycleProd (tau P lam ν) m l, A.mul_mem hd hz, ?_⟩)
        (Submodule.mem_sup_right (hJr j hj _))
      simp only [LinearMap.mulRight_apply, mul_assoc]
      exact congrArg _ hc.eq
    rw [mul_assoc, mul_assoc]
    conv => arg 2; arg 2; arg 2; arg 2; unfold U tailUnit
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine sum_mem fun s hs => ?_
    have ht := (Finset.mem_filter.1 hs).2
    have hlen : ∀ u : Triple ν ℓ, u.1.length = KLR.size ν + ℓ := fun u => u.length_eq
    obtain ⟨s', he, -, h1⟩ := exists_cycleProd_mul_e P (m := m) (by omega) l hl s
    rw [he]
    by_cases hs' : KLR.HasTail s'.1 p (n + 1)
    · obtain ⟨z, hz⟩ := exists_cycleProd_eq P (T := tau P lam ν) (m := m) (l := l) (by omega)
      rw [hz, ← mul_assoc (e P lam s'), ← mul_assoc U b, ← mul_assoc, ← mul_assoc]
      rw [mul_assoc (U * b)]
      exact Submodule.mem_sup_right
        (hJ s' (m - 1) (U * b) z hs' (by omega) (by omega))
    · rw [← mul_assoc b, ← mul_assoc]
      conv => arg 2; arg 1; arg 1; unfold U tailUnit
      rw [Finset.sum_mul, Finset.sum_mul]
      refine sum_mem fun t ht' => ?_
      suffices h0 : e P lam t * (b * e P lam s') = 0 by rw [h0, zero_mul]; exact zero_mem _
      have htt := (Finset.mem_filter.1 ht').2
      rw [← mul_assoc]
      by_contra hne
      refine hs' ⟨by rw [hlen]; omega, fun q hq1 hq2 => ?_⟩
      rw [hlen] at hq1 hq2
      rcases lt_or_ge q m with hqm | hqm
      · rw [h1 q (by omega) hqm]
        exact ht.2 _ (by rw [hlen]; omega) (by rw [hlen]; omega)
      · rw [← not_not (a := t.1[q]? = s'.1[q]?).1 fun h =>
          hne (e_mul_mul_e_eq_zero P hqm hb t s' h)]
        exact htt.2 q (by rw [hlen]; omega) (by rw [hlen]; omega)

/-- What leaves the tail apart lies in the image of a map that reaches the generators. -/
lemma exists_eq_of_mem_tailCorner {B : Type*} [Ring B] [Algebra k B]
    (φ : B →ₙₐ[k] StendhalAlgebra P lam ν) (h1 : φ 1 = tailUnit P lam ν p n)
    (he : ∀ w : Triple ν ℓ, KLR.HasTail w.1 p n → ∃ b, φ b = e P lam w)
    (hx : ∀ a, ∃ b, φ b = x P lam ν a * tailUnit P lam ν p n)
    (htau : ∀ a, a + 1 ≠ (KLR.size ν + ℓ - n) → ∃ b, φ b = tau P lam ν a * tailUnit P lam ν p n) :
    ∀ y ∈ tailCorner P lam ν p n, ∃ b, φ b = y := by
  rintro _ ⟨d, hd, rfl⟩
  show ∃ b, φ b = d * tailUnit P lam ν p n
  have hmul : ∀ a b, (∃ c, φ c = a * tailUnit P lam ν p n) →
      (∃ c, φ c = b * tailUnit P lam ν p n) → Commute b (tailUnit P lam ν p n) →
      ∃ c, φ c = a * b * tailUnit P lam ν p n := by
    rintro a b ⟨c, hc⟩ ⟨c', hc'⟩ hb
    refine ⟨c * c', ?_⟩
    rw [map_mul, hc, hc', mul_assoc, mul_assoc, ← mul_assoc (tailUnit P lam ν p n), ← hb.eq,
      mul_assoc b, tailUnit_mul_self]
  have halg : ∀ r : k, ∃ c, φ c = algebraMap k _ r * tailUnit P lam ν p n := fun r =>
    ⟨r • 1, by rw [map_smul, h1, Algebra.smul_def]⟩
  induction hd using Algebra.adjoin_induction with
  | mem d hd =>
    rcases hd with hd | ⟨a, ha, rfl⟩
    · induction hd using Algebra.adjoin_induction with
      | mem d hd =>
        rcases hd with ⟨a, rfl⟩ | ⟨w, rfl⟩
        · exact hx a
        · rw [e_mul_tailUnit]
          split_ifs with hw
          · exact he w hw
          · exact ⟨0, map_zero φ⟩
      | algebraMap r => exact halg r
      | add a b _ _ ha hb =>
        obtain ⟨c, hc⟩ := ha
        obtain ⟨c', hc'⟩ := hb
        exact ⟨c + c', by rw [map_add, hc, hc', add_mul]⟩
      | mul a b _ hbm ha hb =>
        exact hmul a b ha hb (commute_tailUnit_of_mem P (Algebra.subset_adjoin (.inl hbm)))
    · exact htau a ha
  | algebraMap r => exact halg r
  | add a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨c', hc'⟩ := hb
    exact ⟨c + c', by rw [map_add, hc, hc', add_mul]⟩
  | mul a b _ hbm ha hb => exact hmul a b ha hb (commute_tailUnit_of_mem P hbm)

/-- A list followed by equal letters has a tail of them. -/
lemma hasTail_append_replicate {α : Type*} (l : List α) (i : α) (n : ℕ) :
    KLR.HasTail (l ++ List.replicate n i) i n := by
  refine ⟨by simp, fun q h1 h2 => ?_⟩
  simp only [List.length_append, List.length_replicate, Nat.add_sub_cancel] at h1 h2
  rw [List.getElem?_append_right h1, List.getElem?_replicate, if_pos (by omega)]

/-- A list with a tail is a list followed by equal letters. -/
lemma eq_take_append_replicate {α : Type*} {l : List α} {i : α} {n : ℕ}
    (h : KLR.HasTail l i n) : l = l.take (l.length - n) ++ List.replicate n i := by
  conv_lhs => rw [← List.take_append_drop (l.length - n) l]
  congr 1
  refine List.ext_getElem? fun q => ?_
  have := h.1
  rw [List.getElem?_drop, List.getElem?_replicate]
  split_ifs with hq
  · exact h.2 _ (by omega) (by omega)
  · exact List.getElem?_eq_none (by omega)

namespace Placement

variable {L : ℕ} {Λ : Fin L → I → ℕ} {N : I →₀ ℕ} (π : Placement lam Λ ν N) (c₀ : π.Context)

/-- A placement with one context, empty on the left, reaches exactly the triples with its tail. -/
lemma exists_place_of_hasTail (hpre : π.pre c₀ = []) (hpost : π.post c₀ = List.replicate n p)
    (hN : (Finsupp.toMultiset N).map some + Multiset.replicate L none =
      (Finsupp.toMultiset ν).map some + Multiset.replicate ℓ none + Multiset.replicate n p)
    {u : Triple N L} (h : KLR.HasTail u.1 p n) : ∃ w, π.place c₀ w = u := by
  have hu := eq_take_append_replicate h
  refine ⟨⟨u.1.take (u.1.length - n), ?_⟩, Triple.ext ?_⟩
  · have h1 := u.2
    rw [hu, hN, ← Multiset.coe_add, Multiset.coe_replicate] at h1
    exact add_right_cancel h1
  · rw [π.val_place, hpre, hpost, List.nil_append]
    exact hu.symm

/-- The image of one under a placement with one context, empty on the left, is a tail unit. -/
lemma unit_eq_tailUnit (huniq : ∀ c, c = c₀) (hpre : π.pre c₀ = [])
    (hpost : π.post c₀ = List.replicate n p)
    (hN : (Finsupp.toMultiset N).map some + Multiset.replicate L none =
      (Finsupp.toMultiset ν).map some + Multiset.replicate ℓ none + Multiset.replicate n p) :
    π.unit P = tailUnit P Λ N p n := by
  rw [unit, insertUnit, Finset.sum_eq_single_of_mem c₀ (Finset.mem_univ _) fun c _ h => absurd
      (huniq c) h]
  refine Finset.sum_bij (fun w _ => π.place c₀ w) (fun w _ => Finset.mem_filter.2
    ⟨Finset.mem_univ _, ?_⟩) (fun w _ w' _ h => (π.place_inj h).2) (fun u hu => ?_)
    fun w _ => rfl
  · rw [π.val_place, hpre, hpost, List.nil_append]
    exact hasTail_append_replicate _ _ _
  · obtain ⟨w, hw⟩ := π.exists_place_of_hasTail c₀ hpre hpost hN (Finset.mem_filter.1 hu).2
    exact ⟨w, Finset.mem_univ _, hw⟩

end Placement

end Stendhal

namespace StendhalAlgebra

variable {ℓ : ℕ} (lam : Fin 0 → I → ℕ) {ν : I →₀ ℕ}

/-- Every diagram without red strands is a KLR diagram. -/
lemma ofKLR_surjective : Function.Surjective (ofKLR P ν lam) := fun r => by
  induction r using StendhalAlgebra.induction with
  | algebraMap c => exact ⟨algebraMap k _ c, AlgHom.commutes _ c⟩
  | e w =>
    obtain ⟨s, rfl⟩ := Stendhal.Triple.ofSeq_bijective.2 w
    exact ⟨KLR.e P s, ofKLR_e P lam s⟩
  | x a => exact ⟨KLR.x P ν a, ofKLR_x P lam a⟩
  | tau a => exact ⟨KLR.tau P ν a, ofKLR_tau P lam a⟩
  | add a b ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a + b, map_add _ a b⟩
  | mul a b ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a * b, map_mul _ a b⟩

end StendhalAlgebra

namespace TensorProductAlgebra

open Stendhal GradedProjective

variable {ℓ : ℕ}

section black

variable (lam : Fin ℓ → I → ℕ) (μ : I →₀ ℕ) (i : I) (n : ℕ)

/-- The tail of `n` strands of colour `i`, in `T^lam`. -/
def blackTail (ν : I →₀ ℕ) : TensorProductAlgebra P lam ν :=
  ofStendhal P lam ν (Stendhal.tailUnit P lam ν (some i) n)

/-- There is only one triple of `n` black strands of one colour. -/
lemma left_context_eq (c : Triple (Finsupp.single i n) 0) :
    c = Triple.ofSeq (KLR.Seq.const i n) := by
  obtain ⟨s, rfl⟩ := Triple.ofSeq_bijective.2 c
  rw [KLR.Seq.eq_const s]

/-- The unit of placing on the left of such strands is the tail unit. -/
lemma left_unit_eq_tailUnit :
    (Placement.left μ (Finsupp.single i n) (ℓ := ℓ) (m := 0) lam).unit P =
      Stendhal.tailUnit P lam (μ + Finsupp.single i n) (some i) n := by
  refine Placement.unit_eq_tailUnit (L := ℓ) (Λ := lam) P
    (Placement.left μ (Finsupp.single i n) (ℓ := ℓ) (m := 0) lam)
    (Triple.ofSeq (KLR.Seq.const i n)) (left_context_eq i n) rfl
    (show (Triple.ofSeq (KLR.Seq.const i n)).1 = _ by simp) ?_
  simp [Multiset.nsmul_singleton, add_right_comm]

/-- Appending strands of one colour sends `1` to the black tail. -/
lemma appendBlack_one :
    appendBlack P lam μ (Finsupp.single i n) 1 = blackTail P lam i n (μ + Finsupp.single i n) := by
  have h : appendBlack P lam μ (Finsupp.single i n) 1 =
      juxtapose P (ℓ := ℓ) (m := 0) lam μ (Finsupp.single i n)
        (ofStendhal P _ μ 1 ⊗ₜ 1) := by
    show juxtapose P (ℓ := ℓ) (m := 0) lam μ (Finsupp.single i n)
      (Algebra.TensorProduct.map (AlgHom.id k _)
        (StendhalAlgebra.ofKLR P (Finsupp.single i n) fun b => lam (Fin.natAdd ℓ b)) 1) = _
    refine congrArg _ ?_
    rw [map_one (ofStendhal P (fun a => lam (Fin.castAdd 0 a)) μ)]
    exact map_one _
  rw [h]
  refine (juxtapose_ofStendhal P (ℓ := ℓ) (m := 0) lam μ (Finsupp.single i n) 1 1).trans
    (congrArg (ofStendhal P lam _) ?_)
  rw [StendhalAlgebra.juxtapose_tmul, Placement.hom_one, Placement.hom_one,
    ← Placement.unit_left_eq_unit_right, Placement.unit_mul_unit]
  exact left_unit_eq_tailUnit P lam μ i n

/-- What leaves the tail apart comes from juxtaposing diagrams. -/
lemma exists_juxtapose_eq {y : StendhalAlgebra P lam (μ + Finsupp.single i n)}
    (hy : y ∈ Stendhal.tailCorner P lam (μ + Finsupp.single i n) (some i) n) :
    ∃ z, StendhalAlgebra.juxtapose P (ℓ := ℓ) (m := 0) lam μ (Finsupp.single i n) z = y := by
  set π := Placement.left μ (Finsupp.single i n) (ℓ := ℓ) (m := 0) lam
  set ρ := Placement.right μ (Finsupp.single i n) (ℓ := ℓ) (m := 0) lam
  have hu := left_unit_eq_tailUnit P lam μ i n
  have hu' : π.unit P = ρ.unit P := Placement.unit_left_eq_unit_right _ _ _ P
  have hρ : ρ.unit P = Stendhal.tailUnit P lam (μ + Finsupp.single i n) (some i) n :=
    hu'.symm.trans hu
  refine Stendhal.exists_eq_of_mem_tailCorner P
    (StendhalAlgebra.juxtapose P (ℓ := ℓ) (m := 0) lam μ (Finsupp.single i n))
    ?_ (fun u ht => ?_) (fun a => ?_) (fun a ha => ?_) y hy
  · rw [Algebra.TensorProduct.one_def, StendhalAlgebra.juxtapose_tmul, Placement.hom_one,
      Placement.hom_one, ← Placement.unit_left_eq_unit_right, Placement.unit_mul_unit]
    exact hu
  · obtain ⟨w, rfl⟩ := Placement.exists_place_of_hasTail (L := ℓ) (Λ := lam) π
      (Triple.ofSeq (KLR.Seq.const i n)) rfl
      (show (Triple.ofSeq (KLR.Seq.const i n)).1 = List.replicate n (some i) by simp)
      (by simp [Multiset.nsmul_singleton, add_right_comm]) ht
    exact ⟨StendhalAlgebra.e P _ w ⊗ₜ StendhalAlgebra.e P _ (Triple.ofSeq (KLR.Seq.const i n)),
      StendhalAlgebra.juxtapose_e P (ℓ := ℓ) (m := 0) lam μ _ w _⟩
  · rcases lt_or_ge a (KLR.size μ + ℓ) with h | h
    · refine ⟨StendhalAlgebra.x P _ μ a ⊗ₜ 1, ?_⟩
      rw [StendhalAlgebra.juxtapose_tmul, π.hom_x P h, ρ.hom_one, ← hu', mul_assoc,
        π.unit_mul_unit, ← hu]
      exact congrArg (fun a => StendhalAlgebra.x P lam _ a * _) (Nat.zero_add a)
    rcases lt_or_ge a (KLR.size μ + ℓ + n) with h' | h'
    · refine ⟨1 ⊗ₜ StendhalAlgebra.x P _ _ (a - (KLR.size μ + ℓ)), ?_⟩
      rw [StendhalAlgebra.juxtapose_tmul, π.hom_one, ρ.hom_x P (by simp; omega),
        show ρ.offset + (a - (KLR.size μ + ℓ)) = a from Nat.add_sub_cancel' h, hρ]
      rw [show π.unit P = _ from hu, ← mul_assoc, ← (Stendhal.commute_tailUnit_of_mem P
        (Algebra.subset_adjoin (.inl (Stendhal.x_mem_dotAlgebra a)))).eq, mul_assoc,
        Stendhal.tailUnit_mul_self]
    · exact ⟨0, by rw [map_zero, StendhalAlgebra.x_out P lam (by simp; omega), zero_mul]⟩
  · rw [KLR.size_add, KLR.size_single] at ha
    rcases lt_or_ge (a + 1) (KLR.size μ + ℓ) with h | h
    · refine ⟨StendhalAlgebra.tau P _ μ a ⊗ₜ 1, ?_⟩
      rw [StendhalAlgebra.juxtapose_tmul, π.hom_tau P h, ρ.hom_one, ← hu', mul_assoc,
        π.unit_mul_unit, ← hu]
      exact congrArg (fun a => StendhalAlgebra.tau P lam _ a * _) (Nat.zero_add a)
    rcases lt_or_ge (a + 1) (KLR.size μ + ℓ + n) with h' | h'
    · refine ⟨1 ⊗ₜ StendhalAlgebra.tau P _ _ (a - (KLR.size μ + ℓ)), ?_⟩
      rw [StendhalAlgebra.juxtapose_tmul, π.hom_one, ρ.hom_tau P (by simp; omega),
        show ρ.offset + (a - (KLR.size μ + ℓ)) = a from Nat.add_sub_cancel'
            (show KLR.size μ + ℓ ≤ a by omega), hρ]
      rw [show π.unit P = _ from hu, ← mul_assoc, ← (Stendhal.tau_commute_tailUnit P
        (by simp; omega)).eq, mul_assoc, Stendhal.tailUnit_mul_self]
    · exact ⟨0, by rw [map_zero, StendhalAlgebra.tau_out P lam (by simp; omega), zero_mul]⟩

/-- The corner of the tails of `n` strands of colour `i` is made of juxtapositions, up to longer
tails. -/
lemma tailUnit_mul_mem_sup (y : TensorProductAlgebra P lam (μ + Finsupp.single i n)) :
    blackTail P lam i n _ * y * blackTail P lam i n _ ∈
      LinearMap.range (appendBlack P lam μ (Finsupp.single i n) :
        TensorProductAlgebra P lam μ ⊗[k] KLR.KLRAlgebra P (Finsupp.single i n) →ₗ[k]
          TensorProductAlgebra P lam (μ + Finsupp.single i n)) ⊔
      factorIdeal k (blackTail P lam i (n + 1) (μ + Finsupp.single i n)) := by
  obtain ⟨y, rfl⟩ := ofStendhal_surjective P lam y
  set J : Submodule k (StendhalAlgebra P lam (μ + Finsupp.single i n)) :=
    factorIdeal k (Stendhal.tailUnit P lam (μ + Finsupp.single i n) (some i) (n + 1))
  have h := Stendhal.tailUnit_mul_mem P (p := some i) (n := n) J (fun w a y z hw _ _ => by
      rw [show StendhalAlgebra.e P lam w = Stendhal.tailUnit P lam _ (some i) (n + 1) *
        StendhalAlgebra.e P lam w by rw [Stendhal.tailUnit_mul_e, if_pos hw]]
      have := mul_mem_factorIdeal (k := k) (Stendhal.tailUnit P lam (μ + Finsupp.single i n)
        (some i) (n + 1)) y (StendhalAlgebra.e P lam w * StendhalAlgebra.tau P lam _ a * z)
      simpa only [mul_assoc] using this)
    (fun a ha z => by simpa using mul_mul_mem_factorIdeal ha 1 z) y
  obtain ⟨d, hd, j, hj, he⟩ := Submodule.mem_sup.1 h
  simp only [blackTail]
  rw [← map_mul, ← map_mul, ← he, map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · obtain ⟨z, rfl⟩ := exists_juxtapose_eq P lam μ i n hd
    clear hd he h hj
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | tmul a b =>
      obtain ⟨b, rfl⟩ := StendhalAlgebra.ofKLR_surjective P _ b
      exact ⟨ofStendhal P _ μ a ⊗ₜ b,
        juxtapose_ofStendhal P (ℓ := ℓ) (m := 0) lam μ (Finsupp.single i n) a _⟩
  · clear he h hd
    induction hj using Submodule.span_induction with
    | mem j hj =>
      obtain ⟨a, b, rfl⟩ := hj
      rw [map_mul, map_mul]
      exact mul_mem_factorIdeal _ _ _
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- The homogeneous parts span. -/
lemma iSup_degreePiece (ν : I →₀ ℕ) : ⨆ d, degreePiece P lam ν d = ⊤ :=
  (Stendhal.isInternal_quotient_degreePiece P lam ν).submodule_iSup_eq_top

/-- The black tail has degree zero. -/
lemma blackTail_mem_degreePiece (ν : I →₀ ℕ) : blackTail P lam i n ν ∈ degreePiece P lam ν 0 :=
  ⟨_, Stendhal.tailUnit_mem_degreePiece P, rfl⟩

/-- Tails of one colour: the corner is `T(μ) ⊗ R(n i)` up to longer tails. -/
lemma splitsModulo_appendBlack :
    SplitsModulo (appendBlack P lam μ (Finsupp.single i n))
      (tensorPiece (degreePiece P lam μ) (KLR.degreePiece P (Finsupp.single i n)))
      (degreePiece P lam (μ + Finsupp.single i n))
      (blackTail P lam i (n + 1) (μ + Finsupp.single i n)) where
  mem y := by
    rw [appendBlack_one]
    exact tailUnit_mul_mem_sup P lam μ i n y
  indep := (Stendhal.isInternal_quotient_degreePiece P lam _).submodule_iSupIndep
  iSup_eq_top := iSup_degreePiece P lam _
  iSup_eq_top' := iSup_tensorPiece (iSup_degreePiece P lam μ) (KLR.iSup_degreePiece P)
  mem_zero := blackTail_mem_degreePiece P lam i (n + 1) _

end black

section red

variable (lam : Fin (ℓ + 1) → I → ℕ) (ν : I →₀ ℕ)

/-- The tail of one red strand, in `T^lam`. -/
def redTail : TensorProductAlgebra P lam ν :=
  ofStendhal P lam ν (Stendhal.tailUnit P lam ν none 1)

/-- The red tail has degree zero. -/
lemma redTail_mem_degreePiece : redTail P lam ν ∈ degreePiece P lam ν 0 :=
  ⟨_, Stendhal.tailUnit_mem_degreePiece P, rfl⟩

/-- The red tail is idempotent. -/
lemma redTail_mul_self : redTail P lam ν * redTail P lam ν = redTail P lam ν := by
  simp only [redTail]
  rw [← map_mul, Stendhal.tailUnit_mul_self]

/-- The unit of appending a red strand is the tail unit. -/
lemma lastRed_unit_eq_tailUnit :
    (Placement.lastRed ν lam).unit P = Stendhal.tailUnit P lam ν none 1 :=
  Placement.unit_eq_tailUnit (L := ℓ + 1) (Λ := lam) P (Placement.lastRed ν lam)
    (PUnit.unit : (Placement.lastRed ν lam).Context) (fun _ => rfl) rfl rfl
    (by rw [Multiset.replicate_add, add_assoc])

/-- Appending a red strand sends `1` to the red tail. -/
lemma appendRed_one : appendRed P ν lam 1 = redTail P lam ν := by
  rw [← map_one (ofStendhal P (Fin.init lam) ν)]
  refine (Placement.quotientHom_ofStendhal P (Placement.lastRed ν lam) 1).trans ?_
  rw [Placement.hom_one, lastRed_unit_eq_tailUnit]
  rfl

/-- A red tail: the corner is the image of `T^{init lam}`. -/
lemma redTail_mul_mem_range (y : TensorProductAlgebra P lam ν) :
    ∃ b, appendRed P ν lam b = redTail P lam ν * y * redTail P lam ν := by
  obtain ⟨y, rfl⟩ := ofStendhal_surjective P lam y
  set π := Placement.lastRed ν lam
  have hu : π.unit P = Stendhal.tailUnit P lam ν none 1 := lastRed_unit_eq_tailUnit P lam ν
  have h := Stendhal.tailUnit_mul_mem P (p := (none : Option I)) (n := 1) ⊥
      (fun w a y z hw h1 h2 => by
      rw [Submodule.mem_bot]
      obtain ⟨l₁, l₂, s, t, hs, hl⟩ := w.exists_split₂ h2
      have hget : ∀ q, a ≤ q → q ≤ a + 1 → w.1[q]? = some none := fun q hq hq' =>
        hw.2 q (by simp only [Triple.length_eq]; omega) (by simp only [Triple.length_eq]; omega)
      obtain rfl : s = none := by simpa [hs, hl] using hget a le_rfl (by omega)
      obtain rfl : t = none := by simpa [hs, hl] using hget (a + 1) (by omega) le_rfl
      have he : StendhalAlgebra.e P lam w * StendhalAlgebra.tau P lam ν a = 0 := by
        have h := StendhalAlgebra.tau_mul_e P lam a (w.swap a)
        rw [Triple.swap_swap] at h
        rw [← h, StendhalAlgebra.tau_red P lam (Triple.swap_val_append hs hl) hl]
      rw [he, mul_zero, zero_mul])
    (fun a ha z => by rw [(Submodule.mem_bot k).1 ha, zero_mul]; exact zero_mem _) y
  rw [sup_bot_eq] at h
  obtain ⟨b, hb⟩ := Stendhal.exists_eq_of_mem_tailCorner P (π.hom P)
    (by rw [Placement.hom_one, hu]) (fun u ht => by
      obtain ⟨w, rfl⟩ := Placement.exists_place_of_hasTail (L := ℓ + 1) (Λ := lam) π
        (PUnit.unit : π.Context) rfl rfl (by rw [Multiset.replicate_add, add_assoc]) ht
      exact ⟨StendhalAlgebra.e P _ w, by
        rw [Placement.hom_e]
        exact Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun _ _ h => absurd rfl h⟩)
    (fun a => by
      rcases lt_trichotomy a (KLR.size ν + ℓ) with h | h | h
      · refine ⟨StendhalAlgebra.x P _ ν a, ?_⟩
        rw [π.hom_x P h, hu]
        exact congrArg (fun a => StendhalAlgebra.x P lam _ a * _) (Nat.zero_add a)
      · refine ⟨0, ?_⟩
        rw [map_zero, Stendhal.tailUnit, Finset.mul_sum]
        refine (Finset.sum_eq_zero fun w hw => ?_).symm
        have ht := Stendhal.eq_take_append_replicate (Finset.mem_filter.1 hw).2
        rw [Triple.length_eq] at ht
        exact StendhalAlgebra.x_red P lam (l₂ := []) ht (by simp; omega)
      · exact ⟨0, by rw [map_zero, StendhalAlgebra.x_out P lam (by omega), zero_mul]⟩)
    (fun a ha => by
      rcases lt_trichotomy (a + 1) (KLR.size ν + ℓ) with h | h | h
      · refine ⟨StendhalAlgebra.tau P _ ν a, ?_⟩
        rw [π.hom_tau P h, hu]
        exact congrArg (fun a => StendhalAlgebra.tau P lam _ a * _) (Nat.zero_add a)
      · omega
      · exact ⟨0, by rw [map_zero, StendhalAlgebra.tau_out P lam (by omega), zero_mul]⟩)
    _ h
  refine ⟨ofStendhal P (Fin.init lam) ν b,
    (Placement.quotientHom_ofStendhal P π b).trans ?_⟩
  simp only [redTail]
  rw [← map_mul, ← map_mul, hb]

/-- A red tail: the corner is `T^{init lam}`, and no ideal is left. -/
lemma splitsModulo_appendRed :
    SplitsModulo (appendRed P ν lam) (degreePiece P (Fin.init lam) ν) (degreePiece P lam ν) 0 where
  mem y := by
    rw [appendRed_one]
    exact Submodule.mem_sup_left (redTail_mul_mem_range P lam ν y)
  indep := (Stendhal.isInternal_quotient_degreePiece P lam _).submodule_iSupIndep
  iSup_eq_top := (Stendhal.isInternal_quotient_degreePiece P lam _).submodule_iSup_eq_top
  iSup_eq_top' := (Stendhal.isInternal_quotient_degreePiece P _ _).submodule_iSup_eq_top
  mem_zero := zero_mem _

end red

end TensorProductAlgebra

end Canon

end
