import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Euler
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Cycles on a sphere of triangles

On a connected closed surface of triangles of Euler characteristic two every integral cycle of
edges is the boundary of an integral chain of triangles: it is one over the rationals by a count of
dimensions, and no prime is needed as a denominator since over each field a chain without
boundary that vanishes on one triangle vanishes.
-/

namespace Canon.TriangleSurface

open Finset Matrix

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)}

namespace LinkCycle

variable (f : α → ℤ)

/-- The sign of the order of three numbered points. -/
private def orderSign (a b c : α) : ℤ :=
  (f b - f a).sign * (f c - f b).sign * (f c - f a).sign

omit [DecidableEq α] in
private theorem orderSign_swap (a b c : α) : orderSign f b a c = -orderSign f a b c := by
  rw [orderSign, orderSign, show f a - f b = -(f b - f a) by ring, Int.sign_neg]
  ring

omit [DecidableEq α] in
private theorem orderSign_swap_last (a b c : α) : orderSign f a c b = -orderSign f a b c := by
  rw [orderSign, orderSign, show f b - f c = -(f c - f b) by ring, Int.sign_neg]
  ring

/-- The coefficient of an oriented pair in the boundary of a triangle. -/
private def incidence (T : Finset (Finset α)) (t : Finset α) (a b : α) : ℤ :=
  ∑ c ∈ vertices T, if ({a, b, c} : Finset α) = t then orderSign f a b c else 0

private theorem incidence_swap (t : Finset α) (a b : α) :
    incidence f T t b a = -incidence f T t a b := by
  rw [incidence, incidence, ← sum_neg_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [Finset.insert_comm b a]
  split_ifs
  · exact orderSign_swap f a b c
  · rw [neg_zero]

private theorem mem_edges_of_incidence {t : Finset α} (ht : t ∈ T) {a b : α}
    (h : incidence f T t a b ≠ 0) : ({a, b} : Finset α) ∈ edges T := by
  obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hc, hs⟩ := ite_ne_right_iff.1 hc
  have hab : a ≠ b := fun e => hs (by simp [orderSign, e])
  exact mem_edges.2 ⟨card_pair hab, t, ht, by simp [← hc, insert_subset_iff]⟩

/-- The pairs of ends of edges in increasing order. -/
private def pairs (T : Finset (Finset α)) : Finset (α × α) :=
  (vertices T ×ˢ vertices T).filter fun q => f q.1 < f q.2 ∧ ({q.1, q.2} : Finset α) ∈ edges T

private theorem card_pairs (hf : Set.InjOn f (vertices T)) :
    (pairs f T).card = (edges T).card := by
  refine card_bij (fun q _ => {q.1, q.2}) (fun q hq => (mem_filter.1 hq).2.2) ?_ ?_
  · rintro ⟨a, b⟩ hq ⟨a', b'⟩ hq' h
    have hlt := (mem_filter.1 hq).2.1
    have hlt' := (mem_filter.1 hq').2.1
    have h₁ : a' ∈ ({a, b} : Finset α) := by rw [h]; simp
    have h₂ : b' ∈ ({a, b} : Finset α) := by rw [h]; simp
    simp only [mem_insert, mem_singleton] at h₁ h₂ hlt hlt'
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> first | rfl | omega
  · intro e he
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_edges.1 he).1
    obtain ⟨t, ht, het⟩ := (mem_edges.1 he).2
    have ha : a ∈ vertices T := mem_vertices.2 ⟨t, ht, het (by simp)⟩
    have hb : b ∈ vertices T := mem_vertices.2 ⟨t, ht, het (by simp)⟩
    rcases lt_or_gt_of_ne (fun h => hab (hf ha hb h)) with h | h
    · exact ⟨(a, b), mem_filter.2 ⟨mem_product.2 ⟨ha, hb⟩, h, he⟩, rfl⟩
    · exact ⟨(b, a), mem_filter.2 ⟨mem_product.2 ⟨hb, ha⟩, h, Finset.pair_comm a b ▸ he⟩,
        Finset.pair_comm _ _⟩

/-- An antisymmetric function on the edges, summed with the signs of the ends, gives its sums at
the vertices. -/
private theorem sum_pairs (hf : Set.InjOn f (vertices T)) {g : α → α → ℤ}
    (hsw : ∀ a b, g b a = -g a b) (hsupp : ∀ a b, g a b ≠ 0 → ({a, b} : Finset α) ∈ edges T)
    {v : α} (hv : v ∈ vertices T) :
    (∑ q ∈ pairs f T, ((if q.2 = v then 1 else 0) - if q.1 = v then 1 else 0) * g q.1 q.2) =
      ∑ a ∈ vertices T, g a v := by
  simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, pairs, sum_filter, sum_product]
  rw [sum_comm]
  have h1 : (∑ b ∈ vertices T, ∑ a ∈ vertices T, if f a < f b ∧ ({a, b} : Finset α) ∈ edges T then
        (if b = v then g a b else 0) else 0) =
      ∑ a ∈ vertices T, if f a < f v ∧ ({a, v} : Finset α) ∈ edges T then g a v else 0 := by
    rw [sum_eq_single_of_mem v hv fun b _ hb => sum_eq_zero fun a _ => by simp [hb]]
    simp
  have h2 : (∑ a ∈ vertices T, ∑ b ∈ vertices T, if f a < f b ∧ ({a, b} : Finset α) ∈ edges T then
        (if a = v then g a b else 0) else 0) =
      ∑ b ∈ vertices T, if f v < f b ∧ ({v, b} : Finset α) ∈ edges T then g v b else 0 := by
    rw [sum_eq_single_of_mem v hv fun a _ ha => sum_eq_zero fun b _ => by simp [ha]]
    simp
  rw [h1, h2, ← sum_sub_distrib]
  refine sum_congr rfl fun a ha => ?_
  by_cases he : ({a, v} : Finset α) ∈ edges T
  · rcases lt_trichotomy (f a) (f v) with h | h | h
    · simp [he, h, not_lt_of_gt h]
    · obtain rfl := hf ha hv h
      simp at he
      have := hsw a a
      simp
      omega
    · simp [he, Finset.pair_comm v a, h, not_lt_of_gt h, hsw v a]
  · have h0 : g a v = 0 := by_contra fun h => he (hsupp a v h)
    simp [he, Finset.pair_comm v a, h0]

/-- The sums of a triangle's boundary at the vertices vanish. -/
private theorem sum_incidence (t : Finset α) (v : α) :
    ∑ a ∈ vertices T, incidence f T t a v = 0 := by
  have h : (∑ a ∈ vertices T, incidence f T t a v) = -∑ a ∈ vertices T, incidence f T t a v := by
    conv_lhs => simp only [incidence]
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [incidence, ← sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    have he : ({a, v, c} : Finset α) = {c, v, a} := by ext x; simp; tauto
    rw [he]
    split_ifs <;>
      simp [orderSign_swap f v a c, orderSign_swap_last f v a c, orderSign_swap f v c a]
  omega

/-- The boundary of chains of triangles vanishing on `t₀`. -/
private def faceMatrix (T : Finset (Finset α)) (t₀ : Finset α) :
    Matrix (pairs f T) (T.erase t₀) ℤ :=
  Matrix.of fun q t => incidence f T t.1 q.1.1 q.1.2

/-- The ends of the edges. -/
private def endMatrix (T : Finset (Finset α)) : Matrix (vertices T) (pairs f T) ℤ :=
  Matrix.of fun v q => (if q.1.2 = v.1 then 1 else 0) - if q.1.1 = v.1 then 1 else 0

/-- Over a field a chain vanishing on one triangle and without boundary vanishes. -/
private theorem faceMatrix_injective (hT : IsSurface T) (hc : IsConnected T)
    (hf : Set.InjOn f (vertices T)) {t₀ : Finset α} (ht₀ : t₀ ∈ T)
    (K : Type*) [Field K] :
    Function.Injective ((faceMatrix f T t₀).map (Int.castRingHom K)).mulVecLin := by
  rw [injective_iff_map_eq_zero]
  intro R hR
  let R' : Finset α → K := fun t => if h : t ∈ T.erase t₀ then R ⟨t, h⟩ else 0
  have hrow : ∀ q ∈ pairs f T, ∑ t ∈ T, (incidence f T t q.1 q.2 : K) * R' t = 0 := by
    intro q hq
    rw [← sum_erase (a := t₀) T (by simp [R']), ← sum_coe_sort]
    refine Eq.trans (sum_congr rfl fun t _ => ?_) (congrFun hR ⟨q, hq⟩)
    simp only [R', dif_pos t.2]
    rfl
  suffices ∀ t ∈ T, R' t = 0 by
    funext t
    have := this t.1 (mem_of_mem_erase t.2)
    simp only [R', dif_pos t.2] at this
    exact this
  intro t ht
  have h := hc.2 t₀ ht₀ t ht
  clear ht
  induction h with
  | refl => simp [R']
  | @tail u u' _ huu ih =>
    obtain ⟨hu, hu', e, he, -, heu, heu'⟩ := huu
    rcases eq_or_ne u u' with rfl | hne
    · exact ih
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_edges.1 he).1
    have ha : a ∈ vertices T := mem_vertices.2 ⟨u, hu, heu (by simp)⟩
    have hb' : b ∈ vertices T := mem_vertices.2 ⟨u, hu, heu (by simp)⟩
    wlog hlt : f a < f b generalizing a b
    · exact this b a hab.symm (Finset.pair_comm a b ▸ he) (Finset.pair_comm a b ▸ heu)
        (Finset.pair_comm a b ▸ heu') hb' ha
        ((not_lt.1 hlt).lt_of_ne fun h => hab (hf ha hb' h.symm))
    have hpair : T.filter (({a, b} : Finset α) ⊆ ·) = {u, u'} := by
      refine (eq_of_subset_of_card_le ?_ ((hT.degree_le _ he).trans (card_pair hne).ge)).symm
      simp [insert_subset_iff, hu, hu'] at heu heu' ⊢
      exact ⟨heu, heu'⟩
    have h0 := hrow (a, b) (mem_filter.2 ⟨mem_product.2 ⟨ha, hb'⟩, hlt, he⟩)
    rw [← sum_subset (filter_subset (({a, b} : Finset α) ⊆ ·) T) fun t ht hnot => by
      have : incidence f T t a b = 0 := sum_eq_zero fun c _ => if_neg fun h => hnot
        (mem_filter.2 ⟨ht, by simp [← h, insert_subset_iff]⟩)
      simp [this], hpair, sum_pair hne, ih, mul_zero, zero_add] at h0
    refine (mul_eq_zero.1 h0).resolve_left ?_
    obtain ⟨c, hc'⟩ := card_eq_one.1 (show (u' \ {a, b}).card = 1 by
      rw [card_sdiff_of_subset heu', hT.card_eq u' hu', card_pair hab])
    have hcu : c ∈ u' ∧ c ∉ ({a, b} : Finset α) := mem_sdiff.1 (hc'.ge (mem_singleton_self c))
    have hu'eq : ({a, b, c} : Finset α) = u' := by
      rw [← union_sdiff_of_subset heu', hc']
      ext x; simp
    have hcv : c ∈ vertices T := mem_vertices.2 ⟨u', hu', hcu.1⟩
    have hval : incidence f T u' a b = orderSign f a b c := by
      rw [incidence, sum_eq_single_of_mem c hcv fun d _ hd => if_neg fun h => hd ?_, if_pos hu'eq]
      have : d ∈ ({a, b, c} : Finset α) := by rw [hu'eq, ← h]; simp
      simp only [mem_insert, mem_singleton] at this
      have h3 := hT.card_eq u' hu'
      rcases this with rfl | rfl | rfl
      · have h2 : u' ⊆ {d, b} := by rw [← h]; simp [insert_subset_iff]
        have := (card_le_card h2).trans card_le_two
        omega
      · have h2 : u' ⊆ {a, d} := by rw [← h]; simp
        have := (card_le_card h2).trans card_le_two
        omega
      · rfl
    simp only [mem_insert, mem_singleton, not_or] at hcu
    rw [hval]
    have hac : f c - f a ≠ 0 := sub_ne_zero.2 fun h => hcu.2.1 (hf hcv ha h)
    have hbc : f c - f b ≠ 0 := sub_ne_zero.2 fun h => hcu.2.2 (hf hcv hb' h)
    have key : orderSign f a b c = 1 ∨ orderSign f a b c = -1 := by
      rw [orderSign, Int.sign_eq_one_of_pos (sub_pos.2 hlt)]
      rcases hbc.lt_or_gt with h | h <;> rcases hac.lt_or_gt with h' | h' <;>
        simp only [Int.sign_eq_one_of_pos, Int.sign_eq_neg_one_of_neg, h, h'] <;> norm_num
    rcases key with h | h <;> simp [h]

/-- Over the rationals the ends of chains are at least all the differences of vertices. -/
private theorem le_finrank_range_endMatrix (hc : IsConnected T)
    (hf : Set.InjOn f (vertices T)) :
    (vertices T).card ≤
      Module.finrank ℚ (LinearMap.range ((endMatrix f T).map (Int.castRingHom ℚ)).mulVecLin) +
        1 := by
  obtain ⟨s, hs⟩ := hc.1
  by_cases hne : (vertices T).Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.1 hne]
  obtain ⟨b, hb⟩ := hne
  let δ : α → (vertices T → ℚ) := fun a v => if v.1 = a then 1 else 0
  let W := LinearMap.range ((endMatrix f T).map (Int.castRingHom ℚ)).mulVecLin
  have hstep : ∀ e ∈ edges T, ∀ a ∈ e, ∀ c ∈ e, δ a - δ b ∈ W → δ c - δ b ∈ W := by
    intro e he a ha c hc' h
    rcases eq_or_ne a c with rfl | hne
    · exact h
    obtain rfl : e = {a, c} := (eq_of_subset_of_card_le (by simp [insert_subset_iff, ha, hc'])
      (by rw [(mem_edges.1 he).1, card_pair hne])).symm
    obtain ⟨t, ht, het⟩ := (mem_edges.1 he).2
    have hav : a ∈ vertices T := mem_vertices.2 ⟨t, ht, het (by simp)⟩
    have hcv : c ∈ vertices T := mem_vertices.2 ⟨t, ht, het (by simp)⟩
    have hedge : ∀ x y (hxy : (x, y) ∈ pairs f T), δ y - δ x ∈ W := fun x y hxy => by
      refine ⟨Pi.single ⟨(x, y), hxy⟩ 1, ?_⟩
      funext v
      simp [δ, endMatrix, eq_comm]
    have : δ c - δ a ∈ W := by
      rcases lt_or_gt_of_ne (fun h => hne (hf hav hcv h)) with hlt | hlt
      · exact hedge a c (mem_filter.2 ⟨mem_product.2 ⟨hav, hcv⟩, hlt, he⟩)
      · rw [← neg_sub]
        exact neg_mem (hedge c a (mem_filter.2
          ⟨mem_product.2 ⟨hcv, hav⟩, hlt, Finset.pair_comm a c ▸ he⟩))
    simpa using add_mem this h
  have htop : ⊤ ≤ W ⊔ Submodule.span ℚ {δ b} := fun x _ => by
    rw [show x = ∑ v : vertices T, x v • δ v.1 by
      funext w
      simp [δ, Finset.sum_apply]]
    refine sum_mem fun v _ => Submodule.smul_mem _ _ ?_
    rw [show δ v.1 = δ v.1 - δ b + δ b by abel]
    exact add_mem (Submodule.mem_sup_left (vertex_induction hc (P := fun a => δ a - δ b ∈ W)
      hstep hb (by simp) v.2)) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have h := (Submodule.finrank_mono htop).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  exact h.trans (Nat.add_le_add_left ((finrank_span_le_card _).trans (by simp)) _)

end LinkCycle

open LinkCycle

/-- On a connected surface of Euler characteristic two, which is then closed, every integral cycle
of edges is the boundary of an integral chain of triangles. -/
theorem exists_eq_sum_of_cycle (hT : IsSurface T) (hc : IsConnected T)
    (hχ : eulerChar T = 2) (z : α → α → ℤ) (hanti : ∀ a b, z b a = -z a b)
    (hsupp : ∀ a b, z a b ≠ 0 → ({a, b} : Finset α) ∈ edges T)
    (hcycle : ∀ a ∈ vertices T, ∑ b ∈ vertices T, z a b = 0) :
    ∃ w : α → α → α → ℤ, (∀ a b c, w b a c = -w a b c) ∧ (∀ a b c, w a c b = -w a b c) ∧
      (∀ a b c, w a b c ≠ 0 → ({a, b, c} : Finset α) ∈ T) ∧
      ∀ a b, z a b = ∑ c ∈ vertices T, w a b c := by
  classical
  let f : α → ℤ := fun a => if h : a ∈ vertices T then ((vertices T).equivFin ⟨a, h⟩ : ℤ) else -1
  have hf : Set.InjOn f (vertices T) := fun a ha b hb h => by
    simp only [f, dif_pos (mem_coe.1 ha), dif_pos (mem_coe.1 hb), Nat.cast_inj] at h
    exact congrArg Subtype.val ((vertices T).equivFin.injective (Fin.ext h))
  obtain ⟨t₀, ht₀⟩ := hc.1
  let A := faceMatrix f T t₀
  let B := endMatrix f T
  let zv : pairs f T → ℤ := fun q => z q.1.1 q.1.2
  have hBA : B * A = 0 := by
    ext v t
    simp only [Matrix.mul_apply, Matrix.zero_apply, B, A, endMatrix, faceMatrix, Matrix.of_apply]
    rw [sum_coe_sort (pairs f T) fun q : α × α =>
        ((if q.2 = v.1 then (1 : ℤ) else 0) - if q.1 = v.1 then 1 else 0) *
          incidence f T t.1 q.1 q.2,
      sum_pairs f hf (incidence_swap f t.1)
        (fun a b => mem_edges_of_incidence f (mem_of_mem_erase t.2)) v.2]
    exact sum_incidence f t.1 v.1
  have hBz : B *ᵥ zv = 0 := by
    funext v
    simp only [Matrix.mulVec, dotProduct, B, endMatrix, Matrix.of_apply, zv, Pi.zero_apply]
    rw [sum_coe_sort (pairs f T) fun q : α × α =>
        ((if q.2 = v.1 then (1 : ℤ) else 0) - if q.1 = v.1 then 1 else 0) * z q.1 q.2,
      sum_pairs f hf hanti hsupp v.2, ← neg_eq_zero, ← sum_neg_distrib]
    exact Eq.trans (sum_congr rfl fun a _ => (hanti a v).symm) (hcycle v v.2)
  -- the count of dimensions over the rationals
  let φ : ℤ →+* ℚ := Int.castRingHom ℚ
  have hrange : LinearMap.range (A.map φ).mulVecLin =
      LinearMap.ker (B.map φ).mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        ← Matrix.map_mul, hBA, Matrix.map_zero _ (map_zero φ), Matrix.zero_mulVec]
    · have h1 := le_finrank_range_endMatrix f hc hf
      have h2 := (B.map φ).mulVecLin.finrank_range_add_finrank_ker
      have h3 : Module.finrank ℚ (LinearMap.range (A.map φ).mulVecLin) = T.card - 1 := by
        rw [LinearMap.finrank_range_of_inj (faceMatrix_injective f hT hc hf ht₀ ℚ),
          Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_erase_of_mem ht₀]
      have h4 : 0 < T.card := card_pos.2 hc.1
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_pairs f hf] at h2
      simp only [eulerChar] at hχ
      change _ ≤ _ at h1
      simp only [φ, B, A] at h2 h3 ⊢
      omega
  obtain ⟨y, hy⟩ : (φ ∘ zv) ∈ LinearMap.range (A.map φ).mulVecLin := by
    rw [hrange, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext v
    rw [← φ.map_mulVec, hBz, Pi.zero_apply, map_zero, Pi.zero_apply]
  -- clear denominators and remove one prime after another
  obtain ⟨n, hn, x, hx⟩ : ∃ n : ℕ, 0 < n ∧ ∃ x : T.erase t₀ → ℤ, A *ᵥ x = (n : ℤ) • zv := by
    let n : ℕ := ∏ t, (y t).den
    have hn : 0 < n := prod_pos fun t _ => (y t).den_pos
    have hint : ∀ t, ∃ k : ℤ, (k : ℚ) = n * y t := fun t => by
      obtain ⟨m, hm⟩ := dvd_prod_of_mem (fun t => (y t).den) (mem_univ t)
      refine ⟨(y t).num * m, ?_⟩
      rw [show (n : ℚ) = (y t).den * m by exact_mod_cast hm]
      rw [mul_comm ((y t).den : ℚ) (m : ℚ), mul_assoc, mul_comm ((y t).den : ℚ) (y t),
        Rat.mul_den_eq_num]
      push_cast
      ring
    choose x hx using hint
    refine ⟨n, hn, x, funext fun q => φ.injective_int ?_⟩
    rw [φ.map_mulVec, show (φ ∘ x : _ → ℚ) = (n : ℚ) • y from funext fun t => hx t,
      Matrix.mulVec_smul]
    rw [Matrix.mulVecLin_apply] at hy
    rw [hy]
    simp [φ]
  obtain ⟨x, hzv⟩ : ∃ x : T.erase t₀ → ℤ, A *ᵥ x = zv := by
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      rcases eq_or_ne n 1 with rfl | hn1
      · exact ⟨x, by simpa using hx⟩
      obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd hn1
      have := Fact.mk hp
      let ψ : ℤ →+* ZMod p := Int.castRingHom _
      have hker : (A.map ψ).mulVecLin (ψ ∘ x) = 0 := funext fun q => by
        rw [Matrix.mulVecLin_apply, ← ψ.map_mulVec, hx, Pi.zero_apply]
        simp [ψ]
      have hx0 : ψ ∘ x = 0 :=
        (injective_iff_map_eq_zero _).1 (faceMatrix_injective f hT hc hf ht₀ (ZMod p)) _ hker
      choose x' hx' using fun t => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun hx0 t)
      have hm : 0 < m := Nat.pos_of_mul_pos_left hn
      refine ih m (lt_mul_of_one_lt_left hm hp.one_lt) hm x' (smul_right_injective _
        (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero) ?_)
      show (p : ℤ) • (A *ᵥ x') = (p : ℤ) • ((m : ℤ) • zv)
      rw [← Matrix.mulVec_smul, show (p : ℤ) • x' = x from funext fun t => (hx' t).symm, hx,
        smul_smul, Nat.cast_mul]
  let R : Finset α → ℤ := fun t => if h : t ∈ T.erase t₀ then x ⟨t, h⟩ else 0
  let w : α → α → α → ℤ := fun a b c =>
    if ({a, b, c} : Finset α) ∈ T then orderSign f a b c * R {a, b, c} else 0
  have hw : ∀ a b c, w b a c = -w a b c := fun a b c => by
    simp only [w]
    rw [Finset.insert_comm b a]
    split_ifs
    · rw [orderSign_swap, neg_mul]
    · rw [neg_zero]
  have hsum : ∀ a b, ∑ c ∈ vertices T, w a b c = ∑ t ∈ T, incidence f T t a b * R t := by
    intro a b
    simp only [incidence, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_ite_eq T ({a, b, c} : Finset α) fun t => orderSign f a b c * R t]
  refine ⟨w, hw, fun a b c => ?_, fun a b c h => (ite_ne_right_iff.1 h).1, ?_⟩
  · simp only [w]
    rw [Finset.pair_comm c b]
    split_ifs
    · rw [orderSign_swap_last, neg_mul]
    · rw [neg_zero]
  have hpos : ∀ q ∈ pairs f T, z q.1 q.2 = ∑ c ∈ vertices T, w q.1 q.2 c := fun q hq => by
    rw [hsum, ← sum_erase (a := t₀) T (by simp [R]), ← sum_coe_sort]
    refine ((congrFun hzv ⟨q, hq⟩).symm : z q.1 q.2 = (A *ᵥ x) ⟨q, hq⟩).trans
      (sum_congr rfl fun t _ => ?_)
    simp only [R, dif_pos t.2]
    rfl
  intro a b
  by_cases he : ({a, b} : Finset α) ∈ edges T
  · obtain ⟨t, ht, het⟩ := (mem_edges.1 he).2
    have hab : a ≠ b := fun h => by simpa [h] using (mem_edges.1 he).1
    have ha : a ∈ vertices T := mem_vertices.2 ⟨t, ht, het (by simp)⟩
    have hb' : b ∈ vertices T := mem_vertices.2 ⟨t, ht, het (by simp)⟩
    rcases lt_or_gt_of_ne (fun h => hab (hf ha hb' h)) with h | h
    · exact hpos (a, b) (mem_filter.2 ⟨mem_product.2 ⟨ha, hb'⟩, h, he⟩)
    · rw [hanti b a, hpos (b, a) (mem_filter.2 ⟨mem_product.2 ⟨hb', ha⟩, h,
        Finset.pair_comm a b ▸ he⟩), ← sum_neg_distrib]
      exact sum_congr rfl fun c _ => (hw b a c).symm
  · rw [show z a b = 0 from by_contra fun h => he (hsupp a b h), hsum]
    refine (sum_eq_zero fun t ht => ?_).symm
    rw [show incidence f T t a b = 0 from
      by_contra fun h => he (mem_edges_of_incidence f ht h), zero_mul]

end Canon.TriangleSurface
