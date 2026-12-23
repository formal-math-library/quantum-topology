import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Euler

/-!
# The ends of the paths of a graph

In a graph with at most two edges at each vertex the vertices with one edge come in pairs: from
each of them exactly one other is reached.

## Main results

* `Canon.TriangleSurface.existsUnique_other_end`
* `Canon.TriangleSurface.exists_endMate`: the pairing as a permutation.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {Z : Finset (Finset α)}

/-- Two vertices are on one edge of the graph. -/
def EdgeLinked (Z : Finset (Finset α)) (a b : α) : Prop := ∃ e ∈ Z, a ∈ e ∧ b ∈ e

omit [DecidableEq α] in
/-- Being reached through edges is symmetric. -/
theorem reflTransGen_edgeLinked_symm {a b : α} (h : Relation.ReflTransGen (EdgeLinked Z) a b) :
    Relation.ReflTransGen (EdgeLinked Z) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.head (let ⟨e, he, hx, hy⟩ := hbc; ⟨e, he, hy, hx⟩)

/-- A connected graph has at most one vertex more than it has edges. -/
theorem card_vertices_le_card_add_one (h2 : ∀ e ∈ Z, e.card = 2) {v : α}
    (hconn : ∀ w ∈ vertices Z, Relation.ReflTransGen (EdgeLinked Z) v w) :
    (vertices Z).card ≤ Z.card + 1 := by
  classical
  by_cases hv : v ∈ vertices Z
  swap
  · have : vertices Z = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw => hv ?_
      rcases (hconn w hw).cases_head with rfl | ⟨u, ⟨e, he, hve, -⟩, -⟩
      · exact hw
      · exact mem_vertices.2 ⟨e, he, hve⟩
    simp [this]
  let d : (Z → ZMod 2) →ₗ[ZMod 2] (vertices Z → ZMod 2) :=
    { toFun := fun z u => ∑ e : Z, if u.1 ∈ e.1 then z e else 0
      map_add' := fun R S => by ext u; simp [← sum_add_distrib, ite_add_ite]
      map_smul' := fun c R => by ext u; simp [mul_sum] }
  let ind : α → vertices Z → ZMod 2 := fun a u => if u.1 = a then 1 else 0
  let W := LinearMap.range d ⊔ Submodule.span (ZMod 2) {ind v}
  have hmem : ∀ w, Relation.ReflTransGen (EdgeLinked Z) v w → ind w ∈ W := by
    intro w hw
    induction hw with
    | refl => exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    | @tail a b _ hab ih =>
      obtain ⟨e, he, hae, hbe⟩ := hab
      rcases eq_or_ne a b with rfl | hne
      · exact ih
      have hpair : e = {a, b} := (eq_of_subset_of_card_le
        (by simp [insert_subset_iff, hae, hbe]) (by rw [h2 e he, card_pair hne])).symm
      have hval : d (Pi.single ⟨e, he⟩ 1) = ind a + ind b := by
        funext u
        simp only [d, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ← ite_and, ind,
          Pi.add_apply]
        rw [sum_eq_single ⟨e, he⟩ (fun c _ hc => by simp [hc]) (by simp)]
        by_cases hua : u.1 = a
        · rw [hua]
          simp [hae, hne]
        · by_cases hub : u.1 = b
          · rw [hub]
            simp [hbe, hne.symm]
          · have : u.1 ∉ e := by rw [hpair]; simp [hua, hub]
            simp [this, hua, hub]
      have : ind b = d (Pi.single ⟨e, he⟩ 1) + ind a := by
        rw [hval, add_right_comm, ZModModule.add_self, zero_add]
      rw [this]
      exact add_mem (Submodule.mem_sup_left ⟨_, rfl⟩) ih
  have htop : W = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun (ZMod 2) (vertices Z)).span_eq, Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    rw [Pi.basisFun_apply, SetLike.mem_coe,
      show (Pi.single u 1 : vertices Z → ZMod 2) = ind u.1 from funext fun x => by
        simp only [ind, Pi.single_apply, Subtype.ext_iff]]
    exact hmem u.1 (hconn u.1 u.2)
  have h := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range d)
    (Submodule.span (ZMod 2) {ind v})
  have h1 : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) {(ind v : vertices Z → ZMod 2)}) ≤ 1 :=
    (finrank_span_le_card _).trans (by simp)
  have h2' := d.finrank_range_add_finrank_ker
  rw [show LinearMap.range d ⊔ Submodule.span (ZMod 2) {ind v} = ⊤ from htop, finrank_top] at h
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h h2'
  omega

/-- **The other end.** From a vertex with one edge exactly one other such vertex is reached, if
no vertex has more than two edges. -/
theorem existsUnique_other_end (h2 : ∀ e ∈ Z, e.card = 2)
    (hdeg : ∀ v, (Z.filter (v ∈ ·)).card ≤ 2) {v : α} (hv : (Z.filter (v ∈ ·)).card = 1) :
    ∃! w, w ≠ v ∧ (Z.filter (w ∈ ·)).card = 1 ∧ Relation.ReflTransGen (EdgeLinked Z) v w := by
  classical
  set K := Z.filter fun e => ∃ a ∈ e, Relation.ReflTransGen (EdgeLinked Z) v a
  have hreach : ∀ w, Relation.ReflTransGen (EdgeLinked Z) v w →
      K.filter (w ∈ ·) = Z.filter (w ∈ ·) := by
    intro w hw
    ext e
    simp only [K, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, w, h.2, hw⟩, h.2⟩⟩
  have hK : ∀ w ∈ vertices K, Relation.ReflTransGen (EdgeLinked Z) v w := fun w hw => by
    obtain ⟨e, he, hwe⟩ := mem_vertices.1 hw
    obtain ⟨he, a, hae, ha⟩ := mem_filter.1 he
    exact ha.tail ⟨e, he, hae, hwe⟩
  have hKconn : ∀ w, Relation.ReflTransGen (EdgeLinked Z) v w →
      Relation.ReflTransGen (EdgeLinked K) v w := by
    intro w hw
    induction hw with
    | refl => exact .refl
    | @tail a b ha hab ih =>
      obtain ⟨e, he, hae, hbe⟩ := hab
      exact ih.tail ⟨e, mem_filter.2 ⟨he, a, hae, ha⟩, hae, hbe⟩
  have hmem : ∀ w, Relation.ReflTransGen (EdgeLinked Z) v w → (Z.filter (w ∈ ·)).card = 1 →
      w ∈ (vertices K).filter fun w => (Z.filter (w ∈ ·)).card = 1 := by
    intro w hw h1
    obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < (Z.filter (w ∈ ·)).card)
    rw [← hreach w hw] at he
    exact mem_filter.2 ⟨mem_vertices.2 ⟨e, (mem_filter.1 he).1, (mem_filter.1 he).2⟩, h1⟩
  set L := (vertices K).filter fun w => (Z.filter (w ∈ ·)).card = 1
  -- there are exactly two ends in the component
  have hsum : ∑ w ∈ vertices K, (K.filter (w ∈ ·)).card = 2 * K.card := by
    simp only [card_filter]
    rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he => ?_
    rw [sum_boole, ← h2 e (mem_filter.1 he).1, Nat.cast_id]
    congr 1
    ext w
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun hw => mem_vertices.2 ⟨e, he, hw⟩
  have hterm : ∀ w ∈ vertices K,
      (K.filter (w ∈ ·)).card + (if w ∈ L then 1 else 0) = 2 := by
    intro w hw
    rw [hreach w (hK w hw)]
    have hpos : 0 < (Z.filter (w ∈ ·)).card := by
      obtain ⟨e, he, hwe⟩ := mem_vertices.1 hw
      exact card_pos.2 ⟨e, mem_filter.2 ⟨(mem_filter.1 he).1, hwe⟩⟩
    have := hdeg w
    split_ifs with hL
    · rw [(mem_filter.1 hL).2]
    · have : (Z.filter (w ∈ ·)).card ≠ 1 := fun h => hL (mem_filter.2 ⟨hw, h⟩)
      omega
  have hLcard : 2 * K.card + L.card = 2 * (vertices K).card := by
    have := sum_congr rfl hterm
    rw [sum_add_distrib, hsum, sum_boole, sum_const, smul_eq_mul,
      show (vertices K).filter (· ∈ L) = L by
        ext w; simp only [L, mem_filter]; tauto] at this
    simpa [mul_comm] using this
  have hle := card_vertices_le_card_add_one (Z := K)
    (fun e he => h2 e (mem_filter.1 he).1) fun w hw => hKconn w (hK w hw)
  have hvL : v ∈ L := hmem v .refl hv
  have hpos := card_pos.2 ⟨v, hvL⟩
  obtain ⟨w, hw⟩ := card_eq_one.1
    (by rw [card_erase_of_mem hvL]; omega : (L.erase v).card = 1)
  have hwL := mem_erase.1 (hw ▸ mem_singleton_self w : w ∈ L.erase v)
  refine ⟨w, ⟨hwL.1, (mem_filter.1 hwL.2).2, hK w (mem_filter.1 hwL.2).1⟩, fun x hx => ?_⟩
  exact mem_singleton.1 (hw ▸ mem_erase.2 ⟨hx.1, hmem x hx.2.2 hx.2.1⟩)

/-- The pairing of the ends: an involution without fixed points joining each end to the end it
reaches. -/
theorem exists_endMate {ι : Type*} (h2 : ∀ e ∈ Z, e.card = 2)
    (hdeg : ∀ v, (Z.filter (v ∈ ·)).card ≤ 2) (pos : ι → α) (hinj : Function.Injective pos)
    (hends : ∀ v, (Z.filter (v ∈ ·)).card = 1 ↔ ∃ i, pos i = v) :
    ∃ m : Equiv.Perm ι, (∀ i, m (m i) = i) ∧ (∀ i, m i ≠ i) ∧
      ∀ i, Relation.ReflTransGen (EdgeLinked Z) (pos i) (pos (m i)) := by
  have key : ∀ i, ∃ j, j ≠ i ∧ Relation.ReflTransGen (EdgeLinked Z) (pos i) (pos j) ∧
      ∀ k, k ≠ i → Relation.ReflTransGen (EdgeLinked Z) (pos i) (pos k) → k = j := by
    intro i
    obtain ⟨w, ⟨hwv, hw1, hw⟩, huniq⟩ := existsUnique_other_end h2 hdeg ((hends _).2 ⟨i, rfl⟩)
    obtain ⟨j, rfl⟩ := (hends w).1 hw1
    exact ⟨j, fun h => hwv (h ▸ rfl), hw, fun k hk hk' => hinj
      (huniq (pos k) ⟨fun h => hk (hinj h), (hends _).2 ⟨k, rfl⟩, hk'⟩)⟩
  choose f hne hjoin huniq using key
  have hinv : ∀ i, f (f i) = i := fun i =>
    (huniq (f i) i (hne i).symm (reflTransGen_edgeLinked_symm (hjoin i))).symm
  exact ⟨Function.Involutive.toPerm f hinv, hinv, hne, hjoin⟩

end Canon.TriangleSurface
