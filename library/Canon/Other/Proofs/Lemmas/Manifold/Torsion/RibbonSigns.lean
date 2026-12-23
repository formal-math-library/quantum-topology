import Canon.Other.Proofs.Lemmas.Manifold.Torsion.TriangulationExactness

/-!
# Sides in the polygons of a core in a complex

In a simplicial complex of dimension three with a full subcomplex `C` of dimension at most one the
triangles of a tetrahedron that meet `C` and do not lie in it form a polygon: each has two edges
of that kind, each such edge is in two of them. A sign on these incidences changes round each of
them, and with the signs of an orientation also across each triangle.

## Main definitions

* `Canon.IsCoreComplex`, `Canon.IsMiddleFace`, `Canon.sideSign`.

## Main results

* `Canon.IsCoreComplex.exists_middle_edges`, `Canon.IsCoreComplex.exists_middle_triangles`;
* `Canon.IsCoreComplex.sideSign_opposite`.
-/

noncomputable section

open Finset

namespace Canon

variable {V : Type} [Fintype V] [LinearOrder V]

omit [Fintype V] in
/-- The incidence of a facet squares to one. -/
theorem simplexIncidence_insert_mul_self {r : Finset V} {p : V} (hp : p ∉ r) :
    simplexIncidence r (insert p r) * simplexIncidence r (insert p r) = 1 := by
  conv_lhs => rw [← erase_insert hp]
  rw [insert_erase (mem_insert_self p r), simplexIncidence_erase (mem_insert_self p r), ← mul_pow,
    neg_one_mul, neg_neg, one_pow]

/-- Round the two simplices between two others the incidences change sign. -/
theorem simplexIncidence_square {r : Finset V} {p q : V} (hp : p ∉ r) (hq : q ∉ r)
    (hpq : p ≠ q) :
    simplexIncidence r (insert p r) * simplexIncidence (insert p r) (insert p (insert q r)) +
      simplexIncidence r (insert q r) * simplexIncidence (insert q r) (insert p (insert q r)) =
        0 := by
  have h := simplexIncidence_sum_mul (id : Finset V → Finset V) Function.injective_id r
    (insert p (insert q r)) fun t _ _ _ => ⟨t, rfl⟩
  rw [← Finset.sum_subset (subset_univ {insert p r, insert q r})] at h
  · rwa [Finset.sum_pair] at h
    intro e
    exact (mem_insert.1 (e ▸ mem_insert_self p r)).elim hpq hp
  · intro t _ ht
    by_contra hne
    obtain ⟨u, hu, hur⟩ := exists_erase_of_simplexIncidence_ne_zero (left_ne_zero_of_mul hne)
    obtain ⟨v, hv, hvt⟩ := exists_erase_of_simplexIncidence_ne_zero (right_ne_zero_of_mul hne)
    simp only [id] at hur hu hv hvt
    have hur' : u ∉ r := by rw [← hur]; simp
    have hu' : u ∈ insert p (insert q r) := (erase_subset v _) (hvt ▸ hu)
    have htu : t = insert u r := by rw [← hur, insert_erase hu]
    subst htu
    simp only [mem_insert, mem_singleton] at ht hu'
    rcases hu' with rfl | rfl | h
    exacts [ht (Or.inl rfl), ht (Or.inr rfl), hur' h]

omit [Fintype V] in
/-- The ends of an edge have opposite incidences. -/
theorem simplexIncidence_singleton_add {a b : V} (hab : a ≠ b) :
    simplexIncidence {a} {a, b} + simplexIncidence {b} {a, b} = 0 := by
  have ea := simplexIncidence_erase (s := ({a, b} : Finset V)) (w := b) (by simp)
  have eb := simplexIncidence_erase (s := ({a, b} : Finset V)) (w := a) (by simp)
  rw [show ({a, b} : Finset V).erase b = {a} by grind] at ea
  rw [show ({a, b} : Finset V).erase a = {b} by grind] at eb
  rw [ea, eb]
  rcases lt_or_gt_of_ne hab with h | h <;>
    simp [filter_insert, filter_singleton, h, h.not_gt]

/-- A complex of dimension three, a set of vertices spanning a subcomplex of dimension at most
one, and signs of the tetrahedra that cancel at every triangle. -/
structure IsCoreComplex (K : Set (Finset V)) (C : Finset V) (o : Finset V → ℤ) : Prop where
  mem_of_subset : ∀ s ∈ K, ∀ A ⊆ s, A.Nonempty → A ∈ K
  nonempty : ∀ s ∈ K, s.Nonempty
  card_le : ∀ s ∈ K, s.card ≤ 4
  card_core_le : ∀ s ∈ K, s ⊆ C → s.card ≤ 2
  exists_tet : ∀ s ∈ K, ∃ t ∈ K, s ⊆ t ∧ t.card = 4
  isUnit_sign : ∀ t ∈ K, t.card = 4 → IsUnit (o t)
  exists_opposite : ∀ b ∈ K, b.card = 3 → ∃ t t', t ≠ t' ∧
    (∀ u, u ∈ K ∧ u.card = 4 ∧ b ⊆ u ↔ u = t ∨ u = t') ∧
      simplexIncidence b t * o t + simplexIncidence b t' * o t' = 0

/-- A simplex meets the core and does not lie in it. -/
structure IsMiddleFace (K : Set (Finset V)) (C s : Finset V) : Prop where
  mem : s ∈ K
  not_subset : ¬s ⊆ C
  inter_nonempty : (s ∩ C).Nonempty

/-- The side of an edge at a triangle in a tetrahedron. -/
def sideSign (C : Finset V) (o : Finset V → ℤ) (t b a : Finset V) : ℤ :=
  o t * simplexIncidence b t * (simplexIncidence a b * simplexIncidence (a ∩ C) a)

variable {K : Set (Finset V)} {C : Finset V} {o : Finset V → ℤ}

omit [Fintype V] in
theorem IsMiddleFace.exists_eq_pair {a : Finset V} (h : IsMiddleFace K C a) (ha : a.card = 2) :
    ∃ c u, c ∈ C ∧ u ∉ C ∧ a = {c, u} ∧ a ∩ C = {c} := by
  obtain ⟨c, hc⟩ := h.inter_nonempty
  obtain ⟨u, hu, huC⟩ := Finset.not_subset.1 h.not_subset
  obtain ⟨hca, hcC⟩ := mem_inter.1 hc
  have hne : c ≠ u := fun e => huC (e ▸ hcC)
  have e : a = {c, u} := (eq_of_subset_of_card_le (by simp [insert_subset_iff, hca, hu])
    (by rw [card_pair hne, ha])).symm
  refine ⟨c, u, hcC, huC, e, ?_⟩
  rw [e]
  ext x
  simp only [mem_inter, mem_insert, mem_singleton]
  exact ⟨fun ⟨hx, hxC⟩ => hx.resolve_right fun e => huC (e ▸ hxC),
    fun hx => ⟨Or.inl hx, hx ▸ hcC⟩⟩

omit [Fintype V] in
/-- A simplex of the complex above a middle one is middle. -/
theorem IsMiddleFace.of_subset {s t : Finset V} (hs : IsMiddleFace K C s) (ht : t ∈ K)
    (hst : s ⊆ t) : IsMiddleFace K C t :=
  ⟨ht, fun htC => hs.not_subset (hst.trans htC),
    hs.inter_nonempty.mono (inter_subset_inter_right hst)⟩

namespace IsCoreComplex

variable (h : IsCoreComplex K C o)
include h

omit [Fintype V] in
theorem mem_core {s : Finset V} (hs : IsMiddleFace K C s) : s ∩ C ∈ K :=
  h.mem_of_subset s hs.mem _ inter_subset_left hs.inter_nonempty

/-- A triangle meeting the core has exactly two such edges, on opposite sides. -/
theorem exists_middle_edges {b : Finset V} (hb : IsMiddleFace K C b) (hb3 : b.card = 3) :
    ∃ a a', a ≠ a' ∧ a ∪ a' = b ∧
      (∀ x, IsMiddleFace K C x ∧ x.card = 2 ∧ x ⊆ b ↔ x = a ∨ x = a') ∧
      simplexIncidence a b * simplexIncidence (a ∩ C) a +
        simplexIncidence a' b * simplexIncidence (a' ∩ C) a' = 0 := by
  have hsub : ∀ x ⊆ b, x.Nonempty → x ∈ K := fun x hx => h.mem_of_subset b hb.mem x hx
  have h2 : (b ∩ C).card ≤ 2 :=
    h.card_core_le _ (h.mem_core hb) inter_subset_right
  have h1 := hb.inter_nonempty.card_pos
  obtain hc | hc : (b ∩ C).card = 1 ∨ (b ∩ C).card = 2 := by omega
  · obtain ⟨c, hbc⟩ := card_eq_one.1 hc
    obtain ⟨hcb, hcC⟩ := mem_inter.1 (hbc.ge (mem_singleton_self c))
    obtain ⟨u, v, huv, he⟩ := card_eq_two.1
      (show (b.erase c).card = 2 by rw [card_erase_of_mem hcb, hb3])
    have hu : u ∈ b.erase c := he ▸ by simp
    have hv : v ∈ b.erase c := he ▸ by simp
    obtain ⟨huc, hub⟩ := mem_erase.1 hu
    obtain ⟨hvc, hvb⟩ := mem_erase.1 hv
    have hout : ∀ x ∈ b, x ≠ c → x ∉ C := fun x hx hxc hxC =>
      hxc (by simpa using hbc.le (mem_inter.2 ⟨hx, hxC⟩))
    have hbe : b = insert c {u, v} := by rw [← he, insert_erase hcb]
    have hmid : ∀ x ∈ b, x ≠ c → IsMiddleFace K C {c, x} := fun x hx hxc =>
      ⟨hsub _ (by simp [insert_subset_iff, hcb, hx]) (by simp),
        fun hC' => hout x hx hxc (hC' (by simp)), c, by simp [hcC]⟩
    have hcap : ∀ x ∈ b, x ≠ c → ({c, x} : Finset V) ∩ C = {c} := fun x hx hxc => by
      ext y
      simp only [mem_inter, mem_insert, mem_singleton]
      exact ⟨fun ⟨hy, hyC⟩ => hy.resolve_right fun e => hout x hx hxc (e ▸ hyC),
        fun hy => ⟨Or.inl hy, hy ▸ hcC⟩⟩
    refine ⟨{c, u}, {c, v}, fun e => huv ?_, ?_, fun x => ⟨fun ⟨hx, hx2, hxb⟩ => ?_, ?_⟩, ?_⟩
    · have : u ∈ ({c, v} : Finset V) := e ▸ by simp
      simpa [huc] using this
    · rw [hbe]; ext y; simp only [mem_union, mem_insert, mem_singleton]; tauto
    · obtain ⟨c', w, hc', hw, rfl, -⟩ := hx.exists_eq_pair hx2
      simp only [insert_subset_iff, singleton_subset_iff] at hxb
      obtain rfl : c' = c := by_contra fun e => hout c' hxb.1 e hc'
      have := hbe.le hxb.2
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl
      exacts [absurd hc' hw, Or.inl rfl, Or.inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨hmid u hub huc, card_pair huc.symm, by simp [insert_subset_iff, hcb, hub]⟩,
        ⟨hmid v hvb hvc, card_pair hvc.symm, by simp [insert_subset_iff, hcb, hvb]⟩]
    · rw [hcap u hub huc, hcap v hvb hvc]
      have := simplexIncidence_square (r := ({c} : Finset V)) (p := u) (q := v)
        (by simpa using huc) (by simpa using hvc) huv
      rw [show insert u ({c} : Finset V) = {c, u} from pair_comm u c,
        show insert v ({c} : Finset V) = {c, v} from pair_comm v c,
        show insert u ({c, v} : Finset V) = b by rw [hbe, Finset.insert_comm]] at this
      linear_combination this
  · obtain ⟨c, c', hcc, hbc⟩ := card_eq_two.1 hc
    obtain ⟨hcb, hcC⟩ := mem_inter.1 (hbc.ge (mem_insert_self c {c'}))
    obtain ⟨hcb', hcC'⟩ := mem_inter.1 (hbc.ge (mem_insert_of_mem (mem_singleton_self c')))
    obtain ⟨u, hu, huC⟩ := Finset.not_subset.1 hb.not_subset
    have huc : u ≠ c := fun e => huC (e ▸ hcC)
    have huc' : u ≠ c' := fun e => huC (e ▸ hcC')
    have hbe : b = {u, c, c'} := (eq_of_subset_of_card_le
      (by simp [insert_subset_iff, hu, hcb, hcb']) (by simp [hb3, huc, huc', hcc])).symm
    have hmid : ∀ x ∈ b, x ∈ C → IsMiddleFace K C {x, u} := fun x hx hxC =>
      ⟨hsub _ (by simp [insert_subset_iff, hx, hu]) (by simp),
        fun hC' => huC (hC' (by simp)), x, by simp [hxC]⟩
    have hcap : ∀ x ∈ C, ({x, u} : Finset V) ∩ C = {x} := fun x hxC => by
      ext y
      simp only [mem_inter, mem_insert, mem_singleton]
      exact ⟨fun ⟨hy, hyC⟩ => hy.resolve_right fun e => huC (e ▸ hyC),
        fun hy => ⟨Or.inl hy, hy ▸ hxC⟩⟩
    refine ⟨{c, u}, {c', u}, fun e => hcc ?_, ?_, fun x => ⟨fun ⟨hx, hx2, hxb⟩ => ?_, ?_⟩, ?_⟩
    · have : c ∈ ({c', u} : Finset V) := e ▸ by simp
      simpa [huc.symm] using this
    · rw [hbe]; ext y; simp only [mem_union, mem_insert, mem_singleton]; tauto
    · obtain ⟨d, w, hd, hw, rfl, -⟩ := hx.exists_eq_pair hx2
      simp only [insert_subset_iff, singleton_subset_iff] at hxb
      obtain rfl : w = u := by
        have := hbe.le hxb.2
        simp only [mem_insert, mem_singleton] at this
        rcases this with e | e | e
        exacts [e, absurd (e ▸ hcC) hw, absurd (e ▸ hcC') hw]
      have := hbc.le (mem_inter.2 ⟨hxb.1, hd⟩)
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨hmid c hcb hcC, card_pair huc.symm, by simp [insert_subset_iff, hcb, hu]⟩,
        ⟨hmid c' hcb' hcC', card_pair huc'.symm, by simp [insert_subset_iff, hcb', hu]⟩]
    · rw [hcap c hcC, hcap c' hcC']
      have e₁ := simplexIncidence_square (r := ({c} : Finset V)) (p := u) (q := c')
        (by simpa using huc) (by simpa using hcc.symm) huc'
      have e₂ := simplexIncidence_square (r := ({c'} : Finset V)) (p := u) (q := c)
        (by simpa using huc') (by simpa using hcc) huc
      have e₃ := simplexIncidence_singleton_add hcc
      rw [show insert u ({c} : Finset V) = {c, u} from pair_comm u c,
        show insert c' ({c} : Finset V) = {c, c'} from pair_comm c' c,
        show insert u ({c, c'} : Finset V) = b from hbe.symm] at e₁
      rw [show insert u ({c'} : Finset V) = {c', u} from pair_comm u c',
        show insert u ({c, c'} : Finset V) = b from hbe.symm] at e₂
      linear_combination e₁ + e₂ - simplexIncidence {c, c'} b * e₃

/-- An edge meeting the core lies in exactly two triangles of each tetrahedron above it, on
opposite sides. -/
theorem exists_middle_triangles {t a : Finset V} (ht : t ∈ K) (ht4 : t.card = 4)
    (ha : IsMiddleFace K C a) (ha2 : a.card = 2) (hat : a ⊆ t) :
    ∃ b b', b ≠ b' ∧ b ∩ b' = a ∧
      (∀ x, IsMiddleFace K C x ∧ x.card = 3 ∧ x ⊆ t ∧ a ⊆ x ↔ x = b ∨ x = b') ∧
      sideSign C o t b a + sideSign C o t b' a = 0 := by
  obtain ⟨p, q, hpq, hd⟩ := card_eq_two.1
    (show (t \ a).card = 2 by rw [card_sdiff_of_subset hat, ht4, ha2])
  obtain ⟨hpt, hpa⟩ := mem_sdiff.1 (hd.ge (mem_insert_self p {q}))
  obtain ⟨hqt, hqa⟩ := mem_sdiff.1 (hd.ge (mem_insert_of_mem (mem_singleton_self q)))
  have hte : t = insert p (insert q a) :=
    (sdiff_union_of_subset hat).symm.trans (by rw [hd, insert_union, singleton_union])
  have hmid : ∀ r ∈ t, r ∉ a → IsMiddleFace K C (insert r a) := fun r hr _ =>
    ha.of_subset
      (h.mem_of_subset t ht _ (insert_subset hr hat) (insert_nonempty r a)) (subset_insert r a)
  refine ⟨insert p a, insert q a, fun e => ?_, ?_,
    fun x => ⟨fun ⟨_, hx3, hxt, hax⟩ => ?_, ?_⟩, ?_⟩
  · exact (mem_insert.1 (e ▸ mem_insert_self p a)).elim hpq hpa
  · ext y
    simp only [mem_inter, mem_insert]
    exact ⟨fun ⟨h₁, h₂⟩ => h₁.elim
        (fun e => h₂.elim (fun e' => absurd (e.symm.trans e') hpq) id) id,
      fun hy => ⟨Or.inr hy, Or.inr hy⟩⟩
  · obtain ⟨r, hrx, hra⟩ := exists_of_ssubset
      (hax.ssubset_of_ne fun e => by rw [e, hx3] at ha2; omega)
    have hx : x = insert r a := (eq_of_subset_of_card_le (insert_subset hrx hax)
      (by rw [card_insert_of_notMem hra, ha2, hx3])).symm
    have := hd.le (mem_sdiff.2 ⟨hxt hrx, hra⟩)
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    exacts [Or.inl hx, Or.inr hx]
  · rintro (rfl | rfl)
    exacts [⟨hmid p hpt hpa, by rw [card_insert_of_notMem hpa, ha2], insert_subset hpt hat,
        subset_insert p a⟩,
      ⟨hmid q hqt hqa, by rw [card_insert_of_notMem hqa, ha2], insert_subset hqt hat,
        subset_insert q a⟩]
  · simp only [sideSign, hte]
    linear_combination o (insert p (insert q a)) * simplexIncidence (a ∩ C) a *
      simplexIncidence_square hpa hqa hpq

omit [Fintype V] in
/-- A side is a unit. -/
theorem isUnit_sideSign {t b a : Finset V} (ht : t ∈ K) (ht4 : t.card = 4) (hb3 : b.card = 3)
    (hbt : b ⊆ t) (ha : IsMiddleFace K C a) (ha2 : a.card = 2) (hab : a ⊆ b) :
    IsUnit (sideSign C o t b a) := by
  have key : ∀ r s : Finset V, r ⊆ s → s.card = r.card + 1 → IsUnit (simplexIncidence r s) :=
    fun r s hrs hc => by
      obtain ⟨p, hp⟩ := card_eq_one.1
        (show (s \ r).card = 1 by rw [card_sdiff_of_subset hrs, hc]; omega)
      have hpr : p ∉ r := (mem_sdiff.1 (hp.ge (mem_singleton_self p))).2
      rw [show s = insert p r from (sdiff_union_of_subset hrs).symm.trans
        (by rw [hp, singleton_union])]
      exact IsUnit.of_mul_eq_one _ (simplexIncidence_insert_mul_self hpr)
  obtain ⟨c, u, -, -, -, hc⟩ := ha.exists_eq_pair ha2
  exact ((h.isUnit_sign t ht ht4).mul (key b t hbt (by omega))).mul
    ((key a b hab (by omega)).mul (key _ a inter_subset_left (by rw [hc]; simp [ha2])))

omit [Fintype V] in
/-- The side of an edge changes across each triangle. -/
theorem sideSign_opposite {t t' b : Finset V} (ht : t ∈ K) (ht4 : t.card = 4) (ht' : t' ∈ K)
    (ht4' : t'.card = 4) (hne : t ≠ t') (hb : b ∈ K) (hb3 : b.card = 3) (hbt : b ⊆ t)
    (hbt' : b ⊆ t') (a : Finset V) : sideSign C o t' b a = -sideSign C o t b a := by
  obtain ⟨u, u', -, hu, hsum⟩ := h.exists_opposite b hb hb3
  have : simplexIncidence b t * o t + simplexIncidence b t' * o t' = 0 := by
    rcases (hu t).1 ⟨ht, ht4, hbt⟩ with rfl | rfl <;>
      rcases (hu t').1 ⟨ht', ht4', hbt'⟩ with rfl | rfl
    exacts [absurd rfl hne, hsum, by linear_combination hsum, absurd rfl hne]
  simp only [sideSign]
  linear_combination (simplexIncidence a b * simplexIncidence (a ∩ C) a) * this

end IsCoreComplex

end Canon

end
