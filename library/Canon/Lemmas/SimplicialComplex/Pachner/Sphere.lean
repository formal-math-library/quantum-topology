/-
Stellar equivalence and bistellar moves on complexes with spherical links.
-/
import Canon.Lemmas.SimplicialComplex.Pachner.Shelling

/-!
# Stellar equivalence gives bistellar moves when the links are spheres

`Pachner.IsSphere d L` says that `L` comes from the boundary of a simplex on `d + 1` vertices by
bistellar moves and renamings. In a complex with such links, starring any face is a chain of
bistellar moves, by induction on the dimension of the link and on the chain that makes it a
sphere.

* `Pachner.IsSphere.hasSphereLinks`: vertex links of spheres are spheres.
* `Pachner.IsJoinLink.chain`: starring a face whose link is a join of boundaries of simplices
  with a sphere.
* `Pachner.Chain.chain_of_hasSphereLinks`: a chain of exchanges from a complex with spherical
  links can be replaced by a chain of bistellar moves.
-/

open Finset

namespace Pachner

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- The boundary of a simplex is a finite complex. -/
theorem isFiniteComplex_boundary {A : Finset V} (hA : A.Nonempty) :
    IsFiniteComplex (boundary A) where
  empty_mem := hA.empty_ssubset
  mem_of_subset hs hts := hts.trans_ssubset hs
  bounded := ⟨A, fun _ ht => ht.subset⟩

/-- `L` is reached from the boundary of a simplex on `d + 1` vertices by bistellar moves on
`d + 1` vertices and renamings. -/
def IsSphere (d : ℕ) (L : Set (Finset V)) : Prop :=
  ∃ Δ : Finset V, Δ.card = d + 1 ∧ Chain (some d) (boundary Δ) L

/-- The link of each vertex is a sphere of one dimension less. -/
def HasSphereLinks (D : ℕ) (K : Set (Finset V)) : Prop :=
  ∀ x, {x} ∈ K → IsSphere (D - 1) (link K {x})

/-- The link in a renamed complex. -/
theorem link_rename (π : Equiv.Perm V) (K : Set (Finset V)) (X : Finset V) :
    link (rename π K) (X.image π) = rename π (link K X) := by
  ext t
  obtain ⟨t, rfl⟩ : ∃ s : Finset V, s.image π = t :=
    ⟨t.image π.symm, by rw [image_image, Equiv.self_comp_symm, image_id]⟩
  have hinj := image_injective π.injective
  simp only [mem_link, rename, disjoint_image π.injective, ← image_union, hinj.mem_set_image]

/-- An exchange of a vertex for a new one is a renaming. -/
theorem exchange_singleton_singleton {L : Set (Finset V)} (hL : IsFiniteComplex L) {x a : V}
    (ha : ∀ t ∈ L, a ∉ t) (hxa : x ≠ a) :
    exchange L {x} {a} = rename (Equiv.swap x a) L := by
  have himg : ∀ s : Finset V, a ∉ s →
      s.image (Equiv.swap x a) = if x ∈ s then insert a (s.erase x) else s := by
    intro s has
    ext y
    rw [mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hza : z ≠ a := fun e => has (e ▸ hz)
      obtain rfl | hzx := eq_or_ne z x
      · simp [hz]
      · rw [Equiv.swap_apply_of_ne_of_ne hzx hza]
        split_ifs <;> simp [hz, hzx]
    · intro hy
      refine ⟨Equiv.swap x a y, ?_, Equiv.swap_apply_self x a y⟩
      split_ifs at hy with hxs
      · rcases mem_insert.1 hy with rfl | hy
        · rwa [Equiv.swap_apply_right]
        · obtain ⟨hyx, hy⟩ := mem_erase.1 hy
          rwa [Equiv.swap_apply_of_ne_of_ne hyx fun e : y = a => has (e ▸ hy)]
      · rwa [Equiv.swap_apply_of_ne_of_ne (fun e : y = x => hxs (e ▸ hy))
          fun e : y = a => has (e ▸ hy)]
  ext t
  rw [mem_exchange, singleton_subset_iff]
  constructor
  · rintro ⟨hxt, ht | ht⟩
    · exact ⟨t, ht, by simp [himg t (ha t ht), hxt]⟩
    · by_cases hat : a ∈ t
      · refine ⟨_, ht, (himg _ (ha _ ht)).trans ?_⟩
        rw [if_pos (mem_union_left _ (mem_singleton_self x))]
        grind
      · have htL : t ∈ L := hL.mem_of_subset ht fun y hy => mem_union_right _
          (mem_sdiff.2 ⟨hy, fun e => hat (mem_singleton.1 e ▸ hy)⟩)
        exact ⟨t, htL, by simp [himg t (ha t htL), hxt]⟩
  · rintro ⟨s, hs, rfl⟩
    have has := ha s hs
    show x ∉ s.image (Equiv.swap x a) ∧ _
    rw [himg s has]
    split_ifs with hxs
    · refine ⟨by simp [hxa], Or.inr (hL.mem_of_subset hs ?_)⟩
      intro y hy
      simp only [himg s has, if_pos hxs, mem_union, mem_singleton, mem_sdiff, mem_insert,
        mem_erase] at hy
      rcases hy with rfl | ⟨rfl | ⟨-, hy⟩, hy'⟩
      · exact hxs
      · exact absurd rfl hy'
      · exact hy
    · refine ⟨hxs, Or.inl ?_⟩
      simpa [himg s has, if_neg hxs] using hs

namespace IsSphere

variable {d : ℕ} {L : Set (Finset V)}

/-- A sphere is a finite complex. -/
theorem isFiniteComplex (h : IsSphere d L) : IsFiniteComplex L := by
  obtain ⟨Δ, hΔ, hch⟩ := h
  exact hch.isFiniteComplex (isFiniteComplex_boundary (card_pos.1 (by omega)))

/-- A face of a sphere has at most as many vertices as a facet. -/
theorem card_le (h : IsSphere d L) {t : Finset V} (ht : t ∈ L) : t.card ≤ d := by
  obtain ⟨Δ, hΔ, hch⟩ := h
  induction hch generalizing t with
  | refl =>
    have := card_lt_card (show t ⊂ Δ from ht)
    omega
  | tail _ hstep ih =>
    obtain ⟨hK, ⟨A, Q, hAQ, hadm, rfl⟩ | ⟨π, rfl⟩⟩ := hstep
    · obtain ⟨hA, hm | hm⟩ := ht
      · exact ih hm
      obtain ⟨hcard, hempty⟩ := hadm d rfl
      have hw := hempty ((t \ A) \ Q) (disjoint_sdiff.mono_right sdiff_subset) disjoint_sdiff
        (hK.mem_of_subset hm (union_subset_union_right
          (sdiff_subset_sdiff sdiff_subset subset_rfl)))
      have hss : t ⊂ A ∪ Q := by
        refine ⟨fun x hx => ?_, fun hs => hA (subset_union_left.trans hs)⟩
        by_contra hn
        rw [mem_union, not_or] at hn
        exact notMem_empty x (hw ▸ mem_sdiff.2 ⟨mem_sdiff.2 ⟨hx, hn.1⟩, hn.2⟩)
      have := card_lt_card hss
      rw [card_union_of_disjoint hAQ.disjoint] at this
      omega
    · obtain ⟨s, hs, rfl⟩ := ht
      exact card_image_le.trans (ih hs)

/-- Renamed spheres are spheres. -/
theorem rename (h : IsSphere d L) (π : Equiv.Perm V) : IsSphere d (rename π L) := by
  have hL := h.isFiniteComplex
  obtain ⟨Δ, hΔ, hch⟩ := h
  exact ⟨Δ, hΔ, hch.trans (Chain.of_rename hL π)⟩

end IsSphere

/-- The boundary of a simplex is a sphere. -/
theorem isSphere_boundary {d : ℕ} {Δ : Finset V} (h : Δ.card = d + 1) :
    IsSphere d (boundary Δ) :=
  ⟨Δ, h, .refl⟩

/-- A step of bistellar moves keeps spherical links. -/
theorem Step.hasSphereLinks {D : ℕ} {K L : Set (Finset V)} (h : Step (some D) K L)
    (hK : HasSphereLinks D K) : HasSphereLinks D L := by
  obtain ⟨hfin, ⟨A, Q, hAQ, hadm, rfl⟩ | ⟨π, rfl⟩⟩ := h
  · obtain ⟨hcard, hempty⟩ := hadm D rfl
    intro x hx
    have hA : ¬A ⊆ {x} := hx.1
    by_cases hQ : Q ⊆ {x}
    · have hQx : Q = {x} := (subset_singleton_iff.1 hQ).resolve_left hAQ.nonempty_right.ne_empty
      refine ⟨A, ?_, ?_⟩
      · rw [hQx, card_singleton] at hcard
        have := hAQ.nonempty_left.card_pos
        omega
      suffices e : link (exchange K A Q) {x} = boundary A from e ▸ .refl
      ext t
      rw [mem_link_exchange_of_subset hAQ hfin hQ, hQx, sdiff_self, bot_eq_empty, union_empty, mem_boundary]
      have hxA : x ∉ A := fun hxA => disjoint_left.1 hAQ.disjoint hxA (hQx ▸ mem_singleton_self x)
      constructor
      · rintro ⟨hxt, hAt, hm⟩
        have hw := hempty (t \ A) disjoint_sdiff (hQx ▸ hxt.mono_right sdiff_subset)
          (by rwa [union_sdiff_self_eq_union])
        exact ⟨sdiff_eq_empty_iff_subset.1 hw, fun hs => hAt (hs.trans subset_union_right)⟩
      · rintro ⟨htA, hAt⟩
        refine ⟨disjoint_singleton_left.2 fun h => hxA (htA h), fun hs => hAt fun y hy => ?_, ?_⟩
        · exact (mem_union.1 (hs hy)).resolve_left fun h => hxA (mem_singleton.1 h ▸ hy)
        · rw [union_eq_left.2 htA]
          exact hAQ.mem
    by_cases hm : {x} ∪ A ∈ K
    · have hxAQ : x ∈ A ∪ Q := by
        by_contra hn
        rw [mem_union, not_or] at hn
        exact singleton_ne_empty x (hempty {x} (disjoint_singleton_right.2 hn.1)
          (disjoint_singleton_right.2 hn.2) (union_comm A {x} ▸ hm))
      obtain ⟨Δ, hΔ, hch⟩ := hK x (hfin.mem_of_subset hm subset_union_left)
      rw [link_exchange hAQ hfin hQ]
      refine ⟨Δ, hΔ, hch.trans (Chain.of_exchange (hfin.link (hfin.mem_of_subset hm
        subset_union_left)) (hAQ.link hA hQ hm hfin) fun d hd => ?_)⟩
      obtain rfl := Option.mem_some.1 hd
      refine ⟨?_, fun w hAw hQw hw => ?_⟩
      · have h1 : (A \ {x}).card + (Q \ {x}).card = D := by
          rcases mem_union.1 hxAQ with hxA | hxQ
          · rw [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, card_erase_of_mem hxA,
              erase_eq_of_notMem (disjoint_left.1 hAQ.disjoint hxA)]
            have := card_pos.2 ⟨x, hxA⟩
            omega
          · rw [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, card_erase_of_mem hxQ,
              erase_eq_of_notMem (disjoint_right.1 hAQ.disjoint hxQ)]
            have := card_pos.2 ⟨x, hxQ⟩
            omega
        have := (sdiff_nonempty.2 hA).card_pos
        omega
      · have hxw : x ∉ w := fun hxw =>
          disjoint_singleton_left.1 hw.1 (mem_union_right _ hxw)
        refine hempty w (disjoint_left.2 fun y hy hyw => ?_)
          (disjoint_left.2 fun y hy hyw => ?_) (hfin.mem_of_subset hw.2 ?_)
        · exact disjoint_left.1 hAw (mem_sdiff.2 ⟨hy, fun e => hxw (mem_singleton.1 e ▸ hyw)⟩) hyw
        · exact disjoint_left.1 hQw (mem_sdiff.2 ⟨hy, fun e => hxw (mem_singleton.1 e ▸ hyw)⟩) hyw
        · rw [← union_assoc, union_sdiff_self_eq_union]
          exact union_subset_union_left subset_union_right
    · rw [link_exchange_of_not_mem hAQ hfin hQ hm]
      refine hK x (hx.2.elim id fun h => absurd ?_ hm)
      rw [union_comm]
      exact hAQ.union_mem' hQ h
  · intro x hx
    obtain ⟨y, rfl⟩ := π.surjective x
    have hy : {y} ∈ K := by
      rwa [Pachner.rename, ← image_singleton, (image_injective π.injective).mem_set_image] at hx
    rw [← image_singleton, link_rename]
    exact (hK y hy).rename π

/-- Chains of bistellar moves keep spherical links. -/
theorem Chain.hasSphereLinks {D : ℕ} {K L : Set (Finset V)} (h : Chain (some D) K L)
    (hK : HasSphereLinks D K) : HasSphereLinks D L := by
  induction h with
  | refl => exact hK
  | tail _ hstep ih => exact hstep.hasSphereLinks ih

/-- Vertex links of spheres are spheres. -/
theorem IsSphere.hasSphereLinks {d : ℕ} {L : Set (Finset V)} (h : IsSphere d L) :
    HasSphereLinks d L := by
  obtain ⟨Δ, hΔ, hch⟩ := h
  refine hch.hasSphereLinks fun x hx => ?_
  have hxΔ : x ∈ Δ := singleton_subset_iff.1 hx.subset
  have hd : 0 < d := by
    have := card_lt_card (show {x} ⊂ Δ from hx)
    rw [card_singleton] at this
    omega
  refine ⟨Δ.erase x, by rw [card_erase_of_mem hxΔ]; omega, ?_⟩
  suffices e : link (boundary Δ) {x} = boundary (Δ.erase x) from e ▸ .refl
  ext t
  rw [mem_link, mem_boundary, mem_boundary, disjoint_singleton_left]
  grind

/-- The links of all nonempty faces are spheres. -/
theorem HasSphereLinks.isSphere_link {D : ℕ} {K : Set (Finset V)} (h : HasSphereLinks D K)
    (hK : IsFiniteComplex K) (hD : 0 < D) {X : Finset V} (hX : X.Nonempty) (hXK : X ∈ K) :
    X.card ≤ D ∧ IsSphere (D - X.card) (Pachner.link K X) := by
  induction hX using Finset.Nonempty.cons_induction with
  | singleton x =>
    exact ⟨(card_singleton x).le.trans hD, by rw [card_singleton]; exact h x hXK⟩
  | cons y s hys hs ih =>
    rw [cons_eq_insert] at hXK ⊢
    obtain ⟨hle, hsph⟩ := ih (hK.mem_of_subset hXK (subset_insert _ _))
    have hy : {y} ∈ Pachner.link K s :=
      ⟨disjoint_singleton_right.2 hys, by rwa [union_comm, ← insert_eq]⟩
    have h1 := hsph.card_le hy
    rw [card_singleton] at h1
    rw [card_insert_of_notMem hys]
    refine ⟨by omega, ?_⟩
    have h2 := hsph.hasSphereLinks y hy
    rw [link_link K (disjoint_singleton_right.2 hys), union_comm, ← insert_eq] at h2
    rwa [Nat.sub_add_eq]

/-- An exchange whose link is a join of boundaries of simplices is a chain of bistellar moves. -/
theorem IsExchange.chain_of_join [Infinite V] {K : Set (Finset V)} {A Q : Finset V}
    (h : IsExchange K A Q) (hK : IsFiniteComplex K) {P : Finset (Finset V)}
    (hdisj : (P : Set (Finset V)).PairwiseDisjoint id) (hAP : Disjoint A (P.biUnion id))
    (hQP : Disjoint Q (P.biUnion id)) {D : ℕ}
    (hcard : A.card + Q.card + (P.biUnion id).card = D + P.card + 1)
    (hlink : ∀ w, Disjoint A w → Disjoint Q w →
      (A ∪ w ∈ K ↔ w ⊆ P.biUnion id ∧ ∀ p ∈ P, ¬p ⊆ w)) :
    Chain (some D) K (exchange K A Q) := by
  set U := P.biUnion id
  obtain ⟨a, haS, ha⟩ := hK.exists_fresh (A ∪ Q ∪ U)
  simp only [mem_union, not_or] at haS
  obtain ⟨⟨haA, haQ⟩, haU⟩ := haS
  have hK' := hK.exchange h.nonempty_left Q
  have hpU : ∀ p ∈ P, p ⊆ U := fun p hp => subset_biUnion_of_mem id hp
  have hins : ∀ {B : Finset V}, B.Nonempty → Disjoint B U →
      B ∉ P ∧ (insert B P : Set (Finset V)).PairwiseDisjoint id := by
    intro B hB hBU
    have hBP : B ∉ P := fun hp => hB.ne_empty (disjoint_self.1 (hBU.mono_right (hpU B hp)))
    refine ⟨hBP, ?_⟩
    exact hdisj.insert fun p hp _ => hBU.mono_right (hpU p hp)
  have hsdiff : ∀ {B t : Finset V}, Disjoint B U → (∀ p ∈ P, ¬p ⊆ t \ B) →
      ∀ p ∈ P, ¬p ⊆ t := fun hBU hp p hpP hs =>
    hp p hpP (subset_sdiff.2 ⟨hs, (hBU.mono_right (hpU p hpP)).symm⟩)
  obtain ⟨hQnP, hQdisj⟩ := hins h.nonempty_right hQP
  obtain ⟨hAnP, hAdisj⟩ := hins h.nonempty_left hAP
  have h1 : Chain (some D) K (exchange K A {a}) := by
    refine chain_exchange_singleton_of_join hK h.nonempty_left (P := insert Q P)
      (by rwa [coe_insert]) ?_ ?_ (fun t ht => ?_) ha ?_ <;>
      simp only [biUnion_insert, id]
    · exact disjoint_union_right.2 ⟨h.disjoint, hAP⟩
    · rw [card_union_of_disjoint hQP, card_insert_of_notMem hQnP]
      omega
    · rw [h.union_mem_iff hK ht, hlink _ (ht.mono_right sdiff_subset) disjoint_sdiff,
        forall_mem_insert]
      constructor
      · rintro ⟨hQ, hsub, hp⟩
        exact ⟨sdiff_le_iff.1 hsub, hQ, hsdiff hQP hp⟩
      · rintro ⟨hsub, hQ, hp⟩
        exact ⟨hQ, sdiff_le_iff.2 hsub, fun p hpP hs => hp p hpP (hs.trans sdiff_subset)⟩
    · simp only [mem_union, not_or]
      exact ⟨haA, haQ, haU⟩
  have ha' : ∀ t ∈ exchange K A Q, a ∉ t := fun t ht hat => ht.2.elim (ha t · hat) fun hm =>
    ha _ hm (mem_union_right _ (mem_sdiff.2 ⟨hat, haQ⟩))
  have h2 : Chain (some D) (exchange K A Q) (exchange (exchange K A Q) Q {a}) := by
    refine chain_exchange_singleton_of_join hK' h.nonempty_right (P := insert A P)
      (by rwa [coe_insert]) ?_ ?_ (fun t ht => ?_) ha' ?_ <;>
      simp only [biUnion_insert, id]
    · exact disjoint_union_right.2 ⟨h.disjoint.symm, hQP⟩
    · rw [card_union_of_disjoint hAP, card_insert_of_notMem hAnP]
      omega
    · rw [h.union_mem_exchange_iff hK ht, ← union_sdiff_self_eq_union,
        hlink _ disjoint_sdiff (ht.mono_right sdiff_subset), forall_mem_insert]
      constructor
      · rintro ⟨hA, hsub, hp⟩
        exact ⟨sdiff_le_iff.1 hsub, hA, hsdiff hAP hp⟩
      · rintro ⟨hsub, hA, hp⟩
        exact ⟨hA, sdiff_le_iff.2 hsub, fun p hpP hs => hp p hpP (hs.trans sdiff_subset)⟩
    · simp only [mem_union, not_or]
      exact ⟨haQ, haA, haU⟩
  rw [h.exchange_singleton hK haA haQ] at h2
  exact h1.trans h2.symm

/-- Sets that agree on the vertices of the simplices in `P` contain the same of them. -/
theorem forall_not_subset_congr {P : Finset (Finset V)} {s t : Finset V}
    (hs : ∀ x ∈ P.biUnion id, (x ∈ s ↔ x ∈ t)) :
    (∀ p ∈ P, ¬p ⊆ s) ↔ ∀ p ∈ P, ¬p ⊆ t := by
  refine forall₂_congr fun p hp => not_congr ⟨fun hps x hx => ?_, fun hps x hx => ?_⟩
  · exact (hs x (subset_biUnion_of_mem id hp hx)).1 (hps hx)
  · exact (hs x (subset_biUnion_of_mem id hp hx)).2 (hps hx)

/-- The link of `B` in `K` is the join of the boundaries of the simplices in `P` with `L`, of a
dimension that makes `d` vertices of `L` complete a facet of `D` vertices. -/
structure IsJoinLink (K : Set (Finset V)) (B : Finset V) (P : Finset (Finset V))
    (L : Set (Finset V)) (D d : ℕ) : Prop where
  /-- The ambient complex is finite. -/
  isFiniteComplex : IsFiniteComplex K
  /-- The face is nonempty. -/
  nonempty : B.Nonempty
  /-- The simplices are nonempty. -/
  nonempty_of_mem : ∀ p ∈ P, p.Nonempty
  /-- The simplices are disjoint. -/
  pairwiseDisjoint : (P : Set (Finset V)).PairwiseDisjoint id
  /-- They are disjoint from the face. -/
  disjoint : Disjoint B (P.biUnion id)
  /-- So is the last factor. -/
  disjoint_factor : ∀ t ∈ L, Disjoint (B ∪ P.biUnion id) t
  /-- The numbers of vertices. -/
  card : B.card + (P.biUnion id).card + d = D + P.card
  /-- The link. -/
  mem_iff : ∀ t, Disjoint B t → (B ∪ t ∈ K ↔ (∀ p ∈ P, ¬p ⊆ t) ∧ t \ P.biUnion id ∈ L)

namespace IsJoinLink

variable {K : Set (Finset V)} {B : Finset V} {P : Finset (Finset V)} {L : Set (Finset V)}
  {D d : ℕ}

/-- A face of the last factor makes a face with `B`. -/
theorem union_mem (h : IsJoinLink K B P L D d) {t : Finset V} (ht : t ∈ L) : B ∪ t ∈ K := by
  have hd := h.disjoint_factor t ht
  rw [disjoint_union_left] at hd
  refine (h.mem_iff t hd.1).2 ⟨fun p hp hs => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := h.nonempty_of_mem p hp
    exact disjoint_left.1 hd.2 (subset_biUnion_of_mem id hp hx) (hs hx)
  · rwa [sdiff_eq_self_of_disjoint hd.2.symm]

/-- In a complex with spherical links, every face is such a face. -/
theorem of_isSphere_link (hK : IsFiniteComplex K) (hB : B.Nonempty) (hBD : B.card ≤ D) :
    IsJoinLink K B ∅ (link K B) D (D - B.card) where
  isFiniteComplex := hK
  nonempty := hB
  nonempty_of_mem := by simp
  pairwiseDisjoint := by simp
  disjoint := by simp
  disjoint_factor t ht := by simpa using ht.1
  card := by simp only [biUnion_empty, card_empty]; omega
  mem_iff t ht := by simp [mem_link, ht]

/-- The link of `B` with a vertex of the last factor added. -/
theorem insert_vertex (h : IsJoinLink K B P L D d) {x : V} (hx : {x} ∈ L) (hd : 0 < d) :
    IsJoinLink K (insert x B) P (Pachner.link L {x}) D (d - 1) := by
  have hxd := h.disjoint_factor _ hx
  rw [disjoint_singleton_right, mem_union, not_or] at hxd
  refine ⟨h.isFiniteComplex, insert_nonempty _ _, h.nonempty_of_mem, h.pairwiseDisjoint,
    disjoint_insert_left.2 ⟨hxd.2, h.disjoint⟩, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · obtain ⟨hxt, hm⟩ := ht
    have := (h.disjoint_factor _ hm).mono_right subset_union_right
    rw [insert_union, disjoint_insert_left]
    exact ⟨disjoint_singleton_left.1 hxt, this⟩
  · rw [card_insert_of_notMem hxd.1]
    have := h.card
    omega
  · rw [disjoint_insert_left] at ht
    have e : insert x B ∪ t = B ∪ insert x t := by rw [insert_union, union_insert]
    rw [e, h.mem_iff _ (disjoint_insert_right.2 ⟨hxd.1, ht.2⟩),
      forall_not_subset_congr (P := P) (s := insert x t) (t := t) fun y hy => by
        rw [mem_insert, or_iff_right]
        rintro rfl
        exact hxd.2 hy,
      insert_sdiff_of_notMem _ hxd.2, mem_link, disjoint_singleton_left, ← insert_eq]
    simp [ht.1]

/-- The link of `b` with a vertex of the last factor, after starring `B` at `b`. -/
theorem insert_star (h : IsJoinLink K B P L D d) {x b : V} (hx : {x} ∈ L) (hd : 0 < d)
    (hb : ∀ t ∈ K, b ∉ t) (hbU : b ∉ B ∪ P.biUnion id) :
    IsJoinLink (exchange K B {b}) {b, x} (insert B P) (Pachner.link L {x}) D (d - 1) := by
  rw [mem_union, not_or] at hbU
  have hxd := h.disjoint_factor _ hx
  rw [disjoint_singleton_right, mem_union, not_or] at hxd
  have hbx : b ≠ x := fun e : b = x =>
    hb _ (h.union_mem hx) (mem_union_right _ (mem_singleton.2 e))
  have hpB : ∀ p ∈ P, Disjoint B p := fun p hp =>
    h.disjoint.mono_right (subset_biUnion_of_mem id hp)
  have hBP : B ∉ P := fun hp => h.nonempty.ne_empty (disjoint_self.1 (hpB B hp))
  refine
    { isFiniteComplex := h.isFiniteComplex.exchange h.nonempty _
      nonempty := insert_nonempty _ _
      nonempty_of_mem := ?_
      pairwiseDisjoint := ?_
      disjoint := ?_
      disjoint_factor := fun t ht => ?_
      card := ?_
      mem_iff := fun t ht => ?_ } <;> (try simp only [biUnion_insert, id])
  · exact forall_mem_insert _ _ _ |>.2 ⟨h.nonempty, h.nonempty_of_mem⟩
  · rw [coe_insert]
    exact h.pairwiseDisjoint.insert fun p hp _ => hpB p hp
  · simp only [disjoint_insert_left, disjoint_singleton_left, mem_union, not_or]
    exact ⟨hbU, hxd⟩
  · obtain ⟨hxt, hm⟩ := ht
    have hdis := (h.disjoint_factor _ hm).mono_right subset_union_right
    simp only [disjoint_union_left, disjoint_insert_left, disjoint_singleton_left] at hdis hxt ⊢
    exact ⟨⟨fun hbt => hb _ (h.union_mem hm) (mem_union_right _ (mem_union_right _ hbt)), hxt⟩,
      hdis.1, hdis.2⟩
  · rw [card_pair hbx, card_union_of_disjoint h.disjoint, card_insert_of_notMem hBP]
    have := h.card
    omega
  · simp only [disjoint_insert_left, disjoint_singleton_left] at ht
    obtain ⟨hbt, hxt⟩ := ht
    have hnK : {b, x} ∪ t ∉ K := fun hm => hb _ hm (mem_union_left _ (mem_insert_self _ _))
    have e : B ∪ ({b, x} ∪ t) \ {b} = insert x B ∪ t \ B := by
      ext y
      simp only [mem_union, mem_sdiff, mem_insert, mem_singleton]
      obtain rfl | hy := eq_or_ne y b
      · simp [hbU.1, hbx, hbt]
      · by_cases hyB : y ∈ B <;> simp [hy, hyB]
    have e1 : B ⊆ {b, x} ∪ t ↔ B ⊆ t := by
      refine ⟨fun hs y hy => ?_, fun hs => hs.trans subset_union_right⟩
      refine (mem_union.1 (hs hy)).resolve_left fun hy' => ?_
      rcases mem_insert.1 hy' with rfl | hy'
      · exact hbU.1 hy
      · exact hxd.1 (mem_singleton.1 hy' ▸ hy)
    rw [mem_exchange, e, e1, (h.insert_vertex hx hd).mem_iff (t \ B)
      (disjoint_insert_left.2 ⟨fun hm => hxt (mem_sdiff.1 hm).1, disjoint_sdiff⟩),
      Finset.sdiff_sdiff_left', forall_mem_insert, forall_not_subset_congr (P := P) (s := t \ B) (t := t)
        fun y hy => by
          rw [mem_sdiff, and_iff_left (disjoint_right.1 h.disjoint hy)]]
    simp only [hnK, false_or, and_assoc]
    rw [show t \ B ∩ (t \ P.biUnion id) = t \ (B ∪ P.biUnion id) from (sdiff_union_distrib ..).symm]

/-- The join link after exchanging a vertex of the last factor for a new one. -/
theorem exchange_vertex (h : IsJoinLink K B P L D d) {x a : V}
    (hx : {x} ∈ L) (hK : insert x B ∈ K) (ha : ∀ t ∈ K, a ∉ t)
    (haU : a ∉ B ∪ P.biUnion id) :
    IsJoinLink (exchange K (insert x B) {a}) B P (exchange L {x} {a}) D d := by
  rw [mem_union, not_or] at haU
  have hxd := h.disjoint_factor _ hx
  rw [disjoint_singleton_right, mem_union, not_or] at hxd
  refine ⟨h.isFiniteComplex.exchange (insert_nonempty _ _) _, h.nonempty, h.nonempty_of_mem,
    h.pairwiseDisjoint, h.disjoint, fun t ht => ?_, h.card, fun t ht => ?_⟩
  · rw [disjoint_right]
    intro y hy hyU
    rcases ht.2 with hm | hm
    · exact disjoint_left.1 (h.disjoint_factor t hm) hyU hy
    · refine disjoint_left.1 (h.disjoint_factor _ hm) hyU
        (mem_union_right _ (mem_sdiff.2 ⟨hy, fun e => ?_⟩))
      rcases mem_union.1 (mem_singleton.1 e ▸ hyU : a ∈ _) with h' | h'
      · exact haU.1 h'
      · exact haU.2 h'
  · have hex := isExchange_singleton (insert_nonempty x B) hK ha
    have hQB : ¬{a} ⊆ B := fun hs => haU.1 (singleton_subset_iff.1 hs)
    have el : ∀ {s}, Disjoint B s → (B ∪ s ∈ exchange K (insert x B) {a} ↔
        s ∈ exchange (Pachner.link K B) (insert x B \ B) ({a} \ B)) := by
      intro s hs
      rw [← link_exchange hex h.isFiniteComplex hQB, mem_link, and_iff_right hs]
    have e1 : insert x B \ B = {x} := by
      rw [insert_sdiff_of_notMem _ hxd.1, sdiff_self, bot_eq_empty, insert_empty]
    have e2 : {a} \ B = {a} := by
      rw [sdiff_eq_self_of_disjoint (disjoint_singleton_left.2 haU.1)]
    rw [el ht, e1, e2, mem_exchange, mem_exchange, mem_link, mem_link]
    have hd2 : Disjoint B ({x} ∪ t \ {a}) :=
      disjoint_union_right.2 ⟨disjoint_singleton_right.2 hxd.1, ht.mono_right sdiff_subset⟩
    simp only [ht, hd2, true_and, h.mem_iff t ht, h.mem_iff _ hd2, singleton_subset_iff]
    rw [forall_not_subset_congr (P := P) (s := {x} ∪ t \ {a}) (t := t) fun y hy => ?_]
    · have e3 : ({x} ∪ t \ {a}) \ P.biUnion id = {x} ∪ (t \ P.biUnion id) \ {a} := by
        rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint (disjoint_singleton_left.2 hxd.2),
          sdiff_right_comm]
      have e4 : x ∈ t \ P.biUnion id ↔ x ∈ t := by simp [hxd.2]
      rw [e3, e4]
      tauto
    · simp only [mem_union, mem_sdiff, mem_singleton]
      constructor
      · rintro (rfl | h')
        · exact absurd hy hxd.2
        · exact h'.1
      · exact fun h' => Or.inr ⟨h', fun e => haU.2 (e ▸ hy)⟩

end IsJoinLink

/-- Starring a face whose link is a join of boundaries with a sphere of dimension less than
`d` is a chain of bistellar moves. -/
def ChainOfJoinLink (V : Type*) [DecidableEq V] (d : ℕ) : Prop :=
  ∀ d' < d, ∀ (K : Set (Finset V)) (B : Finset V) (P : Finset (Finset V))
    (L : Set (Finset V)) (D : ℕ) (b : V), IsJoinLink K B P L D d' → IsSphere d' L →
    (∀ t ∈ K, b ∉ t) → b ∉ B ∪ P.biUnion id → Chain (some D) K (exchange K B {b})

/-- By starring edges from `B` the vertices of the last factor can be made new, so that among
them there are no faces but its own. -/
theorem exists_chain_insulated [Infinite V] {d : ℕ} (IH : ChainOfJoinLink V d) {B : Finset V}
    {P : Finset (Finset V)} {D : ℕ} {b : V} (hbU : b ∉ B ∪ P.biUnion id) (S : Finset V) :
    ∀ (K L : Set (Finset V)) (N : Finset V), IsJoinLink K B P L D d → IsSphere d L →
      (∀ t ∈ K, b ∉ t) → (∀ x, {x} ∈ L → x ∈ S ∨ x ∈ N) →
      (∀ t ∈ K, (t ∩ N).Nonempty → ∀ s ⊆ t, ↑s ⊆ vertexSet L → s ∈ L) →
      ∃ (K' : Set (Finset V)) (π : Equiv.Perm V), Chain (some D) K K' ∧
        Chain (some D) (exchange K B {b}) (exchange K' B {b}) ∧
        IsJoinLink K' B P (rename π L) D d ∧ (∀ t ∈ K', b ∉ t) ∧
        ∀ t ∈ K', ↑t ⊆ vertexSet (rename π L) → t ∈ rename π L := by
  induction S using Finset.induction_on with
  | empty =>
    intro K L N hj hL hb hcov hinv
    refine ⟨K, Equiv.refl V, .refl, .refl, by rwa [Equiv.coe_refl, rename_id], hb,
      fun t ht htv => ?_⟩
    rw [Equiv.coe_refl, rename_id] at htv ⊢
    obtain rfl | ⟨x, hx⟩ := t.eq_empty_or_nonempty
    · exact hL.isFiniteComplex.empty_mem
    · exact hinv t ht ⟨x, mem_inter.2 ⟨hx, (hcov x (htv hx)).resolve_left (notMem_empty x)⟩⟩
        t subset_rfl htv
  | insert x S hxS ih =>
    intro K L N hj hL hb hcov hinv
    by_cases hx : {x} ∈ L ∧ x ∉ N
    swap
    · refine ih K L N hj hL hb (fun y hy => ?_) hinv
      rcases hcov y hy with h | h
      · rcases mem_insert.1 h with rfl | h
        · exact Or.inr (not_not.1 fun hn => hx ⟨hy, hn⟩)
        · exact Or.inl h
      · exact Or.inr h
    obtain ⟨hxL, -⟩ := hx
    have hd : 0 < d := (card_singleton x).ge.trans (hL.card_le hxL)
    obtain ⟨a, haS, ha⟩ := hj.isFiniteComplex.exists_fresh (B ∪ P.biUnion id ∪ {b, x})
    simp only [mem_union, mem_insert, mem_singleton, not_or] at haS
    obtain ⟨⟨haB, haU⟩, hab, hax⟩ := haS
    have hxB : insert x B ∈ K := by
      rw [insert_eq, union_comm]
      exact hj.union_mem hxL
    have hxd := hj.disjoint_factor _ hxL
    rw [disjoint_singleton_right, mem_union, not_or] at hxd
    rw [mem_union, not_or] at hbU
    have hbx : b ≠ x := fun e => hb _ hxB (e ▸ mem_insert_self x B)
    have hsph : IsSphere (d - 1) (link L {x}) := hL.hasSphereLinks x hxL
    have hLa : ∀ t ∈ L, a ∉ t := fun t ht hat =>
      ha _ (hj.union_mem ht) (mem_union_right _ hat)
    have hjK := hj.exchange_vertex hxL hxB ha
      (by simp only [mem_union, not_or]; exact ⟨haB, haU⟩)
    have hrw := exchange_singleton_singleton hL.isFiniteComplex hLa (Ne.symm hax)
    have hb' : ∀ t ∈ exchange K (insert x B) {a}, b ∉ t := by
      intro t ht hbt
      rcases ht.2 with hm | hm
      · exact hb t hm hbt
      · exact hb _ hm (mem_union_right _
          (mem_sdiff.2 ⟨hbt, fun e => hab (mem_singleton.1 e).symm⟩))
    have h1 : Chain (some D) K (exchange K (insert x B) {a}) :=
      IH (d - 1) (by omega) K _ P _ D a (hj.insert_vertex hxL hd) hsph ha
        (by simp only [mem_union, mem_insert, not_or]; exact ⟨⟨hax, haB⟩, haU⟩)
    have h2 : Chain (some D) (exchange K B {b})
        (exchange (exchange K (insert x B) {a}) B {b}) := by
      have e := exchange_comm hj.isFiniteComplex (A := {x}) (B := B) (Q := {a})
        (disjoint_singleton_left.2 hxd.1) (disjoint_singleton_left.2 haB) hb
        (fun h => hbx (mem_singleton.1 h)) hbU.1 (fun h => hab (mem_singleton.1 h).symm)
        (singleton_nonempty x)
      rw [union_comm B {x}, ← insert_eq] at e
      rw [e]
      refine IH (d - 1) (by omega) _ _ _ _ D a
        (hj.insert_star hxL hd hb (by simp only [mem_union, not_or]; exact hbU)) hsph ?_ ?_
      · intro t ht hat
        rcases ht.2 with hm | hm
        · exact ha t hm hat
        · exact ha _ hm (mem_union_right _
            (mem_sdiff.2 ⟨hat, fun e => hab (mem_singleton.1 e)⟩))
      · simp only [biUnion_insert, id, mem_union, mem_insert, mem_singleton, not_or]
        exact ⟨⟨hab, hax⟩, haB, haU⟩
    rw [hrw] at hjK
    have hcov' : ∀ y, {y} ∈ rename (Equiv.swap x a) L → y ∈ S ∨ y ∈ insert a N := by
      intro y hy
      rw [← hrw] at hy
      obtain ⟨hyx, hy | hy⟩ := hy
      · rcases hcov y hy with h | h
        · refine Or.inl ((mem_insert.1 h).resolve_left fun e => hyx ?_)
          rw [e]
        · exact Or.inr (mem_insert_of_mem h)
      · by_cases hya : y = a
        · exact Or.inr (hya ▸ mem_insert_self a N)
        · have : {y} ∈ L := hL.isFiniteComplex.mem_of_subset hy (singleton_subset_iff.2
            (mem_union_right _ (mem_sdiff.2 ⟨mem_singleton_self y, by simpa using hya⟩)))
          rcases hcov y this with h | h
          · refine Or.inl ((mem_insert.1 h).resolve_left fun e => hyx ?_)
            rw [e]
          · exact Or.inr (mem_insert_of_mem h)
    have hinv' : ∀ t ∈ exchange K (insert x B) {a}, (t ∩ insert a N).Nonempty → ∀ s ⊆ t,
        ↑s ⊆ vertexSet (rename (Equiv.swap x a) L) → s ∈ rename (Equiv.swap x a) L := by
      intro t ht htN s hst hsv
      rw [← hrw] at hsv ⊢
      have hv : ∀ y ∈ s, y ≠ x ∧ (y ≠ a → {y} ∈ L) := by
        intro y hy
        obtain ⟨hyx, hy'⟩ := hsv hy
        refine ⟨fun e => hyx (by rw [e]), fun hya => hy'.elim id fun hm =>
          hL.isFiniteComplex.mem_of_subset hm (singleton_subset_iff.2
            (mem_union_right _ (mem_sdiff.2 ⟨mem_singleton_self y, by simpa using hya⟩)))⟩
      have hxs : ¬{x} ⊆ s := fun hs => (hv x (singleton_subset_iff.1 hs)).1 rfl
      refine ⟨hxs, ?_⟩
      by_cases hat : a ∈ t
      · obtain ⟨-, hm | hm⟩ := ht
        · exact absurd hat (ha t hm)
        have hout : ∀ y ∈ {x} ∪ s \ {a}, y ∉ B ∧ y ∉ P.biUnion id := by
          intro y hy
          rcases mem_union.1 hy with hy | hy
          · obtain rfl := mem_singleton.1 hy
            exact hxd
          · obtain ⟨hy, hya⟩ := mem_sdiff.1 hy
            have := hj.disjoint_factor _ ((hv y hy).2 fun e => hya (mem_singleton.2 e))
            rw [disjoint_singleton_right, mem_union, not_or] at this
            exact this
        have hsL : {x} ∪ s \ {a} ∈ L := by
          have := ((hj.mem_iff _ (disjoint_right.2 fun y hy => (hout y hy).1)).1
            (hj.isFiniteComplex.mem_of_subset hm ?_)).2
          · rwa [sdiff_eq_self_of_disjoint (disjoint_left.2 fun y hy => (hout y hy).2)] at this
          · rw [← union_assoc, union_comm B {x}, ← insert_eq]
            exact union_subset_union_right (sdiff_subset_sdiff hst subset_rfl)
        exact Or.inr hsL
      · have htK : t ∈ K := ht.2.elim id fun hm => hj.isFiniteComplex.mem_of_subset hm fun y hy =>
          mem_union_right _ (mem_sdiff.2 ⟨hy, fun e => hat (mem_singleton.1 e ▸ hy)⟩)
        refine Or.inl (hinv t htK ?_ s hst fun y hy => (hv y hy).2 fun e => hat (e ▸ hst hy))
        obtain ⟨y, hy⟩ := htN
        obtain ⟨hyt, hyN⟩ := mem_inter.1 hy
        exact ⟨y, mem_inter.2 ⟨hyt, (mem_insert.1 hyN).resolve_left fun e => hat (e ▸ hyt)⟩⟩
    obtain ⟨K', π, c1, c2, c3, c4, c5⟩ :=
      ih _ _ (insert a N) hjK (hL.rename _) hb' hcov' hinv'
    refine ⟨K', (Equiv.swap x a).trans π, h1.trans c1, h2.trans c2, ?_, c4, ?_⟩
    · rwa [Equiv.coe_trans, ← rename_rename]
    · rwa [Equiv.coe_trans, ← rename_rename]

/-- A bistellar move in the last factor lifts to a chain of bistellar moves, also after
starring `B`. -/
theorem IsJoinLink.exists_moved [Infinite V] {K' : Set (Finset V)} {B : Finset V}
    {P : Finset (Finset V)} {L' : Set (Finset V)} {D d : ℕ} (hj : IsJoinLink K' B P L' D d)
    {b : V} (hb : ∀ t ∈ K', b ∉ t) (hbU : b ∉ B ∪ P.biUnion id) {A' Q' : Finset V}
    (hex : IsExchange L' A' Q') (hcard' : A'.card + Q'.card = d + 1)
    (hempty' : ∀ w, Disjoint A' w → Disjoint Q' w → A' ∪ w ∈ L' → w = ∅)
    (hQout : ∀ y ∈ Q', y ∉ B ∧ y ∉ P.biUnion id ∧ y ≠ b) (hQK : Q' ∉ K') :
    ∃ K'', Chain (some D) K' K'' ∧ Chain (some D) (exchange K' B {b}) (exchange K'' B {b}) ∧
      (∀ t ∈ K'', b ∉ t) ∧ IsJoinLink K'' B P (exchange L' A' Q') D d := by
  set U := P.biUnion id
  have hK' := hj.isFiniteComplex
  have hA'd := hj.disjoint_factor _ hex.mem
  rw [disjoint_union_left] at hA'd
  have hbA : b ∉ A' := fun h => hb _ (hj.union_mem hex.mem) (mem_union_right _ h)
  have hQB : Disjoint Q' B := disjoint_left.2 fun y hy => (hQout y hy).1
  have hQU : Disjoint Q' U := disjoint_left.2 fun y hy => (hQout y hy).2.1
  have hbQ : b ∉ Q' := fun h => (hQout b h).2.2 rfl
  rw [mem_union, not_or] at hbU
  have hsubU : ∀ {p : Finset V}, p ∈ P → p ⊆ U := fun hp => subset_biUnion_of_mem id hp
  -- the link of `B ∪ A'`
  have hunion : ∀ w, Disjoint B w → (B ∪ A' ∪ w ∈ K' ↔
      (∀ p ∈ P, ¬p ⊆ w) ∧ A' ∪ w \ U ∈ L') := by
    intro w hw
    rw [union_assoc, hj.mem_iff _ (disjoint_union_right.2 ⟨hA'd.1, hw⟩),
      union_sdiff_distrib, sdiff_eq_self_of_disjoint hA'd.2.symm,
      forall_not_subset_congr (P := P) (s := A' ∪ w) (t := w) fun y hy => by
        rw [mem_union, or_iff_right (disjoint_left.1 hA'd.2 hy)]]
  have hBA : IsExchange K' (B ∪ A') Q' :=
    { nonempty_left := hj.nonempty.mono subset_union_left
      nonempty_right := hex.nonempty_right
      disjoint := disjoint_union_left.2 ⟨hQB.symm, hex.disjoint⟩
      mem := hj.union_mem hex.mem
      not_mem := hQK
      union_mem := fun t ht hQ hm => by
        rw [disjoint_union_left] at ht
        rw [hunion _ ht.1]
        obtain ⟨hp, hm⟩ := (hunion _ (ht.1.mono_right sdiff_subset)).1 hm
        rw [sdiff_right_comm] at hm
        exact ⟨fun p hp' hs => hp p hp' (subset_sdiff.2 ⟨hs, (hQU.mono_right (hsubU hp')).symm⟩),
          hex.union_mem' (fun hs => hQ (hs.trans sdiff_subset)) hm⟩ }
  have hw0 : ∀ w, Disjoint B w → Disjoint A' w → Disjoint Q' w →
      (A' ∪ w \ U ∈ L' ↔ w ⊆ U) := by
    intro w _ hA hQ
    constructor
    · intro hm
      exact sdiff_eq_empty_iff_subset.1
        (hempty' _ (hA.mono_right sdiff_subset) (hQ.mono_right sdiff_subset) hm)
    · intro hs
      rw [sdiff_eq_empty_iff_subset.2 hs, union_empty]
      exact hex.mem
  have d1 : Chain (some D) K' (exchange K' (B ∪ A') Q') := by
    refine hBA.chain_of_join hK' hj.pairwiseDisjoint
      (disjoint_union_left.2 ⟨hj.disjoint, hA'd.2.symm⟩) hQU ?_ fun w hw hQw => ?_
    · rw [card_union_of_disjoint hA'd.1]
      have := hj.card
      omega
    · rw [disjoint_union_left] at hw
      rw [hunion w hw.1, hw0 w hw.1 hw.2 hQw, and_comm]
  -- the same after starring `B`
  have hSiff : ∀ t, b ∉ t → (insert b A' ∪ t ∈ exchange K' B {b} ↔
      ¬B ⊆ t ∧ B ∪ A' ∪ t \ B ∈ K') := by
    intro t hbt
    have h1 : insert b A' ∪ t ∉ K' := fun hm =>
      hb _ hm (mem_union_left _ (mem_insert_self b A'))
    have e1 : B ⊆ insert b A' ∪ t ↔ B ⊆ t := by
      refine ⟨fun hs y hy => (mem_union.1 (hs hy)).resolve_left fun hy' => ?_,
        fun hs => hs.trans subset_union_right⟩
      rcases mem_insert.1 hy' with rfl | hy'
      · exact hbU.1 hy
      · exact disjoint_left.1 hA'd.1 hy hy'
    have e2 : B ∪ (insert b A' ∪ t) \ {b} = B ∪ A' ∪ t \ B := by
      ext y
      simp only [mem_union, mem_sdiff, mem_insert, mem_singleton]
      obtain rfl | hy := eq_or_ne y b
      · simp [hbA, hbt]
      · by_cases hyB : y ∈ B <;> simp [hy, hyB]
    rw [mem_exchange, e1, e2]
    simp only [h1, false_or]
  have hBS : IsExchange (exchange K' B {b}) (insert b A') Q' :=
    { nonempty_left := insert_nonempty _ _
      nonempty_right := hex.nonempty_right
      disjoint := disjoint_insert_left.2 ⟨hbQ, hex.disjoint⟩
      mem := by
        have := (hSiff ∅ (notMem_empty b)).2 ⟨fun hs => hj.nonempty.ne_empty
          (subset_empty.1 hs), by rw [empty_sdiff, union_empty]; exact hj.union_mem hex.mem⟩
        rwa [union_empty] at this
      not_mem := by
        rintro ⟨-, hm | hm⟩
        · exact hQK hm
        · exact hQK (hK'.mem_of_subset hm fun y hy => mem_union_right _
            (mem_sdiff.2 ⟨hy, fun e => hbQ (mem_singleton.1 e ▸ hy)⟩))
      union_mem := fun t ht hQ hm => by
        rw [disjoint_insert_left] at ht
        obtain ⟨hB, hm⟩ := (hSiff _ fun h => ht.1 (mem_sdiff.1 h).1).1 hm
        rw [sdiff_right_comm] at hm
        refine (hSiff t ht.1).2 ⟨fun hs => hB (subset_sdiff.2 ⟨hs, hQB.symm⟩),
          hBA.union_mem' (fun hs => hQ (hs.trans sdiff_subset)) hm⟩ }
  have d2 : Chain (some D) (exchange K' B {b})
      (exchange (exchange K' (B ∪ A') Q') B {b}) := by
    rw [exchange_comm hK' hA'd.1.symm hQB hb hbA hbU.1 hbQ hex.nonempty_left]
    have hBP : B ∉ P := fun hp =>
      hj.nonempty.ne_empty (disjoint_self.1 (hj.disjoint.mono_right (hsubU hp)))
    refine hBS.chain_of_join (hK'.exchange hj.nonempty _) (P := insert B P) ?_ ?_ ?_ ?_
      fun w hw hQw => ?_ <;> (try simp only [biUnion_insert, id])
    · rw [coe_insert]
      exact hj.pairwiseDisjoint.insert fun p hp _ => hj.disjoint.mono_right (hsubU hp)
    · simp only [disjoint_insert_left, disjoint_union_right]
      exact ⟨⟨hbU.1, hA'd.1.symm⟩, hbU.2, hA'd.2.symm⟩
    · exact disjoint_union_right.2 ⟨hQB, hQU⟩
    · rw [card_insert_of_notMem hbA, card_union_of_disjoint hj.disjoint,
        card_insert_of_notMem hBP]
      have := hj.card
      omega
    · rw [disjoint_insert_left] at hw
      rw [hSiff w hw.1, hunion _ disjoint_sdiff, hw0 _ disjoint_sdiff
        (hw.2.mono_right sdiff_subset) (hQw.mono_right sdiff_subset), forall_mem_insert,
        forall_not_subset_congr (P := P) (s := w \ B) (t := w) fun y hy => by
          rw [mem_sdiff, and_iff_left (disjoint_right.1 hj.disjoint hy)]]
      rw [show w ⊆ B ∪ U ↔ w \ B ⊆ U from sdiff_le_iff.symm]
      tauto
  -- the link of `B` after the exchange is the join with the previous sphere
  have hb' : ∀ t ∈ exchange K' (B ∪ A') Q', b ∉ t := fun t ht hbt =>
    ht.2.elim (hb t · hbt) fun hm => hb _ hm (mem_union_right _ (mem_sdiff.2 ⟨hbt, hbQ⟩))
  have hj' : IsJoinLink (exchange K' (B ∪ A') Q') B P (exchange L' A' Q') D d := by
    refine ⟨hK'.exchange (hj.nonempty.mono subset_union_left) _, hj.nonempty,
      hj.nonempty_of_mem, hj.pairwiseDisjoint, hj.disjoint, fun t ht => ?_, hj.card,
      fun t ht => ?_⟩
    · rw [disjoint_right]
      intro y hy hyU
      by_cases hyQ : y ∈ Q'
      · exact (mem_union.1 hyU).elim (hQout y hyQ).1 (hQout y hyQ).2.1
      rcases ht.2 with hm | hm
      · exact disjoint_left.1 (hj.disjoint_factor t hm) hyU hy
      · exact disjoint_left.1 (hj.disjoint_factor _ hm) hyU
          (mem_union_right _ (mem_sdiff.2 ⟨hy, hyQ⟩))
    · have hQnB : ¬Q' ⊆ B := fun hs => hex.nonempty_right.ne_empty
        (disjoint_self.1 (hQB.mono_right hs))
      have e1 : (B ∪ A') \ B = A' := by
        rw [union_sdiff_left, sdiff_eq_self_of_disjoint hA'd.1.symm]
      have hd2 : Disjoint B (A' ∪ t \ Q') :=
        disjoint_union_right.2 ⟨hA'd.1, ht.mono_right sdiff_subset⟩
      have el : B ∪ t ∈ exchange K' (B ∪ A') Q' ↔
          t ∈ Pachner.link (exchange K' (B ∪ A') Q') B := by rw [mem_link, and_iff_right ht]
      rw [el, link_exchange hBA hK' hQnB, e1, sdiff_eq_self_of_disjoint hQB, mem_exchange,
        mem_exchange, mem_link, mem_link, and_iff_right ht, and_iff_right hd2,
        hj.mem_iff t ht, ← union_assoc, hunion _ (ht.mono_right sdiff_subset),
        sdiff_right_comm]
      have e2 : A' ⊆ t \ U ↔ A' ⊆ t :=
        ⟨fun hs => hs.trans sdiff_subset, fun hs => subset_sdiff.2 ⟨hs, hA'd.2.symm⟩⟩
      rw [e2, forall_not_subset_congr (P := P) (s := t \ Q') (t := t) fun y hy => by
        rw [mem_sdiff, and_iff_left (disjoint_right.1 hQU hy)]]
      tauto
  exact ⟨_, d1, d2, hb', hj'⟩

/-- Starring a face whose link is the join of boundaries of simplices and a sphere is a chain of
bistellar moves. -/
theorem IsJoinLink.chain [Infinite V] {K : Set (Finset V)} {B : Finset V}
    {P : Finset (Finset V)} {L : Set (Finset V)} {D d : ℕ} (h : IsJoinLink K B P L D d)
    (hL : IsSphere d L) {b : V} (hb : ∀ t ∈ K, b ∉ t) (hbU : b ∉ B ∪ P.biUnion id) :
    Chain (some D) K (exchange K B {b}) := by
  suffices key : ∀ d, ∀ L : Set (Finset V), IsSphere d L →
      ∀ (π : Equiv.Perm V) (K : Set (Finset V)) (B : Finset V) (P : Finset (Finset V)) (D : ℕ)
        (b : V), IsJoinLink K B P (Pachner.rename π L) D d → (∀ t ∈ K, b ∉ t) →
        b ∉ B ∪ P.biUnion id → Chain (some D) K (exchange K B {b}) from
    key d L hL (Equiv.refl V) K B P D b (by rwa [Equiv.coe_refl, rename_id]) hb hbU
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
  intro L hL
  have IH' : ChainOfJoinLink V d := fun d' hd' K B P L D b hj hL hb hbU =>
    IH d' hd' L hL (Equiv.refl V) K B P D b (by rwa [Equiv.coe_refl, rename_id]) hb hbU
  obtain ⟨Δ, hΔ, hch⟩ := hL
  have hΔne : Δ.Nonempty := card_pos.1 (by omega)
  induction hch with
  | refl =>
    intro π K B P D b hj hb hbU
    have hren : Pachner.rename π (boundary Δ) = boundary (Δ.image π) := by
      ext t
      obtain ⟨t, rfl⟩ : ∃ s : Finset V, s.image π = t :=
        ⟨t.image π.symm, by rw [image_image, Equiv.self_comp_symm, image_id]⟩
      rw [Pachner.rename, (image_injective π.injective).mem_set_image, mem_boundary, mem_boundary,
        image_subset_image_iff π.injective, image_subset_image_iff π.injective]
    rw [hren] at hj
    have hcard : (Δ.image π).card = d + 1 := by rw [card_image_of_injective _ π.injective, hΔ]
    obtain rfl | hd := Nat.eq_zero_or_pos d
    · refine chain_exchange_singleton_of_join hj.isFiniteComplex hj.nonempty hj.pairwiseDisjoint
        hj.disjoint (by have := hj.card; omega) (fun t ht => ?_) hb hbU
      obtain ⟨y, hy⟩ := card_eq_one.1 hcard
      rw [hj.mem_iff t ht, hy, and_comm, ← sdiff_eq_empty_iff_subset]
      refine and_congr_left' ⟨fun h => ssubset_singleton_iff.1 h, fun h => ?_⟩
      rw [h]
      exact (singleton_nonempty y).empty_ssubset
    have hvert : ∀ y ∈ Δ.image π, y ∉ B ∧ y ∉ P.biUnion id ∧ y ≠ b := by
      intro y hy
      have hy1 : ({y} : Finset V) ∈ boundary (Δ.image π) :=
        ⟨singleton_subset_iff.2 hy, fun hs => by
          have := card_le_card hs
          rw [card_singleton] at this
          omega⟩
      have := hj.disjoint_factor _ hy1
      rw [disjoint_singleton_right, mem_union, not_or] at this
      exact ⟨this.1, this.2, fun e => hb _ (hj.union_mem hy1)
        (e ▸ mem_union_right _ (mem_singleton_self y))⟩
    have hnP : Δ.image π ∉ P := fun hp => by
      obtain ⟨y, hy⟩ := hΔne.image π
      exact (hvert y hy).2.1 (subset_biUnion_of_mem id hp hy)
    refine chain_exchange_singleton_of_join hj.isFiniteComplex hj.nonempty
      (P := insert (Δ.image π) P) ?_ ?_ ?_ (fun t ht => ?_) hb ?_
    · rw [coe_insert]
      exact hj.pairwiseDisjoint.insert fun p hp _ => disjoint_left.2 fun y hy hyp =>
        (hvert y hy).2.1 (subset_biUnion_of_mem id hp hyp)
    · rw [biUnion_insert, id, disjoint_union_right]
      exact ⟨disjoint_right.2 fun y hy => (hvert y hy).1, hj.disjoint⟩
    · rw [biUnion_insert, id, card_union_of_disjoint (disjoint_left.2 fun y hy => (hvert y hy).2.1),
        card_insert_of_notMem hnP]
      have := hj.card
      omega
    · rw [hj.mem_iff t ht, mem_boundary, biUnion_insert, id, forall_mem_insert, sdiff_le_iff,
        union_comm]
      refine ⟨fun ⟨hp, hsub, hn⟩ => ⟨hsub, fun hs => hn fun y hy => mem_sdiff.2
        ⟨hs hy, (hvert y hy).2.1⟩, hp⟩, fun ⟨hsub, hn, hp⟩ =>
        ⟨hp, hsub, fun hs => hn (hs.trans sdiff_subset)⟩⟩
    · rw [biUnion_insert, id]
      simp only [mem_union, not_or] at hbU ⊢
      exact ⟨hbU.1, fun hb' => (hvert b hb').2.2 rfl, hbU.2⟩
  | @tail L₀ L₁ hL₀ hstep ih =>
    intro π K B P D b hj hb hbU
    have hsph : IsSphere d L₁ := ⟨Δ, hΔ, hL₀.tail hstep⟩
    by_cases hiso : ∃ τ : Equiv.Perm V, L₁ = Pachner.rename τ L₀
    · obtain ⟨τ, rfl⟩ := hiso
      rw [rename_rename, ← Equiv.coe_trans] at hj
      exact ih _ K B P D b hj hb hbU
    obtain ⟨hL₁, hback⟩ := hstep.symm
    obtain ⟨A, Q, hAQ, hadm, hL₀eq⟩ : ∃ A Q, IsExchange L₁ A Q ∧ IsAdmissible (some d) L₁ A Q ∧
        L₀ = exchange L₁ A Q := by
      refine hback.resolve_right fun ⟨τ, hτ⟩ => hiso ⟨τ.symm, ?_⟩
      rw [hτ, rename_rename, Equiv.symm_comp_self, rename_id]
    obtain ⟨hcard, hempty⟩ := hadm d rfl
    obtain ⟨S, hS⟩ := (hj.isFiniteComplex).bounded
    obtain ⟨K', π', c1, c2, hj', hb', hins⟩ := exists_chain_insulated IH' hbU S K _ ∅ hj
      (hsph.rename π) hb (fun x hx => Or.inl (hS _ (hj.union_mem hx)
        (mem_union_right _ (mem_singleton_self x))))
      (fun t _ ht => by simp at ht)
    rw [rename_rename, ← Equiv.coe_trans] at hj' hins
    set π₁ := π.trans π'
    -- give the new vertex of the move, if there is one, a name new to all
    obtain ⟨π₂, heq, hQout, hQK⟩ : ∃ π₂ : Equiv.Perm V,
        Pachner.rename π₂ L₁ = Pachner.rename π₁ L₁ ∧
        (∀ y ∈ Q.image π₂, y ∉ B ∧ y ∉ P.biUnion id ∧ y ≠ b) ∧ Q.image π₂ ∉ K' := by
      have hout : ∀ y : V, {y} ∈ Pachner.rename π₁ L₁ →
          y ∉ B ∧ y ∉ P.biUnion id ∧ y ≠ b := by
        intro y hy
        have := hj'.disjoint_factor _ hy
        rw [disjoint_singleton_right, mem_union, not_or] at this
        exact ⟨this.1, this.2, fun e => hb' _ (hj'.union_mem hy)
          (e ▸ mem_union_right _ (mem_singleton_self y))⟩
      by_cases hQ1 : 2 ≤ Q.card
      · have hQv : ∀ y ∈ Q.image π₁, {y} ∈ Pachner.rename π₁ L₁ := by
          intro y hy
          obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
          exact ⟨{q}, hAQ.mem_vertexSet hL₁ hQ1 hq, image_singleton _ _⟩
        refine ⟨π₁, rfl, fun y hy => hout y (hQv y hy), fun hm => hAQ.not_mem ?_⟩
        have := hins _ hm hQv
        rwa [Pachner.rename, (image_injective π₁.injective).mem_set_image] at this
      · obtain ⟨q, rfl⟩ : ∃ q, Q = {q} := card_eq_one.1 (by
          have := hAQ.nonempty_right.card_pos
          omega)
        obtain ⟨f, hfS, hf⟩ := hj'.isFiniteComplex.exists_fresh (insert b (B ∪ P.biUnion id))
        simp only [mem_insert, mem_union, not_or] at hfS
        refine ⟨π₁.trans (Equiv.swap (π₁ q) f), ?_, fun y hy => ?_, fun hm => ?_⟩
        · refine rename_congr hL₁ fun y hy => ?_
          rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne]
          · exact fun e => hAQ.not_mem (π₁.injective e ▸ hy)
          · intro e
            exact hf _ (hj'.union_mem ⟨{y}, hy, image_singleton _ _⟩)
              (mem_union_right _ (e ▸ mem_singleton_self _))
        · rw [image_singleton, mem_singleton, Equiv.trans_apply, Equiv.swap_apply_left] at hy
          subst hy
          exact ⟨hfS.2.1, hfS.2.2, hfS.1⟩
        · rw [image_singleton, Equiv.trans_apply, Equiv.swap_apply_left] at hm
          exact hf _ hm (mem_singleton_self f)
    rw [← heq] at hj'
    have hinj : Set.InjOn π₂ (Set.univ : Set V) := π₂.injective.injOn
    have hex := hAQ.rename (f := π₂) hinj (fun _ _ => Set.subset_univ _) (Set.subset_univ _)
    have hren := rename_exchange (A := A) (Q := Q) (K := L₁) (f := π₂) hinj
      (fun _ _ => Set.subset_univ _) (Set.subset_univ _) (Set.subset_univ _)
    rw [← hL₀eq] at hren
    have hcard' : (A.image π₂).card + (Q.image π₂).card = d + 1 := by
      rw [card_image_of_injective _ π₂.injective, card_image_of_injective _ π₂.injective, hcard]
    have hempty' : ∀ w, Disjoint (A.image π₂) w → Disjoint (Q.image π₂) w →
        A.image π₂ ∪ w ∈ Pachner.rename π₂ L₁ → w = ∅ := by
      intro w hAw hQw hm
      obtain ⟨w, rfl⟩ : ∃ s : Finset V, s.image π₂ = w :=
        ⟨w.image π₂.symm, by rw [image_image, Equiv.self_comp_symm, image_id]⟩
      rw [disjoint_image π₂.injective] at hAw hQw
      rw [← image_union, Pachner.rename, (image_injective π₂.injective).mem_set_image] at hm
      rw [hempty w hAw hQw hm, image_empty]
    obtain ⟨K'', d1, d2, hb'', hj''⟩ :=
      hj'.exists_moved hb' hbU hex hcard' hempty' hQout hQK
    rw [← hren] at hj''
    exact c1.trans (d1.trans ((ih π₂ _ B P D b hj'' hb'' hbU).trans
      (d2.symm.trans c2.symm)))

/-- In a complex with spherical links, starring is a chain of bistellar moves. -/
theorem HasSphereLinks.chain_exchange_singleton [Infinite V] {D : ℕ} {K : Set (Finset V)}
    (h : HasSphereLinks D K) (hK : IsFiniteComplex K) (hD : 0 < D) {B : Finset V}
    (hB : B.Nonempty) (hBK : B ∈ K) {a : V} (ha : ∀ t ∈ K, a ∉ t) :
    Chain (some D) K (exchange K B {a}) := by
  obtain ⟨hcard, hsph⟩ := h.isSphere_link hK hD hB hBK
  exact (IsJoinLink.of_isSphere_link hK hB hcard).chain hsph ha
    (by simpa using fun h' => ha B hBK h')

/-- When the starred complex has spherical links, starring is a chain of bistellar moves. -/
theorem chain_of_hasSphereLinks_exchange [Infinite V] {D : ℕ} {K : Set (Finset V)}
    (hK : IsFiniteComplex K) (hD : 0 < D) {B : Finset V} (hB : B.Nonempty) (hBK : B ∈ K)
    {a : V} (ha : ∀ t ∈ K, a ∉ t) (h : HasSphereLinks D (exchange K B {a})) :
    Chain (some D) K (exchange K B {a}) := by
  obtain ⟨y, hy⟩ := hB
  have haB : a ∉ B := ha B hBK
  have hex := isExchange_singleton ⟨y, hy⟩ hBK ha
  set X := insert a (B.erase y)
  have hl : link (exchange K B {a}) X = link K B := by
    ext t
    rw [mem_link_exchange_of_subset hex hK (singleton_subset_iff.2 (mem_insert_self _ _)),
      mem_link]
    have e : X \ {a} = B.erase y := by
      rw [sdiff_singleton_eq_erase, erase_insert fun h => haB (mem_of_mem_erase h)]
    rw [e, union_eq_left.2 (erase_subset y B)]
    constructor
    · rintro ⟨hd, hn, hm⟩
      refine ⟨disjoint_left.2 fun x hx hxt => ?_, hm⟩
      obtain rfl | hxy := eq_or_ne x y
      · refine hn fun z hz => ?_
        obtain rfl | hzx := eq_or_ne z x
        · exact mem_union_right _ hxt
        · exact mem_union_left _ (mem_insert_of_mem (mem_erase.2 ⟨hzx, hz⟩))
      · exact disjoint_left.1 hd (mem_insert_of_mem (mem_erase.2 ⟨hxy, hx⟩)) hxt
    · rintro ⟨hd, hm⟩
      refine ⟨disjoint_insert_left.2 ⟨fun hat => ha _ hm (mem_union_right _ hat),
        hd.mono_left (erase_subset y B)⟩, fun hs => ?_, hm⟩
      rcases mem_union.1 (hs hy) with hy' | hy'
      · rcases mem_insert.1 hy' with rfl | hy'
        · exact haB hy
        · exact notMem_erase y B hy'
      · exact disjoint_left.1 hd hy hy'
  have hXcard : X.card = B.card := by
    rw [card_insert_of_notMem fun h => haB (mem_of_mem_erase h), card_erase_of_mem hy]
    have := card_pos.2 ⟨y, hy⟩
    omega
  have hX : X ∈ exchange K B {a} := by
    have : ∅ ∈ link (exchange K B {a}) X :=
      hl.symm ▸ (hK.link hBK).empty_mem
    simpa [mem_link] using this
  obtain ⟨hcard, hsph⟩ := h.isSphere_link (hK.exchange ⟨y, hy⟩ _) hD (insert_nonempty _ _) hX
  rw [hl, hXcard] at hsph
  rw [hXcard] at hcard
  exact (IsJoinLink.of_isSphere_link hK ⟨y, hy⟩ hcard).chain hsph ha (by simpa using haB)

/-- A chain of exchanges from a complex with spherical links can be replaced by a chain of
bistellar moves. -/
theorem Chain.chain_of_hasSphereLinks [Infinite V] {D : ℕ} {K L : Set (Finset V)}
    (h : Chain none K L) (hD : 0 < D) (hK : HasSphereLinks D K) :
    Chain (some D) K L := by
  induction h with
  | refl => exact .refl
  | @tail K₁ L₁ _ hstep ih =>
    have hlinks : HasSphereLinks D K₁ := ih.hasSphereLinks hK
    obtain ⟨hfin, ⟨A, Q, hAQ, -, rfl⟩ | ⟨π, rfl⟩⟩ := hstep
    · obtain ⟨a, haS, ha⟩ := hfin.exists_fresh (A ∪ Q)
      rw [mem_union, not_or] at haS
      have h1 := hlinks.chain_exchange_singleton hfin hD hAQ.nonempty_left hAQ.mem ha
      have e := hAQ.exchange_singleton hfin haS.1 haS.2
      have h2 := chain_of_hasSphereLinks_exchange (hfin.exchange hAQ.nonempty_left Q) hD
        hAQ.nonempty_right (hAQ.symm hfin).mem (a := a)
        (fun t ht hat => ht.2.elim (ha t · hat) fun hm =>
          ha _ hm (mem_union_right _ (mem_sdiff.2 ⟨hat, haS.2⟩)))
        (e.symm ▸ h1.hasSphereLinks hlinks)
      rw [e] at h2
      exact ih.trans (h1.trans h2.symm)
    · exact ih.trans (Chain.of_rename hfin π)

end Pachner
