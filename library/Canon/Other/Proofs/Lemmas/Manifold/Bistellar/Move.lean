import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Image
import Mathlib.Logic.Relation

/-!
# Bistellar moves on the tetrahedra of a singular 3-manifold

A singular 3-manifold without isolated simplices is described by its set of tetrahedra.
The bistellar move at disjoint sets `A` and `B` of five vertices in all exchanges the tetrahedra
omitting a vertex of `B` with those omitting a vertex of `A`.  It preserves the conditions on
links.
-/

namespace Canon.Bistellar

universe u

variable {V : Type u} [DecidableEq V]

/-- Two tetrahedra containing `e` are adjacent around it when they share a triangle. -/
def StarAdj (F : Finset (Finset V)) (e f g : Finset V) : Prop :=
  f ∈ F ∧ g ∈ F ∧ e ⊆ f ∧ e ⊆ g ∧ (f ∩ g).card = 3

theorem StarAdj.symm {F : Finset (Finset V)} {e f g : Finset V} (h : StarAdj F e f g) :
    StarAdj F e g f :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, Finset.inter_comm f g ▸ h.2.2.2.2⟩

/-- The tetrahedra of a singular 3-manifold: each triangle among their faces lies in two of them,
and the tetrahedra around an edge are connected through shared triangles. -/
structure IsSingularFacets (F : Finset (Finset V)) : Prop where
  /-- Tetrahedra have four vertices. -/
  card_eq : ∀ f ∈ F, f.card = 4
  /-- A triangle that is a face lies in exactly two tetrahedra. -/
  triangle : ∀ t : Finset V, t.card = 3 → ∀ f ∈ F, t ⊆ f → (F.filter fun g => t ⊆ g).card = 2
  /-- The tetrahedra around an edge are connected through triangles. -/
  edge_connected : ∀ e : Finset V, e.card = 2 → ∀ f ∈ F, ∀ g ∈ F, e ⊆ f → e ⊆ g →
    Relation.ReflTransGen (StarAdj F e) f g

/-- The tetrahedra on `A ∪ B` omitting a vertex of `B`. -/
def omitting (A B : Finset V) : Finset (Finset V) := B.image (A ∪ B).erase

theorem mem_omitting {A B f : Finset V} :
    f ∈ omitting A B ↔ ∃ b ∈ B, (A ∪ B).erase b = f := by
  simp [omitting]

/-- The conditions under which the bistellar move at `A` and `B` is possible. -/
structure CanFlip (F : Finset (Finset V)) (A B : Finset V) : Prop where
  /-- The two sets are disjoint. -/
  disjoint : Disjoint A B
  /-- There are five vertices. -/
  card_eq : (A ∪ B).card = 5
  /-- The set `B` is not empty. -/
  nonempty : B.Nonempty
  /-- The tetrahedra to be removed are present. -/
  mem : ∀ b ∈ B, (A ∪ B).erase b ∈ F
  /-- The set `B` is not a face. -/
  not_face : ∀ f ∈ F, ¬ B ⊆ f

/-- The tetrahedra after the bistellar move at `A` and `B`. -/
def flip (F : Finset (Finset V)) (A B : Finset V) : Finset (Finset V) :=
  (F \ omitting A B) ∪ omitting B A

variable {F : Finset (Finset V)} {A B : Finset V}

theorem CanFlip.erase_not_mem (h : CanFlip F A B) {a : V} (ha : a ∈ A) :
    (A ∪ B).erase a ∉ F := fun hm =>
  h.not_face _ hm fun _ hb => Finset.mem_erase.2
    ⟨fun he => Finset.disjoint_left.1 h.disjoint ha (he ▸ hb), Finset.mem_union_right _ hb⟩

theorem CanFlip.omitting_subset (h : CanFlip F A B) : omitting A B ⊆ F := fun _ hf => by
  obtain ⟨b, hb, rfl⟩ := mem_omitting.1 hf
  exact h.mem b hb

theorem CanFlip.disjoint_omitting (h : CanFlip F A B) : Disjoint F (omitting B A) :=
  Finset.disjoint_left.2 fun f hf hf' => by
    obtain ⟨a, ha, rfl⟩ := mem_omitting.1 hf'
    exact h.erase_not_mem ha (Finset.union_comm A B ▸ hf)

theorem mem_flip {f : Finset V} : f ∈ flip F A B ↔
    (f ∈ F ∧ f ∉ omitting A B) ∨ f ∈ omitting B A := by
  simp [flip]

theorem erase_injOn (s : Finset V) : Set.InjOn s.erase s := fun a ha b hb h => by
  by_contra hne
  exact Finset.notMem_erase a s (h ▸ Finset.mem_erase.2 ⟨hne, ha⟩)

theorem card_erase_inter_erase {s : Finset V} {a b : V} (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) :
    (s.erase a ∩ s.erase b).card + 2 = s.card := by
  have h : s.erase a ∩ s.erase b = (s.erase a).erase b := by
    ext x; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
  have hb' : b ∈ s.erase a := Finset.mem_erase.2 ⟨hne.symm, hb⟩
  have h₁ := Finset.card_erase_add_one hb'
  have h₂ := Finset.card_erase_add_one ha
  rw [h]; omega

/-- The tetrahedra on the five vertices that omit a vertex of `B` and contain `t`. -/
theorem card_filter_omitting (A B t : Finset V) (ht : t ⊆ A ∪ B) :
    ((omitting A B).filter fun g => t ⊆ g).card = (B \ t).card := by
  have h : (omitting A B).filter (fun g => t ⊆ g) = (B \ t).image (A ∪ B).erase := by
    ext g
    simp only [Finset.mem_filter, mem_omitting, Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, hg⟩
      exact ⟨b, ⟨hb, fun hbt => (Finset.mem_erase.1 (hg hbt)).1 rfl⟩, rfl⟩
    · rintro ⟨b, ⟨hb, hbt⟩, rfl⟩
      exact ⟨⟨b, hb, rfl⟩, Finset.subset_erase.2 ⟨ht, hbt⟩⟩
  rw [h, Finset.card_image_of_injOn]
  exact (erase_injOn _).mono fun x hx =>
    Finset.mem_union_right A (Finset.mem_sdiff.1 hx).1

theorem subset_union_of_subset_omitting {A B f t : Finset V} (hf : f ∈ omitting A B)
    (ht : t ⊆ f) : t ⊆ A ∪ B := by
  obtain ⟨b, -, rfl⟩ := mem_omitting.1 hf
  exact ht.trans (Finset.erase_subset _ _)

/-- A bistellar move keeps the conditions on triangles. -/
theorem IsSingularFacets.triangle_flip (hF : IsSingularFacets F) (h : CanFlip F A B) (t : Finset V)
    (htc : t.card = 3) (f : Finset V) (hf : f ∈ flip F A B) (htf : t ⊆ f) :
    ((flip F A B).filter fun g => t ⊆ g).card = 2 := by
  have hflip : ((flip F A B).filter fun g => t ⊆ g) = (F.filter (fun g => t ⊆ g) \
      (omitting A B).filter fun g => t ⊆ g) ∪ (omitting B A).filter fun g => t ⊆ g := by
    ext g; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, mem_flip]; tauto
  by_cases ht : t ⊆ A ∪ B
  · have hN := card_filter_omitting B A t (Finset.union_comm A B ▸ ht)
    have hR := card_filter_omitting A B t ht
    have hsum : (B \ t).card + (A \ t).card = 2 := by
      rw [← Finset.card_union_of_disjoint
        (h.disjoint.symm.mono Finset.sdiff_subset Finset.sdiff_subset),
        ← Finset.union_sdiff_distrib, Finset.union_comm B A,
        Finset.card_sdiff_of_subset ht, h.card_eq, htc]
    have hsub : (omitting A B).filter (fun g => t ⊆ g) ⊆ F.filter fun g => t ⊆ g :=
      Finset.filter_subset_filter _ h.omitting_subset
    have hd : Disjoint (F.filter (fun g => t ⊆ g) \ (omitting A B).filter fun g => t ⊆ g)
        ((omitting B A).filter fun g => t ⊆ g) :=
      h.disjoint_omitting.mono (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
        (Finset.filter_subset _ _)
    have hc := Finset.card_union_of_disjoint hd
    rw [Finset.card_sdiff_of_subset hsub, hN, hR] at hc
    rw [hflip, hc]
    by_cases he : ∃ g ∈ F, t ⊆ g
    · obtain ⟨g, hg, htg⟩ := he
      have h2 := hF.triangle t htc g hg htg
      have hBne : (B \ t).Nonempty := Finset.sdiff_nonempty.2 fun hB =>
        h.not_face g hg (hB.trans htg)
      have := hBne.card_pos
      rcases mem_flip.1 hf with ⟨hfF, hfR⟩ | hfN
      · have : (omitting A B).filter (fun g => t ⊆ g) ≠ F.filter fun g => t ⊆ g := fun he =>
          hfR (Finset.mem_filter.1 (he ▸ Finset.mem_filter.2 ⟨hfF, htf⟩)).1
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, this⟩)
        omega
      · have : ((omitting B A).filter fun g => t ⊆ g).card ≠ 0 :=
          Finset.card_ne_zero.2 ⟨f, Finset.mem_filter.2 ⟨hfN, htf⟩⟩
        omega
    · have h0 : F.filter (fun g => t ⊆ g) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun g hg htg => he ⟨g, hg, htg⟩
      have : ((omitting A B).filter fun g => t ⊆ g).card = 0 :=
        Finset.card_eq_zero.2 (Finset.subset_empty.1 (h0 ▸ hsub))
      rw [h0, Finset.card_empty]
      omega
  · have hfn : ∀ {A' B' : Finset V}, A' ∪ B' = A ∪ B → ∀ g ∈ omitting A' B', ¬ t ⊆ g :=
      fun he g hg htg => ht (he ▸ subset_union_of_subset_omitting hg htg)
    have hfF : f ∈ F := by
      rcases mem_flip.1 hf with hfF | hfN
      · exact hfF.1
      · exact absurd htf (hfn (Finset.union_comm B A) f hfN)
    rw [hflip, Finset.filter_eq_empty_iff.2 (hfn rfl),
      Finset.filter_eq_empty_iff.2 (hfn (Finset.union_comm B A)), Finset.sdiff_empty,
      Finset.union_empty, hF.triangle t htc f hfF htf]

/-- Two new tetrahedra are adjacent around any edge that both contain. -/
theorem CanFlip.starAdj_omitting (h : CanFlip F A B) {e f g : Finset V}
    (hf : f ∈ omitting B A) (hg : g ∈ omitting B A) (hef : e ⊆ f) (heg : e ⊆ g) (hne : f ≠ g) :
    StarAdj (flip F A B) e f g := by
  obtain ⟨a, ha, rfl⟩ := mem_omitting.1 hf
  obtain ⟨a', ha', rfl⟩ := mem_omitting.1 hg
  refine ⟨mem_flip.2 (Or.inr hf), mem_flip.2 (Or.inr hg), hef, heg, ?_⟩
  have := card_erase_inter_erase (Finset.mem_union_right B ha) (Finset.mem_union_right B ha')
    fun he => hne (he ▸ rfl)
  rw [Finset.union_comm B A] at this ⊢
  have := h.card_eq
  omega

/-- A tetrahedron that stays and is adjacent to one that goes is adjacent to a new one. -/
theorem IsSingularFacets.exists_starAdj_omitting (hF : IsSingularFacets F) (h : CanFlip F A B)
    {e f g : Finset V} (hfg : StarAdj F e f g) (hf : f ∉ omitting A B)
    (hg : g ∈ omitting A B) :
    ∃ n ∈ omitting B A, e ⊆ n ∧ StarAdj (flip F A B) e f n := by
  obtain ⟨hfF, -, hef, heg, hcard⟩ := hfg
  obtain ⟨b, hb, rfl⟩ := mem_omitting.1 hg
  have hgc : ((A ∪ B).erase b).card = 4 := hF.card_eq _ (h.mem b hb)
  obtain ⟨z, hz, hzf⟩ : ∃ z ∈ (A ∪ B).erase b, z ∉ f := by
    by_contra hcon
    push Not at hcon
    rw [Finset.inter_eq_right.2 hcon] at hcard
    omega
  have hzU := Finset.mem_of_mem_erase hz
  have hzb : z ≠ b := (Finset.mem_erase.1 hz).1
  have hbU : b ∈ A ∪ B := Finset.mem_union_right _ hb
  have ht : f ∩ (A ∪ B).erase b = ((A ∪ B).erase b).erase z := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨hxf, hxg⟩ := Finset.mem_inter.1 hx
      exact Finset.mem_erase.2 ⟨fun he => hzf (he ▸ hxf), hxg⟩
    · rw [Finset.card_erase_of_mem hz, hgc, hcard]
  have htf : ((A ∪ B).erase b).erase z ⊆ f := ht ▸ Finset.inter_subset_left
  have htz : ((A ∪ B).erase b).erase z ⊆ (A ∪ B).erase z :=
    Finset.erase_subset_erase _ (Finset.erase_subset _ _)
  have hzA : z ∈ A := by
    by_contra hzA
    have hzB : z ∈ B := (Finset.mem_union.1 hzU).resolve_left hzA
    have h2 := hF.triangle (((A ∪ B).erase b).erase z)
      (by rw [Finset.card_erase_of_mem hz, hgc]) f hfF htf
    have hsub : ({f, (A ∪ B).erase b, (A ∪ B).erase z} : Finset (Finset V)) ⊆
        F.filter fun x => ((A ∪ B).erase b).erase z ⊆ x := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.2 ?_
      obtain rfl | rfl | rfl := hx
      exacts [⟨hfF, htf⟩, ⟨h.mem b hb, Finset.erase_subset _ _⟩, ⟨h.mem z hzB, htz⟩]
    have h3 : ({f, (A ∪ B).erase b, (A ∪ B).erase z} : Finset (Finset V)).card = 3 := by
      refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
      · exact fun he => hf (he ▸ hg)
      · exact fun he => hf (he ▸ mem_omitting.2 ⟨z, hzB, rfl⟩)
      · exact fun he => hzb (erase_injOn _ hzU hbU he.symm)
    have := Finset.card_le_card hsub
    omega
  refine ⟨(B ∪ A).erase z, mem_omitting.2 ⟨z, hzA, rfl⟩, ?_⟩
  rw [Finset.union_comm B A]
  have het : e ⊆ ((A ∪ B).erase b).erase z := ht ▸ Finset.subset_inter hef heg
  refine ⟨het.trans htz, mem_flip.2 (Or.inl ⟨hfF, hf⟩),
    mem_flip.2 (Or.inr (mem_omitting.2 ⟨z, hzA, by rw [Finset.union_comm B A]⟩)),
    hef, het.trans htz, ?_⟩
  have hle : 3 ≤ (f ∩ (A ∪ B).erase z).card := by
    have := Finset.card_le_card (Finset.subset_inter htf htz)
    rwa [Finset.card_erase_of_mem hz, hgc] at this
  have hlt : (f ∩ (A ∪ B).erase z).card < 4 := by
    rw [← hF.card_eq f hfF]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨Finset.inter_subset_left, fun he => h.erase_not_mem hzA ?_⟩)
    have : f = (A ∪ B).erase z := Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 he)
      (by rw [hF.card_eq f hfF, Finset.card_erase_of_mem hzU, h.card_eq])
    exact this ▸ hfF
  omega

/-- A bistellar move keeps the tetrahedra around each edge connected. -/
theorem IsSingularFacets.edge_connected_flip (hF : IsSingularFacets F) (h : CanFlip F A B)
    (e : Finset V) (hec : e.card = 2) (f : Finset V) (hf : f ∈ flip F A B) (g : Finset V)
    (hg : g ∈ flip F A B) (hef : e ⊆ f) (heg : e ⊆ g) :
    Relation.ReflTransGen (StarAdj (flip F A B) e) f g := by
  have clique : ∀ {n m}, n ∈ omitting B A → m ∈ omitting B A → e ⊆ n → e ⊆ m →
      Relation.ReflTransGen (StarAdj (flip F A B) e) n m := by
    intro n m hn hm hen hem
    by_cases hne : n = m
    · exact hne ▸ .refl
    · exact .single (h.starAdj_omitting hn hm hen hem hne)
  have hsymm : ∀ {x y}, Relation.ReflTransGen (StarAdj (flip F A B) e) x y →
      Relation.ReflTransGen (StarAdj (flip F A B) e) y x := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hs ih => exact .head hs.symm ih
  have key : ∀ {x y}, x ∈ F → x ∉ omitting A B → Relation.ReflTransGen (StarAdj F e) x y →
      (y ∉ omitting A B → Relation.ReflTransGen (StarAdj (flip F A B) e) x y) ∧
      (y ∈ omitting A B → ∀ n ∈ omitting B A, e ⊆ n →
        Relation.ReflTransGen (StarAdj (flip F A B) e) x n) := by
    intro x y hx hxR hxy
    induction hxy with
    | refl => exact ⟨fun _ => .refl, fun hy => absurd hy hxR⟩
    | @tail b c _ hs ih =>
      by_cases hb : b ∈ omitting A B
      · refine ⟨fun hc => ?_, fun _ => ih.2 hb⟩
        obtain ⟨n, hn, hen, hadj⟩ := hF.exists_starAdj_omitting h hs.symm hc hb
        exact (ih.2 hb n hn hen).tail hadj.symm
      · refine ⟨fun hc => (ih.1 hb).tail
          ⟨mem_flip.2 (Or.inl ⟨hs.1, hb⟩), mem_flip.2 (Or.inl ⟨hs.2.1, hc⟩), hs.2.2⟩,
          fun hc n hn hen => ?_⟩
        obtain ⟨n₀, hn₀, hen₀, hadj⟩ := hF.exists_starAdj_omitting h hs hb hc
        exact ((ih.1 hb).tail hadj).trans (clique hn₀ hn hen₀ hen)
  have mixed : ∀ {x n}, x ∈ F → x ∉ omitting A B → e ⊆ x → n ∈ omitting B A → e ⊆ n →
      Relation.ReflTransGen (StarAdj (flip F A B) e) x n := by
    intro x n hx hxR hex hn hen
    have hBe : ¬ B ⊆ e := fun hB => h.not_face x hx (hB.trans hex)
    obtain ⟨b, hb, hbe⟩ := Finset.not_subset.1 hBe
    have heb : e ⊆ (A ∪ B).erase b := Finset.subset_erase.2
      ⟨Finset.union_comm B A ▸ subset_union_of_subset_omitting hn hen, hbe⟩
    exact (key hx hxR (hF.edge_connected e hec x hx _ (h.mem b hb) hex heb)).2
      (mem_omitting.2 ⟨b, hb, rfl⟩) n hn hen
  rcases mem_flip.1 hf with ⟨hfF, hfR⟩ | hfN <;> rcases mem_flip.1 hg with ⟨hgF, hgR⟩ | hgN
  · exact (key hfF hfR (hF.edge_connected e hec f hfF g hgF hef heg)).1 hgR
  · exact mixed hfF hfR hef hgN heg
  · exact hsymm (mixed hgF hgR heg hfN hef)
  · exact clique hfN hgN hef heg

/-- A bistellar move of a singular 3-manifold gives a singular 3-manifold. -/
theorem IsSingularFacets.flip (hF : IsSingularFacets F) (h : CanFlip F A B) :
    IsSingularFacets (flip F A B) where
  card_eq f hf := by
    rcases mem_flip.1 hf with ⟨hfF, -⟩ | hfN
    · exact hF.card_eq f hfF
    · obtain ⟨a, ha, rfl⟩ := mem_omitting.1 hfN
      rw [Finset.card_erase_of_mem (Finset.mem_union_right _ ha), Finset.union_comm, h.card_eq]
  triangle := hF.triangle_flip h
  edge_connected := hF.edge_connected_flip h

/-- The image of a set of tetrahedra along an injective relabelling of its vertices. -/
theorem IsSingularFacets.image {W : Type*} [DecidableEq W] (hF : IsSingularFacets F)
    {e : V → W} {S : Set V} (he : Set.InjOn e S) (hS : ∀ f ∈ F, ↑f ⊆ S) :
    IsSingularFacets (F.image (Finset.image e)) := by
  have hinj : ∀ f ∈ F, ∀ g ∈ F, f.image e = g.image e → f = g := fun f hf g hg h => by
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_image] at h
    exact Finset.coe_injective ((he.image_eq_image_iff (hS f hf) (hS g hg)).1 h)
  have hsub : ∀ {s t : Finset V}, ↑s ⊆ S → ↑t ⊆ S → s.image e ⊆ t.image e → s ⊆ t :=
    fun hs ht h y hy => by
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem e hy))
      exact he (ht hz) (hs hy) hzy ▸ hz
  have hcard : ∀ {s : Finset V}, ↑s ⊆ S → (s.image e).card = s.card := fun hs =>
    Finset.card_image_of_injOn (he.mono hs)
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
    rw [hcard (hS f hf), hF.card_eq f hf]
  · intro t htc g hg htg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨t, htf, rfl⟩ := Finset.subset_image_iff.1 htg
    have hts : ↑t ⊆ S := (Finset.coe_subset.2 htf).trans (hS f hf)
    rw [hcard hts] at htc
    rw [← hF.triangle t htc f hf htf]
    refine (Finset.card_bij (fun k _ => k.image e) (fun k hk => ?_)
      (fun k hk k' hk' h => hinj k (Finset.mem_filter.1 hk).1 k' (Finset.mem_filter.1 hk').1 h)
      fun k hk => ?_).symm
    · obtain ⟨hk, htk⟩ := Finset.mem_filter.1 hk
      exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hk, Finset.image_subset_image htk⟩
    · obtain ⟨hkF, htk⟩ := Finset.mem_filter.1 hk
      obtain ⟨k, hk', rfl⟩ := Finset.mem_image.1 hkF
      exact ⟨k, Finset.mem_filter.2 ⟨hk', hsub hts (hS k hk') htk⟩, rfl⟩
  · intro s hsc f hf g hg hsf hsg
    obtain ⟨f, hf', rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨g, hg', rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨s, hsf', rfl⟩ := Finset.subset_image_iff.1 hsf
    have hss : ↑s ⊆ S := (Finset.coe_subset.2 hsf').trans (hS f hf')
    rw [hcard hss] at hsc
    refine (hF.edge_connected s hsc f hf' g hg' hsf' (hsub hss (hS g hg') hsg)).lift
      (fun k : Finset V => k.image e) ?_
    rintro c d ⟨hc, hd, hsc', hsd, hcd⟩
    refine ⟨Finset.mem_image_of_mem _ hc, Finset.mem_image_of_mem _ hd,
      Finset.image_subset_image hsc', Finset.image_subset_image hsd, ?_⟩
    rw [← Finset.image_inter_of_injOn _ _ (he.mono (by
      rw [← Finset.coe_union]
      exact fun y hy => (Finset.mem_union.1 hy).elim (@hS c hc y) (@hS d hd y))),
      hcard ((Finset.coe_subset.2 Finset.inter_subset_left).trans (hS c hc)), hcd]

end Canon.Bistellar
