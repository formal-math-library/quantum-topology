/-
Regions given by sets of named tetrahedra.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.MarkedExchange
import Canon.Lemmas.Topology.TetrahedralGluing.Naming
import Mathlib.Data.Finset.Powerset

/-!
# Regions

A region is a finite set of named tetrahedra, sets of four names, with named ports, in which every
triangle of names occurs twice or not at all.  It is realised by a patch, unique up to
isomorphism.  Rewriting a region by the vertex sets of a 2–3 or 1–4 move is that move of the
patches in every marked surrounding.
-/

open Equiv Finset

namespace TetrahedralGluing

variable {U B : Type} [DecidableEq U]

/-- The triangle of names of a port. -/
def portTriangle (w : B → Fin 4 → U) (b : B) : Finset U :=
  (univ.erase 3).image (w b)

variable [Fintype B]

/-- The number of tetrahedra and ports with a triangle of names. -/
def triangleDegree (F : Finset (Finset U)) (w : B → Fin 4 → U) (t : Finset U) : ℕ :=
  (F.filter (t ⊆ ·)).card + (univ.filter fun b => portTriangle w b = t).card

/-- A set of named tetrahedra with named ports in which every triangle occurs twice or never. -/
structure IsRegion (F : Finset (Finset U)) (w : B → Fin 4 → U) : Prop where
  /-- A tetrahedron has four names. -/
  card_four : ∀ s ∈ F, s.card = 4
  /-- A port has three names. -/
  card_port : ∀ b, (portTriangle w b).card = 3
  /-- A port is known by its names. -/
  port_injective : ∀ b b', portTriangle w b = portTriangle w b' → b = b'
  /-- A triangle occurs twice or never. -/
  degree : ∀ t : Finset U, t.card = 3 → triangleDegree F w t = 0 ∨ triangleDegree F w t = 2

namespace Patch

variable {α : Type}

/-- The patch realises the region with these names. -/
structure Realises (P : Patch α B) (v : α → Fin 4 → U) (F : Finset (Finset U))
    (w : B → Fin 4 → U) : Prop where
  /-- The tetrahedra form a region. -/
  isRegion : IsRegion F w
  /-- The pairing keeps the names. -/
  isNaming : P.IsNaming v w
  /-- The tetrahedra are those of the region. -/
  mem_iff : ∀ s, s ∈ F ↔ ∃ i, univ.image (v i) = s

/-- The faces and ports with a triangle of names are as many as its tetrahedra and ports. -/
theorem card_filter_slotTriangle [Fintype α] {F : Finset (Finset U)} {w : B → Fin 4 → U}
    {v : α → Fin 4 → U} (hv : ∀ i, Function.Injective (v i))
    (hinj : ∀ i j, univ.image (v i) = univ.image (v j) → i = j)
    (hF : ∀ s, s ∈ F ↔ ∃ i, univ.image (v i) = s) {t : Finset U} (ht : t.card = 3) :
    (univ.filter fun x : α × Fin 4 ⊕ B => Patch.slotTriangle v w x = t).card =
      triangleDegree F w t := by
  classical
  have hsplit : (univ.filter fun x : α × Fin 4 ⊕ B => Patch.slotTriangle v w x = t) =
      (univ.filter fun f : α × Fin 4 => Patch.slotTriangle v w (.inl f) = t).disjSum
        (univ.filter fun b => portTriangle w b = t) := by
    ext x
    rcases x with f | b
    · simp
    · simp only [mem_filter, mem_univ, true_and, inr_mem_disjSum]
      rfl
  rw [hsplit, card_disjSum, triangleDegree]
  congr 1
  refine card_bij (fun f _ => univ.image (v f.1)) (fun f hf => ?_) (fun f hf g hg e => ?_)
    fun s hs => ?_
  · simp only [mem_filter, mem_univ, true_and] at hf ⊢
    exact ⟨(hF _).2 ⟨f.1, rfl⟩, hf ▸ image_subset_image (subset_univ _)⟩
  · simp only [mem_filter, mem_univ, true_and] at hf hg
    obtain ⟨i, a⟩ := f
    obtain ⟨j, b⟩ := g
    obtain rfl := hinj i j e
    refine Prod.ext rfl ?_
    by_contra hab
    have hm : v i a ∈ Patch.slotTriangle v w (.inl (i, b)) :=
      mem_image_of_mem _ (mem_erase.2 ⟨hab, mem_univ a⟩)
    rw [hg, ← hf] at hm
    obtain ⟨c, hc, hca⟩ := mem_image.1 hm
    exact (mem_erase.1 hc).1 (hv i hca)
  · simp only [mem_filter] at hs
    obtain ⟨i, rfl⟩ := (hF s).1 hs.1
    have hc : (univ.filter fun a => v i a ∈ t).card = 3 := by
      rw [← ht]
      refine card_bij (fun a _ => v i a) (fun a ha => (mem_filter.1 ha).2)
        (fun a _ a' _ e => hv i e) fun u hu => ?_
      obtain ⟨a, -, rfl⟩ := mem_image.1 (hs.2 hu)
      exact ⟨a, mem_filter.2 ⟨mem_univ a, hu⟩, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a, v i a ∉ t := by
      by_contra! hall
      rw [filter_true_of_mem fun a _ => hall a] at hc
      simp at hc
    refine ⟨(i, a), mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    refine (eq_of_subset_of_card_le (fun u hu => ?_) ?_).symm
    · obtain ⟨c, -, rfl⟩ := mem_image.1 (hs.2 hu)
      exact mem_image_of_mem _ (mem_erase.2 ⟨fun e => ha (by rw [← show c = a from e]; exact hu),
        mem_univ c⟩)
    · rw [ht]
      exact card_image_le.trans (card_erase_of_mem (mem_univ _)).le

/-- The named tetrahedra of a naming form a region. -/
theorem IsNaming.isRegion [Fintype α] {P : Patch α B} {v : α → Fin 4 → U}
    {w : B → Fin 4 → U} (h : P.IsNaming v w) :
    IsRegion (univ.image fun i => univ.image (v i)) w := by
  classical
  refine ⟨fun s hs => ?_, fun b => ?_, h.1.port_injective, fun t ht => ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hs
    rw [card_image_of_injective _ (h.1.injective i)]
    rfl
  · rw [portTriangle, card_image_of_injOn fun c hc c' hc' e => h.1.injOn_port b
      (mem_erase.1 hc).1 (mem_erase.1 hc').1 e, card_erase_of_mem (mem_univ _)]
    rfl
  rw [← card_filter_slotTriangle (w := w) h.1.injective h.1.eq_of_image_eq (fun s => by simp) ht]
  by_cases hne : ∃ x : α × Fin 4 ⊕ B, slotTriangle v w x = t
  · obtain ⟨x, rfl⟩ := hne
    refine .inr (card_eq_two.2 ⟨x, P.partner x, (P.partner_ne x).symm, ?_⟩)
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun hy => or_iff_not_imp_left.2 fun hyx => (h.partner_eq hyx hy).symm, ?_⟩
    rintro (rfl | rfl)
    exacts [rfl, h.slotTriangle_partner x]
  · push Not at hne
    exact .inl (card_eq_zero.2 (filter_false_of_mem fun x _ => hne x))

end Patch

namespace IsRegion

variable {F : Finset (Finset U)} {w : B → Fin 4 → U} {α : Type}

/-- The names of the tetrahedra of a region are named. -/
theorem isNamed (h : IsRegion F w) {v : α → Fin 4 → U} (hv : ∀ i, Function.Injective (v i))
    (hinj : ∀ i j, univ.image (v i) = univ.image (v j) → i = j)
    (hF : ∀ s, s ∈ F ↔ ∃ i, univ.image (v i) = s) : Patch.IsNamed v w := by
  classical
  have hport : ∀ b, Set.InjOn (w b) {c | c ≠ 3} := fun b => by
    have hc : ((univ.erase (3 : Fin 4)).image (w b)).card = (univ.erase (3 : Fin 4)).card := by
      rw [← portTriangle, h.card_port]
      rfl
    refine (Finset.card_image_iff.1 hc).mono ?_
    intro c hc
    simp only [Set.mem_ofPred_eq] at hc
    simp [hc]
  have : Fintype α := Fintype.ofInjective
    (fun i => (⟨univ.image (v i), (hF _).2 ⟨i, rfl⟩⟩ : F))
    fun i j e => hinj i j (congrArg Subtype.val e)
  have hinjOn : ∀ x : α × Fin 4 ⊕ B,
      Set.InjOn (Patch.slotName v w x) {c | c ≠ portLabel x} := by
    rintro (f | b)
    exacts [(hv f.1).injOn, hport b]
  have hcard : ∀ x : α × Fin 4 ⊕ B, (Patch.slotTriangle v w x).card = 3 := fun x => by
    rw [Patch.slotTriangle, card_image_of_injOn (fun c hc c' hc' =>
      hinjOn x (mem_erase.1 hc).1 (mem_erase.1 hc').1), card_erase_of_mem (mem_univ _)]
    rfl
  have htwo : ∀ x : α × Fin 4 ⊕ B,
      (univ.filter fun y => Patch.slotTriangle v w y = Patch.slotTriangle v w x).card = 2 := by
    intro x
    have hk := Patch.card_filter_slotTriangle (w := w) hv hinj hF (hcard x)
    rcases h.degree _ (hcard x) with hd | hd
    · rw [hd, card_eq_zero, filter_eq_empty_iff] at hk
      exact absurd rfl (hk (mem_univ x))
    · rw [hk, hd]
  refine ⟨hv, hport, hinj, fun x => ?_, fun x y z hy hz ey ez => ?_, fun b b' e => ?_⟩
  · have hm : x ∈ univ.filter fun y => Patch.slotTriangle v w y = Patch.slotTriangle v w x := by
      simp
    obtain ⟨y, hy, hne⟩ := exists_mem_ne (by rw [htwo x]; norm_num) x
    exact ⟨y, hne, (mem_filter.1 hy).2⟩
  · by_contra hyz
    have : ({x, y, z} : Finset (α × Fin 4 ⊕ B)).card ≤ 2 := by
      rw [← htwo x]
      refine card_le_card fun u hu => ?_
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> simp [ey, ez]
    rw [card_insert_of_notMem (by simp [hy.symm, hz.symm]), card_pair hyz] at this
    omega
  · exact h.port_injective b b' e

/-- Named tetrahedra of a region form a patch. -/
theorem exists_patch (h : IsRegion F w) {v : α → Fin 4 → U} (hv : ∀ i, Function.Injective (v i))
    (hinj : ∀ i j, univ.image (v i) = univ.image (v j) → i = j)
    (hF : ∀ s, s ∈ F ↔ ∃ i, univ.image (v i) = s) : ∃ P : Patch α B, P.Realises v F w :=
  let hn := h.isNamed hv hinj hF
  let ⟨P, hP⟩ := hn.exists_patch
  ⟨P, h, ⟨hn, hP⟩, hF⟩

omit [Fintype B] in
/-- A set of four names can be numbered. -/
theorem exists_enumeration {s : Finset U} (hs : s.card = 4) :
    ∃ f : Fin 4 → U, Function.Injective f ∧ univ.image f = s :=
  ⟨fun c => (s.equivFinOfCardEq hs).symm c,
    fun _ _ e => (s.equivFinOfCardEq hs).symm.injective (Subtype.ext e), by
    ext u
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨c, hc⟩ => hc ▸ ((s.equivFinOfCardEq hs).symm c).2,
      fun hu => ⟨s.equivFinOfCardEq hs ⟨u, hu⟩, by simp⟩⟩⟩

end IsRegion

/-- Two patches that realise one region are exchangeable with their marks. -/
theorem Patch.Realises.markedEquivalent {F : Finset (Finset U)} {w : B → Fin 4 → U}
    {α α' : Type} {P : Patch α B} {Q : Patch α' B} {v : α → Fin 4 → U} {v' : α' → Fin 4 → U}
    (hP : P.Realises v F w) (hQ : Q.Realises v' F w) (μ : U → Prop) :
    P.MarkedEquivalent (fun c => μ (v c.1 c.2)) Q fun c => μ (v' c.1 c.2) := by
  obtain ⟨e, π, hname, hr⟩ := hP.isNaming.exists_iso hQ.isNaming
    (fun i => (hQ.mem_iff _).1 ((hP.mem_iff _).2 ⟨i, rfl⟩))
    fun j => (hP.mem_iff _).1 ((hQ.mem_iff _).2 ⟨j, rfl⟩)
  exact .of_iso e π hr fun c => by simp [hname]

/-- The vertex sets of two tetrahedra with a common face. -/
def twoFacets : Finset (Finset (Fin 5)) :=
  univ.image fun i => univ.image fun c => Patch.twoVertex (i, c)

/-- The vertex sets of three tetrahedra around an axis. -/
def threeFacets : Finset (Finset (Fin 5)) :=
  univ.image fun i => univ.image fun c => Patch.threeVertex (i, c)

/-- The vertex set of one tetrahedron among five vertices. -/
def oneFacet : Finset (Finset (Fin 5)) :=
  univ.image fun i => univ.image fun c => Patch.oneVertex (i, c)

/-- The vertex sets of the cones over the faces of a tetrahedron. -/
def fourFacets : Finset (Finset (Fin 5)) :=
  univ.image fun i => univ.image fun c => Patch.fourVertex (i, c)

/-- The region with the tetrahedra `ν '' A` exchanged for `ν '' A'`. -/
def exchangeFacets (F : Finset (Finset U)) (ν : Fin 5 → U) (A A' : Finset (Finset (Fin 5))) :
    Finset (Finset U) :=
  (F \ A.image (·.image ν)) ∪ A'.image (·.image ν)

/-- A 2–3 or 1–4 move of regions; the new vertex of a 1–4 move is not marked. -/
inductive RegionStep (w : B → Fin 4 → U) (μ : U → Prop) :
    Finset (Finset U) → Finset (Finset U) → Prop
  /-- A 2–3 move: the new edge is absent before it. -/
  | twoThree {F : Finset (Finset U)} (ν : Fin 5 → U) (hF : IsRegion F w)
      (hν : Function.Injective ν) (hsub : twoFacets.image (·.image ν) ⊆ F)
      (habsent : ∀ s ∈ F, ν 3 ∈ s → ν 4 ∉ s) :
      RegionStep w μ F (exchangeFacets F ν twoFacets threeFacets)
  /-- A 1–4 move at one of several tetrahedra: the new vertex is absent before it. -/
  | oneFour {F : Finset (Finset U)} (ν : Fin 5 → U) (hF : IsRegion F w)
      (hν : Function.Injective ν) (hsub : oneFacet.image (·.image ν) ⊆ F)
      (habsent : ∀ s ∈ F, ν 4 ∉ s) (hμ : ¬μ (ν 4))
      (hrest : (F \ oneFacet.image (·.image ν)).Nonempty) :
      RegionStep w μ F (exchangeFacets F ν oneFacet fourFacets)

/-- The regions are joined by 2–3 and 1–4 moves and their inverses. -/
def RegionEquivalent (w : B → Fin 4 → U) (μ : U → Prop) :
    Finset (Finset U) → Finset (Finset U) → Prop :=
  Relation.EqvGen (RegionStep w μ)

section Exchange

variable {F : Finset (Finset U)} {w : B → Fin 4 → U} {ν : Fin 5 → U}
  {A A' : Finset (Finset (Fin 5))}

/-- An exchange inside five vertices keeps a region when every triangle among them keeps its
number of tetrahedra, loses both or gets two where it had none. -/
theorem IsRegion.exchange (hF : IsRegion F w) (hν : Function.Injective ν)
    (hA : A.image (·.image ν) ⊆ F) (hA' : ∀ s ∈ A', s.card = 4 ∧ s.image ν ∉ F)
    (ht : ∀ t : Finset (Fin 5), t.card = 3 →
      (A'.filter (t ⊆ ·)).card = (A.filter (t ⊆ ·)).card ∨
      (A'.filter (t ⊆ ·)).card = 0 ∧ (A.filter (t ⊆ ·)).card = 2 ∨
      (A'.filter (t ⊆ ·)).card = 2 ∧ (A.filter (t ⊆ ·)).card = 0 ∧
        triangleDegree F w (t.image ν) = 0) :
    IsRegion (exchangeFacets F ν A A') w := by
  refine ⟨fun s hs => ?_, hF.card_port, hF.port_injective, fun t ht3 => ?_⟩
  · rcases mem_union.1 hs with hs | hs
    · exact hF.card_four s (mem_sdiff.1 hs).1
    · obtain ⟨s₀, hs₀, rfl⟩ := mem_image.1 hs
      rw [card_image_of_injective _ hν, (hA' s₀ hs₀).1]
  have himg : ∀ D : Finset (Finset (Fin 5)), ((D.image (·.image ν)).filter (t ⊆ ·)).card =
      (D.filter fun s => t ⊆ s.image ν).card := fun D => by
    rw [filter_image, card_image_of_injective _ (image_injective hν)]
  have hdisj : Disjoint (F \ A.image (·.image ν)) (A'.image (·.image ν)) :=
    disjoint_left.2 fun s hs hs' => by
      obtain ⟨s₀, hs₀, rfl⟩ := mem_image.1 hs'
      exact (hA' s₀ hs₀).2 (mem_sdiff.1 hs).1
  have hsum : triangleDegree (exchangeFacets F ν A A') w t +
      (A.filter fun s => t ⊆ s.image ν).card =
        triangleDegree F w t + (A'.filter fun s => t ⊆ s.image ν).card := by
    have h1 : ((exchangeFacets F ν A A').filter (t ⊆ ·)).card +
        ((A.image (·.image ν)).filter (t ⊆ ·)).card =
          (F.filter (t ⊆ ·)).card + ((A'.image (·.image ν)).filter (t ⊆ ·)).card := by
      rw [exchangeFacets, filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj),
        ← card_sdiff_add_card_eq_card (filter_subset_filter _ hA)]
      have : F.filter (t ⊆ ·) \ (A.image (·.image ν)).filter (t ⊆ ·) =
          (F \ A.image (·.image ν)).filter (t ⊆ ·) := by
        ext s
        simp only [mem_sdiff, mem_filter]
        tauto
      rw [this]
      omega
    rw [himg, himg] at h1
    simp only [triangleDegree]
    omega
  by_cases hrange : t ⊆ univ.image ν
  · obtain ⟨t₀, -, rfl⟩ := subset_image_iff.1 hrange
    have ht₀ : t₀.card = 3 := (card_image_of_injective _ hν).symm.trans ht3
    have hiff : ∀ D : Finset (Finset (Fin 5)),
        (D.filter fun s => t₀.image ν ⊆ s.image ν) = D.filter (t₀ ⊆ ·) := fun D =>
      filter_congr fun s _ => image_subset_image_iff hν
    rw [hiff, hiff] at hsum
    have hle : (A.filter (t₀ ⊆ ·)).card ≤ triangleDegree F w (t₀.image ν) := by
      rw [← hiff A, ← himg]
      exact (card_le_card (filter_subset_filter _ hA)).trans (Nat.le_add_right _ _)
    have hdeg := hF.degree _ ht3
    rcases ht t₀ ht₀ with e | e | ⟨e, e', e''⟩ <;> omega
  · have hnone : ∀ D : Finset (Finset (Fin 5)),
        (D.filter fun s => t ⊆ s.image ν) = ∅ := fun D => by
      refine filter_eq_empty_iff.2 fun s _ hs => hrange (hs.trans ?_)
      exact image_subset_image (subset_univ s)
    rw [hnone, hnone, card_empty, add_zero, add_zero] at hsum
    rw [hsum]
    exact hF.degree t ht3

/-- Regions that differ by an exchange inside five vertices are realised by patches that differ
by the exchange of the inner patches. -/
theorem IsRegion.exchange_markedEquivalent {αX αY BX α α' : Type} [Fintype αX] [Fintype αY]
    {X : Patch αX BX} {Y : Patch αY BX} {κX : αX × Fin 4 → Fin 5} {κY : αY × Fin 4 → Fin 5}
    (hF : IsRegion F w) (hν : Function.Injective ν)
    (hF' : IsRegion (exchangeFacets F ν A A') w) (hA' : ∀ s ∈ A', s.image ν ∉ F)
    (hAX : A = univ.image fun i => univ.image fun c => κX (i, c))
    (hAY : A' = univ.image fun i => univ.image fun c => κY (i, c))
    (hsub : A.image (·.image ν) ⊆ F)
    (hκX : (∀ i c d, κX (i, c) = κX (i, d) → c = d) ∧
      ∀ i j, (univ.image fun c => κX (i, c)) = (univ.image fun c => κX (j, c)) → i = j)
    (hκY : (∀ i c d, κY (i, c) = κY (i, d) → c = d) ∧
      ∀ i j, (univ.image fun c => κY (i, c)) = (univ.image fun c => κY (j, c)) → i = j)
    (hX : ∀ f g, X.partner (.inl f) = .inl g →
      ∀ c, c ≠ f.2 → κX (g.1, X.map (.inl f) c) = κX (f.1, c))
    (hY : ∀ f g, Y.partner (.inl f) = .inl g →
      ∀ c, c ≠ f.2 → κY (g.1, Y.map (.inl f) c) = κY (f.1, c))
    (hXY : ∀ b c, c ≠ 3 → κX ((X.portFace b).1, X.map (.inr b) c) =
      κY ((Y.portFace b).1, Y.map (.inr b) c))
    (μ : U → Prop)
    (hstep : ∀ {τ : Type} (C : Context τ BX) (m : τ × Fin 4 → Prop),
      ((F \ A.image (·.image ν)).Nonempty → Nonempty τ) →
      TetrahedralGluing.MarkedEquivalent (X.withMarks C m fun c => μ (ν (κX c)))
        (Y.withMarks C m fun c => μ (ν (κY c))))
    {P : Patch α B} {Q : Patch α' B} {v : α → Fin 4 → U} {v' : α' → Fin 4 → U}
    (hP : P.Realises v F w) (hQ : Q.Realises v' (exchangeFacets F ν A A') w) :
    P.MarkedEquivalent (fun c => μ (v c.1 c.2)) Q fun c => μ (v' c.1 c.2) := by
  classical
  choose enum henum using fun s : {s // s ∈ F \ A.image (·.image ν)} =>
    IsRegion.exists_enumeration (hF.card_four s.1 (mem_sdiff.1 s.2).1)
  have build : ∀ {αZ : Type} [Fintype αZ] (D : Finset (Finset (Fin 5)))
      (κ : αZ × Fin 4 → Fin 5) (G : Finset (Finset U)), IsRegion G w →
      G = (F \ A.image (·.image ν)) ∪ D.image (·.image ν) →
      (∀ s ∈ D, s.image ν ∉ F \ A.image (·.image ν)) →
      (D = univ.image fun i => univ.image fun c => κ (i, c)) →
      (∀ i c d, κ (i, c) = κ (i, d) → c = d) →
      (∀ i j, (univ.image fun c => κ (i, c)) = (univ.image fun c => κ (j, c)) → i = j) →
      ∃ R : Patch ({s // s ∈ F \ A.image (·.image ν)} ⊕ αZ) B,
        R.Realises (Sum.elim enum fun i c => ν (κ (i, c))) G w := by
    intro αZ _ D κ G hG hGeq hdisj hD hk1 hk2
    have himg : ∀ i, univ.image (fun c => ν (κ (i, c))) =
        (univ.image fun c => κ (i, c)).image ν := fun i => by rw [image_image]; rfl
    refine hG.exists_patch ?_ ?_ fun s => ?_
    · rintro (s | i)
      · exact (henum s).1
      · exact fun c d e => hk1 i c d (hν e)
    · rintro (s | i) (s' | j) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
      · rw [(henum s).2, (henum s').2] at e
        exact congrArg Sum.inl (Subtype.ext e)
      · rw [(henum s).2, himg] at e
        exact absurd (e ▸ s.2) (hdisj _ (hD ▸ mem_image_of_mem _ (mem_univ j)))
      · rw [(henum s').2, himg] at e
        exact absurd (e.symm ▸ s'.2) (hdisj _ (hD ▸ mem_image_of_mem _ (mem_univ i)))
      · rw [himg, himg] at e
        exact congrArg Sum.inr (hk2 i j (image_injective hν e))
    · rw [hGeq, mem_union, Sum.exists]
      refine or_congr ⟨fun hs => ⟨⟨s, hs⟩, (henum _).2⟩, ?_⟩ ⟨fun hs => ?_, ?_⟩
      · rintro ⟨s', rfl⟩
        rw [Sum.elim_inl, (henum s').2]
        exact s'.2
      · obtain ⟨s₀, hs₀, rfl⟩ := mem_image.1 hs
        rw [hD] at hs₀
        obtain ⟨i, -, rfl⟩ := mem_image.1 hs₀
        exact ⟨i, himg i⟩
      · rintro ⟨i, rfl⟩
        rw [Sum.elim_inr, himg, hD]
        exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ i))
  obtain ⟨P₀, hP₀⟩ := build A κX F hF (by rw [sdiff_union_of_subset hsub])
    (fun s hs h => (mem_sdiff.1 h).2 (mem_image_of_mem _ hs)) hAX hκX.1 hκX.2
  obtain ⟨Q₀, hQ₀⟩ := build A' κY _ hF' rfl (fun s hs h => hA' s hs (mem_sdiff.1 h).1) hAY
    hκY.1 hκY.2
  refine (hP.markedEquivalent hP₀ μ).trans (.trans ?_ (hQ₀.markedEquivalent hQ μ))
  have hsplit : ∀ {αZ : Type} (κ : αZ × Fin 4 → Fin 5),
      (fun c : ({s // s ∈ F \ A.image (·.image ν)} ⊕ αZ) × Fin 4 =>
        μ (Sum.elim enum (fun i d => ν (κ (i, d))) c.1 c.2)) =
      fun c => Sum.elim (fun g => μ (enum g c.2)) (fun i => μ (ν (κ (i, c.2)))) c.1 :=
    fun κ => funext fun c => by rcases c with ⟨g | i, a⟩ <;> rfl
  rw [hsplit κX, hsplit κY]
  exact Patch.MarkedEquivalent.inside (fun τ C => hP₀.isNaming.exists_assemble_eq hQ₀.isNaming
    (fun f g h c hc => congrArg ν (hX f g h c hc)) (fun f g h c hc => congrArg ν (hY f g h c hc))
    (fun b c hc => congrArg ν (hXY b c hc)) C)
    (fun _ C m h => hstep C m fun ⟨s, hs⟩ => h ⟨⟨s, hs⟩⟩) fun c => μ (enum c.1 c.2)

end Exchange

namespace RegionStep

variable {F F' : Finset (Finset U)} {w : B → Fin 4 → U} {μ : U → Prop}

/-- A move of regions starts at a region. -/
theorem isRegion_left (h : RegionStep w μ F F') : IsRegion F w := by
  cases h <;> assumption

/-- A move of regions ends at a region. -/
theorem isRegion_right (h : RegionStep w μ F F') : IsRegion F' w := by
  rcases h with ⟨ν, hF, hν, hsub, habsent⟩ | ⟨ν, hF, hν, hsub, habsent, -, -⟩
  · refine hF.exchange hν hsub (fun s hs => ?_) fun t ht => ?_
    · have key : ∀ s ∈ threeFacets, s.card = 4 ∧ 3 ∈ s ∧ 4 ∈ s := by decide +kernel
      obtain ⟨h1, h2, h3⟩ := key s hs
      exact ⟨h1, fun h => habsent _ h (mem_image_of_mem _ h2) (mem_image_of_mem _ h3)⟩
    have key : ∀ t ∈ (univ : Finset (Fin 5)).powersetCard 3,
        (threeFacets.filter (t ⊆ ·)).card = (twoFacets.filter (t ⊆ ·)).card ∨
        (threeFacets.filter (t ⊆ ·)).card = 0 ∧ (twoFacets.filter (t ⊆ ·)).card = 2 ∨
        (threeFacets.filter (t ⊆ ·)).card = 2 ∧ (twoFacets.filter (t ⊆ ·)).card = 0 ∧
          3 ∈ t ∧ 4 ∈ t := by
      decide +kernel
    rcases key t (by simp [mem_powersetCard, ht]) with e | e | ⟨e, e', h3, h4⟩
    · exact .inl e
    · exact .inr (.inl e)
    refine .inr (.inr ⟨e, e', ?_⟩)
    have ht3 : (t.image ν).card = 3 := by rw [card_image_of_injective _ hν, ht]
    have hnone : (F.filter (t.image ν ⊆ ·)).card = 0 := card_eq_zero.2 (filter_eq_empty_iff.2
      fun s hs h => habsent s hs (h (mem_image_of_mem _ h3)) (h (mem_image_of_mem _ h4)))
    rcases hF.degree _ ht3 with hd | hd
    · exact hd
    · exfalso
      classical
      rw [triangleDegree, hnone, zero_add] at hd
      obtain ⟨b, b', hne, hbb⟩ := card_eq_two.1 hd
      have hb : b ∈ univ.filter fun b => portTriangle w b = t.image ν := by simp [hbb]
      have hb' : b' ∈ univ.filter fun b => portTriangle w b = t.image ν := by simp [hbb]
      exact hne (hF.port_injective _ _ ((mem_filter.1 hb).2.trans (mem_filter.1 hb').2.symm))
  · refine hF.exchange hν hsub (fun s hs => ?_) fun t ht => ?_
    · have key : ∀ s ∈ fourFacets, s.card = 4 ∧ 4 ∈ s := by decide +kernel
      obtain ⟨h1, h2⟩ := key s hs
      exact ⟨h1, fun h => habsent _ h (mem_image_of_mem _ h2)⟩
    have key : ∀ t ∈ (univ : Finset (Fin 5)).powersetCard 3,
        (fourFacets.filter (t ⊆ ·)).card = (oneFacet.filter (t ⊆ ·)).card ∨
        (fourFacets.filter (t ⊆ ·)).card = 2 ∧ (oneFacet.filter (t ⊆ ·)).card = 0 ∧ 4 ∈ t := by
      decide +kernel
    rcases key t (by simp [mem_powersetCard, ht]) with e | ⟨e, e', h4⟩
    · exact .inl e
    refine .inr (.inr ⟨e, e', ?_⟩)
    have ht3 : (t.image ν).card = 3 := by rw [card_image_of_injective _ hν, ht]
    have hnone : (F.filter (t.image ν ⊆ ·)).card = 0 := card_eq_zero.2 (filter_eq_empty_iff.2
      fun s hs h => habsent s hs (h (mem_image_of_mem _ h4)))
    rcases hF.degree _ ht3 with hd | hd
    · exact hd
    · exfalso
      classical
      rw [triangleDegree, hnone, zero_add] at hd
      obtain ⟨b, b', hne, hbb⟩ := card_eq_two.1 hd
      have hb : b ∈ univ.filter fun b => portTriangle w b = t.image ν := by simp [hbb]
      have hb' : b' ∈ univ.filter fun b => portTriangle w b = t.image ν := by simp [hbb]
      exact hne (hF.port_injective _ _ ((mem_filter.1 hb).2.trans (mem_filter.1 hb').2.symm))

/-- A move of regions is a move of the patches that realise them. -/
theorem markedEquivalent (h : RegionStep w μ F F') {α α' : Type} {P : Patch α B}
    {Q : Patch α' B} {v : α → Fin 4 → U} {v' : α' → Fin 4 → U} (hP : P.Realises v F w)
    (hQ : Q.Realises v' F' w) :
    P.MarkedEquivalent (fun c => μ (v c.1 c.2)) Q fun c => μ (v' c.1 c.2) := by
  have hF' := h.isRegion_right
  rcases h with ⟨ν, hF, hν, hsub, habsent⟩ | ⟨ν, hF, hν, hsub, habsent, hμ, hrest⟩
  · refine hF.exchange_markedEquivalent (X := Patch.twoBipyramid) (Y := Patch.threeBipyramid)
      (κX := Patch.twoVertex) (κY := Patch.threeVertex) hν hF' (fun s hs h => ?_) rfl rfl hsub
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) μ (fun C m h => ?_) hP hQ
    · have key : ∀ s ∈ threeFacets, 3 ∈ s ∧ 4 ∈ s := by decide +kernel
      exact habsent _ h (mem_image_of_mem _ (key s hs).1) (mem_image_of_mem _ (key s hs).2)
    · exact Relation.EqvGen.rel _ _ (.twoThree C m fun i => μ (ν i))
  · refine hF.exchange_markedEquivalent (X := Patch.tetrahedron) (Y := Patch.coneTetrahedra)
      (κX := Patch.oneVertex) (κY := Patch.fourVertex) hν hF' (fun s hs h => ?_) rfl rfl hsub
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) μ (fun C m h => ?_) hP hQ
    · have key : ∀ s ∈ fourFacets, 4 ∈ s := by decide +kernel
      exact habsent _ h (mem_image_of_mem _ (key s hs))
    · have := h hrest
      exact Relation.EqvGen.rel _ _ (.oneFour C m (fun i => μ (ν i)) hμ)

end RegionStep

namespace RegionEquivalent

variable {F F' : Finset (Finset U)} {w : B → Fin 4 → U} {μ : U → Prop}

/-- Equivalent regions are both regions or neither. -/
theorem isRegion_iff (h : RegionEquivalent w μ F F') : IsRegion F w ↔ IsRegion F' w := by
  induction h with
  | rel _ _ h => exact iff_of_true h.isRegion_left h.isRegion_right
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Equivalent regions are realised by exchangeable patches. -/
theorem markedEquivalent (h : RegionEquivalent w μ F F') {α α' : Type} {P : Patch α B}
    {Q : Patch α' B} {v : α → Fin 4 → U} {v' : α' → Fin 4 → U} (hP : P.Realises v F w)
    (hQ : Q.Realises v' F' w) :
    P.MarkedEquivalent (fun c => μ (v c.1 c.2)) Q fun c => μ (v' c.1 c.2) := by
  induction h generalizing α α' with
  | rel _ _ h => exact h.markedEquivalent hP hQ
  | refl _ => exact hP.markedEquivalent hQ μ
  | symm _ _ _ ih => exact (ih hQ hP).symm
  | trans F₁ F₂ F₃ h₁₂ h₂₃ ih ih' =>
    classical
    have hF₂ : IsRegion F₂ w := (RegionEquivalent.isRegion_iff h₁₂).1 hP.isRegion
    choose enum henum using fun s : {s // s ∈ F₂} =>
      IsRegion.exists_enumeration (hF₂.card_four s.1 s.2)
    obtain ⟨R, hR⟩ := hF₂.exists_patch (v := enum) (fun s => (henum s).1)
      (fun s s' e => Subtype.ext (by rw [← (henum s).2, e, (henum s').2]))
      fun s => ⟨fun hs => ⟨⟨s, hs⟩, (henum _).2⟩, fun ⟨s', hs'⟩ => hs' ▸ (henum s').2 ▸ s'.2⟩
    exact (ih hP hR).trans (ih' hR hQ)

end RegionEquivalent

end TetrahedralGluing
