import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Function
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Smoothing

/-!
# Leaving out markers

A state on a smaller set of crossings follows another one by first return when its successor is
the next visit at a crossing of the smaller set. The components that avoid these crossings become
free circles, and the skein functions of the two states agree.
-/

namespace Canon

namespace SkeinState

variable {X X' : Type*} {ι : X' → X} {σ : Equiv.Perm (X × Bool)} {σ' : Equiv.Perm (X' × Bool)}

/-- The first visit at or after `w` to a crossing in the image of `ι` is the image of `u`. -/
def FirstHit (σ : Equiv.Perm (X × Bool)) (ι : X' → X) (w : X × Bool) (u : X' × Bool) : Prop :=
  ∃ l, IsPath σ w l (Prod.map ι id u) ∧ ∀ a ∈ l, a.1 ∉ Set.range ι

/-- The successor `σ'` is the first return of `σ` to the image of `ι`. -/
def IsReturn (σ : Equiv.Perm (X × Bool)) (σ' : Equiv.Perm (X' × Bool)) (ι : X' → X) : Prop :=
  ∀ w, FirstHit σ ι (σ (Prod.map ι id w)) (σ' w)

/-- A visit in the image is its own first hit. -/
lemma firstHit_self (u : X' × Bool) : FirstHit σ ι (Prod.map ι id u) u :=
  ⟨[], rfl, by simp⟩

/-- A visit outside the image has the same first hit as the next visit. -/
lemma FirstHit.next {w : X × Bool} {u : X' × Bool} (h : FirstHit σ ι w u)
    (hw : w.1 ∉ Set.range ι) : FirstHit σ ι (σ w) u := by
  obtain ⟨l, hl, hav⟩ := h
  cases l with
  | nil => exact absurd ⟨u.1, (congrArg Prod.fst hl).symm⟩ hw
  | cons a l => exact ⟨l, hl.2, fun c hc => hav c (List.mem_cons_of_mem a hc)⟩

/-- The only first hit of a visit in the image is that visit. -/
lemma FirstHit.eq_of_map (hι : Function.Injective ι) {u u' : X' × Bool}
    (h : FirstHit σ ι (Prod.map ι id u) u') : u' = u := by
  obtain ⟨l, hl, hav⟩ := h
  cases l with
  | nil => exact (hι.prodMap Function.injective_id hl).symm
  | cons a l =>
    obtain ⟨rfl, -⟩ := hl
    exact absurd ⟨u.1, rfl⟩ (hav _ (List.mem_cons_self ..))

/-- The first hit of a visit is unique. -/
lemma FirstHit.eq (hι : Function.Injective ι) {w : X × Bool} {u u' : X' × Bool}
    (h : FirstHit σ ι w u) (h' : FirstHit σ ι w u') : u = u' := by
  obtain ⟨l, hl, hav⟩ := h
  induction l generalizing w with
  | nil =>
    obtain rfl : w = Prod.map ι id u := hl
    exact (h'.eq_of_map hι).symm
  | cons a l ih =>
    obtain ⟨rfl, hl⟩ := hl
    exact ih (h'.next (hav a (List.mem_cons_self ..))) hl
      fun c hc => hav c (List.mem_cons_of_mem a hc)

/-- A path that ends in the image has a first hit. -/
lemma exists_firstHit_of_isPath {w : X × Bool} {l : List (X × Bool)} {u : X' × Bool}
    (h : IsPath σ w l (Prod.map ι id u)) : ∃ u', FirstHit σ ι w u' := by
  induction l generalizing w with
  | nil =>
    obtain rfl : w = Prod.map ι id u := h
    exact ⟨u, firstHit_self u⟩
  | cons a l ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨y, c⟩ := a
    by_cases hy : y ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hy
      exact ⟨(x, c), firstHit_self (x, c)⟩
    · obtain ⟨u', m, hm, hav⟩ := ih h
      exact ⟨u', (y, c) :: m, ⟨rfl, hm⟩, List.forall_mem_cons.2 ⟨hy, hav⟩⟩

/-- A visit on the cycle of a visit in the image has a first hit. -/
lemma exists_firstHit_of_sameCycle [Finite X] {w : X × Bool} {u : X' × Bool}
    (h : σ.SameCycle w (Prod.map ι id u)) : ∃ u', FirstHit σ ι w u' := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  refine exists_firstHit_of_isPath (l := List.iterate σ w k) (u := u) ?_
  rw [← hk, Equiv.Perm.coe_pow]
  exact isPath_iterate σ w k

open Classical in
/-- The visits of the smaller state among those of a list. -/
noncomputable def restrictList (ι : X' → X) (l : List (X × Bool)) : List (X' × Bool) :=
  l.filterMap (Function.partialInv (Prod.map ι id))

/-- The visits of a restricted list are those whose images are listed. -/
lemma mem_restrictList (hι : Function.Injective ι) {l : List (X × Bool)} {u : X' × Bool} :
    u ∈ restrictList ι l ↔ Prod.map ι id u ∈ l := by
  classical
  have hπ : Function.Injective (Prod.map ι (id : Bool → Bool)) :=
    hι.prodMap Function.injective_id
  simp only [restrictList, List.mem_filterMap]
  refine ⟨fun ⟨a, ha, h⟩ => ?_, fun h => ⟨_, h, Function.partialInv_left hπ u⟩⟩
  rwa [(hπ.isPartialInv u a).1 h]

/-- A path restricts to a path of the first-return map between the first hits of its ends. -/
lemma IsPath.restrict (hι : Function.Injective ι) (h : IsReturn σ σ' ι) {w w' : X × Bool}
    {l : List (X × Bool)} {u u' : X' × Bool} (hl : IsPath σ w l w') (hu : FirstHit σ ι w u)
    (hu' : FirstHit σ ι w' u') : IsPath σ' u (restrictList ι l) u' := by
  classical
  have hπ : Function.Injective (Prod.map ι (id : Bool → Bool)) :=
    hι.prodMap Function.injective_id
  induction l generalizing w u with
  | nil =>
    obtain rfl : w = w' := hl
    exact hu.eq hι hu'
  | cons a l ih =>
    obtain ⟨rfl, hl⟩ := hl
    obtain ⟨y, c⟩ := a
    by_cases hy : y ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hy
      obtain rfl : u = (x, c) := FirstHit.eq_of_map (u := (x, c)) hι hu
      rw [restrictList, List.filterMap_cons,
        show ((ι x, c) : X × Bool) = Prod.map ι id (x, c) from rfl, Function.partialInv_left hπ]
      exact ⟨rfl, ih hl (h (x, c))⟩
    · have hnone : Function.partialInv (Prod.map ι id) ((y, c) : X × Bool) = none :=
        Option.eq_none_iff_forall_not_mem.2 fun u hu' => hy ⟨u.1, by
          have := (hπ.isPartialInv u (y, c)).1 hu'
          exact congrArg Prod.fst this⟩
      rw [restrictList, List.filterMap_cons, hnone]
      exact ih hl (hu.next hy)

variable [Finite X]

open Classical in
/-- The components that avoid the image, as blocks; every other visit has a first hit. -/
lemma IsReturn.exists_avoiding (h : IsReturn σ σ' ι) :
    ∃ E : List (List (X × Bool)), (∀ b ∈ E, IsBlock σ b) ∧ E.flatten.Nodup ∧
      (∀ a ∈ E.flatten, a.1 ∉ Set.range ι) ∧ ∀ a, a ∉ E.flatten → ∃ u, FirstHit σ ι a u := by
  have := Fintype.ofFinite (X × Bool)
  let A := (Finset.univ.filter fun a => ∃ u, FirstHit σ ι a u).toList
  have hmem : ∀ a, a ∈ A ↔ ∃ u, FirstHit σ ι a u := fun a => by simp [A]
  have hinv : ∀ a, σ a ∈ A ↔ a ∈ A := fun a => by
    rw [hmem, hmem]
    obtain ⟨y, c⟩ := a
    by_cases hy : y ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hy
      exact iff_of_true ⟨_, h (x, c)⟩ ⟨(x, c), firstHit_self (x, c)⟩
    · refine ⟨fun ⟨u, l, hl, hav⟩ => ⟨u, (y, c) :: l, ⟨rfl, hl⟩, ?_⟩, fun ⟨u, hu⟩ =>
          ⟨u, hu.next hy⟩⟩
      exact List.forall_mem_cons.2 ⟨hy, hav⟩
  obtain ⟨E, hE, hnd, hcompl⟩ := exists_blocks A (Finset.nodup_toList _) hinv
  refine ⟨E, hE, hnd.of_append_right, fun a ha => ?_, fun a ha => ?_⟩
  · rintro ⟨x, hx⟩
    exact (List.nodup_append.1 hnd).2.2 a ((hmem a).2 ⟨(x, a.2), by
      simpa [Prod.map, hx] using firstHit_self (σ := σ) (ι := ι) (x, a.2)⟩) a ha rfl
  · have := hcompl a
    exact (hmem a).1 ((List.mem_append.1 this).resolve_right ha)

/-- A traversal of the larger state gives one of the smaller state. -/
lemma IsReturn.exists_isTraversal (h : IsReturn σ σ' ι) (hι : Function.Injective ι)
    {E : List (List (X × Bool))} (hE : ∀ b ∈ E, IsBlock σ b) (hEnd : E.flatten.Nodup)
    (hav : ∀ a ∈ E.flatten, a.1 ∉ Set.range ι)
    (hhit : ∀ a, a ∉ E.flatten → ∃ u, FirstHit σ ι a u) :
    ∃ Rb : List (List (X × Bool)),
      IsTraversal σ (E ++ Rb) ∧ IsTraversal σ' (Rb.map (restrictList ι)) := by
  classical
  obtain ⟨Rb, hRb, hndR, hcompl⟩ :=
    exists_blocks E.flatten hEnd (mem_flatten_iff_of_isBlock hE)
  refine ⟨Rb, ⟨fun b hb => (List.mem_append.1 hb).elim (hE b) (hRb b), by simpa using hndR,
    fun a => by simpa using hcompl a⟩, ?_⟩
  have hflat : (Rb.map (restrictList ι)).flatten = restrictList ι Rb.flatten := by
    simp only [restrictList, List.filterMap_flatten]; rfl
  refine ⟨fun b hb => ?_, ?_, fun u => ?_⟩
  · obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
    obtain ⟨hne, w, hw⟩ := hRb b₀ hb₀
    have hwb : w ∈ b₀ := by
      cases b₀ with
      | nil => exact absurd rfl hne
      | cons a l => simp [hw.1]
    have hwE : w ∉ E.flatten := fun hwE =>
      (List.nodup_append.1 hndR).2.2 w hwE w (List.mem_flatten.2 ⟨b₀, hb₀, hwb⟩) rfl
    obtain ⟨u, hu⟩ := hhit w hwE
    refine ⟨List.ne_nil_of_mem (a := u) ((mem_restrictList hι).2 ?_), u, hw.restrict hι h hu hu⟩
    obtain ⟨l, hl, -⟩ := hu
    refine (mem_iff_of_sameCycle (fun a => (hRb b₀ hb₀).apply_mem_iff) ?_).1 hwb
    rw [hl.eq_iterate.2, ← Equiv.Perm.coe_pow]
    exact Equiv.Perm.sameCycle_pow_right.2 (.refl _ _)
  · rw [hflat]
    refine List.Nodup.filterMap (fun a a' u ha ha' => ?_) hndR.of_append_right
    have hπ : Function.Injective (Prod.map ι (id : Bool → Bool)) :=
      hι.prodMap Function.injective_id
    rw [← (hπ.isPartialInv u a).1 ha, ← (hπ.isPartialInv u a').1 ha']
  · rw [hflat, mem_restrictList hι]
    have := hcompl (Prod.map ι id u)
    simp only [List.mem_append] at this
    exact this.resolve_left fun h => hav _ h ⟨u.1, rfl⟩

/-- The number of cycles is that of the first-return map plus the blocks that avoid the image. -/
lemma IsReturn.numCycles_eq [Finite X'] (h : IsReturn σ σ' ι) (hι : Function.Injective ι)
    {E : List (List (X × Bool))} (hE : ∀ b ∈ E, IsBlock σ b) (hEnd : E.flatten.Nodup)
    (hav : ∀ a ∈ E.flatten, a.1 ∉ Set.range ι)
    (hhit : ∀ a, a ∉ E.flatten → ∃ u, FirstHit σ ι a u) :
    numCycles σ = numCycles σ' + E.length := by
  obtain ⟨Rb, h₁, h₂⟩ := h.exists_isTraversal hι hE hEnd hav hhit
  rw [← h₁.length_eq, ← h₂.length_eq]
  simp [add_comm]

omit [Finite X] in
/-- A function unchanged at each step of a path has equal values at its ends. -/
lemma IsPath.apply_eq {α : Type*} {f : X × Bool → α} {w w' : X × Bool} {l : List (X × Bool)}
    (hl : IsPath σ w l w') (hf : ∀ a ∈ l, f (σ a) = f a) : f w = f w' := by
  induction l generalizing w with
  | nil => exact congrArg f hl
  | cons a l ih =>
    obtain ⟨rfl, hl⟩ := hl
    rw [← ih hl fun c hc => hf c (List.mem_cons_of_mem a hc), hf a (List.mem_cons_self ..)]

omit [Finite X] in
open Classical in
/-- Adding markers to a flat state leaves it flat. -/
lemma IsFlat.of_isReturn [DecidableEq X] [DecidableEq X'] (h : IsReturn σ σ' ι)
    (hι : Function.Injective ι) {S' : Finset X'} (hflat : IsFlat σ' S') :
    IsFlat σ (S'.map ⟨ι, hι⟩) := by
  intro Z hZ
  have hmem : ∀ {a : X × Bool}, a.1 ∉ Set.range ι → a.1 ∉ S'.map ⟨ι, hι⟩ := fun ha hS => by
    obtain ⟨x, -, hx⟩ := Finset.mem_map.1 hS
    exact ha ⟨x, hx⟩
  have hret : ∀ u, Z (σ (Prod.map ι id u)) = Z (Prod.map ι id (σ' u)) := fun u => by
    obtain ⟨l, hl, hav⟩ := h u
    exact hl.apply_eq fun a ha => hZ.1 a (hmem (hav a ha))
  have hlive : ∀ x, ι x ∈ S'.map ⟨ι, hι⟩ ↔ x ∈ S' := fun x => Finset.mem_map' ⟨ι, hι⟩
  obtain ⟨L, hL⟩ := hflat (fun u => Z (Prod.map ι id u))
    ⟨fun u hu => (hret u).symm.trans (hZ.1 _ (by simpa [hlive] using hu)),
      fun x hx => by simp only [← hret]; exact hZ.2 _ ((hlive x).2 hx)⟩
  let K : X × Bool → ℚ := fun a => if h : ∃ u, FirstHit σ ι a u then L h.choose else 0
  have hK : ∀ {a u}, FirstHit σ ι a u → K a = L u := fun {a u} hu => by
    have he : ∃ u, FirstHit σ ι a u := ⟨u, hu⟩
    simp only [K, dif_pos he]
    rw [he.choose_spec.eq hι hu]
  have hKσ : ∀ u, K (σ (Prod.map ι id u)) = L (σ' u) := fun u => hK (h u)
  have hKι : ∀ u, K (Prod.map ι id u) = L u := fun u => hK (firstHit_self u)
  refine ⟨K, fun a ha => ?_, fun y hy => ?_⟩
  · obtain ⟨y, c⟩ := a
    by_cases hy : y ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hy
      rw [show ((ι x, c) : X × Bool) = Prod.map ι id (x, c) from rfl, hKσ, hKι]
      exact hL.1 (x, c) fun hx => ha ((hlive x).2 hx)
    · by_cases he : ∃ u, FirstHit σ ι (y, c) u
      · obtain ⟨u, hu⟩ := he
        rw [hK hu, hK (hu.next hy)]
      · have he' : ¬ ∃ u, FirstHit σ ι (σ (y, c)) u := fun ⟨u, l, hl, hav⟩ =>
          he ⟨u, (y, c) :: l, ⟨rfl, hl⟩, List.forall_mem_cons.2 ⟨hy, hav⟩⟩
        simp only [K, dif_neg he, dif_neg he']
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    have hf : ((ι x, false) : X × Bool) = Prod.map ι id (x, false) := rfl
    have ht : ((ι x, true) : X × Bool) = Prod.map ι id (x, true) := rfl
    simp only [Function.Embedding.coeFn_mk, hf, ht, hKσ, hKι, hret]
    exact hL.2 x hx

omit [Finite X] in
open Classical in
/-- Dropping markers from a flat state leaves it flat. -/
lemma IsFlat.restrict_of_isReturn [DecidableEq X] [DecidableEq X'] (h : IsReturn σ σ' ι)
    (hι : Function.Injective ι) {S' : Finset X'} (hflat : IsFlat σ (S'.map ⟨ι, hι⟩)) :
    IsFlat σ' S' := by
  intro Z hZ
  let Y : X × Bool → ℚ := fun a => if h : ∃ u, FirstHit σ ι a u then Z h.choose else 0
  have hY : ∀ {a u}, FirstHit σ ι a u → Y a = Z u := fun {a u} hu => by
    have he : ∃ u, FirstHit σ ι a u := ⟨u, hu⟩
    simp only [Y, dif_pos he]
    rw [he.choose_spec.eq hι hu]
  have hYσ : ∀ u, Y (σ (Prod.map ι id u)) = Z (σ' u) := fun u => hY (h u)
  have hYι : ∀ u, Y (Prod.map ι id u) = Z u := fun u => hY (firstHit_self u)
  have hlive : ∀ x, ι x ∈ S'.map ⟨ι, hι⟩ ↔ x ∈ S' := fun x => Finset.mem_map' ⟨ι, hι⟩
  obtain ⟨L, hL⟩ := hflat Y ⟨fun a ha => by
      obtain ⟨y, c⟩ := a
      by_cases hy : y ∈ Set.range ι
      · obtain ⟨x, rfl⟩ := hy
        rw [show ((ι x, c) : X × Bool) = Prod.map ι id (x, c) from rfl, hYσ, hYι]
        exact hZ.1 (x, c) fun hx => ha ((hlive x).2 hx)
      · by_cases he : ∃ u, FirstHit σ ι (y, c) u
        · obtain ⟨u, hu⟩ := he
          rw [hY hu, hY (hu.next hy)]
        · have he' : ¬ ∃ u, FirstHit σ ι (σ (y, c)) u := fun ⟨u, l, hl, hav⟩ =>
            he ⟨u, (y, c) :: l, ⟨rfl, hl⟩, List.forall_mem_cons.2 ⟨hy, hav⟩⟩
          simp only [Y, dif_neg he, dif_neg he'],
    fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
      exact ((congrArg₂ (· + ·) (hYσ (x, false)) (hYσ (x, true))).trans (hZ.2 x hx)).trans
        (congrArg₂ (· + ·) (hYι (x, false)) (hYι (x, true))).symm⟩
  have hret : ∀ u, L (σ (Prod.map ι id u)) = L (Prod.map ι id (σ' u)) := fun u => by
    obtain ⟨l, hl, hav⟩ := h u
    refine hl.apply_eq fun a ha => hL.1 a fun hS => hav a ha ?_
    obtain ⟨x, -, hx⟩ := Finset.mem_map.1 hS
    exact ⟨x, hx⟩
  refine ⟨fun u => L (Prod.map ι id u), fun u hu => (hret u).symm.trans (hL.1 _ fun hS =>
    hu ((hlive u.1).1 hS)), fun x hx => ?_⟩
  have h₁ := hL.2 (ι x) ((hlive x).2 hx)
  exact ⟨(hret (x, true)).symm.trans h₁.1,
    h₁.2.1.trans (congrArg (L _ - ·) (hYι (x, false))),
    ((hret (x, false)).symm.trans h₁.2.2).trans (congrArg (L _ - ·) (hYσ (x, true)))⟩

variable [DecidableEq X] [DecidableEq X']

omit [Finite X] in
/-- Smoothing at a crossing of the image commutes with taking first returns. -/
lemma IsReturn.smooth (hι : Function.Injective ι) (h : IsReturn σ σ' ι) (x : X') :
    IsReturn (smoothPerm σ (ι x)) (smoothPerm σ' x) ι := by
  rintro ⟨y, c⟩
  have key : ∀ u, FirstHit σ ι (σ (Prod.map ι id u)) (σ' u) →
      FirstHit (smoothPerm σ (ι x)) ι (σ (Prod.map ι id u)) (σ' u) := by
    rintro u ⟨l, hl, hav⟩
    exact ⟨l, hl.congr fun a ha => smoothPerm_apply_of_ne fun e => hav a ha ⟨x, e.symm⟩, hav⟩
  rcases eq_or_ne y x with rfl | hne
  · simpa [smoothPerm_apply_visit] using key (y, !c) (h (y, !c))
  · rw [Prod.map_apply, id_eq, smoothPerm_apply_of_ne (fun e => hne (hι e) : ι y ≠ ι x),
      smoothPerm_apply_of_ne (v := (y, c)) hne]
    exact key (y, c) (h (y, c))

variable [Finite X'] {R : Type*} [CommRing R] {v : Rˣ} {z : R} {n m : ℕ}
  {g g' : ℕ → R} {F : Equiv.Perm (X × Bool) → Finset X → (X → Bool) → R}
  {F' : Equiv.Perm (X' × Bool) → Finset X' → (X' → Bool) → R}

/-- The cycles that avoid the image of `ι`, with the property that every other visit has a first
hit, may be counted as free circles. -/
lemma IsSkeinFunction.eq_of_isReturn (hF : IsSkeinFunction v z g n F)
    (hF' : IsSkeinFunction v z g' m F') (hι : Function.Injective ι) {S' : Finset X'}
    {E : List (List (X × Bool))} (hgg : ∀ c, g (c + E.length) = g' c)
    (hE : ∀ b ∈ E, IsBlock σ b) (hEnd : E.flatten.Nodup)
    (hav : ∀ a ∈ E.flatten, a.1 ∉ Set.range ι)
    (hhit : ∀ a, a ∉ E.flatten → ∃ u, FirstHit σ ι a u)
    (hret : IsReturn σ σ' ι) (hS : IsFlat σ (S'.map ⟨ι, hι⟩)) (hS' : IsFlat σ' S')
    (hn : S'.card ≤ n) (hm : S'.card ≤ m) (o : X → Bool) :
    F σ (S'.map ⟨ι, hι⟩) o = F' σ' S' (o ∘ ι) := by
  classical
  induction hk : S'.card using Nat.strong_induction_on generalizing σ σ' S' o with
  | _ k ih =>
    set S := S'.map ⟨ι, hι⟩ with hSdef
    have hSn : S.card ≤ n := by simpa [S] using hn
    obtain ⟨Rb, hts, hts'⟩ := hret.exists_isTraversal hι hE hEnd hav hhit
    set ts := E ++ Rb
    have hcount : numCycles σ = numCycles σ' + E.length :=
      hret.numCycles_eq hι hE hEnd hav hhit
    set a := ascendingPattern ts.flatten
    have ha : IsAscending S a ts.flatten := isAscending_ascendingPattern S hts.nodup
    have ha' : IsAscending S' (a ∘ ι) (Rb.map (restrictList ι)).flatten := by
      have hπ : Function.Injective (Prod.map ι (id : Bool → Bool)) :=
        hι.prodMap Function.injective_id
      have hsub : IsAscending S a Rb.flatten :=
        List.Pairwise.sublist (by simp [ts]) ha
      have hflat : (Rb.map (restrictList ι)).flatten = restrictList ι Rb.flatten := by
        simp only [restrictList, List.filterMap_flatten]; rfl
      rw [hflat]
      refine List.Pairwise.filterMap _ (fun p q hpq u hu u' hu' he hm => ?_) hsub
      obtain rfl := (hπ.isPartialInv u p).1 hu
      obtain rfl := (hπ.isPartialInv u' q).1 hu'
      exact hpq (congrArg ι he) (by simpa [S] using hm)
    let ext' : (X' → Bool) → X → Bool := fun p => Function.extend ι p o
    have hext : ∀ p i, ext' p (ι i) = p i := fun p i => hι.extend_apply p o i
    have hswitch : ∀ p i, ext' (switchAt p i) = switchAt (ext' p) (ι i) := by
      intro p i
      funext y
      by_cases hy : y ∈ Set.range ι
      · obtain ⟨j, rfl⟩ := hy
        rcases eq_or_ne j i with rfl | hne
        · simp [hext]
        · simp [hext, switchAt_apply_of_ne hne, switchAt_apply_of_ne
              (fun e => hne (hι e) : ι j ≠ ι i)]
      · have : y ≠ ι i := fun e => hy ⟨i, e.symm⟩
        simp [ext', switchAt_apply_of_ne this,
          Function.extend_apply' _ _ _ (fun ⟨j, e⟩ => hy ⟨j, e⟩)]
    have key : ∀ p, F σ S (ext' p) = F' σ' S' p := fun p => by
      refine eq_of_solvesSkein (p := v⁻¹) (q := -v) (T := S') (U := S') (M := S')
        (f := fun q => F σ S (ext' q)) (f' := F' σ' S')
        (d := fun i q => smoothTerm z F σ S (ι i) (ext' q)) (d' := smoothTerm z F' σ' S')
        (Finset.Subset.refl _) (fun i hi q hq => ?_) (hF'.skein σ' S' hS' hm) (fun q q' hqq => ?_)
        (hF'.dependsOn σ' S' hS' hm) (fun i hi q _ _ => ?_) (o := a ∘ ι) ?_
        (fun y hy hyn => absurd hy hyn)
      · dsimp only
        rw [hswitch]
        exact hF.skein σ S hS hSn (ι i) (Finset.mem_map_of_mem _ hi) (ext' q)
            (by rw [hext]; exact hq)
      · refine hF.dependsOn σ S hS hSn fun y hy => ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hy
        simpa [hext] using hqq i hi
      · have hlt : (S'.erase i).card < k := hk ▸ Finset.card_erase_lt_of_mem hi
        have he : (S'.erase i).map ⟨ι, hι⟩ = S.erase (ι i) := Finset.map_erase _ _ _
        have hx : ι i ∈ S := Finset.mem_map_of_mem _ hi
        simp only [smoothTerm]
        congr 1
        have := ih _ hlt (σ := smoothPerm σ (ι i)) (σ' := smoothPerm σ' i) (S' := S'.erase i)
          (fun b hb => (hE b hb).congr fun c hc => smoothPerm_apply_of_ne fun e =>
            hav c (List.mem_flatten.2 ⟨b, hb, hc⟩) ⟨i, e.symm⟩)
          (fun c hc => by
            obtain ⟨u, l, hl, hl'⟩ := hhit c hc
            exact ⟨u, l, hl.congr fun d hd => smoothPerm_apply_of_ne fun e =>
              hl' d hd ⟨i, e.symm⟩, hl'⟩)
          (hret.smooth hι i) (by rw [he]; exact hS.smooth hx) (hS'.smooth hi)
          (Finset.card_erase_le.trans hn) (Finset.card_erase_le.trans hm) (ext' q) rfl
        rw [he] at this
        rw [this]
        congr 1
        funext j
        exact hext q j
      · show F σ S (ext' (a ∘ ι)) = _
        rw [hF'.value σ' S' _ (a ∘ ι) hS' hm hts' ha', ← hgg, ← hcount]
        refine hF.value σ S ts _ hS hSn hts (ha.congr fun y hy => ?_)
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hy
        exact hext _ i
    rw [← key]
    refine hF.dependsOn σ S hS hSn fun y hy => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hy
    exact (hext (o ∘ ι) i).symm

end SkeinState

end Canon
