import Canon.Lemmas.SharedLemmasB.StrandFourTerm.Pairing
import Canon.Lemmas.StrandChord.Lifts
import Canon.Topology.Knot.FiniteType.ChordDiagram.Algebra

/-!
# Chord diagrams on lines and their chords

A Jacobi diagram on `n` lines whose edges all have both ends on the lines is a chord diagram. It is
determined up to isomorphism by its chords, up to the heights of their ends on the lines.

## Main definitions

* `SharedLemmasB.StrandFourTerm.chords`: the chords of a Jacobi diagram on lines.
* `SharedLemmasB.StrandFourTerm.ofPairs`, `SharedLemmasB.StrandFourTerm.ofChords`: the diagrams with
  given edges and with given chords.

## Main results

* `SharedLemmasB.StrandFourTerm.isIso_of_image`, `SharedLemmasB.StrandFourTerm.ofRaw_chords_eq`: chord
  diagrams are isomorphic when their chords agree up to heights, and then only.
-/

namespace SharedLemmasB.StrandFourTerm

open JacobiDiagram (HalfEdge)
open StrandChord StrandChord.Diagram TangleSkeleton

variable {n : ℕ} {D D' : JacobiDiagram (linesCircles n 0) Empty}

/-- The foot at a point of the lines. -/
def foot (x : Fin n × ℕ) : HalfEdge (linesCircles n 0) Empty := .foot (.inr x.1) x.2

/-- Different points of the lines have different feet. -/
theorem foot_injective : Function.Injective (foot (n := n)) := fun x y h => by
  obtain ⟨h1, h2⟩ := HalfEdge.foot.inj h
  exact Prod.ext (Sum.inr_injective h1) h2

/-- Every foot is the foot at a point of the lines. -/
theorem exists_foot_eq (j : Fin (linesCircles n 0).circles ⊕ Fin (linesCircles n 0).arcs) (t : ℕ) :
    ∃ x : Fin n × ℕ, HalfEdge.foot j t = foot x := by
  rcases j with c | a
  · exact absurd c.isLt (Nat.not_lt_zero _)
  · exact ⟨(a, t), rfl⟩

/-- A half-edge that is paired with another one is in use. -/
theorem mem_ends_of_pair_eq {e f : HalfEdge (linesCircles n 0) Empty} (h : D.pair e = f)
    (hne : f ≠ e) : e ∈ D.ends := by
  by_contra he
  exact hne (h.symm.trans ((D.pair_eq_self e).2 he))

/-- The chords of a Jacobi diagram on `n` lines: the pairs of points of the lines joined by an
edge. -/
noncomputable def chords (D : JacobiDiagram (linesCircles n 0) Empty) : Finset (Sym2 (Fin n × ℕ)) :=
  ((D.ends.preimage foot foot_injective.injOn ×ˢ D.ends.preimage foot foot_injective.injOn).filter
    fun p => D.pair (foot p.1) = foot p.2).image fun p => s(p.1, p.2)

/-- Two points are joined by a chord when they are different and their feet are paired. -/
theorem mem_chords {x y : Fin n × ℕ} :
    s(x, y) ∈ chords D ↔ x ≠ y ∧ D.pair (foot x) = foot y := by
  have key : ∀ {x y : Fin n × ℕ}, x ≠ y → D.pair (foot x) = foot y → foot x ∈ D.ends :=
    fun hne h => mem_ends_of_pair_eq h (foot_injective.ne hne.symm)
  have hswap : ∀ {x y : Fin n × ℕ}, D.pair (foot x) = foot y → D.pair (foot y) = foot x :=
    fun h => by rw [← h, D.pair_pair]
  simp only [chords, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_preimage,
    Sym2.eq_iff]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, -⟩, hab⟩, hxy⟩
    have hne : a ≠ b := by
      rintro rfl
      exact (D.pair_eq_self _).1 hab ha
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hne, hab⟩
    · exact ⟨hne.symm, hswap hab⟩
  · rintro ⟨hne, h⟩
    exact ⟨(x, y), ⟨⟨key hne h, key hne.symm (hswap h)⟩, h⟩, .inl ⟨rfl, rfl⟩⟩

/-- A set of chords is valid when it is a set of disjoint pairs of different points. -/
theorem isValid_iff {C : Finset (Sym2 (Fin n × ℕ))} : Raw.IsValid C ↔ IsPairing C := by
  constructor
  · refine fun h => ⟨fun e he => h.1 _ he rfl, fun e f g hf hg => ?_⟩
    have := h.eq_of_mem hf hg (Sym2.mem_mk_left e f) (Sym2.mem_mk_left e g)
    exact Sym2.congr_right.1 this
  · refine fun h => ⟨fun c hc => ?_, fun c hc c' hc' hne => ?_⟩
    · induction c using Sym2.ind with
      | _ x y =>
        rw [Sym2.mk_isDiag_iff]
        rintro rfl
        exact h.1 _ hc
    · rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Sym2.mem_toFinset] at hx hx'
      obtain ⟨y, rfl⟩ := hx
      obtain ⟨z, rfl⟩ := hx'
      exact hne (by rw [h.2 _ _ _ hc hc'])

/-- The chords of a diagram have different ends and no common end. -/
theorem isValid_chords (D : JacobiDiagram (linesCircles n 0) Empty) : Raw.IsValid (chords D) :=
  isValid_iff.2 ⟨fun _ he => (mem_chords.1 he).1 rfl, fun _ _ _ hf hg =>
    foot_injective ((mem_chords.1 hf).2.symm.trans (mem_chords.1 hg).2)⟩

/-- An end of a chord is a foot in use. -/
theorem mem_ends_of_mem_points {x : Fin n × ℕ} (hx : x ∈ Raw.points (chords D)) :
    foot x ∈ D.ends := by
  obtain ⟨c, hc, y, rfl⟩ := Raw.mem_points.1 hx
  obtain ⟨hne, h⟩ := mem_chords.1 hc
  exact mem_ends_of_pair_eq h (foot_injective.ne hne.symm)

/-- The ends of the chords of a chord diagram are its feet. -/
theorem mem_points_chords (hD : D.IsChordDiagram) {x : Fin n × ℕ} :
    x ∈ Raw.points (chords D) ↔ foot x ∈ D.ends := by
  refine ⟨mem_ends_of_mem_points, fun hx => ?_⟩
  have hne : D.pair (foot x) ≠ foot x := fun h => (D.pair_eq_self _).1 h hx
  obtain ⟨j, t, h⟩ := hD _ (mem_ends_of_pair_eq (D.pair_pair (foot x)) hne.symm)
  obtain ⟨y, hy⟩ := exists_foot_eq j t
  rw [hy] at h
  exact Raw.mem_points.2
    ⟨s(x, y), mem_chords.2 ⟨fun e => hne (e ▸ h), h⟩, Sym2.mem_mk_left x y⟩

/-- **Isomorphic chord diagrams.** If a map of points that keeps the lines and the order along
each of them carries the chords of `D` to those of `D'`, then the two diagrams are isomorphic. -/
theorem isIso_of_image (hD : D.IsChordDiagram) (hD' : D'.IsChordDiagram)
    {φ : Fin n × ℕ → Fin n × ℕ} (h1 : ∀ x ∈ Raw.points (chords D), (φ x).1 = x.1)
    (h2 : ∀ x ∈ Raw.points (chords D), ∀ y ∈ Raw.points (chords D), x.1 = y.1 → x.2 < y.2 →
      (φ x).2 < (φ y).2) (h : chords D' = (chords D).image (Sym2.map φ)) : D.IsIso D' := by
  have hex : ∀ a, ∃ π : Equiv.Perm ℕ, ∀ t, (a, t) ∈ Raw.points (chords D) →
      φ (a, t) = (a, π t) := by
    intro a
    let s : Set ℕ := {t | (a, t) ∈ Raw.points (chords D)}
    have hs : s.Finite := (Raw.points (chords D)).finite_toSet.preimage
      fun x _ y _ h => (Prod.mk.inj h).2
    obtain ⟨π, hπ⟩ := Cardinal.extend_function_of_lt
      (⟨fun x : s => (φ (a, x)).2, fun x y h => Subtype.ext (by
        have := Raw.injOn_of_strictMono h1 h2 x.2 y.2
          (Prod.ext ((h1 _ x.2).trans (h1 _ y.2).symm) h)
        exact (Prod.mk.inj this).2)⟩ : s ↪ ℕ)
      (by rw [Cardinal.mk_nat]; exact hs.lt_aleph0) ⟨Equiv.refl ℕ⟩
    exact ⟨π, fun t h => Prod.ext (h1 _ h) (hπ ⟨t, h⟩).symm⟩
  choose π hπ using hex
  let σ : Equiv.Perm (HalfEdge (linesCircles n 0) Empty) :=
    { toFun := fun e => match e with
        | .inner v k => .inner v k
        | .leg y t => .leg y t
        | .foot (.inl c) t => .foot (.inl c) t
        | .foot (.inr a) t => .foot (.inr a) (π a t)
      invFun := fun e => match e with
        | .inner v k => .inner v k
        | .leg y t => .leg y t
        | .foot (.inl c) t => .foot (.inl c) t
        | .foot (.inr a) t => .foot (.inr a) ((π a).symm t)
      left_inv := by rintro (_ | _ | ⟨_ | _, _⟩) <;> simp
      right_inv := by rintro (_ | _ | ⟨_ | _, _⟩) <;> simp }
  have hσ : ∀ x : Fin n × ℕ, σ (foot x) = foot (x.1, π x.1 x.2) := fun _ => rfl
  have hmem : ∀ x, foot (x.1, π x.1 x.2) ∈ D'.ends ↔ foot x ∈ D.ends := by
    intro x
    rw [← mem_points_chords hD, ← mem_points_chords hD', h, Raw.points_image, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, hyx⟩
      rw [hπ y.1 y.2 hy, Prod.mk.injEq] at hyx
      obtain ⟨h3, h4⟩ := hyx
      rw [h3] at h4
      rwa [← Prod.ext h3 ((π x.1).injective h4)]
    · exact fun hx => ⟨x, hx, hπ x.1 x.2 hx⟩
  have hlt : ∀ a s t, HalfEdge.foot (.inr a) s ∈ D.ends → HalfEdge.foot (.inr a) t ∈ D.ends →
      s < t → π a s < π a t := by
    intro a s t hs ht hst
    have hs' := (mem_points_chords hD (x := (a, s))).2 hs
    have ht' := (mem_points_chords hD (x := (a, t))).2 ht
    have := h2 _ hs' _ ht' rfl hst
    rwa [hπ _ _ hs', hπ _ _ ht'] at this
  refine ⟨σ, fun e => ?_, fun v => ⟨v, 0, fun k => by rw [add_zero]; rfl⟩, fun y => y.elim,
    fun j t => j.elim (fun _ => t) fun a => π a t, fun j t => ?_, hlt,
    fun j s t u hs ht hu hst htu => ?_⟩
  · rcases e with ⟨v, k⟩ | ⟨y, -⟩ | ⟨j, t⟩
    · have key : ∀ {E : JacobiDiagram (linesCircles n 0) Empty}, E.IsChordDiagram →
          E.pair (.inner v k) = .inner v k := fun {E} hE => (E.pair_eq_self _).2 fun h => by
        obtain ⟨j, t, h⟩ := hE _ h
        cases h
      rw [key hD]
      exact key hD'
    · exact y.elim
    · obtain ⟨x, hx⟩ := exists_foot_eq j t
      rw [hx, hσ]
      by_cases hm : foot x ∈ D.ends
      · obtain ⟨c, hc, y, rfl⟩ := Raw.mem_points.1 ((mem_points_chords hD).2 hm)
        have hy := Raw.mem_points.2 ⟨_, hc, Sym2.mem_mk_right x y⟩
        rw [(mem_chords.1 hc).2, hσ, ← hπ _ _ ((mem_points_chords hD).2 hm), ← hπ _ _ hy]
        refine (mem_chords.1 ?_).2
        rw [h]
        exact Finset.mem_image_of_mem _ hc
      · rw [(D.pair_eq_self _).2 hm, hσ]
        exact (D'.pair_eq_self _).2 fun h => hm ((hmem x).1 h)
  · rcases j with c | a <;> rfl
  · rcases j with c | a
    · exact absurd c.isLt (Nat.not_lt_zero _)
    · exact .inl ⟨hlt a s t hs ht hst, hlt a t u ht hu htu⟩

/-- A renaming of the half-edges that carries feet to feet renames the ends of the chords. -/
theorem chords_eq_of_isRelabel {σ : Equiv.Perm (HalfEdge (linesCircles n 0) Empty)}
    (h : JacobiDiagram.IsRelabel σ D D') {φ : Fin n × ℕ → Fin n × ℕ}
    (hφ : ∀ x, σ (foot x) = foot (φ x)) (hs : Function.Surjective φ) :
    chords D' = (chords D).image (Sym2.map φ) := by
  have hinj : Function.Injective φ := fun x y hxy =>
    foot_injective (σ.injective (by rw [hφ, hφ, hxy]))
  have key : ∀ x y, s(φ x, φ y) ∈ chords D' ↔ s(x, y) ∈ chords D := fun x y => by
    rw [mem_chords, mem_chords, ← hφ, ← hφ, h, σ.apply_eq_iff_eq, hinj.ne_iff]
  ext c
  induction c using Sym2.ind with
  | _ x y =>
    obtain ⟨x, rfl⟩ := hs x
    obtain ⟨y, rfl⟩ := hs y
    rw [key, ← Sym2.map_mk, (Sym2.map.injective hinj).mem_finset_image]

/-- An isomorphism moves the feet along a map of points that keeps the lines and the order of the
feet on each of them. -/
theorem exists_relabel (h : D.IsIso D') :
    ∃ (σ : Equiv.Perm (HalfEdge (linesCircles n 0) Empty)) (φ : Fin n × ℕ → Fin n × ℕ),
      JacobiDiagram.IsRelabel σ D D' ∧ (∀ v, ∃ w r, ∀ k, σ (.inner v k) = .inner w (k + r)) ∧
      (∀ x, σ (foot x) = foot (φ x)) ∧ (∀ x, (φ x).1 = x.1) ∧
      (∀ x y, foot x ∈ D.ends → foot y ∈ D.ends → x.1 = y.1 → x.2 < y.2 → (φ x).2 < (φ y).2) ∧
      chords D' = (chords D).image (Sym2.map φ) := by
  obtain ⟨σ, hσ, hv, -, φ, hφ, harc, -⟩ := h
  refine ⟨σ, fun x => (x.1, φ (.inr x.1) x.2), hσ, hv, fun x => hφ _ _, fun _ => rfl, ?_,
    chords_eq_of_isRelabel hσ (fun x => hφ _ _) fun x => ?_⟩
  · rintro ⟨a, s⟩ ⟨b, t⟩ hx hy rfl hst
    exact harc _ _ _ hx hy hst
  · obtain ⟨e, he⟩ := σ.surjective (foot x)
    rcases e with ⟨v, k⟩ | ⟨y, -⟩ | ⟨j, t⟩
    · obtain ⟨w, r, hw⟩ := hv v
      rw [hw] at he
      cases he
    · exact y.elim
    · obtain ⟨y, hy⟩ := exists_foot_eq j t
      rw [hy] at he
      exact ⟨y, foot_injective ((hφ _ _).symm.trans he)⟩

/-- Isomorphic chord diagrams have the same chords up to the heights of their ends. -/
theorem ofRaw_chords_eq (hD : D.IsChordDiagram) (h : D.IsIso D') :
    ofRaw (chords D') = ofRaw (chords D) := by
  obtain ⟨-, φ, -, -, -, h1, h2, h3⟩ := exists_relabel h
  rw [h3]
  exact ofRaw_image (isValid_chords D) (fun x _ => h1 x) fun x hx y hy =>
    h2 x y ((mem_points_chords hD).1 hx) ((mem_points_chords hD).1 hy)

/-! ### Diagrams with given edges -/

/-- The Jacobi diagram whose edges are the given pairs of half-edges. -/
noncomputable def ofPairs (C : Finset (Sym2 (HalfEdge (linesCircles n 0) Empty)))
    (hC : IsPairing C) (hin : ∀ v k k' f, s(.inner v k, f) ∈ C → ∃ g, s(.inner v k', g) ∈ C) :
    JacobiDiagram (linesCircles n 0) Empty where
  ends := C.biUnion Sym2.toFinset
  pair := partner C
  pair_pair := partner_partner hC
  pair_eq_self e := by
    simp only [partner_eq_self hC, Finset.mem_biUnion, Sym2.mem_toFinset, not_exists, not_and]
    refine ⟨fun h c hc he => ?_, fun h f hf => h _ hf (Sym2.mem_mk_left e f)⟩
    obtain ⟨f, rfl⟩ := he
    exact h f hc
  inner_mem v k k' h := by
    simp only [Finset.mem_biUnion, Sym2.mem_toFinset] at h ⊢
    obtain ⟨c, hc, f, rfl⟩ := h
    obtain ⟨g, hg⟩ := hin v k k' f hc
    exact ⟨_, hg, Sym2.mem_mk_left _ g⟩

/-- Renaming the half-edges in the pairs renames the diagram. -/
theorem isRelabel_ofPairs {C C' : Finset (Sym2 (HalfEdge (linesCircles n 0) Empty))} {hC hC'}
    {hin hin'} (σ : Equiv.Perm (HalfEdge (linesCircles n 0) Empty))
    (h : C' = C.image (Sym2.map σ)) :
    JacobiDiagram.IsRelabel σ (ofPairs C hC hin) (ofPairs C' hC' hin') := by
  intro e
  show partner C' (σ e) = σ (partner C e)
  by_cases he : ∃ f, s(e, f) ∈ C
  · obtain ⟨f, hf⟩ := he
    rw [partner_of_mem hC hf]
    exact partner_of_mem hC' (h ▸ Finset.mem_image_of_mem (Sym2.map σ) hf)
  · push Not at he
    rw [partner_of_forall he]
    refine partner_of_forall fun f hf => ?_
    rw [h, mem_image_map σ.injective] at hf
    obtain ⟨y, -, hy⟩ := hf
    exact he y hy

/-- The chord diagram with the given chords. -/
noncomputable def ofChords (C : Finset (Sym2 (Fin n × ℕ))) (hC : Raw.IsValid C) :
    JacobiDiagram (linesCircles n 0) Empty :=
  ofPairs (C.image (Sym2.map foot)) ((isValid_iff.1 hC).image foot_injective) fun v k k' f h => by
    obtain ⟨x, hx⟩ := exists_eq_of_mem_image h
    cases hx

variable {C : Finset (Sym2 (Fin n × ℕ))}

/-- The diagram with given chords is a chord diagram. -/
theorem isChordDiagram_ofChords (hC : Raw.IsValid C) :
    (ofChords C hC).IsChordDiagram := by
  intro e he
  obtain ⟨c, hc, he⟩ := Finset.mem_biUnion.1 he
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨x, -, rfl⟩ := Sym2.mem_map.1 (Sym2.mem_toFinset.1 he)
  exact ⟨_, _, rfl⟩

/-- The chords of the diagram with given chords. -/
theorem chords_ofChords (hC : Raw.IsValid C) : chords (ofChords C hC) = C := by
  have hC' := isValid_iff.1 hC
  ext c
  induction c using Sym2.ind with
  | _ x y =>
    rw [mem_chords]
    constructor
    · rintro ⟨hxy, h⟩
      obtain ⟨z, hz, h⟩ := (mem_image_map foot_injective).1
        (mem_of_partner_eq h (foot_injective.ne hxy))
      exact foot_injective hz ▸ h
    · intro h
      refine ⟨?_, partner_of_mem (hC'.image foot_injective)
        (Finset.mem_image_of_mem (Sym2.map foot) h)⟩
      rintro rfl
      exact hC'.1 _ h

end SharedLemmasB.StrandFourTerm
