/-
Erasing the chords on some strands of a chord diagram, and liftings of what is left.
-/
import Canon.Lemmas.StrandChord.FourTerm

/-!
# Erasing the chords on some strands

`Diagram.eraseChordsOn P D` is the diagram `D` without the chords that have an end point on a
strand with the property `P`.  It is multiplicative for stacking, and the sums of the classes of
the liftings of the erased diagrams respect the four-term relations: a four-term relation goes
to a four-term relation when the three strands involved are kept, and to a trivial relation
otherwise.  So erasing and then lifting is another algebra map on the algebra of chord diagrams;
it differs from lifting alone, which sends a diagram with an end point on a strand without copy
to zero.
-/

namespace StrandChord

namespace Raw

variable {ι : Type*} [DecidableEq ι]

/-- The chords with a given property of a valid raw chord set form a valid raw chord set. -/
theorem IsValid.filter {T : Finset (Sym2 (ι × ℕ))} (hT : IsValid T) (p : Sym2 (ι × ℕ) → Prop)
    [DecidablePred p] : IsValid (T.filter p) :=
  ⟨fun c hc => hT.1 c (Finset.filter_subset p T hc), fun c hc c' hc' hne =>
    hT.2 c (Finset.filter_subset p T hc) c' (Finset.filter_subset p T hc') hne⟩

/-- The end points of a part of a raw chord set are end points of the set. -/
theorem points_subset {S T : Finset (Sym2 (ι × ℕ))} (h : S ⊆ T) : points S ⊆ points T :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

end Raw

namespace Diagram

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The diagram `D` without the chords that have an end point on a strand with the property
`P`; the end points that are left keep their order along each strand. -/
def eraseChordsOn (P : ι → Prop) [DecidablePred P] (D : Diagram ι) : Diagram ι :=
  ofRaw (D.chords.filter fun c => ∀ x ∈ c.toFinset, ¬ P x.1)

variable (P : ι → Prop) [DecidablePred P]

omit [DecidablePred P] in
/-- Whether a chord avoids the strands with the property `P` depends on its strands only. -/
theorem forall_mem_map_iff {φ : ι × ℕ → ι × ℕ} (hφ : ∀ x, (φ x).1 = x.1) (c : Sym2 (ι × ℕ)) :
    (∀ x ∈ (Sym2.map φ c).toFinset, ¬ P x.1) ↔ ∀ x ∈ c.toFinset, ¬ P x.1 := by
  simp only [Sym2.mem_toFinset, Sym2.mem_map]
  constructor
  · intro H x hx
    have := H (φ x) ⟨x, hx, rfl⟩
    rwa [hφ] at this
  · rintro H _ ⟨y, hy, rfl⟩
    rw [hφ]
    exact H y hy

/-- The chords that avoid the strands with the property `P`, after a change of heights. -/
theorem filter_image_map {φ : ι × ℕ → ι × ℕ} (hφ : ∀ x, (φ x).1 = x.1)
    (T : Finset (Sym2 (ι × ℕ))) :
    (T.image (Sym2.map φ)).filter (fun c => ∀ x ∈ c.toFinset, ¬ P x.1) =
      (T.filter fun c => ∀ x ∈ c.toFinset, ¬ P x.1).image (Sym2.map φ) := by
  rw [Finset.filter_image]
  congr 1
  exact Finset.filter_congr fun c _ => forall_mem_map_iff P hφ c

/-- Erasing chords in the diagram without chords. -/
theorem eraseChordsOn_one : eraseChordsOn P (1 : Diagram ι) = 1 := by
  unfold eraseChordsOn
  rw [chords_one, Finset.filter_empty]
  rfl

/-- Erasing the chords on some strands is multiplicative for stacking. -/
theorem eraseChordsOn_mul (D E : Diagram ι) :
    eraseChordsOn P (D * E) = eraseChordsOn P D * eraseChordsOn P E := by
  unfold eraseChordsOn
  rw [chords_mul, Finset.filter_union,
    filter_image_map P (φ := fun x => (x.1, x.2 + E.count x.1)) (fun _ => rfl)]
  refine ofRaw_union_image_add (D.isValid_chords.filter _)
    (E.isValid_chords.filter _) E.count ?_
  intro z hz
  exact (E.mem_points_iff z.1 z.2).mp (Raw.points_subset (Finset.filter_subset _ _) hz)

/-- A diagram without end points on the strands with the property `P` is not changed. -/
theorem eraseChordsOn_eq_self {D : Diagram ι}
    (h : ∀ c ∈ D.chords, ∀ x ∈ c.toFinset, ¬ P x.1) : eraseChordsOn P D = D := by
  unfold eraseChordsOn
  rw [Finset.filter_true_of_mem h, ofRaw_chords]

section Lifts

variable [Fintype κ] (f : κ → Option ι)

/-- A sum over the sets of chords lying over the chords of an erased diagram is a sum over the
sets of chords lying over the chords that are kept. -/
theorem sum_rawLifts_eraseChordsOn {M : Type*} [AddCommMonoid M] (D : Diagram ι)
    (F : Diagram κ → M) :
    ∑ S ∈ rawLifts f (eraseChordsOn P D).chords, F (ofRaw S) =
      ∑ S ∈ rawLifts f (D.chords.filter fun c => ∀ x ∈ c.toFinset, ¬ P x.1), F (ofRaw S) :=
  sum_rawLifts_chords_ofRaw f (D.isValid_chords.filter _) F

/-- The chords kept of a diagram with one more chord, up to a change of heights: the chords
kept of the new chord together with the chords of the given diagram, in the coordinates of
`addChord`. -/
theorem sum_rawLifts_filter_addChord {M : Type*} [AddCommMonoid M] (D : Diagram ι) {u v : ι × ℕ}
    (huv : u ≠ v) (hu : u.2 % 4 ≠ 2) (hv : v.2 % 4 ≠ 2) (F : Diagram κ → M) :
    ∑ S ∈ rawLifts f ((D.addChord u v).chords.filter fun c => ∀ x ∈ c.toFinset, ¬ P x.1),
        F (ofRaw S) =
      ∑ S ∈ rawLifts f ((insert s(u, v)
          (D.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2))))).filter
            fun c => ∀ x ∈ c.toFinset, ¬ P x.1), F (ofRaw S) := by
  have hu' : u ∉ Raw.points (D.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2)))) :=
    fun h => hu (D.scaled_points_mod u h)
  have hv' : v ∉ Raw.points (D.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2)))) :=
    fun h => hv (D.scaled_points_mod v h)
  have hvalid := D.scaled_isValid.insert huv hu' hv'
  unfold addChord
  rw [chords_ofRaw_of_isValid hvalid, Raw.normalize,
    filter_image_map P (φ := Raw.rank _) (fun _ => rfl), Raw.rank_eq_reheight]
  apply sum_rawLifts_image_ofRaw f (hvalid.filter _)
  intro x hx y _ hxy hlt
  exact Raw.rank_lt_rank (Raw.points_subset (Finset.filter_subset _ _) hx) hxy hlt

/-- The sets of chords lying over a raw chord set with one more chord: a chord over the new
chord, together with a set of chords lying over the given set. -/
theorem sum_rawLifts_insert {M : Type*} [AddCommMonoid M] {T : Finset (Sym2 (ι × ℕ))}
    {u v : ι × ℕ} (huv : u ≠ v) (hu : u ∉ Raw.points T) (F : Finset (Sym2 (κ × ℕ)) → M) :
    ∑ S ∈ rawLifts f (insert s(u, v) T), F S =
      ∑ a ∈ Finset.univ.filter (fun a => f a = some u.1),
        ∑ S₁ ∈ rawLifts f T,
          ∑ b ∈ Finset.univ.filter (fun b => f b = some v.1),
            F (insert s((a, u.2), (b, v.2)) S₁) := by
  have hdisj : Disjoint ({s(u, v)} : Finset (Sym2 (ι × ℕ))) T := by
    rw [Finset.disjoint_singleton_left]
    intro h
    exact hu (Raw.mem_points.mpr ⟨_, h, Sym2.mem_mk_left u v⟩)
  rw [Finset.insert_eq, sum_rawLifts_union f hdisj F, sum_rawLifts_singleton f huv]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S₁ _
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.insert_eq]

end Lifts

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]
  (f : κ → Option ι)

/-- The four-term relation among the sets of chords lying over a raw chord set with one more
chord, for a fixed set `S₁` of chords lying over the given set `T` and a fixed strand for the
fixed end of the new chord: the sum over the strands for the moving end.  Here the heights of
the end points of `T` are `2` modulo `4`, and `T` holds the chord with the end points `p` and `q`
in these coordinates. -/
theorem sum_insert_fourTerm_of_mem {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T)
    (hmod : ∀ z ∈ Raw.points T, z.2 % 4 = 2) {p q : ι × ℕ}
    (hd : s((p.1, 4 * p.2 + 2), (q.1, 4 * q.2 + 2)) ∈ T) {H : ℕ} (hH : H % 4 = 0)
    {S₁ : Finset (Sym2 (κ × ℕ))} (hS₁ : S₁ ∈ rawLifts f T) (a : κ) :
    ∑ b ∈ Finset.univ.filter (fun b => f b = some p.1),
        of R κ (ofRaw (insert s((a, H), (b, 4 * p.2 + 1)) S₁)) +
      ∑ b ∈ Finset.univ.filter (fun b => f b = some q.1),
        of R κ (ofRaw (insert s((a, H), (b, 4 * q.2 + 1)) S₁)) =
    ∑ b ∈ Finset.univ.filter (fun b => f b = some p.1),
        of R κ (ofRaw (insert s((a, H), (b, 4 * p.2 + 3)) S₁)) +
      ∑ b ∈ Finset.univ.filter (fun b => f b = some q.1),
        of R κ (ofRaw (insert s((a, H), (b, 4 * q.2 + 3)) S₁)) := by
  have hvalS : Raw.IsValid S₁ := isValid_of_mem_rawLifts f hT hS₁
  have hmodS : ∀ z ∈ Raw.points S₁, z.2 % 4 = 2 := by
    intro z hz
    obtain ⟨j, -, hjz⟩ := exists_of_mem_points_rawLifts f hS₁ hz
    exact hmod _ hjz
  obtain ⟨α, β, hα, hβ, hc⟩ := exists_over_chord f hS₁ hd
  simp only at hα hβ hc
  have hαS : (α, 4 * p.2 + 2) ∈ Raw.points S₁ := Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_left _ _⟩
  have hβS : (β, 4 * q.2 + 2) ∈ Raw.points S₁ :=
    Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_right _ _⟩
  have hinj := injOn_points_of_mem_rawLifts f hT hS₁
  have hmove : ∀ (γ : κ) (j : ι) (h : ℕ), f γ = some j → (γ, 4 * h + 2) ∈ Raw.points S₁ →
      ∀ b ∈ (Finset.univ.filter (fun b => f b = some j)).erase γ,
        of R κ (ofRaw (insert s((a, H), (b, 4 * h + 1)) S₁)) =
          of R κ (ofRaw (insert s((a, H), (b, 4 * h + 3)) S₁)) := by
    intro γ j h hγ hγS b hb
    obtain ⟨hbγ, hb'⟩ := Finset.mem_erase.mp hb
    rw [Finset.mem_filter] at hb'
    have hbS : (b, 4 * h + 1 + 1) ∉ Raw.points S₁ := by
      intro hbS
      apply hbγ
      have : Prod.map f id (b, 4 * h + 1 + 1) = Prod.map f id (γ, 4 * h + 2) := by
        simp only [Prod.map_apply, id_eq, hb'.2, hγ]
      exact (Prod.mk.inj (hinj (Finset.mem_coe.mpr hbS) (Finset.mem_coe.mpr hγS) this)).1
    rw [ofRaw_insert_move hvalS hmodS a b hH (by omega) hbS]
  have hrank : s(Raw.rank (Raw.points S₁) (α, 4 * p.2 + 2),
      Raw.rank (Raw.points S₁) (β, 4 * q.2 + 2)) ∈ (ofRaw S₁).chords := by
    rw [chords_ofRaw_of_isValid hvalS]
    exact Raw.mem_normalize.mpr ⟨_, hc, rfl⟩
  have key := of_fourTerm R hrank (a, (Raw.rank (Raw.points S₁) (a, H)).2)
  have k0 : ofRaw (insert s((a, H), (α, 4 * p.2 + 1)) S₁) =
      (ofRaw S₁).fourTerm (Raw.rank (Raw.points S₁) (α, 4 * p.2 + 2))
        (Raw.rank (Raw.points S₁) (β, 4 * q.2 + 2))
        (a, (Raw.rank (Raw.points S₁) (a, H)).2) 0 := by
    rw [ofRaw_insert_eq_addChord hvalS hmodS a α hH hαS (Or.inl rfl),
      show (4 * p.2 + 1) % 4 = 1 by omega]
    rfl
  have k1 : ofRaw (insert s((a, H), (α, 4 * p.2 + 3)) S₁) =
      (ofRaw S₁).fourTerm (Raw.rank (Raw.points S₁) (α, 4 * p.2 + 2))
        (Raw.rank (Raw.points S₁) (β, 4 * q.2 + 2))
        (a, (Raw.rank (Raw.points S₁) (a, H)).2) 1 := by
    rw [ofRaw_insert_eq_addChord hvalS hmodS a α hH hαS (Or.inr rfl),
      show (4 * p.2 + 3) % 4 = 3 by omega]
    rfl
  have k2 : ofRaw (insert s((a, H), (β, 4 * q.2 + 1)) S₁) =
      (ofRaw S₁).fourTerm (Raw.rank (Raw.points S₁) (α, 4 * p.2 + 2))
        (Raw.rank (Raw.points S₁) (β, 4 * q.2 + 2))
        (a, (Raw.rank (Raw.points S₁) (a, H)).2) 2 := by
    rw [ofRaw_insert_eq_addChord hvalS hmodS a β hH hβS (Or.inl rfl),
      show (4 * q.2 + 1) % 4 = 1 by omega]
    rfl
  have k3 : ofRaw (insert s((a, H), (β, 4 * q.2 + 3)) S₁) =
      (ofRaw S₁).fourTerm (Raw.rank (Raw.points S₁) (α, 4 * p.2 + 2))
        (Raw.rank (Raw.points S₁) (β, 4 * q.2 + 2))
        (a, (Raw.rank (Raw.points S₁) (a, H)).2) 3 := by
    rw [ofRaw_insert_eq_addChord hvalS hmodS a β hH hβS (Or.inr rfl),
      show (4 * q.2 + 3) % 4 = 3 by omega]
    rfl
  rw [← k0, ← k1, ← k2, ← k3] at key
  have hαmem : α ∈ Finset.univ.filter (fun b => f b = some p.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩
  have hβmem : β ∈ Finset.univ.filter (fun b => f b = some q.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩
  rw [← Finset.add_sum_erase _ (fun b => of R κ (ofRaw (insert s((a, H), (b, 4 * p.2 + 1)) S₁)))
      hαmem,
    ← Finset.add_sum_erase _ (fun b => of R κ (ofRaw (insert s((a, H), (b, 4 * p.2 + 3)) S₁)))
      hαmem,
    ← Finset.add_sum_erase _ (fun b => of R κ (ofRaw (insert s((a, H), (b, 4 * q.2 + 1)) S₁)))
      hβmem,
    ← Finset.add_sum_erase _ (fun b => of R κ (ofRaw (insert s((a, H), (b, 4 * q.2 + 3)) S₁)))
      hβmem,
    Finset.sum_congr rfl (hmove α p.1 p.2 hα hαS), Finset.sum_congr rfl (hmove β q.1 q.2 hβ hβS),
    add_add_add_comm, key, add_add_add_comm]

variable (P : ι → Prop) [DecidablePred P]

/-- Moving the end of a new chord past an end point whose chord was erased does not change the
diagram: over the chords kept of a diagram, in the coordinates of `addChord`, no end point lies
at the height of an end point `w` whose chord has its other end `w'` on a strand with the
property `P`. -/
theorem ofRaw_insert_move_of_erased {D : Diagram ι} {w w' : ι × ℕ}
    (hww' : s((w.1, 4 * w.2 + 2), (w'.1, 4 * w'.2 + 2)) ∈
      D.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2))))
    (hP : P w'.1) {H : ℕ} (hH : H % 4 = 0) {S₁ : Finset (Sym2 (κ × ℕ))}
    (hS₁ : S₁ ∈ rawLifts f ((D.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2)))).filter
      fun c => ∀ x ∈ c.toFinset, ¬ P x.1)) (a : κ) {b : κ} (hb : f b = some w.1) :
    ofRaw (insert s((a, H), (b, 4 * w.2 + 1)) S₁) =
      ofRaw (insert s((a, H), (b, 4 * w.2 + 3)) S₁) := by
  have hval := D.scaled_isValid.filter (fun c : Sym2 (ι × ℕ) => ∀ x ∈ c.toFinset, ¬ P x.1)
  have hvalS : Raw.IsValid S₁ := isValid_of_mem_rawLifts f hval hS₁
  have hmodS : ∀ z ∈ Raw.points S₁, z.2 % 4 = 2 := by
    intro z hz
    obtain ⟨j, -, hjz⟩ := exists_of_mem_points_rawLifts f hS₁ hz
    exact D.scaled_points_mod _ (Raw.points_subset (Finset.filter_subset _ _) hjz)
  have hbS : (b, 4 * w.2 + 1 + 1) ∉ Raw.points S₁ := by
    intro hbS
    obtain ⟨j, hj, hjz⟩ := exists_of_mem_points_rawLifts f hS₁ hbS
    have hjw : j = w.1 := by
      have : some j = some w.1 := hj.symm.trans hb
      exact Option.some_injective ι this
    subst hjw
    obtain ⟨c, hc, hxc⟩ := Raw.mem_points.mp hjz
    obtain ⟨hc', hcP⟩ := Finset.mem_filter.mp hc
    have hcd : c = s((w.1, 4 * w.2 + 2), (w'.1, 4 * w'.2 + 2)) :=
      D.scaled_isValid.eq_of_mem hc' hww' hxc (Sym2.mem_mk_left _ _)
    subst hcd
    exact hcP (w'.1, 4 * w'.2 + 2) (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)) hP
  rw [ofRaw_insert_move hvalS hmodS a b hH (by omega) hbS]

/-- The sums of the classes of the diagrams of the sets of chords lying over the chords kept of
the four diagrams of a four-term relation satisfy the four-term relation: the relation itself
when the three strands involved are kept, and a trivial relation otherwise. -/
theorem sum_rawLifts_filter_fourTerm {D : Diagram ι} {p q : ι × ℕ} (hpq : s(p, q) ∈ D.chords)
    (r : ι × ℕ) :
    ∑ S ∈ rawLifts f ((D.fourTerm p q r 0).chords.filter
            fun c : Sym2 (ι × ℕ) => ∀ x ∈ c.toFinset, ¬ P x.1),
          of R κ (ofRaw S) +
        ∑ S ∈ rawLifts f ((D.fourTerm p q r 2).chords.filter
              fun c : Sym2 (ι × ℕ) => ∀ x ∈ c.toFinset, ¬ P x.1),
          of R κ (ofRaw S) =
      ∑ S ∈ rawLifts f ((D.fourTerm p q r 1).chords.filter
            fun c : Sym2 (ι × ℕ) => ∀ x ∈ c.toFinset, ¬ P x.1),
          of R κ (ofRaw S) +
        ∑ S ∈ rawLifts f ((D.fourTerm p q r 3).chords.filter
              fun c : Sym2 (ι × ℕ) => ∀ x ∈ c.toFinset, ¬ P x.1),
          of R κ (ofRaw S) := by
  have hval := D.scaled_isValid.filter (fun c : Sym2 (ι × ℕ) => ∀ x ∈ c.toFinset, ¬ P x.1)
  have hmod : ∀ z ∈ Raw.points ((D.chords.image
      (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2)))).filter
        fun c : Sym2 (ι × ℕ) => ∀ x ∈ c.toFinset, ¬ P x.1), z.2 % 4 = 2 :=
    fun z hz => D.scaled_points_mod z (Raw.points_subset (Finset.filter_subset _ _) hz)
  have hd : s((p.1, 4 * p.2 + 2), (q.1, 4 * q.2 + 2)) ∈
      D.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2))) :=
    Finset.mem_image.mpr ⟨s(p, q), hpq, rfl⟩
  have hG : ∀ u v : ι × ℕ, (∀ x ∈ (s(u, v) : Sym2 (ι × ℕ)).toFinset, ¬ P x.1) ↔
      ¬ P u.1 ∧ ¬ P v.1 := by
    intro u v
    simp only [Sym2.mem_toFinset, Sym2.mem_iff]
    constructor
    · intro h
      exact ⟨h u (Or.inl rfl), h v (Or.inr rfl)⟩
    · rintro ⟨h1, h2⟩ x (rfl | rfl)
      · exact h1
      · exact h2
  have hterm : ∀ (j : ι) (h : ℕ), h % 4 = 1 ∨ h % 4 = 3 →
      ∑ S ∈ rawLifts f ((D.addChord (r.1, 4 * r.2) (j, h)).chords.filter
          fun c : Sym2 (ι × ℕ) => ∀ x ∈ c.toFinset, ¬ P x.1), of R κ (ofRaw S) =
        if ¬ P r.1 ∧ ¬ P j then
          ∑ a ∈ Finset.univ.filter (fun a => f a = some r.1),
            ∑ S₁ ∈ rawLifts f ((D.chords.image
                (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2)))).filter
                  fun c : Sym2 (ι × ℕ) => ∀ x ∈ c.toFinset, ¬ P x.1),
              ∑ b ∈ Finset.univ.filter (fun b => f b = some j),
                of R κ (ofRaw (insert s((a, 4 * r.2), (b, h)) S₁))
        else
          ∑ S ∈ rawLifts f ((D.chords.image
              (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2)))).filter
                fun c : Sym2 (ι × ℕ) => ∀ x ∈ c.toFinset, ¬ P x.1), of R κ (ofRaw S) := by
    intro j h hh
    have huv : (r.1, 4 * r.2) ≠ (j, h) := by
      intro e
      have := (Prod.mk.inj e).2
      omega
    have hu : (r.1, 4 * r.2) ∉ Raw.points ((D.chords.image
        (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2)))).filter
          fun c : Sym2 (ι × ℕ) => ∀ x ∈ c.toFinset, ¬ P x.1) := by
      intro hmem
      have := hmod _ hmem
      simp only at this
      omega
    rw [sum_rawLifts_filter_addChord P f D huv (by simp only; omega) (by simp only; omega)
      (fun X => of R κ X), Finset.filter_insert]
    by_cases hc : ¬ P r.1 ∧ ¬ P j
    · rw [if_pos ((hG _ _).mpr hc), if_pos hc]
      exact sum_rawLifts_insert f huv hu (fun S => of R κ (ofRaw S))
    · rw [if_neg (fun h' => hc ((hG _ _).mp h')), if_neg hc]
  have e0 : D.fourTerm p q r 0 = D.addChord (r.1, 4 * r.2) (p.1, 4 * p.2 + 1) := rfl
  have e1 : D.fourTerm p q r 1 = D.addChord (r.1, 4 * r.2) (p.1, 4 * p.2 + 3) := rfl
  have e2 : D.fourTerm p q r 2 = D.addChord (r.1, 4 * r.2) (q.1, 4 * q.2 + 1) := rfl
  have e3 : D.fourTerm p q r 3 = D.addChord (r.1, 4 * r.2) (q.1, 4 * q.2 + 3) := rfl
  rw [e0, e1, e2, e3, hterm p.1 (4 * p.2 + 1) (Or.inl (by omega)),
    hterm p.1 (4 * p.2 + 3) (Or.inr (by omega)), hterm q.1 (4 * q.2 + 1) (Or.inl (by omega)),
    hterm q.1 (4 * q.2 + 3) (Or.inr (by omega))]
  by_cases hp : ¬ P r.1 ∧ ¬ P p.1 <;> by_cases hq : ¬ P r.1 ∧ ¬ P q.1
  · rw [if_pos hp, if_pos hp, if_pos hq, if_pos hq, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S₁ hS₁
    refine sum_insert_fourTerm_of_mem R f hval hmod ?_ (by omega) hS₁ a
    exact Finset.mem_filter.mpr ⟨hd, (hG _ _).mpr ⟨hp.2, hq.2⟩⟩
  · rw [if_pos hp, if_pos hp, if_neg hq, if_neg hq]
    have hPq : P q.1 := by
      by_contra h
      exact hq ⟨hp.1, h⟩
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro S₁ hS₁
    apply Finset.sum_congr rfl
    intro b hb
    rw [ofRaw_insert_move_of_erased f P hd hPq (by omega) hS₁ a (Finset.mem_filter.mp hb).2]
  · rw [if_neg hp, if_neg hp, if_pos hq, if_pos hq]
    have hPp : P p.1 := by
      by_contra h
      exact hp ⟨hq.1, h⟩
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro S₁ hS₁
    apply Finset.sum_congr rfl
    intro b hb
    rw [ofRaw_insert_move_of_erased f P (w := q) (w' := p) (by rw [Sym2.eq_swap]; exact hd) hPp
      (by omega) hS₁ a (Finset.mem_filter.mp hb).2]
  · rw [if_neg hp, if_neg hp, if_neg hq, if_neg hq]

/-- Erasing chords and then lifting sends the diagram without chords to the unit. -/
theorem liftSum_eraseChordsOn_one :
    (((eraseChordsOn P (1 : Diagram ι)).lifts f).map (of R κ)).sum = 1 := by
  rw [eraseChordsOn_one]
  exact liftSum_one R f

/-- Erasing chords and then lifting is multiplicative. -/
theorem liftSum_eraseChordsOn_mul (D E : Diagram ι) :
    (((eraseChordsOn P (D * E)).lifts f).map (of R κ)).sum =
      (((eraseChordsOn P D).lifts f).map (of R κ)).sum *
        (((eraseChordsOn P E).lifts f).map (of R κ)).sum := by
  rw [eraseChordsOn_mul]
  exact liftSum_mul R f _ _

/-- Erasing chords and then lifting respects the four-term relations. -/
theorem liftSum_eraseChordsOn_fourTerm {D : Diagram ι} {p q : ι × ℕ} (hpq : s(p, q) ∈ D.chords)
    (r : ι × ℕ) :
    (((eraseChordsOn P (D.fourTerm p q r 0)).lifts f).map (of R κ)).sum +
        (((eraseChordsOn P (D.fourTerm p q r 2)).lifts f).map (of R κ)).sum =
      (((eraseChordsOn P (D.fourTerm p q r 1)).lifts f).map (of R κ)).sum +
        (((eraseChordsOn P (D.fourTerm p q r 3)).lifts f).map (of R κ)).sum := by
  rw [sum_map_lifts, sum_map_lifts, sum_map_lifts, sum_map_lifts, sum_rawLifts_eraseChordsOn,
    sum_rawLifts_eraseChordsOn, sum_rawLifts_eraseChordsOn, sum_rawLifts_eraseChordsOn]
  exact sum_rawLifts_filter_fourTerm R f P hpq r

/-- Erasing the chords with an end point on a strand with the property `P` and then lifting
along a map of strands is an algebra map on the algebra of chord diagrams. -/
theorem exists_algHom_liftSum_eraseChordsOn :
    ∃ φ : ChordAlgebra R ι →ₐ[R] ChordAlgebra R κ, ∀ D : Diagram ι,
      φ (of R ι D) = (((eraseChordsOn P D).lifts f).map (of R κ)).sum :=
  ⟨lift R ι
    { toFun := fun D => (((eraseChordsOn P D).lifts f).map (of R κ)).sum
      map_one' := liftSum_eraseChordsOn_one R f P
      map_mul' := liftSum_eraseChordsOn_mul R f P }
    (lift_rel R _ fun _ _ _ r hpq => liftSum_eraseChordsOn_fourTerm R f P hpq r),
    fun D => lift_of R _ _ D⟩

end ChordAlgebra

end StrandChord
