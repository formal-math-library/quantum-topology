/-
Liftings of chord diagrams on strands respect the four-term relations.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Tactic.FinCases
import Canon.Lemmas.StrandChord.Lifts
import Canon.StrandChord.Algebra

/-!
# Liftings and the four-term relations

The liftings of the four diagrams of a four-term relation are matched with each other: a lifting
of the moving chord whose moving end lands on another strand than the fixed chord's end point
gives the same diagram just below and just above that height, and the remaining liftings form
four-term relations among the liftings of the given diagram.

With this the sum of the classes of the liftings of a diagram is an algebra map on the algebra
of chord diagrams: it is multiplicative, it respects the four-term relations, and it keeps the
degree.

The last part gives the universal property of the algebra of chord diagrams, its augmentation,
and its grading by the number of chords: the algebra is the direct sum of its parts by degree,
the part of degree `0` is spanned by the unit and the part of degree `1` by the single chords.
-/

namespace StrandChord

namespace Diagram

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Moving the end of a new chord across an empty place does not change the diagram: here the
heights of the given end points are `2` modulo `4`, the fixed end of the new chord has a height
divisible by `4`, and the moving end goes from the height `m` to `m + 2` on a strand `b` that
has no end point at the height `m + 1`. -/
theorem ofRaw_insert_move {S : Finset (Sym2 (ι × ℕ))} (hS : Raw.IsValid S)
    (hmod : ∀ z ∈ Raw.points S, z.2 % 4 = 2) (a b : ι) {H m : ℕ} (hH : H % 4 = 0)
    (hm : m % 4 = 1) (hb : (b, m + 1) ∉ Raw.points S) :
    ofRaw (insert s((a, H), (b, m)) S) = ofRaw (insert s((a, H), (b, m + 2)) S) := by
  set φ : ι × ℕ → ι × ℕ := fun z => if z = (b, m) then (b, m + 2) else z with hφ
  have hne : (a, H) ≠ (b, m) := by
    intro h
    have := (Prod.mk.inj h).2
    omega
  have hxS : (a, H) ∉ Raw.points S := by
    intro h
    have := hmod _ h
    simp only at this
    omega
  have hyS : (b, m) ∉ Raw.points S := by
    intro h
    have := hmod _ h
    simp only at this
    omega
  have hvalid : Raw.IsValid (insert s((a, H), (b, m)) S) := hS.insert hne hxS hyS
  have hfix : ∀ z ∈ Raw.points S, φ z = z := by
    intro z hz
    simp only [hφ]
    rw [if_neg]
    rintro rfl
    exact hyS hz
  have himage : (insert s((a, H), (b, m)) S).image (Sym2.map φ) =
      insert s((a, H), (b, m + 2)) S := by
    have e1 : φ (a, H) = (a, H) := if_neg hne
    have e2 : φ (b, m) = (b, m + 2) := if_pos rfl
    rw [Finset.image_insert, Raw.image_map_eq_self hfix, Sym2.map_mk, e1, e2]
  have hpts : ∀ z ∈ Raw.points (insert s((a, H), (b, m)) S),
      z = (a, H) ∨ z = (b, m) ∨ z ∈ Raw.points S := by
    intro z hz
    rw [Raw.points_insert, Finset.mem_union, Sym2.mem_toFinset, Sym2.mem_iff] at hz
    tauto
  have h1 : ∀ z ∈ Raw.points (insert s((a, H), (b, m)) S), (φ z).1 = z.1 := by
    intro z _
    simp only [hφ]
    split_ifs with h
    · rw [h]
    · rfl
  have h2 : ∀ z ∈ Raw.points (insert s((a, H), (b, m)) S),
      ∀ z' ∈ Raw.points (insert s((a, H), (b, m)) S), z.1 = z'.1 → z.2 < z'.2 →
        (φ z).2 < (φ z').2 := by
    intro z hz z' hz' hzz' hlt
    by_cases hzb : z = (b, m)
    · have hz'b : z' ≠ (b, m) := by
        rintro rfl
        rw [hzb] at hlt
        exact lt_irrefl _ hlt
      simp only [hφ]
      rw [if_pos hzb, if_neg hz'b]
      subst hzb
      simp only at hlt hzz' ⊢
      rcases hpts z' hz' with h | h | h
      · subst h
        simp only at hlt ⊢
        omega
      · exact absurd h hz'b
      · have h4 := hmod z' h
        have : z'.2 ≠ m + 1 := by
          intro h5
          apply hb
          have : z' = (b, m + 1) := Prod.ext hzz'.symm h5
          rw [← this]
          exact h
        omega
    · by_cases hz'b : z' = (b, m)
      · simp only [hφ]
        rw [if_neg hzb, if_pos hz'b]
        subst hz'b
        simp only at hlt ⊢
        omega
      · simp only [hφ]
        rw [if_neg hzb, if_neg hz'b]
        exact hlt
  rw [← ofRaw_image hvalid h1 h2, himage]

/-- A new chord next to an end point of a raw chord set, in the coordinates of `addChord`: here
the heights of the given end points are `2` modulo `4`, the fixed end `(a, H)` of the new chord
has a height divisible by `4`, and its other end `(b, K)` lies just below or just above the end
point `(b, k)`. -/
theorem ofRaw_insert_eq_addChord {S : Finset (Sym2 (ι × ℕ))} (hS : Raw.IsValid S)
    (hmod : ∀ z ∈ Raw.points S, z.2 % 4 = 2) (a b : ι) {H k K : ℕ} (hH : H % 4 = 0)
    (hb : (b, k) ∈ Raw.points S) (hK : K + 1 = k ∨ K = k + 1) :
    ofRaw (insert s((a, H), (b, K)) S) =
      (ofRaw S).addChord (a, 4 * (Raw.rank (Raw.points S) (a, H)).2)
        (b, 4 * (Raw.rank (Raw.points S) (b, k)).2 + K % 4) := by
  have hk : k % 4 = 2 := hmod _ hb
  set cnt : ι × ℕ → ℕ := fun z =>
    ((Raw.points S).filter (fun y => y.1 = z.1 ∧ y.2 + 1 < z.2)).card with hcnt
  set φ : ι × ℕ → ι × ℕ := fun z => (z.1, 4 * cnt z + z.2 % 4) with hφ
  have hne : (a, H) ≠ (b, K) := by
    intro h
    have := (Prod.mk.inj h).2
    omega
  have hxS : (a, H) ∉ Raw.points S := by
    intro h
    have := hmod _ h
    simp only at this
    omega
  have hyS : (b, K) ∉ Raw.points S := by
    intro h
    have := hmod _ h
    simp only at this
    omega
  have hvalid : Raw.IsValid (insert s((a, H), (b, K)) S) := hS.insert hne hxS hyS
  have e1 : φ (a, H) = (a, 4 * (Raw.rank (Raw.points S) (a, H)).2) := by
    have : cnt (a, H) = (Raw.rank (Raw.points S) (a, H)).2 := by
      simp only [hcnt, Raw.rank]
      congr 1
      apply Finset.filter_congr
      intro y hy
      have := hmod y hy
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    simp only [hφ]
    rw [this, hH, Nat.add_zero]
  have e2 : φ (b, K) = (b, 4 * (Raw.rank (Raw.points S) (b, k)).2 + K % 4) := by
    have : cnt (b, K) = (Raw.rank (Raw.points S) (b, k)).2 := by
      simp only [hcnt, Raw.rank]
      congr 1
      apply Finset.filter_congr
      intro y hy
      have := hmod y hy
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    simp only [hφ]
    rw [this]
  have e3 : ∀ z ∈ Raw.points S, φ z = (z.1, 4 * (Raw.rank (Raw.points S) z).2 + 2) := by
    intro z hz
    have hzm := hmod z hz
    have : cnt z = (Raw.rank (Raw.points S) z).2 := by
      simp only [hcnt, Raw.rank]
      congr 1
      apply Finset.filter_congr
      intro y hy
      have := hmod y hy
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    simp only [hφ]
    rw [this, hzm]
  have himage : (insert s((a, H), (b, K)) S).image (Sym2.map φ) =
      insert s((a, 4 * (Raw.rank (Raw.points S) (a, H)).2),
          (b, 4 * (Raw.rank (Raw.points S) (b, k)).2 + K % 4))
        ((ofRaw S).chords.image (Sym2.map (fun z => (z.1, 4 * z.2 + 2)))) := by
    rw [Finset.image_insert, Sym2.map_mk, e1, e2, chords_ofRaw_of_isValid hS, Raw.normalize,
      Raw.image_image_map]
    congr 1
    apply Raw.image_map_congr
    intro z hz
    rw [e3 z hz]
    rfl
  have hpts : ∀ z ∈ Raw.points (insert s((a, H), (b, K)) S),
      z = (a, H) ∨ z = (b, K) ∨ z ∈ Raw.points S := by
    intro z hz
    rw [Raw.points_insert, Finset.mem_union, Sym2.mem_toFinset, Sym2.mem_iff] at hz
    tauto
  have h1 : ∀ z ∈ Raw.points (insert s((a, H), (b, K)) S), (φ z).1 = z.1 := fun _ _ => rfl
  have hmono : ∀ z z' : ι × ℕ, z.1 = z'.1 → z.2 < z'.2 → cnt z ≤ cnt z' := by
    intro z z' hzz' hlt
    simp only [hcnt]
    apply Finset.card_le_card
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, hy.2.1.trans hzz', by omega⟩
  have hstrict : ∀ z z' : ι × ℕ, z.1 = z'.1 → ∀ y ∈ Raw.points S, y.1 = z.1 → z.2 ≤ y.2 + 1 →
      y.2 + 1 < z'.2 → cnt z < cnt z' := by
    intro z z' hzz' y hy hy1 hy2 hy3
    simp only [hcnt]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨y, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨hy, hy1.trans hzz', hy3⟩
      · rw [Finset.mem_filter]
        rintro ⟨-, -, h⟩
        omega
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.1.trans hzz', by omega⟩
  have h2 : ∀ z ∈ Raw.points (insert s((a, H), (b, K)) S),
      ∀ z' ∈ Raw.points (insert s((a, H), (b, K)) S), z.1 = z'.1 → z.2 < z'.2 →
        (φ z).2 < (φ z').2 := by
    intro z hz z' hz' hzz' hlt
    have hle := hmono z z' hzz' hlt
    suffices h : (∃ y ∈ Raw.points S, y.1 = z.1 ∧ z.2 ≤ y.2 + 1 ∧ y.2 + 1 < z'.2) ∨
        z.2 % 4 < z'.2 % 4 by
      simp only [hφ]
      rcases h with ⟨y, hy, hy1, hy2, hy3⟩ | h
      · have := hstrict z z' hzz' y hy hy1 hy2 hy3
        omega
      · omega
    rcases hpts z hz with rfl | rfl | hzS <;> rcases hpts z' hz' with rfl | rfl | hz'S
    · exact absurd hlt (lt_irrefl _)
    · right
      simp only
      omega
    · right
      have := hmod z' hz'S
      simp only
      omega
    · left
      refine ⟨(b, k), hb, hzz'.symm ▸ rfl, ?_, ?_⟩
      · simp only
        omega
      · simp only at hlt ⊢
        omega
    · exact absurd hlt (lt_irrefl _)
    · have := hmod z' hz'S
      simp only at hlt hzz'
      rcases hK with hK | hK
      · right
        simp only
        omega
      · left
        refine ⟨(b, k), hb, rfl, ?_, ?_⟩
        · simp only
          omega
        · simp only
          omega
    · left
      have := hmod z hzS
      simp only at hlt
      exact ⟨z, hzS, rfl, by omega, by simp only; omega⟩
    · have := hmod z hzS
      simp only at hlt hzz'
      rcases hK with hK | hK
      · left
        exact ⟨z, hzS, rfl, by omega, by simp only; omega⟩
      · right
        simp only
        omega
    · left
      have := hmod z hzS
      have := hmod z' hz'S
      exact ⟨z, hzS, rfl, by omega, by omega⟩
  unfold addChord
  rw [← himage, ofRaw_image hvalid h1 h2]

/-- The heights of the end points of a diagram, in the coordinates of `addChord`, are `2`
modulo `4`. -/
theorem scaled_points_mod (D : Diagram ι) :
    ∀ z ∈ Raw.points (D.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2)))),
      z.2 % 4 = 2 := by
  intro z hz
  rw [Raw.points_image] at hz
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hz
  simp only
  omega

/-- The chords of a diagram, in the coordinates of `addChord`, form a valid raw chord set. -/
theorem scaled_isValid (D : Diagram ι) :
    Raw.IsValid (D.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2)))) := by
  apply D.isValid_chords.image
  intro x _ y _ hxy
  have h1 : x.1 = y.1 := (Prod.mk.inj hxy).1
  have h2 : 4 * x.2 + 2 = 4 * y.2 + 2 := (Prod.mk.inj hxy).2
  exact Prod.ext h1 (by omega)

section Lifts

variable [Fintype κ] (f : κ → Option ι)

/-- The sets of chords lying over the chords of a diagram with one more chord: a chord over the
new chord, together with a set of chords lying over the chords of the given diagram. -/
theorem sum_rawLifts_addChord {M : Type*} [AddCommMonoid M] (D : Diagram ι) {u v : ι × ℕ}
    (huv : u ≠ v) (hu : u.2 % 4 ≠ 2) (hv : v.2 % 4 ≠ 2) (F : Diagram κ → M) :
    ∑ S ∈ rawLifts f (D.addChord u v).chords, F (ofRaw S) =
      ∑ a ∈ Finset.univ.filter (fun a => f a = some u.1),
        ∑ b ∈ Finset.univ.filter (fun b => f b = some v.1),
          ∑ S₁ ∈ rawLifts f (D.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2)))),
            F (ofRaw (insert s((a, u.2), (b, v.2)) S₁)) := by
  have hu' : u ∉ Raw.points (D.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2)))) :=
    fun h => hu (D.scaled_points_mod u h)
  have hv' : v ∉ Raw.points (D.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2)))) :=
    fun h => hv (D.scaled_points_mod v h)
  have hvalid := D.scaled_isValid.insert huv hu' hv'
  have hdisj : Disjoint ({s(u, v)} : Finset (Sym2 (ι × ℕ)))
      (D.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2)))) := by
    rw [Finset.disjoint_singleton_left]
    intro h
    exact hu' (Raw.mem_points.mpr ⟨_, h, Sym2.mem_mk_left u v⟩)
  unfold addChord
  rw [sum_rawLifts_chords_ofRaw f hvalid, Finset.insert_eq,
    sum_rawLifts_union f hdisj (fun S => F (ofRaw S)),
    sum_rawLifts_singleton f huv]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro S₁ _
  rw [Finset.insert_eq]

/-- Over a chord of `T`, a set of chords lying over `T` has a chord with the same heights. -/
theorem exists_over_chord {T : Finset (Sym2 (ι × ℕ))} {S : Finset (Sym2 (κ × ℕ))}
    (hS : S ∈ rawLifts f T) {u v : ι × ℕ} (huv : s(u, v) ∈ T) :
    ∃ α β, f α = some u.1 ∧ f β = some v.1 ∧ s((α, u.2), (β, v.2)) ∈ S := by
  obtain ⟨c, hc, hcd⟩ := exists_over_of_mem f hS huv
  have key : ∀ (x : ι × ℕ) (w : κ × ℕ), Prod.map f id w = Prod.map some id x →
      f w.1 = some x.1 ∧ w = (w.1, x.2) := by
    intro x w hxw
    rw [Prod.ext_iff] at hxw
    exact ⟨hxw.1, Prod.ext rfl hxw.2⟩
  induction c using Sym2.ind with
  | _ z w =>
    rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hcd
    rcases hcd with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · obtain ⟨k1, k2⟩ := key u z e1
      obtain ⟨k3, k4⟩ := key v w e2
      refine ⟨z.1, w.1, k1, k3, ?_⟩
      rw [← k2, ← k4]
      exact hc
    · obtain ⟨k1, k2⟩ := key v z e1
      obtain ⟨k3, k4⟩ := key u w e2
      refine ⟨w.1, z.1, k3, k1, ?_⟩
      rw [← k2, ← k4, Sym2.eq_swap]
      exact hc

end Lifts

end Diagram

namespace ChordAlgebra

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The four-term relation holds among the classes of diagrams. -/
theorem of_fourTerm {D : Diagram ι} {p q : ι × ℕ} (hpq : s(p, q) ∈ D.chords) (r : ι × ℕ) :
    of R ι (D.fourTerm p q r 0) + of R ι (D.fourTerm p q r 2) =
      of R ι (D.fourTerm p q r 1) + of R ι (D.fourTerm p q r 3) := by
  have h := RingQuot.mkAlgHom_rel R (s := FourTermRel R ι) ⟨D, p, q, r, hpq, rfl, rfl⟩
  rw [map_add, map_add] at h
  exact h

open Diagram

variable [Fintype κ] (f : κ → Option ι)

/-- The four-term relation among the liftings, for a fixed lifting of the given diagram and a
fixed strand for the fixed end of the moving chord: the sum over the strands for the moving
end. -/
theorem sum_insert_fourTerm {D : Diagram ι} {p q : ι × ℕ} (hpq : s(p, q) ∈ D.chords) {H : ℕ}
    (hH : H % 4 = 0) {S₁ : Finset (Sym2 (κ × ℕ))}
    (hS₁ : S₁ ∈ rawLifts f (D.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2)))))
    (a : κ) :
    ∑ b ∈ Finset.univ.filter (fun b => f b = some p.1),
        of R κ (ofRaw (insert s((a, H), (b, 4 * p.2 + 1)) S₁)) +
      ∑ b ∈ Finset.univ.filter (fun b => f b = some q.1),
        of R κ (ofRaw (insert s((a, H), (b, 4 * q.2 + 1)) S₁)) =
    ∑ b ∈ Finset.univ.filter (fun b => f b = some p.1),
        of R κ (ofRaw (insert s((a, H), (b, 4 * p.2 + 3)) S₁)) +
      ∑ b ∈ Finset.univ.filter (fun b => f b = some q.1),
        of R κ (ofRaw (insert s((a, H), (b, 4 * q.2 + 3)) S₁)) := by
  have hvalS : Raw.IsValid S₁ := isValid_of_mem_rawLifts f D.scaled_isValid hS₁
  have hmodS : ∀ z ∈ Raw.points S₁, z.2 % 4 = 2 := by
    intro z hz
    obtain ⟨j, -, hjz⟩ := exists_of_mem_points_rawLifts f hS₁ hz
    exact D.scaled_points_mod _ hjz
  have hd : s((p.1, 4 * p.2 + 2), (q.1, 4 * q.2 + 2)) ∈
      D.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2))) :=
    Finset.mem_image.mpr ⟨s(p, q), hpq, rfl⟩
  obtain ⟨α, β, hα, hβ, hc⟩ := exists_over_chord f hS₁ hd
  simp only at hα hβ hc
  have hαS : (α, 4 * p.2 + 2) ∈ Raw.points S₁ := Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_left _ _⟩
  have hβS : (β, 4 * q.2 + 2) ∈ Raw.points S₁ :=
    Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_right _ _⟩
  have hinj := injOn_points_of_mem_rawLifts f D.scaled_isValid hS₁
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

/-- The liftings of the four diagrams of a four-term relation satisfy the four-term relation in
the algebra of chord diagrams. -/
theorem sum_rawLifts_fourTerm {D : Diagram ι} {p q : ι × ℕ} (hpq : s(p, q) ∈ D.chords)
    (r : ι × ℕ) :
    ∑ S ∈ rawLifts f (D.fourTerm p q r 0).chords, of R κ (ofRaw S) +
        ∑ S ∈ rawLifts f (D.fourTerm p q r 2).chords, of R κ (ofRaw S) =
      ∑ S ∈ rawLifts f (D.fourTerm p q r 1).chords, of R κ (ofRaw S) +
        ∑ S ∈ rawLifts f (D.fourTerm p q r 3).chords, of R κ (ofRaw S) := by
  have hL : ∀ v : ι × ℕ, v.2 % 4 = 1 ∨ v.2 % 4 = 3 →
      ∑ S ∈ rawLifts f (D.addChord (r.1, 4 * r.2) v).chords, of R κ (ofRaw S) =
        ∑ a ∈ Finset.univ.filter (fun a => f a = some r.1),
          ∑ S₁ ∈ rawLifts f (D.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2)))),
            ∑ b ∈ Finset.univ.filter (fun b => f b = some v.1),
              of R κ (ofRaw (insert s((a, 4 * r.2), (b, v.2)) S₁)) := by
    intro v hv
    have huv : (r.1, 4 * r.2) ≠ v := by
      rintro rfl
      simp only at hv
      omega
    rw [sum_rawLifts_addChord f D huv (by simp only; omega) (by omega)
      (fun X => of R κ X)]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_comm
  have e0 : D.fourTerm p q r 0 = D.addChord (r.1, 4 * r.2) (p.1, 4 * p.2 + 1) := rfl
  have e1 : D.fourTerm p q r 1 = D.addChord (r.1, 4 * r.2) (p.1, 4 * p.2 + 3) := rfl
  have e2 : D.fourTerm p q r 2 = D.addChord (r.1, 4 * r.2) (q.1, 4 * q.2 + 1) := rfl
  have e3 : D.fourTerm p q r 3 = D.addChord (r.1, 4 * r.2) (q.1, 4 * q.2 + 3) := rfl
  rw [e0, e1, e2, e3, hL (p.1, 4 * p.2 + 1) (Or.inl (by simp only; omega)),
    hL (p.1, 4 * p.2 + 3) (Or.inr (by simp only; omega)),
    hL (q.1, 4 * q.2 + 1) (Or.inl (by simp only; omega)),
    hL (q.1, 4 * q.2 + 3) (Or.inr (by simp only; omega)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S₁ hS₁
  exact sum_insert_fourTerm R f hpq (by omega) hS₁ a

end ChordAlgebra

end StrandChord

namespace StrandChord

namespace Diagram

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The diagram of a valid raw chord set has as many chords as the set. -/
theorem degree_ofRaw {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) :
    (ofRaw T).degree = T.card := by
  unfold degree
  rw [chords_ofRaw_of_isValid hT, Raw.normalize]
  exact Finset.card_image_of_injOn (Raw.map_injOn (Raw.rank_injOn _))

/-- The diagram with one chord has degree `1`. -/
theorem degree_chord (i j : ι) : (chord i j).degree = 1 := by
  unfold chord
  rw [degree_ofRaw, Finset.card_singleton]
  apply Raw.isValid_singleton
  intro h
  exact absurd (Prod.mk.inj h).2 (by decide)

section Lifts

variable [Fintype κ] (f : κ → Option ι)

/-- A sum over the liftings of a diagram is a sum over the sets of chords lying over its
chords. -/
theorem sum_map_lifts {M : Type*} [AddCommMonoid M] (D : Diagram ι) (F : Diagram κ → M) :
    ((D.lifts f).map F).sum = ∑ S ∈ rawLifts f D.chords, F (ofRaw S) := by
  unfold lifts
  rw [Multiset.map_map]
  rfl

/-- A lifting of a diagram has as many chords as the diagram. -/
theorem degree_of_mem_lifts {D : Diagram ι} {E : Diagram κ} (hE : E ∈ D.lifts f) :
    E.degree = D.degree := by
  unfold lifts at hE
  obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.mp hE
  have hS' : S ∈ rawLifts f D.chords := hS
  rw [degree_ofRaw (isValid_of_mem_rawLifts f D.isValid_chords hS')]
  exact ((mem_rawLifts f).mp hS').1

end Lifts

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]
  (f : κ → Option ι)

omit [DecidableEq κ] [Fintype κ] in
/-- The class of the diagram with one chord has degree `1`. -/
theorem of_chord_mem_degreePart (i j : ι) : of R ι (chord i j) ∈ degreePart R ι 1 :=
  Submodule.subset_span ⟨chord i j, degree_chord i j, rfl⟩

/-- The diagram without chords has one lifting, the diagram without chords. -/
theorem liftSum_one : (((1 : Diagram ι).lifts f).map (of R κ)).sum = 1 := by
  rw [sum_map_lifts, sum_rawLifts_one, map_one]

/-- The sum of the classes of the liftings is multiplicative. -/
theorem liftSum_mul (D E : Diagram ι) :
    (((D * E).lifts f).map (of R κ)).sum =
      ((D.lifts f).map (of R κ)).sum * ((E.lifts f).map (of R κ)).sum := by
  rw [sum_map_lifts, sum_map_lifts, sum_map_lifts, sum_rawLifts_mul, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  rw [map_mul]

/-- The sums of the classes of the liftings of the four diagrams of a four-term relation satisfy
the four-term relation. -/
theorem liftSum_fourTerm {D : Diagram ι} {p q : ι × ℕ} (hpq : s(p, q) ∈ D.chords) (r : ι × ℕ) :
    (((D.fourTerm p q r 0).lifts f).map (of R κ)).sum +
        (((D.fourTerm p q r 2).lifts f).map (of R κ)).sum =
      (((D.fourTerm p q r 1).lifts f).map (of R κ)).sum +
        (((D.fourTerm p q r 3).lifts f).map (of R κ)).sum := by
  rw [sum_map_lifts, sum_map_lifts, sum_map_lifts, sum_map_lifts]
  exact sum_rawLifts_fourTerm R f hpq r

/-- The sum of the classes of the liftings of a diagram has the degree of the diagram. -/
theorem liftSum_mem_degreePart (D : Diagram ι) :
    ((D.lifts f).map (of R κ)).sum ∈ degreePart R κ D.degree := by
  apply multiset_sum_mem
  intro x hx
  obtain ⟨E, hE, rfl⟩ := Multiset.mem_map.mp hx
  exact Submodule.subset_span ⟨E, degree_of_mem_lifts f hE, rfl⟩

end ChordAlgebra

end StrandChord

namespace StrandChord

namespace Diagram

variable {ι : Type*} [DecidableEq ι]

/-- The raw chord set of `addChord` is valid when the two new end points are different and
their heights are not `2` modulo `4`. -/
theorem addChord_raw_isValid (D : Diagram ι) {u v : ι × ℕ} (huv : u ≠ v) (hu : u.2 % 4 ≠ 2)
    (hv : v.2 % 4 ≠ 2) :
    Raw.IsValid
      (insert s(u, v) (D.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2))))) :=
  (scaled_isValid D).insert huv (fun h => hu (scaled_points_mod D u h))
    (fun h => hv (scaled_points_mod D v h))

/-- Adding a chord raises the degree by one. -/
theorem degree_addChord (D : Diagram ι) {u v : ι × ℕ} (huv : u ≠ v) (hu : u.2 % 4 ≠ 2)
    (hv : v.2 % 4 ≠ 2) : (D.addChord u v).degree = D.degree + 1 := by
  have hinj : Function.Injective (fun z : ι × ℕ => (z.1, 4 * z.2 + 2)) := by
    intro x y hxy
    have h1 : x.1 = y.1 := (Prod.mk.inj hxy).1
    have h2 : 4 * x.2 + 2 = 4 * y.2 + 2 := (Prod.mk.inj hxy).2
    exact Prod.ext h1 (by omega)
  unfold addChord
  rw [degree_ofRaw (addChord_raw_isValid D huv hu hv), Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ (Sym2.map.injective hinj)]
  · rfl
  · intro h
    exact hu (scaled_points_mod D u (Raw.mem_points.mpr ⟨_, h, Sym2.mem_mk_left u v⟩))

/-- Each diagram of a four-term quadruple has one chord more than the given diagram. -/
theorem degree_fourTerm (D : Diagram ι) (p q r : ι × ℕ) (k : Fin 4) :
    (D.fourTerm p q r k).degree = D.degree + 1 := by
  have hne : ∀ a b : ι, ∀ m n : ℕ, m % 4 = 0 → n % 4 ≠ 0 → ((a, m) : ι × ℕ) ≠ (b, n) := by
    intro a b m n hm hn h
    have := (Prod.mk.inj h).2
    omega
  fin_cases k
  · exact degree_addChord D (hne _ _ _ _ (by omega) (by omega)) (by simp) (by simp)
  · exact degree_addChord D (hne _ _ _ _ (by omega) (by omega)) (by simp) (by simp)
  · exact degree_addChord D (hne _ _ _ _ (by omega) (by omega)) (by simp) (by simp)
  · exact degree_addChord D (hne _ _ _ _ (by omega) (by omega)) (by simp) (by simp)

/-- A diagram without chords is the unit diagram. -/
theorem eq_one_of_degree_eq_zero {D : Diagram ι} (h : D.degree = 0) : D = 1 :=
  ext_chords ((Finset.card_eq_zero.mp h).trans chords_one.symm)

/-- A diagram with one chord is the diagram `chord i j` for the strands `i` and `j` of its end
points. -/
theorem exists_eq_chord_of_degree_eq_one {D : Diagram ι} (h : D.degree = 1) :
    ∃ i j : ι, D = chord i j := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h
  have key : ∀ x y : ι × ℕ, D.chords = {s(x, y)} → (x.1 = y.1 → x.2 < y.2) →
      D = chord x.1 y.1 := by
    intro x y hxy hlt
    have hmem : s(x, y) ∈ D.chords := by
      rw [hxy]
      exact Finset.mem_singleton_self _
    have hne : x ≠ y := fun h => D.not_isDiag _ hmem (Sym2.mk_isDiag_iff.mpr h)
    have hT : Raw.IsValid ({s(x, y)} : Finset (Sym2 (ι × ℕ))) := Raw.isValid_singleton hne
    have himage : ({s(x, y)} : Finset (Sym2 (ι × ℕ))).image
        (Sym2.map (fun z => if z = x then (x.1, 0) else (z.1, 1))) = {s((x.1, 0), (y.1, 1))} := by
      rw [Finset.image_singleton, Sym2.map_mk, if_pos rfl, if_neg hne.symm]
    have hpts : ∀ z ∈ Raw.points ({s(x, y)} : Finset (Sym2 (ι × ℕ))), z = x ∨ z = y := by
      intro z hz
      rw [Raw.points_singleton] at hz
      simpa using hz
    rw [← ofRaw_chords D, hxy]
    unfold chord
    rw [← himage]
    refine (ofRaw_image hT ?_ ?_).symm
    · intro z _
      by_cases hz : z = x
      · rw [if_pos hz, hz]
      · rw [if_neg hz]
    · intro z hz w hw h1 h2
      rcases hpts z hz with rfl | rfl
      · rcases hpts w hw with rfl | rfl
        · exact absurd h2 (lt_irrefl _)
        · rw [if_pos rfl, if_neg hne.symm]
          exact Nat.zero_lt_one
      · rcases hpts w hw with rfl | rfl
        · exact absurd h2 (lt_asymm (hlt h1.symm))
        · exact absurd h2 (lt_irrefl _)
  induction c using Sym2.ind with
  | _ x y =>
    by_cases hlt : x.1 = y.1 → x.2 < y.2
    · exact ⟨x.1, y.1, key x y hc hlt⟩
    · rw [Classical.not_imp] at hlt
      have hne : x ≠ y := by
        intro h
        refine D.not_isDiag _ ?_ (Sym2.mk_isDiag_iff.mpr h)
        rw [hc]
        exact Finset.mem_singleton_self _
      refine ⟨y.1, x.1, key y x (by rw [hc, Sym2.eq_swap]) fun _ => ?_⟩
      rcases Nat.lt_or_ge y.2 x.2 with h2 | h2
      · exact h2
      · exact absurd (Prod.ext hlt.1 (le_antisymm h2 (not_lt.mp hlt.2))) hne

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι]

/-- A multiplicative map on diagrams whose values satisfy the four-term relations has a linear
extension that takes the same value on the two sides of every four-term relation. -/
theorem lift_rel {B : Type*} [Semiring B] [Algebra R B] (g : Diagram ι →* B)
    (hg : ∀ (D : Diagram ι) (p q r : ι × ℕ), s(p, q) ∈ D.chords →
      g (D.fourTerm p q r 0) + g (D.fourTerm p q r 2) =
        g (D.fourTerm p q r 1) + g (D.fourTerm p q r 3))
    (x y : MonoidAlgebra R (Diagram ι)) (h : FourTermRel R ι x y) :
    MonoidAlgebra.lift R B (Diagram ι) g x = MonoidAlgebra.lift R B (Diagram ι) g y := by
  obtain ⟨D, p, q, r, hpq, rfl, rfl⟩ := h
  rw [map_add, map_add, MonoidAlgebra.lift_of, MonoidAlgebra.lift_of, MonoidAlgebra.lift_of,
    MonoidAlgebra.lift_of]
  exact hg D p q r hpq

/-- The value on the class of a diagram of the algebra map given by a multiplicative map on
diagrams. -/
theorem lift_of {B : Type*} [Semiring B] [Algebra R B] (g : Diagram ι →* B)
    (hg : ∀ x y : MonoidAlgebra R (Diagram ι), FourTermRel R ι x y →
      MonoidAlgebra.lift R B (Diagram ι) g x = MonoidAlgebra.lift R B (Diagram ι) g y)
    (D : Diagram ι) : lift R ι g hg (of R ι D) = g D := by
  unfold lift of
  rw [MonoidHom.comp_apply]
  erw [RingQuot.liftAlgHom_mkAlgHom_apply]
  exact MonoidAlgebra.lift_of g D

/-- Two algebra maps out of the algebra of chord diagrams that agree on the classes of diagrams
are equal. -/
theorem algHom_ext {B : Type*} [Semiring B] [Algebra R B] {φ ψ : ChordAlgebra R ι →ₐ[R] B}
    (h : ∀ D : Diagram ι, φ (of R ι D) = ψ (of R ι D)) : φ = ψ := by
  apply RingQuot.ringQuot_ext'
  apply (MonoidAlgebra.lift R B (Diagram ι)).symm.injective
  exact MonoidHom.ext h

/-- The classes of the diagrams span the algebra of chord diagrams. -/
theorem span_range_of : Submodule.span R (Set.range (of R ι)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (FourTermRel R ι) x
  induction y using MonoidAlgebra.induction_on with
  | of D => exact Submodule.subset_span ⟨D, rfl⟩
  | add a b ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  | smul r a ha =>
    rw [map_smul]
    exact Submodule.smul_mem _ r ha

variable (ι)

/-- The augmentation of the algebra of chord diagrams: the algebra map to the scalars that
sends the class of every diagram to `1`. -/
noncomputable def augmentation : ChordAlgebra R ι →ₐ[R] R :=
  lift R ι 1 (lift_rel R 1 fun _ _ _ _ _ => rfl)

/-- The augmentation sends the class of every diagram to `1`. -/
theorem augmentation_of (D : Diagram ι) : augmentation R ι (of R ι D) = 1 :=
  lift_of R 1 _ D

/-- Over a nontrivial ring the class of a diagram is not zero. -/
theorem of_ne_zero [Nontrivial R] (D : Diagram ι) : of R ι D ≠ 0 := by
  intro h
  have h1 := augmentation_of R ι D
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The scalars embed in the algebra of chord diagrams. -/
theorem algebraMap_injective : Function.Injective (algebraMap R (ChordAlgebra R ι)) := by
  intro a b hab
  have h := congrArg (augmentation R ι) hab
  rwa [AlgHom.commutes, AlgHom.commutes] at h

/-- The algebra map that records the degree: the class of a diagram `D` with `d` chords goes to
the monomial of degree `d` with coefficient the class of `D`. -/
noncomputable def gradeHom : ChordAlgebra R ι →ₐ[R] Polynomial (ChordAlgebra R ι) :=
  lift R ι
    { toFun := fun D => Polynomial.monomial D.degree (of R ι D)
      map_one' := by
        rw [degree_one, map_one]
        rfl
      map_mul' := fun D E => by
        rw [degree_mul, map_mul, Polynomial.monomial_mul_monomial] }
    (lift_rel R _ fun D p q r hpq => by
      show Polynomial.monomial _ _ + Polynomial.monomial _ _ =
        Polynomial.monomial _ _ + Polynomial.monomial _ _
      rw [degree_fourTerm, degree_fourTerm, degree_fourTerm, degree_fourTerm,
        ← (Polynomial.monomial (D.degree + 1)).map_add,
        ← (Polynomial.monomial (D.degree + 1)).map_add,
        of_fourTerm R hpq r])

/-- The value of the degree-recording map on the class of a diagram. -/
theorem gradeHom_of (D : Diagram ι) :
    gradeHom R ι (of R ι D) = Polynomial.monomial D.degree (of R ι D) :=
  lift_of R _ _ D

/-- The degree-recording map sends an element of the part of degree `m` to the monomial of
degree `m` with this element as coefficient. -/
theorem gradeHom_of_mem {m : ℕ} {x : ChordAlgebra R ι} (hx : x ∈ degreePart R ι m) :
    gradeHom R ι x = Polynomial.monomial m x := by
  unfold degreePart at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, rfl⟩ := hy
    rw [gradeHom_of, show D.degree = m from hD]
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul c a _ ha => rw [map_smul, ha, Polynomial.smul_monomial]

/-- The class of a diagram lies in the part of its degree. -/
theorem of_mem_degreePart (D : Diagram ι) : of R ι D ∈ degreePart R ι D.degree :=
  Submodule.subset_span ⟨D, rfl, rfl⟩

/-- The parts of different degrees of the algebra of chord diagrams are independent and span it:
the algebra is the direct sum of its parts by degree. -/
theorem isInternal_degreePart : DirectSum.IsInternal (degreePart R ι) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro m
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have h1 : (gradeHom R ι x).coeff m = x := by
      rw [gradeHom_of_mem R ι hx, Polynomial.coeff_monomial, if_pos rfl]
    have h2 : (gradeHom R ι x).coeff m = 0 := by
      refine Submodule.iSup_induction (motive := fun y => (gradeHom R ι y).coeff m = 0) _ hx'
        ?_ ?_ ?_
      · intro n y hy
        refine Submodule.iSup_induction (motive := fun y => (gradeHom R ι y).coeff m = 0) _ hy
          ?_ ?_ ?_
        · intro hn z hz
          rw [gradeHom_of_mem R ι hz, Polynomial.coeff_monomial, if_neg hn]
        · rw [map_zero, Polynomial.coeff_zero]
        · intro a b ha hb
          rw [map_add, Polynomial.coeff_add, ha, hb, add_zero]
      · rw [map_zero, Polynomial.coeff_zero]
      · intro a b ha hb
        rw [map_add, Polynomial.coeff_add, ha, hb, add_zero]
    rw [← h1, h2]
  · rw [eq_top_iff, ← span_range_of R, Submodule.span_le]
    rintro _ ⟨D, rfl⟩
    exact Submodule.mem_iSup_of_mem D.degree (of_mem_degreePart R ι D)

/-- Over a nontrivial ring the class of a diagram lies in the part of degree `m` only if the
diagram has `m` chords. -/
theorem degree_eq_of_of_mem [Nontrivial R] {D : Diagram ι} {m : ℕ}
    (h : of R ι D ∈ degreePart R ι m) : D.degree = m := by
  have h1 := gradeHom_of_mem R ι h
  rw [gradeHom_of] at h1
  by_contra hne
  have h2 := congrArg (fun P => Polynomial.coeff P m) h1
  simp only [Polynomial.coeff_monomial, if_neg hne] at h2
  exact of_ne_zero R ι D h2.symm

/-- The part of degree `0` of the algebra of chord diagrams consists of the scalars. -/
theorem degreePart_zero : degreePart R ι 0 = Submodule.span R {1} := by
  unfold degreePart
  congr 1
  ext x
  constructor
  · rintro ⟨D, hD, rfl⟩
    have hD' : D.chords = ∅ := Finset.card_eq_zero.mp hD
    have : D = 1 := Diagram.ext_chords (hD'.trans (chords_one).symm)
    rw [this, map_one]
    rfl
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    exact ⟨1, degree_one, by rw [hx, map_one]⟩

/-- The part of degree `1` of the algebra of chord diagrams is spanned by the classes of the
diagrams with one chord. -/
theorem degreePart_one :
    degreePart R ι 1 =
      Submodule.span R (Set.range fun ij : ι × ι => of R ι (chord ij.1 ij.2)) := by
  unfold degreePart
  congr 1
  ext x
  constructor
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨i, j, rfl⟩ := exists_eq_chord_of_degree_eq_one hD
    exact ⟨(i, j), rfl⟩
  · rintro ⟨ij, rfl⟩
    exact ⟨chord ij.1 ij.2, degree_chord _ _, rfl⟩

end ChordAlgebra

end StrandChord
