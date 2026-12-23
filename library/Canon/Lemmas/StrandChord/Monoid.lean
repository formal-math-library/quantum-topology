/-
Stacking of chord diagrams on strands is associative and has the empty diagram as its unit.
-/
import Mathlib.Algebra.Group.Defs
import Canon.StrandChord.Operations

/-!
# The monoid of chord diagrams on strands

The chords of a stacked diagram are computed, and with them the monoid laws.
-/

namespace StrandChord

namespace Diagram

variable {ι : Type*} [DecidableEq ι]

/-- The chords of a diagram form a valid raw chord set. -/
theorem isValid_chords (D : Diagram ι) : Raw.IsValid D.chords :=
  ⟨D.not_isDiag, D.disjoint⟩

/-- The end points of a diagram form a lower set. -/
theorem isLower_points (D : Diagram ι) : Raw.IsLower (Raw.points D.chords) := by
  intro x hx h hh
  obtain ⟨c, hc, hxc⟩ := Raw.mem_points.mp hx
  obtain ⟨c', hc', hxc'⟩ := D.lower c hc x (Sym2.mem_toFinset.mpr hxc) h hh
  exact Raw.mem_points.mpr ⟨c', hc', hxc'⟩

/-- The diagram of the chords of a diagram is that diagram. -/
@[simp] theorem ofRaw_chords (D : Diagram ι) : ofRaw D.chords = D := by
  apply ext_chords
  unfold ofRaw
  rw [dif_pos D.isValid_chords]
  exact Raw.normalize_eq_self D.isLower_points

/-- The chords of the diagram of a valid raw chord set whose end points form a lower set. -/
theorem chords_ofRaw {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T)
    (hl : Raw.IsLower (Raw.points T)) : (ofRaw T).chords = T := by
  unfold ofRaw
  rw [dif_pos hT]
  exact Raw.normalize_eq_self hl

/-- A point `(i, h)` is an end point of a diagram exactly when `h` is below the number of end
points on the strand `i`. -/
theorem mem_points_iff (D : Diagram ι) (i : ι) (h : ℕ) :
    (i, h) ∈ Raw.points D.chords ↔ h < D.count i :=
  Raw.mem_iff_lt_card D.isLower_points i h

/-- The empty diagram has no chords. -/
@[simp] theorem chords_one : (1 : Diagram ι).chords = ∅ := by
  show (ofRaw ∅).chords = ∅
  rw [chords_ofRaw]
  · exact ⟨by simp, by simp⟩
  · intro x hx
    simp at hx

/-- The empty diagram has no end points. -/
@[simp] theorem count_one (i : ι) : (1 : Diagram ι).count i = 0 := by
  simp [count]

/-- The raw chord set that defines the stacking of `D` on `E`. -/
theorem stack_raw_isValid (D E : Diagram ι) :
    Raw.IsValid (E.chords ∪ D.chords.image (Sym2.map (fun x => (x.1, x.2 + E.count x.1)))) := by
  have hinj : Function.Injective (fun x : ι × ℕ => (x.1, x.2 + E.count x.1)) := by
    intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    rw [h1] at h2
    exact Prod.ext h1 (Nat.add_right_cancel h2)
  have hcross : ∀ c ∈ E.chords, ∀ d ∈ D.chords, ∀ x,
      x ∈ c → x ∈ Sym2.map (fun x : ι × ℕ => (x.1, x.2 + E.count x.1)) d → False := by
    intro c hc d _ x hxc hxd
    obtain ⟨y, _, rfl⟩ := Sym2.mem_map.mp hxd
    have := (E.mem_points_iff y.1 (y.2 + E.count y.1)).mp (Raw.mem_points.mpr ⟨c, hc, hxc⟩)
    omega
  constructor
  · intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact E.not_isDiag c hc
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
      intro hdiag
      apply D.not_isDiag d hd
      induction d using Sym2.ind with
      | _ x y =>
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at hdiag
        exact Sym2.mk_isDiag_iff.mpr (hinj hdiag)
  · intro c hc c' hc' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Sym2.mem_toFinset] at hx hx'
    rcases Finset.mem_union.mp hc with hc | hc <;> rcases Finset.mem_union.mp hc' with hc' | hc'
    · exact hne (E.isValid_chords.eq_of_mem hc hc' hx hx')
    · obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hc'
      exact hcross c hc d' hd' x hx hx'
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
      exact hcross c' hc' d hd x hx' hx
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hc'
      obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
      obtain ⟨y', hy', hyy'⟩ := Sym2.mem_map.mp hx'
      have := hinj hyy'
      subst this
      rw [D.isValid_chords.eq_of_mem hd hd' hy hy'] at hne
      exact hne rfl

/-- The end points of the raw chord set that defines the stacking of `D` on `E` form a lower
set. -/
theorem stack_raw_isLower (D E : Diagram ι) :
    Raw.IsLower (Raw.points
      (E.chords ∪ D.chords.image (Sym2.map (fun x => (x.1, x.2 + E.count x.1))))) := by
  intro x hx h hh
  rw [Raw.points_union, Raw.points_image, Finset.mem_union] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl (E.isLower_points x hx h hh)
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simp only at hh ⊢
    by_cases hlt : h < E.count y.1
    · exact Or.inl ((E.mem_points_iff y.1 h).mpr hlt)
    · right
      refine Finset.mem_image.mpr ⟨(y.1, h - E.count y.1), ?_, ?_⟩
      · exact D.isLower_points y hy _ (by omega)
      · simp only
        congr 1
        omega

/-- The chords of `D` stacked on `E`: those of `E`, and those of `D` raised on each strand by the
number of end points of `E` on it. -/
theorem chords_mul (D E : Diagram ι) :
    (D * E).chords = E.chords ∪ D.chords.image (Sym2.map (fun x => (x.1, x.2 + E.count x.1))) :=
  chords_ofRaw (stack_raw_isValid D E) (stack_raw_isLower D E)

/-- The number of end points on a strand adds up under stacking. -/
theorem count_mul (D E : Diagram ι) (i : ι) : (D * E).count i = D.count i + E.count i := by
  have key : ∀ h, h < (D * E).count i ↔ h < D.count i + E.count i := by
    intro h
    rw [← mem_points_iff, chords_mul, Raw.points_union, Raw.points_image, Finset.mem_union,
      mem_points_iff]
    constructor
    · rintro (hlt | hmem)
      · omega
      · obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp hmem
        have h1 : y.1 = i := congrArg Prod.fst hyeq
        have h2 : y.2 + E.count y.1 = h := congrArg Prod.snd hyeq
        have h3 : y.2 < D.count y.1 := (D.mem_points_iff y.1 y.2).mp hy
        rw [h1] at h2 h3
        omega
    · intro hlt
      by_cases hE : h < E.count i
      · exact Or.inl hE
      · right
        refine Finset.mem_image.mpr ⟨(i, h - E.count i), ?_, ?_⟩
        · exact (D.mem_points_iff i _).mpr (by omega)
        · simp only
          congr 1
          omega
  rcases Nat.lt_trichotomy ((D * E).count i) (D.count i + E.count i) with h | h | h
  · exact absurd ((key _).mpr h) (lt_irrefl _)
  · exact h
  · exact absurd ((key _).mp h) (lt_irrefl _)

/-- Stacking on the empty diagram changes nothing. -/
protected theorem mul_one (D : Diagram ι) : D * 1 = D := by
  apply ext_chords
  rw [chords_mul, chords_one, Finset.empty_union]
  have : (fun x : ι × ℕ => (x.1, x.2 + (1 : Diagram ι).count x.1)) = id := by
    funext x
    simp
  rw [this, Sym2.map_id, Finset.image_id]

/-- Stacking the empty diagram on a diagram changes nothing. -/
protected theorem one_mul (D : Diagram ι) : 1 * D = D := by
  apply ext_chords
  rw [chords_mul, chords_one, Finset.image_empty, Finset.union_empty]

/-- Stacking is associative. -/
protected theorem mul_assoc (A B C : Diagram ι) : A * B * C = A * (B * C) := by
  apply ext_chords
  have key : ∀ c : Sym2 (ι × ℕ),
      Sym2.map (fun x : ι × ℕ => (x.1, x.2 + C.count x.1))
        (Sym2.map (fun x : ι × ℕ => (x.1, x.2 + B.count x.1)) c) =
      Sym2.map (fun x : ι × ℕ => (x.1, x.2 + (B * C).count x.1)) c := by
    intro c
    rw [Sym2.map_map]
    refine congrFun (congrArg Sym2.map ?_) c
    funext x
    simp only [Function.comp_apply, count_mul, Prod.mk.injEq, true_and]
    omega
  rw [chords_mul A (B * C), chords_mul B C, chords_mul (A * B) C, chords_mul A B,
    Finset.image_union, Finset.image_image, Finset.union_assoc]
  refine congrArg _ (congrArg _ ?_)
  exact Finset.image_congr (fun c _ => key c)

/-- The empty diagram has degree `0`. -/
@[simp] theorem degree_one : (1 : Diagram ι).degree = 0 := by
  unfold degree
  rw [chords_one, Finset.card_empty]

/-- The degree adds up under stacking. -/
theorem degree_mul (D E : Diagram ι) : (D * E).degree = D.degree + E.degree := by
  have hinj : Function.Injective (fun x : ι × ℕ => (x.1, x.2 + E.count x.1)) := by
    intro x y hxy
    have h1 : x.1 = y.1 := (Prod.mk.inj hxy).1
    have h2 : x.2 + E.count x.1 = y.2 + E.count y.1 := (Prod.mk.inj hxy).2
    rw [h1] at h2
    exact Prod.ext h1 (Nat.add_right_cancel h2)
  have hdisj : Disjoint E.chords
      (D.chords.image (Sym2.map (fun x : ι × ℕ => (x.1, x.2 + E.count x.1)))) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hc'
    induction d using Sym2.ind with
    | _ x y =>
      have hx : (x.1, x.2 + E.count x.1) ∈ Raw.points E.chords :=
        Raw.mem_points.mpr ⟨_, hc, by rw [Sym2.map_mk]; exact Sym2.mem_mk_left _ _⟩
      have := (E.mem_points_iff _ _).mp hx
      omega
  unfold degree
  rw [chords_mul, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (Sym2.map.injective hinj), Nat.add_comm]

/-- Chord diagrams on a family of strands form a monoid under stacking. -/
instance instMonoid : Monoid (Diagram ι) :=
  { Diagram.instMul, Diagram.instOne with
    mul_assoc := Diagram.mul_assoc
    one_mul := Diagram.one_mul
    mul_one := Diagram.mul_one }

end Diagram

end StrandChord
