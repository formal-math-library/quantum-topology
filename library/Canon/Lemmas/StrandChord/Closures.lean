/-
Closing the strands of a chord diagram to several circles.
-/
import Canon.Lemmas.ChordDiagram.LinesWord
import Canon.Lemmas.StrandChord.ClosureChords
import Canon.Lemmas.StrandChord.GlueRules
import Canon.Lemmas.StrandChord.GlueLinear

/-!
# The closure of chord diagrams on strands to several circles

Share the strands of a chord diagram among `k` circles, and join the strands of each circle end
to start, in a given order, to a closed curve.  The diagram becomes a chord diagram on `k`
circles, and the four-term relations of the strands go to four-term relations of the circles, so
this defines a linear map from the algebra of chord diagrams on strands to the space of chord
diagrams on `k` circles.  Each closed curve runs through its strands downwards, as in the
closure to one circle (`StrandChord.ChordAlgebra.closure`).

* `StrandChord.walksKey`: the place of a point of the strands on the closed curves.
* `StrandChord.ChordAlgebra.closures`: the closure as a linear map.
* `StrandChord.Diagram.closuresClass_glue_turn`: the closure of a diagram some of whose
  strands are turned upside down, read strand by strand.
-/

namespace StrandChord

open ChordDiagram

variable {ι : Type*} [DecidableEq ι] {k : ℕ}

/-- Equality of places on the closed curves is decidable: a shortcut that keeps the search for
this instance small. -/
local instance decidableEqPlace : DecidableEq (Fin k ×ₗ ℕ ×ₗ ℕᵒᵈ) := inferInstance

/-- The place of a point of the strands on the closed curves: the strand `s` lies on the circle
`comp s`, whose curve runs through the strands of the list `o (comp s)` in their order, each
strand downwards.  The places are ordered first by the circle, then along its curve. -/
def walksKey (comp : ι → Fin k) (o : Fin k → List ι) (z : ι × ℕ) : Fin k ×ₗ ℕ ×ₗ ℕᵒᵈ :=
  toLex (comp z.1, walkKey (o (comp z.1)) z)

/-- The circle of a place on the closed curves. -/
def walksCirc (x : Fin k ×ₗ ℕ ×ₗ ℕᵒᵈ) : Fin k := (ofLex x).1

/-- On one circle, a point comes before another when its strand comes first in the list of the
circle, or they lie on strands with the same number and it is the higher one. -/
theorem walksKey_lt_walksKey {comp : ι → Fin k} {o : Fin k → List ι} {x y : ι × ℕ}
    (h : comp x.1 = comp y.1) :
    walksKey comp o x < walksKey comp o y ↔
      (o (comp x.1)).idxOf x.1 < (o (comp x.1)).idxOf y.1 ∨
        ((o (comp x.1)).idxOf x.1 = (o (comp x.1)).idxOf y.1 ∧ y.2 < x.2) := by
  unfold walksKey
  rw [Prod.Lex.toLex_lt_toLex, ← h, ← walkKey_lt_walkKey]
  simp

/-- When every strand is in the list of its circle, different points have different places on
the closed curves. -/
theorem walksKey_injective {comp : ι → Fin k} {o : Fin k → List ι} (ho : ∀ s, s ∈ o (comp s)) :
    Function.Injective (walksKey comp o) := by
  intro x y h
  have h' := toLex.injective h
  have h1 : comp x.1 = comp y.1 := (Prod.mk.inj h').1
  have h2 : walkKey (o (comp x.1)) x = walkKey (o (comp y.1)) y := (Prod.mk.inj h').2
  rw [← h1] at h2
  have h3 := toLex.injective h2
  have h4 : (o (comp x.1)).idxOf x.1 = (o (comp x.1)).idxOf y.1 := (Prod.mk.inj h3).1
  have h5 : x.2 = y.2 := OrderDual.toDual.injective (Prod.mk.inj h3).2
  exact Prod.ext ((List.idxOf_inj (ho x.1)).1 h4) h5

/-- The chords of a valid raw chord set, placed on the closed curves, form a chord set. -/
theorem isChordSet_image_walksKey {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s, s ∈ o (comp s)) {S : Finset (Sym2 (ι × ℕ))} (hS : Raw.IsValid S) :
    IsChordSet (S.image (Sym2.map (walksKey comp o))) := by
  refine ⟨fun c' hc' => ?_, fun c₁' h₁ c₂' h₂ z hz₁ hz₂ => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    induction c using Sym2.ind with
    | _ x y =>
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
      exact fun h => hS.1 _ hc (Sym2.mk_isDiag_iff.mpr (walksKey_injective ho h))
  · obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp h₂
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hz₁
    obtain ⟨b, hb, hba⟩ := Sym2.mem_map.mp hz₂
    rw [walksKey_injective ho hba] at hb
    rw [hS.eq_of_mem hc₁ hc₂ ha hb]

namespace Diagram

variable (R : Type*) [CommRing R]

/-- The class of the closure of a chord diagram on strands to `k` circles: the chords are placed
on the closed curves, and the end points on each curve are read along it. -/
noncomputable def closuresClass (comp : ι → Fin k) (o : Fin k → List ι) (D : Diagram ι) :
    Space R k :=
  Space.ofLines R walksCirc (D.chords.image (Sym2.map (walksKey comp o)))

/-- The class of the closure of the diagram of a valid raw chord set is read off the raw chord
set. -/
theorem closuresClass_ofRaw {comp : ι → Fin k} {o : Fin k → List ι} (ho : ∀ s, s ∈ o (comp s))
    {S : Finset (Sym2 (ι × ℕ))} (hS : Raw.IsValid S) :
    (ofRaw S).closuresClass R comp o
      = Space.ofLines R walksCirc (S.image (Sym2.map (walksKey comp o))) := by
  unfold closuresClass
  rw [chords_ofRaw_of_isValid hS, Raw.normalize, Finset.image_image, ← Sym2.map_comp]
  refine Space.ofLines_image_congr R S (walksKey comp o)
    (walksKey comp o ∘ Raw.rank (Raw.points S)) walksCirc walksCirc
    (Raw.points S : Set (ι × ℕ)) (fun c hc x hx => Raw.mem_points.mpr ⟨c, hc, hx⟩)
    (walksKey_injective ho).injOn (fun _ _ => rfl) ?_
  intro x _ y hy hc h
  have hc' : comp x.1 = comp y.1 := hc
  rw [walksKey_lt_walksKey hc'] at h
  rw [Function.comp_apply, Function.comp_apply]
  refine (walksKey_lt_walksKey (x := Raw.rank (Raw.points S) x)
    (y := Raw.rank (Raw.points S) y) hc').mpr ?_
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1, Raw.rank_lt_rank hy ((List.idxOf_inj ?_).1 h1.symm) h2⟩
    rw [hc']
    exact ho y.1

/-- The classes of the closures of the four diagrams of a four-term quadruple satisfy the
four-term relation. -/
theorem closuresClass_fourTerm {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s, s ∈ o (comp s)) {T : Fin 4 → Diagram ι} (hT : IsFourTermQuad T) :
    (T 0).closuresClass R comp o + (T 2).closuresClass R comp o
      = (T 1).closuresClass R comp o + (T 3).closuresClass R comp o := by
  obtain ⟨S, P, Q, X, hS, hmod, hPQ, hX, rfl⟩ := hT
  set κ := walksKey comp o with hκ
  have hinj : Function.Injective κ := walksKey_injective ho
  have hP : P ∈ Raw.points S := Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_left P Q⟩
  have hQ : Q ∈ Raw.points S := Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_right P Q⟩
  have hPm := hmod P hP
  have hQm := hmod Q hQ
  -- the class of each of the four diagrams
  have term : ∀ Y : ι × ℕ, (Y.2 % 4 = 1 ∨ Y.2 % 4 = 3) →
      (ofRaw (insert s(X, Y) S)).closuresClass R comp o
        = Space.ofLines R walksCirc (insert s(κ X, κ Y) (S.image (Sym2.map κ))) := by
    intro Y hY
    rw [closuresClass_ofRaw R ho (isValid_insert_of_mod hS hmod hX hY), Finset.image_insert]
    rfl
  -- the points of the curves other than the moving end
  have hA : ∀ z ∈ insert (κ X) (chordPoints (S.image (Sym2.map κ))),
      ∃ z₀ : ι × ℕ, z₀.2 % 4 ≠ 1 ∧ z₀.2 % 4 ≠ 3 ∧ κ z₀ = z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨X, by omega, by omega, rfl⟩
    · obtain ⟨c', hc', hz'⟩ := mem_chordPoints.mp hz
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
      obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hz'
      have := hmod a (Raw.mem_points.mpr ⟨c, hc, ha⟩)
      exact ⟨a, by omega, by omega, rfl⟩
  have hnew : ∀ Y : ι × ℕ, (Y.2 % 4 = 1 ∨ Y.2 % 4 = 3) →
      κ Y ∉ insert (κ X) (chordPoints (S.image (Sym2.map κ))) := by
    intro Y hY h
    obtain ⟨z₀, h1, h3, hz⟩ := hA _ h
    rw [hinj hz] at h1 h3
    omega
  have hXS : κ X ∉ chordPoints (S.image (Sym2.map κ)) := by
    intro h
    obtain ⟨c', hc', hz'⟩ := mem_chordPoints.mp h
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨a, ha, hax⟩ := Sym2.mem_map.mp hz'
    have := hmod a (Raw.mem_points.mpr ⟨c, hc, ha⟩)
    rw [hinj hax] at this
    omega
  -- the comparison of a point with a point of the fixed chord moved by one step
  have cmp : ∀ (z₀ P' : ι × ℕ) (d : ℕ),
      κ z₀ < κ (P'.1, d) ↔ comp z₀.1 < comp P'.1 ∨ (comp z₀.1 = comp P'.1 ∧
        ((o (comp z₀.1)).idxOf z₀.1 < (o (comp z₀.1)).idxOf P'.1 ∨
          ((o (comp z₀.1)).idxOf z₀.1 = (o (comp z₀.1)).idxOf P'.1 ∧ d < z₀.2))) := by
    intro z₀ P' d
    constructor
    · intro h
      rcases lt_or_eq_of_le (show comp z₀.1 ≤ comp P'.1 from
        (Prod.Lex.monotone_fst _ _ h.le)) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, (walksKey_lt_walksKey (y := (P'.1, d)) heq).mp h⟩
    · rintro (hlt | ⟨heq, h⟩)
      · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)
      · exact (walksKey_lt_walksKey (y := (P'.1, d)) heq).mpr h
  have cmp' : ∀ (z₀ P' : ι × ℕ) (d : ℕ),
      κ (P'.1, d) < κ z₀ ↔ comp P'.1 < comp z₀.1 ∨ (comp P'.1 = comp z₀.1 ∧
        ((o (comp P'.1)).idxOf P'.1 < (o (comp P'.1)).idxOf z₀.1 ∨
          ((o (comp P'.1)).idxOf P'.1 = (o (comp P'.1)).idxOf z₀.1 ∧ z₀.2 < d))) := by
    intro z₀ P' d
    constructor
    · intro h
      rcases lt_or_eq_of_le (show comp P'.1 ≤ comp z₀.1 from
        (Prod.Lex.monotone_fst _ _ h.le)) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, (walksKey_lt_walksKey (x := (P'.1, d)) heq).mp h⟩
    · rintro (hlt | ⟨heq, h⟩)
      · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)
      · exact (walksKey_lt_walksKey (x := (P'.1, d)) heq).mpr h
  have before : ∀ P' : ι × ℕ, P'.2 % 4 = 2 →
      ∀ z ∈ insert (κ X) (chordPoints (S.image (Sym2.map κ))),
        z < κ (P'.1, P'.2 + 1) ↔ z < κ P' := by
    intro P' hP' z hz
    obtain ⟨z₀, h1, h3, rfl⟩ := hA z hz
    rw [cmp z₀ P' (P'.2 + 1), show P' = (P'.1, P'.2) from rfl, cmp z₀ P' P'.2]
    constructor
    · rintro (h | ⟨hc, h | ⟨h, h'⟩⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hc, Or.inl h⟩
      · exact Or.inr ⟨hc, Or.inr ⟨h, by omega⟩⟩
    · rintro (h | ⟨hc, h | ⟨h, h'⟩⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hc, Or.inl h⟩
      · exact Or.inr ⟨hc, Or.inr ⟨h, by omega⟩⟩
  have after : ∀ P' : ι × ℕ, P'.2 % 4 = 2 →
      ∀ z ∈ insert (κ X) (chordPoints (S.image (Sym2.map κ))),
        κ (P'.1, P'.2 - 1) < z ↔ κ P' < z := by
    intro P' hP' z hz
    obtain ⟨z₀, h1, h3, rfl⟩ := hA z hz
    rw [cmp' z₀ P' (P'.2 - 1), show P' = (P'.1, P'.2) from rfl, cmp' z₀ P' P'.2]
    constructor
    · rintro (h | ⟨hc, h | ⟨h, h'⟩⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hc, Or.inl h⟩
      · exact Or.inr ⟨hc, Or.inr ⟨h, by omega⟩⟩
    · rintro (h | ⟨hc, h | ⟨h, h'⟩⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hc, Or.inl h⟩
      · exact Or.inr ⟨hc, Or.inr ⟨h, by omega⟩⟩
  have key := Space.ofLines_fourTerm R walksCirc (isChordSet_image_walksKey ho hS)
    (Finset.mem_image.mpr ⟨s(P, Q), hPQ, rfl⟩ : s(κ P, κ Q) ∈ S.image (Sym2.map κ)) hXS
    (hnew (P.1, P.2 + 1) (Or.inr (by simp only; omega))) rfl (before P hPm)
    (hnew (P.1, P.2 - 1) (Or.inl (by simp only; omega))) rfl (after P hPm)
    (hnew (Q.1, Q.2 + 1) (Or.inr (by simp only; omega))) rfl (before Q hQm)
    (hnew (Q.1, Q.2 - 1) (Or.inl (by simp only; omega))) rfl (after Q hQm)
  have t0 := term (P.1, P.2 - 1) (Or.inl (by simp only; omega))
  have t1 := term (P.1, P.2 + 1) (Or.inr (by simp only; omega))
  have t2 := term (Q.1, Q.2 - 1) (Or.inl (by simp only; omega))
  have t3 := term (Q.1, Q.2 + 1) (Or.inr (by simp only; omega))
  show (ofRaw (insert s(X, (P.1, P.2 - 1)) S)).closuresClass R comp o
      + (ofRaw (insert s(X, (Q.1, Q.2 - 1)) S)).closuresClass R comp o
    = (ofRaw (insert s(X, (P.1, P.2 + 1)) S)).closuresClass R comp o
      + (ofRaw (insert s(X, (Q.1, Q.2 + 1)) S)).closuresClass R comp o
  rw [t0, t1, t2, t3]
  rw [sub_add_eq_add_sub, sub_sub, sub_eq_zero] at key
  exact key.symm

/-- The class of the closure of a diagram some of whose strands are turned upside down, read
strand by strand: when the list of each circle holds once every strand of the circle and no
other, the words of the circles list the letters of their strands, those of a turned strand
from the bottom, under any naming of the letters by natural numbers without repetition. -/
theorem closuresClass_glue_turn {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) (r : ι → Bool)
    (D : Diagram ι) (a : Finset (Sym2 (ι × ℕ)) → ℕ)
    (ha : ∀ x ∈ chordPoints D.chords, ∀ y ∈ chordPoints D.chords,
      a (chordsAt D.chords x) = a (chordsAt D.chords y) →
        chordsAt D.chords x = chordsAt D.chords y) :
    (D.glue (fun s => (s, 0)) r).closuresClass R comp o =
      Space.ofWords R fun i => ((o i).flatMap fun x =>
        if r x then (D.strandLetters x).reverse else D.strandLetters x).map a := by
  have ho' : ∀ s, s ∈ o (comp s) := fun s => (ho s _).mpr rfl
  have hp : Function.Injective (fun s : ι => (s, 0)) := fun a b h => (Prod.mk.inj h).1
  unfold glue
  rw [closuresClass_ofRaw R ho' (isValid_image_gluePt hp _ D), Finset.image_image,
    ← Sym2.map_comp]
  set M := 2 * D.degree with hM
  set φ := walksKey comp o ∘ gluePt (fun s => (s, 0)) r M with hφ
  set l : Fin k → List (ι × ℕ) := fun i => (o i).flatMap fun x =>
    (if r x then List.range (D.count x) else (List.range (D.count x)).reverse).map
      fun h => (x, h) with hl
  have hmem : ∀ i, ∀ z : ι × ℕ, z ∈ l i ↔ z ∈ chordPoints D.chords ∧ comp z.1 = i := by
    intro i z
    rw [hl, List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, hz⟩
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hz
      have hh' : h < D.count x := by
        split_ifs at hh
        · exact List.mem_range.mp hh
        · exact List.mem_range.mp (List.mem_reverse.mp hh)
      exact ⟨(D.mem_points_iff x h).mpr hh', (ho x i).mp hx⟩
    · rintro ⟨hz, hzi⟩
      refine ⟨z.1, (ho z.1 i).mpr hzi, List.mem_map.mpr ⟨z.2, ?_, rfl⟩⟩
      have := (D.mem_points_iff z.1 z.2).mp hz
      split_ifs
      · exact List.mem_range.mpr this
      · exact List.mem_reverse.mpr (List.mem_range.mpr this)
  have hidx : ∀ i, (o i).Pairwise fun x x' => (o i).idxOf x < (o i).idxOf x' := by
    intro i
    rw [List.pairwise_iff_getElem]
    intro p q hp' hq' hpq
    rw [(hnd i).idxOf_getElem p hp', (hnd i).idxOf_getElem q hq']
    exact hpq
  have hlt : ∀ x h, h < D.count x → h < M := fun x h hh =>
    D.snd_lt_two_mul_degree (x := (x, h)) ((D.mem_points_iff x h).mpr hh)
  have hkey : ∀ (x x' : ι) (h h' : ℕ), comp x = comp x' →
      (φ (x, h) < φ (x', h') ↔ (o (comp x)).idxOf x < (o (comp x)).idxOf x' ∨
        ((o (comp x)).idxOf x = (o (comp x)).idxOf x' ∧
          (gluePt (fun s => (s, 0)) r M (x', h')).2 < (gluePt (fun s => (s, 0)) r M (x, h)).2)) :=
    fun x x' h h' hc => walksKey_lt_walksKey (x := gluePt (fun s => (s, 0)) r M (x, h))
      (y := gluePt (fun s => (s, 0)) r M (x', h')) hc
  have hsorted : ∀ i, ((l i).map φ).Pairwise (· < ·) := by
    intro i
    rw [List.pairwise_map, hl]
    simp only
    rw [List.pairwise_flatMap]
    refine ⟨fun x hx => ?_, ((hidx i).imp_of_mem ?_)⟩
    · have hxi : comp x = i := (ho x i).mp hx
      rw [List.pairwise_map]
      by_cases hr : r x
      · rw [if_pos hr]
        refine (List.pairwise_lt_range (n := D.count x)).imp_of_mem ?_
        intro p q hp' hq' hpq
        have hq'' := hlt x q (List.mem_range.mp hq')
        rw [hkey x x p q rfl]
        refine Or.inr ⟨rfl, ?_⟩
        simp only [gluePt, hr, if_true]
        omega
      · rw [if_neg hr, List.pairwise_reverse]
        refine (List.pairwise_lt_range (n := D.count x)).imp ?_
        intro p q hpq
        rw [hkey x x q p rfl]
        refine Or.inr ⟨rfl, ?_⟩
        simp only [gluePt, hr]
        simpa using hpq
    · intro x x' hx hx' hxx' p hp' q hq'
      obtain ⟨h, -, rfl⟩ := List.mem_map.mp hp'
      obtain ⟨h', -, rfl⟩ := List.mem_map.mp hq'
      have hxi : comp x = i := (ho x i).mp hx
      have hxi' : comp x' = i := (ho x' i).mp hx'
      rw [hkey x x' h h' (hxi.trans hxi'.symm), hxi]
      exact Or.inl hxx'
  have hinj : Set.InjOn φ (chordPoints D.chords : Set (ι × ℕ)) := by
    intro x hx y hy h
    exact gluePt_injOn hp r (D.snd_lt_two_mul_degree hx) (D.snd_lt_two_mul_degree hy)
      (walksKey_injective ho' h)
  have hs : ∀ i, (((chordPoints D.chords).image φ).filter fun z => walksCirc z = i).sort (· ≤ ·)
      = (l i).map φ := by
    intro i
    refine sort_eq_of_pairwise_lt (hsorted i) fun z => ?_
    rw [List.mem_map, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨p, hp', rfl⟩
      have := (hmem i p).mp hp'
      exact ⟨⟨p, this.1, rfl⟩, this.2⟩
    · rintro ⟨⟨p, hp', rfl⟩, hzi⟩
      exact ⟨p, (hmem i p).mpr ⟨hp', hzi⟩, rfl⟩
  rw [Space.ofLines_image_of_sort R walksCirc hinj (fun i x hx => ((hmem i x).mp hx).1) hs a ha]
  congr 1
  funext i
  congr 1
  rw [hl]
  simp only
  rw [List.map_flatMap]
  congr 1
  funext x
  rw [List.map_map]
  by_cases hr : r x
  · rw [if_pos hr, if_pos hr]
    unfold strandLetters
    rw [← List.map_reverse, List.reverse_reverse]
    rfl
  · rw [if_neg hr, if_neg hr]
    rfl

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R]

open Classical in
/-- The closure of chord diagrams on strands to `k` circles, as a linear map to the space of
chord diagrams on `k` circles: the strand `s` lies on the circle `comp s`, and the strands of
the circle `i` are joined to one closed curve in the order of the list `o i`, each strand run
through downwards.  When some strand is not in the list of its circle the map is zero. -/
noncomputable def closures (comp : ι → Fin k) (o : Fin k → List ι) :
    ChordAlgebra R ι →ₗ[R] ChordDiagram.Space R k :=
  if ho : ∀ s, s ∈ o (comp s) then
    liftLinear R (fun D => D.closuresClass R comp o)
      fun _ hT => closuresClass_fourTerm R ho hT
  else 0

/-- The closure of the class of a diagram is the class of its closure. -/
theorem closures_of {comp : ι → Fin k} {o : Fin k → List ι} (ho : ∀ s, s ∈ o (comp s))
    (D : Diagram ι) : closures R comp o (of R ι D) = D.closuresClass R comp o := by
  unfold closures
  rw [dif_pos ho, liftLinear_of]

end ChordAlgebra

end StrandChord
