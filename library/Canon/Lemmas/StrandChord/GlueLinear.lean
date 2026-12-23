/-
Gluing the strands of chord diagrams end to end respects the four-term relations.
-/
import Canon.StrandChord.Completion
import Canon.Lemmas.StrandChord.Glue

/-!
# Gluing strands end to end, as a linear map

Gluing the strands of a diagram end to end (`Diagram.glue`), with the sign `Diagram.glueSign`,
sends the four diagrams of a four-term relation to the four diagrams of a four-term relation:
on a strand that is turned upside down the places just below and just above an end of the fixed
chord are exchanged, and the sign changes with the moving end point.  So gluing is a linear map
of the algebras of chord diagrams; it keeps the degree and extends to the completed algebras.

## Main definitions and results

* `ChordAlgebra.glue_isFourTermQuad`: gluing respects the four-term relations.
* `ChordAlgebra.glue`: gluing as a linear map of the algebras of chord diagrams, with
  `ChordAlgebra.glue_of` and `ChordAlgebra.glue_mem_degreePart`.
* `CompletedChordAlgebra.glue`: gluing on the completed algebras, with
  `CompletedChordAlgebra.component_glue`.
-/

namespace StrandChord

namespace Diagram

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Gluing keeps the number of chords. -/
theorem degree_glue {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool)
    (D : Diagram ι) : (D.glue p r).degree = D.degree := by
  have h : Set.InjOn (gluePt p r (2 * D.degree)) (Raw.points D.chords : Set (ι × ℕ)) :=
    fun _ hx _ hy hxy =>
      gluePt_injOn hp r (D.snd_lt_two_mul_degree hx) (D.snd_lt_two_mul_degree hy) hxy
  unfold glue
  rw [degree_ofRaw (D.isValid_chords.image h)]
  exact Finset.card_image_of_injOn (Raw.map_injOn h)

omit [DecidableEq ι] [DecidableEq κ] in
/-- The map `Diagram.glueRaw p r (4 * m)` keeps the class modulo `4` of a height that is `0` or
`2` modulo `4`. -/
theorem glueRaw_snd_mod (p : ι → κ × ℕ) (r : ι → Bool) (m : ℕ) {z : ι × ℕ}
    (hz : z.2 ≤ 4 * m) (h : z.2 % 4 = 0 ∨ z.2 % 4 = 2) :
    (glueRaw p r (4 * m) z).2 % 4 = z.2 % 4 := by
  have e : (p z.1).2 * (2 * (4 * m)) = 4 * ((p z.1).2 * (2 * m)) := by ring
  show ((p z.1).2 * (2 * (4 * m)) + if r z.1 = true then 4 * m - z.2 else z.2) % 4 = z.2 % 4
  rw [e]
  split_ifs <;> omega

omit [DecidableEq ι] [DecidableEq κ] in
/-- The image under `Diagram.glueRaw` of the place just below a point: it is the place just
above the image of the point when the strand is turned, just below it otherwise. -/
theorem glueRaw_pred (p : ι → κ × ℕ) (r : ι → Bool) {B : ℕ} {z : ι × ℕ} (h1 : 1 ≤ z.2)
    (h2 : z.2 ≤ B) :
    glueRaw p r B (z.1, z.2 - 1) =
      if r z.1 = true then ((glueRaw p r B z).1, (glueRaw p r B z).2 + 1)
      else ((glueRaw p r B z).1, (glueRaw p r B z).2 - 1) := by
  unfold glueRaw
  by_cases hr : r z.1 = true
  · simp only [if_pos hr]
    exact Prod.ext rfl (by simp only; omega)
  · simp only [if_neg hr]
    exact Prod.ext rfl (by simp only; omega)

omit [DecidableEq ι] [DecidableEq κ] in
/-- The image under `Diagram.glueRaw` of the place just above a point: it is the place just
below the image of the point when the strand is turned, just above it otherwise. -/
theorem glueRaw_succ (p : ι → κ × ℕ) (r : ι → Bool) {B : ℕ} {z : ι × ℕ} (h2 : z.2 + 1 ≤ B) :
    glueRaw p r B (z.1, z.2 + 1) =
      if r z.1 = true then ((glueRaw p r B z).1, (glueRaw p r B z).2 - 1)
      else ((glueRaw p r B z).1, (glueRaw p r B z).2 + 1) := by
  unfold glueRaw
  by_cases hr : r z.1 = true
  · simp only [if_pos hr]
    exact Prod.ext rfl (by simp only; omega)
  · simp only [if_neg hr]
    exact Prod.ext rfl (by simp only; omega)

/-- The sign under gluing of the diagram of a raw chord set with one more chord between two new
points: each of the two new end points contributes `-1` if its strand is turned. -/
theorem glueSign_ofRaw_insert (r : ι → Bool) {S : Finset (Sym2 (ι × ℕ))} {X Y : ι × ℕ}
    (hv : Raw.IsValid (insert s(X, Y) S)) (hX : X ∉ Raw.points S) (hY : Y ∉ Raw.points S)
    (hXY : X ≠ Y) :
    (ofRaw (insert s(X, Y) S)).glueSign r =
      (if r X.1 = true then -1 else 1) * (if r Y.1 = true then -1 else 1) *
        (-1) ^ ((Raw.points S).filter (fun z => r z.1 = true)).card := by
  have hXYs : (s(X, Y) : Sym2 (ι × ℕ)).toFinset = {X, Y} := by
    ext z
    simp
  have hdisj : Disjoint (({X, Y} : Finset (ι × ℕ)).filter (fun z => r z.1 = true))
      ((Raw.points S).filter (fun z => r z.1 = true)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have h1 := (Finset.mem_filter.mp hz).1
    have h2 := (Finset.mem_filter.mp hz').1
    rw [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl
    · exact hX h2
    · exact hY h2
  rw [glueSign_ofRaw hv r, Raw.points_insert, hXYs, Finset.filter_union,
    Finset.card_union_of_disjoint hdisj, pow_add]
  congr 1
  by_cases hrX : r X.1 = true <;> by_cases hrY : r Y.1 = true <;>
    simp [Finset.filter_insert, Finset.filter_singleton, hrX, hrY, hXY]

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
  {p : ι → κ × ℕ}

/-- **Gluing respects the four-term relations.**  For the four diagrams of a four-term relation
the classes of the glued diagrams, taken with their signs, satisfy the four-term relation again:
on a strand that is turned, the places just below and just above an end of the fixed chord are
exchanged, and the sign changes with the moving end point. -/
theorem glue_isFourTermQuad (hp : Function.Injective p) (r : ι → Bool)
    {T : Fin 4 → Diagram ι} (hT : IsFourTermQuad T) :
    (T 0).glueSign r • of R κ ((T 0).glue p r) + (T 2).glueSign r • of R κ ((T 2).glue p r) =
      (T 1).glueSign r • of R κ ((T 1).glue p r) +
        (T 3).glueSign r • of R κ ((T 3).glue p r) := by
  obtain ⟨S, P, Q, X, hS, hmod, hPQ, hX, rfl⟩ := hT
  have hP : P ∈ Raw.points S := Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_left P Q⟩
  have hQ : Q ∈ Raw.points S := Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_right P Q⟩
  have hPm := hmod P hP
  have hQm := hmod Q hQ
  have hle : ∀ z ∈ Raw.points S, z.2 ≤ (Raw.points S).sup Prod.snd := fun z hz => snd_le_sup hz
  have hPle := hle P hP
  have hQle := hle Q hQ
  set m := (Raw.points S).sup Prod.snd + X.2 + 2 with hm
  set φ := glueRaw p r (4 * m) with hφ
  have hlt : ∀ z ∈ Raw.points S, z.2 < 4 * m := fun z hz => by
    have := hle z hz
    omega
  set S' := S.image (Sym2.map φ) with hS'
  have hS'v : Raw.IsValid S' :=
    hS.image fun x hx y hy hxy => glueRaw_inj hp r (hlt x hx) (hlt y hy) hxy
  have hmod' : ∀ z ∈ Raw.points S', z.2 % 4 = 2 := by
    intro z hz
    rw [hS', Raw.points_image] at hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    have h1 := hle y hy
    have h2 := hmod y hy
    rw [hφ, glueRaw_snd_mod p r m (by omega) (Or.inr h2)]
    exact h2
  have hPQ' : s(φ P, φ Q) ∈ S' := Finset.mem_image.mpr ⟨s(P, Q), hPQ, rfl⟩
  have hX' : (φ X).2 % 4 = 0 := by
    rw [hφ, glueRaw_snd_mod p r m (by omega) (Or.inl hX)]
    exact hX
  have hU := of_isFourTermQuad R (T := rawFourTerm S' (φ P) (φ Q) (φ X))
    ⟨S', φ P, φ Q, φ X, hS'v, hmod', hPQ', hX', rfl⟩
  set σ : ℤ := (-1) ^ ((Raw.points S).filter (fun z => r z.1 = true)).card with hσ
  have key : ∀ Y : ι × ℕ, (Y.2 % 4 = 1 ∨ Y.2 % 4 = 3) →
      Y.2 ≤ (Raw.points S).sup Prod.snd + 1 →
      (ofRaw (insert s(X, Y) S)).glueSign r •
          of R κ ((ofRaw (insert s(X, Y) S)).glue p r) =
        ((if r X.1 = true then -1 else 1) * (if r Y.1 = true then -1 else 1) * σ) •
          of R κ (ofRaw (insert s(φ X, φ Y) S')) := by
    intro Y hY hYle
    have hv := isValid_insert_of_mod hS hmod hX hY
    have hXn : X ∉ Raw.points S := fun h => by
      have := hmod X h
      omega
    have hYn : Y ∉ Raw.points S := fun h => by
      have := hmod Y h
      omega
    have hXY : X ≠ Y := by
      rintro rfl
      omega
    have hB : ∀ z ∈ Raw.points (insert s(X, Y) S), z.2 < 4 * m := by
      intro z hz
      rw [Raw.points_insert, Finset.mem_union, Sym2.mem_toFinset, Sym2.mem_iff] at hz
      rcases hz with (rfl | rfl) | hz
      · omega
      · omega
      · exact hlt z hz
    rw [glueSign_ofRaw_insert r hv hXn hYn hXY, glue_ofRaw_of_lt hv hp r hB,
      Finset.image_insert, Sym2.map_mk]
  have e0 := key (P.1, P.2 - 1) (by simp only; omega) (by simp only; omega)
  have e1 := key (P.1, P.2 + 1) (by simp only; omega) (by simp only; omega)
  have e2 := key (Q.1, Q.2 - 1) (by simp only; omega) (by simp only; omega)
  have e3 := key (Q.1, Q.2 + 1) (by simp only; omega) (by simp only; omega)
  rw [hφ, glueRaw_pred p r (by omega) (by omega), ← hφ] at e0 e2
  rw [hφ, glueRaw_succ p r (by omega), ← hφ] at e1 e3
  have t0 : rawFourTerm S P Q X 0 = ofRaw (insert s(X, (P.1, P.2 - 1)) S) := rfl
  have t1 : rawFourTerm S P Q X 1 = ofRaw (insert s(X, (P.1, P.2 + 1)) S) := rfl
  have t2 : rawFourTerm S P Q X 2 = ofRaw (insert s(X, (Q.1, Q.2 - 1)) S) := rfl
  have t3 : rawFourTerm S P Q X 3 = ofRaw (insert s(X, (Q.1, Q.2 + 1)) S) := rfl
  have u0 : rawFourTerm S' (φ P) (φ Q) (φ X) 0 =
      ofRaw (insert s(φ X, ((φ P).1, (φ P).2 - 1)) S') := rfl
  have u1 : rawFourTerm S' (φ P) (φ Q) (φ X) 1 =
      ofRaw (insert s(φ X, ((φ P).1, (φ P).2 + 1)) S') := rfl
  have u2 : rawFourTerm S' (φ P) (φ Q) (φ X) 2 =
      ofRaw (insert s(φ X, ((φ Q).1, (φ Q).2 - 1)) S') := rfl
  have u3 : rawFourTerm S' (φ P) (φ Q) (φ X) 3 =
      ofRaw (insert s(φ X, ((φ Q).1, (φ Q).2 + 1)) S') := rfl
  rw [u0, u1, u2, u3] at hU
  rw [t0, t1, t2, t3, e0, e1, e2, e3]
  set c : ℤ := (if r X.1 = true then -1 else 1) * σ with hc
  have hneg : ∀ v : ChordAlgebra R κ,
      ((if r X.1 = true then -1 else 1) * (-1) * σ : ℤ) • v = -(c • v) := fun v => by
    rw [← neg_smul]
    congr 1
    ring
  have hpos : ∀ v : ChordAlgebra R κ,
      ((if r X.1 = true then -1 else 1) * 1 * σ : ℤ) • v = c • v := fun v => by
    rw [mul_one]
  have hU' := congrArg (fun v => c • v) hU
  simp only [smul_add] at hU'
  rw [← sub_eq_zero] at hU'
  by_cases hrP : r P.1 = true <;> by_cases hrQ : r Q.1 = true
  · simp only [if_pos hrP, if_pos hrQ, hneg]
    rw [← sub_eq_zero, ← hU']
    abel
  · simp only [if_pos hrP, if_neg hrQ, hneg, hpos]
    rw [← sub_eq_zero, ← hU']
    abel
  · simp only [if_neg hrP, if_pos hrQ, hneg, hpos]
    rw [← sub_eq_zero, ← hU']
    abel
  · simp only [if_neg hrP, if_neg hrQ, hpos]
    rw [← sub_eq_zero, ← hU']

open Classical in
/-- Gluing the strands end to end, as a linear map of the algebras of chord diagrams: the strand
`s` of `ι` becomes the piece number `(p s).2`, counted from the bottom, of the strand `(p s).1`
of `κ`, turned upside down when `r s` is true, and the class of a diagram goes to the class of
the glued diagram times `-1` to the number of its end points on turned strands.  It is not
multiplicative.  Different strands must become different pieces: if `p` is not one-to-one the
map is `0`. -/
noncomputable def glue (p : ι → κ × ℕ) (r : ι → Bool) :
    ChordAlgebra R ι →ₗ[R] ChordAlgebra R κ :=
  if hp : Function.Injective p then
    liftLinear R (fun D => D.glueSign r • of R κ (D.glue p r))
      fun _ hT => glue_isFourTermQuad R hp r hT
  else 0

/-- Gluing the class of a diagram gives the class of the glued diagram, with its sign. -/
theorem glue_of (hp : Function.Injective p) (r : ι → Bool) (D : Diagram ι) :
    glue R p r (of R ι D) = D.glueSign r • of R κ (D.glue p r) := by
  rw [glue, dif_pos hp, liftLinear_of]

/-- Gluing keeps the degree. -/
theorem glue_mem_degreePart (p : ι → κ × ℕ) (r : ι → Bool) (d : ℕ) (x : ChordAlgebra R ι)
    (hx : x ∈ degreePart R ι d) : glue R p r x ∈ degreePart R κ d := by
  by_cases hp : Function.Injective p
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨D, hD, rfl⟩
      rw [glue_of R hp]
      have h : of R κ (D.glue p r) ∈ degreePart R κ d :=
        Submodule.subset_span ⟨D.glue p r, (degree_glue hp r D).trans hD, rfl⟩
      exact zsmul_mem h _
    · rw [map_zero]
      exact zero_mem _
    · intro a b _ _ ha hb
      rw [map_add]
      exact add_mem ha hb
    · intro c a _ ha
      rw [map_smul]
      exact Submodule.smul_mem _ c ha
  · rw [glue, dif_neg hp]
    exact zero_mem _

end ChordAlgebra

namespace CompletedChordAlgebra

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Gluing the strands end to end, on the completed algebras of chord diagrams: the linear map
`ChordAlgebra.glue R p r` acts on each term of a formal sum. -/
noncomputable def glue (p : ι → κ × ℕ) (r : ι → Bool) :
    CompletedChordAlgebra R ι →ₗ[R] CompletedChordAlgebra R κ :=
  GradedCompletion.mapL (ChordAlgebra.glue R p r) (ChordAlgebra.glue_mem_degreePart R p r)

/-- The term of degree `d` of a glued formal sum is the glued term of degree `d`. -/
theorem component_glue (p : ι → κ × ℕ) (r : ι → Bool) (d : ℕ) (x : CompletedChordAlgebra R ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R κ) d (glue R p r x) =
      ChordAlgebra.glue R p r
        (GradedCompletion.component (ChordAlgebra.degreePart R ι) d x) :=
  GradedCompletion.component_mapL _ _ d x

end CompletedChordAlgebra

end StrandChord
