/-
Gluing the strands of chord diagrams end to end.
-/
import Canon.Lemmas.StrandChord.Chords
import Canon.Lemmas.StrandChord.RawFourTerm

/-!
# Gluing strands end to end

Every strand of `ι` becomes a piece of a strand of `κ`: the strand `s` is the piece number
`(p s).2`, counted from the bottom, of the strand `(p s).1`, and it is turned upside down when
`r s` is true.  A diagram on the strands `ι` then gives a diagram on the strands `κ`, taken with
the sign `-1` to the number of its end points on the strands that are turned.  When different
strands become different pieces this respects the four-term relations and gives a linear map
`ChordAlgebra.glue R p r` between the algebras of chord diagrams (defined in
`Canon.Lemmas.StrandChord.GlueLinear`), which keeps the degree but is not multiplicative.
-/

namespace StrandChord

namespace Diagram

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The place on the glued strands of a point of the strands `ι`, when every piece is given
`M` heights: the strand `s` is the piece number `(p s).2` from the bottom of the strand
`(p s).1`, turned upside down when `r s` is true. -/
def gluePt (p : ι → κ × ℕ) (r : ι → Bool) (M : ℕ) (z : ι × ℕ) : κ × ℕ :=
  ((p z.1).1, (p z.1).2 * M + if r z.1 then M - 1 - z.2 else z.2)

/-- The diagram on the strands `κ` obtained from a diagram on the strands `ι` by gluing the
strands end to end. -/
def glue (p : ι → κ × ℕ) (r : ι → Bool) (D : Diagram ι) : Diagram κ :=
  ofRaw (D.chords.image (Sym2.map (gluePt p r (2 * D.degree))))

/-- The sign of a diagram under gluing: `-1` to the number of its end points on the strands
that are turned upside down. -/
def glueSign (r : ι → Bool) (D : Diagram ι) : ℤ :=
  (-1) ^ ((Raw.points D.chords).filter (fun z => r z.1 = true)).card

/-- The diagram of the image of a valid raw chord set under a map of points that is one-to-one
on its end points depends only on the strands to which the end points go and on the order in
which they come on each of these strands. -/
theorem ofRaw_image_eq_of_order {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T)
    {φ ψ : ι × ℕ → κ × ℕ} (hφ : Set.InjOn φ (Raw.points T : Set (ι × ℕ)))
    (h1 : ∀ x ∈ Raw.points T, (ψ x).1 = (φ x).1)
    (h2 : ∀ x ∈ Raw.points T, ∀ y ∈ Raw.points T, (φ x).1 = (φ y).1 → (φ x).2 < (φ y).2 →
      (ψ x).2 < (ψ y).2) :
    ofRaw (T.image (Sym2.map ψ)) = ofRaw (T.image (Sym2.map φ)) := by
  classical
  let χ : κ × ℕ → κ × ℕ := fun w =>
    if h : ∃ x ∈ Raw.points T, φ x = w then ψ h.choose else w
  have hχ : ∀ x ∈ Raw.points T, χ (φ x) = ψ x := by
    intro x hx
    have h : ∃ y ∈ Raw.points T, φ y = φ x := ⟨x, hx, rfl⟩
    simp only [χ, dif_pos h]
    rw [hφ h.choose_spec.1 hx h.choose_spec.2]
  have e : T.image (Sym2.map ψ) = (T.image (Sym2.map φ)).image (Sym2.map χ) := by
    rw [Raw.image_image_map]
    exact Raw.image_map_congr (fun x hx => (hχ x hx).symm)
  rw [e]
  apply ofRaw_image (hT.image hφ)
  · intro w hw
    rw [Raw.points_image] at hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    rw [hχ x hx, h1 x hx]
  · intro w hw w' hw' hs hlt
    rw [Raw.points_image] at hw hw'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw'
    rw [hχ x hx, hχ y hy]
    exact h2 x hx y hy hs hlt

/-- On one strand, a point whose rank in `P` is smaller than the rank of a point of `P` lies below
that point. -/
theorem _root_.StrandChord.Raw.lt_of_rank_lt_rank {P : Finset (ι × ℕ)} {x y : ι × ℕ}
    (hy : y ∈ P) (h1 : x.1 = y.1) (h : (Raw.rank P x).2 < (Raw.rank P y).2) : x.2 < y.2 := by
  by_contra hnot
  rcases (not_lt.mp hnot).lt_or_eq with hlt | heq
  · exact absurd h (Raw.rank_lt_rank hy h1.symm hlt).not_gt
  · have : y = x := Prod.ext h1.symm heq
    subst this
    exact lt_irrefl _ h

omit [DecidableEq ι] [DecidableEq κ] in
/-- The places of two points on the glued strands, when the heights are below `M`: the order of
two points on one glued strand is the order of their pieces, and on one piece the order of the
heights, reversed if the piece is turned. -/
theorem gluePt_lt_iff {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool) {M : ℕ}
    {x y : ι × ℕ} (hx : x.2 < M) (hy : y.2 < M) (hs : (p x.1).1 = (p y.1).1) :
    (gluePt p r M x).2 < (gluePt p r M y).2 ↔
      (p x.1).2 < (p y.1).2 ∨ (x.1 = y.1 ∧ if r x.1 then y.2 < x.2 else x.2 < y.2) := by
  have ha : (if r x.1 then M - 1 - x.2 else x.2) < M := by split_ifs <;> omega
  have hb : (if r y.1 then M - 1 - y.2 else y.2) < M := by split_ifs <;> omega
  unfold gluePt
  simp only
  constructor
  · intro h
    rcases Nat.lt_trichotomy (p x.1).2 (p y.1).2 with hlt | heq | hgt
    · exact Or.inl hlt
    · right
      have hxy : x.1 = y.1 := hp (Prod.ext hs heq)
      refine ⟨hxy, ?_⟩
      rw [heq, ← hxy] at h
      split_ifs at h ⊢ with hr <;> omega
    · exfalso
      have : (p y.1).2 * M + M ≤ (p x.1).2 * M := by
        calc (p y.1).2 * M + M = ((p y.1).2 + 1) * M := by ring
          _ ≤ (p x.1).2 * M := Nat.mul_le_mul_right M hgt
      omega
  · rintro (hlt | ⟨hxy, h⟩)
    · have : (p x.1).2 * M + M ≤ (p y.1).2 * M := by
        calc (p x.1).2 * M + M = ((p x.1).2 + 1) * M := by ring
          _ ≤ (p y.1).2 * M := Nat.mul_le_mul_right M hlt
      omega
    · rw [← hxy]
      split_ifs at h ⊢ with hr <;> omega

omit [DecidableEq ι] [DecidableEq κ] in
/-- The places of the points with heights below `M` on the glued strands are distinct. -/
theorem gluePt_injOn {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool) {M : ℕ}
    {x y : ι × ℕ} (hx : x.2 < M) (hy : y.2 < M) (h : gluePt p r M x = gluePt p r M y) :
    x = y := by
  have hs : (p x.1).1 = (p y.1).1 := by
    have := congrArg Prod.fst h
    exact this
  have h2 : (gluePt p r M x).2 = (gluePt p r M y).2 := congrArg Prod.snd h
  have k1 := (gluePt_lt_iff hp r hx hy hs).not.mp (by omega)
  have k2 := (gluePt_lt_iff hp r hy hx hs.symm).not.mp (by omega)
  rw [not_or] at k1 k2
  have hpe : (p x.1).2 = (p y.1).2 := by omega
  have hxy : x.1 = y.1 := hp (Prod.ext hs hpe)
  have k1' : ¬ (if r x.1 then y.2 < x.2 else x.2 < y.2) := fun h' => k1.2 ⟨hxy, h'⟩
  have k2' : ¬ (if r x.1 then x.2 < y.2 else y.2 < x.2) := by
    intro h'
    rw [hxy] at h'
    exact k2.2 ⟨hxy.symm, h'⟩
  refine Prod.ext hxy ?_
  split_ifs at k1' k2' <;> omega

/-- The gluing of the diagram of a valid raw chord set is the diagram of the image of the set
under any map of points that sends each strand to its glued strand, keeps the order of the pieces
and, on each piece, keeps the order of the heights or reverses it if the piece is turned. -/
theorem glue_ofRaw {U : Finset (Sym2 (ι × ℕ))} (hU : Raw.IsValid U) {p : ι → κ × ℕ}
    (hp : Function.Injective p) (r : ι → Bool) {φ : ι × ℕ → κ × ℕ}
    (h1 : ∀ x ∈ Raw.points U, (φ x).1 = (p x.1).1)
    (h2 : ∀ x ∈ Raw.points U, ∀ y ∈ Raw.points U, (p x.1).1 = (p y.1).1 →
      (p x.1).2 < (p y.1).2 → (φ x).2 < (φ y).2)
    (h3 : ∀ x ∈ Raw.points U, ∀ y ∈ Raw.points U, x.1 = y.1 → x.2 < y.2 →
      if r x.1 then (φ y).2 < (φ x).2 else (φ x).2 < (φ y).2) :
    (ofRaw U).glue p r = ofRaw (U.image (Sym2.map φ)) := by
  set P := Raw.points U with hP
  set M := 2 * (ofRaw U).degree with hM
  have hrk : ∀ x ∈ P, (Raw.rank P x).2 < M := by
    intro x hx
    apply snd_lt_two_mul_degree (ofRaw U)
    rw [points_ofRaw hU]
    exact Finset.mem_image_of_mem _ hx
  unfold glue
  rw [chords_ofRaw_of_isValid hU, Raw.normalize, Raw.image_image_map]
  symm
  refine ofRaw_image_eq_of_order hU ?_ ?_ ?_
  · intro x hx y hy hxy
    exact Raw.rank_injOn P hx hy (gluePt_injOn hp r (hrk x hx) (hrk y hy) hxy)
  · intro x hx
    exact h1 x hx
  · intro x hx y hy hs hlt
    rcases (gluePt_lt_iff hp r (hrk x hx) (hrk y hy) hs).mp hlt with hpl | ⟨hxy, hh⟩
    · exact h2 x hx y hy hs hpl
    · have hxy' : x.1 = y.1 := hxy
      by_cases hr : r x.1 = true
      · have hr' : r (Raw.rank P x).1 = true := hr
        rw [if_pos hr'] at hh
        have hlt' := Raw.lt_of_rank_lt_rank hx hxy'.symm hh
        have := h3 y hy x hx hxy'.symm hlt'
        rwa [← hxy', if_pos hr] at this
      · have hr' : ¬ r (Raw.rank P x).1 = true := hr
        rw [if_neg hr'] at hh
        have hlt' := Raw.lt_of_rank_lt_rank hy hxy' hh
        have := h3 x hx y hy hxy' hlt'
        rwa [if_neg hr] at this

/-- A place on the glued strands of a point of the strands `ι` with height at most `B`, in
coordinates in which every piece is given `2 * B` heights: on a piece that is turned the height
`h` becomes `B - h`. -/
def glueRaw (p : ι → κ × ℕ) (r : ι → Bool) (B : ℕ) (z : ι × ℕ) : κ × ℕ :=
  ((p z.1).1, (p z.1).2 * (2 * B) + if r z.1 then B - z.2 else z.2)

omit [DecidableEq ι] [DecidableEq κ] in
/-- The places `glueRaw` of the points with heights below `B` are distinct. -/
theorem glueRaw_inj {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool) {B : ℕ}
    {x y : ι × ℕ} (hx : x.2 < B) (hy : y.2 < B) (h : glueRaw p r B x = glueRaw p r B y) :
    x = y := by
  have hs : (p x.1).1 = (p y.1).1 := by
    have := congrArg Prod.fst h
    exact this
  have h2 : (p x.1).2 * (2 * B) + (if r x.1 then B - x.2 else x.2) =
      (p y.1).2 * (2 * B) + (if r y.1 then B - y.2 else y.2) := by
    have := congrArg Prod.snd h
    exact this
  have ha : (if r x.1 then B - x.2 else x.2) < 2 * B := by split_ifs <;> omega
  have hb : (if r y.1 then B - y.2 else y.2) < 2 * B := by split_ifs <;> omega
  have hpe : (p x.1).2 = (p y.1).2 := by
    rcases Nat.lt_trichotomy (p x.1).2 (p y.1).2 with hlt | heq | hgt
    · have : (p x.1).2 * (2 * B) + 2 * B ≤ (p y.1).2 * (2 * B) := by
        calc (p x.1).2 * (2 * B) + 2 * B = ((p x.1).2 + 1) * (2 * B) := by ring
          _ ≤ (p y.1).2 * (2 * B) := Nat.mul_le_mul_right _ hlt
      omega
    · exact heq
    · have : (p y.1).2 * (2 * B) + 2 * B ≤ (p x.1).2 * (2 * B) := by
        calc (p y.1).2 * (2 * B) + 2 * B = ((p y.1).2 + 1) * (2 * B) := by ring
          _ ≤ (p x.1).2 * (2 * B) := Nat.mul_le_mul_right _ hgt
      omega
  have hxy : x.1 = y.1 := hp (Prod.ext hs hpe)
  refine Prod.ext hxy ?_
  rw [hpe, ← hxy] at h2
  split_ifs at h2 <;> omega

/-- The gluing of the diagram of a valid raw chord set with heights below `B`, in the
coordinates `glueRaw`. -/
theorem glue_ofRaw_of_lt {U : Finset (Sym2 (ι × ℕ))} (hU : Raw.IsValid U) {p : ι → κ × ℕ}
    (hp : Function.Injective p) (r : ι → Bool) {B : ℕ} (hB : ∀ z ∈ Raw.points U, z.2 < B) :
    (ofRaw U).glue p r = ofRaw (U.image (Sym2.map (glueRaw p r B))) := by
  refine glue_ofRaw hU hp r (fun _ _ => rfl) ?_ ?_
  · intro x hx y hy _ hlt
    have h1 := hB x hx
    have h2 := hB y hy
    show (p x.1).2 * (2 * B) + (if r x.1 then B - x.2 else x.2) <
      (p y.1).2 * (2 * B) + (if r y.1 then B - y.2 else y.2)
    have : (p x.1).2 * (2 * B) + 2 * B ≤ (p y.1).2 * (2 * B) := by
      calc (p x.1).2 * (2 * B) + 2 * B = ((p x.1).2 + 1) * (2 * B) := by ring
        _ ≤ (p y.1).2 * (2 * B) := Nat.mul_le_mul_right _ hlt
    split_ifs <;> omega
  · intro x hx y hy hxy hlt
    have h1 := hB x hx
    have h2 := hB y hy
    show if r x.1 then (p y.1).2 * (2 * B) + (if r y.1 then B - y.2 else y.2) <
        (p x.1).2 * (2 * B) + (if r x.1 then B - x.2 else x.2)
      else (p x.1).2 * (2 * B) + (if r x.1 then B - x.2 else x.2) <
        (p y.1).2 * (2 * B) + (if r y.1 then B - y.2 else y.2)
    rw [← hxy]
    split_ifs <;> omega

/-- The sign under gluing of the diagram of a valid raw chord set: `-1` to the number of its end
points on the strands that are turned. -/
theorem glueSign_ofRaw {U : Finset (Sym2 (ι × ℕ))} (hU : Raw.IsValid U) (r : ι → Bool) :
    glueSign r (ofRaw U) = (-1) ^ ((Raw.points U).filter (fun z => r z.1 = true)).card := by
  unfold glueSign
  rw [points_ofRaw hU, Finset.filter_image]
  congr 1
  exact Finset.card_image_of_injOn ((Raw.rank_injOn _).mono (by
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1))

end Diagram

end StrandChord
