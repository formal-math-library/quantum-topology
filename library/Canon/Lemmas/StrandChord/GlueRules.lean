/-
Rules for gluing the strands of chord diagrams end to end.
-/
import Canon.Lemmas.StrandChord.Glue
import Canon.Lemmas.StrandChord.Lifts

/-!
# Rules for gluing strands end to end

Rules for the gluing `StrandChord.Diagram.glue` of the strands of a chord diagram, on the level
of diagrams:

* a factor of a product of diagrams comes out of the gluing when it ends up below, or above, the
  other factor on every glued strand (`Diagram.glue_mul_of_below`, `Diagram.glue_mul_of_above`),
  and the sign of a product is the product of the signs (`Diagram.glueSign_mul`);
* only the order of the pieces on each glued strand matters (`Diagram.glue_congr`);
* gluing twice is gluing once (`Diagram.glue_glue`, `Diagram.glueSign_glue`).
-/

namespace StrandChord

namespace Diagram

variable {ι κ μ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- In the coordinates `glueRaw`, a point of a lower piece of a glued strand lies below a point
of a higher piece. -/
theorem glueRaw_lt_of_piece_lt (p : ι → κ × ℕ) (r : ι → Bool) {B : ℕ} {x y : ι × ℕ}
    (hx : x.2 < B) (hy : y.2 < B) (h : (p x.1).2 < (p y.1).2) :
    (glueRaw p r B x).2 < (glueRaw p r B y).2 := by
  show (p x.1).2 * (2 * B) + (if r x.1 then B - x.2 else x.2) <
    (p y.1).2 * (2 * B) + (if r y.1 then B - y.2 else y.2)
  have : (p x.1).2 * (2 * B) + 2 * B ≤ (p y.1).2 * (2 * B) := by
    calc (p x.1).2 * (2 * B) + 2 * B = ((p x.1).2 + 1) * (2 * B) := by ring
      _ ≤ (p y.1).2 * (2 * B) := Nat.mul_le_mul_right _ h
  split_ifs <;> omega

omit [DecidableEq ι] [DecidableEq κ] in
/-- In the coordinates `glueRaw`, two points of one piece keep their order, or exchange it if
the piece is turned. -/
theorem glueRaw_lt_of_lt (p : ι → κ × ℕ) (r : ι → Bool) {B : ℕ} {x y : ι × ℕ}
    (hy : y.2 < B) (hxy : x.1 = y.1) (h : x.2 < y.2) :
    if r x.1 then (glueRaw p r B y).2 < (glueRaw p r B x).2
    else (glueRaw p r B x).2 < (glueRaw p r B y).2 := by
  show if r x.1 then (p y.1).2 * (2 * B) + (if r y.1 then B - y.2 else y.2) <
      (p x.1).2 * (2 * B) + (if r x.1 then B - x.2 else x.2)
    else (p x.1).2 * (2 * B) + (if r x.1 then B - x.2 else x.2) <
      (p y.1).2 * (2 * B) + (if r y.1 then B - y.2 else y.2)
  rw [← hxy]
  split_ifs <;> omega

/-- A bound for the heights of the end points of a raw chord set. -/
theorem exists_forall_snd_lt (U : Finset (Sym2 (ι × ℕ))) : ∃ B, ∀ z ∈ Raw.points U, z.2 < B :=
  ⟨(Raw.points U).sup Prod.snd + 1, fun _ hz =>
    Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hz)⟩

/-- Gluing and unions of raw chord sets: let `A` and `B` be valid raw chord sets without common
end points.  If every end point of `B` ends up below every end point of `A` that comes to the
same glued strand, the gluing of the diagram of `A ∪ B` is the gluing of the diagram of `A`
stacked on the gluing of the diagram of `B`. -/
theorem glue_ofRaw_union {A B : Finset (Sym2 (ι × ℕ))} (hA : Raw.IsValid A) (hB : Raw.IsValid B)
    (hAB : Disjoint (Raw.points A) (Raw.points B)) {p : ι → κ × ℕ} (hp : Function.Injective p)
    (r : ι → Bool)
    (h : ∀ x ∈ Raw.points A, ∀ y ∈ Raw.points B, (p x.1).1 = (p y.1).1 →
      (p y.1).2 < (p x.1).2 ∨ (x.1 = y.1 ∧ if r x.1 then x.2 < y.2 else y.2 < x.2)) :
    (ofRaw (A ∪ B)).glue p r = (ofRaw A).glue p r * (ofRaw B).glue p r := by
  obtain ⟨H, hH⟩ := exists_forall_snd_lt (A ∪ B)
  have hHA : ∀ z ∈ Raw.points A, z.2 < H := fun z hz =>
    hH z (by rw [Raw.points_union]; exact Finset.mem_union_left _ hz)
  have hHB : ∀ z ∈ Raw.points B, z.2 < H := fun z hz =>
    hH z (by rw [Raw.points_union]; exact Finset.mem_union_right _ hz)
  set g := glueRaw p r H with hg
  have hginj : ∀ {S : Finset (Sym2 (ι × ℕ))}, (∀ z ∈ Raw.points S, z.2 < H) →
      Set.InjOn g (Raw.points S : Set (ι × ℕ)) := fun hS x hx y hy hxy =>
    glueRaw_inj hp r (hS x hx) (hS y hy) hxy
  obtain ⟨N, hN⟩ := exists_forall_snd_lt (B.image (Sym2.map g))
  set sh : κ × ℕ → κ × ℕ := fun w => (w.1, w.2 + N) with hsh
  set φ : ι × ℕ → κ × ℕ := fun z => if z ∈ Raw.points B then g z else sh (g z) with hφ
  have hφB : ∀ z ∈ Raw.points B, φ z = g z := fun z hz => by
    simp only [hφ]
    rw [if_pos hz]
  have hφA : ∀ z ∈ Raw.points A, φ z = sh (g z) := fun z hz => by
    simp only [hφ]
    rw [if_neg (Finset.disjoint_left.mp hAB hz)]
  have hgN : ∀ z ∈ Raw.points B, (g z).2 < N := fun z hz =>
    hN _ (by rw [Raw.points_image]; exact Finset.mem_image_of_mem _ hz)
  have hvalid : Raw.IsValid (A ∪ B) := hA.union hB hAB
  rw [glue_ofRaw hvalid hp r (φ := φ), glue_ofRaw_of_lt hA hp r hHA, glue_ofRaw_of_lt hB hp r hHB,
    ← ofRaw_union_image_add (hA.image (hginj hHA)) (hB.image (hginj hHB)) (fun _ => N) hN,
    Raw.image_image_map, Finset.union_comm, Finset.image_union, Raw.image_map_congr hφB,
    Raw.image_map_congr (fun z hz => by rw [hφA z hz]; rfl : ∀ z ∈ Raw.points A,
      φ z = ((fun z : κ × ℕ => (z.1, z.2 + N)) ∘ g) z)]
  · intro x _
    simp only [hφ]
    split_ifs <;> rfl
  · intro x hx y hy hs hlt
    rw [Raw.points_union, Finset.mem_union] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [hφA x hx, hφA y hy]
      have := glueRaw_lt_of_piece_lt p r (hHA x hx) (hHA y hy) hlt
      exact Nat.add_lt_add_right this N
    · exfalso
      rcases h x hx y hy hs with h' | ⟨h', -⟩
      · omega
      · rw [h'] at hlt
        exact lt_irrefl _ hlt
    · rw [hφB x hx, hφA y hy]
      have := hgN x hx
      show (g x).2 < (g y).2 + N
      omega
    · rw [hφB x hx, hφB y hy]
      exact glueRaw_lt_of_piece_lt p r (hHB x hx) (hHB y hy) hlt
  · intro x hx y hy hxy hlt
    rw [Raw.points_union, Finset.mem_union] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [hφA x hx, hφA y hy]
      have := glueRaw_lt_of_lt p r (hHA y hy) hxy hlt
      split_ifs at this ⊢ with hr
      · exact Nat.add_lt_add_right this N
      · exact Nat.add_lt_add_right this N
    · rw [hφA x hx, hφB y hy]
      have hr : r x.1 = true := by
        rcases h x hx y hy (by rw [hxy]) with h' | ⟨-, h'⟩
        · rw [hxy] at h'
          exact absurd h' (lt_irrefl _)
        · by_contra hr
          rw [if_neg hr] at h'
          omega
      rw [if_pos hr]
      have := hgN y hy
      show (g y).2 < (g x).2 + N
      omega
    · rw [hφB x hx, hφA y hy]
      have hr : ¬ r x.1 = true := by
        rcases h y hy x hx (by rw [hxy]) with h' | ⟨-, h'⟩
        · rw [hxy] at h'
          exact absurd h' (lt_irrefl _)
        · intro hr
          rw [← hxy, if_pos hr] at h'
          omega
      rw [if_neg hr]
      have := hgN x hx
      show (g x).2 < (g y).2 + N
      omega
    · rw [hφB x hx, hφB y hy]
      exact glueRaw_lt_of_lt p r (hHB y hy) hxy hlt

/-- The sign under gluing of the diagram of a union of two valid raw chord sets without common
end point is the product of the signs. -/
theorem glueSign_ofRaw_union {A B : Finset (Sym2 (ι × ℕ))} (hA : Raw.IsValid A)
    (hB : Raw.IsValid B) (hAB : Disjoint (Raw.points A) (Raw.points B)) (r : ι → Bool) :
    glueSign r (ofRaw (A ∪ B)) = glueSign r (ofRaw A) * glueSign r (ofRaw B) := by
  rw [glueSign_ofRaw (hA.union hB hAB), glueSign_ofRaw hA, glueSign_ofRaw hB, Raw.points_union,
    Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hAB),
    pow_add]

/-- The diagram `D` stacked on `E`, as the diagram of a union of raw chord sets. -/
theorem mul_eq_ofRaw_union (D E : Diagram ι) :
    D * E = ofRaw (D.chords.image (Sym2.map (fun x : ι × ℕ => (x.1, x.2 + E.count x.1))) ∪
      E.chords) := by
  rw [Finset.union_comm]
  rfl

/-- The raised chords of the upper factor of a product form a valid raw chord set. -/
theorem isValid_image_add (D : Diagram ι) (c : ι → ℕ) :
    Raw.IsValid (D.chords.image (Sym2.map (fun x : ι × ℕ => (x.1, x.2 + c x.1)))) := by
  refine D.isValid_chords.image (fun x _ y _ hxy => ?_)
  have h1 : x.1 = y.1 := (Prod.mk.inj hxy).1
  have h2 : x.2 + c x.1 = y.2 + c y.1 := (Prod.mk.inj hxy).2
  rw [h1] at h2
  exact Prod.ext h1 (Nat.add_right_cancel h2)

/-- The raised end points of the upper factor of a product are not end points of the lower
factor. -/
theorem disjoint_points_image_add (D E : Diagram ι) :
    Disjoint (Raw.points (D.chords.image (Sym2.map (fun x : ι × ℕ => (x.1, x.2 + E.count x.1)))))
      (Raw.points E.chords) := by
  rw [Raw.points_image, Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
  have := (E.mem_points_iff _ _).mp hz'
  omega

/-- The sign under gluing of a product of diagrams is the product of the signs. -/
theorem glueSign_mul (r : ι → Bool) (D E : Diagram ι) :
    glueSign r (D * E) = glueSign r D * glueSign r E := by
  rw [mul_eq_ofRaw_union, glueSign_ofRaw_union (D.isValid_image_add _) E.isValid_chords
    (disjoint_points_image_add D E), ofRaw_image_add D.isValid_chords, ofRaw_chords, ofRaw_chords]

/-- A lower factor comes out of a gluing as a lower factor: if on every glued strand the pieces
that carry end points of `E` lie below those that carry end points of `D`, a piece that carries
end points of both not being turned, then the gluing of `D` stacked on `E` is the gluing of `D`
stacked on the gluing of `E`. -/
theorem glue_mul_of_below {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool)
    {D E : Diagram ι}
    (h : ∀ a b, D.count a ≠ 0 → E.count b ≠ 0 → (p a).1 = (p b).1 →
      (p b).2 < (p a).2 ∨ (a = b ∧ r a = false)) :
    (D * E).glue p r = D.glue p r * E.glue p r := by
  rw [mul_eq_ofRaw_union, glue_ofRaw_union (D.isValid_image_add _) E.isValid_chords
    (disjoint_points_image_add D E) hp r, ofRaw_image_add D.isValid_chords, ofRaw_chords,
    ofRaw_chords]
  intro x hx y hy hs
  rw [Raw.points_image] at hx
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
  have hDx : D.count x₀.1 ≠ 0 := by
    have := (D.mem_points_iff x₀.1 x₀.2).mp hx₀
    omega
  have hEy := (E.mem_points_iff y.1 y.2).mp hy
  rcases h x₀.1 y.1 hDx (by omega) hs with h' | ⟨h', hr⟩
  · exact Or.inl h'
  · refine Or.inr ⟨h', ?_⟩
    have hr' : ¬ r x₀.1 = true := by rw [hr]; exact Bool.false_ne_true
    show if r x₀.1 = true then x₀.2 + E.count x₀.1 < y.2 else y.2 < x₀.2 + E.count x₀.1
    rw [if_neg hr', h']
    omega

/-- A lower factor comes out of a gluing as an upper factor: if on every glued strand the pieces
that carry end points of `E` lie above those that carry end points of `D`, a piece that carries
end points of both being turned, then the gluing of `D` stacked on `E` is the gluing of `E`
stacked on the gluing of `D`. -/
theorem glue_mul_of_above {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool)
    {D E : Diagram ι}
    (h : ∀ a b, D.count a ≠ 0 → E.count b ≠ 0 → (p a).1 = (p b).1 →
      (p a).2 < (p b).2 ∨ (a = b ∧ r a = true)) :
    (D * E).glue p r = E.glue p r * D.glue p r := by
  rw [mul_eq_ofRaw_union, Finset.union_comm, glue_ofRaw_union E.isValid_chords
    (D.isValid_image_add _) (disjoint_points_image_add D E).symm hp r,
    ofRaw_image_add D.isValid_chords, ofRaw_chords, ofRaw_chords]
  intro y hy x hx hs
  rw [Raw.points_image] at hx
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
  have hDx : D.count x₀.1 ≠ 0 := by
    have := (D.mem_points_iff x₀.1 x₀.2).mp hx₀
    omega
  have hEy := (E.mem_points_iff y.1 y.2).mp hy
  rcases h x₀.1 y.1 hDx (by omega) hs.symm with h' | ⟨h', hr⟩
  · exact Or.inl h'
  · refine Or.inr ⟨h'.symm, ?_⟩
    have hr' : r y.1 = true := by rw [← h']; exact hr
    show if r y.1 = true then y.2 < x₀.2 + E.count x₀.1 else x₀.2 + E.count x₀.1 < y.2
    rw [if_pos hr', h']
    omega

/-- The gluing of a diagram depends only on the glued strands of the strands that carry its end
points, on the order of their pieces on each glued strand and on which of them are turned. -/
theorem glue_congr {p q : ι → κ × ℕ} (hp : Function.Injective p) (hq : Function.Injective q)
    {r r' : ι → Bool} {D : Diagram ι} (h1 : ∀ a, D.count a ≠ 0 → (q a).1 = (p a).1)
    (h2 : ∀ a b, D.count a ≠ 0 → D.count b ≠ 0 → (p a).1 = (p b).1 → (p a).2 < (p b).2 →
      (q a).2 < (q b).2)
    (h3 : ∀ a, D.count a ≠ 0 → r' a = r a) : D.glue q r' = D.glue p r := by
  have hc : ∀ x ∈ Raw.points D.chords, D.count x.1 ≠ 0 := fun x hx => by
    have := (D.mem_points_iff x.1 x.2).mp hx
    omega
  have hM : ∀ x ∈ Raw.points D.chords, x.2 < 2 * D.degree := fun x hx =>
    snd_lt_two_mul_degree D hx
  conv_rhs => rw [← ofRaw_chords D]
  rw [glue_ofRaw D.isValid_chords hp r (φ := gluePt q r' (2 * D.degree))]
  · rfl
  · intro x hx
    exact h1 x.1 (hc x hx)
  · intro x hx y hy hs hlt
    refine (gluePt_lt_iff hq r' (hM x hx) (hM y hy) ?_).mpr
      (Or.inl (h2 x.1 y.1 (hc x hx) (hc y hy) hs hlt))
    rw [h1 x.1 (hc x hx), h1 y.1 (hc y hy), hs]
  · intro x hx y hy hxy hlt
    by_cases hr : r x.1 = true
    · rw [if_pos hr]
      refine (gluePt_lt_iff hq r' (hM y hy) (hM x hx) (by rw [hxy])).mpr (Or.inr ⟨hxy.symm, ?_⟩)
      rw [← hxy, h3 x.1 (hc x hx), if_pos hr]
      exact hlt
    · rw [if_neg hr]
      refine (gluePt_lt_iff hq r' (hM x hx) (hM y hy) (by rw [hxy])).mpr (Or.inr ⟨hxy, ?_⟩)
      rw [h3 x.1 (hc x hx), if_neg hr]
      exact hlt

/-- The chords of a diagram, placed on the glued strands, form a valid raw chord set. -/
theorem isValid_image_gluePt {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool)
    (D : Diagram ι) :
    Raw.IsValid (D.chords.image (Sym2.map (gluePt p r (2 * D.degree)))) :=
  D.isValid_chords.image fun _ hx _ hy hxy =>
    gluePt_injOn hp r (snd_lt_two_mul_degree D hx) (snd_lt_two_mul_degree D hy) hxy

/-- Gluing twice is gluing once: the pieces of the pieces of a strand are its pieces, in the
order of the outer pieces and, on each of these, in the order of the inner pieces, reversed when
the outer piece is turned; a strand is turned when exactly one of the two gluings turns it. -/
theorem glue_glue {p : ι → κ × ℕ} (hp : Function.Injective p) {p' : κ → μ × ℕ}
    (hp' : Function.Injective p') (r : ι → Bool) (r' : κ → Bool) {q : ι → μ × ℕ}
    (hq : Function.Injective q) {t : ι → Bool} (D : Diagram ι)
    (h1 : ∀ a, (q a).1 = (p' (p a).1).1)
    (h2 : ∀ a b, (q a).1 = (q b).1 → (q a).2 < (q b).2 →
      (p' (p a).1).2 < (p' (p b).1).2 ∨
        ((p a).1 = (p b).1 ∧ if r' (p a).1 then (p b).2 < (p a).2 else (p a).2 < (p b).2))
    (ht : ∀ a, t a = xor (r a) (r' (p a).1)) :
    (D.glue p r).glue p' r' = D.glue q t := by
  set M := 2 * D.degree with hM
  have hMlt : ∀ x ∈ Raw.points D.chords, x.2 < M := fun x hx => snd_lt_two_mul_degree D hx
  have hU := isValid_image_gluePt hp r D
  obtain ⟨H, hH⟩ := exists_forall_snd_lt (D.chords.image (Sym2.map (gluePt p r M)))
  have hHlt : ∀ x ∈ Raw.points D.chords, (gluePt p r M x).2 < H := fun x hx =>
    hH _ (by rw [Raw.points_image]; exact Finset.mem_image_of_mem _ hx)
  show (ofRaw (D.chords.image (Sym2.map (gluePt p r M)))).glue p' r' = _
  rw [glue_ofRaw_of_lt hU hp' r' hH, Raw.image_image_map]
  conv_rhs => rw [← ofRaw_chords D]
  rw [glue_ofRaw D.isValid_chords hq t (φ := glueRaw p' r' H ∘ gluePt p r M)]
  · intro x _
    exact (h1 x.1).symm
  · intro x hx y hy hs hlt
    rcases h2 x.1 y.1 hs hlt with h' | ⟨h', h''⟩
    · exact glueRaw_lt_of_piece_lt p' r' (hHlt x hx) (hHlt y hy) h'
    · by_cases hr : r' (p x.1).1 = true
      · rw [if_pos hr] at h''
        have hYX := (gluePt_lt_iff hp r (hMlt y hy) (hMlt x hx) h'.symm).mpr (Or.inl h'')
        have := glueRaw_lt_of_lt p' r' (x := gluePt p r M y) (y := gluePt p r M x) (hHlt x hx)
          h'.symm hYX
        have hr' : r' (gluePt p r M y).1 = true := by rw [← hr]; exact congrArg r' h'.symm
        rwa [if_pos hr'] at this
      · rw [if_neg hr] at h''
        have hXY := (gluePt_lt_iff hp r (hMlt x hx) (hMlt y hy) h').mpr (Or.inl h'')
        have := glueRaw_lt_of_lt p' r' (x := gluePt p r M x) (y := gluePt p r M y) (hHlt y hy)
          h' hXY
        have hr' : ¬ r' (gluePt p r M x).1 = true := hr
        rwa [if_neg hr'] at this
  · intro x hx y hy hxy hlt
    have hk : (gluePt p r M x).1 = (gluePt p r M y).1 := by
      show (p x.1).1 = (p y.1).1
      rw [hxy]
    by_cases hr : r x.1 = true
    · have hYX := (gluePt_lt_iff hp r (hMlt y hy) (hMlt x hx) hk.symm).mpr
        (Or.inr ⟨hxy.symm, by rw [← hxy, if_pos hr]; exact hlt⟩)
      have := glueRaw_lt_of_lt p' r' (x := gluePt p r M y) (y := gluePt p r M x) (hHlt x hx)
        hk.symm hYX
      by_cases hr' : r' (p x.1).1 = true
      · have hr'' : r' (gluePt p r M y).1 = true := by rw [← hk]; exact hr'
        rw [if_pos hr''] at this
        have htx : ¬ t x.1 = true := by rw [ht, hr, hr']; decide
        rw [if_neg htx]
        exact this
      · have hr'' : ¬ r' (gluePt p r M y).1 = true := by rw [← hk]; exact hr'
        rw [if_neg hr''] at this
        have htx : t x.1 = true := by
          rw [ht, hr, Bool.not_eq_true _ |>.mp hr']
          decide
        rw [if_pos htx]
        exact this
    · have hXY := (gluePt_lt_iff hp r (hMlt x hx) (hMlt y hy) hk).mpr
        (Or.inr ⟨hxy, by rw [if_neg hr]; exact hlt⟩)
      have := glueRaw_lt_of_lt p' r' (x := gluePt p r M x) (y := gluePt p r M y) (hHlt y hy)
        hk hXY
      by_cases hr' : r' (p x.1).1 = true
      · have hr'' : r' (gluePt p r M x).1 = true := hr'
        rw [if_pos hr''] at this
        have htx : t x.1 = true := by
          rw [ht, Bool.not_eq_true _ |>.mp hr, hr']
          decide
        rw [if_pos htx]
        exact this
      · have hr'' : ¬ r' (gluePt p r M x).1 = true := hr'
        rw [if_neg hr''] at this
        have htx : ¬ t x.1 = true := by
          rw [ht, Bool.not_eq_true _ |>.mp hr, Bool.not_eq_true _ |>.mp hr']
          decide
        rw [if_neg htx]
        exact this

/-- `-1` to the number of elements of a finite set with a property, as a product. -/
theorem _root_.Finset.neg_one_pow_card_filter {α : Type*} (S : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (-1 : ℤ) ^ (S.filter P).card = ∏ z ∈ S, if P z then -1 else 1 := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-- The signs of two successive gluings multiply to the sign of the composite gluing. -/
theorem glueSign_glue {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool)
    (r' : κ → Bool) {t : ι → Bool} (D : Diagram ι) (ht : ∀ a, t a = xor (r a) (r' (p a).1)) :
    glueSign r' (D.glue p r) * glueSign r D = glueSign t D := by
  have hU := isValid_image_gluePt hp r D
  have e1 : glueSign r' (D.glue p r) =
      (-1) ^ ((Raw.points D.chords).filter (fun z => r' (p z.1).1 = true)).card := by
    show glueSign r' (ofRaw (D.chords.image (Sym2.map (gluePt p r (2 * D.degree))))) = _
    rw [glueSign_ofRaw hU, Raw.points_image, Finset.filter_image]
    congr 1
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    exact gluePt_injOn hp r
      (snd_lt_two_mul_degree D (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1)
      (snd_lt_two_mul_degree D (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1) hxy
  rw [e1]
  unfold glueSign
  rw [Finset.neg_one_pow_card_filter, Finset.neg_one_pow_card_filter,
    Finset.neg_one_pow_card_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun z _ => ?_
  rw [ht]
  cases r z.1 <;> cases r' (p z.1).1 <;> simp

end Diagram

end StrandChord
