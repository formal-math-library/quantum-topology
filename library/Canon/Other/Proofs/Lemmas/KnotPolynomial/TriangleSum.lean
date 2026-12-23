import Canon.Other.Proofs.Lemmas.KnotPolynomial.SmoothingSum.Moves

/-!
# State sums under a triangle slide

The window of a triangle has twelve slots, numbered from the corners of the triangle. Fix the
other crossings. When the third crossing is smoothed towards the triangle, three of the four
states cancel against each other and the fourth is the same on both sides; otherwise the four
states on the two sides correspond.
-/

namespace Canon

namespace TriangleWindow

open Equiv (swap)

/-- The three sides of the triangle. -/
def side : Equiv.Perm (Fin 3 × Fin 4) :=
  swap (0, 0) (1, 0) * swap (1, 1) (2, 0) * swap (2, 1) (0, 3)

/-- The slide, on the slots of the window. -/
def slide : Equiv.Perm (Fin 3 × Fin 4) :=
  swap (0, 2) (1, 0) * swap (0, 0) (1, 2) * (swap (1, 3) (2, 0) * swap (1, 1) (2, 2)) *
    (swap (2, 3) (0, 3) * swap (2, 1) (0, 1))

/-- The arcs of a state at the three crossings. -/
def pairing (v : Fin 3 → Bool) (x : Fin 3 × Fin 4) : Fin 3 × Fin 4 :=
  (x.1, if v x.1 then ![3, 2, 1, 0] x.2 else ![1, 0, 3, 2] x.2)

/-- Two states, one on each side of the slide, join the outer slots alike. -/
def Corresponds (v v' : Fin 3 → Bool) : Prop :=
  WindowLE side (pairing v) (slide.symm ∘ pairing v' ∘ slide) ∧
    WindowLE side (slide.symm ∘ pairing v' ∘ slide) (pairing v)

theorem side_side : ∀ m, side (side m) = m := by decide

instance (v v' : Fin 3 → Bool) : Decidable (Corresponds v v') :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem corresponds_of_true : ∀ x y, Corresponds ![x, y, true] ![y, x, true] := by decide +kernel

theorem corresponds_self : Corresponds ![false, true, false] ![false, true, false] := by
  decide +kernel

end TriangleWindow

namespace UnorientedDiagram

open Finset TriangleWindow

variable {R : Type*} [CommRing R] {D D' : UnorientedDiagram}
  {c₁ c₂ c₃ : Fin D.numCrossings} {s t u : Fin 4}

/-- The slots of the window of a triangle. -/
def triangleSlot (D : UnorientedDiagram) (c₁ c₂ c₃ : Fin D.numCrossings) (s t u : Fin 4)
    (x : Fin 3 × Fin 4) : Fin D.numCrossings × Fin 4 :=
  (![c₁, c₂, c₃] x.1, ![s, t, u] x.1 + x.2)

theorem IsTriangle.triangleSlot_injective (h : D.IsTriangle c₁ c₂ c₃ s t u) :
    Function.Injective (D.triangleSlot c₁ c₂ c₃ s t u) := by
  obtain ⟨h₁, h₂, h₃, -⟩ := h
  rintro ⟨i, q⟩ ⟨k, r⟩ hir
  simp only [triangleSlot, Prod.mk.injEq] at hir
  obtain ⟨hik, hqr⟩ := hir
  have : i = k := by fin_cases i <;> fin_cases k <;> simp_all
  subst this
  simpa using hqr

theorem IsTriangle.edge_triangleSlot (h : D.IsTriangle c₁ c₂ c₃ s t u) (m : Fin 3 × Fin 4)
    (hm : side m ≠ m) :
    D.edge (D.triangleSlot c₁ c₂ c₃ s t u m) = D.triangleSlot c₁ c₂ c₃ s t u (side m) := by
  obtain ⟨-, -, -, h₁, h₂, h₃, -⟩ := h
  have h₁' : D.edge (c₂, t) = (c₁, s) := by rw [← h₁, D.edge_edge]
  have h₂' : D.edge (c₃, u) = (c₂, t + 1) := by rw [← h₂, D.edge_edge]
  have h₃' : D.edge (c₁, s + 3) = (c₃, u + 1) := by rw [← h₃, D.edge_edge]
  have hcases : m = (0, 0) ∨ m = (1, 0) ∨ m = (1, 1) ∨ m = (2, 0) ∨ m = (2, 1) ∨ m = (0, 3) := by
    revert m; decide
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [triangleSlot, side, Equiv.Perm.mul_apply, Equiv.swap_apply_def, h₁, h₂, h₃, h₁', h₂', h₃']

theorem IsTriangle.triangleSlide_triangleSlot (h : D.IsTriangle c₁ c₂ c₃ s t u)
    (m : Fin 3 × Fin 4) :
    D.triangleSlide c₁ c₂ c₃ s t u (D.triangleSlot c₁ c₂ c₃ s t u m) =
      D.triangleSlot c₁ c₂ c₃ s t u (slide m) := by
  have hε := h.triangleSlot_injective
  set ε := D.triangleSlot c₁ c₂ c₃ s t u with hdef
  have : D.triangleSlide c₁ c₂ c₃ s t u =
      Equiv.swap (ε (0, 2)) (ε (1, 0)) * Equiv.swap (ε (0, 0)) (ε (1, 2)) *
        (Equiv.swap (ε (1, 3)) (ε (2, 0)) * Equiv.swap (ε (1, 1)) (ε (2, 2))) *
        (Equiv.swap (ε (2, 3)) (ε (0, 3)) * Equiv.swap (ε (2, 1)) (ε (0, 1))) := by
    simp [hdef, triangleSlide, triangleSlot]
  simp only [this, slide, Equiv.Perm.mul_apply, hε.swap_apply]

theorem IsTriangle.triangleSlide_of_not_mem (h : D.IsTriangle c₁ c₂ c₃ s t u)
    {x : Fin D.numCrossings × Fin 4} (hx : x ∉ Set.range (D.triangleSlot c₁ c₂ c₃ s t u)) :
    D.triangleSlide c₁ c₂ c₃ s t u x = x := by
  have hne : ∀ k r, k = c₁ ∨ k = c₂ ∨ k = c₃ → x ≠ (k, r) := by
    rintro k r (rfl | rfl | rfl) rfl
    exacts [hx ⟨(0, r - s), by simp [triangleSlot]⟩, hx ⟨(1, r - t), by simp [triangleSlot]⟩,
      hx ⟨(2, r - u), by simp [triangleSlot]⟩]
  simp [triangleSlide, Equiv.Perm.mul_apply, Equiv.swap_apply_def, hne]

theorem mem_range_triangleSlot_iff {x : Fin D.numCrossings × Fin 4} :
    x ∈ Set.range (D.triangleSlot c₁ c₂ c₃ s t u) ↔ x.1 = c₁ ∨ x.1 = c₂ ∨ x.1 = c₃ := by
  constructor
  · rintro ⟨⟨i, r⟩, rfl⟩
    fin_cases i <;> simp [triangleSlot]
  · obtain ⟨k, r⟩ := x
    rintro (rfl | rfl | rfl)
    exacts [⟨(0, r - s), by simp [triangleSlot]⟩, ⟨(1, r - t), by simp [triangleSlot]⟩,
      ⟨(2, r - u), by simp [triangleSlot]⟩]

theorem smoothPartner_triangleSlot {B : Finset (Fin D.numCrossings)} {v : Fin 3 → Bool}
    (hv : ∀ i, v i = true ↔ (![c₁, c₂, c₃] i ∈ B ↔ (![s, t, u] i : ℕ) % 2 = 0))
    (m : Fin 3 × Fin 4) : D.smoothPartner B (D.triangleSlot c₁ c₂ c₃ s t u m) =
      D.triangleSlot c₁ c₂ c₃ s t u (pairing v m) := by
  obtain ⟨i, r⟩ := m
  simp only [triangleSlot, smoothPartner_add, pairing, hv i]

/-- States that correspond in the window and agree outside have as many circles on the two sides
of a triangle slide. -/
theorem IsTriangle.stateCircles_eq (h : D.IsTriangle c₁ c₂ c₃ s t u)
    (e : Fin D.numCrossings ≃ Fin D'.numCrossings) (hfree : D'.numFreeCircles = D.numFreeCircles)
    (he : ∀ x, Prod.map e id (D.triangleSlide c₁ c₂ c₃ s t u (D.edge x)) =
      D'.edge (Prod.map e id (D.triangleSlide c₁ c₂ c₃ s t u x)))
    {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (hout : ∀ k, k ≠ c₁ → k ≠ c₂ → k ≠ c₃ → (e k ∈ B' ↔ k ∈ B)) {v v' : Fin 3 → Bool}
    (hv : ∀ i, v i = true ↔ (![c₁, c₂, c₃] i ∈ B ↔ (![s, t, u] i : ℕ) % 2 = 0))
    (hv' : ∀ i, v' i = true ↔ (e (![c₁, c₂, c₃] i) ∈ B' ↔ (![s, t, u] i : ℕ) % 2 = 0))
    (hcor : Corresponds v v') : D.stateCircles B = D'.stateCircles B' := by
  classical
  let φ := (D.triangleSlide c₁ c₂ c₃ s t u).trans (Equiv.prodCongr e (Equiv.refl (Fin 4)))
  let g := fun x => φ.symm (D'.smoothPartner B' (φ x))
  have hφ : ∀ x, φ x = Prod.map e id (D.triangleSlide c₁ c₂ c₃ s t u x) := fun x => by
    simp [φ, Prod.map]
  have hφε : ∀ m, φ (D.triangleSlot c₁ c₂ c₃ s t u m) =
      Prod.map e id (D.triangleSlot c₁ c₂ c₃ s t u (slide m)) := fun m => by
    rw [hφ, h.triangleSlide_triangleSlot]
  have hfix : ∀ x, x ∉ Set.range (D.triangleSlot c₁ c₂ c₃ s t u) → φ x = Prod.map e id x :=
    fun x hx => by rw [hφ, h.triangleSlide_of_not_mem hx]
  have hg : ∀ m, g (D.triangleSlot c₁ c₂ c₃ s t u m) =
      D.triangleSlot c₁ c₂ c₃ s t u (slide.symm (pairing v' (slide m))) := by
    intro m
    refine φ.symm_apply_eq.2 ?_
    rw [hφε, hφε, slide.apply_symm_apply]
    obtain ⟨i, r⟩ := slide m
    simp only [triangleSlot, Prod.map_apply, id_eq, smoothPartner_add, pairing, hv' i]
  have hsame : ∀ x, x ∉ Set.range (D.triangleSlot c₁ c₂ c₃ s t u) →
      D.smoothPartner B x = g x := by
    intro x hx
    have hx' := mt mem_range_triangleSlot_iff.2 hx
    simp only [not_or] at hx'
    have hy : D.smoothPartner B x ∉ Set.range (D.triangleSlot c₁ c₂ c₃ s t u) :=
      mt mem_range_triangleSlot_iff.1 (by simpa [smoothPartner] using hx')
    refine (φ.symm_apply_eq.2 ?_).symm
    rw [hfix x hx, hfix _ hy]
    simp [smoothPartner, hout x.1 hx'.1 hx'.2.1 hx'.2.2]
  have hg' : g.Injective := fun x y hxy =>
    φ.injective ((D'.smoothPartner_involutive B').injective (φ.symm.injective hxy))
  have hD' : D'.stateCircles B' = numClassesUnder D.edge g + D.numFreeCircles := by
    rw [stateCircles, numClassesUnder_congr φ (f := D.edge) (g := g)
        (fun x => by rw [hφ, hφ]; exact he x)
      (fun x => φ.apply_symm_apply _), hfree]
  rw [hD', stateCircles, numClassesUnder_eq_card_quotient D.edge.injective
    (D.smoothPartner_involutive B).injective,
    numClassesUnder_eq_card_quotient D.edge.injective hg']
  refine congrArg (· + D.numFreeCircles) (card_quotient_eq_of_window h.triangleSlot_injective
    D.edge_edge side_side h.edge_triangleSlot (smoothPartner_triangleSlot hv) hg hsame
    (fun x hx => ?_) hcor.1 hcor.2)
  exact mt mem_range_triangleSlot_iff.1
    (by simpa [smoothPartner] using mt mem_range_triangleSlot_iff.2 hx)

/-- The state with a circle inside a triangle has one circle more than its neighbours at the
first two corners. -/
theorem IsTriangle.stateCircles_add_one (h : D.IsTriangle c₁ c₂ c₃ s t u)
    {B B' : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings} (hc₁ : c₁ ∉ B) (hc₂ : c₂ ∈ B)
    (hc₃ : c₃ ∈ B ↔ (u : ℕ) % 2 = 1) (hc : c = c₁ ∨ c = c₂)
    (hother : ∀ x, x ≠ c → (x ∈ B ↔ x ∈ B')) (hflip : ¬(c ∈ B ↔ c ∈ B')) :
    D.stateCircles B' + 1 = D.stateCircles B := by
  have hedge := h.edge_triangleSlot
  obtain ⟨h₁, h₂, h₃, -, -, -, hs, ht⟩ := h
  have hv : ∀ i, (![true, false, false] : Fin 3 → Bool) i = true ↔
      (![c₁, c₂, c₃] i ∈ B ↔ (![s, t, u] i : ℕ) % 2 = 0) := by
    intro i
    rcases Nat.mod_two_eq_zero_or_one (u : ℕ) with hu | hu <;> fin_cases i <;>
      simp [hc₁, hc₂, hc₃, hs, ht, hu]
  let L := (univ.filter fun m : Fin 3 × Fin 4 => side m ≠ m).image
    (D.triangleSlot c₁ c₂ c₃ s t u)
  refine stateCircles_add_one_eq_of_mapsTo L ?_ ?_ ?_ hother hflip
  · simp only [L, forall_mem_image, mem_filter, mem_univ, true_and]
    intro m hm
    exact mem_image.2 ⟨side m, by simp [side.injective.ne hm], (hedge m hm).symm⟩
  · simp only [L, forall_mem_image, mem_filter, mem_univ, true_and]
    intro m hm
    refine mem_image.2 ⟨pairing ![true, false, false] m, ?_, (smoothPartner_triangleSlot hv m).symm⟩
    simpa using (show side (pairing ![true, false, false] m) ≠ pairing ![true, false, false] m by
      revert m; decide)
  · have hfilter : (univ.filter fun m : Fin 3 × Fin 4 => side m ≠ m) =
        {(0, 0), (0, 3), (1, 0), (1, 1), (2, 0), (2, 1)} := by decide
    have hL : L = {(c₁, s), (c₁, s + 3), (c₂, t), (c₂, t + 1), (c₃, u), (c₃, u + 1)} := by
      simp only [L, hfilter]
      simp [triangleSlot]
    rw [hL]
    rcases hc with rfl | rfl
    · simp [h₁, h₃.symm]; clear * - ; revert s; decide
    · simp [h₁.symm, h₂]; clear * - ; revert t; decide

/-- The slid triangle is a triangle again. -/
theorem IsTriangle.slide (h : D.IsTriangle c₁ c₂ c₃ s t u)
    (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (he : ∀ x, Prod.map e id (D.triangleSlide c₁ c₂ c₃ s t u (D.edge x)) =
      D'.edge (Prod.map e id (D.triangleSlide c₁ c₂ c₃ s t u x))) :
    D'.IsTriangle (e c₁) (e c₂) (e c₃) (s + 2) (t + 2) (u + 2) := by
  have key : ∀ m, TriangleWindow.side m ≠ m →
      D'.edge (Prod.map e id (D.triangleSlot c₁ c₂ c₃ s t u (TriangleWindow.slide m))) =
        Prod.map e id (D.triangleSlot c₁ c₂ c₃ s t u
          (TriangleWindow.slide (TriangleWindow.side m))) := fun m hm => by
    rw [← h.triangleSlide_triangleSlot, ← h.triangleSlide_triangleSlot, ← h.edge_triangleSlot m hm,
      he]
  have k₁ := key (1, 0) (by decide)
  have k₂ := key (2, 0) (by decide)
  have k₃ := key (0, 3) (by decide)
  obtain ⟨h₁, h₂, h₃, -, -, -, hs, ht⟩ := h
  have p : ∀ r : Fin 4, r + 2 + 1 = r + 3 ∧ r + 2 + 3 = r + 1 ∧ ((r + 2 : Fin 4) : ℕ) % 2 = r % 2 :=
    by decide
  refine ⟨e.injective.ne h₁, e.injective.ne h₂, e.injective.ne h₃, ?_, ?_, ?_,
    (p s).2.2.trans hs, (p t).2.2.trans ht⟩
  · simpa [triangleSlot, TriangleWindow.slide, side, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      using k₁
  · simpa [triangleSlot, TriangleWindow.slide, side, Equiv.Perm.mul_apply, Equiv.swap_apply_def, p]
      using k₂
  · simpa [triangleSlot, TriangleWindow.slide, side, Equiv.Perm.mul_apply, Equiv.swap_apply_def, p]
      using k₃

variable {a b d : R}

/-- A triangle slide keeps the state sum. -/
theorem IsReidemeisterThree.smoothingSum_eq (hab : a * b * d + a ^ 2 + b ^ 2 = 0)
    (h : D.IsReidemeisterThree D') : D.smoothingSum a b d = D'.smoothingSum a b d := by
  classical
  obtain ⟨hfree, c₁, c₂, c₃, s, t, u, e, hT, hedge⟩ := h
  obtain ⟨hne, hne₂, hne₃, -, -, -, hs, ht⟩ := id hT
  have hn : D'.numCrossings = D.numCrossings := by simpa using (Fintype.card_congr e).symm
  have hT' := hT.slide e hedge
  have hS : ({e c₁, e c₂} : Finset _)ᶜ = (({c₁, c₂} : Finset _)ᶜ).image e := by
    ext x
    obtain ⟨x, rfl⟩ := e.surjective x
    simp
  rw [smoothingSum_eq_sum_split a b d {c₁, c₂}, smoothingSum_eq_sum_split a b d {e c₁, e c₂}, hS,
    powerset_image, sum_image (image_injective e.injective).injOn,
    show ({e c₁, e c₂} : Finset _) = ({c₁, c₂} : Finset _).image e by simp, powerset_image]
  refine sum_congr rfl fun Z hZ => ?_
  rw [mem_powerset] at hZ
  have hZ₁ : c₁ ∉ Z := fun hh => by simpa using hZ hh
  have hZ₂ : c₂ ∉ Z := fun hh => by simpa using hZ hh
  simp only [card_image_of_injective _ e.injective, hn]
  rw [sum_image (image_injective e.injective).injOn]
  congr 1
  simp only [card_image_of_injective _ e.injective, ← image_union]
  rw [sum_powerset_insert (by simp [hne]), ← insert_empty_eq c₂,
    sum_powerset_insert (notMem_empty c₂), sum_powerset_insert (notMem_empty c₂),
    sum_powerset_insert (by simp [hne]), sum_powerset_insert (notMem_empty c₂),
    sum_powerset_insert (notMem_empty c₂)]
  simp only [powerset_empty, sum_singleton, insert_empty_eq]
  have hne' := hne.symm
  have hu := Nat.mod_two_eq_zero_or_one (u : ℕ)
  -- states that correspond
  have eqv : ∀ X X' : Finset (Fin D.numCrossings), ∀ x y z x' y' z' : Bool,
      X ⊆ {c₁, c₂} → X' ⊆ {c₁, c₂} →
      (x = true ↔ c₁ ∉ X) → (y = true ↔ c₂ ∉ X) → (z = true ↔ (c₃ ∈ Z ↔ (u : ℕ) % 2 = 0)) →
      (x' = true ↔ c₁ ∉ X') → (y' = true ↔ c₂ ∉ X') → (z' = z) →
      Corresponds ![x, y, z] ![x', y', z'] →
      D.stateCircles (X ∪ Z) = D'.stateCircles ((X' ∪ Z).image e) := by
    intro X X' x y z x' y' z' hX hX' hx hy hz hx' hy' hz' hcor
    have h₃ : c₃ ∉ X := fun hh => by simpa [hne₂.symm, hne₃] using hX hh
    have h₃' : c₃ ∉ X' := fun hh => by simpa [hne₂.symm, hne₃] using hX' hh
    refine hT.stateCircles_eq e hfree hedge (fun k k₁ k₂ k₃ => ?_) (fun i => ?_) (fun i => ?_) hcor
    · have : k ∉ X := fun hh => by simpa [k₁, k₂] using hX hh
      have : k ∉ X' := fun hh => by simpa [k₁, k₂] using hX' hh
      simp [*]
    · fin_cases i <;> simp [hx, hy, hz, hs, ht, hZ₁, hZ₂, h₃]
    · fin_cases i <;> simp [hx', hy', hz', hz, hs, ht, hZ₁, hZ₂, h₃', e.injective.eq_iff]
  by_cases hV : c₃ ∈ Z ↔ (u : ℕ) % 2 = 0
  · -- the four states correspond
    have q₀ := eqv ∅ ∅ true true true true true true (by simp) (by simp) (by simp) (by simp)
      (by simp [hV]) (by simp) (by simp) rfl (corresponds_of_true _ _)
    have q₁ := eqv {c₂} {c₁} true false true false true true (by simp) (by simp) (by simp [hne])
      (by simp) (by simp [hV]) (by simp) (by simp [hne']) rfl (corresponds_of_true _ _)
    have q₂ := eqv {c₁} {c₂} false true true true false true (by simp) (by simp) (by simp)
      (by simp [hne']) (by simp [hV]) (by simp [hne]) (by simp) rfl (corresponds_of_true _ _)
    have q₃ := eqv {c₁, c₂} {c₁, c₂} false false true false false true Subset.rfl Subset.rfl
      (by simp) (by simp) (by simp [hV]) (by simp) (by simp) rfl (corresponds_of_true _ _)
    rw [q₀, q₁, q₂, q₃, card_singleton, card_singleton]
    ring
  · -- three states cancel, one stays
    have q := eqv {c₁} {c₁} false true false false true false (by simp) (by simp) (by simp)
      (by simp [hne']) (by simp [hV]) (by simp) (by simp [hne']) rfl corresponds_self
    have hc₃ : ∀ X ⊆ ({c₁, c₂} : Finset _), c₃ ∈ X ∪ Z ↔ (u : ℕ) % 2 = 1 := fun X hX => by
      have : c₃ ∉ X := fun hh => by simpa [hne₂.symm, hne₃] using hX hh
      by_cases hz : c₃ ∈ Z <;> simp [this, hz] at hV ⊢ <;> omega
    have p : ∀ c Y, (c = c₁ ∨ c = c₂) →
        (∀ x, x ≠ c → (x ∈ ({c₂} : Finset _) ↔ x ∈ Y)) →
        ¬(c ∈ ({c₂} : Finset _) ↔ c ∈ Y) →
        D.stateCircles (Y ∪ Z) + 1 = D.stateCircles ({c₂} ∪ Z) ∧
          D'.stateCircles ((Y ∪ Z).image e) + 1 = D'.stateCircles (({c₂} ∪ Z).image e) := by
      intro c Y hc hother hflip
      have hcZ : c ∉ Z := by rcases hc with rfl | rfl <;> assumption
      have hmem : ¬(c ∈ {c₂} ∪ Z ↔ c ∈ Y ∪ Z) := by simpa [hcZ] using hflip
      refine ⟨hT.stateCircles_add_one (by simp [hne, hZ₁]) (by simp) (hc₃ _ (by simp)) hc
        (fun x hx => by rw [mem_union, mem_union, hother x hx]) hmem,
          hT'.stateCircles_add_one (c := e c) ?_ ?_ ?_ ?_
        (fun x hx => ?_) (by simpa [e.injective.eq_iff] using hmem)⟩
      · simp [hne, hZ₁]
      · simp
      · rw [e.injective.mem_finset_image, hc₃ _ (by simp)]
        clear * -; revert u; decide
      · simpa [e.injective.eq_iff] using hc
      · obtain ⟨x, rfl⟩ := e.surjective x
        rw [e.injective.mem_finset_image, e.injective.mem_finset_image, mem_union, mem_union,
          hother x fun hh => hx (by rw [hh])]
    obtain ⟨p₁, p₁'⟩ := p c₂ ∅ (Or.inr rfl) (fun x hx => by simp [hx]) (by simp)
    obtain ⟨p₂, p₂'⟩ := p c₁ {c₁, c₂} (Or.inl rfl) (fun x hx => by simp [hx]) (by simp [hne])
    rw [← p₁, ← p₁', q, show D.stateCircles ({c₁, c₂} ∪ Z) = D.stateCircles (∅ ∪ Z) by omega,
      show D'.stateCircles (({c₁, c₂} ∪ Z).image e) = D'.stateCircles ((∅ ∪ Z).image e) by omega,
      card_empty, card_singleton, card_singleton, card_pair hne, pow_succ, pow_succ]
    linear_combination (d ^ D.stateCircles (∅ ∪ Z) - d ^ D'.stateCircles ((∅ ∪ Z).image e)) * hab

end UnorientedDiagram

end Canon
