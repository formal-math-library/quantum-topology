import Canon.Other.Proofs.Lemmas.LinkHomology.LocalTangle

/-!
# The local picture of a triangle of a third Reidemeister move

The twelve slots at the corners of the triangle, rotated so that the sides start at fixed slots:
the sides join `(0, 1)` to `(1, 1)`, `(1, 2)` to `(2, 0)` and `(2, 1)` to `(0, 0)`. For the
resolutions used in the proof of invariance we record how the ends that lead out are connected.
-/

namespace Canon.LinkHomology

/-- `m` is reached from `l` by `f` and `g`, as membership in the computed closure. -/
structure InClosure {α : Type*} [Fintype α] [DecidableEq α] (f g : α → α) (l m : α) : Prop where
  mem : m ∈ closureUnder f g l

variable {α : Type*} [Fintype α] [DecidableEq α] {f g : α → α} {l m : α}

instance : Decidable (InClosure f g l m) :=
  decidable_of_iff (m ∈ closureUnder f g l) ⟨InClosure.mk, InClosure.mem⟩

theorem inClosure_iff (hf : f.Injective) (hg : g.Injective) :
    InClosure f g l m ↔ generatedSetoid f g l m :=
  (Iff.intro InClosure.mem InClosure.mk).trans (mem_closureUnder_iff hf hg)

namespace Triangle

open Equiv (swap)

/-- The sides of the triangle; the six ends that lead out are fixed. -/
def side : Equiv.Perm (Fin 3 × Fin 4) :=
  swap (0, 1) (1, 1) * (swap (1, 2) (2, 0) * swap (2, 1) (0, 0))

/-- How the ends move in the slide. -/
def slide : Equiv.Perm (Fin 3 × Fin 4) :=
  swap (0, 3) (1, 1) * swap (0, 1) (1, 3) * (swap (1, 0) (2, 0) * swap (1, 2) (2, 2)) *
    (swap (2, 3) (0, 0) * swap (2, 1) (0, 2))

/-- The arcs of a resolution of the three crossings; `true` is the `1`-smoothing. -/
def pairing (ε : Fin 3 → Bool) (l : Fin 3 × Fin 4) : Fin 3 × Fin 4 :=
  (l.1, if ε l.1 then ![3, 2, 1, 0] l.2 else ![1, 0, 3, 2] l.2)

/-- The arcs of a resolution of the slid triangle, carried back along the slide; the first two
crossings have exchanged their places. -/
def slidPairing (ε : Fin 3 → Bool) (l : Fin 3 × Fin 4) : Fin 3 × Fin 4 :=
  slide (pairing (ε ∘ Equiv.swap 0 1) (slide l))

/-- Sends the six inner ends to representatives and fixes the others. -/
def collapse (p₀₁ p₀₀ p₁₂ : Fin 3 × Fin 4) (l : Fin 3 × Fin 4) : Fin 3 × Fin 4 :=
  if l = (0, 1) ∨ l = (1, 1) then p₀₁
  else if l = (0, 0) ∨ l = (2, 1) then p₀₀
  else if l = (1, 2) ∨ l = (2, 0) then p₁₂
  else l

/-- `m` lies on the circle of `l` in the local picture with the arcs `g`. -/
abbrev OnCircle (g : Fin 3 × Fin 4 → Fin 3 × Fin 4) (l m : Fin 3 × Fin 4) : Prop :=
  InClosure side g l m

theorem onCircle_iff {g : Fin 3 × Fin 4 → Fin 3 × Fin 4} (hg : Function.Involutive g)
    (l m : Fin 3 × Fin 4) : OnCircle g l m ↔ generatedSetoid side g l m :=
  inClosure_iff side.injective hg.injective

/-- `ψ` and `χ` are inverse correspondences of the local circles of two resolutions that fix the
ends leading out. -/
def Match (g₁ g₂ ψ χ : Fin 3 × Fin 4 → Fin 3 × Fin 4) : Prop :=
  (∀ l, side l = l → ψ l = l ∧ χ l = l) ∧
    ∀ l, OnCircle g₂ (ψ l) (ψ (side l)) ∧ OnCircle g₂ (ψ l) (ψ (g₁ l)) ∧
      OnCircle g₁ (χ l) (χ (side l)) ∧ OnCircle g₁ (χ l) (χ (g₂ l)) ∧
      OnCircle g₁ (χ (ψ l)) l

instance (g₁ g₂ ψ χ : Fin 3 × Fin 4 → Fin 3 × Fin 4) : Decidable (Match g₁ g₂ ψ χ) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem pairing_involutive (ε : Fin 3 → Bool) : Function.Involutive (pairing ε) := by
  rintro ⟨k, r⟩
  cases hε : ε k <;> simp only [pairing, hε, if_true, if_false, Prod.mk.injEq, true_and,
    Bool.false_eq_true] <;> revert r <;> decide

theorem slide_slide : ∀ l, slide (slide l) = l := by decide

theorem slidPairing_involutive (ε : Fin 3 → Bool) : Function.Involutive (slidPairing ε) :=
  fun l => by simp [slidPairing, slide_slide, pairing_involutive _ _]

theorem side_side : ∀ l, side l ≠ l → side (side l) ≠ side l := by decide

/-- The bits of a resolution. -/
def bits (a b c : Bool) : Fin 3 → Bool := ![a, b, c]

/-- The map used for the resolution `100` of the triangle and `010` of the slid one. -/
def bigon : Fin 3 × Fin 4 → Fin 3 × Fin 4 := collapse (0, 2) (0, 3) (0, 3)

/-- The map used where the last crossing has the `1`-smoothing. -/
def isotopy (l : Fin 3 × Fin 4) : Fin 3 × Fin 4 :=
  if l = (1, 2) ∨ l = (2, 0) then (2, 3) else if l = (0, 0) ∨ l = (2, 1) then (2, 2) else l

theorem match_bigon : Match (pairing (bits true false false))
    (slidPairing (bits false true false)) bigon (collapse (2, 2) (0, 3) (0, 3)) := by
  decide +kernel

theorem match_isotopy₀₀ : Match (pairing (bits false false true))
    (slidPairing (bits false false true)) isotopy (collapse (2, 2) (2, 2) (0, 2)) := by
  decide +kernel

theorem match_isotopy₁₀ : Match (pairing (bits true false true))
    (slidPairing (bits true false true)) isotopy (collapse (0, 2) (0, 2) (0, 2)) := by
  decide +kernel

theorem match_isotopy₀₁ : Match (pairing (bits false true true))
    (slidPairing (bits false true true)) isotopy (collapse (2, 2) (1, 3) (0, 2)) := by
  decide +kernel

theorem match_isotopy₁₁ : Match (pairing (bits true true true))
    (slidPairing (bits true true true)) isotopy (collapse (0, 2) (1, 3) (0, 2)) := by
  decide +kernel

/-- The map used for the edges from `100` to `101` of the triangle and from `010` to `110` of
the slid one. -/
def crossing : Fin 3 × Fin 4 → Fin 3 × Fin 4 := collapse (0, 2) (0, 3) (1, 3)

theorem match_crossing : Match (pairing (bits true false true))
    (slidPairing (bits true true false)) crossing (collapse (1, 3) (1, 3) (1, 3)) := by
  decide +kernel

theorem match_crossing₀ : Match (pairing (bits true false false))
    (slidPairing (bits false true false)) crossing (collapse (2, 2) (0, 3) (0, 3)) := by
  decide +kernel

/-- The resolution `110` of the triangle connects the ends as `011` of the slid one does. -/
theorem match_bigon₁ : Match (pairing (bits true true false))
    (slidPairing (bits false true true)) bigon (collapse (2, 2) (1, 3) (0, 2)) := by
  decide +kernel

theorem bigon_mem : ∀ l,
    OnCircle (slidPairing (bits false true false)) (crossing l) (bigon l) := by
  decide +kernel

theorem isotopy_mem : ∀ l,
    OnCircle (slidPairing (bits true false true)) (crossing l) (isotopy l) := by
  decide +kernel

/-- A point that goes to the circle of a given end in every resolution with the last crossing
`1`-smoothed. -/
def cover (l : Fin 3 × Fin 4) : Fin 3 × Fin 4 :=
  if l = (1, 2) ∨ l = (2, 0) then (0, 2) else if l = (0, 0) ∨ l = (2, 1) then (1, 0) else l

theorem isotopy_cover : ∀ a b l,
    OnCircle (slidPairing (bits a b true)) l (isotopy (cover l)) := by
  decide +kernel

theorem bigon_cover : ∀ c l, OnCircle (slidPairing (bits false true c)) l
    (bigon (collapse (2, 2) (1, 3) (0, 3) l)) := by
  decide +kernel

theorem crossing_cover : ∀ a l, OnCircle (slidPairing (bits a true false)) l
    (crossing (collapse (2, 3) (1, 3) (1, 3) l)) := by
  decide +kernel

theorem fixes_outer : ∀ l, side l = l → bigon l = l ∧ isotopy l = l ∧ crossing l = l := by
  decide

theorem crossing_outer : ∀ l, side (crossing l) = crossing l := by
  decide

theorem isotopy_slots : ∀ a b, ∀ r : Fin 4,
    OnCircle (slidPairing (bits a b true)) (slide (1, r + 2)) (isotopy (0, r)) ∧
      OnCircle (slidPairing (bits a b true)) (slide (0, r + 2)) (isotopy (1, r)) := by
  decide +kernel

theorem crossing_slots : ∀ a, ∀ r : Fin 4,
    OnCircle (slidPairing (bits a true false)) (slide (1, r)) (crossing (2, r)) := by
  decide +kernel

theorem bigon_slots : ∀ c, ∀ r : Fin 4,
    OnCircle (slidPairing (bits false true c)) (slide (2, r)) (bigon (1, r)) := by
  decide +kernel

theorem inner_slots : ∀ (k : Fin 3) (r : Fin 4),
    (side (k, r) ≠ (k, r) ↔ side (k, r + 2) = (k, r + 2)) ∧
    (side (slide (k, r)) ≠ slide (k, r) ↔ side (slide (k, r + 2)) = slide (k, r + 2)) := by
  decide +kernel

/-- The sides of the triangle form the small circle of `010`. -/
theorem mem_small : ∀ l, OnCircle (pairing (bits false true false)) (1, 1) l ↔
    side l ≠ l := by
  decide +kernel

/-- The sides of the triangle form the small circle of `100` of the slid triangle. -/
theorem mem_small_slid : ∀ l, OnCircle (slidPairing (bits true false false)) (1, 1) l ↔
    side l ≠ l := by
  decide +kernel

end Triangle

end Canon.LinkHomology
