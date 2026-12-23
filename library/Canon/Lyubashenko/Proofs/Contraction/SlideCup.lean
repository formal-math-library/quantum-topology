import Canon.Lemmas.Tangle.Ribbon.CuspRelations
import Canon.Lyubashenko.Proofs.Contraction.MovesStrand
import Canon.Lyubashenko.Proofs.Contraction.NoClose

/-!
# A minimum slid to the left end of the bottom line

A minimum behind passive strands is the minimum to the left of them followed by crossings of the
strands with its two ends, and a minimum whose left end runs up is one whose left end runs down
followed by a curl and a crossing.

## Main definitions

* `Lyubashenko.Contraction.moveEvs`: the crossings of a pair that is slid.
* `Lyubashenko.Contraction.moveTo`, `Lyubashenko.Contraction.moveFrom`: the places that they
  connect.

## Main results

* `Lyubashenko.Contraction.exists_slide`, `Lyubashenko.Contraction.ofWord_cup_flip`
* `Lyubashenko.Contraction.mate_moveEvs`
-/

open CategoryTheory Autonomous Autonomous.WordCat TangleB TangleB.RibbonCat
open Canon Canon.SlicedTangle

namespace Lyubashenko.Contraction

/-- The crossings that carry the pair at the left of `i` strands to their right. -/
def moveEvs : ℕ → List Ev
  | 0 => []
  | i + 1 => moveEvs i ++ [.cross (i + 1) true, .cross i true]

/-- Where the place `n` below the crossings of `moveEvs i` is above them. -/
def moveTo (i n : ℕ) : ℕ := if n = 0 then i else if n = 1 then i + 1 else ins2 i (n - 2)

/-- Where the place `n` above the crossings of `moveEvs i` is below them. -/
def moveFrom (i n : ℕ) : ℕ := if n = i then 0 else if n = i + 1 then 1 else del2 i n + 2

/-- The crossings of a pair that is slid only rename the places. -/
theorem mate_moveEvs : ∀ (i : ℕ) (w : List Ev) (n : ℕ),
    mate (moveEvs i ++ w) n = moveFrom i (mate w (moveTo i n))
  | 0, w, n => by
    have h₁ : moveTo 0 n = n := by unfold moveTo ins2; split_ifs <;> omega
    have h₂ : ∀ m, moveFrom 0 m = m := fun m => by unfold moveFrom del2; split_ifs <;> omega
    simp [moveEvs, h₁, h₂]
  | i + 1, w, n => by
    have h₁ : ∀ m, moveFrom i (Equiv.swap (i + 1) (i + 1 + 1) (Equiv.swap i (i + 1) m)) =
        moveFrom (i + 1) m := fun m => by
      simp only [moveFrom, del2, Equiv.swap_apply_def]; split_ifs <;> omega
    have h₂ : Equiv.swap i (i + 1) (Equiv.swap (i + 1) (i + 1 + 1) (moveTo i n)) =
        moveTo (i + 1) n := by
      simp only [moveTo, ins2, Equiv.swap_apply_def]; split_ifs <;> omega
    simp only [moveEvs, List.append_assoc, List.cons_append, List.nil_append,
      mate_moveEvs i, mate, h₂, h₁]

/-- The crossings of a pair that is slid close nothing. -/
theorem noClose_moveEvs : ∀ (i : ℕ) {w : List Ev}, NoClose w → NoClose (moveEvs i ++ w)
  | 0, _, h => h
  | i + 1, _, h => by
    simp only [moveEvs, List.append_assoc, List.cons_append, List.nil_append]
    exact noClose_moveEvs i h

/-- **A minimum slid to the left.** -/
theorem exists_slide (s : Bool) : ∀ (ra r : List Bool), ∃ H : List (Slab sig),
    H.map evOfSlab = moveEvs ra.length ∧
    WordCat.IsPath (s :: (!s) :: (ra.reverse ++ r)) H (ra.reverse ++ s :: (!s) :: r) ∧
    ∀ {v w : List Bool} (h : WordCat.IsPath v (⟨[], .cup s, ra.reverse ++ r⟩ :: H) w)
      (h' : WordCat.IsPath v [⟨ra.reverse, .cup s, r⟩] w), ofWord _ h = ofWord _ h'
  | [], r => ⟨[], rfl, rfl, fun h h' => ofWord_congr rfl h h'⟩
  | t :: ra, r => by
    obtain ⟨H, he, hp, hH⟩ := exists_slide s ra (t :: r)
    let b : List (Slab sig) := [⟨ra.reverse ++ [s], .box (true, !s, t), r⟩,
      ⟨ra.reverse, .box (true, s, t), (!s) :: r⟩]
    have hb : WordCat.IsPath (ra.reverse ++ s :: (!s) :: t :: r) b
        ((t :: ra).reverse ++ s :: (!s) :: r) := by
      simp [b, WordCat.IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod]
    refine ⟨H ++ b, ?_, ?_, fun {v w} h h' => ?_⟩
    · simp [b, he, evOfSlab, moveEvs]
    · have e : (t :: ra).reverse ++ r = ra.reverse ++ t :: r := by simp
      rw [e]
      exact hp.append hb
    · have e : ra.reverse ++ (t :: r) = (t :: ra).reverse ++ r := by simp
      let x₀ : Slab sig := ⟨ra.reverse, .cup s, t :: r⟩
      obtain ⟨m, h₁, h₂⟩ := isPath_append_iff.1
        (show WordCat.IsPath v ((⟨[], .cup s, (t :: ra).reverse ++ r⟩ :: H) ++ b) w from h)
      have h₀ : WordCat.IsPath v (⟨[], .cup s, ra.reverse ++ t :: r⟩ :: H) m := e ▸ h₁
      have hx : WordCat.IsPath v [x₀] m := by
        have hm : m = ra.reverse ++ s :: (!s) :: t :: r := isPath_tgt_unique h₀
          ⟨h₀.1, by simpa [Slab.tgt, Gen.cod] using hp⟩
        subst hm
        exact ⟨h₀.1.trans (by simp [x₀, Slab.src, Gen.dom]),
          by simp [x₀, WordCat.IsPath, Slab.tgt, Gen.cod]⟩
      have h₃ : WordCat.IsPath v ([x₀] ++ b) w := hx.append h₂
      refine (show ofWord _ h = ofWord _ h₃ from ?_).trans ?_
      · calc ofWord _ h = ofWord _ h₁ ≫ ofWord b h₂ := rfl
          _ = ofWord _ h₀ ≫ ofWord b h₂ := by
            congr 1; exact ofWord_congr (by rw [e]) h₁ h₀
          _ = ofWord [x₀] hx ≫ ofWord b h₂ := by rw [hH h₀ hx]
          _ = ofWord _ h₃ := rfl
      · have e₁ : [x₀] ++ b = [] ++ (([⟨[], .cup s, [t]⟩, ⟨[s], .box (true, !s, t), []⟩,
            ⟨[], .box (true, s, t), [!s]⟩] : List (Slab sig)).map
              (Slab.addLeft ra.reverse ∘ Slab.addRight r) ++ []) := by
          simp [x₀, b, Slab.addLeft, Slab.addRight]
        have e₂ : [⟨(t :: ra).reverse, .cup s, r⟩] = [] ++ (([⟨[t], .cup s, []⟩] :
            List (Slab sig)).map (Slab.addLeft ra.reverse ∘ Slab.addRight r) ++ []) := by
          simp [Slab.addLeft, Slab.addRight]
        exact (ofWord_congr e₁ h₃ (e₁ ▸ h₃)).trans ((ofWord_eq_of_window (e₁ ▸ h₃) (e₂ ▸ h')
          fun l l' k k' => by
            obtain rfl : l = [t] := k'.1
            obtain rfl := k'.2
            exact MonoidalQuotient.functor_map_eq (Rel.cupLeft s t)).trans
          (ofWord_congr e₂ h' (e₂ ▸ h')).symm)

/-- The curl and the crossing that turn a minimum round. -/
def flipSlabs (R : List Bool) : List (Slab sig) :=
  [⟨[false], .cup false, true :: R⟩, ⟨[], .box (true, false, false), true :: true :: R⟩,
    ⟨[false], .cap true, true :: R⟩, ⟨[], .box (true, false, true), R⟩]

/-- The events that turn a minimum round. -/
theorem map_evOfSlab_flipSlabs (R : List Bool) :
    (flipSlabs R).map evOfSlab =
      [.cup 1 false, .cross 0 true, .cap 1, .cross 0 true] := rfl

/-- The slabs that turn a minimum round form a path. -/
theorem isPath_flipSlabs (R : List Bool) :
    WordCat.IsPath (false :: true :: R) (flipSlabs R) (true :: false :: R) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **A minimum turned round.** -/
theorem ofWord_cup_flip (R : List Bool) {v w : List Bool}
    (h : WordCat.IsPath v (⟨[], .cup false, R⟩ :: flipSlabs R) w)
    (h' : WordCat.IsPath v [⟨[], .cup true, R⟩] w) : ofWord _ h = ofWord _ h' := by
  refine ofWord_eq_of_window (wb := []) (wt := []) (L := []) (R := R)
    (x := ⟨[], .cup false, []⟩ :: flipSlabs []) (x' := [⟨[], .cup true, []⟩]) ?_ ?_ ?_
  intro l l' k k'
  obtain rfl : l = [] := k'.1
  obtain rfl : [true, false] = l' := k'.2
  exact (RibbonCat.cup_eq true).symm

/-- The turning does not change the pairing. -/
theorem mate_flipEvs_append {a : List Ev} (h : mate (.cross 0 true :: a) 0 ≠ 0) :
    mate ([.cup 1 false, .cross 0 true, .cap 1, .cross 0 true] ++ a) =
      mate (.cross 0 true :: a) :=
  funext fun n => mate_curlRight (k := 0) h n

/-- The turning closes nothing. -/
theorem noClose_flipEvs_append {a : List Ev} (hc : NoClose a)
    (h : mate (.cross 0 true :: a) 0 ≠ 0) :
    NoClose ([.cup 1 false, .cross 0 true, .cap 1, .cross 0 true] ++ a) :=
  ⟨(mate_curlRight_inner (o := true) (k := 0) h).1, hc⟩

end Lyubashenko.Contraction
