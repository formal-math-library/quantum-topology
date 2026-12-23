/-
Building a presentation of a planar algebra from its values on tangles.
-/
import Canon.PlanarAlgebra.Star
import Canon.Lemmas.PlanarAlgebra.AnnularOps
import Canon.Lemmas.PlanarAlgebra.PresentedWords

/-!
# Presentations from values on tangles

A family of monoid homomorphisms from the monoids of tangles to the levels of a filtered
algebra, compatible with adding a string and acted on linearly by annular tangles, extends
linearly to a presentation.  An annular tangle surrounds a tangle by putting its slices between
two fixed lists of slices, and multiplying by a tangle and closing all strings is surrounding by
an annular tangle.  This file also has the step from tangles to combinations of tangles for the
adjoint, which the laws of a C*-planar algebra need.

## Main results

* `PlanarAlgebraB.AnnularTangle.exists_act_eq_context`: the action of an annular tangle on lists
  of slices.
* `PlanarAlgebraB.AnnularTangle.exists_act_eq_closure_mul`: the closure of a product with a fixed
  tangle is the action of an annular tangle.
* `PlanarAlgebraB.Presentation.exists_of_monoidHom`: the presentation with given values.
* `PlanarAlgebraB.Presentation.toFun_starCombination_of_star`: a presenting map that takes the
  adjoint of each tangle to the adjoint of its image does so for combinations of tangles.
-/

namespace PlanarAlgebraB

universe u v w

variable {L : ℕ → Type u}

/-- The closure of a tangle around the right: caps for all strings above its slices, cups below
them. -/
theorem TangleB.closure_ofWord {s : Bool} (k : ℕ) (w : List (Slice L)) (h : Valid s k w k) :
    ∃ h' : Valid s 0
        ((List.range k).map Slice.cap ++ (w ++ (List.range k).reverse.map Slice.cup)) 0,
      TangleB.closure k (TangleB.ofWord w h) = TangleB.ofWord _ h' := by
  induction k generalizing w with
  | zero =>
    have e : w = (List.range 0).map Slice.cap ++ (w ++ (List.range 0).reverse.map Slice.cup) := by
      simp
    exact ⟨e ▸ h, TangleB.ofWord_congr e _ _⟩
  | succ k ih =>
    obtain ⟨h1, e1⟩ : ∃ h1 : Valid s k (Slice.cap k :: (w ++ [Slice.cup k])) k,
        TangleB.closeRight (TangleB.ofWord w h) = TangleB.ofWord _ h1 := ⟨_, rfl⟩
    obtain ⟨h2, e2⟩ := ih _ h1
    have e : (List.range k).map Slice.cap ++ ((Slice.cap k :: (w ++ [Slice.cup k])) ++
        (List.range k).reverse.map Slice.cup) =
        (List.range (k + 1)).map Slice.cap ++
          (w ++ (List.range (k + 1)).reverse.map Slice.cup) := by
      simp [List.range_succ]
    refine ⟨e ▸ h2, ?_⟩
    show TangleB.closure k (TangleB.closeRight (TangleB.ofWord w h)) = _
    rw [e1, e2]
    exact TangleB.ofWord_congr e _ _

/-- Multiplying by a fixed tangle below and closing all strings around the right is surrounding
by an annular tangle. -/
theorem AnnularTangle.exists_act_eq_closure_mul {k : ℕ} (S : TangleB L false k k) :
    ∃ A : AnnularTangle L k 0, ∀ T : TangleB L false k k,
      A.act T = TangleB.closure k (T * S) := by
  obtain ⟨s, hs, rfl⟩ := S.exists_ofWord
  have hs' : Valid (L := Holed L) false (0 + (k + k) - k + k) (s.map Slice.unholed)
      (0 + (k + k)) := by
    rw [show 0 + (k + k) - k + k = k + k by omega, Nat.zero_add]
    exact (hs.add_right k).map_unholed
  have hv : Valid (L := Holed L) false 0 ((List.range k).map Slice.cap ++
      (((0, Sum.inr ⟨k, none⟩) :: s.map Slice.unholed) ++
        (List.range k).reverse.map Slice.cup)) 0 :=
    (valid_caps false 0 k).append (Valid.append (b := 0 + (k + k))
      ⟨⟨by show 0 + k ≤ 0 + (k + k); omega, rfl⟩, hs'⟩ (valid_cups false 0 k))
  have hh : holes (L := L) ((List.range k).map Slice.cap ++
      (((0, Sum.inr ⟨k, none⟩) :: s.map Slice.unholed) ++
        (List.range k).reverse.map Slice.cup)) = [k] := by
    have h1 : ∀ l : List ℕ, holes (L := L) (l.map Slice.cap) = [] := by
      intro l
      induction l with
      | nil => rfl
      | cons n l ih => rw [List.map_cons, holes_cons, ih]; rfl
    have h2 : ∀ l : List ℕ, holes (L := L) (l.map Slice.cup) = [] := by
      intro l
      induction l with
      | nil => rfl
      | cons n l ih => rw [List.map_cons, holes_cons, ih]; rfl
    rw [holes_append, holes_append, h1, h2, holes_cons, holes_map_unholed]
    rfl
  refine ⟨AnnularTangle.ofWord _ ⟨hv, hh⟩, ?_⟩
  intro T
  obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
  obtain ⟨h', e'⟩ := TangleB.closure_ofWord k (t ++ s) (ht.append hs)
  have e0 : t.map (Slice.shift 0) = t := map_shift_zero t
  refine Eq.trans ?_ e'.symm
  refine TangleB.ofWord_congr ?_ _ _
  have hc : fill t ((List.range k).map Slice.cap) = (List.range k).map Slice.cap :=
    fill_map_cap t id (List.range k)
  have hu : fill t ((List.range k).reverse.map Slice.cup) = (List.range k).reverse.map Slice.cup :=
    fill_map_cup t id (List.range k).reverse
  show fill t ((List.range k).map Slice.cap ++ (((0, Sum.inr ⟨k, none⟩) :: s.map Slice.unholed) ++
    (List.range k).reverse.map Slice.cup)) = _
  rw [fill_append, fill_append, hc, hu, fill_cons, fill_map_unholed]
  show (List.range k).map Slice.cap ++ (t.map (Slice.shift 0) ++ s ++
    (List.range k).reverse.map Slice.cup) = _
  rw [e0]

/-- A slice fits a row if it fits it as a slice of the labels with holes. -/
theorem Slice.Fits.of_fits_unholed {s : Bool} {c : ℕ} {g : Slice L} (h : g.unholed.Fits s c) :
    g.Fits s c := by
  rcases g with ⟨i, (_ | _) | ⟨k, x⟩⟩ <;> exact h

/-- A list of slices is valid if it is valid as a list of slices of the labels with holes. -/
theorem Valid.of_valid_map_unholed {s : Bool} {a b : ℕ} {w : List (Slice L)}
    (h : Valid s a (w.map Slice.unholed) b) : Valid s a w b := by
  induction w generalizing a with
  | nil => exact h
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    rw [Slice.top_unholed, Slice.bot_unholed] at hw
    exact ⟨hg.of_fits_unholed, ih hw⟩

/-- An annular tangle surrounds a tangle by putting its slices, moved to the place of the hole,
between two fixed lists of slices. -/
theorem AnnularTangle.exists_act_eq_context {j k : ℕ} (A : AnnularTangle L j k) :
    ∃ (u v : List (Slice L)) (p c : ℕ), Valid false k u c ∧ p + j ≤ c ∧ shade false p = false ∧
      Valid false c v k ∧ ∀ (t : List (Slice L)) (ht : Valid false j t j),
        ∃ h' : Valid false k (u ++ t.map (Slice.shift p) ++ v) k,
          A.act (TangleB.ofWord t ht) = TangleB.ofWord _ h' := by
  obtain ⟨⟨w, hw, hh⟩⟩ := A
  obtain ⟨u, v, p, rfl⟩ := exists_eq_unholed_hole_unholed hh
  obtain ⟨c, hu, hv⟩ := hw.of_append
  obtain ⟨hps, hv⟩ := hv
  obtain ⟨hp, hs⟩ : p + j ≤ c ∧ shade false p = false := hps
  have hv' : Valid false (c - j + j) (v.map Slice.unholed) k := hv
  have e : c - j + j = c := by omega
  rw [e] at hv'
  refine ⟨u, v, p, c, hu.of_valid_map_unholed, hp, hs, hv'.of_valid_map_unholed, fun t ht => ?_⟩
  have e' : fill t (u.map Slice.unholed ++ (p, Sum.inr ⟨j, none⟩) :: v.map Slice.unholed) =
      u ++ t.map (Slice.shift p) ++ v := by
    rw [fill_append, fill_cons, fill_map_unholed, fill_map_unholed, List.append_assoc]
    rfl
  have hf : Valid false k (fill t (u.map Slice.unholed ++ (p, Sum.inr ⟨j, none⟩) ::
      v.map Slice.unholed)) k :=
    Valid.fill ht hw fun n hn => List.mem_singleton.1 (hh ▸ hn)
  exact ⟨e' ▸ hf, TangleB.ofWord_congr e' _ _⟩

section CommRing

variable {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- **A presentation from its values on tangles.** Monoid homomorphisms `val k` from the tangles
with `k` end points on each edge to the levels `P k`, whose linear extensions are surjective,
which take the tangle with one more string to the image under the injective inclusion, and for
which every annular tangle acts by a linear map, are the values on tangles of a
presentation. -/
theorem Presentation.exists_of_monoidHom (val : ∀ k, TangleB L false k k →* P k)
    (hsurj : ∀ k, Function.Surjective (MonoidAlgebra.lift K (P k) (TangleB L false k k) (val k)))
    (hincl : ∀ k, Function.Injective (incl k))
    (hadd : ∀ (k : ℕ) (T : TangleB L false k k), val (k + 1) T.addStrand = incl k (val k T))
    (hann : ∀ (j k : ℕ) (A : AnnularTangle L j k), ∃ F : P j →ₗ[K] P k,
      ∀ T : TangleB L false j j, val k (A.act T) = F (val j T)) :
    ∃ Φ : Presentation K L P incl, ∀ (k : ℕ) (T : TangleB L false k k),
      Φ.toFun k (MonoidAlgebra.of K _ T) = val k T := by
  refine ⟨{ toFun := fun k => MonoidAlgebra.lift K (P k) (TangleB L false k k) (val k)
            surjective := hsurj
            incl_injective := hincl
            map_addStrand := fun k T => by rw [MonoidAlgebra.lift_of, MonoidAlgebra.lift_of, hadd]
            annular := fun j k A x hx => ?_ }, fun k T => MonoidAlgebra.lift_of _ _⟩
  obtain ⟨F, hF⟩ := hann j k A
  have key : ∀ y : MonoidAlgebra K (TangleB L false j j),
      MonoidAlgebra.lift K (P k) (TangleB L false k k) (val k) (MonoidAlgebra.mapDomain A.act y) =
        F (MonoidAlgebra.lift K (P j) (TangleB L false j j) (val j) y) := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => rw [MonoidAlgebra.mapDomain_zero, map_zero, map_zero, map_zero]
    | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, map_add, hf, hg]
    | single T c =>
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single,
        hF, map_smul]
  rw [key, hx, map_zero]

end CommRing

section Star

variable {𝕜 : Type w} [RCLike 𝕜] [∀ k, InvolutiveStar (L k)]

/-- The adjoint of a multiple of a tangle is the conjugate multiple of its adjoint. -/
theorem TangleB.starCombination_single {s : Bool} {a b : ℕ} (T : TangleB L s a b) (c : 𝕜) :
    TangleB.starCombination (MonoidAlgebra.single T c) =
      MonoidAlgebra.single T.star (starRingEnd 𝕜 c) := by
  unfold TangleB.starCombination
  rw [MonoidAlgebra.map_single, MonoidAlgebra.mapDomain_single]
  rfl

/-- The adjoint of the zero combination is zero. -/
theorem TangleB.starCombination_zero {s : Bool} {a b : ℕ} :
    TangleB.starCombination (0 : MonoidAlgebra 𝕜 (TangleB L s a b)) = 0 := by
  unfold TangleB.starCombination
  rw [MonoidAlgebra.map_zero, MonoidAlgebra.mapDomain_zero]

/-- The adjoint of combinations of tangles is additive. -/
theorem TangleB.starCombination_add {s : Bool} {a b : ℕ} (x y : MonoidAlgebra 𝕜 (TangleB L s a b)) :
    TangleB.starCombination (x + y) = TangleB.starCombination x + TangleB.starCombination y := by
  unfold TangleB.starCombination
  rw [MonoidAlgebra.map_add, MonoidAlgebra.mapDomain_add]

variable {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra 𝕜 (P k)]
  [∀ k, StarModule 𝕜 (P k)] {incl : ∀ k, P k →ₐ[𝕜] P (k + 1)}

/-- A presenting map that takes the adjoint of every tangle to the adjoint of its image takes
the adjoint of every combination of tangles to the adjoint of its image. -/
theorem Presentation.toFun_starCombination_of_star (Φ : Presentation 𝕜 L P incl) (k : ℕ)
    (h : ∀ T : TangleB L false k k, Φ.toFun k (MonoidAlgebra.of 𝕜 _ T.star) =
      star (Φ.toFun k (MonoidAlgebra.of 𝕜 _ T)))
    (y : MonoidAlgebra 𝕜 (TangleB L false k k)) :
    Φ.toFun k (TangleB.starCombination y) = star (Φ.toFun k y) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [TangleB.starCombination_zero, map_zero, star_zero]
  | add f g hf hg => rw [TangleB.starCombination_add, map_add, map_add, hf, hg, star_add]
  | single T c =>
    have e : ∀ (S : TangleB L false k k) (d : 𝕜),
        MonoidAlgebra.single S d = d • MonoidAlgebra.of 𝕜 (TangleB L false k k) S := by
      intro S d
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [TangleB.starCombination_single, e, e, map_smul, map_smul, h, star_smul]
    rfl

end Star

end PlanarAlgebraB
