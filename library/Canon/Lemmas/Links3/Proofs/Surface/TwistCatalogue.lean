import Canon.Lemmas.Links3.Proofs.Surface.SymplecticAction
import Canon.Lemmas.StableMappingClass.Twists.HandleTwist
import Canon.Published3.Surface.DehnTwist

/-!
# The twists of the catalogue are Dehn twists

The proofs on the Torelli group describe a surface of genus `g` with one boundary circle as a double
cover of a disc, branched at `2 g + 2` points, and have a catalogue of automorphisms of its free
fundamental group that come from circles round an even number of neighbouring points. After the
generators are renamed these automorphisms are the official Dehn twists about the lifts of the
circles. Two circles of this kind that cross once give twists with the braid relation, and in this
way every twist of the catalogue is found from that of one handle.

## Main results

* `Published3.Links.TwistCatalogue.isDehnTwist_upperTwist`: all twists.
* `Published3.Links.TwistCatalogue.isDehnTwist_chainTwist`: the chain, for two neighbouring points.
-/

open FreeGroup (of)
open StableMappingClass.Twists
open StableMappingClass.Torelli (HandleFree handleA_coe)
open Surface (surfaceRelator)
open Surface.Johnson (wordStabilizer genA genB)

namespace Published3.Links.TwistCatalogue

open SymplecticAction

section Sequences

variable {G : Type*} [Group G]

/-- Multiply the points `a, …, a + 2 n - 1` from the right by the inverse of their upper word. -/
def twistPoints (a n : ℕ) (P : ℕ → G) (i : ℕ) : G :=
  if a ≤ i ∧ i < a + 2 * n then P i * (upperWord P a n)⁻¹ else P i

/-- New values `x`, `y` at the points `p`, `q` and a translation by `r` of the points in `s`. -/
def newPoints (P : ℕ → G) (p q : ℕ) (s : ℕ → Prop) [DecidablePred s] (x y r : G) (i : ℕ) : G :=
  if i = p then x else if i = q then y else if s i then P i * r else P i

variable (P : ℕ → G) {p q a n : ℕ} {s : ℕ → Prop} [DecidablePred s] (x y r : G)

/-- With the old values nothing changes. -/
theorem newPoints_self : newPoints P p q s (P p) (P q) 1 = P := by
  funext i
  simp only [newPoints, mul_one, ite_self]
  split_ifs with h h' <;> simp [*]

/-- A twist round the point `q` and the points in `s`. -/
theorem twistPoints_newPoints (hs : ∀ i, (a ≤ i ∧ i < a + 2 * n) ↔ i = q ∨ s i) (hp : p ≠ q)
    (hsp : ¬ s p) {u : G} (hu : upperWord (newPoints P p q s x y r) a n = u) :
    twistPoints a n (newPoints P p q s x y r) = newPoints P p q s x (y * u⁻¹) (r * u⁻¹) := by
  funext i
  simp only [twistPoints, hu, hs, newPoints]
  by_cases h : i = p
  · simp [h, hp, hsp]
  · by_cases h' : i = q
    · simp [h', hp.symm]
    · by_cases h'' : s i <;> simp [h, h', h'', mul_assoc]

/-- A twist round the points `p` and `q`. -/
theorem twistPoints_one_newPoints (hs : ∀ i, (a ≤ i ∧ i < a + 2 * 1) ↔ i = p ∨ i = q)
    {u : G} (hu : upperWord (newPoints P p q s x y r) a 1 = u) :
    twistPoints a 1 (newPoints P p q s x y r) = newPoints P p q s (x * u⁻¹) (y * u⁻¹) r := by
  funext i
  simp only [twistPoints, hu, hs, newPoints]
  by_cases h : i = p
  · simp [h]
  · by_cases h' : i = q <;> simp [h, h']

/-- The twist round a block of points and the twist round its first point and the point before it
satisfy the braid relation, and take the curve of the second to that of the first. -/
theorem braid_first (a n : ℕ) (P : ℕ → G) :
    twistPoints (a + 1) (n + 1) (twistPoints a 1 (twistPoints (a + 1) (n + 1) P)) =
        twistPoints a 1 (twistPoints (a + 1) (n + 1) (twistPoints a 1 P)) ∧
      IsConj (upperWord P (a + 1) (n + 1))⁻¹
        (upperWord (twistPoints (a + 1) (n + 1) (twistPoints a 1 P)) a 1) := by
  set s : ℕ → Prop := fun i => a + 1 < i ∧ i < a + 1 + 2 * (n + 1)
  set W := lowerWord P (a + 2) n * P (a + 2 + 2 * n)
  have hM (x y r : G) : twistPoints (a + 1) (n + 1) (newPoints P a (a + 1) s x y r) =
      newPoints P a (a + 1) s x (y * (y⁻¹ * W * r)⁻¹) (r * (y⁻¹ * W * r)⁻¹) := by
    refine twistPoints_newPoints P x y r (fun i => by omega) (by omega) (by omega) ?_
    have h (i) (h₁ : a + 1 < i) (h₂ : i < a + 1 + 2 * (n + 1)) :
        newPoints P a (a + 1) s x y r i = 1 * P i * r := by
      rw [newPoints, if_neg (by omega), if_neg (by omega), if_pos ⟨h₁, h₂⟩, one_mul]
    have hl := lowerWord_of_translate (a := a + 1 + 1) (n := n) fun i h₁ h₂ =>
      h i (by omega) (by omega)
    rw [upperWord_succ', hl, show newPoints P a (a + 1) s x y r (a + 1) = y by simp [newPoints],
      h _ (by omega) (by omega)]
    simp [W, mul_assoc]
  have hN (x y r : G) : twistPoints a 1 (newPoints P a (a + 1) s x y r) =
      newPoints P a (a + 1) s (x * (x⁻¹ * y)⁻¹) (y * (x⁻¹ * y)⁻¹) r :=
    twistPoints_one_newPoints P x y r (fun i => by omega) (by simp [newPoints])
  have hP := newPoints_self P (p := a) (q := a + 1) (s := s)
  have hV (x y r : G) : upperWord (newPoints P a (a + 1) s x y r) a 1 = x⁻¹ * y := by
    simp [newPoints]
  constructor
  · rw [← hP]
    simp only [hM, hN]
    congr 1 <;> group
  · rw [show upperWord P (a + 1) (n + 1) = (P (a + 1))⁻¹ * W by rw [upperWord_succ', mul_assoc]]
    conv_rhs => rw [← hP, hN, hM, hV]
    exact isConj_iff.2 ⟨(P a)⁻¹ * P (a + 1), by group⟩

/-- The twist round a block of points and the twist round its last point and the point after it
satisfy the braid relation, and take the curve of the second to that of the first. -/
theorem braid_last (a n : ℕ) (P : ℕ → G) :
    twistPoints a (n + 1) (twistPoints (a + 2 * n + 1) 1 (twistPoints a (n + 1) P)) =
        twistPoints (a + 2 * n + 1) 1
          (twistPoints a (n + 1) (twistPoints (a + 2 * n + 1) 1 P)) ∧
      upperWord (twistPoints a (n + 1) (twistPoints (a + 2 * n + 1) 1 P)) (a + 2 * n + 1) 1 =
        upperWord P a (n + 1) := by
  set b := a + 2 * n + 1 with hb
  set s : ℕ → Prop := fun i => a ≤ i ∧ i < b
  set W := upperWord P a n * (P (a + 2 * n))⁻¹
  have hM (x y r : G) : twistPoints a (n + 1) (newPoints P (b + 1) b s x y r) =
      newPoints P (b + 1) b s x (y * (r⁻¹ * W * y)⁻¹) (r * (r⁻¹ * W * y)⁻¹) := by
    refine twistPoints_newPoints P x y r (fun i => by omega) (by omega) (by omega) ?_
    have h (i) (h₁ : a ≤ i) (h₂ : i < b) : newPoints P (b + 1) b s x y r i = 1 * P i * r := by
      rw [newPoints, if_neg (by omega), if_neg (by omega), if_pos ⟨h₁, h₂⟩, one_mul]
    have hl := upperWord_of_translate (a := a) (n := n) fun i h₁ h₂ => h i (by omega) (by omega)
    rw [upperWord_succ, hl, h _ (by omega) (by omega), ← hb,
      show newPoints P (b + 1) b s x y r b = y by simp [newPoints]]
    simp [W, mul_assoc]
  have hN (x y r : G) : twistPoints b 1 (newPoints P (b + 1) b s x y r) =
      newPoints P (b + 1) b s (x * (y⁻¹ * x)⁻¹) (y * (y⁻¹ * x)⁻¹) r :=
    twistPoints_one_newPoints P x y r (fun i => by omega) (by simp [newPoints])
  have hP := newPoints_self P (p := b + 1) (q := b) (s := s)
  have hV (x y r : G) : upperWord (newPoints P (b + 1) b s x y r) b 1 = y⁻¹ * x := by
    simp [newPoints]
  constructor
  · rw [← hP]
    simp only [hM, hN]
    congr 1 <;> group
  · rw [show upperWord P a (n + 1) = W * P b by rw [upperWord_succ, mul_assoc]]
    conv_lhs => rw [← hP, hN, hM, hV]
    group

/-- Conjugation up to inversion is transitive. -/
theorem isConj_trans {x y z : G} (h : IsConj x y ∨ IsConj x⁻¹ y) (h' : IsConj y z ∨ IsConj y⁻¹ z) :
    IsConj x z ∨ IsConj x⁻¹ z := by
  have hinv {x y : G} (h : IsConj x y) : IsConj x⁻¹ y⁻¹ := by
    obtain ⟨c, rfl⟩ := isConj_iff.1 h
    exact isConj_iff.2 ⟨c, conj_inv.symm⟩
  rcases h with h | h <;> rcases h' with h' | h'
  exacts [.inl (h.trans h'), .inr ((hinv h).trans h'), .inr (h.trans h'),
    .inl ((inv_inv x ▸ hinv h).trans h')]

end Sequences

variable {g : ℕ}

/-- If `φ` is the Dehn twist about `c` and `ψ` satisfies the braid relation with `φ`, then `ψ` is
the Dehn twist about the image of `c` under `φ ψ`. -/
theorem isDehnTwist_of_braid {φ ψ : wordStabilizer g} {c d : HandleFree g}
    (h : BoundaryAut.IsDehnTwist (relabel g c) (stabilizerEquiv g φ).1)
    (hb : φ * ψ * φ = ψ * φ * ψ) (hd : IsConj d ((φ * ψ).1 c) ∨ IsConj d⁻¹ ((φ * ψ).1 c)) :
    BoundaryAut.IsDehnTwist (relabel g d) (stabilizerEquiv g ψ).1 := by
  obtain ⟨f, hf, e, he, h⟩ := h
  set F := stabilizerEquiv g (φ * ψ) with hF
  have hFφ : (stabilizerEquiv g ψ).1 * F.1 = F.1 * (stabilizerEquiv g φ).1 := by
    rw [← Subgroup.coe_mul, ← Subgroup.coe_mul, hF, ← map_mul, ← map_mul, hb, mul_assoc]
  have hmap {A B : Type _} [Group A] [Group B] (f : A ≃* B) {x y : A}
      (h : IsConj x y ∨ IsConj x⁻¹ y) : IsConj (f x) (f y) ∨ IsConj (f x)⁻¹ (f y) :=
    h.imp f.toMonoidHom.map_isConj fun h => map_inv f x ▸ f.toMonoidHom.map_isConj h
  refine ⟨F.1 * f, mul_mem F.2 hf, e, isConj_trans (hmap (relabel g) hd) ?_, ?_⟩
  · rw [← stabilizerEquiv_apply]
    exact hmap F.1 he
  · have key (x) : (stabilizerEquiv g ψ).1 ((F.1 * f) x) =
        F.1 ((stabilizerEquiv g φ).1 (f x)) := DFunLike.congr_fun hFφ (f x)
    simp only [key]
    exact h.imp (fun ⟨k, hk, h⟩ => ⟨k, hk, fun x => congrArg F.1 (h x)⟩)
      fun ⟨k, hd, h⟩ => ⟨k, hd, fun x => congrArg F.1 (h x)⟩

/-- The move of an upper twist multiplies the points from the right. -/
theorem upperMove_apply {a n : ℕ} (h : a + 2 * n ≤ 2 * g + 2) (P : ℕ → HandleFree g) :
    (upperMove h 1).toFun P = twistPoints a n P := by
  funext i
  simp [upperMove, BlockData.move, BlockData.act, shiftPoints, upperData, twistPoints]

/-- The automorphism of a move on the upper words of the standard points. -/
theorem aut_upperWord (M : Move g) {a n : ℕ} (h : a + 2 * n ≤ 2 * g + 2) :
    M.aut.1 (upperWord (stdPoints g) a n) = upperWord (M.toFun (stdPoints g)) a n := by
  obtain ⟨c, hc⟩ := M.same_endHom
  change M.endHom _ = _
  rw [map_upperWord, ← upperWord_mul_left c (M.toFun _)]
  exact upperWord_congr fun i _ hi => hc i (by omega)

/-- Products of the automorphisms of moves. -/
theorem aut_mul_aut (M N : Move g) : M.aut * N.aut = (M.trans N).aut :=
  Subtype.ext (MulEquiv.ext fun x => DFunLike.congr_fun (M.endHom_comp N) x)

/-- Moves that agree on the standard points have one automorphism. -/
theorem aut_congr {M N : Move g} (h : M.toFun (stdPoints g) = N.toFun (stdPoints g)) :
    M.aut = N.aut :=
  Subtype.ext (MulEquiv.ext fun x => DFunLike.congr_fun (M.endHom_congr N (h ▸ Same.refl _ _)) x)

/-- If one of two twists with the braid relation is a Dehn twist, so is the other
one. -/
theorem isDehnTwist_of_twistPoints {a n b m : ℕ} (h : a + 2 * n ≤ 2 * g + 2)
    (h' : b + 2 * m ≤ 2 * g + 2)
    (hb : ∀ P : ℕ → HandleFree g, twistPoints b m (twistPoints a n (twistPoints b m P)) =
      twistPoints a n (twistPoints b m (twistPoints a n P)))
    (hd : IsConj (upperWord (stdPoints g) b m)
        (upperWord (twistPoints b m (twistPoints a n (stdPoints g))) a n) ∨
      IsConj (upperWord (stdPoints g) b m)⁻¹
        (upperWord (twistPoints b m (twistPoints a n (stdPoints g))) a n))
    (ht : BoundaryAut.IsDehnTwist (relabel g (upperWord (stdPoints g) a n))
      (stabilizerEquiv g (upperTwist g a n)).1) :
    BoundaryAut.IsDehnTwist (relabel g (upperWord (stdPoints g) b m))
      (stabilizerEquiv g (upperTwist g b m)).1 := by
  rw [upperTwist, dif_pos h] at ht
  rw [upperTwist, dif_pos h']
  refine isDehnTwist_of_braid ht ?_ ?_
  · simp only [aut_mul_aut]
    refine aut_congr ?_
    simp only [Move.trans, upperMove_apply, hb]
  · rw [aut_mul_aut, aut_upperWord _ h]
    simpa only [Move.trans, upperMove_apply] using hd

/-- The twists of two neighbouring points are Dehn twists. -/
theorem isDehnTwist_upperTwist_one {i : ℕ} (hg : 0 < g) (h : i ≤ 2 * g) :
    BoundaryAut.IsDehnTwist (relabel g (upperWord (stdPoints g) i 1))
      (stabilizerEquiv g (upperTwist g i 1)).1 := by
  induction i with
  | zero =>
    let k : Fin g := ⟨0, hg⟩
    have hA := handleTwist_of k
    have hB := chainTwist_even k
    have ht : BoundaryAut.IsDehnTwist (relabel g (genB k))
        (stabilizerEquiv g (handleTwist g k)).1 := by
      refine ⟨1, one_mem _, of (k, 1), .inl (.refl _), .inl ⟨k, rfl, fun x => ?_⟩⟩
      obtain ⟨y, rfl⟩ := (letterEquiv g).surjective x
      change (stabilizerEquiv g (handleTwist g k)).1 (relabel g (of y)) = _
      rw [stabilizerEquiv_apply, hA]
      rcases y with i | i
      · by_cases hi : i = k <;> simp [hi, letterEquiv, BoundaryAut.letter]
      · simp [letterEquiv, BoundaryAut.letter]
    refine isDehnTwist_of_braid ht ?_ ?_
    · refine Subtype.ext (MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => ?_))
      change (handleTwist g k).1 ((chainTwist g (2 * k)).1 ((handleTwist g k).1 (of x))) =
        (chainTwist g (2 * k)).1 ((handleTwist g k).1 ((chainTwist g (2 * k)).1 (of x)))
      rcases x with i | i <;> by_cases hi : i = k <;> simp [hA, hB, hi]
      exact mul_assoc _ _ _
    · have h₁ : upperWord (stdPoints g) 0 1 = genA k :=
        (upperWord_stdPoints (g := g) hg).trans ((one_mul _).trans (handleA_coe k))
      have h₂ : (handleTwist g k * chainTwist g (2 * k)).1 (genB k) = (genA k)⁻¹ := by
        change (handleTwist g k).1 ((chainTwist g (2 * k)).1 (genB k)) = _
        simp [hA, hB]
      exact .inr (by rw [h₁]; exact h₂ ▸ .refl _)
  | succ i ih =>
    have hb := braid_first (G := HandleFree g) i 0
    exact isDehnTwist_of_twistPoints (by omega) (by omega) (fun P => (hb P).1) (.inr (hb _).2)
      (ih (by omega))

/-- **The twists are Dehn twists**: the twist of the points `a, …, a + 2 n - 1` is
the Dehn twist about the lift of the circle round these points that their upper word describes. -/
theorem isDehnTwist_upperTwist {a n : ℕ} (h : a + 2 * n ≤ 2 * g + 2) :
    BoundaryAut.IsDehnTwist (relabel g (upperWord (stdPoints g) a n))
      (stabilizerEquiv g (upperTwist g a n)).1 := by
  rcases n with - | n
  · have h1 : upperTwist g a 0 = 1 := by
      rw [upperTwist, dif_pos h]
      refine (aut_congr (N := .refl g) ((upperMove_apply h _).trans ?_)).trans
        (Subtype.ext (MulEquiv.ext fun x => DFunLike.congr_fun (Move.endHom_refl g) x))
      funext i
      simp [twistPoints, Move.refl]
    exact ⟨1, one_mem _, 1, .inl (by simp), .inr ⟨0, rfl, fun x => by simp [h1]⟩⟩
  rcases a with - | a
  · rcases (by omega : n < g ∨ n = g) with hn | rfl
    · have hb := braid_last (G := HandleFree g) 0 n
      exact isDehnTwist_of_twistPoints (by omega) h (fun P => (hb P).1)
        (.inl ((hb _).2 ▸ .refl _)) (isDehnTwist_upperTwist_one (by omega) (by omega))
    · have key (x : HandleFree n) : (upperTwist n 0 (n + 1)).1 x =
          surfaceRelator n * x * (surfaceRelator n)⁻¹ := by
        rw [upperTwist, dif_pos h]
        change markingHom n ((upperMove h 1).toFun (stdPoints n)) x = (MulAut.conj _).toMonoidHom x
        rw [← markingHom_map_stdPoints (MulAut.conj _).toMonoidHom, upperMove_apply]
        refine DFunLike.congr_fun (markingHom_congr ⟨(surfaceRelator n)⁻¹, fun i hi => ?_⟩) x
        rw [twistPoints, if_pos (by omega), upperWord_stdPoints_top]
        simp [mul_assoc]
      rw [upperWord_stdPoints_top, relabel_surfaceRelator]
      refine ⟨1, one_mem _, _, .inl (.refl _), .inr ⟨n, ?_, fun x => ?_⟩⟩
      · rw [List.take_of_length_le (by simp [FlatConnection.surfaceWord, mul_comm])]
        rfl
      · obtain ⟨y, rfl⟩ := (letterEquiv n).surjective x
        rw [if_pos (Fin.is_lt _)]
        change (stabilizerEquiv n _).1 (relabel n (of y)) = _
        rw [stabilizerEquiv_apply, key, map_mul, map_mul, map_inv, relabel_surfaceRelator]
        rfl
  · have hb := braid_first (G := HandleFree g) a n
    exact isDehnTwist_of_twistPoints (by omega) h (fun P => (hb P).1) (.inr (hb _).2)
      (isDehnTwist_upperTwist_one (by omega) (by omega))

/-- **The chain consists of Dehn twists**: the twist `i` is the Dehn twist about the lift of the
segment from the `i`-th branch point to the next one. -/
theorem isDehnTwist_chainTwist {i : ℕ} (h : i ≤ 2 * g) :
    BoundaryAut.IsDehnTwist (relabel g ((stdPoints g i)⁻¹ * stdPoints g (i + 1)))
      (stabilizerEquiv g (chainTwist g i)).1 :=
  upperWord_one (stdPoints g) i ▸ isDehnTwist_upperTwist (by omega)

end Published3.Links.TwistCatalogue
