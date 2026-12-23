import Canon.Lemmas.Soergel.Singular.Web.Side
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.OpenPart
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Slots

/-!
# The ring of the web of a letter

The web of one letter of a coloured braid word has three vertices. Its ring is the bimodule of the
crossing at the level of the letter, with further variables for the other strands.

## Main definitions

* `WebsterWilliamson.LetterRing k μ j i`: the bimodule of the crossing, with further variables.

## Main results

* `WebsterWilliamson.IsLetterWeb.exists_equiv`: the ring of the web.
-/

open Polynomial TensorProduct Soergel Soergel.Singular Braid Braid.BraidGroup
  FurtherTheory.SingularSoergel

noncomputable section

namespace WebsterWilliamson

variable (k : Type) [CommRing k] {n N : ℕ} (μ : Fin n → ℕ) (j : Fin (n - 1)) (i : ℕ)

/-- The bimodule of the crossing of a letter, with further variables for the other strands. -/
def LetterRing : Type :=
  SquareRing k (μ (lo n j)) (μ (hi n j)) i ⊗[k] MvPolynomial (OtherVar μ j) k

instance : CommRing (LetterRing k μ j i) :=
  inferInstanceAs (CommRing (SquareRing k _ _ i ⊗[k] MvPolynomial (OtherVar μ j) k))

instance : Algebra k (LetterRing k μ j i) :=
  inferInstanceAs (Algebra k (SquareRing k _ _ i ⊗[k] MvPolynomial (OtherVar μ j) k))

namespace LetterRing

/-- The bimodule of the crossing. -/
def square : SquareRing k (μ (lo n j)) (μ (hi n j)) i →ₐ[k] LetterRing k μ j i :=
  Algebra.TensorProduct.includeLeft

/-- The variables of the other strands. -/
def other : MvPolynomial (OtherVar μ j) k →ₐ[k] LetterRing k μ j i :=
  Algebra.TensorProduct.includeRight

section Lift

variable {k μ j i} {B : Type*} [CommRing B] [Algebra k B]

theorem algHom_ext {φ ψ : LetterRing k μ j i →ₐ[k] B}
    (h : φ.comp (square k μ j i) = ψ.comp (square k μ j i))
    (h' : φ.comp (other k μ j i) = ψ.comp (other k μ j i)) : φ = ψ :=
  Algebra.TensorProduct.ext h h'

theorem exists_lift (φ : SquareRing k (μ (lo n j)) (μ (hi n j)) i →ₐ[k] B) (g : OtherVar μ j → B) :
    ∃ ψ : LetterRing k μ j i →ₐ[k] B, ψ.comp (square k μ j i) = φ ∧
      ∀ y, ψ (other k μ j i (MvPolynomial.X y)) = g y := by
  let G : MvPolynomial (OtherVar μ j) k →ₐ[k] B := MvPolynomial.aeval g
  exact ⟨Algebra.TensorProduct.lift φ G fun _ _ ↦ Commute.all _ _,
    Algebra.TensorProduct.lift_comp_includeLeft .., fun y ↦ (DFunLike.congr_fun
      (Algebra.TensorProduct.lift_comp_includeRight φ G fun _ _ ↦ Commute.all _ _) _).trans
        (MvPolynomial.aeval_X _ _)⟩

end Lift

/-- The monic polynomial of an alphabet of the crossing. -/
def squarePoly {m : ℕ} (g : Fin m → SquareGen (μ (lo n j)) (μ (hi n j)) i) :
    (LetterRing k μ j i)[X] :=
  (Singular.squarePoly k _ _ i g).map (square k μ j i).toRingHom

theorem squarePoly_relation :
    squarePoly k μ j i .leftFirst * squarePoly k μ j i .leftSecond =
      squarePoly k μ j i .rightFirst * squarePoly k μ j i .rightSecond := by
  rw [squarePoly, squarePoly, squarePoly, squarePoly, ← Polynomial.map_mul, ← Polynomial.map_mul,
    Singular.squarePoly_relation]

/-- The monic polynomial of another strand. -/
def otherPoly (s : Fin n) : (LetterRing k μ j i)[X] :=
  monicOf fun r : Fin (μ s) ↦ if h : s ≠ lo n j ∧ s ≠ hi n j then
    other k μ j i (MvPolynomial.X ⟨⟨s, r⟩, h⟩) else 0

section Ext

variable {k μ j i} {B : Type*} [CommRing B] [Algebra k B]

/-- Homomorphisms out of the ring agree, if they agree on the monic polynomials. -/
theorem algHom_ext_of_polys {φ ψ : LetterRing k μ j i →ₐ[k] B}
    (h₀ : (squarePoly k μ j i .common).map φ.toRingHom =
      (squarePoly k μ j i .common).map ψ.toRingHom)
    (h₁ : (squarePoly k μ j i .leftFirst).map φ.toRingHom =
      (squarePoly k μ j i .leftFirst).map ψ.toRingHom)
    (h₂ : (squarePoly k μ j i .leftSecond).map φ.toRingHom =
      (squarePoly k μ j i .leftSecond).map ψ.toRingHom)
    (h₃ : (squarePoly k μ j i .rightFirst).map φ.toRingHom =
      (squarePoly k μ j i .rightFirst).map ψ.toRingHom)
    (h₄ : (squarePoly k μ j i .rightSecond).map φ.toRingHom =
      (squarePoly k μ j i .rightSecond).map ψ.toRingHom)
    (h₅ : ∀ s, s ≠ lo n j → s ≠ hi n j →
      (otherPoly k μ j i s).map φ.toRingHom = (otherPoly k μ j i s).map ψ.toRingHom) : φ = ψ := by
  simp only [squarePoly, Polynomial.map_map] at h₀ h₁ h₂ h₃ h₄
  refine algHom_ext (squareHom_ext h₀ h₁ h₂ h₃ h₄) (MvPolynomial.algHom_ext fun y ↦ ?_)
  have h := congr(($(h₅ _ y.2.1 y.2.2)).coeff y.1.2)
  rwa [coeff_map, coeff_map, otherPoly, coeff_monicOf_fin, dif_pos y.2] at h

end Ext

end LetterRing

variable {μ j i}

/-- The partitions of the vertices are those of a letter at a level. -/
structure IsLetterWeb (μ : Fin n → ℕ) (j : Fin (n - 1)) (i : ℕ) (K : Fin 3 → Set ℕ) : Prop where
  start : K 0 = colourStarts μ
  middle : K 1 = colourStarts (levelColours μ j i)
  last : K 2 = colourStarts (μ ∘ adjSwap n j)
  le_lo : i ≤ μ (lo n j)
  le_hi : i ≤ μ (hi n j)

namespace IsLetterWeb

variable {k} {K : Fin 3 → Set ℕ} (hK : IsLetterWeb μ j i K) {hN : ∑ a, μ a = N}
  {hN' : ∑ a, (μ ∘ adjSwap n j) a = N} {hν : ∑ a, levelColours μ j i a = N}

section Partitions

include hK

theorem slot_eq_or (x : Fin N) : cableBlock _ hν x = cableBlock μ hN x ∨
    cableBlock μ hN x = lo n j ∧ cableBlock _ hν x = hi n j :=
  cableBlock_levelColours hN rfl hν hK.le_lo x

theorem slot_eq_or' (x : Fin N) : cableBlock _ hν x = cableBlock _ hN' x ∨
    cableBlock _ hN' x = lo n j ∧ cableBlock _ hν x = hi n j :=
  cableBlock_levelColours hN' levelColours_adjSwap.symm hν
    (hK.le_hi.trans_eq (colour_swap_lo μ j).symm) x

theorem edge_one_eq_iff (x y : Fin N) :
    (openWeb K).edge (1 : Fin 4) x = (openWeb K).edge (1 : Fin 4) y ↔
      cableBlock μ hN x = cableBlock μ hN y ∧ cableBlock _ hν x = cableBlock _ hν y := by
  rw [openWeb.edge_eq_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp [hK.start, hK.middle, ← intervals_colourStarts_eq_iff]

theorem edge_two_eq_iff (x y : Fin N) :
    (openWeb K).edge (2 : Fin 4) x = (openWeb K).edge (2 : Fin 4) y ↔
      cableBlock _ hN' x = cableBlock _ hN' y ∧ cableBlock _ hν x = cableBlock _ hν y := by
  rw [openWeb.edge_eq_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp [hK.middle, hK.last, ← intervals_colourStarts_eq_iff]
  tauto

theorem vertex_one_eq_iff (x y : Fin N) :
    (openWeb K).vertex (1 : Fin 3) x = (openWeb K).vertex (1 : Fin 3) y ↔
      cableBlock _ hν x = cableBlock _ hν y := by
  rw [← intervals_colourStarts_eq_iff, ← hK.middle]
  rfl

end Partitions

variable (hN hN' hν K) in
/-- A homomorphism out of the ring of the web and one out of the bimodule of the crossing send the
monic polynomials of the strands to the same polynomials. -/
structure Agree {B : Type*} [CommRing B] [Algebra k B] (φ : (openWeb (N := N) K).ring k →ₐ[k] B)
    (ψ : LetterRing k μ j i →ₐ[k] B) : Prop where
  left : IsSide (cableBlock μ hN) (cableBlock _ hν) (lo n j) (hi n j)
    (φ.comp ((openWeb K).edgeClass k (1 : Fin 4)))
    ((LetterRing.squarePoly k μ j i .common).map ψ.toRingHom)
    ((LetterRing.squarePoly k μ j i .leftFirst).map ψ.toRingHom)
    ((LetterRing.squarePoly k μ j i .leftSecond).map ψ.toRingHom)
    fun s ↦ (LetterRing.otherPoly k μ j i s).map ψ.toRingHom
  right : IsSide (cableBlock _ hN') (cableBlock _ hν) (lo n j) (hi n j)
    (φ.comp ((openWeb K).edgeClass k (2 : Fin 4)))
    ((LetterRing.squarePoly k μ j i .common).map ψ.toRingHom)
    ((LetterRing.squarePoly k μ j i .rightFirst).map ψ.toRingHom)
    ((LetterRing.squarePoly k μ j i .rightSecond).map ψ.toRingHom)
    fun s ↦ (LetterRing.otherPoly k μ j i s).map ψ.toRingHom

namespace Agree

variable {B B' : Type*} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
  {φ φ' : (openWeb (N := N) K).ring k →ₐ[k] B} {ψ ψ' : LetterRing k μ j i →ₐ[k] B}

theorem comp (h : Agree K hN hN' hν φ ψ) (g : B →ₐ[k] B') :
    Agree K hN hN' hν (g.comp φ) (g.comp ψ) where
  left := (h.left.comp g).congr (Polynomial.map_map ..) (Polynomial.map_map ..)
    (Polynomial.map_map ..) fun _ _ _ ↦ Polynomial.map_map ..
  right := (h.right.comp g).congr (Polynomial.map_map ..) (Polynomial.map_map ..)
    (Polynomial.map_map ..) fun _ _ _ ↦ Polynomial.map_map ..

/-- The homomorphism out of the bimodule is unique. -/
theorem unique (h : Agree K hN hN' hν φ ψ) (h' : Agree K hN hN' hν φ ψ') : ψ = ψ' :=
  LetterRing.algHom_ext_of_polys (h.left.common.unique h'.left.common)
    (h.left.first.unique h'.left.first) (h.left.second.unique h'.left.second)
    (h.right.first.unique h'.right.first) (h.right.second.unique h'.right.second)
    fun s hl hh ↦ (h.left.other s hl hh).unique (h'.left.other s hl hh)

include hK in
/-- The homomorphism out of the ring of the web is unique. -/
theorem unique' [IsDomain k] (h : Agree K hN hN' hν φ ψ) (h' : Agree K hN hN' hν φ' ψ) :
    φ = φ' := by
  let W := openWeb (N := N) K
  have h₁ := h.left.algHom_ext hK.edge_one_eq_iff hK.slot_eq_or h'.left
  have h₂ := h.right.algHom_ext hK.edge_two_eq_iff hK.slot_eq_or' h'.right
  refine Web.ring_hom_ext fun (x : Fin 4) p ↦ ?_
  match x with
  | 0 =>
    have hp := W.edgeClass_left_eq_right (R := k) (0 : Fin 3)
      (blockInvariants_mono (fun _ _ h ↦ openWeb.edge_zero_eq_iff.2 h) p.2)
    exact (congrArg φ hp).trans ((DFunLike.congr_fun h₁ _).trans (congrArg φ' hp).symm)
  | 1 => exact DFunLike.congr_fun h₁ p
  | 2 => exact DFunLike.congr_fun h₂ p
  | 3 =>
    have hp := W.edgeClass_left_eq_right (R := k) (2 : Fin 3)
      (blockInvariants_mono (fun _ _ h ↦ openWeb.edge_last_eq_iff.2 h) p.2)
    exact (congrArg φ hp).symm.trans ((DFunLike.congr_fun h₂ _).trans (congrArg φ' hp))

end Agree

include hK

variable [IsDomain k]

variable (hN hN' hν) in
theorem exists_toLetter : ∃ Φ : (openWeb (N := N) K).ring k →ₐ[k] LetterRing k μ j i,
    Agree K hN hN' hν Φ (.id k _) := by
  let W := openWeb (N := N) K
  let T := LetterRing k μ j i
  have hlh := lo_ne_hi n j
  have hpq (x) := hK.slot_eq_or (hN := hN) (hν := hν) x
  have hpq' (x) := hK.slot_eq_or' (hN' := hN') (hν := hν) x
  have hv (x y) := hK.vertex_one_eq_iff (hν := hν) x y
  have hμ (s) (hl : s ≠ lo n j) (hh : s ≠ hi n j) : (μ ∘ adjSwap n j) s = μ s :=
    congrArg μ (adjSwap_apply_of_ne j hl hh)
  obtain ⟨ψ₁, h₁⟩ := exists_algHom_isSide (k := k) (B := T) (hK.edge_one_eq_iff (hν := hν)) hlh hpq
    (Y := LetterRing.squarePoly k μ j i .common) (A := LetterRing.squarePoly k μ j i .leftFirst)
    (C := LetterRing.squarePoly k μ j i .leftSecond) (F := LetterRing.otherPoly k μ j i)
    (by
      rw [card_cableBlock, levelColours_lo]
      exact (hasTop_squarePoly k _).map _)
    (by
      rw [card_first hlh hpq, card_cableBlock, card_cableBlock, levelColours_lo]
      exact (hasTop_squarePoly k _).map _)
    (by
      rw [card_cableBlock]
      exact (hasTop_squarePoly k _).map _)
    fun s _ _ ↦ by
      rw [card_cableBlock]
      exact hasTop_monicOf _
  obtain ⟨ψ₂, h₂⟩ := exists_algHom_isSide (k := k) (B := T) (hK.edge_two_eq_iff (hν := hν)) hlh hpq'
    (Y := LetterRing.squarePoly k μ j i .common) (A := LetterRing.squarePoly k μ j i .rightFirst)
    (C := LetterRing.squarePoly k μ j i .rightSecond) (F := LetterRing.otherPoly k μ j i)
    (by
      rw [card_cableBlock, levelColours_lo]
      exact (hasTop_squarePoly k _).map _)
    (by
      rw [card_first hlh hpq', card_cableBlock, card_cableBlock, levelColours_lo, colour_swap_lo]
      exact (hasTop_squarePoly k _).map _)
    (by
      rw [card_cableBlock, colour_swap_hi]
      exact (hasTop_squarePoly k _).map _)
    fun s hl hh ↦ by
      rw [card_cableBlock, hμ s hl hh]
      exact hasTop_monicOf _
  have hl := W.vertex_eq_of_left (1 : Fin 3)
  have hr := W.vertex_eq_of_right (1 : Fin 3)
  have h₁₂ : ψ₁.comp (Subalgebra.inclusion (blockInvariants_mono hl)) =
      ψ₂.comp (Subalgebra.inclusion (blockInvariants_mono hr)) := algHom_ext_of_slots hv fun t ↦ by
    have hS (x y : Fin N) (hxy : W.vertex (1 : Fin 3) x = W.vertex (1 : Fin 3) y) :
        x ∈ Finset.univ.filter (cableBlock _ hν · = t) →
          y ∈ Finset.univ.filter (cableBlock _ hν · = t) := by
      simp [(hv x y).1 hxy]
    have h := (h₂.after hlh hpq' t).inclusion hr hS
    rw [← LetterRing.squarePoly_relation] at h
    exact ⟨_, (h₁.after hlh hpq t).inclusion hl hS, h⟩
  have h₀ (x y : Fin N) (h : W.edge (1 : Fin 4) x = W.edge (1 : Fin 4) y) :
      W.edge (0 : Fin 4) x = W.edge (0 : Fin 4) y :=
    openWeb.edge_zero_eq_iff.2 (W.vertex_eq_of_right (0 : Fin 3) x y h)
  have h₃ (x y : Fin N) (h : W.edge (2 : Fin 4) x = W.edge (2 : Fin 4) y) :
      W.edge (3 : Fin 4) x = W.edge (3 : Fin 4) y :=
    openWeb.edge_last_eq_iff.2 (W.vertex_eq_of_left (2 : Fin 3) x y h)
  obtain ⟨Φ, hΦ⟩ := W.exists_algHom (B := T) (fun x : Fin 4 ↦ match x with
      | 0 => ψ₁.comp (Subalgebra.inclusion (blockInvariants_mono h₀))
      | 1 => ψ₁
      | 2 => ψ₂
      | 3 => ψ₂.comp (Subalgebra.inclusion (blockInvariants_mono h₃)))
    fun a : Fin 3 ↦ match a with
      | 0 => fun _ _ _ _ ↦ rfl
      | 1 => fun p _ _ hp ↦ DFunLike.congr_fun h₁₂ ⟨p, hp⟩
      | 2 => fun _ _ _ _ ↦ rfl
  have e₁ : Φ.comp (W.edgeClass k (1 : Fin 4)) = ψ₁ := AlgHom.ext (hΦ (1 : Fin 4))
  have e₂ : Φ.comp (W.edgeClass k (2 : Fin 4)) = ψ₂ := AlgHom.ext (hΦ (2 : Fin 4))
  exact ⟨Φ, e₁ ▸ h₁.comp (.id k T), e₂ ▸ h₂.comp (.id k T)⟩

variable (hN hN' hν) in
omit [IsDomain k] in
theorem exists_fromLetter : ∃ Ψ : LetterRing k μ j i →ₐ[k] (openWeb (N := N) K).ring k,
    Agree (B := (openWeb (N := N) K).ring k) K hN hN' hν (.id k _) Ψ := by
  let W := openWeb (N := N) K
  have hlh := lo_ne_hi n j
  have hpq (x) := hK.slot_eq_or (hN := hN) (hν := hν) x
  have hpq' (x) := hK.slot_eq_or' (hN' := hN') (hν := hν) x
  have hv (x y) := hK.vertex_one_eq_iff (hν := hν) x y
  obtain ⟨Y, A, C, F, h₁⟩ := exists_isSide (B := W.ring k) (l := lo n j) (h := hi n j)
    (W.edgeClass k (1 : Fin 4)) fun x y ↦ (hK.edge_one_eq_iff (hN := hN) (hν := hν) x y).1
  obtain ⟨Y', D, E, F', h₂⟩ := exists_isSide (B := W.ring k) (l := lo n j) (h := hi n j)
    (W.edgeClass k (2 : Fin 4)) fun x y ↦ (hK.edge_two_eq_iff (hN' := hN') (hν := hν) x y).1
  have hl := W.vertex_eq_of_left (1 : Fin 3)
  have hr := W.vertex_eq_of_right (1 : Fin 3)
  have hθ : (W.edgeClass k (1 : Fin 4)).comp (Subalgebra.inclusion (blockInvariants_mono hl)) =
      (W.edgeClass k (2 : Fin 4)).comp (Subalgebra.inclusion (blockInvariants_mono hr)) :=
    W.edgeClass_comp k (1 : Fin 3)
  have key (t : Fin n) := by
    have hS (x y : Fin N) (hxy : W.vertex (1 : Fin 3) x = W.vertex (1 : Fin 3) y) :
        x ∈ Finset.univ.filter (cableBlock _ hν · = t) →
          y ∈ Finset.univ.filter (cableBlock _ hν · = t) := by
      simp [(hv x y).1 hxy]
    exact ((h₁.after hlh hpq t).inclusion hl hS).unique
      (hθ ▸ (h₂.after hlh hpq' t).inclusion hr hS)
  have hY : Y = Y' := by simpa using key (lo n j)
  have hAC : A * C = D * E := by simpa [hlh.symm] using key (hi n j)
  have hF (s) (hl : s ≠ lo n j) (hh : s ≠ hi n j) : F s = F' s := by simpa [hl, hh] using key s
  obtain ⟨φ, p₀, p₁, p₂, p₃, p₄⟩ := exists_squareHom (k := k) (S := W.ring k) (i := i)
    (a := μ (lo n j)) (b := μ (hi n j)) (Y := Y) (A := A) (B := C) (C := D) (D := E)
    (by simpa only [card_cableBlock, levelColours_lo] using h₁.common.hasTop)
    (by simpa only [card_first hlh hpq, card_cableBlock, levelColours_lo] using h₁.first.hasTop)
    (by simpa only [card_cableBlock] using h₁.second.hasTop)
    (by simpa only [card_first hlh hpq', card_cableBlock, levelColours_lo, colour_swap_lo] using
      h₂.first.hasTop)
    (by simpa only [card_cableBlock, colour_swap_hi] using h₂.second.hasTop) hAC
  obtain ⟨Ψ, hΨ, hΨ'⟩ := LetterRing.exists_lift φ fun y ↦ (F y.1.1).coeff y.1.2
  have hP {m : ℕ} (g : Fin m → SquareGen (μ (lo n j)) (μ (hi n j)) i) :
      (LetterRing.squarePoly k μ j i g).map Ψ.toRingHom =
        (squarePoly k _ _ i g).map φ.toRingHom := by
    rw [LetterRing.squarePoly, Polynomial.map_map, ← hΨ]
    rfl
  have hO (s) (hl : s ≠ lo n j) (hh : s ≠ hi n j) :
      F s = (LetterRing.otherPoly k μ j i s).map Ψ.toRingHom := by
    have h := (h₁.other s hl hh).hasTop
    rw [card_cableBlock] at h
    rw [LetterRing.otherPoly, map_monicOf, ← monicOf_coeff h]
    congr 1
    funext r
    rw [dif_pos ⟨hl, hh⟩]
    exact (hΨ' ⟨⟨s, r⟩, hl, hh⟩).symm
  exact ⟨Ψ, h₁.congr (p₀.symm.trans (hP _).symm) (p₁.symm.trans (hP _).symm)
    (p₂.symm.trans (hP _).symm) hO, h₂.congr (hY.symm.trans (p₀.symm.trans (hP _).symm))
      (p₃.symm.trans (hP _).symm) (p₄.symm.trans (hP _).symm) fun s hl hh ↦
        (hF s hl hh).symm.trans (hO s hl hh)⟩

variable (hN hN' hν) in
/-- **The ring of the web of a letter** is the bimodule of the crossing, with further variables. -/
theorem exists_equiv : ∃ Φ : (openWeb (N := N) K).ring k ≃ₐ[k] LetterRing k μ j i,
    Agree K hN hN' hν Φ.toAlgHom (.id k _) := by
  obtain ⟨Φ, hΦ⟩ := hK.exists_toLetter (k := k) hN hN' hν
  obtain ⟨Ψ, hΨ⟩ := hK.exists_fromLetter (k := k) hN hN' hν
  exact ⟨.ofAlgHom Φ Ψ ((hΨ.comp Φ).unique hΦ)
    (Agree.unique' (B := (openWeb (N := N) K).ring k) hK
      (hΦ.comp (B' := (openWeb (N := N) K).ring k) Ψ) hΨ), hΦ⟩

end IsLetterWeb

end WebsterWilliamson
