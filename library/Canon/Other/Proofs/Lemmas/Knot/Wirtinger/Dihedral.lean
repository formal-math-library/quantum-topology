import Canon.Other.Proofs.Lemmas.Knot.FoxColouring
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Group
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Dihedral representations of the Wirtinger group of a knot diagram

The generators of the Wirtinger group of a knot diagram are all conjugate. A homomorphism to a
dihedral group therefore sends all of them to reflections, and is then a Fox colouring, or all of
them to one rotation.
-/

noncomputable section

namespace Canon.LinkDiagram

open DihedralGroup

variable {D : LinkDiagram} {G : Type*} [Group G] {g : Fin D.numCrossings × Fin 4 → G}

/-- A labelling is conjugate at the two ends of a passage through a crossing. -/
lemma IsWirtingerLabelling.isConj_opposite (hg : D.IsWirtingerLabelling g)
    (x : Fin D.numCrossings × Fin 4) : IsConj (g x) (g (D.opposite x)) := by
  obtain ⟨c, s⟩ := x
  have h02 : IsConj (g (c, 0)) (g (c, 2)) := by
    rw [hg.lower, isConj_iff]
    cases D.isPositive c
    · exact ⟨(g (c, 1))⁻¹, by simp⟩
    · exact ⟨g (c, 1), by simp⟩
  unfold UnorientedDiagram.opposite
  fin_cases s
  · exact h02
  · show IsConj (g (c, 1)) (g (c, 3))
    rw [hg.upper]
  · exact h02.symm
  · show IsConj (g (c, 3)) (g (c, 1))
    rw [hg.upper]

/-- The slots of a knot diagram with a crossing form one component, and it has no free circle. -/
lemma rel_of_isKnotDiagram (hD : D.IsKnotDiagram) (x y : Fin D.numCrossings × Fin 4) :
    D.numFreeCircles = 0 ∧ generatedSetoid D.edge D.opposite x y := by
  rw [UnorientedDiagram.IsKnotDiagram, UnorientedDiagram.numComponents,
    numClassesUnder_eq_card_quotient D.edge_injective D.opposite_involutive.injective] at hD
  have hpos : 0 < Nat.card (Quotient (generatedSetoid D.edge D.opposite)) :=
    have : Nonempty (Quotient (generatedSetoid D.edge D.opposite)) := ⟨Quotient.mk _ x⟩
    Nat.card_pos
  refine ⟨by omega, Quotient.exact ?_⟩
  exact ((Nat.card_eq_one_iff_unique.1 (by omega)).1).elim _ _

/-- All values of a labelling of a knot diagram are conjugate. -/
lemma IsWirtingerLabelling.isConj (hg : D.IsWirtingerLabelling g) (hD : D.IsKnotDiagram)
    (x y : Fin D.numCrossings × Fin 4) : IsConj (g x) (g y) := by
  induction (rel_of_isKnotDiagram hD x y).2 with
  | rel a b h =>
    rcases h with rfl | rfl
    · rw [hg.edge]
    · exact hg.isConj_opposite a
  | refl a => exact IsConj.refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

variable {p : ℕ}

/-- A Fox colouring gives a labelling by reflections. -/
lemma isWirtingerLabelling_sr {f : Fin D.numCrossings × Fin 4 → ZMod p}
    (hf : D.IsCrossingColouring p f) : D.IsWirtingerLabelling fun x => sr (f x) where
  edge x := congrArg sr (hf.1 x)
  upper c := congrArg sr (hf.2.1 c)
  lower c := by
    cases D.isPositive c <;> simp only [Bool.false_eq_true, if_false, if_true, inv_sr, sr_mul_sr,
      r_mul_sr] <;> exact congrArg sr (by linear_combination -(hf.2.2 c))

/-- A rotation at every edge-end gives a labelling. -/
lemma isWirtingerLabelling_r (a : ZMod p) :
    D.IsWirtingerLabelling fun _ => (r a : DihedralGroup p) where
  edge _ := rfl
  upper _ := rfl
  lower c := by cases D.isPositive c <;> simp

/-- Labellings of a knot diagram in a dihedral group are colourings and single rotations. -/
lemma bijective_labellingOfColouring (hD : D.IsKnotDiagram)
    (x₀ : Fin D.numCrossings × Fin 4) (p : ℕ) :
    Function.Bijective (Sum.elim
      (fun f : {f // D.IsCrossingColouring p f} =>
        (⟨_, isWirtingerLabelling_sr f.2⟩ : {g // D.IsWirtingerLabelling g}))
      fun a : ZMod p => ⟨_, isWirtingerLabelling_r a⟩) := by
  constructor
  · rintro (f | a) (f' | a') h <;> have h' := congrArg Subtype.val h <;> simp at h'
    · exact congrArg Sum.inl (Subtype.ext (funext fun x => sr.inj (congrFun h' x)))
    · exact absurd (congrFun h' x₀) (by simp)
    · exact absurd (congrFun h' x₀) (by simp)
    · exact congrArg Sum.inr (r.inj (congrFun h' x₀))
  rintro ⟨g, hg⟩
  have hconj : ∀ x, ∃ d, g x = d * g x₀ * d⁻¹ := fun x => by
    obtain ⟨d, hd⟩ := isConj_iff.1 (hg.isConj hD x₀ x)
    exact ⟨d, hd.symm⟩
  cases h₀ : g x₀ with
  | sr b =>
    have hall : ∀ x, ∃ a, g x = sr a := fun x => by
      obtain ⟨d, hd⟩ := hconj x
      rw [hd, h₀]
      cases d <;> simp
    choose f hf using hall
    refine ⟨.inl ⟨f, fun x => ?_, fun c => ?_, fun c => ?_⟩, Subtype.ext (funext fun x =>
      (hf x).symm)⟩
    · simpa [hf] using hg.edge x
    · simpa [hf] using hg.upper c
    · have h := hg.lower c
      simp only [hf] at h
      cases hc : D.isPositive c <;> simp [hc] at h <;> linear_combination -h
  | r b =>
    have hall : ∀ x, ∃ a, g x = r a := fun x => by
      obtain ⟨d, hd⟩ := hconj x
      rw [hd, h₀]
      cases d <;> simp
    choose f hf using hall
    have hopp : ∀ x, f (D.opposite x) = f x := by
      rintro ⟨c, s⟩
      have hu := hg.upper c
      have hl := hg.lower c
      simp only [hf, r.injEq] at hu
      cases hc : D.isPositive c <;> simp [hf, hc] at hl <;> fin_cases s <;>
        simp [UnorientedDiagram.opposite, hu, hl]
    have hrel : ∀ x y, generatedSetoid D.edge D.opposite x y → f x = f y := fun x y h => by
      induction h with
      | rel a c h =>
        rcases h with rfl | rfl
        · exact r.inj (by rw [← hf, ← hf, hg.edge])
        · exact (hopp a).symm
      | refl a => rfl
      | symm a c _ ih => exact ih.symm
      | trans a c d _ _ ih ih' => exact ih.trans ih'
    exact ⟨.inr (f x₀), Subtype.ext (funext fun x => by
      simp [hf, hrel x x₀ (rel_of_isKnotDiagram hD x x₀).2])⟩

/-- A knot diagram has as many homomorphisms to the dihedral group of order `2p` as it has Fox
`p`-colourings, and `p` more. -/
theorem card_hom_dihedralGroup (hD : D.IsKnotDiagram) (p : ℕ) [NeZero p] :
    Nat.card (D.WirtingerGroup →* DihedralGroup p) = D.numFoxColourings p + p := by
  rw [Nat.card_congr wirtingerHomEquiv, Nat.card_prod, Nat.card_fun,
    UnorientedDiagram.numFoxColourings_eq,
    Nat.card_fin]
  rcases isEmpty_or_nonempty (Fin D.numCrossings × Fin 4) with he | ⟨⟨x₀⟩⟩
  · have hone : D.numFreeCircles = 1 := by
      rw [UnorientedDiagram.IsKnotDiagram, UnorientedDiagram.numComponents,
        numClassesUnder_eq_card_quotient D.edge_injective D.opposite_involutive.injective] at hD
      simpa using hD
    have : IsEmpty (Fin D.numCrossings) := ⟨fun c => he.false (c, 0)⟩
    have h1 : ∀ g : Fin D.numCrossings × Fin 4 → DihedralGroup p, D.IsWirtingerLabelling g :=
      fun g => ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
    have h2 : ∀ f, D.IsCrossingColouring p f := fun f => ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv h1), Nat.card_congr (Equiv.subtypeUnivEquiv h2)]
    rw [hone, DihedralGroup.nat_card]
    simp [two_mul]
  · rw [(rel_of_isKnotDiagram hD x₀ x₀).1,
      ← Nat.card_eq_of_bijective _ (bijective_labellingOfColouring hD x₀ p), Nat.card_sum]
    simp

/-- The permutation of three points given by an element of the dihedral group of order six. -/
def toPermThree : DihedralGroup 3 →* Equiv.Perm (Fin 3) where
  toFun
    | r i => Equiv.addRight i
    | sr i => (Equiv.neg (ZMod 3)).trans (Equiv.addRight (-i))
  map_one' := by decide
  map_mul' := by decide

/-- The symmetric group on three letters is the dihedral group of order six. -/
def permThreeEquiv : Equiv.Perm (Fin 3) ≃* DihedralGroup 3 :=
  (MulEquiv.ofBijective toPermThree ((Fintype.bijective_iff_injective_and_card _).2
    ⟨by decide, by rw [DihedralGroup.card, Fintype.card_perm, Fintype.card_fin]; rfl⟩)).symm

/-- A knot diagram has as many homomorphisms to the symmetric group on three letters as Fox
three-colourings, and three more. -/
theorem card_hom_perm_three (hD : D.IsKnotDiagram) :
    Nat.card (D.WirtingerGroup →* Equiv.Perm (Fin 3)) = D.numFoxColourings 3 + 3 := by
  rw [← card_hom_dihedralGroup hD 3]
  exact Nat.card_congr
    { toFun := fun φ => permThreeEquiv.toMonoidHom.comp φ
      invFun := fun φ => permThreeEquiv.symm.toMonoidHom.comp φ
      left_inv := fun φ => by ext; simp
      right_inv := fun φ => by ext; simp }

end Canon.LinkDiagram
