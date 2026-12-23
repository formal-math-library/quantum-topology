import Canon.Lemmas.LanglandsTheory.LoopFamilies.SectionImages
import Canon.Lemmas.MainEquivalence.Isogeny.InducedLoops

/-!
# Moves of a chain that come from another group

Let a homomorphism of groups and a chain of modifications for the second one be given.  A node of
the chain is reached from a given section when it has a section to which the move from the given one
comes from the first group.  If points of the second group over its disc come from the first one, up
to points that commute with its image, such moves lead on to further nodes, and from one end of a
part that is induced by a chain of the first group to the other.

## Main definitions and results

* `MainEquivalence.IsReached`: nodes to which moves from the first group lead.
* `MainEquivalence.SplitsPoints`: points come from the first group up to points that commute.
* `MainEquivalence.IsReached.trans`: such moves compose.
* `MainEquivalence.IsReached.step`: the moves along an induced part of the chain.
-/

noncomputable section

universe u w

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement
open SatakeTheory.MainEquivalence (isogenyHom)
open LanglandsTheory.ChainMoves LanglandsTheory.LoopFamilies
open scoped MonObj

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] (φ : H₂ →ₐc[k] H₁) {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A : ChainPoint.{u, w} X (hopfGroup k H₂)} {l n m M N : ChainNode A.operation}

/-- A node has a section to which the move from a given one comes from the first group. -/
def IsReached (hl : l ≤ N) {r : Disc A l ⟶ (A.torsor l).tot} (hr : r ≫ (A.torsor l).proj = 𝟙 _)
    (n : ChainNode A.operation) : Prop :=
  ∃ (hn : n ≤ N) (s : Disc A n ⟶ (A.torsor n).tot) (hs : s ≫ (A.torsor n).proj = 𝟙 _)
    (b : Disc A N ⟶ hopfGroup k H₁), IsMove hl hn hr hs (b ≫ isogenyHom φ)

/-- The node of the section is reached. -/
theorem isReached_self (hl : l ≤ N) {r : Disc A l ⟶ (A.torsor l).tot}
    (hr : r ≫ (A.torsor l).proj = 𝟙 _) : IsReached φ hl hr l := by
  have := BorelTorus.isMonHom_algHomEquivSpec φ
  refine ⟨hl, r, hr, 1, ?_⟩
  rw [MonObj.one_comp]
  exact isMove_one hl hr

/-- On a smaller disc the points over the disc of one node are products of points of the first group
and of points over the disc of another node that commute with its image. -/
def SplitsPoints (hn : n ≤ M) (hm : m ≤ M) : Prop :=
  ∀ a : Disc A n ⟶ hopfGroup k H₂, ∃ (b : Disc A n ⟶ hopfGroup k H₁)
    (z : Disc A m ⟶ hopfGroup k H₂),
    (discMap hn ≫ b ≫ isogenyHom φ) * (discMap hm ≫ z) = discMap hn ≫ a ∧
      ∀ c : Disc A M ⟶ hopfGroup k H₁, Commute (discMap hm ≫ z) (c ≫ isogenyHom φ)

variable {φ} {hl : l ≤ N} {r : Disc A l ⟶ (A.torsor l).tot} {hr : r ≫ (A.torsor l).proj = 𝟙 _}

/-- **Moves from the first group lead on** from a node that is reached. -/
theorem IsReached.trans (h : IsReached φ hl hr n) (hM : M ≤ N) {hn : n ≤ M} {hm : m ≤ M}
    (hφ : SplitsPoints φ hn hm) {s : Disc A n ⟶ (A.torsor n).tot}
    {hs : s ≫ (A.torsor n).proj = 𝟙 _} {t : Disc A m ⟶ (A.torsor m).tot}
    {ht : t ≫ (A.torsor m).proj = 𝟙 _} {b : Disc A M ⟶ hopfGroup k H₁}
    (hb : IsMove hn hm hs ht (b ≫ isogenyHom φ)) : IsReached φ hl hr m := by
  obtain ⟨hn', s₀, hs₀, b₀, h₀⟩ := h
  obtain ⟨a, ha, -⟩ := existsUnique_isMove (le_refl n) (le_refl n) hs₀ hs
  obtain ⟨c, z, hz, hc⟩ := hφ a
  have := BorelTorus.isMonHom_algHomEquivSpec φ
  refine ⟨hm.trans hM, _, act_proj_eq_id m ht z⁻¹, b₀ * (discMap hM ≫ ((discMap hn ≫ c) * b)), ?_⟩
  have h₁ := ((ha.restrict hn).trans hb).act_right z⁻¹
  have e : (discMap hn ≫ a) * (b ≫ isogenyHom φ) * (discMap hm ≫ z⁻¹) =
      ((discMap hn ≫ c) * b) ≫ isogenyHom φ := by
    rw [← hz, mul_assoc, mul_assoc, ← mul_assoc (discMap hm ≫ z), (hc b).eq, GrpObj.comp_inv,
      mul_assoc, mul_inv_cancel, mul_one, MonObj.mul_comp, Category.assoc]
  rw [MonObj.mul_comp, Category.assoc, ← e]
  exact h₀.trans (h₁.restrict hM)

/-- Moves between equal sections. -/
theorem isMove_congr {hn : n ≤ M} {hm : m ≤ M} {s s' : Disc A n ⟶ (A.torsor n).tot} (e : s = s')
    {hs : s ≫ (A.torsor n).proj = 𝟙 _} {hs' : s' ≫ (A.torsor n).proj = 𝟙 _}
    {t t' : Disc A m ⟶ (A.torsor m).tot} (e' : t = t') {ht : t ≫ (A.torsor m).proj = 𝟙 _}
    {ht' : t' ≫ (A.torsor m).proj = 𝟙 _} {c : Disc A M ⟶ hopfGroup k H₂}
    (h : IsMove hn hm hs ht c) : IsMove hn hm hs' ht' c := by
  subst e e'
  exact h

/-- **The nodes of an induced part are reached** if one of them is. -/
theorem IsReached.step {F : ChainPoint.{u, w} X (hopfGroup k H₁)} {T : InducedBundles φ F}
    (f : ChainPoint.Hom A T.chain) [IsIso f.map] {c c' P : ChainNode F.operation} (hc : c ≤ P)
    (hc' : c' ≤ P) (hP : P.lift f.operation ≤ N)
    (hφ : SplitsPoints (A := A) φ (ChainNode.lift_monotone f.operation hc)
      (ChainNode.lift_monotone f.operation hc'))
    {s : Disc F c ⟶ (F.torsor c).tot} (hs : s ≫ (F.torsor c).proj = 𝟙 _)
    {s' : Disc F c' ⟶ (F.torsor c').tot} (hs' : s' ≫ (F.torsor c').proj = 𝟙 _)
    (h : IsReached φ hl hr (c.lift f.operation)) : IsReached φ hl hr (c'.lift f.operation) := by
  obtain ⟨b, hb, -⟩ := existsUnique_isMove hc hc' hs hs'
  obtain ⟨t, ht, et⟩ := exists_imageSection_eq f (m := c) rfl _ (T.section_proj hs)
  obtain ⟨t', ht', et'⟩ := exists_imageSection_eq f (m := c') rfl _ (T.section_proj hs')
  have hn := ChainNode.lift_monotone f.operation hc
  have hm := ChainNode.lift_monotone f.operation hc'
  obtain ⟨d, hd, -⟩ := existsUnique_isMove hn hm ht ht'
  have := isIso_imageMap f (m := P) rfl
  have e := (isMove_congr et et' (isMove_image f (hm₀ := hc) (hm₁ := hc') (le_refl _) (le_refl _)
    (le_refl (P.lift f.operation)) hd)).unique (T.isMove hb)
  refine h.trans hP hφ (b := inv (imageMap f (le_refl (P.lift f.operation))) ≫ b) (hs := ht)
    (ht := ht') ?_
  rwa [Category.assoc, ← e, IsIso.inv_hom_id_assoc]

end MainEquivalence
