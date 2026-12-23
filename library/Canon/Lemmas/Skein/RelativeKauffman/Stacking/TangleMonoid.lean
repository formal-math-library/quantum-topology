/-
The monoid of the tangles of the cylinder under stacking.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Main
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.StackIsotopy

/-!
# The monoid of tangles

The isotopy classes of the tangles of the cylinder with given framed ends, the lower ends under the
upper ones, are a monoid under stacking.

## Main result

* `Skein.existsUnique_monoid_isStacking`: **the monoid of tangles**.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open RelKauffmanCylinder

variable {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Two tangles that respect the directions of the framed points have the same class exactly when
they are isotopic. -/
theorem directedRelLinkClass_mk_eq_iff {L L' : DirectedRelLink 𝓘(ℝ, E3) cyl ξ} :
    (Quot.mk _ L : DirectedRelLinkClass 𝓘(ℝ, E3) cyl ξ) = Quot.mk _ L' ↔
      RelIsotopic 𝓘(ℝ, E3) cyl ξ ⟨L.1, L.2.1⟩ ⟨L'.1, L'.2.1⟩ := by
  have h : Equivalence fun L L' : DirectedRelLink 𝓘(ℝ, E3) cyl ξ =>
      RelIsotopic 𝓘(ℝ, E3) cyl ξ ⟨L.1, L.2.1⟩ ⟨L'.1, L'.2.1⟩ :=
    ⟨fun _ => .refl _, .symm _ _, .trans _ _ _⟩
  exact ⟨fun h' => h.eqvGen_iff.1 (Quot.eqvGen_exact h'), fun h' => Quot.sound h'⟩

/-- **The monoid of tangles.**  Let framed points of the cylinder lie on the top line and on the
bottom line, those on the bottom under those on the top.  The isotopy classes of the tangles with
these ends have exactly one structure of a monoid for which the class of a stack of two tangles is
the product of their classes.  Its unit is the class of the straight ribbons. -/
theorem existsUnique_monoid_isStacking (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hline : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 = 0 ∧ |ξ i t 1| = 1 ∧ 0 < ξ i t 2 ∧ ξ i t 2 < 1)
    (hmirror : ∀ i, ∃ i', ∀ t ∈ Icc (-1 : ℝ) 1, ξ i' t = !₂[0, -ξ i (-t) 1, ξ i (-t) 2]) :
    ∃! M : Monoid (DirectedRelLinkClass 𝓘(ℝ, E3) cyl ξ),
      (∀ L₁ L₂ L : DirectedRelLink 𝓘(ℝ, E3) cyl ξ, IsStacking ξ ξ L₁.1 L₂.1 L.1 →
        M.mul (Quot.mk _ L₁) (Quot.mk _ L₂) = Quot.mk _ L) ∧
      ∀ L : DirectedRelLink 𝓘(ℝ, E3) cyl ξ,
        L.1 = {p | ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 2, p = chordPoint s (ξ i t)} →
          M.one = Quot.mk _ L := by
  have hp : IsStackPts ξ := isStackPts_of_mirror hξ
    (fun i t ht => by rw [(hline i t ht).1, ← sq_abs (ξ i t 1), (hline i t ht).2.1]; norm_num)
    (fun i t ht => ⟨(hline i t ht).1, (hline i t ht).2.2⟩) hmirror
  let Straight (L : Set E3) : Prop := ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d L
  have hdir {L : Set E3} (h : Straight L) : IsDirectedRelLink 𝓘(ℝ, E3) cyl ξ L :=
    h.choose_spec.2.isDirectedRelLink h.choose_spec.1
  let c {L : Set E3} (h : Straight L) : DirectedRelLinkClass 𝓘(ℝ, E3) cyl ξ := Quot.mk _ ⟨L, hdir h⟩
  -- every class has a straight member
  have hex (x : DirectedRelLinkClass 𝓘(ℝ, E3) cyl ξ) :
      ∃ (L : Set E3) (h : Straight L), c h = x := by
    obtain ⟨L⟩ := x
    obtain ⟨d, L', hd, hs, hiso⟩ := hp.exists_isStraightLink L.2.2
    exact ⟨L', ⟨d, hd, hs⟩, (directedRelLinkClass_mk_eq_iff.2 (((isMadeTransverse
      (Manifold.Orientation.euclidean 3) hξ).isotopic_iff L ⟨L', hdir ⟨d, hd, hs⟩⟩).2
        (Relation.EqvGen.rel _ _ hiso))).symm⟩
  have hst {L₁ L₂ : Set E3} (h₁ : Straight L₁) (h₂ : Straight L₂) : Straight (stackSet L₁ L₂) :=
    isStraightLink_stackSet hp h₁.choose_spec.2 h₂.choose_spec.2 h₁.choose_spec.1 h₂.choose_spec.1
  have hone : Straight (straightSet ξ) := ⟨1 / 4, by norm_num, isStraightLink_straightSet hp⟩
  choose r hr hrc using id hex
  let m (x y : DirectedRelLinkClass 𝓘(ℝ, E3) cyl ξ) : DirectedRelLinkClass 𝓘(ℝ, E3) cyl ξ :=
    c (hst (hr x) (hr y))
  have hm {L₁ L₂ : Set E3} (h₁ : Straight L₁) (h₂ : Straight L₂) :
      m (c h₁) (c h₂) = c (hst h₁ h₂) :=
    directedRelLinkClass_mk_eq_iff.2 (hp.relIsotopic_stackSet (hr _) (hr _) h₁ h₂ (hdir (hr _)).1
      (hdir (hr _)).1 (hdir h₁).1 (hdir h₂).1 (directedRelLinkClass_mk_eq_iff.1 (hrc (c h₁)))
        (directedRelLinkClass_mk_eq_iff.1 (hrc (c h₂))) _ _)
  have hiso {L L' : Set E3} (h : Straight L) (h' : Straight L')
      (hi : Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L L') : c h = c h' :=
    directedRelLinkClass_mk_eq_iff.2 ((hp.relIsotopic_iff h h' (hdir h).1 (hdir h').1
      h.choose_spec.2.isRelLink h'.choose_spec.2.isRelLink).2 (Relation.EqvGen.rel _ _ hi))
  let M : Monoid (DirectedRelLinkClass 𝓘(ℝ, E3) cyl ξ) :=
    { mul := m
      one := c hone
      mul_assoc := fun x y z => by
        obtain ⟨X, hX, rfl⟩ := hex x
        obtain ⟨Y, hY, rfl⟩ := hex y
        obtain ⟨Z, hZ, rfl⟩ := hex z
        change m (m (c hX) (c hY)) (c hZ) = m (c hX) (m (c hY) (c hZ))
        rw [hm hX hY, hm hY hZ, hm (hst hX hY) hZ, hm hX (hst hY hZ)]
        have h₁ := hst hX (hst hY hZ)
        have h₂ := hst (hst hX hY) hZ
        exact (hiso h₁ h₂ (relBandIsotopic_stackSet_assoc hp hX hY hZ h₁.choose_spec.2.isRelLink
          h₂.choose_spec.2.isRelLink)).symm
      one_mul := fun x => by
        obtain ⟨X, hX, rfl⟩ := hex x
        have h := hst hone hX
        exact (hm hone hX).trans (hiso h hX
          (relBandIsotopic_stackSet_straightSet_left hp hX h.choose_spec.2.isRelLink))
      mul_one := fun x => by
        obtain ⟨X, hX, rfl⟩ := hex x
        have h := hst hX hone
        exact (hm hX hone).trans (hiso h hX
          (relBandIsotopic_stackSet_straightSet_right hp hX h.choose_spec.2.isRelLink)) }
  refine ⟨M, ⟨?_, fun L hL => congrArg (Quot.mk _) (Subtype.ext hL.symm)⟩, fun M' hM' => ?_⟩
  · rintro ⟨L₁, _⟩ ⟨L₂, _⟩ ⟨_, _⟩ ⟨-, -, -, -, -, -, h₁, h₂, -, rfl⟩
    exact hm h₁ h₂
  · refine Monoid.ext (funext fun x => funext fun y => ?_)
    have h1 := hM'.1 ⟨_, hdir (hr x)⟩ ⟨_, hdir (hr y)⟩ ⟨_, hdir (hst (hr x) (hr y))⟩
      (isStacking_of_isStraightLink hp (hr x).choose_spec.1 (hr y).choose_spec.1
        (hr x).choose_spec.2 (hr y).choose_spec.2)
    exact (congrArg₂ M'.mul (hrc x) (hrc y)).symm.trans h1

end Skein

end
