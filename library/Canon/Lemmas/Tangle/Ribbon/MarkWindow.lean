import Canon.Lemmas.Tangle.Ribbon.MarkSlabClass
import Canon.Lemmas.Tangle.SlabOf

/-!
# The class of the window of a mark

Let a framed tangle carry a mark at a regular point of the height, and let it run in the plane
`y = 0` with vertical directions between two heights below and above the mark. A part of the
tangle between these heights (`FramedTangleB.IsSlabOf`) in which the strand through the marked
point has the multiplicity of the mark as its framing number, while the other strands have the
framing number `0`, has the class of the slabs that the mark reads: the curls of the mark between
the sign words on its left and on its right
(`TangleB.FramedHom.Stacking.exists_isClassOf_wordClass_of_isMarkAt`).

The part consists of vertical strands and its level through the mark has the sign words of the
tangle, so that this is the class of vertical strands one of which is framed with turns
(`TangleB.FramedHom.Stacking.isClassOf_wordClass_twistSlabs_of_vertical`).
-/

open Set Autonomous.WordCat

namespace TangleB

namespace FramedHom

namespace Stacking

variable {a c a' c' : ℕ}

/-- Let a mark of a framed tangle sit at a regular point between two heights between which the
tangle runs in the plane `y = 0` with vertical directions. A part of the tangle between these
heights in which the strand through the marked point has the multiplicity of the mark as its
framing number, the other strands having the framing number `0`, has the class of the slabs of
the mark. -/
theorem exists_isClassOf_wordClass_of_isMarkAt (G : FramedHom.Stacking)
    {T : FramedTangleB a c} {m : Mark a c} {ws : List (Slab RibbonCat.sig)} {p q : ℝ}
    (hm : T.toTangleB.IsMarkAt 0 T.width (m.height T.toTangleB) m ws)
    (hp : p ≤ m.height T.toTangleB) (hq : m.height T.toTangleB ≤ q)
    (hvert : ∀ j ∈ T.toTangleB.orientedCarrier, j.1.2.2 ∈ Icc p q →
      j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0)
    {X : FramedTangleB a' c'} (hX : X.IsSlabOf T p q) {n₀ : Fin a'} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hpt : X.arc n₀ t₀ + (0, 0, p) = T.toTangleB.comp m.comp m.param)
    (hr : ∃ r : ℝ, 0 < r ∧ deriv (X.arc n₀) t₀ = r • deriv (T.toTangleB.comp m.comp) m.param)
    (hk : X.framingNumber n₀ = m.mult) (h0 : ∀ n, n ≠ n₀ → X.framingNumber n = 0) :
    ∃ (u v : List Bool) (hw : IsPath u ws v), (G.wordClass ws hw).IsClassOf X := by
  obtain ⟨-, -, -, -, -, -, -, L, R, hL, hR, rfl⟩ := hm
  obtain ⟨r, hr0, hr⟩ := hr
  have hXv := hX.forall_mem_orientedCarrier hvert
  -- the marked point of the part lies in the plane `y = 0`
  have hy : (X.arc n₀ t₀).2.1 = 0 :=
    (hXv (X.arc n₀ t₀, (1 : ℝ) • deriv (X.arc n₀) t₀)
      (Or.inl ⟨n₀, t₀, ht₀, 1, one_pos, rfl⟩)).1
  have hpt' : X.arc n₀ t₀ =
      ((T.toTangleB.comp m.comp m.param).1, 0, m.height T.toTangleB - p) := by
    unfold Mark.height
    rw [← hpt]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simpa using hy
    · simp
  -- the strand words on the two sides of the mark are read on the part
  have hL' := hX.isStrandWord ⟨hp, hq⟩ hL
  have hR' := hX.isStrandWord ⟨hp, hq⟩ hR
  rw [← hX.1] at hR'
  -- the direction of the marked strand is the same on the part
  have hs : decide ((deriv (X.arc n₀) t₀).2.2 < 0) =
      decide ((deriv (T.toTangleB.comp m.comp) m.param).2.2 < 0) := by
    rw [hr]
    congr 1
    simp [mul_neg_iff, hr0, hr0.le]
  have hcl := G.isClassOf_wordClass_twistSlabs_of_vertical hXv n₀ m.mult hk h0 ht₀ hpt' hL' hR'
  rw [hs] at hcl
  exact ⟨_, _, _, hcl⟩

end Stacking

end FramedHom

end TangleB
