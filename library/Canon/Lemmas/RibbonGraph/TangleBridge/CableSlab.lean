/-
The class of a diagram without coupons in which a cable passes a block at the bottom.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.AgreeAbove
import Canon.Lemmas.RibbonGraph.TangleBridge.Stack
import Canon.Lemmas.Tangle.Ribbon.SlabSplit
import Canon.Lemmas.Tangle.Ribbon.CablePassFramed
import Canon.Lemmas.Tangle.Ribbon.StackingTangles

/-!
# A cable passing a block at the bottom of a diagram

Two ribbon diagrams without coupons `E` and `E'` have the same ribbons above a height; below
it, `E` consists of vertical ribbons, whereas in `E'` a cable of parallel ribbons passes in
front of a block of vertical ribbons. Then the tangles of `E'` are those of `E` with the tangle
of the cable pass put below, and the class of the tangles of `E'` is a composite: the class of
the word in which the strands of the cable cross over the strands of the block, followed by the
class of the tangles of `E`.

* `TangleB.FramedHom.isClassOf_of_heq`: membership in a class of framed tangles, along an
  equality of classes between different words.
* `RibbonGraphB.Diagram.HasStrands.isComp_braidSlabs`: the class of `E'` as a composite.

The proof cuts the tangle of `E'` at a height between the two
(`TangleB.FramedHom.isComp_of_lower_slab_of_topWord`) and reads the lower part as a cable that
passes a block (`TangleB.FramedHom.Stacking.isClassOf_braidSlabs_of_segment`); its framing is
not the blackboard framing, but it is orthogonal to the ribbons and points to the viewer, so
that it is joined to the blackboard framing by vectors that are not tangent.
-/

open CategoryTheory MonoidalCategory Set Filter Topology

universe v u

noncomputable section

namespace TangleB.FramedHom

/-- A class of framed tangles that is equal, up to a change of its two words, to a class with a
given member has this member. -/
theorem isClassOf_of_heq {u v u' v' : List Bool} {g : FramedHom u v} {g' : FramedHom u' v'}
    (hu : u = u') (hv : v = v') (hg : HEq g g') {a k : ℕ} {X : FramedTangleB a k}
    (h : g'.IsClassOf X) : g.IsClassOf X := by
  subst hu hv
  rw [eq_of_heq hg]
  exact h

end TangleB.FramedHom

namespace RibbonGraphB

open TangleB.RibbonCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

namespace HasStrands

/-- **A cable passing a block at the bottom of a diagram.** Let `E` and `E'` be ribbon diagrams
without coupons, between centred boundaries and with the same top, that have the same graph
`Γ`, without annuli, the ribbons `γ` and `γ'` and the framings `ν` and `ν'`. Suppose that:

* `γ r` and `γ' r` agree near every parameter at which one of them lies at the height `ζ₀` or
  above it, with the same framing vector there;
* below the height `ζ₁` the ribbons of `E` are vertical lines of the plane `x = 1 / 2` with
  the framing vector `(1, 0, 0)`, which points to the viewer;
* below the height `ζ₁` the ribbons of `E'` are nowhere horizontal, and their framing vectors
  are orthogonal to them and have a positive first coordinate;
* up to a height `ζ` between `ζ₀` and `ζ₁`, the points of `E'` are the vertical lines of the
  plane `x = 1 / 2` over the abscissas of `L`, `M` and `R` and a cable, the translates of a
  curve `q` by the offsets of `K`, that starts between the lines of `L` and those of `M`, ends
  between the lines of `M` and those of `R`, and is in front of every line it passes.

Then the class of the tangles of `E'` is a composite of the class of the word in which the
strands of the cable cross over the strands of the block `M`, followed by the class of the
tangles of `E`. The second components of `L`, `K`, `M`, `R` are the signs of the strands; the
curve `q` is given in the coordinates of the box of tangles, in which `(x, y, t)` is the point
`(y, 1 / 2 - x, t)`. -/
theorem isComp_braidSlabs {Γ : RibbonGraphB} {γ ν γ' ν' : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ}
    {A₁ A₂ B : Boundary C} {E : Diagram A₁ B} {E' : Diagram A₂ B}
    (hE : E.HasStrands Γ γ ν) (hE' : E'.HasStrands Γ γ' ν')
    (h0 : E.graph.coupons = 0) (h0' : E'.graph.coupons = 0) (hann : ∀ r, Γ.annular r = false)
    (hA₁ : A₁.IsCentred) (hA₂ : A₂.IsCentred) (hB : B.IsCentred)
    {ζ₀ ζ ζ₁ : ℝ} (hζ₀ : 0 < ζ₀) (h01 : ζ₀ < ζ) (h12 : ζ < ζ₁) (h1 : ζ₁ < 1)
    (hhigh : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ζ₀ ≤ (γ r s).2.2 ∨ ζ₀ ≤ (γ' r s).2.2 →
      γ r =ᶠ[𝓝 s] γ' r ∧ ν r s = ν' r s)
    (hlow : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (γ r s).2.2 < ζ₁ →
      (γ r s).1 = 1 / 2 ∧ (deriv (γ r) s).1 = 0 ∧ (deriv (γ r) s).2.1 = 0 ∧ ν r s = (1, 0, 0))
    (hlow' : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (γ' r s).2.2 < ζ₁ →
      (deriv (γ' r) s).2.2 ≠ 0 ∧ 0 < (ν' r s).1 ∧
        (ν' r s).1 * (deriv (γ' r) s).1 + (ν' r s).2.1 * (deriv (γ' r) s).2.1 +
          (ν' r s).2.2 * (deriv (γ' r) s).2.2 = 0)
    {L K M R : List (ℝ × Bool)} {q : ℝ → ℝ × ℝ}
    (hq : TangleB.IsCablePass 1 ζ (L ++ M ++ R) K q)
    (hcar : ∀ P : ℝ × ℝ × ℝ, P.2.2 ≤ ζ → ((∃ r, ∃ s ∈ Icc (0 : ℝ) 1, γ' r s = P) ↔
      0 ≤ P.2.2 ∧ ((∃ a ∈ L ++ M ++ R, P.1 = 1 / 2 ∧ P.2.1 = a.1) ∨
        ∃ o ∈ K, P.1 = 1 / 2 - (q P.2.2).2 ∧ P.2.1 = (q P.2.2).1 + o.1)))
    (hpe : (q 0).1 < (q ζ).1)
    (hL : ∀ a ∈ L, ∀ o ∈ K, a.1 < (q 0).1 + o.1)
    (hM : ∀ a ∈ M, ∀ o ∈ K, (q 0).1 + o.1 < a.1 ∧ a.1 < (q ζ).1 + o.1)
    (hR : ∀ a ∈ R, ∀ o ∈ K, (q ζ).1 + o.1 < a.1)
    (hbot : A₂.signs =
      L.map Prod.snd ++ (K.map Prod.snd ++ (M.map Prod.snd ++ R.map Prod.snd)))
    (htop : A₁.signs =
      L.map Prod.snd ++ (M.map Prod.snd ++ (K.map Prod.snd ++ R.map Prod.snd)))
    {g : TangleB.FramedHom A₂.signs A₁.signs}
    (hg : HEq g (TangleB.FramedHom.stacking.wordClass
      (braidSlabs (L.map Prod.snd) (K.map Prod.snd) (M.map Prod.snd) (R.map Prod.snd))
      (isPath_braidSlabs _ _ _ _))) :
    g.IsComp (E.tangleClass h0 hA₁ hB) (E'.tangleClass h0' hA₂ hB) := by
  -- the points of the two tangles, with directions and with framing vectors
  have hocT : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
      q ∈ (E'.tangle h0' hA₂ hB).toTangleB.orientedCarrier ↔
        ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ),
          q = (toBox (γ' r s), -toBoxL ((a * outward (Γ.dir r)) • deriv (γ' r) s)) :=
    fun q => hE'.mem_orientedCarrier_tangleVia h0' hA₂ hB _ _
  have hfrT : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q ∈ (E'.tangle h0' hA₂ hB).framing ↔
      ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, q = (toBox (γ' r s), toBoxL (ν' r s)) :=
    fun q => hE'.mem_framing_tangleVia h0' hA₂ hB _ _
  have hocT' : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
      q ∈ (E.tangle h0 hA₁ hB).toTangleB.orientedCarrier ↔
        ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ),
          q = (toBox (γ r s), -toBoxL ((a * outward (Γ.dir r)) • deriv (γ r) s)) :=
    fun q => hE.mem_orientedCarrier_tangleVia h0 hA₁ hB _ _
  have hfrT' : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q ∈ (E.tangle h0 hA₁ hB).framing ↔
      ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, q = (toBox (γ r s), toBoxL (ν r s)) :=
    fun q => hE.mem_framing_tangleVia h0 hA₁ hB _ _
  have hsym : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ζ₀ ≤ (γ' r s).2.2 ∨ ζ₀ ≤ (γ r s).2.2 →
      γ' r =ᶠ[𝓝 s] γ r ∧ ν' r s = ν r s := fun r s hs h =>
    ⟨(hhigh r s hs h.symm).1.symm, (hhigh r s hs h.symm).2.symm⟩
  have hag := fun q hq => hE'.tangleVia_agree hE h0' h0 hA₂ hB hA₁ hB hsym
    E'.graph.arcEquiv E'.graph.circleEquiv E.graph.arcEquiv E.graph.circleEquiv q hq
  refine TangleB.FramedHom.isComp_of_lower_slab_of_topWord (T := E'.tangle h0' hA₂ hB)
    (T' := E.tangle h0 hA₁ hB) rfl rfl (hζ₀.trans h01) h01 h12 (h12.trans h1)
    (fun q hq => (hag q hq).1) (fun q hq => (hag q hq).2) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ((E.isTangle_tangle h0 hA₁ hB).isClassOf h0 hA₁ hB)
    ((E'.isTangle_tangle h0' hA₂ hB).isClassOf h0' hA₂ hB)
  · -- the tangle of `E` below `ζ₁`: vertical strands of the plane `y = 0`
    intro j hj hz
    obtain ⟨r, s, hs, a, -, rfl⟩ := (hocT' j).1 hj
    obtain ⟨e1, e2, e3, -⟩ := hlow r s hs hz
    refine ⟨?_, ?_, ?_⟩
    · show 1 / 2 - (γ r s).1 = 0
      rw [e1, sub_self]
    · show -((a * outward (Γ.dir r)) * (deriv (γ r) s).2.1) = 0
      rw [e3, mul_zero, neg_zero]
    · show -(-((a * outward (Γ.dir r)) * (deriv (γ r) s).1)) = 0
      rw [e2, mul_zero, neg_zero, neg_zero]
  · -- with the framing `(0, -1, 0)`
    intro j hj hz
    obtain ⟨r, s, hs, rfl⟩ := (hfrT' j).1 hj
    obtain ⟨-, -, -, e4⟩ := hlow r s hs hz
    show toBoxL (ν r s) = (0, -1, 0)
    rw [e4]
    simp
  · exact (E'.hasVerticalEnds_tangleVia h0' hA₂ hB _ _).isVerticalAt (Or.inl rfl)
  · obtain ⟨ρ, hρ, H⟩ :=
      (E'.hasBlackboardEnds_tangleVia h0' hA₂ hB E'.graph.arcEquiv
        E'.graph.circleEquiv).exists_pos_forall_mem_framing
    exact ⟨ρ, hρ, fun j hj hlt => H j hj (Or.inl (by linarith [(abs_lt.1 hlt).2]))⟩
  · exact (E'.hasVerticalEnds_tangleVia h0' hA₂ hB _ _).isVerticalAt (Or.inr rfl)
  · obtain ⟨ρ, hρ, H⟩ :=
      (E'.hasBlackboardEnds_tangleVia h0' hA₂ hB E'.graph.arcEquiv
        E'.graph.circleEquiv).exists_pos_forall_mem_framing
    refine ⟨ρ, hρ, fun j hj hlt => H j hj (Or.inr ?_)⟩
    have h2 : |j.1.2.2 - 1| < ρ := hlt
    show (1 : ℝ) - ρ < j.1.2.2
    linarith [(abs_lt.1 h2).1]
  · -- the part of the tangle of `E'` below `ζ`: a cable passing a block
    intro a₁ k₁ X hX hXb hXt hXv
    obtain ⟨hXw, hXh, hXoc, hXfr⟩ := hX
    have hXw' : X.width = 1 := hXw
    have hXh' : X.height = ζ := by rw [hXh, sub_zero]
    have hmem : ∀ p v, (p, v) ∈ X.toTangleB.orientedCarrier ↔
        (∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ),
          (p, v) = (toBox (γ' r s), -toBoxL ((a * outward (Γ.dir r)) • deriv (γ' r) s))) ∧
          p.2.2 ∈ Icc 0 ζ := by
      intro p v
      rw [hXoc p v, hocT, sub_zero, Prod.mk_zero_zero, Prod.mk_zero_zero, add_zero]
    have hmemf : ∀ p n, (p, n) ∈ X.framing ↔
        (∃ r, ∃ s ∈ Icc (0 : ℝ) 1, (p, n) = (toBox (γ' r s), toBoxL (ν' r s))) ∧
          p.2.2 ∈ Icc 0 ζ := by
      intro p n
      rw [hXfr p n, hfrT, sub_zero, Prod.mk_zero_zero, Prod.mk_zero_zero, add_zero]
    refine TangleB.FramedHom.isClassOf_of_heq hbot htop hg ?_
    refine TangleB.FramedHom.Stacking.isClassOf_braidSlabs_of_segment TangleB.FramedHom.stacking
      (X := X) ?_ ?_ (by rw [hXw', hXh']; exact hq) ?_ (by rw [hXh']; exact hpe) hL
      (by rw [hXh']; exact hM) (by rw [hXh']; exact hR) (hXb.trans hbot) (hXt.trans htop)
    · -- the directions are not horizontal
      rintro ⟨p, v⟩ hpv
      obtain ⟨⟨r, s, hs, a, ha, e⟩, hz⟩ := (hmem p v).1 hpv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      obtain ⟨hd, -, -⟩ := hlow' r s hs (lt_of_le_of_lt hz.2 h12)
      right
      show -((a * outward (Γ.dir r)) * (deriv (γ' r) s).2.2) ≠ 0
      exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero ha.ne' (outward_ne_zero _)) hd)
    · -- the framing vectors are joined to the blackboard vector by vectors that are not tangent
      intro p n v hn hv s hs c hc
      obtain ⟨⟨r₁, s₁, hs₁, e₁⟩, hz⟩ := (hmemf p n).1 hn
      obtain ⟨⟨r₂, s₂, hs₂, a, ha, e₂⟩, -⟩ := (hmem p v).1 hv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₁
      obtain ⟨e₃, rfl⟩ := Prod.mk.inj e₂
      have h3 := E'.strand_injective (hE'.ribbon r₁) (hE'.ribbon r₂) s₁ s₂ hs₁ hs₂ (by
        rw [hE'.strand_ribbon, hE'.strand_ribbon]
        exact toBox_injective e₃)
      have hr : r₁ = r₂ := Fin.cast_injective _ h3.1
      subst hr
      have hs12 : s₁ = s₂ := by
        rcases h3.2 with h | ⟨h, -⟩
        · exact h
        · have h4 : E'.graph.annular (hE'.ribbon r₁) = Γ.annular r₁ := annular_cast hE'.1 r₁
          rw [h4, hann] at h
          exact absurd h (by simp)
      subst hs12
      obtain ⟨-, hpos, hperp⟩ := hlow' r₁ s₁ hs₁ (lt_of_le_of_lt hz.2 h12)
      have c1 := congrArg Prod.fst hc
      have c2 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) hc
      have c3 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) hc
      simp only [toBoxL_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, smul_eq_mul] at c1 c2 c3
      have key : (1 - s) * ((ν' r₁ s₁).2.1 ^ 2 + (ν' r₁ s₁).1 ^ 2 + (ν' r₁ s₁).2.2 ^ 2) +
          s * (ν' r₁ s₁).1 = 0 := by
        linear_combination (ν' r₁ s₁).2.1 * c1 - (ν' r₁ s₁).1 * c2 + (ν' r₁ s₁).2.2 * c3 -
          (c * (a * outward (Γ.dir r₁))) * hperp
      have h1 : 0 ≤ (1 - s) * ((ν' r₁ s₁).2.1 ^ 2 + (ν' r₁ s₁).1 ^ 2 + (ν' r₁ s₁).2.2 ^ 2) :=
        mul_nonneg (by linarith [hs.2]) (by positivity)
      rcases hs.1.eq_or_lt with h | h
      · rw [← h] at key
        nlinarith [sq_nonneg (ν' r₁ s₁).2.1, sq_nonneg (ν' r₁ s₁).2.2, sq_pos_of_pos hpos]
      · nlinarith [mul_pos h hpos]
    · -- the points: vertical lines and the cable
      intro P
      rw [← X.toTangleB.image_fst_orientedCarrier]
      constructor
      · rintro ⟨⟨P', v⟩, hPv, rfl⟩
        obtain ⟨⟨r, s, hs, a, ha, e⟩, hz⟩ := (hmem P' v).1 hPv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        refine ⟨by rw [hXh']; exact hz, ?_⟩
        rcases ((hcar (γ' r s) hz.2).1 ⟨r, s, hs, rfl⟩).2 with ⟨b, hb, h1, h2⟩ | ⟨o, ho, h1, h2⟩
        · refine Or.inl ⟨b, hb, h2, ?_⟩
          show 1 / 2 - (γ' r s).1 = 0
          rw [h1, sub_self]
        · refine Or.inr ⟨o, ho, h2, ?_⟩
          show 1 / 2 - (γ' r s).1 = (q (γ' r s).2.2).2
          rw [h1, sub_sub_cancel]
      · rintro ⟨hz, h⟩
        rw [hXh'] at hz
        have hex : ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, γ' r s = ofBox P := by
          refine (hcar (ofBox P) hz.2).2 ⟨hz.1, ?_⟩
          rcases h with ⟨b, hb, h1, h2⟩ | ⟨o, ho, h1, h2⟩
          · refine Or.inl ⟨b, hb, ?_, h1⟩
            show 1 / 2 - P.2.1 = 1 / 2
            rw [h2, sub_zero]
          · refine Or.inr ⟨o, ho, ?_, h1⟩
            show 1 / 2 - P.2.1 = 1 / 2 - (q P.2.2).2
            rw [h2]
        obtain ⟨r, s, hs, e⟩ := hex
        refine ⟨(P, -toBoxL ((1 * outward (Γ.dir r)) • deriv (γ' r) s)),
          (hmem _ _).2 ⟨⟨r, s, hs, 1, one_pos, ?_⟩, hz⟩, rfl⟩
        rw [e, toBox_ofBox]


end HasStrands

end Diagram

end RibbonGraphB
