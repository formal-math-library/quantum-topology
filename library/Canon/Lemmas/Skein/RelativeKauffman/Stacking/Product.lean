/-
The relative Kauffman skein module of the cylinder: the stacking product.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Basic
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.QuotientModule
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Isotopies
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.StackRelations
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.StraightStack
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Unit

/-!
# The stacking product

For framed points that can be stacked, the relative Kauffman skein module of the cylinder,
divided by the relations removing a trivial component, carries a bilinear product whose value
on the classes of two straight links is the class of their stack.  It is associative, and the
class of the straight link of the framed points is a two-sided unit.

The product is built from the geometric facts on straight links and their stacks: every relative
link is isotopic to a straight one (`IsStackPts.exists_isStraightLink`), straight links in one
isotopy class are joined by families of straight links
(`IsStackPts.exists_eqvGen_straightStep`), every relation is isotopic to one between straight
links, stacks of straight links are straight links (`isStraightLink_stackSet`), and stacking
carries families of straight links to isotopies and relations between straight links to
relations.  So the class of the stack of straight representatives is a function of two isotopy
classes which satisfies the relations in each variable, and the universal property of the
module, used in each variable, makes it a bilinear map.  Associativity and the unit hold on
classes of straight links by the isotopies of `relBandIsotopic_stackSet_assoc`,
`relBandIsotopic_stackSet_straightSet_left` and `relBandIsotopic_stackSet_straightSet_right`.

## Main definitions and results

* `Skein.RelKauffmanCylinder.setClass o a x ξ S`: the class of a set that is a relative link.
* `Skein.RelKauffmanCylinder.exists_stackClass`: the class of the stack as a function of two
  isotopy classes.
* `Skein.RelKauffmanCylinder.exists_stackingProduct`: the product, associative and unital.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-! ## Straight links and relations -/

section Straight

variable {o : Manifold.Orientation 𝓘(ℝ, E3) E3} {k : ℕ} {ξ : Fin k → ℝ → E3}

/-- The four links of a Kauffman quadruple of straight links are straight links. -/
theorem IsStraightQuadruple.isStraightLink {d : ℝ} {Lp Lm L0 Li : Set E3}
    (h : IsStraightQuadruple o ξ d Lp Lm L0 Li) :
    IsStraightLink ξ d Lp ∧ IsStraightLink ξ d Lm ∧ IsStraightLink ξ d L0 ∧
      IsStraightLink ξ d Li := by
  obtain ⟨h0, hi, φ, -, -, ⟨n, m, b, a, hpar, hs, hLp, -⟩, ⟨n', m', b', a', hpar', hs', hLm, -⟩,
    -⟩ := h
  exact ⟨⟨n, m, b, a, hpar, hs, hLp⟩, ⟨n', m', b', a', hpar', hs', hLm⟩, h0, hi⟩

/-- The two links of a twist of the framing of straight links are straight links. -/
theorem IsStraightTwist.isStraightLink {d : ℝ} {L L' : Set E3} (h : IsStraightTwist o ξ d L L') :
    IsStraightLink ξ d L ∧ IsStraightLink ξ d L' := by
  obtain ⟨h', φ, -, -, ⟨n, m, b, a, hpar, hs, hL, -⟩, -⟩ := h
  exact ⟨⟨n, m, b, a, hpar, hs, hL⟩, h'⟩

/-- The four links of a Kauffman quadruple are relative links. -/
theorem isRelLink_of_isRelKauffmanQuadruple {Lp Lm L0 Li : Set E3}
    (h : Directed.IsRelKauffmanQuadruple o cyl ξ Lp Lm L0 Li) :
    Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ Lp ∧ Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ Lm ∧
      Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L0 ∧ Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ Li := by
  obtain ⟨h0, hi, φ, -, -, ⟨n, m, b, a, hpar, hLp, -⟩, ⟨n', m', b', a', hpar', hLm, -⟩, -⟩ := h
  exact ⟨⟨n, m, b, a, hpar, hLp⟩, ⟨n', m', b', a', hpar', hLm⟩, h0, hi⟩

/-- The two links of a twist of the framing are relative links. -/
theorem isRelLink_of_isRelFramingTwist {L L' : Set E3}
    (h : Directed.IsRelFramingTwist o cyl ξ L L') :
    Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L ∧ Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L' := by
  obtain ⟨h', φ, -, -, ⟨n, m, b, a, hpar, hL, -⟩, -⟩ := h
  exact ⟨⟨n, m, b, a, hpar, hL⟩, h'⟩

/-- The two ends of an isotopy of relative links are relative links. -/
theorem isRelLink_of_relBandIsotopic {L L' : Set E3}
    (h : Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L L') :
    Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L ∧ Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L' := by
  obtain ⟨n, m, b, a, -, -, hpar, hL, hL'⟩ := h
  exact ⟨⟨n, m, b 0, a 0, hpar 0 ⟨le_rfl, zero_le_one⟩, hL⟩,
    ⟨n, m, b 1, a 1, hpar 1 ⟨zero_le_one, le_rfl⟩, hL'⟩⟩

end Straight

/-! ## The class of a set -/

section Class

variable (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {R : Type*} [CommRing R] (a x : Rˣ) {k : ℕ}
  (ξ : Fin k → ℝ → E3)

open Classical in
/-- The class of a set in the quotient module: the class of the relative link, if the set is a
relative link of the cylinder, and zero otherwise. -/
def setClass (S : Set E3) : Directed.RelKauffmanSkeinModule o cyl ξ R a x ⧸
    Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x :=
  if h : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ S then qmk o ξ a x ⟨S, h⟩ else 0

variable {ξ}

/-- The class of a set that is a relative link. -/
theorem setClass_eq {S : Set E3} (h : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ S) :
    setClass o a x ξ S = qmk o ξ a x ⟨S, h⟩ :=
  dif_pos h

/-- Isotopic sets have the same class. -/
theorem setClass_eq_of_relBandIsotopic {S S' : Set E3}
    (h : Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ S S') :
    setClass o a x ξ S = setClass o a x ξ S' := by
  obtain ⟨h1, h2⟩ := isRelLink_of_relBandIsotopic h
  rw [setClass_eq o a x h1, setClass_eq o a x h2]
  exact qmk_eq_of_relIsotopic o a x (Relation.EqvGen.rel (⟨S, h1⟩ : Directed.RelLink 𝓘(ℝ, E3) cyl ξ)
    ⟨S', h2⟩ h)

/-- The Kauffman skein relation for the classes of sets. -/
theorem setClass_quadruple {Sp Sm S0 Si : Set E3}
    (h : Directed.IsRelKauffmanQuadruple o cyl ξ Sp Sm S0 Si) :
    setClass o a x ξ Sp + setClass o a x ξ Sm =
      (x : R) • (setClass o a x ξ S0 + setClass o a x ξ Si) := by
  obtain ⟨hp, hm, h0, hi⟩ := isRelLink_of_isRelKauffmanQuadruple h
  rw [setClass_eq o a x hp, setClass_eq o a x hm, setClass_eq o a x h0, setClass_eq o a x hi]
  exact qmk_quadruple o a x (Lp := ⟨Sp, hp⟩) (Lm := ⟨Sm, hm⟩) (L0 := ⟨S0, h0⟩) (Li := ⟨Si, hi⟩) h

/-- The framing relation for the classes of sets. -/
theorem setClass_twist {S S' : Set E3} (h : Directed.IsRelFramingTwist o cyl ξ S S') :
    setClass o a x ξ S' = (a : R) • setClass o a x ξ S := by
  obtain ⟨h1, h2⟩ := isRelLink_of_isRelFramingTwist h
  rw [setClass_eq o a x h1, setClass_eq o a x h2]
  exact qmk_framingTwist o a x (L := ⟨S, h1⟩) (L' := ⟨S', h2⟩) h

/-- The relation removing a trivial component for the classes of sets. -/
theorem setClass_trivialUnion {S S' : Set E3} (h : Directed.IsRelTrivialUnion o cyl ξ S S') :
    setClass o a x ξ S' =
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • setClass o a x ξ S := by
  rw [setClass_eq o a x h.1, setClass_eq o a x h.2.1]
  exact qmk_trivialUnion o a x (L := ⟨S, h.1⟩) (L' := ⟨S', h.2.1⟩) h

end Class

/-! ## The class of the stack as a function of two isotopy classes -/

section Product

variable (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {R : Type*} [CommRing R] (a x : Rˣ) {k : ℕ}
  {ξ : Fin k → ℝ → E3}

/-- **The class of the stack of straight representatives.**  There is a function of two isotopy
classes of relative links whose value at the classes of two straight links is the class of their
stack.  More generally its value at the classes of two links that are isotopic to straight links
is the class of the stack of these. -/
theorem exists_stackClass (hξ : IsStackPts ξ) :
    ∃ B : Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ → Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ →
        (Directed.RelKauffmanSkeinModule o cyl ξ R a x ⧸
          Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x),
      ∀ (L₁ L₂ : Directed.RelLink 𝓘(ℝ, E3) cyl ξ) (K₁ K₂ : Set E3) (d₁ d₂ : ℝ), 0 < d₁ → 0 < d₂ →
        IsStraightLink ξ d₁ K₁ → IsStraightLink ξ d₂ K₂ →
        Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L₁.1 K₁ →
        Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L₂.1 K₂ →
        B (Quot.mk _ L₁) (Quot.mk _ L₂) = setClass o a x ξ (stackSet K₁ K₂) := by
  classical
  -- a straight link in every class
  have hex : ∀ c : Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ, ∃ K : Directed.RelLink 𝓘(ℝ, E3) cyl ξ,
      (∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d K.1) ∧ Quot.mk _ K = c := by
    intro c
    induction c using Quot.inductionOn with
    | h L =>
      obtain ⟨d, L', hd, hL', hiso⟩ := hξ.exists_isStraightLink L.2
      exact ⟨⟨L', hL'.isRelLink⟩, ⟨d, hd, hL'⟩,
        (Quot.sound (Relation.EqvGen.rel L ⟨L', hL'.isRelLink⟩ hiso)).symm⟩
  choose rep hrep hrepc using hex
  -- the class of the stack is constant along chains of families, in each variable
  have hleft : ∀ d : ℝ, 0 < d → ∀ S S' : Set E3, Relation.EqvGen (StraightStep ξ d) S S' →
      ∀ (d' : ℝ) (K : Set E3), 0 < d' → IsStraightLink ξ d' K →
      setClass o a x ξ (stackSet S K) = setClass o a x ξ (stackSet S' K) := by
    intro d hd S S' hchain d' K hd' hK
    induction hchain with
    | rel S S' h =>
      exact setClass_eq_of_relBandIsotopic o a x (relBandIsotopic_stackSet_left hξ hd hd' h hK)
    | refl S => rfl
    | symm S S' _ ih => exact ih.symm
    | trans S S' S'' _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hright : ∀ d : ℝ, 0 < d → ∀ S S' : Set E3, Relation.EqvGen (StraightStep ξ d) S S' →
      ∀ (d' : ℝ) (K : Set E3), 0 < d' → IsStraightLink ξ d' K →
      setClass o a x ξ (stackSet K S) = setClass o a x ξ (stackSet K S') := by
    intro d hd S S' hchain d' K hd' hK
    induction hchain with
    | rel S S' h =>
      exact setClass_eq_of_relBandIsotopic o a x (relBandIsotopic_stackSet_right hξ hd hd' h hK)
    | refl S => rfl
    | symm S S' _ ih => exact ih.symm
    | trans S S' S'' _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine ⟨fun c₁ c₂ => setClass o a x ξ (stackSet (rep c₁).1 (rep c₂).1),
    fun L₁ L₂ K₁ K₂ d₁ d₂ hd₁ hd₂ hK₁ hK₂ i₁ i₂ => ?_⟩
  obtain ⟨e₁, he₁, hr₁⟩ := hrep (Quot.mk _ L₁)
  obtain ⟨e₂, he₂, hr₂⟩ := hrep (Quot.mk _ L₂)
  have q₁ : (Quot.mk _ (rep (Quot.mk _ L₁)) : Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ) =
      Quot.mk _ (⟨K₁, hK₁.isRelLink⟩ : Directed.RelLink 𝓘(ℝ, E3) cyl ξ) :=
    (hrepc _).trans (Quot.sound (Relation.EqvGen.rel L₁ ⟨K₁, hK₁.isRelLink⟩ i₁))
  have q₂ : (Quot.mk _ (rep (Quot.mk _ L₂)) : Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ) =
      Quot.mk _ (⟨K₂, hK₂.isRelLink⟩ : Directed.RelLink 𝓘(ℝ, E3) cyl ξ) :=
    (hrepc _).trans (Quot.sound (Relation.EqvGen.rel L₂ ⟨K₂, hK₂.isRelLink⟩ i₂))
  obtain ⟨δ₁, hδ₁, c₁⟩ :=
    hξ.exists_eqvGen_straightStep (L' := ⟨K₁, hK₁.isRelLink⟩) he₁ hd₁ hr₁ hK₁ q₁
  obtain ⟨δ₂, hδ₂, c₂⟩ :=
    hξ.exists_eqvGen_straightStep (L' := ⟨K₂, hK₂.isRelLink⟩) he₂ hd₂ hr₂ hK₂ q₂
  exact (hleft δ₁ hδ₁ _ _ c₁ e₂ _ he₂ hr₂).trans (hright δ₂ hδ₂ _ _ c₂ d₁ _ hd₁ hK₁)

/-- A bilinear product on a module spanned by a family of elements is associative if it is
associative on the elements of the family. -/
theorem assoc_of_span {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {c : ι → M}
    (hc : Submodule.span R (Set.range c) = ⊤) (μ : M →ₗ[R] M →ₗ[R] M)
    (h : ∀ i j l, μ (μ (c i) (c j)) (c l) = μ (c i) (μ (c j) (c l))) (u v w : M) :
    μ (μ u v) w = μ u (μ v w) := by
  have h3 : ∀ i j w, μ (μ (c i) (c j)) w = μ (c i) (μ (c j) w) := fun i j w =>
    DFunLike.congr_fun (LinearMap.ext_on_range hc (f := μ (μ (c i) (c j)))
      (g := (μ (c i)).comp (μ (c j))) fun l => h i j l) w
  have h2 : ∀ i v w, μ (μ (c i) v) w = μ (c i) (μ v w) := fun i v w => by
    have e := LinearMap.ext_on_range hc (f := (μ.flip w).comp (μ (c i)))
      (g := (μ (c i)).comp (μ.flip w)) fun j => by
        simpa only [LinearMap.comp_apply, LinearMap.flip_apply] using h3 i j w
    simpa only [LinearMap.comp_apply, LinearMap.flip_apply] using DFunLike.congr_fun e v
  have e := LinearMap.ext_on_range hc (f := (μ.flip w).comp (μ.flip v)) (g := μ.flip (μ v w))
    fun i => by simpa only [LinearMap.comp_apply, LinearMap.flip_apply] using h2 i v w
  simpa only [LinearMap.comp_apply, LinearMap.flip_apply] using DFunLike.congr_fun e u

/-- **The stacking product on classes.**  For framed points that can be stacked there is a
bilinear map on the relative Kauffman skein module of the cylinder divided by the relations
removing a trivial component whose value at the classes of two links that are isotopic to
straight links is the class of the stack of these. -/
theorem exists_bilinear_stackClass (hξ : IsStackPts ξ) :
    ∃ mul : (Directed.RelKauffmanSkeinModule o cyl ξ R a x ⧸
          Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x) →ₗ[R]
        (Directed.RelKauffmanSkeinModule o cyl ξ R a x ⧸
          Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x) →ₗ[R]
        (Directed.RelKauffmanSkeinModule o cyl ξ R a x ⧸
          Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x),
      ∀ (L₁ L₂ : Directed.RelLink 𝓘(ℝ, E3) cyl ξ) (K₁ K₂ : Set E3) (d₁ d₂ : ℝ), 0 < d₁ → 0 < d₂ →
        IsStraightLink ξ d₁ K₁ → IsStraightLink ξ d₂ K₂ →
        Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L₁.1 K₁ →
        Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L₂.1 K₂ →
        mul (qmk o ξ a x L₁) (qmk o ξ a x L₂) = setClass o a x ξ (stackSet K₁ K₂) := by
  classical
  obtain ⟨B, hB⟩ := exists_stackClass o a x (R := R) hξ
  have hspan := span_range_qmk o a x (R := R) ξ
  -- the relations in the first variable
  have q1 : ∀ Lp Lm L0 Li : Directed.RelLink 𝓘(ℝ, E3) cyl ξ,
      Directed.IsRelKauffmanQuadruple o cyl ξ Lp.1 Lm.1 L0.1 Li.1 →
      ∀ K : Directed.RelLink 𝓘(ℝ, E3) cyl ξ,
      B (Quot.mk _ Lp) (Quot.mk _ K) + B (Quot.mk _ Lm) (Quot.mk _ K) =
        (x : R) • (B (Quot.mk _ L0) (Quot.mk _ K) + B (Quot.mk _ Li) (Quot.mk _ K)) := by
    intro Lp Lm L0 Li h K
    obtain ⟨d, Lp', Lm', L0', Li', hd, hq, ip, im, i0, ii⟩ := hξ.exists_isStraightQuadruple o h
    obtain ⟨d', K', hd', hK', iK⟩ := hξ.exists_isStraightLink K.2
    obtain ⟨sp, sm, s0, si⟩ := hq.isStraightLink
    rw [hB Lp K Lp' K' d d' hd hd' sp hK' ip iK, hB Lm K Lm' K' d d' hd hd' sm hK' im iK,
      hB L0 K L0' K' d d' hd hd' s0 hK' i0 iK, hB Li K Li' K' d d' hd hd' si hK' ii iK]
    exact setClass_quadruple o a x (isRelKauffmanQuadruple_stackSet_left o hξ hd hd' hq hK')
  have t1 : ∀ L L' : Directed.RelLink 𝓘(ℝ, E3) cyl ξ, Directed.IsRelFramingTwist o cyl ξ L.1 L'.1 →
      ∀ K : Directed.RelLink 𝓘(ℝ, E3) cyl ξ,
      B (Quot.mk _ L') (Quot.mk _ K) = (a : R) • B (Quot.mk _ L) (Quot.mk _ K) := by
    intro L L' h K
    obtain ⟨d, S, S', hd, hq, iL, iL'⟩ := hξ.exists_isStraightTwist o h
    obtain ⟨d', K', hd', hK', iK⟩ := hξ.exists_isStraightLink K.2
    obtain ⟨s, s'⟩ := hq.isStraightLink
    rw [hB L K S K' d d' hd hd' s hK' iL iK, hB L' K S' K' d d' hd hd' s' hK' iL' iK]
    exact setClass_twist o a x (isRelFramingTwist_stackSet_left o hξ hd hd' hq hK')
  have u1 : ∀ L L' : Directed.RelLink 𝓘(ℝ, E3) cyl ξ, Directed.IsRelTrivialUnion o cyl ξ L.1 L'.1 →
      ∀ K : Directed.RelLink 𝓘(ℝ, E3) cyl ξ,
      B (Quot.mk _ L') (Quot.mk _ K) =
        (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • B (Quot.mk _ L) (Quot.mk _ K) := by
    intro L L' h K
    obtain ⟨d, S, S', hd, hq, iL, iL'⟩ := hξ.exists_isStraightTrivialUnion o h
    obtain ⟨d', K', hd', hK', iK⟩ := hξ.exists_isStraightLink K.2
    rw [hB L K S K' d d' hd hd' hq.1 hK' iL iK, hB L' K S' K' d d' hd hd' hq.2.1 hK' iL' iK]
    exact setClass_trivialUnion o a x (isRelTrivialUnion_stackSet_left o hξ hd hd' hq hK')
  -- the relations in the second variable
  have q2 : ∀ Lp Lm L0 Li : Directed.RelLink 𝓘(ℝ, E3) cyl ξ,
      Directed.IsRelKauffmanQuadruple o cyl ξ Lp.1 Lm.1 L0.1 Li.1 →
      ∀ K : Directed.RelLink 𝓘(ℝ, E3) cyl ξ,
      B (Quot.mk _ K) (Quot.mk _ Lp) + B (Quot.mk _ K) (Quot.mk _ Lm) =
        (x : R) • (B (Quot.mk _ K) (Quot.mk _ L0) + B (Quot.mk _ K) (Quot.mk _ Li)) := by
    intro Lp Lm L0 Li h K
    obtain ⟨d, Lp', Lm', L0', Li', hd, hq, ip, im, i0, ii⟩ := hξ.exists_isStraightQuadruple o h
    obtain ⟨d', K', hd', hK', iK⟩ := hξ.exists_isStraightLink K.2
    obtain ⟨sp, sm, s0, si⟩ := hq.isStraightLink
    rw [hB K Lp K' Lp' d' d hd' hd hK' sp iK ip, hB K Lm K' Lm' d' d hd' hd hK' sm iK im,
      hB K L0 K' L0' d' d hd' hd hK' s0 iK i0, hB K Li K' Li' d' d hd' hd hK' si iK ii]
    exact setClass_quadruple o a x (isRelKauffmanQuadruple_stackSet_right o hξ hd hd' hq hK')
  have t2 : ∀ L L' : Directed.RelLink 𝓘(ℝ, E3) cyl ξ, Directed.IsRelFramingTwist o cyl ξ L.1 L'.1 →
      ∀ K : Directed.RelLink 𝓘(ℝ, E3) cyl ξ,
      B (Quot.mk _ K) (Quot.mk _ L') = (a : R) • B (Quot.mk _ K) (Quot.mk _ L) := by
    intro L L' h K
    obtain ⟨d, S, S', hd, hq, iL, iL'⟩ := hξ.exists_isStraightTwist o h
    obtain ⟨d', K', hd', hK', iK⟩ := hξ.exists_isStraightLink K.2
    obtain ⟨s, s'⟩ := hq.isStraightLink
    rw [hB K L K' S d' d hd' hd hK' s iK iL, hB K L' K' S' d' d hd' hd hK' s' iK iL']
    exact setClass_twist o a x (isRelFramingTwist_stackSet_right o hξ hd hd' hq hK')
  have u2 : ∀ L L' : Directed.RelLink 𝓘(ℝ, E3) cyl ξ, Directed.IsRelTrivialUnion o cyl ξ L.1 L'.1 →
      ∀ K : Directed.RelLink 𝓘(ℝ, E3) cyl ξ,
      B (Quot.mk _ K) (Quot.mk _ L') =
        (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • B (Quot.mk _ K) (Quot.mk _ L) := by
    intro L L' h K
    obtain ⟨d, S, S', hd, hq, iL, iL'⟩ := hξ.exists_isStraightTrivialUnion o h
    obtain ⟨d', K', hd', hK', iK⟩ := hξ.exists_isStraightLink K.2
    rw [hB K L K' S d' d hd' hd hK' hq.1 iK iL, hB K L' K' S' d' d hd' hd hK' hq.2.1 iK iL']
    exact setClass_trivialUnion o a x (isRelTrivialUnion_stackSet_right o hξ hd hd' hq hK')
  -- linear in the second variable
  have h1 : ∀ L : Directed.RelLink 𝓘(ℝ, E3) cyl ξ,
      ∃ f : (Directed.RelKauffmanSkeinModule o cyl ξ R a x ⧸
        Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x) →ₗ[R]
      (Directed.RelKauffmanSkeinModule o cyl ξ R a x ⧸
        Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x),
      ∀ K, f (qmk o ξ a x K) = B (Quot.mk _ L) (Quot.mk _ K) := fun L =>
    (Directed.RelKauffmanSkeinModule.existsUnique_linearMap_mkQ o cyl ξ R a x
      (fun K => B (Quot.mk _ L) (Quot.mk _ K))
      (fun K K' h => congrArg (B (Quot.mk _ L)) (Quot.sound (Relation.EqvGen.rel K K' h)))
      (fun Kp Km K0 Ki h => q2 Kp Km K0 Ki h L) (fun K K' h => t2 K K' h L)
      (fun K K' h => u2 K K' h L)).exists
  choose f hf using h1
  -- linear in the first variable
  obtain ⟨mul, hmul, -⟩ :=
    Directed.RelKauffmanSkeinModule.existsUnique_linearMap_mkQ o cyl ξ R a x f
    (fun L L' h => LinearMap.ext_on_range hspan fun K => by
      rw [hf, hf]
      exact congrArg (fun c => B c (Quot.mk _ K)) (Quot.sound (Relation.EqvGen.rel L L' h)))
    (fun Lp Lm L0 Li h => LinearMap.ext_on_range hspan fun K => by
      rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.add_apply, hf, hf, hf, hf]
      exact q1 Lp Lm L0 Li h K)
    (fun L L' h => LinearMap.ext_on_range hspan fun K => by
      rw [LinearMap.smul_apply, hf, hf]
      exact t1 L L' h K)
    (fun L L' h => LinearMap.ext_on_range hspan fun K => by
      rw [LinearMap.smul_apply, hf, hf]
      exact u1 L L' h K)
  refine ⟨mul, fun L₁ L₂ K₁ K₂ d₁ d₂ hd₁ hd₂ s₁ s₂ i₁ i₂ => ?_⟩
  have e1 : mul (qmk o ξ a x L₁) (qmk o ξ a x L₂) = f L₁ (qmk o ξ a x L₂) :=
    DFunLike.congr_fun (hmul L₁) _
  rw [e1, hf, hB L₁ L₂ K₁ K₂ d₁ d₂ hd₁ hd₂ s₁ s₂ i₁ i₂]

/-- **The stacking product.**  For framed points that can be stacked, the relative Kauffman
skein module of the cylinder divided by the relations removing a trivial component has a
bilinear product whose value at the classes of two straight links is the class of their stack;
the product is associative and the class of the straight link of the framed points is a
two-sided unit. -/
theorem exists_stackingProduct (hξ : IsStackPts ξ) :
    ∃ mul : (Directed.RelKauffmanSkeinModule o cyl ξ R a x ⧸
          Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x) →ₗ[R]
        (Directed.RelKauffmanSkeinModule o cyl ξ R a x ⧸
          Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x) →ₗ[R]
        (Directed.RelKauffmanSkeinModule o cyl ξ R a x ⧸
          Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x),
      (∀ (K₁ K₂ : Directed.RelLink 𝓘(ℝ, E3) cyl ξ) (d₁ d₂ : ℝ), 0 < d₁ → 0 < d₂ →
        IsStraightLink ξ d₁ K₁.1 → IsStraightLink ξ d₂ K₂.1 →
        ∀ h : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ (stackSet K₁.1 K₂.1),
          mul (qmk o ξ a x K₁) (qmk o ξ a x K₂) = qmk o ξ a x ⟨_, h⟩) ∧
      (∀ u v w, mul (mul u v) w = mul u (mul v w)) ∧
      ∀ h : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ (straightSet ξ), ∀ v,
        mul (qmk o ξ a x ⟨_, h⟩) v = v ∧ mul v (qmk o ξ a x ⟨_, h⟩) = v := by
  obtain ⟨mul, hmul⟩ := exists_bilinear_stackClass o a x (R := R) hξ
  -- the product at the classes of straight links
  have hprod : ∀ (K₁ K₂ : Directed.RelLink 𝓘(ℝ, E3) cyl ξ) (d₁ d₂ : ℝ), 0 < d₁ → 0 < d₂ →
      IsStraightLink ξ d₁ K₁.1 → IsStraightLink ξ d₂ K₂.1 →
      ∀ h : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ (stackSet K₁.1 K₂.1),
        mul (qmk o ξ a x K₁) (qmk o ξ a x K₂) = qmk o ξ a x ⟨_, h⟩ :=
    fun K₁ K₂ d₁ d₂ hd₁ hd₂ s₁ s₂ h =>
      (hmul K₁ K₂ K₁.1 K₂.1 d₁ d₂ hd₁ hd₂ s₁ s₂ K₁.2.relBandIsotopic_refl
        K₂.2.relBandIsotopic_refl).trans (setClass_eq o a x h)
  -- the classes of the straight links span
  have hspan : Submodule.span R (range fun K : {K : Directed.RelLink 𝓘(ℝ, E3) cyl ξ //
      ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d K.1} => qmk o ξ a x (R := R) K.1) = ⊤ := by
    have hrange : (range fun K : {K : Directed.RelLink 𝓘(ℝ, E3) cyl ξ //
        ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d K.1} => qmk o ξ a x (R := R) K.1) =
        range (qmk o ξ a x) := by
      refine Subset.antisymm (range_subset_iff.2 fun K => ⟨K.1, rfl⟩)
        (range_subset_iff.2 fun L => ?_)
      obtain ⟨d, L', hd, hL', hiso⟩ := hξ.exists_isStraightLink L.2
      exact ⟨⟨⟨L', hL'.isRelLink⟩, d, hd, hL'⟩,
        (qmk_eq_of_relIsotopic o a x (Relation.EqvGen.rel _ _ hiso)).symm⟩
    rw [hrange]
    exact span_range_qmk o a x ξ
  refine ⟨mul, hprod, assoc_of_span hspan mul ?_, fun h v => ⟨?_, ?_⟩⟩
  · -- associativity, on classes of straight links
    rintro ⟨K₁, d₁, hd₁, s₁⟩ ⟨K₂, d₂, hd₂, s₂⟩ ⟨K₃, d₃, hd₃, s₃⟩
    obtain ⟨d₁₂, hd₁₂, s₁₂⟩ := isStraightLink_stackSet hξ s₁ s₂ hd₁ hd₂
    obtain ⟨d₂₃, hd₂₃, s₂₃⟩ := isStraightLink_stackSet hξ s₂ s₃ hd₂ hd₃
    obtain ⟨dA, hdA, sA⟩ := isStraightLink_stackSet hξ s₁ s₂₃ hd₁ hd₂₃
    obtain ⟨dB, hdB, sB⟩ := isStraightLink_stackSet hξ s₁₂ s₃ hd₁₂ hd₃
    have p1 := hprod K₁ K₂ d₁ d₂ hd₁ hd₂ s₁ s₂ s₁₂.isRelLink
    have p2 := hprod ⟨_, s₁₂.isRelLink⟩ K₃ d₁₂ d₃ hd₁₂ hd₃ s₁₂ s₃ sB.isRelLink
    have p3 := hprod K₂ K₃ d₂ d₃ hd₂ hd₃ s₂ s₃ s₂₃.isRelLink
    have p4 := hprod K₁ ⟨_, s₂₃.isRelLink⟩ d₁ d₂₃ hd₁ hd₂₃ s₁ s₂₃ sA.isRelLink
    have p5 : qmk o ξ a x (R := R) ⟨_, sB.isRelLink⟩ = qmk o ξ a x ⟨_, sA.isRelLink⟩ :=
      qmk_eq_of_relIsotopic o a x (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel
        (⟨_, sA.isRelLink⟩ : Directed.RelLink 𝓘(ℝ, E3) cyl ξ) ⟨_, sB.isRelLink⟩
        (relBandIsotopic_stackSet_assoc hξ ⟨d₁, hd₁, s₁⟩ ⟨d₂, hd₂, s₂⟩ ⟨d₃, hd₃, s₃⟩
          sA.isRelLink sB.isRelLink)))
    exact (congrArg (fun u => mul u (qmk o ξ a x K₃)) p1).trans (p2.trans (p5.trans
      (p4.symm.trans (congrArg (fun u => mul (qmk o ξ a x K₁) u) p3.symm))))
  · -- the left unit, on classes of straight links
    refine DFunLike.congr_fun (LinearMap.ext_on_range hspan (f := mul (qmk o ξ a x ⟨_, h⟩))
      (g := LinearMap.id) ?_) v
    rintro ⟨K, d, hd, s⟩
    obtain ⟨d', hd', s'⟩ :=
      isStraightLink_stackSet hξ (isStraightLink_straightSet hξ) s (by norm_num) hd
    exact (hprod ⟨_, h⟩ K (1 / 4) d (by norm_num) hd (isStraightLink_straightSet hξ) s
      s'.isRelLink).trans (qmk_eq_of_relIsotopic o a x (Relation.EqvGen.rel
        (⟨_, s'.isRelLink⟩ : Directed.RelLink 𝓘(ℝ, E3) cyl ξ) K
        (relBandIsotopic_stackSet_straightSet_left hξ ⟨d, hd, s⟩ s'.isRelLink)))
  · -- the right unit, on classes of straight links
    refine DFunLike.congr_fun (LinearMap.ext_on_range hspan
      (f := mul.flip (qmk o ξ a x ⟨_, h⟩)) (g := LinearMap.id) ?_) v
    rintro ⟨K, d, hd, s⟩
    obtain ⟨d', hd', s'⟩ :=
      isStraightLink_stackSet hξ s (isStraightLink_straightSet hξ) hd (by norm_num)
    exact (hprod K ⟨_, h⟩ d (1 / 4) hd (by norm_num) s (isStraightLink_straightSet hξ)
      s'.isRelLink).trans (qmk_eq_of_relIsotopic o a x (Relation.EqvGen.rel
        (⟨_, s'.isRelLink⟩ : Directed.RelLink 𝓘(ℝ, E3) cyl ξ) K
        (relBandIsotopic_stackSet_straightSet_right hξ ⟨d, hd, s⟩ s'.isRelLink)))

end Product

end RelKauffmanCylinder

end Skein
