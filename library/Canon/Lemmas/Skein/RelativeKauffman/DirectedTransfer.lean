/-
Transversality does not change the relative Kauffman skein module: the algebra.
-/
import Canon.Skein.RelativeKauffman
import Canon.Lemmas.Skein.RelKauffman.Directed

/-!
# The relative Kauffman skein module with and without transversality

The relative Kauffman skein module for framed points with directions is the module of the relative
framed links which respect these directions and are transverse to the boundary of the region.  The
module `Skein.Directed.RelKauffmanSkeinModule` is that of all relative framed links which respect
the directions, whether transverse or not.  If every link can be made transverse by an isotopy, if
the isotopies between transverse links can be made transverse, and if the links of every skein
relation can be made transverse together, then the two modules are the same.

## Main definitions

* `Skein.IsMadeTransverse o N ξ`: these conditions on the region and its framed points.

## Main results

* `Skein.IsMadeTransverse.exists_linearEquiv`: the linear equivalence of the two modules.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

/-- A relative framed link which respects the directions of the framed points, regarded as one
whose bands may touch the boundary. -/
def DirectedRelLink.toDirected {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}
    (L : DirectedRelLink I N ξ) : Directed.RelLink I N ξ :=
  ⟨L.1, L.2.2⟩

/-- The links of the module for framed points with directions are the relative framed links which
respect these directions. -/
def relLinkOfTrueEquiv {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} :
    RelLinkOf I N ξ True ≃ DirectedRelLink I N ξ :=
  Equiv.subtypeEquivRight fun _ => ⟨fun h => h.2 ⟨⟩, fun h => ⟨h.1, fun _ => h⟩⟩

/-- The relative framed links of the region `N` with the framed points `ξ`, their isotopies and
their skein relations *can be made transverse* to the boundary. -/
structure IsMadeTransverse (o : Manifold.Orientation I W) (N : Set W) {k : ℕ}
    (ξ : Fin k → ℝ → W) : Prop where
  /-- Transverse links are isotopic through transverse links when they are isotopic. -/
  isotopic_iff : ∀ L L' : DirectedRelLink I N ξ,
    RelIsotopic I N ξ ⟨L.1, L.2.1⟩ ⟨L'.1, L'.2.1⟩ ↔
      Directed.RelIsotopic I N ξ L.toDirected L'.toDirected
  /-- Every link is isotopic to a transverse one. -/
  exists_isotopic : ∀ L : Directed.RelLink I N ξ, ∃ L' : DirectedRelLink I N ξ,
    Directed.RelIsotopic I N ξ L L'.toDirected
  /-- Kauffman quadruples of transverse links are Kauffman quadruples. -/
  quadruple : ∀ Lp Lm L0 Li : DirectedRelLink I N ξ,
    IsRelKauffmanQuadruple o N ξ Lp.1 Lm.1 L0.1 Li.1 →
      Directed.IsRelKauffmanQuadruple o N ξ Lp.1 Lm.1 L0.1 Li.1
  /-- The four links of a Kauffman quadruple can be made transverse together. -/
  exists_quadruple : ∀ Lp Lm L0 Li : Directed.RelLink I N ξ,
    Directed.IsRelKauffmanQuadruple o N ξ Lp.1 Lm.1 L0.1 Li.1 →
      ∃ Lp' Lm' L0' Li' : DirectedRelLink I N ξ,
        IsRelKauffmanQuadruple o N ξ Lp'.1 Lm'.1 L0'.1 Li'.1 ∧
        Directed.RelIsotopic I N ξ Lp Lp'.toDirected ∧
        Directed.RelIsotopic I N ξ Lm Lm'.toDirected ∧
        Directed.RelIsotopic I N ξ L0 L0'.toDirected ∧
        Directed.RelIsotopic I N ξ Li Li'.toDirected
  /-- Twists of the framing of transverse links are twists of the framing. -/
  twist : ∀ L L' : DirectedRelLink I N ξ, IsRelFramingTwist o N ξ L.1 L'.1 →
    Directed.IsRelFramingTwist o N ξ L.1 L'.1
  /-- The two links of a twist of the framing can be made transverse together. -/
  exists_twist : ∀ L₁ L₂ : Directed.RelLink I N ξ, Directed.IsRelFramingTwist o N ξ L₁.1 L₂.1 →
    ∃ L₁' L₂' : DirectedRelLink I N ξ, IsRelFramingTwist o N ξ L₁'.1 L₂'.1 ∧
      Directed.RelIsotopic I N ξ L₁ L₁'.toDirected ∧
      Directed.RelIsotopic I N ξ L₂ L₂'.toDirected
  /-- The two links of a union with a trivial framed knot can be made transverse together, and the
  empty link stays empty. -/
  exists_trivialUnion : ∀ L₁ L₂ : Directed.RelLink I N ξ,
    Directed.IsRelTrivialUnion o N ξ L₁.1 L₂.1 →
    ∃ L₁' L₂' : DirectedRelLink I N ξ, IsRelTrivialUnion o N ξ L₁'.1 L₂'.1 ∧
      Directed.RelIsotopic I N ξ L₁ L₁'.toDirected ∧
      Directed.RelIsotopic I N ξ L₂ L₂'.toDirected ∧ (L₁.1 = ∅ → L₁'.1 = ∅)

namespace IsMadeTransverse

variable {o : Manifold.Orientation I W} {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- A union of transverse links with a trivial framed knot is one of links which may touch the
boundary. -/
theorem trivialUnion {L L' : DirectedRelLink I N ξ} (h : IsRelTrivialUnion o N ξ L.1 L'.1) :
    Directed.IsRelTrivialUnion o N ξ L.1 L'.1 :=
  ⟨L.2.2, L'.2.2, h.2.2⟩

/-- The isotopy classes of transverse links are those of all links. -/
def classEquiv (h : IsMadeTransverse o N ξ) :
    DirectedRelLinkClass I N ξ ≃ Directed.RelLinkClass I N ξ :=
  Equiv.ofBijective
    (Quot.lift (fun L => Quot.mk _ L.toDirected) fun L L' hL =>
      Quot.sound ((h.isotopic_iff L L').1 hL)) (by
    have heq : Equivalence (Directed.RelIsotopic I N ξ) := Relation.EqvGen.is_equivalence _
    constructor
    · rintro ⟨L⟩ ⟨L'⟩ hLL'
      refine Quot.sound ((h.isotopic_iff L L').2 ?_)
      exact (heq.eqvGen_iff).1 (Quot.eqvGen_exact hLL')
    · rintro ⟨L⟩
      obtain ⟨L', hL'⟩ := h.exists_isotopic L
      exact ⟨Quot.mk _ L', (Quot.sound hL').symm⟩)

/-- The class of a transverse link. -/
theorem classEquiv_mk (h : IsMadeTransverse o N ξ) (L : DirectedRelLink I N ξ) :
    h.classEquiv (Quot.mk _ L) = Quot.mk _ L.toDirected := rfl

variable (R : Type*) [CommRing R] (a x : Rˣ)

/-- The equivalence of the classes carries the relators of the one module onto those of the
other. -/
theorem image_relKauffmanRelators (h : IsMadeTransverse o N ξ)
    (f : (RelLinkClassOf I N ξ True →₀ R) →ₗ[R] Directed.RelLinkClass I N ξ →₀ R)
    (hf : ∀ L : RelLinkOf I N ξ True, f (Finsupp.single (Quot.mk _ L) 1) =
      Finsupp.single (Quot.mk _ (relLinkOfTrueEquiv L).toDirected) 1) :
    f '' relKauffmanRelators o N ξ R a x True = Directed.relKauffmanRelators o N ξ R a x := by
  let c : RelLinkOf I N ξ True ≃ DirectedRelLink I N ξ := relLinkOfTrueEquiv
  apply Subset.antisymm
  · rintro _ ⟨r, ⟨Lp, Lm, L0, Li, hq, rfl⟩ | ⟨L, L', ht, rfl⟩ | ⟨L, T, hL, hu, rfl⟩, rfl⟩
    · refine Or.inl ⟨(c Lp).toDirected, (c Lm).toDirected, (c L0).toDirected, (c Li).toDirected,
        h.quadruple (c Lp) (c Lm) (c L0) (c Li) hq, ?_⟩
      simp only [map_sub, map_add, map_smul, hf, c]
    · refine Or.inr (Or.inl ⟨(c L).toDirected, (c L').toDirected, h.twist (c L) (c L') ht, ?_⟩)
      simp only [map_sub, map_smul, hf, c]
    · refine Or.inr (Or.inr ⟨(c L).toDirected, (c T).toDirected, hL,
        trivialUnion (L := c L) (L' := c T) hu, ?_⟩)
      simp only [map_sub, map_smul, hf, c]
  · rintro r (⟨Lp, Lm, L0, Li, hq, rfl⟩ | ⟨L, L', ht, rfl⟩ | ⟨L, T, hL, hu, rfl⟩)
    · obtain ⟨Lp', Lm', L0', Li', hq', ep, em, e0, ei⟩ := h.exists_quadruple Lp Lm L0 Li hq
      refine ⟨_, Or.inl ⟨c.symm Lp', c.symm Lm', c.symm L0', c.symm Li', hq', rfl⟩, ?_⟩
      simp only [map_sub, map_add, map_smul, hf, c, Equiv.apply_symm_apply]
      rw [Quot.sound ep, Quot.sound em, Quot.sound e0, Quot.sound ei]
    · obtain ⟨L₁, L₂, ht', e₁, e₂⟩ := h.exists_twist L L' ht
      refine ⟨_, Or.inr (Or.inl ⟨c.symm L₁, c.symm L₂, ht', rfl⟩), ?_⟩
      simp only [map_sub, map_smul, hf, c, Equiv.apply_symm_apply]
      rw [Quot.sound e₁, Quot.sound e₂]
    · obtain ⟨L₁, L₂, hu', e₁, e₂, he⟩ := h.exists_trivialUnion L T hu
      refine ⟨_, Or.inr (Or.inr ⟨c.symm L₁, c.symm L₂, he hL, hu', rfl⟩), ?_⟩
      simp only [map_sub, map_smul, hf, c, Equiv.apply_symm_apply]
      rw [Quot.sound e₁, Quot.sound e₂]

/-- **Transversality does not change the relative Kauffman skein module.**  If links, isotopies and
skein relations can be made transverse, there is a linear equivalence of the relative Kauffman skein
module for framed points with directions and the module of the links which may touch the boundary.
It sends the class of each link to the class of the same link. -/
theorem exists_linearEquiv (h : IsMadeTransverse o N ξ) :
    ∃ e : RelKauffmanSkeinModule o N ξ R a x (directed := True) ≃ₗ[R]
        Directed.RelKauffmanSkeinModule o N ξ R a x,
      ∀ L : RelLinkOf I N ξ True, e (RelKauffmanSkeinModule.mk o N ξ R a x L) =
        Directed.RelKauffmanSkeinModule.mk o N ξ R a x (relLinkOfTrueEquiv L).toDirected := by
  let g : RelLinkClassOf I N ξ True ≃ DirectedRelLinkClass I N ξ :=
    Quot.congr relLinkOfTrueEquiv fun _ _ => Iff.rfl
  let f : (RelLinkClassOf I N ξ True →₀ R) ≃ₗ[R] (Directed.RelLinkClass I N ξ →₀ R) :=
    Finsupp.domLCongr (g.trans h.classEquiv)
  have hf : ∀ L : RelLinkOf I N ξ True, f (Finsupp.single (Quot.mk _ L) 1) =
      Finsupp.single (Quot.mk _ (relLinkOfTrueEquiv L).toDirected) 1 :=
    fun L => Finsupp.domLCongr_single _ _ _
  have hmap : (Submodule.span R (relKauffmanRelators o N ξ R a x True)).map
      (f : (RelLinkClassOf I N ξ True →₀ R) →ₗ[R] (Directed.RelLinkClass I N ξ →₀ R)) =
      Submodule.span R (Directed.relKauffmanRelators o N ξ R a x) := by
    rw [Submodule.map_span, h.image_relKauffmanRelators R a x f.toLinearMap hf]
  exact ⟨Submodule.Quotient.equiv _ _ f hmap, fun L => congrArg Submodule.Quotient.mk (hf L)⟩

end IsMadeTransverse

end Skein
