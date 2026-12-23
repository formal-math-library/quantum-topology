/-
Every family of bands with null-homologous centre lines has a linking transport.
-/
import Canon.Lemmas.Skein.LinkingSign.Bridge
import Canon.Lemmas.Skein.LinkingSign.ClassEngine
import Canon.Lemmas.Skein.LinkingSign.CrossTriple
import Canon.Lemmas.Skein.LinkingSign.Isotopy
import Canon.Lemmas.Skein.LinkingSign.Presentation
import Canon.Lemmas.Skein.LinkingSign.TripleCores
import Canon.Lemmas.Skein.LinkingSign.TrivialUnionConverse

/-!
# Existence of linking transports

A linking transport of a family of bands `b` of a three-manifold `M` is a path transport with
values in the signs on the complement of the centre lines of `b` which extends over none of
them (`Skein.IsLinkingTransport`).  This file proves that it exists as soon as the centre lines
are null-homologous modulo two, taken together, in an oriented connected Hausdorff
three-manifold.

The proof runs over the skein moves.  Call a framed link *linkable* if some family of bands
sweeping it out has a linking transport.  Being linkable is invariant under isotopy, it passes
between the three links of a skein triple (the transport is replaced, inside the ball of the
triple, by the model transport of another picture), and between a link and its union with a
trivial knot; the empty link is linkable.  A property with these invariances which holds for the
empty link holds for every link of class `1` modulo two
(`Skein.FramedLink.of_modTwoClass_eq_one`), that is, for every link which is null-homologous
modulo two.  Finally a linking transport moves from one family of bands sweeping out a link to
any other one.

## Main results

* `Skein.IsOrientedBall.exists_isLinkingTransport_of_coreSet`: a linking transport of a family
  of bands gives one of a family with the same centre lines off the box of a coordinate ball and
  the centre lines of a standard picture inside.
* `Skein.IsSkeinTriple.exists_isLinkingTransport_iff`: the three links of a skein triple are
  linkable together.
* `Skein.FramedLink.IsNull.exists_isLinkingTransport`: a framed link which is null-homologous
  modulo two is linkable.
* `Skein.IsBandFamily.exists_isLinkingTransport`: a family of bands whose centre lines are
  null-homologous modulo two has a linking transport.
-/

open Set
open scoped Manifold ContDiff

namespace Skein

open KauffmanSphere CrossShell VanKampen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

/-- **A linking transport through the box of a crossing, for the three standard pictures.**
Let `φ` be an oriented coordinate ball of an oriented Hausdorff three-manifold and `b`, `b'` two
families of bands whose centre lines agree off the image of the box of half-side `5/2`, those of
`b'` being, inside the image of the standard ball, the image of the centre lines of the standard
crossing, of its `0`-smoothing or of its `∞`-smoothing.  If `b` has a linking transport, so has
`b'`. -/
theorem IsOrientedBall.exists_isLinkingTransport_of_coreSet (hE : Module.finrank ℝ E = 3)
    {o : Manifold.Orientation I M} {φ : E3 → M} (hφ : IsOrientedBall o φ)
    (hb : IsBandFamily I b) (hb' : IsBandFamily I b') {K' : Set E3}
    (hK' : K' = crossArcs ∨ K' = zeroArcs ∨ K' = inftyArcs)
    (hcore' : ∀ q ∈ standardBall, (φ q ∈ coreSet b' ↔ q ∈ K'))
    (hout : ∀ x, x ∉ φ '' crossBox → (x ∈ coreSet b ↔ x ∈ coreSet b'))
    {τ : PathTransport ↥(coreSet b)ᶜ ℤˣ} (hτ : IsLinkingTransport b τ) :
    ∃ τ' : PathTransport ↥(coreSet b')ᶜ ℤˣ, IsLinkingTransport b' τ' := by
  have hcube : ∀ q : E3, (∀ k, |q k| < 3) → (φ q ∈ coreSet b' ↔ q ∈ K') :=
    fun q hq => hcore' q fun k => (hq k).le
  obtain ⟨Φ, hΦ, rfl⟩ := τ.exists_isCocycleOn_eq
  rcases hK' with rfl | rfl | rfl
  · obtain ⟨Ψ, hΨ, -, hlink, -⟩ :=
      hφ.exists_isLinkingTransport_crossCocycle hE hb hb' hcube hout hΦ hτ
    exact ⟨_, hlink⟩
  · obtain ⟨Ψ, hΨ, -, hlink, -⟩ :=
      hφ.exists_isLinkingTransport_zeroCocycle hE hb hb' hcube hout hΦ hτ
    exact ⟨_, hlink⟩
  · obtain ⟨Ψ, hΨ, -, hlink, -⟩ :=
      hφ.exists_isLinkingTransport_inftyCocycle hE hb hb' hcube hout hΦ hτ
    exact ⟨_, hlink⟩

/-- **The three links of a skein triple are linkable together.**  In an oriented Hausdorff
three-manifold, if one of the three framed links of a skein triple is swept out by a family of
bands with a linking transport, so are the other two. -/
theorem IsSkeinTriple.exists_isLinkingTransport_iff (hE : Module.finrank ℝ E = 3)
    {o : Manifold.Orientation I M} {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li) :
    ((∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (_ : IsBandFamily I b)
        (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ), (Lp : Set M) = bandSet b ∧
          IsLinkingTransport b τ) ↔
      ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (_ : IsBandFamily I b)
        (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ), (L0 : Set M) = bandSet b ∧
          IsLinkingTransport b τ) ∧
    ((∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (_ : IsBandFamily I b)
        (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ), (Lp : Set M) = bandSet b ∧
          IsLinkingTransport b τ) ↔
      ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (_ : IsBandFamily I b)
        (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ), (Li : Set M) = bandSet b ∧
          IsLinkingTransport b τ) := by
  obtain ⟨φ, n, b, i₁, i₂, t₁, c₁, e₁, t₂, c₂, e₂, hat⟩ := KCF.isSkeinTriple_iff_exists.1 h
  -- a linking transport of any family of bands of `L₊` moves to the family of the triple
  have hp : (∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (_ : IsBandFamily I b)
      (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ), (Lp : Set M) = bandSet b ∧ IsLinkingTransport b τ) ↔
      ∃ τ : PathTransport ↥(coreSet b)ᶜ ℤˣ, IsLinkingTransport b τ := by
    constructor
    · rintro ⟨n₁, b₁, hb₁, τ₁, hL₁, hτ₁⟩
      obtain ⟨τ, hτ, -⟩ := hb₁.exists_isLinkingTransport_of_bandSet_eq o hE hat.bands
        (hL₁.symm.trans hat.coe_eq) hτ₁
      exact ⟨τ, hτ⟩
    · rintro ⟨τ, hτ⟩
      exact ⟨n, b, hat.bands, τ, hat.coe_eq, hτ⟩
  -- a smoothing: bands with the model centre lines in the ball and those of `L₊` off the box
  have key : ∀ {X : FramedLink I M} {K' : Set E3}, K' = zeroArcs ∨ K' = inftyArcs →
      (∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → M), IsBandFamily I b' ∧ (X : Set M) = bandSet b' ∧
        (∀ q ∈ standardBall, (φ q ∈ coreSet b' ↔ q ∈ K')) ∧
        ∀ x, x ∉ φ '' crossBox → (x ∈ coreSet b ↔ x ∈ coreSet b')) →
      ((∃ τ : PathTransport ↥(coreSet b)ᶜ ℤˣ, IsLinkingTransport b τ) ↔
        ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (_ : IsBandFamily I b)
          (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ), (X : Set M) = bandSet b ∧
            IsLinkingTransport b τ) := by
    rintro X K' hK' ⟨n', b', hb', hX, hcore', hout⟩
    constructor
    · rintro ⟨τ, hτ⟩
      obtain ⟨τ', hτ'⟩ := hat.ball.exists_isLinkingTransport_of_coreSet hE hat.bands hb'
        (Or.inr hK') hcore' hout hτ
      exact ⟨n', b', hb', τ', hX, hτ'⟩
    · rintro ⟨n₁, b₁, hb₁, τ₁, hL₁, hτ₁⟩
      obtain ⟨τ', hτ', -⟩ := hb₁.exists_isLinkingTransport_of_bandSet_eq o hE hb'
        (hL₁.symm.trans hX) hτ₁
      exact hat.ball.exists_isLinkingTransport_of_coreSet hE hb' hat.bands (Or.inl rfl)
        (fun q hq => hat.apply_mem_coreSet_iff hq) (fun x hx => (hout x hx).symm) hτ'
  exact ⟨hp.trans (key (Or.inl rfl) hat.exists_bands_coreSet_zero),
    hp.trans (key (Or.inr rfl) hat.exists_bands_coreSet_infty)⟩

/-- A framed link whose bands have a linking transport can be replaced by another framing of the same
curves. -/
theorem Homotopy.IsFraming.exists_isLinkingTransport (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {c : Fin n → ℝ → M} {L L' : FramedLink I M}
    (h : IsFraming I L c) (h' : IsFraming I L' c)
    (hL : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (_ : IsBandFamily I b)
      (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ), (L : Set M) = bandSet b ∧ IsLinkingTransport b τ) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (_ : IsBandFamily I b)
      (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ), (L' : Set M) = bandSet b ∧ IsLinkingTransport b τ := by
  obtain ⟨b, hb, hLb, hbc⟩ := h
  obtain ⟨b', hb', hLb', hbc'⟩ := h'
  obtain ⟨m, b₁, hb₁, τ₁, hL₁, hτ₁⟩ := hL
  obtain ⟨τ, hτ, -⟩ :=
    hb₁.exists_isLinkingTransport_of_bandSet_eq o hE hb (hL₁.symm.trans hLb) hτ₁
  obtain ⟨τ', hτ', -⟩ := exists_isLinkingTransport_of_image_core (b' := b') (Homeomorph.refl M)
    (Equiv.refl _) (fun i => by simp [hbc, hbc']) hτ
  exact ⟨n, b', hb', τ', hLb', hτ'⟩

variable [ConnectedSpace M]

/-- **Null-homologous framed links are linkable.**  A framed link of an oriented connected
Hausdorff three-manifold which is null-homologous modulo two is swept out by a family of bands
with a linking transport: a path transport with values in the signs on the complement of the
centre lines which extends over none of them. -/
theorem FramedLink.IsNull.exists_isLinkingTransport (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {L : FramedLink I M} (hL : L.IsNull) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (_ : IsBandFamily I b)
      (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ), (L : Set M) = bandSet b ∧ IsLinkingTransport b τ := by
  obtain ⟨x⟩ : Nonempty M := inferInstance
  refine FramedLink.of_modTwoClass_eq_one o hE x
    (fun K : FramedLink I M => ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (_ : IsBandFamily I b)
      (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ), (K : Set M) = bandSet b ∧ IsLinkingTransport b τ)
    (fun K K' h => ⟨h.exists_isLinkingTransport hE,
      FramedLink.IsotopicB.exists_isLinkingTransport hE (Relation.EqvGen.symm _ _ h)⟩)
    (fun Lp L0 Li h => h.exists_isLinkingTransport_iff hE) (fun K K' h => ⟨?_, ?_⟩)
    (fun h h' => ⟨fun hL => h.exists_isLinkingTransport o hE h' hL,
      fun hL => h'.exists_isLinkingTransport o hE h hL⟩) ?_
    ((FramedLink.modTwoClass_eq_one_iff_isNull x L).2 hL)
  · rintro ⟨n, b, hb, τ, hK, hτ⟩
    obtain ⟨n', b', hb', τ', hK', hτ', -⟩ := h.exists_isLinkingTransport hb hK hτ
    exact ⟨n', b', hb', τ', hK', hτ'⟩
  · refine h.exists_isLinkingTransport_symm hE fun n n' b b' hb hb' hbb' τ hτ => ?_
    obtain ⟨τ', hτ', -⟩ := hb.exists_isLinkingTransport_of_bandSet_eq o hE hb' hbb' hτ
    exact ⟨τ', hτ'⟩
  · refine ⟨0, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩, ⟨fun _ => 1, fun _ _ => (mul_one 1).symm,
      fun _ => rfl⟩, ?_, fun i => i.elim0⟩
    ext x
    simp only [FramedLink.coe_empty, mem_empty_iff_false, bandSet, mem_ofPred_eq, false_iff]
    rintro ⟨i, -⟩
    exact i.elim0

/-- **Existence of linking transports.**  A family of bands of an oriented connected Hausdorff
three-manifold whose centre lines are null-homologous modulo two, taken together, has a linking
transport: a path transport with values in the signs on the complement of the centre lines which
extends over none of them. -/
theorem IsBandFamily.exists_isLinkingTransport (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b) (hnull : hb.IsNull) :
    ∃ τ : PathTransport ↥(coreSet b)ᶜ ℤˣ, IsLinkingTransport b τ := by
  have hL : (⟨bandSet b, n, b, hb, rfl⟩ : FramedLink I M).IsNull :=
    (FramedLink.isNull_iff_of_bandSet_eq hb rfl).2 hnull
  obtain ⟨n', b', hb', τ', hLb', hτ'⟩ := hL.exists_isLinkingTransport o hE
  obtain ⟨τ, hτ, -⟩ := hb'.exists_isLinkingTransport_of_bandSet_eq o hE hb hLb'.symm hτ'
  exact ⟨τ, hτ⟩

end Skein
