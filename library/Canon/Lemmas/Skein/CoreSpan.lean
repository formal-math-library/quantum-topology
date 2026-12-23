/-
The span of the classes of the framed knots with a given core, in a quotient of a normed space
by a lattice.
-/
import Canon.Lemmas.Analysis.NormalBand
import Canon.Lemmas.Skein.CoverCoreFamily
import Canon.Lemmas.Skein.ModuleLift

/-!
# Framed knots with a given core, through a covering

Let `π : V → M` be a map from an inner product space to an oriented manifold whose fibres are the
cosets of an additive subgroup `Γ` (`Skein.IsLatticeCover`).  A *core* is a smooth curve
`K : ℝ → V` which closes up modulo `Γ`, has nowhere vanishing velocity and is injective modulo
`Γ`; a transverse field `w` along it gives the band `(s, t) ↦ K s + t • w s`
(`NormalBand.bandMap`).  The classes in the skein module of `M` of all framed knots obtained in
this way from one core span the submodule `Skein.coreKnotSpan`.

The main result says that this submodule does not change along a smooth family of cores: the
framing cannot be followed along the family by a formula, but on short intervals of time a field
orthogonal to the core stays transverse, and isotopy is an equivalence relation.

## Main definitions and results

* `Skein.IsCoreFamily Γ K`: the curves `K u`, `0 ≤ u ≤ 1`, form a smooth family of cores.
* `Skein.coreKnotClasses hπ o R A K`: the classes of the framed knots with core `K`.
* `Skein.coreKnotSpan hπ o R A K`: the span of the classes of the framed knots with core `K`.
* `Skein.coreKnotSpan_eq_of_isCoreFamily`: the span is the same at both ends of a family of cores.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The curves `K u : ℝ → V`, for `0 ≤ u ≤ 1`, form a smooth family of cores modulo the additive
subgroup `Γ`: the map `(u, s) ↦ K u s` is smooth; going once around adds one and the same element
of `Γ` for all `u`; and for `0 ≤ u ≤ 1` the velocity of `K u` vanishes nowhere and two points of
`K u` differ by an element of `Γ` only at parameters differing by an integer. -/
def IsCoreFamily (Γ : AddSubgroup V) (K : ℝ → ℝ → V) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × ℝ => K p.1 p.2) ∧
  (∃ v ∈ Γ, ∀ u s, K u (s + 1) = K u s + v) ∧
  (∀ u ∈ Icc (0 : ℝ) 1, ∀ s, deriv (K u) s ≠ 0) ∧
  ∀ u ∈ Icc (0 : ℝ) 1, ∀ s s', K u s - K u s' ∈ Γ → ∃ k : ℤ, s' = s + k

variable {π : V → M} {Γ : AddSubgroup V}

/-- The classes, in the skein module of `M`, of the framed knots with core `K`. -/
def coreKnotClasses (_hπ : IsLatticeCover I π Γ) (o : Manifold.Orientation I M) (R : Type*)
    [CommRing R] (A : Rˣ) (K : ℝ → V) : Set (SkeinModule o R A) :=
  {x | ∃ (w : ℝ → V) (L : FramedLink I M), ContDiff ℝ ∞ w ∧
    (∀ s, w (s + 1) = w s) ∧ IsBandFamilyMod Γ ![NormalBand.bandMap K w] ∧
    (L : Set M) = π '' bandSet ![NormalBand.bandMap K w] ∧ x = SkeinModule.mk o R A L}

/-- The span, in the skein module of `M`, of the classes of the framed knots with core `K`: the
framed links which are the images under `π` of the bands `(s, t) ↦ K s + t • w s`, `|t| ≤ 1`,
for the smooth fields `w` of period `1` along `K` for which this band is a band modulo `Γ`. -/
def coreKnotSpan (_hπ : IsLatticeCover I π Γ) (o : Manifold.Orientation I M) (R : Type*)
    [CommRing R] (A : Rˣ) (K : ℝ → V) : Submodule R (SkeinModule o R A) :=
  Submodule.span R (coreKnotClasses _hπ o R A K)

/-- The class of a framed knot with core `K` lies in `Skein.coreKnotSpan`. -/
theorem mk_mem_coreKnotSpan (hπ : IsLatticeCover I π Γ) (o : Manifold.Orientation I M) (R : Type*)
    [CommRing R] (A : Rˣ) {K w : ℝ → V} (hw : ContDiff ℝ ∞ w) (hwp : ∀ s, w (s + 1) = w s)
    (hb : IsBandFamilyMod Γ ![NormalBand.bandMap K w]) {L : FramedLink I M}
    (hL : (L : Set M) = π '' bandSet ![NormalBand.bandMap K w]) :
    SkeinModule.mk o R A L ∈ coreKnotSpan hπ o R A K :=
  Submodule.subset_span ⟨w, L, hw, hwp, hb, hL, rfl⟩

/-- One half of `Skein.coreKnotClasses_eq_of_isCoreFamily`: every framed knot with core `K 0` is
isotopic to a framed knot with core `K 1`. -/
theorem coreKnotClasses_subset_of_isCoreFamily [T2Space M] (hπ : IsLatticeCover I π Γ)
    (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ) {K : ℝ → ℝ → V}
    (hK : IsCoreFamily Γ K) :
    coreKnotClasses hπ o R A (K 0) ⊆ coreKnotClasses hπ o R A (K 1) := by
  obtain ⟨hsm, ⟨v, -, hv⟩, hder, hinj⟩ := hK
  rintro x ⟨w, L, -, hwp, hb, hL, rfl⟩
  obtain ⟨w', hw', hwp', hb', hiso⟩ := hπ.exists_isotopic_single_of_coreFamily hsm
    (fun u _ s => hv u s) hder hinj hwp hb
  refine ⟨w', hπ.link hb', hw', hwp', hb', rfl, ?_⟩
  rw [FramedLink.ext (L' := hπ.link hb) hL]
  exact SkeinModule.mk_eq_of_isotopic o R A hiso

/-- A family of cores run backwards is a family of cores. -/
theorem IsCoreFamily.reverse {K : ℝ → ℝ → V} (hK : IsCoreFamily Γ K) :
    IsCoreFamily Γ fun u => K (1 - u) := by
  obtain ⟨hsm, ⟨v, hvΓ, hv⟩, hder, hinj⟩ := hK
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  refine ⟨?_, ⟨v, hvΓ, fun u s => hv (1 - u) s⟩, fun u hu s => hder (1 - u) (hmem u hu) s,
    fun u hu s s' h => hinj (1 - u) (hmem u hu) s s' h⟩
  exact hsm.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)

/-- The classes of the framed knots with core `K u` are the same at both ends of a family of
cores. -/
theorem coreKnotClasses_eq_of_isCoreFamily [T2Space M] (hπ : IsLatticeCover I π Γ)
    (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ) {K : ℝ → ℝ → V}
    (hK : IsCoreFamily Γ K) :
    coreKnotClasses hπ o R A (K 0) = coreKnotClasses hπ o R A (K 1) :=
  (coreKnotClasses_subset_of_isCoreFamily hπ o R A hK).antisymm
    (by simpa using coreKnotClasses_subset_of_isCoreFamily hπ o R A hK.reverse)

/-- **The framed knots along a family of cores.**  Along a smooth family of cores modulo `Γ` the
span of the classes of the framed knots with core `K u` is the same at `u = 0` and at `u = 1`:
every framed knot with core `K 0` is isotopic to a framed knot with core `K 1`, and conversely. -/
theorem coreKnotSpan_eq_of_isCoreFamily [T2Space M] (hπ : IsLatticeCover I π Γ)
    (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ) {K : ℝ → ℝ → V}
    (hK : IsCoreFamily Γ K) : coreKnotSpan hπ o R A (K 0) = coreKnotSpan hπ o R A (K 1) :=
  congrArg (Submodule.span R) (coreKnotClasses_eq_of_isCoreFamily hπ o R A hK)

end Skein
