/-
Regular plumbed families of rectangles for a bound at the marked points.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Proofs.Ends
import Canon.Lemmas.FloerTheory.SignedRectangles.Proofs.Plumbing

/-!
# Plumbed families for rectangles of bounded domain

In a diagram that is admissible for one `Spinᶜ` structure only, the rectangles of one multiplicity
at the basepoint need not have bounded energy.  Those that wind at most `β` times about each marked
point have, and so have their pieces.  So some family plumbed from four regular ones is regular in
these classes.  Finitely many of its rigid rectangles are bounded so, and the bounded classes of
index zero have the ends of the six kinds of configurations (Ozsváth and Szabó, *Holomorphic disks
and topological invariants for closed three-manifolds*, Section 8.4).

## Main results

* `RefinedNotions.isKeptByPieces_windsUpTo`: the bound passes to the pieces.
* `RefinedNotions.exists_isPlumbing_windsUpTo`: the family.
* `RefinedNotions.finite_rectangles_windsUpTo`: the rigid rectangles.
* `RefinedNotions.hasEndsOver_windsUpTo`: the ends.
-/

open Complex Set Metric Filter Topology HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality.Associativity FloerTheory.SignedRectangles
open scoped Manifold ContDiff Topology ENNReal NNReal Real

noncomputable section

namespace RefinedNotions

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l o : Fin N}
  {J : Fin N → Fin N → D.PathOn}
  (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  (hij : i < j) (hjl : j < l) (hlo : l < o)
include hJ hij hjl hlo

/-- **A bound at the marked points passes to the pieces** of a class. -/
theorem isKeptByPieces_windsUpTo (β : ℤ) :
    IsKeptByPieces J fun {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
      {v : D.Generator i o} (R : D.RectClass x y z v) => WindsUpTo Δ β R := by
  have off : ∀ {q : D.Surface}, q ∉ (⋃ e, familySet D.curve e) → ∀ e c,
      q ∉ (range ∘ D.curve e) c := fun hq e c => D.notMem_circle hq e c
  exact
    { first := fun u hu hs => WindsUpTo.of_splice Δ hij.ne (hJ i j) (fun t ht n r =>
        hasRectangleWinding_spliceRectangleFirst (off ht i) (off ht j) (off ht l) (off ht o)) hu hs
      second := fun u hu hs => WindsUpTo.of_splice Δ hjl.ne (hJ j l) (fun t ht n r =>
        hasRectangleWinding_spliceRectangleSecond (off ht i) (off ht j) (off ht l) (off ht o)) hu hs
      third := fun u hu hs => WindsUpTo.of_splice Δ hlo.ne (hJ l o) (fun t ht n r =>
        hasRectangleWinding_spliceRectangleThird (off ht i) (off ht j) (off ht l) (off ht o)) hu hs
      last := fun u hu hs => WindsUpTo.of_splice Δ ((hij.trans hjl).trans hlo).ne (hJ i o)
        (fun t ht n r hn hr => add_comm n r ▸ hasRectangleWinding_spliceRectangleLast (off ht i)
          (off ht j) (off ht l) (off ht o) hr hn) hu hs }

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) [Subsingleton (Fin D.k)]
  (m : Fin D.k) (hpath : ∀ a b (h : a < b), Δ.IsRegularPath p a b h.ne (J a b))
  {K₁ K₂ K₃ K₄ : D.FamilyOn}
include hp hp' m hpath

/-- **A regular plumbed family exists** for each bound at the marked points, without
admissibility. -/
theorem exists_isPlumbing_windsUpTo (hK₁ : Δ.IsRegularFamily p J i j l K₁)
    (hK₂ : Δ.IsRegularFamily p J i l o K₂) (hK₃ : Δ.IsRegularFamily p J j l o K₃)
    (hK₄ : Δ.IsRegularFamily p J i j o K₄) (β : ℕ) : ∃ (σ : ℝ → ℝ) (T a b : ℝ) (Jr : _),
    IsPlumbing Δ p i j l o J K₁ K₂ K₃ K₄ (fun R => WindsUpTo Δ β R) σ T a b Jr := by
  have hio := (hij.trans hjl).trans hlo
  have hpos : ∀ a b, a < b → D.HasPositiveIndex a b (J a b) := fun a b h =>
    (hpath a b h).hasPositiveIndex hp hp'
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨T, hT, g₁, g₂, g₃, g₄, J₀, σ, lo, hi, hlo0, -, hhi, hJ₀, hsmall, hlarge⟩ :=
    Δ.exists_plumbedFamily hJ hK₁.2 hK₂.2 hK₃.2 hK₄.2
  have hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] c) := fun c => by fin_cases c <;> exact hJ _ _
  obtain ⟨hVo, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨C₀, hC₀⟩ := exists_isTamedField_rectangleFamily (G := G) hdiag hg hJ₀ hP hVo (hJ i l)
    (hJ j o) (hJ i j) (hJ j l) (hJ l o) (hJ i o) g₁ g₂ g₃ g₄ hlo0 hhi
    (fun h h0 hh => ⟨(hsmall h h0 hh).1, (hsmall h h0 hh).2.2⟩) fun h hh => (hlarge h hh).2
  obtain ⟨E₀, hE₀⟩ := exists_energy_bound Δ G hij.ne hjl.ne hlo.ne hio.ne hJ₀ hP hC₀ β
  obtain ⟨H, hH⟩ := exists_height_isRegularRectangle Δ G hp hp' m hJ hpos hJ₀ he hE₀ hij hjl hlo
    g₁ g₂ hK₁.1 hK₂.1 fun S (hS : S > hi / 2) z hz => by
      simpa using (hlarge (2 * S) (by linarith)).2 z hz
  obtain ⟨L, hL0, hL⟩ := exists_height_isRegularRectangle_turned Δ G hp hp' m hJ hpos hJ₀ he hE₀
    hij hjl hlo hlo0 g₃ g₄ hK₃.1 hK₄.1 fun h h0 hh => (hsmall h h0 hh).2.2
  exact ⟨σ, T, exists_isPlumbing_of_heights Δ hp hp' hJ hij hjl hlo hT g₁ g₂ g₃ g₄ hlo0 hhi hJ₀
    hsmall hlarge hH hL0 hL⟩

variable {β : ℕ} {σ : ℝ → ℝ} {T a b : ℝ} {Jr : RectangleFields D.Surface D.d}
  (hPl : IsPlumbing Δ p i j l o J K₁ K₂ K₃ K₄ (fun R => WindsUpTo Δ β R) σ T a b Jr)
include hPl

/-- **The bounded rigid rectangles are finitely many.** -/
theorem finite_rectangles_windsUpTo (x : D.Generator i j) (y : D.Generator j l)
    (z : D.Generator l o) (v : D.Generator i o) :
    {t : Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v |
      WindsUpTo Δ β t.1.1}.Finite := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨C, htame⟩ := hPl.tamed G
  obtain ⟨E, hE⟩ := exists_energy_bound Δ G hij.ne hjl.ne hlo.ne ((hij.trans hjl).trans hlo).ne
    hPl.family (fun c => by fin_cases c <;> exact hJ _ _) htame β
  exact finite_rectangles_of_windsUpTo Δ hij hjl hlo hPl.family hJ G he hE
    (fun a b h => (hpath a b h).hasPositiveIndex hp hp') hPl.pos
    (fun x y z v R hR μ hμ hi q hq => Ioo_subset_Icc_self (hPl.band x y z v R hR μ hμ hi q hq))
    hp hp' hPl.regular m x y z v

/-- **The ends of the bounded classes of index zero.** -/
theorem hasEndsOver_windsUpTo (hK₁ : Δ.IsRegularFamily p J i j l K₁)
    (hK₂ : Δ.IsRegularFamily p J i l o K₂) (hK₃ : Δ.IsRegularFamily p J j l o K₃)
    (hK₄ : Δ.IsRegularFamily p J i j o K₄)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {k : D.RectClass x y z v}
    (hk : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k 0)
    (hkβ : WindsUpTo Δ β k) :
    D.HasEndsOver (he i j hij.ne).isClosedEmbedding.isEmbedding (D.indexSelection i j l o) J Jr
      K₁ K₂ K₃ K₄ k := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨C, htame⟩ := hPl.tamed G
  obtain ⟨E, hE⟩ := exists_energy_bound Δ G hij.ne hjl.ne hlo.ne ((hij.trans hjl).trans hlo).ne
    hPl.family (fun c => by fin_cases c <;> exact hJ _ _) htame β
  exact hasEndsOver_of_windsUpTo Δ hij hjl hlo hp hp' m hJ hpath hPl.family G hPl.first hPl.second
    hPl.third hPl.fourth hPl.pos (TJ := b / 2)
    (fun S hS z hz => by simpa using (hPl.large (2 * S) (by linarith)).2 z hz)
    (fun t h0 ht => (hPl.small t h0 ht).2.2) hK₁.1 hK₂.1 hK₃.1 hK₄.1 hPl.regular hPl.frames he hE hk
    hkβ

end RefinedNotions
