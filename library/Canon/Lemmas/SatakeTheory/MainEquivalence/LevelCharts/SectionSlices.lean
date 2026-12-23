import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.GerbeChart
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.FrameFunctors
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.SectionMatrix

/-!
# Slices of the level frames

A frame of the sections of a twist is normalised for some of the coordinates in a level frame if
these form the unit matrix.  A universal level frame with a normalised frame of sections, and
coordinates that pair with the functions of the parts to one, is a slice.  Slices lift along
thickenings.

## Main definitions

* `SatakeTheory.MainEquivalence.IsNormalized`: normalised frames of sections.
* `SatakeTheory.MainEquivalence.IsSectionSlice`: the universal property.

## Main results

* `SatakeTheory.MainEquivalence.IsNormalized.map`, `SatakeTheory.MainEquivalence.PairsToOne.map`: base
  change.
* `SatakeTheory.MainEquivalence.IsSectionSlice.hasInfinitesimalLifting`: thickenings.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (FrameScheme)
open SatakeTheory.CoarseFunctor.Presentation

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} [IsAlgClosed k]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {c : Fin n → Fin n → H}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} {N a : ℕ} {m : ℤ}

/-- Sections over the two charts. -/
abbrev SectionPairs (C : TwoChartCover X.hom) (c : Fin n → Fin n → H) (z : SquareRootPoint L) :
    Type u :=
  (restriction C z.point).family.P₀.rows c × (restriction C z.point).family.P₁.rows c

/-- A frame `v` of the sections of the twist `m` without first cohomology one twist below, whose
coordinates `I` in the level frame are the unit matrix. -/
structure IsNormalized (m : ℤ) (I : Fin a → Fin N × Fin (levelRank n C)) {z : SquareRootPoint L}
    (γ : LevelFrame C L c N z) (v : Fin a → SectionPairs C c z) : Prop where
  surjective_cech : Function.Surjective ((restriction C z.point).family.cech c (m - 1))
  isFrame : (restriction C z.point).family.IsFrame c m v
  exists_matrix : ∃ A, IsLevelMatrix γ.frame v A ∧ A.submatrix _root_.id I = 1

/-- The coordinates `y` pair with the functions of the parts at the framed family to one. -/
def PairsToOne (Q : FrameScheme C.toTwoChartCurve c m a) {z : SquareRootPoint L}
    (v : Fin a → SectionPairs C c z) (y : Fin (Nat.card Q.ι) → z.point.algebra) : Prop :=
  ∀ x : Q.A →ₐ[k] z.point.algebra, Q.IsPoint x (restriction C z.point).family v →
    ∑ i, x (partFunctions Q i) * y i = 1

variable (hc : FDComod.IsComatrix (k := k) c)

/-- A level frame with a normalised frame of sections and coordinates is a *slice* if it is
universal with these data. -/
structure IsSectionSlice (Q : FrameScheme C.toTwoChartCurve c m a)
    (I : Fin a → Fin N × Fin (levelRank n C)) {s : SquareRootPoint L} (β : LevelFrame C L c N s)
    (v : Fin a → SectionPairs C c s) (y : Fin (Nat.card Q.ι) → s.point.algebra) : Prop where
  isNormalized : IsNormalized m I β v
  pairsToOne : PairsToOne Q v y
  existsUnique_hom {z : SquareRootPoint L} {γ : LevelFrame C L c N z}
    {v₁ : Fin a → SectionPairs C c z} (hv : IsNormalized m I γ v₁)
    {y₁ : Fin (Nat.card Q.ι) → z.point.algebra} (hy : PairsToOne Q v₁ y₁) :
    ∃! g : s ⟶ z, (levelFrames C hc L N).map g β = γ ∧
      ((restriction C s.point).hom (restriction C z.point) g.point).mapPair ∘ v = v₁ ∧
        ∀ i, g.point.map.hom (y i) = y₁ i

/-- The sections over the two charts under a morphism. -/
abbrev mapSections {z w : SquareRootPoint L} (g : z ⟶ w) (v : Fin a → SectionPairs C c z) :
    Fin a → SectionPairs C c w :=
  ((restriction C z.point).hom (restriction C w.point) g.point).mapPair ∘ v

theorem mapSections_comp {z w x : SquareRootPoint L} (f : z ⟶ w) (g : w ⟶ x)
    (v : Fin a → SectionPairs C c z) : mapSections (f ≫ g) v = mapSections g (mapSections f v) :=
  Restriction.mapPair_hom_comp _ _ _ _ _ v

include hc in
/-- Normalised frames are kept by morphisms. -/
theorem IsNormalized.map {I : Fin a → Fin N × Fin (levelRank n C)} {z w : SquareRootPoint L}
    {γ : LevelFrame C L c N z} {v : Fin a → SectionPairs C c z} (h : IsNormalized m I γ v)
    (g : z ⟶ w) : IsNormalized m I ((levelFrames C hc L N).map g γ) (mapSections g v) where
  surjective_cech := ((restriction C z.point).hom (restriction C w.point) g.point).surjective_cech
    hc h.surjective_cech
  isFrame := ((restriction C z.point).hom (restriction C w.point) g.point).isFrame hc
    (TwoChartTorsor.surjective_cech_mono h.surjective_cech (by omega)) h.isFrame
  exists_matrix := by
    obtain ⟨A, hA, hI⟩ := h.exists_matrix
    exact ⟨_, hA.map _, (congrArg (Matrix.map · g.point.map.hom) hI).trans
      (Matrix.map_one _ (map_zero _) (map_one _))⟩

theorem pairsToOne_iff {Q : FrameScheme C.toTwoChartCurve c m a} {z : SquareRootPoint L}
    {v : Fin a → SectionPairs C c z} {y : Fin (Nat.card Q.ι) → z.point.algebra}
    {I : Fin a → Fin N × Fin (levelRank n C)} {γ : LevelFrame C L c N z} (h : IsNormalized m I γ v)
    {x : Q.A →ₐ[k] z.point.algebra} (hx : Q.IsPoint x (restriction C z.point).family v) :
    PairsToOne Q v y ↔ ∑ i, x (partFunctions Q i) * y i = 1 := by
  refine ⟨fun h' => h' x hx, fun h' x' hx' => ?_⟩
  rwa [(Q.existsUnique_point h.surjective_cech h.isFrame).unique hx' hx]

include hc in
/-- Coordinates that pair to one are kept by morphisms. -/
theorem PairsToOne.map {Q : FrameScheme C.toTwoChartCurve c m a}
    {I : Fin a → Fin N × Fin (levelRank n C)} {z w : SquareRootPoint L} {γ : LevelFrame C L c N z}
    {v : Fin a → SectionPairs C c z} {y : Fin (Nat.card Q.ι) → z.point.algebra}
    (h : PairsToOne Q v y) (hv : IsNormalized m I γ v) (g : z ⟶ w) :
    PairsToOne Q (mapSections g v) (g.point.map.hom ∘ y) := by
  have h1 := Q.existsUnique_point hv.surjective_cech hv.isFrame
  obtain ⟨x, hx, -⟩ := h1
  refine (pairsToOne_iff (hv.map hc g)
    (Q.map ((restriction C z.point).hom (restriction C w.point) g.point) hx)).2 ?_
  refine Eq.trans ?_ ((congrArg g.point.map.hom (h x hx)).trans (map_one _))
  simp [map_sum]

/-- Normalised frames lift along thickenings. -/
private theorem IsNormalized.exists_lift {I : Fin a → Fin N × Fin (levelRank n C)}
    {z z₀ : SquareRootPoint L} (p : z ⟶ z₀) (hp : Function.Surjective p.point.map.hom)
    (hI : RingHom.ker p.point.map.hom ≤ Ideal.jacobson ⊥) {γ : LevelFrame C L c N z}
    {v₀ : Fin a → SectionPairs C c z₀}
    (h : IsNormalized m I ((levelFrames C hc L N).map p γ) v₀) :
    ∃ v, IsNormalized m I γ v ∧ mapSections p v = v₀ := by
  let P := (restriction C z.point).hom (restriction C z₀.point) p.point
  have hT := P.surjective_cech_of_ker_le hc hp hI h.surjective_cech
  have h1 := P.exists_frame_lift hc hp hI (TwoChartTorsor.surjective_cech_mono hT (by omega))
    h.isFrame
  obtain ⟨v, hv, rfl⟩ := h1
  have h2 := γ.isLevelFrame.existsUnique_isLevelMatrix v
  obtain ⟨A, hA, -⟩ := h2
  have h3 := h.exists_matrix
  obtain ⟨A₀, hA₀, hI₀⟩ := h3
  have h4 := (((levelFrames C hc L N).map p γ).isLevelFrame.existsUnique_isLevelMatrix _).unique
    (hA.map P) hA₀
  subst h4
  have hB : (A.submatrix _root_.id I).map p.point.map.hom = 1 := hI₀
  have hU : IsUnit (A.submatrix _root_.id I) := by
    refine (Matrix.isUnit_iff_isUnit_det _).2 (Ideal.isUnit_of_sub_one_mem_jacobson_bot _ (hI ?_))
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    exact (AlgHom.map_det _ _).trans ((congrArg Matrix.det hB).trans Matrix.det_one)
  obtain ⟨U, hU⟩ := hU
  refine ⟨(restriction C z.point).family.twistFrame c ↑U⁻¹ v, ⟨hT, hv.changeFrame U⁻¹, _,
    hA.changeFrame _, ?_⟩, ?_⟩
  · refine (Matrix.submatrix_mul_equiv _ A _root_.id (Equiv.refl _) I).symm.trans ?_
    exact (congrArg (_ * ·) hU.symm).trans U.inv_mul
  · have h5 : ((↑U⁻¹ : Matrix (Fin a) (Fin a) _).map p.point.map.hom) = 1 := by
      have h6 := congrArg (Matrix.map · p.point.map.hom) U.inv_mul
      rw [Matrix.map_mul, hU, hB] at h6
      simpa using h6
    exact (P.mapPair_twistFrame _ v).trans ((congrArg (fun V =>
      (restriction C z₀.point).family.twistFrame c V (P.mapPair ∘ v)) h5).trans
        (TwoChartTorsor.twistFrame_one _))

/-- Coordinates that pair to one lift along thickenings. -/
private theorem PairsToOne.exists_lift {Q : FrameScheme C.toTwoChartCurve c m a}
    {I : Fin a → Fin N × Fin (levelRank n C)} {z z₀ : SquareRootPoint L} (p : z ⟶ z₀)
    (hp : Function.Surjective p.point.map.hom)
    (hI : RingHom.ker p.point.map.hom ≤ Ideal.jacobson ⊥) {γ : LevelFrame C L c N z}
    {v : Fin a → SectionPairs C c z} (hv : IsNormalized m I γ v)
    {y₀ : Fin (Nat.card Q.ι) → z₀.point.algebra} (h : PairsToOne Q (mapSections p v) y₀) :
    ∃ y, PairsToOne Q v y ∧ ∀ i, p.point.map.hom (y i) = y₀ i := by
  have h1 := Q.existsUnique_point hv.surjective_cech hv.isFrame
  obtain ⟨x, hx, -⟩ := h1
  choose y hy using fun i => hp (y₀ i)
  have h2 : p.point.map.hom (∑ i, x (partFunctions Q i) * y i) = 1 := by
    refine Eq.trans ?_
      (h _ (Q.map ((restriction C z.point).hom (restriction C z₀.point) p.point) hx))
    simp [map_sum, hy]
  have h3 : IsUnit (∑ i, x (partFunctions Q i) * y i) :=
    Ideal.isUnit_of_sub_one_mem_jacobson_bot _ (hI (by
      rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
      exact h2))
  obtain ⟨r, hr⟩ := h3.exists_left_inv
  refine ⟨fun i => r * y i, (pairsToOne_iff hv hx).2 ?_, fun i => ?_⟩
  · simpa only [mul_left_comm _ r, ← Finset.mul_sum] using hr
  · have h4 := congrArg p.point.map.hom hr
    rw [map_mul, h2, mul_one, map_one] at h4
    rw [map_mul, h4, one_mul, hy]

/-- **Slices lift** along square-zero thickenings. -/
theorem IsSectionSlice.hasInfinitesimalLifting {Q : FrameScheme C.toTwoChartCurve c m a}
    {I : Fin a → Fin N × Fin (levelRank n C)}
    {s : (elementsPrestack _ (levelFrames C hc L N)).obj} {v : Fin a → SectionPairs C c s.1}
    {y : Fin (Nat.card Q.ι) → s.1.point.algebra} (h : IsSectionSlice hc Q I s.2 v y) :
    (elementsPrestack _ (levelFrames C hc L N)).HasInfinitesimalLifting s := by
  rintro ⟨(t : SquareRootPoint L), γ⟩ ⟨(t₀ : SquareRootPoint L), γ₀⟩
    ⟨(p : t ⟶ t₀), (hp : (levelFrames C hc L N).map p γ = γ₀)⟩ hs hz
    ⟨(f : s.1 ⟶ t₀), (hf : (levelFrames C hc L N).map f s.2 = γ₀)⟩
  subst hp
  replace hs : Function.Surjective p.point.map.hom := hs
  have hI : RingHom.ker p.point.map.hom ≤ Ideal.jacobson ⊥ := fun x hx =>
    Ideal.radical_le_jacobson (mem_nilradical.2 ⟨2, (pow_two x).trans (hz x x hx hx)⟩)
  have h1 : IsNormalized m I ((levelFrames C hc L N).map p γ) (mapSections f v) :=
    hf ▸ h.isNormalized.map hc f
  have h2 := h.pairsToOne.map hc h.isNormalized f
  have h3 := h1.exists_lift hc p hs hI
  obtain ⟨v₁, hv₁, e⟩ := h3
  have h4 := PairsToOne.exists_lift p hs hI hv₁ (y₀ := f.point.map.hom ∘ y) (by rwa [e])
  obtain ⟨y₁, hy₁, e'⟩ := h4
  have h5 := h.existsUnique_hom hv₁ hy₁
  obtain ⟨g, ⟨hg, hgv, hgy⟩, -⟩ := h5
  have h6 : (levelFrames C hc L N).map (g ≫ p) s.2 = (levelFrames C hc L N).map p γ :=
    (Functor.map_comp_apply _ g p s.2).trans (congrArg ((levelFrames C hc L N).map p) hg)
  have h7 : mapSections (g ≫ p) v = mapSections f v :=
    (mapSections_comp g p v).trans ((congrArg (mapSections p) hgv).trans e)
  have h8 : g ≫ p = f := (h.existsUnique_hom h1 h2).unique
    ⟨h6, h7, fun i => (congrArg p.point.map.hom (hgy i)).trans (e' i)⟩ ⟨hf, rfl, fun _ => rfl⟩
  exact ⟨⟨g, hg⟩, Subtype.ext h8⟩

end SatakeTheory.MainEquivalence

end
