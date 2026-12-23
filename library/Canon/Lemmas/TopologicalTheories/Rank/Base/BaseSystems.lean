/-
The four classes of the base model with their tubes in the sphere.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.BaseTubes
import Canon.Lemmas.TopologicalTheories.Rank.Base.SeamClasses
import Canon.Lemmas.Knot.Stereographic

/-!
# The classes with their tubes

The supports of the meridian and rim classes meet the boundary of the solid torus times the circle
only in the open seam, and through the band their traces on the sphere are the cores of tubes with
integral classes: one tube for a meridian class, two for a rim class.

## Main definitions

* `FarTopology.Rank.Base.stereoMap`: space in the sphere.
* `FarTopology.Rank.Base.classCochain`: scalar cochains of tubes, each at a group element.

## Main results

* `FarTopology.Rank.Base.isAdmissible_meridianSweep`, `isAdmissible_rimSweep`.
* `FarTopology.Rank.Base.exists_meridianSystem`, `exists_rimSystem`.
-/

open CategoryTheory Simplicial Opposite Set Real Topology AlgebraicTopology GroupRing
open SingularSimplex Knot
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open Knot.SliceBoundary (arcPoint)
open scoped Manifold

noncomputable section

namespace FarTopology.Rank.Base

open Knot.CappedTube (Sphere₃)
open Surface (StandardCut.carrier)

/-- The first rational cohomology of the three sphere vanishes. -/
instance : Subsingleton (singularCohomologyB ℚ Sphere₃ ℚ 1) :=
  subsingleton_cohomology_one_threeSphere

/-- Space in the sphere. -/
def stereoMap : C(EuclideanSpace ℝ (Fin 3), Sphere₃) :=
  ⟨stereoInv, isOpenEmbedding_stereoInv.continuous⟩

/-- Space is an open part of the sphere. -/
theorem isOpenEmbedding_stereoMap : IsOpenEmbedding stereoMap := isOpenEmbedding_stereoInv

/-- Scalar cochains at group elements, added. -/
def classCochain {X Γ ι : Type} [TopologicalSpace X] [Fintype ι] {n : ℕ} (g : ι → Γ)
    (l : ι → singularCochain X ℂ n) : singularCochain X (MonoidAlgebra ℂ Γ) n :=
  ∑ i, fun σ => MonoidAlgebra.single (g i) (l i σ)

/-- The value of the added cochains on a simplex. -/
theorem classCochain_apply {X Γ ι : Type} [TopologicalSpace X] [Fintype ι] {n : ℕ} (g : ι → Γ)
    (l : ι → singularCochain X ℂ n) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    classCochain g l σ = ∑ i, MonoidAlgebra.single (g i) (l i σ) :=
  Finset.sum_apply σ Finset.univ fun i σ => MonoidAlgebra.single (g i) (l i σ)

/-- The coboundary of cochains at group elements in the trivial system. -/
theorem equivariantCoboundary_classCochain {X Γ ι : Type} [TopologicalSpace X] [Group Γ]
    [Fintype ι] {n : ℕ} (g : ι → Γ) (l : ι → singularCochain X ℂ n) :
    equivariantCoboundary (fun _ => (1 : Γ)) (classCochain g l) =
      classCochain g fun i => singularCoboundary ℂ X ℂ n (l i) := by
  rw [classCochain, ← twistedCoboundary_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => equivariantCoboundary_trivial_single (g i) (l i)

/-- The meridian supports meet the boundary in the open seam. -/
theorem isAdmissible_meridianSweep {c c' : ℝ} (hc : |c| < 1) (hc' : |c'| < 1) :
    IsAdmissible (g := 1) (meridianSweep c c') := by
  refine ⟨isClosed_meridianSweep c c', fun y hy hs => ?_⟩
  obtain ⟨τ, s, hs', h2, h1⟩ := mem_meridianSweep_standard hy hs
  obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = τ := ⟨_, Circle.exp_arg τ⟩
  have hlt : (y.1 : EuclideanSpace ℝ (Fin 3)) 0 < Surface.StandardCut.level 1 := by
    rw [h1, ← Circle.exp_zero, torusMap_exp]
    exact torusPoint_zero_lt_level (Or.inl (by norm_num))
  exact ⟨(⟨y.1.1, hs, hlt.le⟩, s), ⟨hlt, abs_lt.1 (abs_lt_one_of_mem_uIcc hc hc' hs')⟩,
    Prod.ext (Subtype.ext rfl) h2.symm⟩

/-- The rim supports meet the boundary in the open seam. -/
theorem isAdmissible_rimSweep {c c' : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hc' : c' ∈ Ioo (0 : ℝ) 1) :
    IsAdmissible (g := 1) (rimSweep c c') := by
  refine ⟨isClosed_rimSweep c c', fun y hy hs => ?_⟩
  obtain ⟨τ, s, hs', h2, h1⟩ := mem_rimSweep_standard ⟨by linarith [hc.1], hc.2.le⟩
    ⟨by linarith [hc'.1], hc'.2.le⟩ hy hs
  obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = τ := ⟨_, Circle.exp_arg τ⟩
  have hlt : (y.1 : EuclideanSpace ℝ (Fin 3)) 0 < Surface.StandardCut.level 1 := by
    rw [h1, torusMap_exp]
    exact torusPoint_zero_lt_level (Or.inr (by norm_num))
  rw [abs_of_pos hc.1, abs_of_pos hc'.1] at hs'
  have hs1 : |s| < 1 := by
    rcases mem_uIcc.1 hs' with h | h <;> linarith [hc.2, hc'.2]
  exact ⟨(⟨y.1.1, hs, hlt.le⟩, s), ⟨hlt, abs_lt.1 hs1⟩, Prod.ext (Subtype.ext rfl) h2.symm⟩

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L}
  {β : C(StandardCut.carrier 1 × ℝ, T.exterior)} {O : singularChain Sphere₃ 3 → Sphere₃ → Prop}

/-- **A meridian class with its tube.** -/
theorem exists_meridianSystem (hO : IsOrientation O) (hβ : IsOpenEmbedding β) {c : ℝ}
    {x : singularCochain SolidCircle (MonoidAlgebra ℂ (Multiplicative ℤ)) 2}
    (hx : IsWindingCocycle solidCocycle (fun _ => 1) meridianChart (meridianSweep c c)
      (meridianFun c) x)
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (Tk : Tube K) {ρ s : ℝ → ℝ}
    (hρb : ∀ r, |ρ r| < 1 / 4) (hρc : IsOpenEmbedding ρ) (hρ : StrictMono ρ) (hρ0 : ρ 0 = 0)
    (hsc : IsOpenEmbedding s) (hs : StrictMono s) (hs0 : s 0 = c) (hsb : ∀ r, |s r| < 1)
    (htube : ∀ t (z : ℂ), stereoInv (Tk 0 (t, z)) =
      (β (⟨torusPoint (ρ z.re, t), torusPoint_oval_mem (hρb z.re) t⟩, s z.im)).1) :
    tubeBall stereoMap Tk 0 ⊆ seamImage β (meridianSweep c c) ∧
      ∃ (w : singularCochain Sphere₃ ℤ 2) (l : singularCochain Sphere₃ ℂ 1),
        IsTubeClass stereoMap Tk w 1 l ∧
        ∃ 𝒰 : Set (Set (seamInterior 1)), (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = univ ∧
          ∀ σ : (TopCat.toSSet.obj (TopCat.of (seamInterior 1))) _⦋2⦌,
            (∃ U ∈ 𝒰, ∀ t, toMap σ t ∈ U) →
              pullCochain ((bandSolid 1).restrict (seamInterior 1)) x σ =
                pullCochain ((bandSphere β).restrict (seamInterior 1))
                  (classCochain (fun _ : Fin 1 => (1 : Multiplicative ℤ))
                    fun _ => intCochain w) σ := by
  have hb : IsEmbedding ((bandSphere β).restrict (seamInterior 1)) :=
    (isEmbedding_bandSphere hβ).comp IsEmbedding.subtypeVal
  obtain ⟨hsub, w, l, hwl, 𝒰, h𝒰, h𝒰', h⟩ := exists_meridianSeamClass hO
    isOpenEmbedding_stereoMap hb hx Tk hρc.continuous hρ hρ0 hρb hsc.continuous hs hs0 hsb
    fun t z q h1 h2 => (htube t z).trans
      (congrArg (fun p => (β p).1) (Prod.ext (Subtype.ext h1.symm) h2.symm))
  refine ⟨?_, w, l, hwl, 𝒰, h𝒰, h𝒰', fun σ hσ => ?_⟩
  · intro p hp
    rw [tubeBall_eq, Metric.closedBall_zero] at hp
    obtain ⟨⟨τ, ζ⟩, ⟨-, rfl : ζ = 0⟩, rfl⟩ := hp
    obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = τ := ⟨_, Circle.exp_arg τ⟩
    refine ⟨(⟨torusPoint (0, a), torusPoint_oval_mem (w := 0) (by norm_num) a⟩, c),
      ⟨⟨torusPoint_zero_lt_level (Or.inl (by norm_num)), abs_lt.1 (hs0 ▸ hsb 0)⟩, ?_⟩, ?_⟩
    · show _ ∧ _ ∧ _
      refine ⟨?_, ?_, c, left_mem_uIcc, rfl⟩
      · show torusPoint (0, a) 0 = 0
        simp [torusPoint]
      · show 0 ≤ torusPoint (0, a) 1
        simpa [torusPoint] using le_trans (by norm_num) (axisDist_mem a).1
    · show (β _).1 = stereoInv (Tk.circleTubeMap (Circle.exp a, 0))
      rw [Tube.circleTubeMap_exp, htube]
      simp only [Complex.zero_re, Complex.zero_im, hρ0, hs0]
  · rw [h σ hσ]
    show _ = classCochain _ _ _
    rw [classCochain_apply, Fin.sum_univ_one]

/-- **A rim class with its tubes.** -/
theorem exists_rimSystem (hO : IsOrientation O) (hβ : IsOpenEmbedding β) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1)
    {x : singularCochain SolidCircle (MonoidAlgebra ℂ (Multiplicative ℤ)) 2}
    (hx : IsWindingCocycle solidCocycle rimGauge rimChart (rimSweep c c) (rimFun c) x)
    {K : Fin 2 → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (Tk : ∀ i, Tube (K i))
    {ρ s : Fin 2 → ℝ → ℝ} (hρb : ∀ i r, |ρ i r| < 1 / 4) (hρc : ∀ i, IsOpenEmbedding (ρ i))
    (hρ : ∀ i, StrictMono (ρ i)) (hρ0 : ∀ i, ρ i 0 = 0) (hsc : ∀ i, IsOpenEmbedding (s i))
    (hs : ∀ i, StrictMono (s i)) (hs0 : s 0 0 = c) (hs1 : s 1 0 = -c)
    (hsb : ∀ i r, |s i r| < 1) (hsp : ∀ r, 0 < s 0 r) (hsn : ∀ r, s 1 r < 0)
    (htube : ∀ i t (z : ℂ), stereoInv (Tk i 0 (t, z)) =
      (β (⟨torusPoint (t - π / 2, π + ρ i z.re), torusPoint_rim_mem (hρb i z.re) t⟩,
        s i z.im)).1) :
    (∀ i, tubeBall stereoMap (Tk i) 0 ⊆ seamImage β (rimSweep c c)) ∧
      ∃ (w : Fin 2 → singularCochain Sphere₃ ℤ 2) (l : Fin 2 → singularCochain Sphere₃ ℂ 1),
        (∀ i, IsTubeClass stereoMap (Tk i) (w i) (![1, -1] i) (l i)) ∧
        ∃ 𝒰 : Set (Set (seamInterior 1)), (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = univ ∧
          ∀ σ : (TopCat.toSSet.obj (TopCat.of (seamInterior 1))) _⦋2⦌,
            (∃ U ∈ 𝒰, ∀ t, toMap σ t ∈ U) →
              pullCochain ((bandSolid 1).restrict (seamInterior 1)) x σ =
                pullCochain ((bandSphere β).restrict (seamInterior 1))
                  (classCochain ![1, Multiplicative.ofAdd (-1 : ℤ)] fun i => intCochain (w i))
                  σ := by
  have hb : IsEmbedding ((bandSphere β).restrict (seamInterior 1)) :=
    (isEmbedding_bandSphere hβ).comp IsEmbedding.subtypeVal
  obtain ⟨hsub, w, l, hwl, 𝒰, h𝒰, h𝒰', h⟩ := exists_rimSeamClass hO isOpenEmbedding_stereoMap
    hb hc hx Tk (fun i => (hρc i).continuous) hρ hρ0 hρb (fun i => (hsc i).continuous) hs hs0 hs1
    hsb hsp hsn fun i t z q h1 h2 => (htube i t z).trans
      (congrArg (fun p => (β p).1) (Prod.ext (Subtype.ext h1.symm) h2.symm))
  refine ⟨fun i p hp => ?_, w, l, hwl, 𝒰, h𝒰, h𝒰', fun σ hσ => ?_⟩
  · rw [tubeBall_eq, Metric.closedBall_zero] at hp
    obtain ⟨⟨τ, ζ⟩, ⟨-, rfl : ζ = 0⟩, rfl⟩ := hp
    obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = τ := ⟨_, Circle.exp_arg τ⟩
    refine ⟨(⟨torusPoint (a - π / 2, π), by
        simpa using torusPoint_rim_mem (w := 0) (by norm_num) a⟩, s i 0),
      ⟨⟨torusPoint_zero_lt_level (Or.inr (by norm_num)), abs_lt.1 (hsb i 0)⟩, ?_⟩, ?_⟩
    · refine ⟨?_, ?_⟩
      · show axisHeight π = 0
        simp [axisHeight]
      · show (arcPoint (s i 0) : ℂ).re + 2 * (3 * √(torusPoint (a - π / 2, π) 0 ^ 2 +
          torusPoint (a - π / 2, π) 1 ^ 2) - 1) ∈ uIcc (arcPoint c : ℂ).re (arcPoint c : ℂ).re
        rw [sq_add_sq_torusPoint, sqrt_sq (by linarith [(axisDist_mem π).1]), uIcc_self,
          mem_singleton_iff, axisDist, cos_pi]
        norm_num
        fin_cases i <;> simp [hs0, hs1, SliceBoundary.re_arcPoint]
    · show (β _).1 = stereoInv ((Tk i).circleTubeMap (Circle.exp a, 0))
      rw [Tube.circleTubeMap_exp, htube]
      simp only [Complex.zero_re, Complex.zero_im, hρ0, add_zero]
  · rw [h σ hσ]
    show _ = classCochain _ _ _
    rw [classCochain_apply]

end FarTopology.Rank.Base

end
