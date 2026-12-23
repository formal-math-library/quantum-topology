import Canon.LanglandsStatement.Satake.WeightFunctor
import Canon.Lemmas.LanglandsStatement.Satake.LoopPointCharts
import Canon.Lemmas.LanglandsStatement.Satake.WindowPlucker
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.Schubert.Bridge.BandChart
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.Schubert.Bridge.BandTopology

/-!
# The embedding of the bounded part of the affine Grassmannian

The classes of the loops of level `N`, with the Zariski topology of the points of the affine
Grassmannian, are embedded as a closed subspace of the closed points of the lattice ambient.

## Main results

* `MatrixRealisation.IsModel.loopClosedPoint_eq_iff`: injectivity.
* `MatrixRealisation.IsModel.closure_levelPoints_inter_closedPoints`: closed sets have closed
  images.
* `MatrixRealisation.IsModel.isClosed_image_preimage`: closed sets have closed preimages.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial Topology

open LaurentSeries (InBand bandWindow window_injective)

universe u

namespace SatakePackage.MvPolynomial

attribute [local instance] AffineVariety.zariskiTopology

variable {k : Type*} [Field k]

/-- A closed point of a chart is given by coordinates. -/
theorem exists_pointToPoint [IsAlgClosed k] {σ : Type*} [Finite σ]
    {p : PrimeSpectrum (MvPolynomial σ k)}
    (hp : IsClosed ({p} : Set (PrimeSpectrum (MvPolynomial σ k)))) :
    ∃ x : σ → k, p = MvPolynomial.pointToPoint x := by
  obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal (K := k)
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal p).1 hp)
  exact ⟨x, PrimeSpectrum.ext hx⟩

/-- The coordinates of the points of a closed subset of a chart form a closed set. -/
theorem isClosed_preimage_pointToPoint {σ : Type*} {Z : Set (PrimeSpectrum (MvPolynomial σ k))}
    (hZ : IsClosed Z) : IsClosed {x : σ → k | MvPolynomial.pointToPoint x ∈ Z} := by
  obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).1 hZ
  convert AffineVariety.isClosed_zeroLocus I using 1
  ext x
  simp only [Set.mem_ofPred_eq, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
    MvPolynomial.mem_zeroLocus_iff]
  exact ⟨fun h p hp => MvPolynomial.mem_vanishingIdeal_iff.1 (h hp) x rfl,
    fun h p hp => MvPolynomial.mem_vanishingIdeal_iff.2 fun y hy => by
      rw [Set.mem_singleton_iff.1 hy]; exact h p hp⟩

/-- The points with coordinates in a closed set are dense in no larger set of such points. -/
theorem mem_of_pointToPoint_mem_closure {σ : Type*} {Z : Set (σ → k)} (hZ : IsClosed Z)
    {x : σ → k} (hx : MvPolynomial.pointToPoint (k := k) (K := k) x ∈
      closure (MvPolynomial.pointToPoint (k := k) (K := k) '' Z)) :
    x ∈ Z := by
  rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    MvPolynomial.vanishingIdeal_pointToPoint] at hx
  rw [← AffineVariety.zeroLocus_vanishingIdeal hZ]
  exact fun p hp => MvPolynomial.mem_vanishingIdeal_iff.1 (hx hp) x rfl

end SatakePackage.MvPolynomial

namespace SatakePackage.LanglandsStatement

open _root_.LanglandsStatement

open SatakePackage

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {N : ℕ}

omit [IsAlgClosed k] in
/-- The ambient is a Jacobson space. -/
theorem jacobsonSpace_latticeAmbient : JacobsonSpace (ρ.latticeAmbient N k).left := by
  have := ρ.smooth_latticeAmbient N k
  exact LocallyOfFiniteType.jacobsonSpace (ρ.latticeAmbient N k).hom

namespace MatrixRealisation

open _root_.LanglandsStatement.MatrixRealisation

omit [IsAlgClosed k] in
/-- The point of a loop is closed. -/
theorem isClosed_loopClosedPoint (g : LoopGroup k H k) :
    ρ.loopClosedPoint N g ∈ closedPoints (ρ.latticeAmbient N k).left := by
  obtain ⟨d, J, hJ, x, hx⟩ := ρ.exists_pointMatrix g N
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  have := ρ.isOpenImmersion_standardChart N k hJ
  rw [(ρ.loopClosedPoint_eq_standardChart_iff hJ g x).2 hx]
  change MvPolynomial.pointToPoint (k := k) (K := k) x ∈
    (ρ.standardChart N k hJ) ⁻¹' closedPoints (ρ.latticeAmbient N k).left
  rw [(ρ.standardChart N k hJ).isOpenEmbedding.preimage_closedPoints]
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
    (inferInstanceAs (MvPolynomial.vanishingIdeal k {x}).IsMaximal)

attribute [local instance] AffineVariety.zariskiTopology AffineVariety.projectiveTopology
  zariskiTopologyPoints

/-- A weight representation with generating coefficients in which the bounded loops are those with
lattice in the band, with windows the model windows. -/
structure IsModel {ι Λ₁ Λ₂ : Type*} [AddCommGroup Λ₁] [AddCommGroup Λ₂]
    {D : HopfAlgebra.CellDatum k H ι Λ₁ Λ₂} {n : ℕ} (V : HopfAlgebra.WeightRep D.torus n)
    (μ : H →ₗ[k] k) : Prop where
  adjoin_eq_top : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤
  isNormalizedIntegral : RightComodule.IsNormalizedIntegral μ
  inBand_iff : ∀ N g, InBand N (V.lattice g) ↔ ρ.IsBounded N g
  exists_window : ∀ N, ∃ L : (Fin n × Fin (2 * N) → k) ≃ₗ[k] (ρ.ModelSlots N → k),
    ∀ g, ρ.IsBounded N g → ∀ v, v ∈ bandWindow N (V.lattice g) ↔ L v ∈ ρ.modelWindow N g

namespace IsModel

variable [Algebra.Smooth k H] {ι Λ₁ Λ₂ : Type*} [AddCommGroup Λ₁] [AddCommGroup Λ₂]
  {D : HopfAlgebra.CellDatum k H ι Λ₁ Λ₂} [Finite ι] [D.P.IsReduced] [Module.Finite ℤ Λ₁]
  {n : ℕ} [NeZero n] {V : HopfAlgebra.WeightRep D.torus n} {μ : H →ₗ[k] k} {ρ}
  (h : ρ.IsModel V μ) (b : D.P.Base)

include h

omit [Algebra.Smooth k H] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ Λ₁] [NeZero n] in
/-- Two bounded loops give one point exactly when they have one class. -/
theorem loopClosedPoint_eq_iff {g g' : LoopGroup k H k} (hg : ρ.IsBounded N g)
    (hg' : ρ.IsBounded N g') :
    ρ.loopClosedPoint N g = ρ.loopClosedPoint N g' ↔
      loopQuotientPoint k H (CommAlgCat.of k k) g =
        loopQuotientPoint k H (CommAlgCat.of k k) g' := by
  obtain ⟨L, hL⟩ := h.exists_window N
  rw [loopClosedPoint_eq_iff_window_eq, ← V.lattice_eq_iff_loopQuotientPoint]
  constructor
  · intro hw
    refine window_injective ((h.inBand_iff N g).2 hg) ((h.inBand_iff N g').2 hg')
      (SetLike.ext fun v => ?_)
    rw [hL g hg, hL g' hg']
    simp [modelWindow, hw]
  · intro hlat j
    have hiff : ∀ y, y ∈ ρ.modelWindow N g ↔ y ∈ ρ.modelWindow N g' := fun y => by
      rw [← L.apply_symm_apply y, ← hL g hg, ← hL g' hg', hlat]
    refine SetLike.ext fun w => ?_
    have h1 := hiff (ρ.blockVector j w 0)
    rw [blockVector_mem_modelWindow_iff, blockVector_mem_modelWindow_iff] at h1
    simpa using h1

include b

/-- The classes of the bounded loops of a level form a closed set. -/
theorem isClosed_image_bounded :
    IsClosed (loopQuotientPoint k H (CommAlgCat.of k k) '' {g | ρ.IsBounded N g}) := by
  obtain ⟨L, hL⟩ := h.exists_window N
  rw [← ρ.band_zero_eq V L b h.inBand_iff hL]
  exact V.isClosed_image_band b fun W hW =>
    V.isIndClosed_preimage b h.adjoin_eq_top h.isNormalizedIntegral hW

/-- **Closed sets of classes have closed images.** -/
theorem closure_levelPoints_inter_closedPoints
    {s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))} (hs : IsClosed s) :
    closure (ρ.levelPoints N s) ∩ closedPoints (ρ.latticeAmbient N k).left =
      ρ.levelPoints N s := by
  refine subset_antisymm (fun x hx' => ?_) (Set.subset_inter subset_closure ?_)
  swap
  · rintro _ ⟨g, -, rfl⟩
    exact ρ.isClosed_loopClosedPoint g
  obtain ⟨hx, hxc⟩ := hx'
  obtain ⟨d, J, hJ, hxr⟩ := ρ.exists_mem_range_standardChart N k x
  obtain ⟨p, rfl⟩ := hxr
  have := ρ.isOpenImmersion_standardChart N k hJ
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  have hp : p ∈ closedPoints _ := by
    rw [← (ρ.standardChart N k hJ).isOpenEmbedding.preimage_closedPoints]
    exact hxc
  obtain ⟨y, rfl⟩ := MvPolynomial.exists_pointToPoint hp
  have : Nonempty (Fin (n * N) → Fin n × Fin (2 * N)) :=
    ⟨fun a => (0, ⟨0, by
      have := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt a.1.zero_le a.2)
      omega⟩)⟩
  obtain ⟨L, hL⟩ := h.exists_window N
  obtain ⟨ψ, ℓ₀, ℓ, hψ, -, -, hchart⟩ := ρ.exists_chartPlucker V L hJ b h.inBand_iff hL
  have hind := fun W hW =>
    V.isIndClosed_preimage b h.adjoin_eq_top h.isNormalizedIntegral (W := W) hW
  set S : Set (LoopGroup k H k) :=
    {g | ρ.IsBounded N g ∧ loopQuotientPoint k H (CommAlgCat.of k k) g ∈ s} with hS
  have hband := ρ.band_zero_eq V L b h.inBand_iff hL
  have hSband : S ⊆ V.band N 0 := fun g hg => hband ▸ hg.1
  have hSc : IsClosed (V.points N (n * N) S) := by
    rw [← V.isClosed_image_class_iff b hind (e := 0) (d := n * N) (by push_cast; ring) hSband]
    convert hs.inter (h.isClosed_image_bounded b (N := N)) using 1
    ext c
    exact ⟨fun ⟨g, hg, he⟩ => ⟨he ▸ hg.2, g, hg.1, he⟩,
      fun ⟨hc, g, hg, he⟩ => ⟨g, ⟨hg, he ▸ hc⟩, he⟩⟩
  have hsub : ρ.standardChart N k hJ ⁻¹' ρ.levelPoints N s ⊆
      MvPolynomial.pointToPoint '' (ψ ⁻¹' V.points N (n * N) S) := by
    rintro q ⟨g, hg, hq⟩
    have hqc : q ∈ closedPoints _ := by
      rw [← (ρ.standardChart N k hJ).isOpenEmbedding.preimage_closedPoints, Set.mem_preimage, ← hq]
      exact ρ.isClosed_loopClosedPoint g
    obtain ⟨z, rfl⟩ := MvPolynomial.exists_pointToPoint hqc
    refine ⟨z, ?_, rfl⟩
    rw [Set.mem_preimage, ← ((hchart g hg.1).1 z).1
      ((ρ.loopClosedPoint_eq_standardChart_iff hJ g z).1 hq), V.points_eq_image]
    exact ⟨g, hg, rfl⟩
  have hy : y ∈ ψ ⁻¹' V.points N (n * N) S := by
    refine MvPolynomial.mem_of_pointToPoint_mem_closure (hSc.preimage hψ) (closure_mono hsub ?_)
    rw [← (ρ.standardChart N k hJ).isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
      (ρ.standardChart N k hJ).continuous]
    exact hx
  rw [Set.mem_preimage, V.points_eq_image] at hy
  obtain ⟨g, hg, hgy⟩ := hy
  exact ⟨g, hg, (ρ.loopClosedPoint_eq_standardChart_iff hJ g y).2 (((hchart g hg.1).1 y).2 hgy)⟩

/-- **Closed sets of the ambient have closed preimages.** -/
theorem isClosed_image_preimage {Z : Set (ρ.latticeAmbient N k).left} (hZ : IsClosed Z) :
    IsClosed (loopQuotientPoint k H (CommAlgCat.of k k) ''
      {g | ρ.IsBounded N g ∧ ρ.loopClosedPoint N g ∈ Z}) := by
  have : Nonempty (Fin (n * N) → Fin n × Fin (2 * N)) :=
    ⟨fun a => (0, ⟨0, by
      have := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt a.1.zero_le a.2)
      omega⟩)⟩
  obtain ⟨L, hL⟩ := h.exists_window N
  have hind := fun W hW =>
    V.isIndClosed_preimage b h.adjoin_eq_top h.isNormalizedIntegral (W := W) hW
  have hband := ρ.band_zero_eq V L b h.inBand_iff hL
  set T : Set (LoopGroup k H k) := {g | ρ.IsBounded N g ∧ ρ.loopClosedPoint N g ∈ Z}
  have hTband : T ⊆ V.band N 0 := fun g hg => hband ▸ hg.1
  rw [V.isClosed_image_class_iff b hind (e := 0) (d := n * N) (by push_cast; ring) hTband]
  choose ψ ℓ₀ ℓ hψ hℓ₀ hℓ hchart using
    fun (d : ρ.AmbientDim N) (J : ∀ j, Fin (d j) → ρ.Slots j N)
      (hJ : ∀ j, Function.Injective (J j)) =>
    ρ.exists_chartPlucker V L hJ b h.inBand_iff hL
  have hall : IsClosed (V.points N (n * N) (V.band N 0)) :=
    (V.isClosed_image_class_iff b hind (e := 0) (d := n * N) (by push_cast; ring) subset_rfl).1
      (V.isClosed_image_band b hind)
  have hcl : IsClosed {p : Projectivization k ((Fin (n * N) → Fin n × Fin (2 * N)) → k) |
      ∀ d J hJ, eval p.rep (ℓ₀ d J hJ) ≠ 0 →
        (fun t => eval p.rep (ℓ d J hJ t) / eval p.rep (ℓ₀ d J hJ)) ∈
          {x | ρ.standardChart N k hJ (MvPolynomial.pointToPoint x) ∈ Z}} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun d => isClosed_iInter fun J => isClosed_iInter fun hJ =>
      AffineVariety.isClosed_setOf_ne_zero_imp_ratio_mem (hℓ₀ d J hJ) (hℓ d J hJ)
        (MvPolynomial.isClosed_preimage_pointToPoint
          (hZ.preimage (ρ.standardChart N k hJ).continuous))
  convert hall.inter hcl using 1
  rw [V.points_eq_image, V.points_eq_image]
  ext p
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨⟨g, hTband hg, rfl⟩, fun d J hJ hne => ?_⟩
    obtain ⟨x, hx⟩ := (hchart d J hJ g hg.1).2.1.1 hne
    rw [(hchart d J hJ g hg.1).2.2 x (((hchart d J hJ g hg.1).1 x).1 hx), Set.mem_ofPred_eq,
      ← (ρ.loopClosedPoint_eq_standardChart_iff hJ g x).2 hx]
    exact hg.2
  · rintro ⟨⟨g, hg, rfl⟩, hp⟩
    rw [hband] at hg
    obtain ⟨d, J, hJ, x, hx⟩ := ρ.exists_pointMatrix g N
    have h1 := hp d J hJ ((hchart d J hJ g hg).2.1.2 ⟨x, hx⟩)
    rw [(hchart d J hJ g hg).2.2 x (((hchart d J hJ g hg).1 x).1 hx), Set.mem_ofPred_eq,
      ← (ρ.loopClosedPoint_eq_standardChart_iff hJ g x).2 hx] at h1
    exact ⟨g, ⟨hg, h1⟩, rfl⟩

end IsModel

end MatrixRealisation

end SatakePackage.LanglandsStatement

end
