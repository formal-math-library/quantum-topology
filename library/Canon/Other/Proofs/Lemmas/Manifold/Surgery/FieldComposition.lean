import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldTop
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PositiveGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.Position
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.StageRegions

/-!
# The charge of a presentation at a cut along carried cores

The new cores of a surgery are carried onto a subcomplex and cut along a spider with arcs read in
space. A stage of the carrying homeomorphism gives a gluing with the same charge, to which the
collar shift of the singular field is adapted. So the charge is the difference of the invariants of
the shifted singular field and its turn, read in space through the homeomorphism, plus twice a
linking vector of the translation to the Euler structure of the spider, up to twice the image of
the linking matrix.

## Main results

* `Canon.SmoothTriangulation.simplexBarycentre_mem_simplex_iff`
* `Canon.SpatialFramedLink.exists_invariants_of_reading`
* `Canon.SpatialFramedLink.IsMeridianLift.exists_charge_translation_of_reading`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

/-- The barycentre of a face lies in the simplices of the vertices that contain the face only. -/
theorem SmoothTriangulation.simplexBarycentre_mem_simplex_iff {n : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M]
    [Nonempty M] (T : SmoothTriangulation n M) {s C : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex.faces) :
    T.extend (simplexBarycentre s) ∈ T.simplex C ↔ s ⊆ C := by
  let y : geometricRealization T.complex := ⟨_, T.simplexBarycentre_mem_realization hs⟩
  rw [show simplexBarycentre s = (y : Fin T.numVertices → ℝ) from rfl, T.extend_apply]
  have hn : (s.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (T.complex.isRelLowerSet_faces hs).1)
  constructor
  · rintro ⟨z, hz, hzy⟩ v hv
    obtain rfl := T.homeo.injective hzy
    exact by_contra fun h => by simpa [y, simplexBarycentre, hv, hn] using hz.2 v h
  · intro h
    refine mem_image_of_mem _ ⟨⟨fun v => ?_, ?_⟩, fun v hv => if_neg fun hvs => hv (h hvs)⟩
    · simp only [y, simplexBarycentre]
      split_ifs <;> positivity
    · simp [y, simplexBarycentre, Finset.sum_ite_mem,
        Finset.inter_eq_right.2 (Finset.subset_univ s),
        mul_inv_cancel₀ hn]

namespace SpatialFramedLink

open FieldDegree SphereThree Link SmoothTriangulation EulerSpider.CircleCut

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      {o : ManifoldOrientation (𝓡 3) M}
  {L : SpatialFramedLink} {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}
      {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {u : NonsingularVectorField 3 M}
  {k : Fin L.numComponents → ℤ} {T T' : SmoothTriangulation 3 M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)} {C : Finset (Fin T.numVertices)}
  {A B : Finset (Fin T.numVertices) → Set M} {θ : ℝ} {χ : C(M, ℝ)} {ε δφ e c : ℝ}
  {φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {b R : ∀ q : M, TangentSpace (𝓡 3) q}

open Classical in
/-- On a cell structure of the triangulation: a stage of the shift gives a gluing along narrow
tubes with the same charge and the same meridian lifts, on which the charge and the difference of
the invariants of the shifted field and its turn come from invariants that differ by the value on
the difference of the Euler structures. -/
theorem exists_invariants_of_reading [CWComplex (univ : Set M)]
    [RelCWComplex.Finite (univ : Set M)] (g : L.toLink.IsSurgeryGluing o τ ψ σ)
    (hk : L.toLink.HasCharge o τ ψ σ u k) {E : EulerStructure M} (hEu : T.Corresponds E u)
    (S : Fin L.numComponents → ShiftedTube M) (hS : ∀ i, (S i).tube = σ i) (h : M ≃ₜ M)
    (hh : ∀ i x, h ((S i).tube x) = (S i).tube ((S i).shift x))
    (hnear : ∀ N : Set M, IsOpen N → (∀ i t, σ i (t, 0) ∈ N) →
      ∃ (U : Set M) (H : M → M), IsIsotopicToIdIn (𝓡 3) U H ∧ EqOn H h Nᶜ ∧ H '' N = h '' N ∧
        ∀ i x, ∃ z, H (σ i x) = σ i (x.1, z))
    (hcore : h '' tubeCores σ = T.simplex C)
    (hR : T.IsShiftRegions T' C F A B θ χ ε) {D : Finset (Fin T'.numVertices)}
    (hD : D = Finset.univ.filter fun v => ¬F v ⊆ C) (he : 0 < e) (he4 : 4 * e ≤ ε)
    (heδ : e < δφ) (hφ : IsIsotopicToIdIn (𝓡 3) {q | 0 < T'.offWeight D q} φ)
    (hfix : ∀ q, T'.offWeight D q < δφ → ∀ᶠ y in 𝓝 q, φ y = y)
    (hq₀ : ∀ s ∈ T.complex.faces, ¬s ⊆ C → φ (h (ψ northPole)) ∉ A s ∪ B s)
    (hc8 : c ≤ 1 / 8)
    (hw : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ c → T'.offWeight D (h (σ i p)) < e)
    (hb : ∀ i (x : ℝ × ℂ), ‖x.2‖ < 1 / 4 → (b ((S i).tube ((S i).shift x)) :
        (EuclideanSpace ℝ (Fin 3))) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube ((S i).shift x)
        ((-tubeSign (τ i) * collarCutoff ‖x.2‖) •
          ((1 : ℝ), deriv (fun t => (S i).family (‖x.2‖, t)) x.1)))
    (hb0 : ∀ q, (∀ i (x : ℝ × ℂ), ‖x.2‖ < 1 / 4 → (S i).tube ((S i).shift x) ≠ q) → b q = 0)
    (hRc : ContinuousOn (fun q => (⟨q, R q⟩ : TangentBundle (𝓡 3) M))
      {q | 0 < T'.offWeight D q})
    (hbR : ∀ q, 0 < T'.offWeight D q → T'.offWeight D q < 4 * e → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • b q + s • R q ≠ 0 ∧ (1 - s) • R q + s • T'.pushField (scaleOff D) q ≠ 0)
    (hbne : ∀ q, T'.offWeight D q < e → b q ≠ 0)
    {δ : Fin L.numComponents → C(Circle, M)}
    (hδ : ∀ i (t : ℝ), δ i (Circle.exp (2 * π * t)) = h (σ i (tubeSign (τ i) * t, 0)))
    {x : M} {s : EulerSpider M x} (K : s.CircleCut δ) [Fintype (Subtype (OffCircles δ))]
    {ι : Type} [Finite ι] {seg : ι → ℝ → M}
    (hseg : ∀ j, ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 (seg j) (Icc 0 1))
    (htail : K.tailHalves ⊆ ⋃ j, seg j '' Icc 0 1)
    (hregions : ∀ bH : ∀ q : M, TangentSpace (𝓡 3) q,
      (Continuous fun q => (⟨q, bH q⟩ : TangentBundle (𝓡 3) M)) →
      (∀ q, e ≤ T'.offWeight D q → bH q = b q) →
      (∀ q, T'.offWeight D q < e → bH q ≠ 0) →
      (∀ q, b q ≠ 0 → ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • b q + r • bH q ≠ 0) →
      (∀ q, T'.coreShift D e bH R T.stiefelField q = 0 ↔
        ∃ f ∈ T.complex.faces, ¬f ⊆ C ∧ q = T.extend (simplexBarycentre f)) ∧
      (∀ f ∈ T.complex.faces, ¬f ⊆ C → ∀ᶠ q in 𝓝 (T.extend (simplexBarycentre f)),
        T'.coreShift D e bH R T.stiefelField q = T.stiefelField q) ∧
      ∀ B' : Set M, IsClosed B' → Disjoint B' (⋃ j, seg j '' Icc 0 1) →
        ∃ (κ : Type) (_ : Finite κ) (U W : κ → Set M),
          (∀ j, IsPuncturedRegion (U j) (W j) ∧ Disjoint (U j) B') ∧
          Pairwise (fun i j => Disjoint (U i) (U j)) ∧
          (⋃ j, seg j '' Icc 0 1) ⊆ ⋃ j, W j ∧
          AreHomotopicOn (⋃ j, W j)ᶜ T.stiefelField
            (T'.coreShift D e bH R T.stiefelField))
    {y₀ : ↥L.toLink.complement} (e₀ : Subtype (OffCircles δ) → ↥L.toLink.complement)
    (r : ∀ b, Path y₀ (e₀ b))
    (harc : ∀ b : Subtype (OffCircles δ), ∃ γ : Path x (cellCenter b.1.1 b.1.2),
      Path.Homotopic.Quotient.mk γ = s.arc b.1 ∧
        ∀ l, γ l = φ (h (ψ (toSphereThree (r b l))))) :
    ∀ d ∈ Ioc 0 c,
    (∀ b l i (p : ℝ × ℂ), ‖p.2‖ < 1 → σ i (tubeScale d p) ≠ ψ (toSphereThree (r b l))) →
    ∀ {r' : ℝ}, 0 < r' → r' < 1 / 4 →
      ∀ (htubes : L.toLink.IsOpenTubeFamily fun i => τ i ∘ tubeScale d)
        (εc : Fin L.numComponents → ℤ) (Sc cb : Fin L.numComponents → singularChains
            (EuclideanSpace ℝ (Fin 3)) 2),
        (∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (Sc i) =
          tubeBoundary htubes i (fun j => εc j * L.linkingMatrix i j) r') →
        (∀ i, Sc i ∈ chainsWithin (L.toLink.complement \
          insert (y₀ : (EuclideanSpace ℝ (Fin 3))) (range fun b =>
              (e₀ b : (EuclideanSpace ℝ (Fin 3))))) 2) →
        (∀ i, cb i ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2) →
        (∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (cb i) = fieldPush (collarField τ) 1
          (tubeBoundary htubes i (fun j => εc j * L.linkingMatrix i j) r')) →
        let ξ : singularChains (EuclideanSpace ℝ (Fin 3)) 1 := ∑ b : Subtype (OffCircles δ),
            cellSign b.1 •
          pushChain (subtypeInclusion L.toLink.complement) 1
            (SingularSimplex.toChain (Hurewicz.pathSimplex (r b)))
        let Y : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) := pullVector
            (φ ∘ h ∘ ψ ∘ toSphereThree)
          (T'.coreShift D e b R T.stiefelField)
        let k₀ : Fin L.numComponents → ℤ := fun i => fieldInvariant Y (Sc i) (cb i) ξ -
          fieldInvariant (FieldDegree.turnedField Y (collarRadial fun i => τ i ∘ tubeScale d)
            (turnWeight fun i => τ i ∘ tubeScale d)) (Sc i) (cb i) (-ξ)
        ∃ (ψ' : SphereThree → M) (σ' : Fin L.numComponents → ℝ × ℂ → M)
          (g' : L.toLink.IsSurgeryGluing o (fun i => τ i ∘ tubeScale d) ψ' σ'),
          (∀ (cl : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
            (a : Fin L.numComponents → ℂ),
            L.IsMeridianLift ψ cl a → L.IsMeridianLift ψ' cl a) ∧
          ∀ (fL : singularHomology 1 M →+
              (Fin L.numComponents → ℤ) ⧸ L.linkingMatrix.mulVecLin.range.toAddSubgroup),
            (∀ z : singularCycles ↥(tubeCores σ')ᶜ 0,
              fL (singularHomologyMap 1 (coresInclusion σ') (cycleClass _ 0 z)) =
                QuotientAddGroup.mk fun i => evalChain (g'.coresLinkingCocycle i) z.1) →
            ∃ I I₀ dd : Fin L.numComponents → ℤ, (∀ j, k j = 2 * I j - dd j) ∧
              (∀ j, k₀ j = 2 * I₀ j - dd j) ∧
              (QuotientAddGroup.mk I : (Fin L.numComponents → ℤ) ⧸
                  L.linkingMatrix.mulVecLin.range.toAddSubgroup) =
                QuotientAddGroup.mk I₀ + fL (EulerStructure.quotient E s.eulerStructure) := by
  choose γ hγ hγr using harc
  have hread : ∀ b l, γ b l = φ (h (ψ (toSphereThree (r b l)))) := hγr
  -- the arcs avoid thin tubes
  set P : Set M := ⋃ b, range fun l => g.spatial (r b l) with hPdef
  have hP : IsClosed P := isClosed_iUnion_of_finite fun b =>
    (isCompact_range (g.spatial.continuous.comp (r b).continuous)).isClosed
  have hPc : Disjoint (tubeCores σ) P := Set.disjoint_left.2 fun q hq hqP => by
    obtain ⟨b, l, rfl⟩ := mem_iUnion.1 hqP
    exact (g.range_spatial.subset ⟨r b l, rfl⟩).1 hq
  intro d hd hmiss r' hr hr4 htubes εc Sc cb hSb hSw hcb hcbb ξ Y k₀
  have hd1 : d ≤ c := hd.2
  obtain ⟨H, bH, hH, g', hcharge, hbHc, hbHeq, hbHne, hbHseg, hYc, hYa, hHN, hHP, hYN, hinv⟩ :=
    g.exists_stageGluing S hS h hh hnear hR hD he he4 heδ hφ hfix hq₀ hd.1 (hd1.trans hc8)
      (fun i p hp => hw i p (hp.trans hd1)) hb hb0 hRc hbR hbne (κ := Fin L.numComponents)
      (Bs := fun _ => L.toLink.complement \ insert (y₀ : (EuclideanSpace ℝ (Fin 3)))
          (range fun b => (e₀ b : (EuclideanSpace ℝ (Fin 3)))))
      (fun _ => sdiff_subset) hSw hP hPc
  obtain ⟨hzero, hnearY, hreg⟩ := hregions bH hbHc hbHeq hbHne hbHseg
  refine ⟨φ ∘ H ∘ ψ, fun i => φ ∘ H ∘ σ i ∘ tubeScale d, g', fun cl a ha => ?_, fun fL hfL => ?_⟩
  · intro i γ₁ γ' hm hγ'
    let γ₀ : C(Circle, M) := ⟨fun z => ψ (toSphereThree (γ₁ z)),
      g.spatial.continuous.comp γ₁.continuous⟩
    let γ₂ : C(Circle, M) := ⟨fun z => H (γ₀ z), hH.contMDiff.continuous.comp γ₀.continuous⟩
    rw [ha i γ₁ γ₀ hm fun _ => rfl,
      loopHomologyClass_comp_of_isIsotopicToIdIn hφ γ₂ γ' hγ',
      loopHomologyClass_comp_of_isIsotopicToIdIn hH γ₀ γ₂ fun _ => rfl]
  -- cells and barycentres
  obtain ⟨cell, hcell⟩ := hEu.1.exists_cellEquiv
  have hinjf : ∀ z w : ↥L.toLink.complement,
      φ (h (ψ (toSphereThree z))) = φ (h (ψ (toSphereThree w))) → z = w := fun z w hzw =>
    g.isOpenEmbedding_spatial.injective (h.injective (φ.injective hzw))
  have hfoff : ∀ z : ↥L.toLink.complement, φ (h (ψ (toSphereThree z))) ∉ T.simplex C := by
    intro z hz
    have h0 := (hR.linear.offWeight_eq_zero_iff C _).2 hz
    rw [← hD] at h0
    have hpos : 0 < T'.offWeight D (h (ψ (toSphereThree z))) := by
      refine (offWeight_nonneg D _).lt_of_ne' fun h1 => ?_
      rw [hD] at h1
      have hm := (hR.linear.offWeight_eq_zero_iff C _).1 h1
      rw [← hcore, h.injective.mem_set_image] at hm
      exact (g.range_spatial.subset ⟨z, rfl⟩).1 hm
    exact (hφ.mapsTo hpos).ne' h0
  have hcentre : ∀ a : Subtype (OffCircles δ),
      φ (h (ψ (toSphereThree (e₀ a)))) = cellCenter a.1.1 a.1.2 := fun a => by
    have h1 := hread a 1
    rw [(γ a).target, (r a).target] at h1
    exact h1.symm
  have hoff : ∀ a : Subtype (OffCircles δ), ¬(cell a.1).1 ⊆ C := fun a hs => by
    refine hfoff (e₀ a) ?_
    rw [hcentre a, (hcell a.1).2.2]
    exact (T.simplexBarycentre_mem_simplex_iff (cell a.1).2).2 hs
  have hoff' : ∀ a : Σ n, Cell M n, ¬(cell a).1 ⊆ C → OffCircles δ a := fun a hs j hsub => by
    obtain ⟨z, hz⟩ := hsub (cellCenter_mem_openCell a)
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * π * t) = z := by
      obtain ⟨t, -, rfl⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ z)
      exact ⟨t / (2 * π), congrArg Circle.exp (by field_simp)⟩
    refine hs ((T.simplexBarycentre_mem_simplex_iff (cell a).2).1 ?_)
    rw [← (hcell a).2.2, ← hz, hδ, ← hcore]
    exact mem_image_of_mem _ (mem_iUnion.2 ⟨j, _, rfl⟩)
  set YH : ∀ q : M, TangentSpace (𝓡 3) q := T'.coreShift D e bH R T.stiefelField
  have hY0 : ∀ q, YH q = 0 → ∃ a : Subtype (OffCircles δ), q = cellCenter a.1.1 a.1.2 :=
    fun q hq => by
      obtain ⟨f, hf, hfC, rfl⟩ := (hzero q).1 hq
      obtain ⟨a, ha⟩ := cell.surjective ⟨f, hf⟩
      have haf : (cell a).1 = f := congrArg Subtype.val ha
      exact ⟨⟨a, hoff' a (haf ▸ hfC)⟩, by rw [(hcell a).2.2, haf]⟩
  -- the Euler chain of the spider and the chain of the arcs
  obtain ⟨-, hξb, E₀, t, ht, hmk, hpt, hξE⟩ := K.exists_eulerChain γ hγ
  set ξM : singularChains M 1 := ∑ a : Subtype (OffCircles δ), cellSign a.1 •
    Hurewicz.chain (Hurewicz.pathSimplex (γ a))
  have hspatial : ∀ a l, g'.spatial (r a l) = γ a l := fun a l =>
    (congrArg φ (hHP (mem_iUnion.2 ⟨a, l, rfl⟩))).trans (hread a l).symm
  have hpush : ξM = pushChain g'.spatial 1 (∑ a : Subtype (OffCircles δ), cellSign a.1 •
      SingularSimplex.toChain (Hurewicz.pathSimplex (r a))) := by
    simp only [map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun a _ => congrArg (cellSign a.1 • ·) ?_
    rw [pushChain_toChain]
    exact congrArg SingularSimplex.toChain (ContinuousMap.ext fun l => (hspatial a _).symm)
  have hξspace : g'.spaceChain 1 ξM = ξ := by
    rw [hpush, g'.spaceChain_pushChain]
    simp only [ξ, map_sum, map_zsmul]
  have hYI : HasFieldIndices YH (singularBoundary M 0 ξM) := by
    rw [hξb]
    have hi : Injective fun a : Subtype (OffCircles δ) => (cell a.1).1 := fun a a' h =>
      Subtype.ext (cell.injective (Subtype.ext h))
    have key := T.hasFieldIndices_of_eventuallyEq (X := YH)
      (Finset.univ.image fun a : Subtype (OffCircles δ) => (cell a.1).1)
      (fun f hf => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hf
        exact (cell a.1).2)
      (fun q hq => by
        obtain ⟨a, rfl⟩ := hY0 q hq
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ a), (hcell a.1).2.2⟩)
      (fun f hf => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hf
        exact hnearY _ (cell a.1).2 (hoff a))
    convert key using 1
    rw [Finset.sum_image hi.injOn]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(hcell a.1).1, Nat.add_sub_cancel, ← (hcell a.1).2.2]
    rfl
  have hthin : ∀ a l i (p : ℝ × ℂ), ‖p.2‖ < 1 → (φ ∘ H ∘ σ i ∘ tubeScale d) p ≠ γ a l :=
    fun a l i p hp heq => by
      rw [← hspatial a l] at heq
      have h1 : σ i (tubeScale d p) = ψ (toSphereThree (r a l)) :=
        hH.bijective.1 (φ.injective heq)
      exact hmiss a l i p hp h1
  have hξA : ξM ∈ chainsWithin {q | q ≠ (φ ∘ H ∘ ψ) northPole ∧
      ∀ i (p : ℝ × ℂ), ‖p.2‖ < 1 → (φ ∘ H ∘ σ i ∘ tubeScale d) p ≠ q} 1 := by
    refine sum_mem fun a _ => zsmul_mem (toChain_mem_chainsOf ?_) _
    rintro _ ⟨l, rfl⟩
    refine ⟨?_, fun i p hp => hthin a _ i p hp⟩
    simp only [Hurewicz.pathSimplex, ContinuousMap.comp_apply]
    exact (g'.range_spatial.subset ⟨_, hspatial a _⟩).2
  have hcol : collarField (fun i => τ i ∘ tubeScale d) = collarField τ :=
    g.tubes.collarField_scale hd.1
  choose Es hEs hScE hEeq hEinv using hinv
  rw [← hmk]
  refine exists_invariants_of_field g' hfL
    (hcharge u k hk) T hEu hpt hseg (Y := YH) hreg
    (chainsWithin_mono htail ht) (ξ := ξM) hξE hYc hYa hYN
    (fun q hq => (hY0 q hq).elim fun a ha => ⟨a.1, ha⟩) hYI hξA hr hr4
    (S := Sc) (cb := cb) (ε := εc) hSb
    (fun i => ⟨Es i, fun z hz => ⟨(hEs i hz).1, fun h0 => ?_⟩, hScE i, ?_⟩) hcb
    (by simpa [hcol] using hcbb) (k₀ := k₀) fun i => ?_
  · -- zeros are ends of arcs
    obtain ⟨a, ha⟩ := hY0 _ h0
    have h1 : φ (h (ψ (toSphereThree z))) = φ (h (ψ (toSphereThree (e₀ a)))) :=
      (hEeq i z hz).symm.trans (ha.trans (hcentre a).symm)
    exact (hEs i hz).2 (Or.inr ⟨a, (congrArg Subtype.val (hinjf ⟨z, (hEs i hz).1⟩ _ h1)).symm⟩)
  · rw [hξspace]
    simp only [ξ]
    refine sum_mem fun a _ => zsmul_mem ?_ _
    rw [pushChain_toChain]
    refine toChain_mem_chainsOf ⟨fun h0 => (hEs i h0).2 (Or.inl ?_),
      fun h1 => (hEs i h1).2 (Or.inr ⟨a, ?_⟩), fun l hl => ?_⟩
    · change ((Hurewicz.pathSimplex (r a) (stdSimplex.vertex 0)) : (EuclideanSpace ℝ (Fin 3))) = y₀
      simp [Hurewicz.pathSimplex]
    · change (e₀ a : (EuclideanSpace ℝ (Fin 3))) = Hurewicz.pathSimplex (r a) (stdSimplex.vertex 1)
      simp [Hurewicz.pathSimplex]
    · obtain ⟨j, p, hp, hpe⟩ := g'.exists_solid_eq_of_mem_thinCollar hl
      exact hthin a _ j p hp (hpe.trans (hspatial a _))
  · rw [hξspace]
    obtain ⟨-, hI'⟩ := hEinv i T.stiefelField
    obtain ⟨h1, -⟩ := hI' (collarRadial fun i => τ i ∘ tubeScale d)
      (turnWeight fun i => τ i ∘ tubeScale d) (cb i) ξ
    obtain ⟨-, h2⟩ := hI' (collarRadial fun i => τ i ∘ tubeScale d)
      (turnWeight fun i => τ i ∘ tubeScale d) (cb i) (-ξ)
    simp only [k₀, Y]
    rw [← h1, ← h2]
    rfl

open Classical in
/-- **The charge at a cut along carried cores.** For all narrow tubes and all Seifert chains off
the ends of the arcs, the charge is the difference of the invariants of the shifted singular field
and its turn, plus twice a linking vector of the translation from the Euler structure of the
spider, up to twice the image of the linking matrix. -/
theorem IsMeridianLift.exists_charge_translation_of_reading [CWComplex (univ : Set M)]
    [RelCWComplex.Finite (univ : Set M)]
    {cl : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {a : Fin L.numComponents → ℂ} (ha : L.IsMeridianLift ψ cl a)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber) (hk : L.toLink.HasCharge o τ ψ σ u k)
    {E : EulerStructure M} (hEu : T.Corresponds E u)
    (hF : T.IsFlagSubdivision T' F) (S : Fin L.numComponents → ShiftedTube M)
    (hS : ∀ i, (S i).tube = σ i)
    (hslope : ∀ i t w, HasStrictDerivAt (S i).curve w t →
      Tendsto (fun x : ℝ × ℝ => deriv (fun t => (S i).family (x.1, t)) x.2)
        (𝓝[{x | 0 < x.1}] (0, t)) (𝓝 w))
    (h : M ≃ₜ M) (hh : ∀ i x, h ((S i).tube x) = (S i).tube ((S i).shift x))
    (hnear : ∀ N : Set M, IsOpen N → (∀ i t, σ i (t, 0) ∈ N) →
      ∃ (U : Set M) (H : M → M), IsIsotopicToIdIn (𝓡 3) U H ∧ EqOn H h Nᶜ ∧ H '' N = h '' N ∧
        ∀ i x, ∃ z, H (σ i x) = σ i (x.1, z))
    (hcore : h '' tubeCores σ = T.simplex C) :
    let D := Finset.univ.filter fun v => ¬F v ⊆ C
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {A B : Finset (Fin T.numVertices) → Set M} {θ : ℝ} {χ : C(M, ℝ)}
      {ε δφ e c : ℝ} {φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {b R : ∀ q : M, TangentSpace (𝓡 3) q},
      T.IsShiftRegions T' C F A B θ χ ε → 0 < e → 4 * e ≤ ε → 4 * e ≤ ε₀ → e < δφ →
      IsIsotopicToIdIn (𝓡 3) {q | 0 < T'.offWeight D q} φ →
      (∀ q, T'.offWeight D q < δφ → ∀ᶠ y in 𝓝 q, φ y = y) →
      (∀ s ∈ T.complex.faces, ¬s ⊆ C → φ (h (ψ northPole)) ∉ A s ∪ B s) →
      c ≤ 1 / 8 →
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ c → T'.offWeight D (h (σ i p)) < e) →
      (∀ i (x : ℝ × ℂ), ‖x.2‖ < 1 / 4 → (b ((S i).tube ((S i).shift x)) :
          (EuclideanSpace ℝ (Fin 3))) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube ((S i).shift x)
          ((-tubeSign (τ i) * collarCutoff ‖x.2‖) •
            ((1 : ℝ), deriv (fun t => (S i).family (‖x.2‖, t)) x.1))) →
      (∀ q, (∀ i (x : ℝ × ℂ), ‖x.2‖ < 1 / 4 → (S i).tube ((S i).shift x) ≠ q) → b q = 0) →
      (∀ i, ∀ p ∈ ShiftedTube.logDomain, ∃ β : ℝ, β ≠ 0 ∧ b ((S i).logTube p) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (S i).logTube p ((β, 0, 0) : ℝ × ℝ × ℝ)) →
      (∀ i, ∀ p ∈ ShiftedTube.logDomain, ∃ γ : ℝ, 0 < γ ∧ R ((S i).logTube p) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (S i).logTube p ((0, 0, γ) : ℝ × ℝ × ℝ)) →
      (∀ A' : Set M, (∀ i t, (S i).tube (t, (S i).curve t) ∈ A' →
          ∃ v, HasStrictDerivAt (S i).curve v t ∧
            Tendsto (fun x : ℝ × ℝ => deriv (fun t => (S i).family (x.1, t)) x.2)
              (𝓝[{x | 0 < x.1}] (0, t)) (𝓝 v)) →
        Continuous fun q : A' => (⟨q, b q⟩ : TangentBundle (𝓡 3) M)) →
      ContinuousOn (fun q => (⟨q, R q⟩ : TangentBundle (𝓡 3) M))
        {q | 0 < T'.offWeight D q} →
      (∀ q, 0 < T'.offWeight D q → T'.offWeight D q < 4 * e → ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) • b q + s • R q ≠ 0 ∧ (1 - s) • R q + s • T'.pushField (scaleOff D) q ≠ 0) →
      (∀ q, T'.offWeight D q < e → b q ≠ 0) →
      ∀ {δ : Fin L.numComponents → C(Circle, M)},
      (∀ i (t : ℝ),
        δ i (Circle.exp (2 * π * t)) = h (σ i (tubeSign (τ i) * t, 0))) →
      ∀ {x : M} {s : EulerSpider M x} (_ : s.CircleCut δ)
        [Fintype (Subtype (OffCircles δ))] {y₀ : ↥L.toLink.complement}
        (e₀ : Subtype (OffCircles δ) → ↥L.toLink.complement) (r : ∀ b, Path y₀ (e₀ b)),
      (∀ b : Subtype (OffCircles δ), ∃ γ : Path x (cellCenter b.1.1 b.1.2),
        Path.Homotopic.Quotient.mk γ = s.arc b.1 ∧
          ∀ l, γ l = φ (h (ψ (toSphereThree (r b l))))) →
      ∀ d ∈ Ioc 0 c,
        (∀ b l i (p : ℝ × ℂ), ‖p.2‖ < 1 → σ i (tubeScale d p) ≠ ψ (toSphereThree (r b l))) →
        ∀ {r' : ℝ}, 0 < r' → r' < 1 / 4 →
        ∀ (htubes : L.toLink.IsOpenTubeFamily fun i => τ i ∘ tubeScale d)
          (εc : Fin L.numComponents → ℤ) (Sc cb : Fin L.numComponents → singularChains
              (EuclideanSpace ℝ (Fin 3)) 2),
          (∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (Sc i) =
            tubeBoundary htubes i (fun j => εc j * L.linkingMatrix i j) r') →
          (∀ i, Sc i ∈ chainsWithin (L.toLink.complement \
            insert (y₀ : (EuclideanSpace ℝ (Fin 3)))
                (range fun b => (e₀ b : (EuclideanSpace ℝ (Fin 3))))) 2) →
          (∀ i, cb i ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2) →
          (∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (cb i) = fieldPush (collarField τ) 1
            (tubeBoundary htubes i (fun j => εc j * L.linkingMatrix i j) r')) →
          let ξ : singularChains (EuclideanSpace ℝ (Fin 3)) 1 := ∑ b : Subtype (OffCircles δ),
              cellSign b.1 •
            pushChain (subtypeInclusion L.toLink.complement) 1
              (SingularSimplex.toChain (Hurewicz.pathSimplex (r b)))
          let Y : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) := pullVector
              (φ ∘ h ∘ ψ ∘ toSphereThree)
            (T'.coreShift D e b R T.stiefelField)
          let k₀ : Fin L.numComponents → ℤ := fun i => fieldInvariant Y (Sc i) (cb i) ξ -
            fieldInvariant (FieldDegree.turnedField Y (collarRadial fun i => τ i ∘ tubeScale d)
              (turnWeight fun i => τ i ∘ tubeScale d)) (Sc i) (cb i) (-ξ)
          ∃ (h₁ : Abelianization (FundamentalGroup M x)) (l n : Fin L.numComponents → ℤ),
            h₁ • s.eulerStructure = E ∧
            cl (hurewiczHom x (Additive.ofMul h₁)) =
              ∑ j, l j • (QuotientAddGroup.mk (a j) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∧
            ∀ j, k j = k₀ j + 2 * l j + 2 * ∑ i, L.linkingMatrix j i * n i := by
  intro D
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace
      (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have g : L.toLink.IsSurgeryGluing o τ ψ σ := hk.1
  obtain ⟨ε₀, hε₀, hseg⟩ := ShiftedTube.exists_regions_cut hEu.1 hF C S
    (fun i j p q e => g.solid_eq_imp (by rw [← hS, ← hS]; exact e))
    hslope (sg := fun i => -tubeSign (τ i))
    (fun i => by
      obtain ⟨e, he⟩ := g.tubes.exists_unit_eq_tubeSign i
      rcases Int.units_eq_one_or e with rfl | rfl <;> simp [← he])
    h hh (by rw [← hcore]; simp only [tubeCores, image_iUnion, hS])
  refine ⟨ε₀, hε₀, fun {A B θ χ ε δφ e c φ b R} hR he he4 he₀ heδ hφ hfix hq₀ hc8 hw hb hb0 hlb
    hlR hbA hRc hbR hbne {δ} hδ {x s} K inst {y₀} e₀ r harc => ?_⟩
  obtain ⟨ι, hι, seg, hC1, htail, hreg⟩ := hseg (δ := δ)
    (fun i t => by rw [hS, neg_neg]; exact hδ i t) K
  have hmain := exists_invariants_of_reading g hk hEu S hS h hh hnear hcore hR (D := D) rfl he he4
    heδ hφ hfix hq₀ hc8 hw hb hb0 hRc hbR hbne hδ K hC1 htail
    (fun bH h1 h2 h3 h4 => hreg e b R bH he he₀ hb hlb hlR hbA hRc hbR h1 h2 h3 h4)
    e₀ r harc
  intro d hd hmiss r' hr hr4 htubes εc Sc cb hSb hSw hcb hcbb ξ Y k₀
  obtain ⟨ψ', σ', g', htransfer, hinv⟩ := hmain d hd hmiss hr hr4 htubes εc Sc cb hSb hSw hcb hcbb
  obtain ⟨fL, hfL⟩ := exists_coresLinking_hom (hτ.scale hd.1) g'
  obtain ⟨I, I₀, dd, hI, hI₀, key⟩ := hinv fL hfL
  -- the given cells, as a subdivision of themselves
  have hfin : Finite (Σ n, Cell M n) := RelCWComplex.finite_cells_of_finite
  let X₀ : CellularSubdivision M := ⟨inferInstance, hfin, fun n a => ⟨⟨n, a⟩, subset_rfl⟩⟩
  exact (htransfer cl a ha).exists_charge_translation (hτ.scale hd.1) g' hfL X₀ x hI hI₀ key

end SpatialFramedLink

end Canon

end
