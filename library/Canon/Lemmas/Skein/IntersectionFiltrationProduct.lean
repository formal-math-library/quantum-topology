/-
The filtration of the skein algebra by intersection numbers is multiplicative.
-/
import Canon.Lemmas.SharedLemmasB.SurfaceIsotopy
import Canon.Lemmas.Checks.SurfaceCurves.SmoothIsotopic
import Canon.Lemmas.Skein.Centre.WildSets
import Canon.Lemmas.Skein.CurvePosition
import Canon.Lemmas.Skein.MulticurveBasis
import Canon.Lemmas.Skein.TransverseProduct
import Canon.Lemmas.Surface.CurveSmoothing
import Canon.Lemmas.Surface.EvenColouring
import Canon.Lemmas.Surface.SmoothMulticurveEssential
import Canon.Skein.IntersectionFiltration

/-!
# The filtration by intersection numbers is multiplicative

Let `𝒜` be a finite set of simple closed curves of a closed oriented surface none of which bounds a
disc.  The terms of the filtration `F_n` of the skein algebra associated to `𝒜` satisfy
`F_k F_l ⊆ F_{k+l}`.

It suffices to see for each `a` in `𝒜` that the product of two simple diagrams `α` and `β` is a
combination of simple diagrams `γ` with `I(γ, a) ≤ I(α, a) + I(β, a)`; for the simple diagrams are a
basis.  Smooth curves `c` and `c'` isotopic to `a` meet `α` and `β` in at most `I(α, a)` and
`I(β, a)` points.  An isotopy moves `c'` onto `c` and `β` along, and another one makes `β`
transverse to `α` without a common point on `c` and without new points on `c`.  The smoothings of
the crossings give simple diagrams which meet `c` only in points of `α` and `β`.

## Main results

* `Skein.curveClass_mul_curveClass_mem_span_geometricIntersection`: the product of two diagrams.
* `Skein.intersectionFiltration_eq_span`: the terms of the filtration.
* `Skein.mul_mem_intersectionFiltration`: the filtration is multiplicative.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Surface

noncomputable section

namespace Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A diffeomorphism isotopic to the identity moves every subset by a smooth isotopy. -/
theorem smoothIsotopic_image_of_isSmoothlyIsotopicRefl {φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F}
    (h : Manifold.IsSmoothlyIsotopicRefl φ) (C : Set F) : SmoothIsotopic C (φ '' C) := by
  obtain ⟨Ψ, hΨ, h0, h1⟩ := h.exists_family
  obtain ⟨Φ, hΦ⟩ := SharedLemmasB.exists_diffeomorph_track hΨ
  refine ⟨Φ, fun q => by rw [hΦ], fun p => (hΦ (0, p)).trans (Prod.ext rfl (h0 p)), ?_⟩
  exact image_congr fun p _ => by rw [hΦ]; exact h1 p

/-- Moving the curves of a system by a smooth isotopy of the surface does not change their class. -/
theorem curveClass_iUnion_range_comp (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R]
    (A : Rˣ) {n : ℕ} {y : Fin n → ℝ → F} (hy : IsCurveSystem y) {φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F}
    (h : SmoothIsotopic (⋃ j, range (y j)) (φ '' ⋃ j, range (y j))) :
    curveClass o R A (⋃ j, range (φ ∘ y j)) = curveClass o R A (⋃ j, range (y j)) := by
  rw [curveClass_eq_of_smoothIsotopic o R A (fun j => hy.isSmoothSimpleClosedCurve j)
    hy.pairwise_disjoint_range h, image_iUnion]
  simp only [range_comp]

/-- **Products and intersection numbers.**  On a closed oriented surface let `a` be a simple closed
curve which does not bound a disc.  The product of the classes of two diagrams without crossings is
a combination of classes of simple diagrams, whose intersection numbers with `a` are at most the sum
of those of the two diagrams. -/
theorem curveClass_mul_curveClass_mem_span_geometricIntersection [CompactSpace F]
    [BoundarylessManifold (𝓡∂ 2) F] (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R]
    (A : Rˣ) {m n : ℕ} {x : Fin m → ℝ → F} {y : Fin n → ℝ → F} (hx : IsCurveSystem x)
    (hy : IsCurveSystem y) {a : Set F} (ha : IsSimpleClosedCurve a) (hd : ¬ BoundsDisk a) :
    (curveClass o R A (⋃ i, range (x i)) * curveClass o R A (⋃ j, range (y j)) :
      SkeinAlgebra o R A) ∈ Submodule.span R (curveClass o R A '' {Γ | IsSmoothMulticurve Γ ∧
        geometricIntersection Γ a ≤ geometricIntersection (⋃ i, range (x i)) a +
          geometricIntersection (⋃ j, range (y j)) a}) := by
  have hK : ∀ {k : ℕ} {z : Fin k → ℝ → F}, IsCurveSystem z → IsCompact (⋃ i, range (z i)) :=
    fun hz => isCompact_iUnion fun i =>
      (hz.isSmoothSimpleClosedCurve i).isSimpleClosedCurve.isCompact
  obtain ⟨c₁, hc₁, h₁, hle₁, hf₁⟩ :=
    exists_isSmoothSimpleClosedCurve_encard_le o (hK hx) (fun p hp => hx.isArcAt hp) ha
  obtain ⟨c₂, hc₂, h₂, hle₂, hf₂⟩ :=
    exists_isSmoothSimpleClosedCurve_encard_le o (hK hy) (fun p hp => hy.isArcAt hp) ha
  have hm : ∀ c, IsSmoothSimpleClosedCurve c → IsotopicWithCompactSupport a c →
      IsSmoothMulticurve c := fun c hc h => by
    obtain ⟨φ, rfl⟩ := h.exists_homeomorph
    exact ⟨1, fun _ => φ '' a, fun _ =>
      ⟨hc, fun hb => hd ((boundsDisk_image_homeomorph φ a).1 hb.boundsDisk)⟩,
      fun i j hij => (hij (Subsingleton.elim i j)).elim, (iUnion_const _).symm⟩
  -- the second diagram, moved with its curve onto the first curve
  obtain ⟨Φ, hΦ1, hΦ0, hΦ⟩ := (Checks.smoothIsotopic_iff_isotopicB o (hm _ hc₂ h₂)
    (hm _ hc₁ h₁)).2 (.of_ambientIsotopic (h₂.symm.trans h₁).ambientIsotopic)
  let ψ := SurfaceDiagram.timeDiffeo Φ hΦ1 1
  have hψ : ψ '' c₂ = c₁ := hΦ
  have hyψ : IsCurveSystem fun j => ψ ∘ y j := hy.comp_diffeomorph ψ
  have hyψr : ⋃ j, range (ψ ∘ y j) = ψ '' ⋃ j, range (y j) := by
    simp only [range_comp, image_iUnion]
  have hψi : Injective ψ := ψ.injective
  have hcard : ((⋃ j, range (ψ ∘ y j)) ∩ c₁).encard = ((⋃ j, range (y j)) ∩ c₂).encard := by
    rw [hyψr, ← hψ, ← image_inter hψi, hψi.encard_image]
  obtain ⟨φ, hφ, htr, hcross, hφc⟩ := exists_diffeomorph_isTransversePair hx hyψ hc₁ hf₁
    (encard_ne_top_iff.1 (hcard ▸ encard_ne_top_iff.2 hf₂))
  have hprod := curveClass_mul_curveClass_mem_span htr o R A
    hc₁.isSimpleClosedCurve.isCompact.isClosed hcross
  rw [curveClass_iUnion_range_comp o R A hyψ
      (smoothIsotopic_image_of_isSmoothlyIsotopicRefl hφ _),
    curveClass_iUnion_range_comp o R A hy ⟨Φ, hΦ1, hΦ0, rfl⟩] at hprod
  refine Submodule.span_mono (image_mono ?_) hprod
  rintro Γ ⟨hΓ, hsub⟩
  refine ⟨hΓ, ?_⟩
  have h1 : Γ ∩ c₁ ⊆ (⋃ i, range (x i)) ∩ c₁ ∪ φ '' (⋃ j, range (ψ ∘ y j)) ∩ c₁ := by
    rintro p hp
    rcases hsub hp with h | h
    · exact .inl ⟨h, hp.2⟩
    · refine .inr ⟨?_, hp.2⟩
      simpa only [range_comp, image_iUnion] using h
  calc geometricIntersection Γ a
      ≤ (Γ ∩ c₁).encard := geometricIntersection_le_encard_inter (.refl _) h₁
    _ ≤ _ := encard_le_encard h1
    _ ≤ _ := encard_union_le _ _
    _ ≤ _ := add_le_add hle₁ (hφc.trans (hcard.trans_le hle₂))

/-- A simple diagram which consists of pairwise disjoint loops is a smooth multicurve. -/
theorem isSmoothMulticurve_of_isLoop {n : ℕ} {γ : Fin n → ℝ → F}
    (hγ : ∀ i, KCF.IsLoop (𝓡∂ 2) (γ i)) (hd : Pairwise (Disjoint on fun i => range (γ i)))
    (h : IsMulticurve (⋃ i, range (γ i))) : IsSmoothMulticurve (⋃ i, range (γ i)) := by
  have hc : IsCurveSystem γ := ⟨fun i => (hγ i).contMDiff, fun i => (hγ i).periodic,
    fun i => (hγ i).mfderiv_ne_zero, fun i j t t' h => by
      obtain rfl : i = j := by
        by_contra hij
        exact disjoint_left.1 (hd hij) ⟨t, rfl⟩ ⟨t', h.symm⟩
      exact ⟨rfl, (hγ i).eq_add_int t t' h⟩, fun i => (hγ i).isInteriorPoint⟩
  refine h.isSmoothMulticurve fun p hp => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  rw [connectedComponentIn_iUnion_of_mem (fun j =>
    (hc.isSmoothSimpleClosedCurve j).isSimpleClosedCurve.isConnected.isPreconnected) (fun j =>
    (hc.isSmoothSimpleClosedCurve j).isSimpleClosedCurve.isCompact.isClosed) hd hi]
  exact hc.isSmoothSimpleClosedCurve i

/-- A simple diagram whose vertical band is a framed link is a smooth multicurve. -/
theorem isSmoothMulticurve_of_coe_eq_prod_Icc {C : Set F} (hC : IsMulticurve C)
    {L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) : IsSmoothMulticurve C := by
  obtain ⟨n, b, hb, h⟩ := L.exists_bands
  obtain ⟨γ, hγ, hd, rfl⟩ := exists_isLoop_of_prod_Icc_eq_bandSet hb (hL.symm.trans h)
  exact isSmoothMulticurve_of_isLoop hγ hd hC

/-- A simple diagram of a surface without boundary is a smooth multicurve, or its class is the
unit. -/
theorem curveClass_eq_one_or_isSmoothMulticurve [BoundarylessManifold (𝓡∂ 2) F]
    (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ) {C : Set F}
    (hC : IsMulticurve C) : curveClass o R A C = 1 ∨ IsSmoothMulticurve C := by
  refine (curveClass_eq_one_or_exists_isLoop o R A C).imp_right ?_
  rintro ⟨n, γ, hγ, hd, h⟩
  rw [inwardCopy_of_boundaryless] at h
  subst h
  exact isSmoothMulticurve_of_isLoop hγ hd hC

/-- The intersection numbers of simple diagrams of a compact surface depend on their isotopy classes
only. -/
theorem geometricIntersection_congr_of_mem [CompactSpace F] {c : SmoothMulticurveClass F}
    {C D : Set F} (hC : C ∈ c) (hD : D ∈ c) (a : Set F) :
    geometricIntersection C a = geometricIntersection D a :=
  geometricIntersection_congr_left (.of_ambientIsotopic
    (SharedLemmasB.ambientIsotopic_of_smoothIsotopic
      (SmoothMulticurveClass.smoothIsotopic_of_mem hC hD))) a

/-- The intersection numbers of a simple diagram with finitely many simple closed curves depend on
its isotopy class only, and they are finite. -/
theorem exists_sum_geometricIntersection_eq [CompactSpace F] [BoundarylessManifold (𝓡∂ 2) F]
    (o : Manifold.Orientation (𝓡∂ 2) F) {𝒜 : Finset (Set F)}
    (h𝒜 : ∀ a ∈ 𝒜, IsSimpleClosedCurve a) :
    ∃ d : SmoothMulticurveClass F → ℕ, ∀ c, ∀ C ∈ c, ∑ a ∈ 𝒜, geometricIntersection C a = d c := by
  have hfin : ∀ c : SmoothMulticurveClass F, ∃ k : ℕ, ∀ C ∈ c,
      ∑ a ∈ 𝒜, geometricIntersection C a = k := fun c => by
    obtain ⟨C₀, hC₀⟩ := c.exists_mem
    have h0 : ∑ a ∈ 𝒜, geometricIntersection C₀ a ≠ ⊤ := WithTop.sum_ne_top.2 fun a ha =>
      ((SmoothMulticurveClass.isSmoothMulticurve_of_mem hC₀).isMulticurve
        o).geometricIntersection_ne_top (fun x => ⟨Manifold.planarChart (𝓡∂ 2) x,
          Manifold.mem_planarChart_source.2 ⟨mem_chart_source _ x,
            BoundarylessManifold.isInteriorPoint⟩⟩) (h𝒜 a ha)
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 h0
    exact ⟨k, fun C hC => (Finset.sum_congr rfl fun a _ =>
      geometricIntersection_congr_of_mem hC hC₀ a).trans hk.symm⟩
  choose d hd using hfin
  exact ⟨d, hd⟩

/-- The `n`-th term of the filtration is spanned by one simple diagram from each isotopy class whose
intersection numbers add up to at most `n`. -/
theorem intersectionFiltration_eq_span [BoundarylessManifold (𝓡∂ 2) F]
    (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ) {𝒜 : Finset (Set F)}
    {b : SmoothMulticurveClass F → SkeinAlgebra o R A} (hb : ∀ c, ∀ C ∈ c, b c = curveClass o R A C)
    {d : SmoothMulticurveClass F → ℕ}
    (hd : ∀ c, ∀ C ∈ c, ∑ a ∈ 𝒜, geometricIntersection C a = d c) (n : ℕ) :
    intersectionFiltration o R A 𝒜 n = Submodule.span R (b '' {c | d c ≤ n}) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨α, ⟨hα, hn⟩, rfl⟩
    -- the diagram is smooth, or its class is that of the empty one
    have key : ∃ C, IsSmoothMulticurve C ∧ curveClass o R A α = curveClass o R A C ∧
        ∑ a ∈ 𝒜, geometricIntersection C a ≤ n := by
      rcases curveClass_eq_one_or_isSmoothMulticurve o R A hα with h1 | h
      · have h0 := curveClass_iUnion_eq_prod o R A (c := fun _ : Fin 0 => (∅ : Set F))
          (fun i => i.elim0) fun i => i.elim0
        rw [iUnion_of_empty, List.ofFn_zero, List.prod_nil] at h0
        exact ⟨∅, isSmoothMulticurve_empty, h1.trans h0.symm, by simp⟩
      · exact ⟨α, h, rfl, hn⟩
    obtain ⟨C, hC, hαC, hCn⟩ := key
    have hm := (SmoothMulticurveClass.mem_mk_iff hC).2 ⟨hC, .refl C⟩
    exact Submodule.subset_span ⟨_, Nat.cast_le.1 ((hd _ C hm).symm.trans_le hCn),
      (hb _ C hm).trans hαC.symm⟩
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨C, hC⟩ := c.exists_mem
    rw [hb c C hC]
    have hm := (SmoothMulticurveClass.isSmoothMulticurve_of_mem hC).isMulticurve o
    exact Submodule.subset_span ⟨C, ⟨hm, (hd c C hC).trans_le (Nat.cast_le.2 hc)⟩, rfl⟩

/-- **The filtrations of a closed surface are multiplicative.**  For finitely many simple closed
curves of a closed oriented surface which do not bound discs the terms of the filtration of the
skein algebra satisfy `F_k F_l ⊆ F_{k+l}`. -/
theorem mul_mem_intersectionFiltration [CompactSpace F] [BoundarylessManifold (𝓡∂ 2) F]
    (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ) {𝒜 : Finset (Set F)}
    (h𝒜 : ∀ a ∈ 𝒜, IsSimpleClosedCurve a ∧ ¬ BoundsDisk a) {k l : ℕ} {x y : SkeinAlgebra o R A}
    (hx : x ∈ intersectionFiltration o R A 𝒜 k) (hy : y ∈ intersectionFiltration o R A 𝒜 l) :
    x * y ∈ intersectionFiltration o R A 𝒜 (k + l) := by
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o R A
  obtain ⟨d, hd⟩ := exists_sum_geometricIntersection_eq o fun a ha => (h𝒜 a ha).1
  rw [intersectionFiltration_eq_span o R A hb hd] at hx hy ⊢
  have hmul : (Submodule.span R (b '' {c | d c ≤ k}) : Submodule R (SkeinAlgebra o R A)) *
      Submodule.span R (b '' {c | d c ≤ l}) ≤ Submodule.span R (b '' {c | d c ≤ k + l}) := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨c, hc, rfl⟩, _, ⟨c', hc', rfl⟩, rfl⟩
    obtain ⟨C, hC⟩ := c.exists_mem
    obtain ⟨C', hC'⟩ := c'.exists_mem
    have hCd := hd c C hC
    have hCd' := hd c' C' hC'
    obtain ⟨m, x, hx, rfl⟩ :=
      (SmoothMulticurveClass.isSmoothMulticurve_of_mem hC).exists_isCurveSystem
    obtain ⟨n, y, hy, rfl⟩ :=
      (SmoothMulticurveClass.isSmoothMulticurve_of_mem hC').exists_isCurveSystem
    beta_reduce
    rw [hb c _ hC, hb c' _ hC']
    refine b.mem_span_image.2 fun e he => ?_
    obtain ⟨D, hD⟩ := e.exists_mem
    have hle : ∀ a ∈ 𝒜, geometricIntersection D a ≤ geometricIntersection (⋃ i, range (x i)) a +
        geometricIntersection (⋃ j, range (y j)) a := fun a ha => by
      have h1 : curveClass o R A '' {Γ | IsSmoothMulticurve Γ ∧ geometricIntersection Γ a ≤
          geometricIntersection (⋃ i, range (x i)) a + geometricIntersection (⋃ j, range (y j)) a} ⊆
          b '' {e | ∀ D ∈ e, geometricIntersection D a ≤
            geometricIntersection (⋃ i, range (x i)) a +
              geometricIntersection (⋃ j, range (y j)) a} := by
        rintro _ ⟨Γ, ⟨hΓ, hle⟩, rfl⟩
        have hm := (SmoothMulticurveClass.mem_mk_iff hΓ).2 ⟨hΓ, .refl Γ⟩
        refine ⟨_, fun D hD => ?_, hb _ _ hm⟩
        rwa [geometricIntersection_congr_of_mem hD hm a]
      exact b.mem_span_image.1 (Submodule.span_mono h1
        (curveClass_mul_curveClass_mem_span_geometricIntersection o R A hx hy (h𝒜 a ha).1
          (h𝒜 a ha).2)) he D hD
    refine Nat.cast_le.1 (?_ : (d e : ℕ∞) ≤ (k + l : ℕ))
    rw [← hd e D hD]
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_add_distrib, hCd, hCd', ← Nat.cast_add]
    exact Nat.cast_le.2 (Nat.add_le_add hc hc')
  exact hmul (Submodule.mul_mem_mul hx hy)

end Skein
