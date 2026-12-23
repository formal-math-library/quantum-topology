/-
The sign of a topological chart against an orientation.
-/
import Canon.Lemmas.AlgebraicTopology.LocalHomologyChain
import Canon.Lemmas.AlgebraicTopology.OpenSimplex
import Canon.Lemmas.Brouwer.InvarianceOfDimension

/-!
# The sign of a topological chart against an orientation

Let `M` be an oriented `C¹` manifold of dimension `n ≠ 0`, and let `g` map an open subset `D` of
a normed space `F` of dimension `n` homeomorphically onto an open subset of `M`: a topological
chart, with no differentiability.  At every point `q` of `D` the affine simplices of `D` around
`q` whose frames have a given orientation `ω` of `F`, read through `g`, represent the
orientation of `M` at `g q` up to one sign `c = ±1`, which is locally constant in `q`.  This
rests on the local homology at a point of an embedded simplex, which is infinite cyclic.

## Main definitions

* `AlgebraicTopology.IsLocalGenerator x σ`: the singular simplex `σ` generates the local
  homology at `x`, on finite chains.
* `Manifold.ChartRep o hg q ω c`: the affine simplices around `q` with frames of the orientation
  `ω`, read through `g` and multiplied by `c`, represent the orientation `o` at `g q`.

## Main results

* `AlgebraicTopology.exists_affineSimplexOn_isLocalGenerator`: a chart has, around every point,
  affine simplices that generate the local homology.
* `Manifold.isInteriorPoint_of_chart`: the points of a topological chart are interior points.
* `Manifold.exists_chartRep`, `Manifold.ChartRep.unique`, `Manifold.ChartRep.neg`,
  `Manifold.ChartRep.eventually`, `Manifold.ChartRep.of_isPreconnected`: the sign exists, is
  unique, changes with the orientation of the frame, and is locally constant.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology

noncomputable section

namespace AlgebraicTopology

section Generator

variable {X : Type} [TopologicalSpace X]

/-- If two chains are homologous relative to `S`, their difference is homologous to zero. -/
theorem HomologousRel.sub_zero {S : Set X} {n : ℕ} {c c' : singularChain X n}
    (h : HomologousRel S c c') : HomologousRel S (c' - c) 0 := by
  obtain ⟨w, u, hu, hw⟩ := h
  exact ⟨-w, -u, Submodule.neg_mem _ hu, by rw [map_neg, hw]; abel⟩

/-- Multiples of homologous multiples of simplices. -/
theorem HomologousRel.single_mul {S : Set X} {n : ℕ}
    {σ σ' : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌} {k k' : ℤ}
    (h : HomologousRel S (Finsupp.single σ k) (Finsupp.single σ' k')) (m : ℤ) :
    HomologousRel S (Finsupp.single σ (m * k)) (Finsupp.single σ' (m * k')) := by
  have h1 := h.zsmul m
  rwa [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul] at h1

/-- The singular simplex `σ` **generates the local homology at `x`**, on finite chains: no
multiple `k σ` with `k ≠ 0` is homologous to zero relative to the complement of `x`, and every
chain whose boundary misses `x` is homologous to a multiple of `σ` relative to the complement
of `x`. -/
def IsLocalGenerator (x : X) {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) : Prop :=
  (∀ k : ℤ, HomologousRel {x}ᶜ (Finsupp.single σ k) 0 → k = 0) ∧
    ∀ z : singularChain X n, singularChainBoundary X n z ∈ singularChainsIn X {x}ᶜ (n - 1) →
      ∃ m : ℤ, HomologousRel {x}ᶜ z (Finsupp.single σ m)

/-- Two simplices which generate the local homology at a point are homologous up to sign,
relative to the complement of the point. -/
theorem IsLocalGenerator.exists_homologousRel {x : X} {n : ℕ}
    {σ σ' : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌} (hσ : IsLocalGenerator x σ)
    (hσ' : IsLocalGenerator x σ')
    (hb : singularChainBoundary X n (Finsupp.single σ 1) ∈ singularChainsIn X {x}ᶜ (n - 1))
    (hb' : singularChainBoundary X n (Finsupp.single σ' 1) ∈ singularChainsIn X {x}ᶜ (n - 1)) :
    ∃ m : ℤ, (m = 1 ∨ m = -1) ∧
      HomologousRel {x}ᶜ (Finsupp.single σ' (1 : ℤ)) (Finsupp.single σ m) := by
  obtain ⟨m, hm⟩ := hσ.2 _ hb'
  obtain ⟨m', hm'⟩ := hσ'.2 _ hb
  have h1 := hm.single_mul m'
  rw [mul_one] at h1
  have h2 := (hm'.trans h1).sub_zero
  rw [← Finsupp.single_sub] at h2
  have h3 : m * m' = 1 := by
    have := hσ.1 _ h2
    linarith
  exact ⟨m, Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h3), hm⟩

/-- **An affine simplex in a chart generates the local homology.**  The standard simplex of
dimension `d + 1` has a point `b` with positive barycentric coordinates such that: if `g` maps
an open subset `D` of a normed space of dimension `d + 1` homeomorphically onto an open subset
of a Hausdorff space, every affine simplex in `D` whose edge vectors form a basis, read through
`g`, generates the local homology at the image of its point with the barycentric coordinates
`b`. -/
theorem exists_stdSimplex_point_forall_isLocalGenerator (d : ℕ) :
    ∃ b : stdSimplex ℝ (Fin (d + 1 + 1)), (∀ i, 0 < b i) ∧
      ∀ {X : Type} [TopologicalSpace X] [T2Space X] {F : Type} [NormedAddCommGroup F]
        [NormedSpace ℝ F] [FiniteDimensional ℝ F] {D : Set F} {g : F → X}
        (hg : ContinuousOn g D), Set.InjOn g D → (∀ U ⊆ D, IsOpen U → IsOpen (g '' U)) →
        ∀ (a : Fin (d + 1 + 1) → F)
          (ha : ∀ t : stdSimplex ℝ (Fin (d + 1 + 1)), SingularSimplex.affine a t ∈ D)
          (w : Basis (Fin (d + 1)) ℝ F), (∀ i, w i = a i.succ - a 0) →
          IsLocalGenerator (g (SingularSimplex.affine a b)) (affineSimplexOn hg a ha) := by
  obtain ⟨b, hb, h⟩ := exists_stdSimplex_point_forall_homologousRel.{0} d
  refine ⟨b, hb, fun {X} _ _ {F} _ _ _ {D} {g} hg hinj hopen a ha w hw => ?_⟩
  let σ : C(stdSimplex ℝ (Fin (d + 2)), X) := ⟨fun t => g (SingularSimplex.affine a t),
    hg.comp_continuous (SingularSimplex.affine a).continuous ha⟩
  have hemb : Topology.IsEmbedding σ :=
    (Continuous.isClosedEmbedding σ.continuous fun t t' htt' =>
      affine_injective_of_basis a w hw (hinj (ha t) (ha t') htt')).isEmbedding
  have hsub : openSimplex a ⊆ D := by
    rintro _ ⟨t, -, rfl⟩
    exact ha t
  have hnhds : Set.range σ ∈ 𝓝 (σ b) := by
    refine Filter.mem_of_superset ((hopen _ hsub (isOpen_openSimplex a w hw)).mem_nhds
      ⟨_, affine_mem_openSimplex a hb, rfl⟩) ?_
    rintro _ ⟨_, ⟨t, -, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩
  exact h σ hemb hnhds

/-- **Generating simplices of a chart.**  Let `g` map an open subset `D` of a normed space of
dimension `d + 1` homeomorphically onto an open subset of a Hausdorff space.  Around every point
`q` of `D` there is an affine simplex in `D`, with `q` in its open interior and with a frame of
any given orientation, which read through `g` generates the local homology at `g q` and whose
boundary misses `g q`. -/
theorem exists_affineSimplexOn_isLocalGenerator [T2Space X] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {d : ℕ} (hF : finrank ℝ F = d + 1) {D : Set F}
    {g : F → X} (hD : IsOpen D) (hg : ContinuousOn g D) (hinj : Set.InjOn g D)
    (hopen : ∀ U ⊆ D, IsOpen U → IsOpen (g '' U)) {q : F} (hq : q ∈ D)
    (ω : Orientation ℝ F (Fin (d + 1))) :
    ∃ (a : Fin (d + 1 + 1) → F)
      (ha : ∀ t : stdSimplex ℝ (Fin (d + 1 + 1)), SingularSimplex.affine a t ∈ D)
      (t₀ : stdSimplex ℝ (Fin (d + 1 + 1))) (w : Basis (Fin (d + 1)) ℝ F),
      (∀ k, 0 < t₀ k) ∧ SingularSimplex.affine a t₀ = q ∧ (∀ i, w i = a i.succ - a 0) ∧
        w.orientation = ω ∧ IsLocalGenerator (g q) (affineSimplexOn hg a ha) ∧
        singularChainBoundary X (d + 1) (Finsupp.single (affineSimplexOn hg a ha) 1) ∈
          singularChainsIn X {g q}ᶜ d := by
  obtain ⟨b, hb, hgen⟩ := exists_stdSimplex_point_forall_isLocalGenerator d
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hD q hq
  obtain ⟨w, hwω, hsub⟩ :=
    exists_basis_simplexAround_subset_ball hF (Nat.succ_ne_zero d) q ω hr b
  have ha : ∀ t : stdSimplex ℝ (Fin (d + 1 + 1)),
      SingularSimplex.affine (simplexAround q w b) t ∈ D := fun t => hball (hsub t)
  have hw : ∀ i, w i = simplexAround q w b i.succ - simplexAround q w b 0 := fun i =>
    (simplexAround_succ_sub q w b i).symm
  have h₀ : SingularSimplex.affine (simplexAround q w b) b = q :=
    sum_smul_simplexAround q w (stdSimplex.sum_eq_one b)
  have h1 := hgen hg hinj hopen _ ha w hw
  rw [h₀] at h1
  refine ⟨_, ha, b, w, hb, h₀, hw, hwω, h1, ?_⟩
  refine singularChainBoundary_single_affineSimplexOn_mem hg _ ha 1 fun t ht hgt => ?_
  have h2 : SingularSimplex.affine (simplexAround q w b) t = q := hinj (ha t) hq hgt
  have h3 := affine_injective_of_basis _ w hw (h2.trans h₀.symm)
  obtain ⟨k, hk⟩ := ht
  rw [h3] at hk
  exact (hb k).ne' hk

end Generator

end AlgebraicTopology

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [IsManifold I 1 M] in
/-- **The points of a topological chart are interior points.**  If `g` maps an open subset `D`
of a normed space of the dimension of the manifold `M` homeomorphically onto an open subset of
`M`, the points of `g '' D` are interior points of `M`. -/
theorem isInteriorPoint_of_chart [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hdim : finrank ℝ F = finrank ℝ E) {D : Set F} {g : F → M} (hD : IsOpen D)
    (hg : ContinuousOn g D) (hinj : Set.InjOn g D)
    (hopen : ∀ U ⊆ D, IsOpen U → IsOpen (g '' U)) {q : F} (hq : q ∈ D) :
    I.IsInteriorPoint (g q) := by
  rw [Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph]
  have hf : Topology.IsOpenEmbedding (D.domRestrict g) := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuousOn_iff_continuous_domRestrict.1 hg) (Set.injOn_iff_injective.1 hinj) fun U hU => ?_
    have hfU : D.domRestrict g '' U = g '' (Subtype.val '' U) := by
      rw [Set.image_image]
      rfl
    rw [hfU]
    exact hopen _ (Subtype.coe_image_subset D U) (hD.isOpenMap_subtype_val U hU)
  have : Nonempty D := ⟨⟨q, hq⟩⟩
  let L : F ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hdim
  refine ⟨(hf.toOpenPartialHomeomorph _).symm.trans
    ((hD.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
      L.toHomeomorph.toOpenPartialHomeomorph), ?_⟩
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source,
    Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ]
  exact ⟨⟨q, hq⟩, rfl⟩

/-- For the topological chart `g` on `D`, the affine simplices around `q` whose frames have the
orientation `ω`, read through `g` and multiplied by `c`, **represent the orientation `o` at
`g q`**: some affine simplex in `D` with `q` in its open interior and a frame of the
orientation `ω` does. -/
def ChartRep (o : Orientation I M) {D : Set F} {g : F → M} (hg : ContinuousOn g D) {n : ℕ}
    (q : F) (ω : _root_.Orientation ℝ F (Fin n)) (c : ℤ) : Prop :=
  ∃ (a : Fin (n + 1) → F)
    (ha : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a t ∈ D)
    (t₀ : stdSimplex ℝ (Fin (n + 1))) (w : Basis (Fin n) ℝ F),
    (∀ k, 0 < t₀ k) ∧ SingularSimplex.affine a t₀ = q ∧ (∀ i, w i = a i.succ - a 0) ∧
      w.orientation = ω ∧ IsLocalCycleAt o (Finsupp.single (affineSimplexOn hg a ha) c) (g q)

variable {o : Orientation I M} {D : Set F} {g : F → M} {hg : ContinuousOn g D} {n : ℕ} {q : F}
  {ω : _root_.Orientation ℝ F (Fin n)} {c : ℤ}

/-- The point of a chart at which simplices represent the orientation lies in the domain. -/
theorem ChartRep.mem (h : ChartRep o hg q ω c) : q ∈ D := by
  obtain ⟨a, ha, t₀, w, -, h₀, -⟩ := h
  exact h₀ ▸ ha t₀

/-- If the simplices around `q` with frames of the orientation `ω` represent the orientation
with the sign `c`, then every one of them does. -/
theorem ChartRep.isLocalCycleAt [FiniteDimensional ℝ F] (h : ChartRep o hg q ω c)
    (hD : D ∈ 𝓝 q) (hinj : Set.InjOn g D) (a : Fin (n + 1) → F)
    (ha : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a t ∈ D)
    (t₀ : stdSimplex ℝ (Fin (n + 1))) (ht₀ : ∀ k, 0 < t₀ k)
    (h₀ : SingularSimplex.affine a t₀ = q) (w : Basis (Fin n) ℝ F)
    (hw : ∀ i, w i = a i.succ - a 0) (hω : w.orientation = ω) :
    IsLocalCycleAt o (Finsupp.single (affineSimplexOn hg a ha) c) (g q) := by
  have hq := h.mem
  obtain ⟨a', ha', t₀', w', ht₀', h₀', hw', hω', hloc⟩ := h
  have key := (homologousRel_affineSimplexOn hg hD (fun q' hq' hqq' => hinj hq' hq hqq') a' a
    ha' ha t₀' t₀ ht₀' ht₀ h₀' h₀ w' w hw' hw).1 (hω'.trans hω.symm)
  have key' := key.single_mul c
  rw [mul_one] at key'
  exact hloc.of_homologousRel key'

/-- Reversing the orientation of the frames reverses the sign. -/
theorem ChartRep.neg [FiniteDimensional ℝ F] (hF : finrank ℝ F = n) (hn : n ≠ 0)
    (h : ChartRep o hg q ω c) (hD : IsOpen D) (hinj : Set.InjOn g D) :
    ChartRep o hg q (-ω) (-c) := by
  have hq := h.mem
  obtain ⟨a', ha', t₀', w', ht₀', h₀', hw', hω', hloc⟩ := h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hD q hq
  obtain ⟨w, hwω, hsub⟩ := exists_basis_simplexAround_subset_ball hF hn q (-ω) hr t₀'
  have ha : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      SingularSimplex.affine (simplexAround q w t₀') t ∈ D := fun t => hball (hsub t)
  have hw : ∀ i, w i = simplexAround q w t₀' i.succ - simplexAround q w t₀' 0 := fun i =>
    (simplexAround_succ_sub q w t₀' i).symm
  have h₀ : SingularSimplex.affine (simplexAround q w t₀') t₀' = q :=
    sum_smul_simplexAround q w (stdSimplex.sum_eq_one t₀')
  have hne : w'.orientation ≠ w.orientation := by
    rw [hω', hwω]
    exact Module.Ray.ne_neg_self ω
  obtain ⟨W, U, hU, hW⟩ := (homologousRel_affineSimplexOn hg (hD.mem_nhds hq)
    (fun q' hq' hqq' => hinj hq' hq hqq') a' _ ha' ha t₀' t₀' ht₀' ht₀' h₀' h₀ w' w hw'
    hw).2 hne
  refine ⟨_, ha, t₀', w, ht₀', h₀, hw, hwω, hloc.of_homologousRel
    ⟨c • W, c • U, Submodule.smul_mem _ _ hU, ?_⟩⟩
  rw [map_smul, hW, zero_sub, smul_sub, smul_neg, smul_add, Finsupp.smul_single,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_neg]
  abel

variable [T2Space M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- **The sign of a chart exists.**  Let `g` map an open subset `D` of a normed space of the
dimension `n ≠ 0` of the oriented manifold `M` homeomorphically onto an open subset of `M`.  At
every point `q` of `D` and for every orientation `ω` of the space, the affine simplices around
`q` with frames of the orientation `ω`, read through `g`, represent the orientation of `M` at
`g q` with a sign `c = ±1`. -/
theorem exists_chartRep (o : Orientation I M) {n : ℕ} (hn : n ≠ 0) (hE : finrank ℝ E = n)
    (hF : finrank ℝ F = n) {D : Set F} {g : F → M} (hD : IsOpen D) (hg : ContinuousOn g D)
    (hinj : Set.InjOn g D) (hopen : ∀ U ⊆ D, IsOpen U → IsOpen (g '' U)) {q : F} (hq : q ∈ D)
    (ω : _root_.Orientation ℝ F (Fin n)) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ChartRep o hg q ω c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hx : I.IsInteriorPoint (g q) :=
    isInteriorPoint_of_chart (hF.trans hE.symm) hD hg hinj hopen hq
  -- the preferred chart at `g q`, on the interior of its target, is a chart in the same sense
  have hDo : IsOpen (interior (extChartAt I (g q)).target) := isOpen_interior
  have hpD : extChartAt I (g q) (g q) ∈ interior (extChartAt I (g q)).target :=
    I.isInteriorPoint_iff.1 hx
  have hDt : interior (extChartAt I (g q)).target ⊆ (extChartAt I (g q)).target :=
    interior_subset
  have hgA : ContinuousOn (extChartAt I (g q)).symm (interior (extChartAt I (g q)).target) :=
    (continuousOn_extChartAt_symm (I := I) (g q)).mono hDt
  have hinjA : Set.InjOn (extChartAt I (g q)).symm (interior (extChartAt I (g q)).target) :=
    (extChartAt I (g q)).symm.injOn.mono hDt
  have hopenA : ∀ V ⊆ interior (extChartAt I (g q)).target, IsOpen V →
      IsOpen ((extChartAt I (g q)).symm '' V) := fun V hV hVo => by
    rw [(extChartAt I (g q)).symm_image_eq_source_inter_preimage (hV.trans hDt)]
    exact isOpen_extChartAt_preimage' (g q) hVo
  have hgx : (extChartAt I (g q)).symm (extChartAt I (g q) (g q)) = g q := extChartAt_to_inv (g q)
  -- a chain which represents the orientation at `g q`, and the affine simplex in its definition
  obtain ⟨N, hN, -, -, ⟨z₀, -, hz₀⟩, -⟩ := exists_nhds_isLocalCycleAt o hE hx Filter.univ_mem
  have hz₀x := hz₀ _ (mem_of_mem_nhds hN)
  obtain ⟨a₃, b₃, t₃, τ, W, U, c₀, hb₃, hor, ht₃, hp₃, hτ, hU, hW⟩ := hz₀x
  have hc₀ : c₀ = 1 ∨ c₀ = -1 := hor.imp (fun h => h.2) fun h => h.2
  have ha₃ : ∀ t : stdSimplex ℝ (Fin (d + 1 + 1)),
      SingularSimplex.affine a₃ t ∈ (extChartAt I (g q)).target := fun t => (hτ t).1
  have hτe : τ = affineSimplexOn (continuousOn_extChartAt_symm (I := I) (g q)) a₃ ha₃ := by
    apply SingularSimplex.ext_toMap
    intro t
    rw [affineSimplexOn, SingularSimplex.toMap_ofMap]
    exact (hτ t).2
  have hB : ∀ i : Fin (d + 1), (b₃.reindex (finCongr hE)) i = a₃ i.succ - a₃ 0 := by
    intro i
    rw [Basis.reindex_apply]
    exact hb₃ _ _ (by simp)
  have hrep₃ : ChartRep o (continuousOn_extChartAt_symm (I := I) (g q)) (extChartAt I (g q) (g q))
      (b₃.reindex (finCongr hE)).orientation c₀ := by
    refine ⟨a₃, ha₃, t₃, b₃.reindex (finCongr hE), ht₃, hp₃, hB, rfl, ?_⟩
    rw [hgx, ← hτe]
    exact (hz₀ _ (mem_of_mem_nhds hN)).of_homologousRel ⟨-W, -U, Submodule.neg_mem _ hU, by
      rw [map_neg, hW]; abel⟩
  -- generating simplices on both sides
  obtain ⟨a₂, ha₂, t₂, w₂, ht₂, h₂, hw₂, hω₂, hgen₂, hbd₂⟩ :=
    exists_affineSimplexOn_isLocalGenerator hE hDo hgA hinjA hopenA hpD
      (b₃.reindex (finCongr hE)).orientation
  obtain ⟨a₁, ha₁, t₁, w₁, ht₁, h₁, hw₁, hω₁, hgen₁, hbd₁⟩ :=
    exists_affineSimplexOn_isLocalGenerator hF hD hg hinj hopen hq ω
  rw [hgx] at hgen₂ hbd₂
  have hz₂ := hrep₃.isLocalCycleAt
    (mem_interior_iff_mem_nhds.1 hpD) (extChartAt I (g q)).symm.injOn a₂ (fun t => hDt (ha₂ t))
    t₂ ht₂ h₂ w₂ hw₂ hω₂
  rw [hgx] at hz₂
  obtain ⟨m, hm, hhom⟩ := hgen₂.exists_homologousRel hgen₁ hbd₂ hbd₁
  have h3 := hhom.single_mul (c₀ * m)
  have hmm : c₀ * m * m = c₀ := by
    rcases hm with rfl | rfl <;> ring
  rw [mul_one, hmm] at h3
  refine ⟨c₀ * m, ?_, a₁, ha₁, t₁, w₁, ht₁, h₁, hw₁, hω₁, hz₂.of_homologousRel h3.symm⟩
  rcases hc₀ with rfl | rfl <;> rcases hm with rfl | rfl <;> simp

/-- **The sign of a chart is unique.** -/
theorem ChartRep.unique {c' : ℤ} (hn : n ≠ 0) (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
    (hD : IsOpen D) (hinj : Set.InjOn g D) (hopen : ∀ U ⊆ D, IsOpen U → IsOpen (g '' U))
    (h : ChartRep o hg q ω c) (h' : ChartRep o hg q ω c') : c = c' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hq := h.mem
  obtain ⟨a₁, ha₁, t₁, w₁, ht₁, h₁, hw₁, hω₁, hgen₁, -⟩ :=
    exists_affineSimplexOn_isLocalGenerator hF hD hg hinj hopen hq ω
  have hz := h.isLocalCycleAt (hD.mem_nhds hq) hinj a₁ ha₁ t₁ ht₁ h₁ w₁ hw₁ hω₁
  have hz' := h'.isLocalCycleAt (hD.mem_nhds hq) hinj a₁ ha₁ t₁ ht₁ h₁ w₁ hw₁ hω₁
  have hx : I.IsInteriorPoint (g q) :=
    isInteriorPoint_of_chart (hF.trans hE.symm) hD hg hinj hopen hq
  have h2 := (hz.homologousRel hE hx hz').sub_zero
  rw [← Finsupp.single_sub] at h2
  have h3 := hgen₁.1 _ h2
  linarith

/-- **The sign of a chart is locally constant.** -/
theorem ChartRep.eventually (hE : finrank ℝ E = n) (hF : finrank ℝ F = n) (hD : IsOpen D)
    (hinj : Set.InjOn g D) (hopen : ∀ U ⊆ D, IsOpen U → IsOpen (g '' U))
    (h : ChartRep o hg q ω c) : ∀ᶠ q' in 𝓝 q, ChartRep o hg q' ω c := by
  obtain ⟨a, ha, t₀, w, ht₀, h₀, hw, hω, hloc⟩ := h
  have hsub : openSimplex a ⊆ D := by
    rintro _ ⟨t, -, rfl⟩
    exact ha t
  have hqU : q ∈ openSimplex a := h₀ ▸ affine_mem_openSimplex a ht₀
  refine Filter.mem_of_superset ((isOpen_openSimplex a w hw).mem_nhds hqU) ?_
  rintro _ ⟨t', ht', rfl⟩
  refine ⟨a, ha, t', w, ht', rfl, hw, hω, ?_⟩
  refine IsLocalCycleAt.of_isPreconnected hE (Ω := g '' openSimplex a)
    (hopen _ hsub (isOpen_openSimplex a w hw))
    ((convex_openSimplex a w hw).isPreconnected.image g (hg.mono hsub))
    (fun x hx => ?_) ?_ ⟨q, hqU, rfl⟩ ⟨_, affine_mem_openSimplex a ht', rfl⟩ hloc
  · obtain ⟨p, hp, rfl⟩ := hx
    exact isInteriorPoint_of_chart (hF.trans hE.symm) hD hg hinj hopen (hsub hp)
  · refine singularChainBoundary_single_affineSimplexOn_mem hg a ha c fun t ht => ?_
    rintro ⟨p, hp, hpt⟩
    rw [hinj (hsub hp) (ha t) hpt] at hp
    exact affine_notMem_openSimplex a w hw ht hp

/-- **The sign of a chart is constant on connected sets.**  If the simplices with frames of the
orientation `ω` represent the orientation with the sign `c` at one point of a preconnected
subset of the domain of a chart, they do at every point of the subset. -/
theorem ChartRep.of_isPreconnected (hn : n ≠ 0) (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
    (hD : IsOpen D) (hinj : Set.InjOn g D) (hopen : ∀ U ⊆ D, IsOpen U → IsOpen (g '' U))
    {S : Set F}
    (hS : IsPreconnected S) (hSD : S ⊆ D) {q' : F} (hq : q ∈ S) (hq' : q' ∈ S)
    (h : ChartRep o hg q ω c) : ChartRep o hg q' ω c := by
  have hA : IsOpen {p | ChartRep o hg p ω c} :=
    isOpen_iff_mem_nhds.2 fun p hp => hp.eventually hE hF hD hinj hopen
  have hB : IsOpen {p | ChartRep o hg p ω (-c)} :=
    isOpen_iff_mem_nhds.2 fun p hp => hp.eventually hE hF hD hinj hopen
  have hc0 : ∀ p, ChartRep o hg p ω c → c ≠ 0 := by
    rintro p hp rfl
    obtain ⟨c₁, hc₁, hp₁⟩ := exists_chartRep o hn hE hF hD hg hinj hopen hp.mem ω
    have := hp.unique hn hE hF hD hinj hopen hp₁
    rcases hc₁ with rfl | rfl <;> simp at this
  have hsub := hS.subset_left_of_subset_union hA hB
    (Set.disjoint_left.2 fun p hp hp' => by
      have h1 := ChartRep.unique hn hE hF hD hinj hopen hp hp'
      exact hc0 p hp (by linarith))
    (fun p hp => by
      obtain ⟨c₁, hc₁, hp₁⟩ := exists_chartRep o hn hE hF hD hg hinj hopen (hSD hp) ω
      obtain ⟨c₂, hc₂, hq₂⟩ := exists_chartRep o hn hE hF hD hg hinj hopen (hSD hq) ω
      have hcc := h.unique hn hE hF hD hinj hopen hq₂
      rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
      · exact Or.inl (hcc ▸ hp₁)
      · exact Or.inr (by rw [hcc]; exact hp₁)
      · exact Or.inr (by rw [hcc]; exact hp₁)
      · exact Or.inl (hcc ▸ hp₁))
    ⟨q, hq, h⟩
  exact hsub hq'

end Manifold
