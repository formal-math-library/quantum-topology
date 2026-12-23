/-
Core systems of a thickened surface whose shadow lies in the image of one plane chart.
-/
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.Bracket.Span
import Canon.Lemmas.Skein.CoreFraming
import Canon.Lemmas.Skein.CoreTwist
import Canon.Lemmas.Skein.Fibred.ChartFacts
import Canon.Lemmas.Skein.FiniteGeneration.CutInterior
import Canon.Lemmas.Skein.FiniteGeneration.PlaneChart
import Canon.Lemmas.Skein.FiniteGeneration.StackProduct
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.OpensRestrict

/-!
# Links inside one chart are scalars

A fibre chart `ψ : ℝ³ → M` of a projection `p : M → F` is an orientation-preserving open
embedding of `ℝ³`.  A framed link of `M` which lies in the image of `ψ` is therefore the image of
a framed link of `ℝ³`, and since the skein module of `ℝ³` is spanned by the class of the empty
link, its class in the skein module of `M` is a multiple of the class of the empty link.

For the thickened surface `F × ℝ` this gives the case of the finite generation argument without
crossings of the cut system: a system of curves whose shadow lies in the image of one plane chart
of `F`, for instance in one cell of a cut system, has all its framed links among the scalars of
the skein algebra.

## Main results

* `Skein.Fibred.IsFibreChart.exists_isBandFamily_comp_eq`: a family of bands in the image of a
  fibre chart is the image of a family of bands of `ℝ³`.
* `Skein.Fibred.IsFibreChart.mk_mem_span_mk_empty`: the class of a framed link in the image of a
  fibre chart is a multiple of the class of the empty link.
* `Skein.Fibred.IsFibreChart.coreSpan_le_span_mk_empty`: the same for all the framed links with
  given cores in the image of a fibre chart.
* `Skein.Fibred.coreSpan_le_span_one_of_fst_mem_range`: the framed links of `F × ℝ` whose cores
  have their shadow in the image of one plane chart are scalars of the skein algebra.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- A family of bands of `M` whose bands lie in the image of a fibre chart `ψ` is the image under
`ψ` of a family of bands of `ℝ³`. -/
theorem IsFibreChart.exists_isBandFamily_comp_eq (h : IsFibreChart o p e ψ) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hsub : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ range ψ) :
    ∃ b₀ : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₀ ∧
        ∀ i s t, |t| ≤ 1 → ψ (b₀ i (s, t)) = b i (s, t) := by
  let V : TopologicalSpace.Opens M := ⟨range ψ, h.isOpen_range⟩
  obtain ⟨b', hb', hbb'⟩ := hb.exists_opens (U := V) hsub
  -- the chart as a map into its image, and its inverse
  have hψV : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞
      fun q => (⟨ψ q, mem_range_self q⟩ : V) :=
    (Manifold.isLocalDiffeomorph_codRestrict_opens h.isLocalDiffeomorph V mem_range_self).contMDiff
  have hg : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ fun x : V => fibreInv ψ (x : M) :=
    fun x => (h.contMDiffAt_fibreInv x.2).comp x contMDiff_subtype_val.contMDiffAt
  have hleft : ∀ x : V, (⟨ψ (fibreInv ψ (x : M)), mem_range_self _⟩ : V) = x := fun x =>
    Subtype.ext (h.apply_fibreInv x.2)
  refine ⟨fun i q => fibreInv ψ (b' i q : M), ?_, fun i s t ht => ?_⟩
  · have hinj : Function.Injective fun x : V => fibreInv ψ (x : M) := fun x y hxy => by
      rw [← hleft x, ← hleft y]
      exact Subtype.ext (congrArg ψ hxy)
    exact hb'.comp_of_injOn hg hinj.injOn
      (fun x _ => injective_mfderiv_of_leftInverse (hg.mdifferentiableAt (by simp))
        (hψV.mdifferentiableAt (by simp)) hleft)
      (fun _ _ => BoundarylessManifold.isInteriorPoint)
  · rw [h.apply_fibreInv (b' i (s, t)).2, hbb' i s t ht]

/-- **A framed link inside a chart is a scalar.**  The class of a framed link of `M` which lies
in the image of a fibre chart is a multiple of the class of the empty link: the link is the image
of a framed link of `ℝ³`, whose skein module is spanned by the class of the empty link. -/
theorem IsFibreChart.mk_mem_span_mk_empty [T2Space M] (h : IsFibreChart o p e ψ) (R : Type*)
    [CommRing R] (A : Rˣ) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hsub : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ range ψ) {L : FramedLink I M}
    (hL : (L : Set M) = bandSet b) :
    SkeinModule.mk o R A L ∈ Submodule.span R {SkeinModule.mk o R A ∅} := by
  obtain ⟨b₀, hb₀, hψb⟩ := h.exists_isBandFamily_comp_eq hb hsub
  set L₀ : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    ⟨bandSet b₀, n, b₀, hb₀, rfl⟩ with hL₀
  have himage : (L : Set M) = ψ '' (L₀ : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [hL]
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨b₀ i (s, t), ⟨i, s, t, ht, rfl⟩, hψb i s t ht⟩
    · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
      exact ⟨i, s, t, ht, (hψb i s t ht).symm⟩
  have hmap : SkeinModule.map (Manifold.Orientation.euclidean 3) o R A ψ
      (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L₀) = SkeinModule.mk o R A L :=
    SkeinModule.map_mk_of_coe_eq h.contMDiff h.injective h.preserves himage
  have hempty : SkeinModule.map (Manifold.Orientation.euclidean 3) o R A ψ
      (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅) = SkeinModule.mk o R A ∅ := by
    rw [SkeinModule.map_mk h.contMDiff h.injective h.preserves, FramedLink.map_empty]
  have hmem : SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L₀ ∈
      Submodule.span R {SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅} := by
    rw [SkeinModule.span_mk_empty]
    exact Submodule.mem_top
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
  rw [← hmap, ← hr, map_smul, hempty]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- The classes of all the framed links whose cores form a given core system in the image of a
fibre chart are multiples of the class of the empty link. -/
theorem IsFibreChart.coreSpan_le_span_mk_empty [T2Space M] (h : IsFibreChart o p e ψ)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) (hsub : ∀ i s, c i s ∈ range ψ) :
    coreSpan o R A c ≤ Submodule.span R {SkeinModule.mk o R A ∅} := by
  obtain ⟨b, hb, hbc⟩ := hc.exists_isBandFamily hE
  obtain ⟨w, hw0, hw1, hw⟩ := exists_pos_forall_band_mem hb (U := fun _ => range ψ)
    (fun _ => h.isOpen_range) fun i s => by rw [hbc]; exact hsub i s
  have hb' : IsBandFamily I (thinBand w b) := hb.thinBand hw0 hw1
  have hb'c : ∀ i s, thinBand w b i (s, 0) = c i s := fun i s => by
    rw [thinBand_apply, mul_zero, hbc]
  have hmem : ∀ i s t, |t| ≤ 1 → thinBand w b i (s, t) ∈ range ψ := by
    intro i s t ht
    rw [thinBand_apply]
    refine hw i s _ ?_
    rw [abs_mul, abs_of_pos hw0]
    exact mul_le_of_le_one_right hw0.le ht
  rw [coreSpan_eq_span_singleton o hE R A hb' hb'c
    (L := ⟨bandSet (thinBand w b), n, _, hb', rfl⟩) rfl, Submodule.span_singleton_le_iff_mem]
  exact h.mk_mem_span_mk_empty R A hb' hmem rfl

end Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

/-- **Curves over one plane chart are scalars.**  Let `K` be a core system of the thickened
surface `F × ℝ` all of whose points lie over the image of one plane chart `ε` of `F`.  Then the
classes of the framed links with cores `K` are scalar multiples of the unit of the skein algebra
of `F`. -/
theorem coreSpan_le_span_one_of_fst_mem_range [T2Space F] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) {ε : ℝ × ℝ → F}
    (hε : IsPlaneChart I ε) {n : ℕ} {K : Fin n → ℝ → F × ℝ}
    (hK : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) K) (hKε : ∀ i s, (K i s).1 ∈ range ε) :
    coreSpan (thickenedOrientation o) R A K ≤ Submodule.span R {(1 : SkeinAlgebra o R A)} := by
  have hE3 : Module.finrank ℝ (E × ℝ) = 3 := by
    rw [Module.finrank_prod, hE, Module.finrank_self]
  obtain ⟨e, ψ, hψ, hsrc, -, -, -⟩ := hε.exists_isFibreChart hE o
  rw [SkeinAlgebra.one_def]
  refine hψ.coreSpan_le_span_mk_empty hE3 R A hK fun i s => ?_
  exact hψ.mem_range _ (hK.2.2.2.2 i s) (by rw [hsrc]; exact hKε i s)

end Skein.Fibred
