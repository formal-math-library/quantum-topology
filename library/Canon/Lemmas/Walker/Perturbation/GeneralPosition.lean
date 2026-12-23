/-
One isotopy makes a map transverse to finitely many others.
-/
import Canon.Lemmas.FloerAnalysis.TR.ParametrisedRegular
import Canon.Lemmas.Walker.Perturbation.Motion
import Canon.Manifold.CompactIsotopy
import Canon.Manifold.Intersection
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Topology.Maps.Proper.Basic

/-!
# General position with respect to several maps

Let a proper map meet each of finitely many other proper maps in a compact set.  For almost all
small parameters of a family of diffeomorphisms that moves the common points in every direction, the
moved map is transverse to all the others.

## Main results

* `ComparisonTheorems.Walker.exists_isotopy_forall_transverse`: one compactly supported isotopy makes a
  map transverse to finitely many others.
-/

open scoped Manifold ContDiff Topology
open Filter Function Manifold MeasureTheory Metric Set

noncomputable section

namespace ComparisonTheorems.Walker

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} [IA.Boundaryless]
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

section Local

variable {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

/-- **Parametric transversality, locally**: near a common point that the parameter moves in every
direction, the parameters with a common point that is not transverse form a null set. -/
theorem exists_nhds_null_not_transverse [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [μ.IsAddHaarMeasure] {w : P × A → N} (hw : ContMDiff (𝓘(ℝ, P).prod IA) I ∞ w) {g : B → N}
    (hg : ContMDiff IB I ∞ g) {z₀ : P} {a₀ : A} {b₀ : B} (h₀ : w (z₀, a₀) = g b₀)
    (hs : Surjective (mfderiv 𝓘(ℝ, P) I (fun z => w (z, a₀)) z₀)) :
    ∃ O ∈ 𝓝 (z₀, a₀, b₀), μ {z | ∃ a b, (z, a, b) ∈ O ∧ w (z, a) = g b ∧
      ¬Surjective (sumDeriv IA IB I (fun a => w (z, a)) g a b)} = 0 := by
  let φ := extChartAt IA a₀
  let ψ := extChartAt IB b₀
  let χ := extChartAt I (g b₀)
  have hφ : ContMDiffOn 𝓘(ℝ, EA) IA ∞ φ.symm φ.target := contMDiffOn_extChartAt_symm a₀
  have hψ : ContMDiffOn 𝓘(ℝ, EB) IB ∞ ψ.symm ψ.target := contMDiffOn_extChartAt_symm b₀
  have hχ : ContMDiffOn I 𝓘(ℝ, E) ∞ χ χ.source := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have hχo : IsOpen χ.source := isOpen_extChartAt_source (g b₀)
  have hφo : IsOpen φ.target := isOpen_extChartAt_target a₀
  have hψo : IsOpen ψ.target := isOpen_extChartAt_target b₀
  -- the two maps in coordinates
  let l : P × (EA × EB) → N := fun x => w (x.1, φ.symm x.2.1)
  let r : P × (EA × EB) → N := fun x => g (ψ.symm x.2.2)
  have hl : ContMDiffOn 𝓘(ℝ, P × (EA × EB)) I ∞ l {x | x.2.1 ∈ φ.target} :=
    hw.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      (hφ.comp (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn fun x hx => hx))
  have hr : ContMDiffOn 𝓘(ℝ, P × (EA × EB)) I ∞ r {x | x.2.2 ∈ ψ.target} :=
    hg.comp_contMDiffOn (hψ.comp (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn
      fun x hx => hx)
  let U : Set (P × (EA × EB)) :=
    ({x | x.2.1 ∈ φ.target} ∩ l ⁻¹' χ.source) ∩ ({x | x.2.2 ∈ ψ.target} ∩ r ⁻¹' χ.source)
  have hU : IsOpen U :=
    (hl.continuousOn.isOpen_inter_preimage (hφo.preimage (by fun_prop)) hχo).inter
      (hr.continuousOn.isOpen_inter_preimage (hψo.preimage (by fun_prop)) hχo)
  let F : P × (EA × EB) → E := fun x => χ (l x) - χ (r x)
  have hF : ContDiffOn ℝ ∞ F U :=
    (contMDiffOn_iff_contDiffOn.1 (hχ.comp (hl.mono fun x hx => hx.1.1) fun x hx => hx.1.2)).sub
      (contMDiffOn_iff_contDiffOn.1 (hχ.comp (hr.mono fun x hx => hx.2.1) fun x hx => hx.2.2))
  have hdF : ∀ x ∈ U, HasFDerivAt F (fderiv ℝ F x) x := fun x hx =>
    ((hF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hdχ : ∀ y ∈ χ.source, HasMFDerivAt I 𝓘(ℝ, E) χ y (mfderiv I 𝓘(ℝ, E) χ y) := fun y hy =>
    ((hχ.contMDiffAt (hχo.mem_nhds hy)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hsχ : ∀ y ∈ χ.source, Bijective (mfderiv I 𝓘(ℝ, E) χ y) := fun y hy =>
    (isInvertible_mfderiv_extChartAt hy).bijective
  have hx₀ : ((z₀, (φ a₀, ψ b₀)) : P × (EA × EB)) ∈ U := by
    have h1 : φ.symm (φ a₀) = a₀ := φ.left_inv (mem_extChartAt_source a₀)
    have h2 : ψ.symm (ψ b₀) = b₀ := ψ.left_inv (mem_extChartAt_source b₀)
    refine ⟨⟨mem_extChartAt_target a₀, ?_⟩, mem_extChartAt_target b₀, ?_⟩
    · show w (z₀, φ.symm (φ a₀)) ∈ χ.source
      rw [h1, h₀]
      exact mem_extChartAt_source (g b₀)
    · show g (ψ.symm (ψ b₀)) ∈ χ.source
      rw [h2]
      exact mem_extChartAt_source (g b₀)
  have hA : Surjective (fderiv ℝ F (z₀, (φ a₀, ψ b₀))) := by
    intro e
    have h1 : φ.symm (φ a₀) = a₀ := φ.left_inv (mem_extChartAt_source a₀)
    have hz : ContMDiff 𝓘(ℝ, P) I ∞ fun z => w (z, a₀) :=
      hw.comp (contMDiff_id.prodMk contMDiff_const)
    have hm : w (z₀, a₀) ∈ χ.source := h₀ ▸ mem_extChartAt_source (g b₀)
    have k1 := (hdF _ hx₀).comp z₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) z₀ (φ a₀, ψ b₀))
    have k2 := ((hdχ _ hm).comp z₀
      (hz.mdifferentiableAt (x := z₀) (by simp)).hasMFDerivAt).hasFDerivAt.sub_const
        (χ (g (ψ.symm (ψ b₀))))
    have k3 := k1.unique (k2.congr_of_eventuallyEq (Eventually.of_forall fun z => by
      show χ (w (z, φ.symm (φ a₀))) - _ = χ (w (z, a₀)) - _
      rw [h1]))
    obtain ⟨y, rfl⟩ := (hsχ _ hm).2 e
    obtain ⟨v, rfl⟩ := hs y
    exact ⟨(v, 0), DFunLike.congr_fun k3 v⟩
  have hB : ∀ x ∈ U, F x = 0 →
      Surjective ((fderiv ℝ F x).comp (ContinuousLinearMap.inr ℝ P (EA × EB))) →
      Surjective (sumDeriv IA IB I (fun a => w (x.1, a)) g (φ.symm x.2.1) (ψ.symm x.2.2)) := by
    rintro ⟨z, p, q⟩ hx h0 hs' y
    have hlr : w (z, φ.symm p) = g (ψ.symm q) := χ.injOn hx.1.2 hx.2.2 (sub_eq_zero.1 h0)
    have hz : ContMDiff IA I ∞ fun a => w (z, a) := hw.comp (contMDiff_const.prodMk contMDiff_id)
    let Dφ : EA →L[ℝ] EA := mfderiv 𝓘(ℝ, EA) IA φ.symm p
    let Dψ : EB →L[ℝ] EB := mfderiv 𝓘(ℝ, EB) IB ψ.symm q
    let Dw : EA →L[ℝ] E := mfderiv IA I (fun a => w (z, a)) (φ.symm p)
    let Dg : EB →L[ℝ] E := mfderiv IB I g (ψ.symm q)
    let G : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) χ (w (z, φ.symm p))
    have k1 : HasFDerivAt (fun p => χ (w (z, φ.symm p))) (G.comp (Dw.comp Dφ)) p :=
      ((hdχ _ hx.1.2).comp p ((hz.mdifferentiableAt (x := φ.symm p) (by simp)).hasMFDerivAt.comp p
        ((hφ.contMDiffAt (hφo.mem_nhds hx.1.1)).mdifferentiableAt
          (by simp)).hasMFDerivAt)).hasFDerivAt
    have k2 : HasFDerivAt (fun q => χ (g (ψ.symm q))) (G.comp (Dg.comp Dψ)) q := by
      have h := ((hdχ _ hx.2.2).comp q
        ((hg.mdifferentiableAt (x := ψ.symm q) (by simp)).hasMFDerivAt.comp q
          ((hψ.contMDiffAt (hψo.mem_nhds hx.2.1)).mdifferentiableAt
            (by simp)).hasMFDerivAt)).hasFDerivAt
      have hG : G = (mfderiv I 𝓘(ℝ, E) χ (g (ψ.symm q)) : E →L[ℝ] E) := by
        simp only [G]
        rw [hlr]
      rw [hG]
      exact h
    have k3 := (HasFDerivAt.comp (f := Prod.fst) (p, q) k1 hasFDerivAt_fst).sub
      (HasFDerivAt.comp (f := Prod.snd) (p, q) k2 hasFDerivAt_snd)
    have k4 := ((hdF _ hx).comp (p, q) (hasFDerivAt_prodMk_right (𝕜 := ℝ) z (p, q))).unique k3
    obtain ⟨⟨u, v⟩, huv⟩ := hs' (G y)
    have k5 : G (Dw (Dφ u)) - G (Dg (Dψ v)) = G y := (DFunLike.congr_fun k4 (u, v)).symm.trans huv
    refine ⟨(Dφ u, -Dψ v), (hsχ _ hx.1.2).1 ?_⟩
    show G (Dw (Dφ u) + Dg (-Dψ v)) = G y
    rw [map_neg, ← sub_eq_add_neg, map_sub, k5]
  obtain ⟨O, hO, hxO, hOU, hμ⟩ :=
    FloerAnalysis.exists_nhds_null_singular_parameters μ hU hF hx₀ hA
  refine ⟨{x | x.2.1 ∈ φ.source ∧ x.2.2 ∈ ψ.source ∧ (x.1, (φ x.2.1, ψ x.2.2)) ∈ O}, ?_, ?_⟩
  · have h1 : ContinuousAt (fun x : P × A × B => (x.1, (φ x.2.1, ψ x.2.2))) (z₀, a₀, b₀) :=
      continuousAt_fst.prodMk (((continuousAt_extChartAt a₀).comp_of_eq
        (f := fun x : P × A × B => x.2.1) (by fun_prop) rfl).prodMk
          ((continuousAt_extChartAt b₀).comp_of_eq (f := fun x : P × A × B => x.2.2)
            (by fun_prop) rfl))
    have h2 : ContinuousAt (fun x : P × A × B => x.2.1) (z₀, a₀, b₀) := by fun_prop
    have h3 : ContinuousAt (fun x : P × A × B => x.2.2) (z₀, a₀, b₀) := by fun_prop
    exact inter_mem (h2.preimage_mem_nhds (extChartAt_source_mem_nhds a₀))
      (inter_mem (h3.preimage_mem_nhds (extChartAt_source_mem_nhds b₀))
        (h1.preimage_mem_nhds (hO.mem_nhds hxO)))
  · refine measure_mono_null ?_ hμ
    rintro z ⟨a, b, ⟨ha, hb, hab⟩, he, hns⟩
    have h1 : φ.symm (φ a) = a := φ.left_inv ha
    have h2 : ψ.symm (ψ b) = b := ψ.left_inv hb
    have h0 : F (z, (φ a, ψ b)) = 0 := by
      show χ (w (z, φ.symm (φ a))) - χ (g (ψ.symm (ψ b))) = 0
      rw [h1, h2, he, sub_self]
    refine ⟨(z, (φ a, ψ b)), ⟨hab, h0, fun hs' => hns ?_⟩, rfl⟩
    have := hB _ (hOU hab) h0 hs'
    simpa only [h1, h2] using this

/-- For almost all small parameters a motion makes `f` transverse to `g`, if it moves their common
points in every direction. -/
theorem exists_null_transverse [T2Space N] [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [μ.IsAddHaarMeasure] {Θ : P → N ≃ₘ⟮I, I⟯ N} (hΘ : IsMotion Θ) {f : A → N} {g : B → N}
    (hf : ContMDiff IA I ∞ f) (hg : ContMDiff IB I ∞ g) (hfp : IsProperMap f) (hgp : IsProperMap g)
    (hc : IsCompact {p : A × B | f p.1 = g p.2}) (hm : ∀ a b, f a = g b → MovesAt Θ (f a)) :
    ∃ Z : Set P, μ Z = 0 ∧ ∀ᶠ z in 𝓝 0, z ∉ Z → Transverse IA IB I (Θ z ∘ f) g := by
  have hw : ContMDiff (𝓘(ℝ, P).prod IA) I ∞ fun p : P × A => Θ p.1 (f p.2) :=
    hΘ.contMDiff.comp (contMDiff_fst.prodMk (hf.comp contMDiff_snd))
  -- near the common points
  obtain ⟨Z, hZ, D, hD, V, hV, hMV, hDV⟩ : ∃ Z : Set P, μ Z = 0 ∧ ∃ D ∈ 𝓝 (0 : P),
      ∃ V : Set (A × B), IsOpen V ∧ {p : A × B | f p.1 = g p.2} ⊆ V ∧
        ∀ z ∈ D, ∀ p ∈ V, Θ z (f p.1) = g p.2 →
          ¬Surjective (sumDeriv IA IB I (Θ z ∘ f) g p.1 p.2) → z ∈ Z := by
    refine hc.induction_on (p := fun s => ∃ Z : Set P, μ Z = 0 ∧ ∃ D ∈ 𝓝 (0 : P),
      ∃ V : Set (A × B), IsOpen V ∧ s ⊆ V ∧ ∀ z ∈ D, ∀ p ∈ V, Θ z (f p.1) = g p.2 →
          ¬Surjective (sumDeriv IA IB I (Θ z ∘ f) g p.1 p.2) → z ∈ Z) ?_ ?_ ?_ ?_
    · exact ⟨∅, measure_empty, univ, univ_mem, ∅, isOpen_empty, subset_rfl,
        fun _ _ _ hp => hp.elim⟩
    · rintro s t hst ⟨Z, hZ, D, hD, V, hV, hs, h⟩
      exact ⟨Z, hZ, D, hD, V, hV, hst.trans hs, h⟩
    · rintro s t ⟨Z, hZ, D, hD, V, hV, hs, h⟩ ⟨Z', hZ', D', hD', V', hV', hs', h'⟩
      refine ⟨Z ∪ Z', measure_union_null hZ hZ', D ∩ D', inter_mem hD hD', V ∪ V', hV.union hV',
        union_subset_union hs hs', fun z hz p hp he hn => ?_⟩
      exact hp.elim (fun hp => Or.inl (h z hz.1 p hp he hn)) fun hp => Or.inr (h' z hz.2 p hp he hn)
    · rintro ⟨a, b⟩ hab
      obtain ⟨O, hO, hOμ⟩ := exists_nhds_null_not_transverse (IA := IA) (IB := IB) μ hw hg
        (z₀ := 0) (a₀ := a) (b₀ := b) ((hΘ.zero _).trans hab) (hm a b hab).self_of_nhds
      obtain ⟨D, hD, V, hV, hDV⟩ := mem_nhds_prod_iff.1 hO
      refine ⟨interior V, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hV), _, hOμ, D, hD,
        interior V, isOpen_interior, subset_rfl, fun z hz p hp he hn => ⟨p.1, p.2,
          hDV ⟨hz, interior_subset hp⟩, he, hn⟩⟩
  -- away from them
  obtain ⟨S, hS, hfix⟩ := hΘ.support
  have hL : IsCompact ((f ⁻¹' S) ×ˢ (g ⁻¹' S) \ V) :=
    ((hfp.isCompact_preimage hS).prod (hgp.isCompact_preimage hS)).diff hV
  have hne : ∀ᶠ z in 𝓝 (0 : P), ∀ p ∈ (f ⁻¹' S) ×ˢ (g ⁻¹' S) \ V, Θ z (f p.1) ≠ g p.2 := by
    refine hL.eventually_forall_of_forall_eventually fun p hp => ?_
    have hcw : Continuous fun x : P × (A × B) => Θ x.1 (f x.2.1) :=
      hw.continuous.comp (by fun_prop : Continuous fun x : P × (A × B) => (x.1, x.2.1))
    refine (isOpen_ne_fun hcw (hg.continuous.comp (by fun_prop))).mem_nhds ?_
    show Θ 0 (f p.1) ≠ g p.2
    rw [hΘ.zero]
    exact fun h => hp.2 (hMV h)
  refine ⟨Z, hZ, ?_⟩
  filter_upwards [hD, hne] with z hz hne hzZ a b hab
  by_contra hn
  refine hzZ (hDV z hz (a, b) (by_contra fun hV => ?_) hab hn)
  by_cases ha : f a ∈ S
  · refine hne (a, b) ⟨⟨ha, by_contra fun hb => ?_⟩, hV⟩ hab
    have h1 : Θ z (f a) = Θ z (g b) := hab.trans (hfix z _ hb).symm
    exact hb (show g b ∈ S from (Θ z).injective h1 ▸ ha)
  · exact hV (hMV ((hfix z _ ha).symm.trans hab))

end Local

/-- **General position with respect to several maps**: if a proper map meets each of finitely many
proper maps, of manifolds of any dimensions, in a compact set, one compactly supported isotopy makes
it transverse to all of them. -/
theorem exists_isotopy_forall_transverse [I.Boundaryless] [T2Space N] {κ : Type*} [Finite κ]
    {F : κ → Type*} [∀ k, NormedAddCommGroup (F k)] [∀ k, NormedSpace ℝ (F k)]
    [∀ k, FiniteDimensional ℝ (F k)] {HF : κ → Type*} [∀ k, TopologicalSpace (HF k)]
    {J : ∀ k, ModelWithCorners ℝ (F k) (HF k)} [∀ k, (J k).Boundaryless] {B : κ → Type*}
    [∀ k, TopologicalSpace (B k)] [∀ k, ChartedSpace (HF k) (B k)] [∀ k, IsManifold (J k) ∞ (B k)]
    {f : A → N} {g : ∀ k, B k → N} (hf : ContMDiff IA I ∞ f) (hg : ∀ k, ContMDiff (J k) I ∞ (g k))
    (hfp : IsProperMap f) (hgp : ∀ k, IsProperMap (g k))
    (hc : ∀ k, IsCompact {p : A × B k | f p.1 = g k p.2}) :
    ∃ ψ : ℝ → N ≃ₘ⟮I, I⟯ N, IsCompactlySupportedIsotopy I ψ ∧
      ∀ k, Transverse IA (J k) I (ψ 1 ∘ f) (g k) := by
  have hK : IsCompact (⋃ k, (fun p : A × B k => f p.1) '' {p : A × B k | f p.1 = g k p.2}) :=
    isCompact_iUnion fun k => (hc k).image (hf.continuous.comp continuous_fst)
  obtain ⟨P, _, _, _, Θ, hΘ, hm⟩ := exists_isMotion (I := I) hK fun x _ =>
    BoundarylessManifold.isInteriorPoint
  let _ : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  choose Z hZ hZt using fun k => exists_null_transverse (IA := IA) (IB := J k)
    (Measure.addHaar (G := P)) hΘ hf (hg k) hfp (hgp k) (hc k) fun a b hab =>
      hm _ (mem_iUnion.2 ⟨k, (a, b), hab, rfl⟩)
  have hev : ∀ᶠ z in 𝓝 (0 : P), ∀ k, z ∉ Z k → Transverse IA (J k) I (Θ z ∘ f) (g k) :=
    eventually_all.2 hZt
  obtain ⟨z, hz, hzZ⟩ : ∃ z ∈ {z : P | ∀ k, z ∉ Z k → Transverse IA (J k) I (Θ z ∘ f) (g k)},
      z ∉ ⋃ k, Z k := by
    by_contra hall
    push Not at hall
    exact (Measure.measure_pos_of_mem_nhds Measure.addHaar hev).ne'
      (measure_mono_null hall (measure_iUnion_null hZ))
  obtain ⟨S, hS, hfix⟩ := hΘ.support
  refine ⟨fun t => Θ (t • z), ⟨?_, ?_, S, hS, fun t => hfix _⟩, fun k => ?_⟩
  · exact hΘ.contMDiff.comp (((contMDiff_fst).smul contMDiff_const).prodMk contMDiff_snd)
  · ext x
    simp [hΘ.zero]
  · simpa only [one_smul] using hz k fun h => hzZ (mem_iUnion.2 ⟨k, h⟩)

end ComparisonTheorems.Walker

end
