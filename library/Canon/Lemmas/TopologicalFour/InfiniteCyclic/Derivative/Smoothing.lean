/-
Open annuli of a surface of Euclidean 3-space can be made smooth, and connected complements of
cores survive it.
-/
import Canon.Lemmas.Knot.SpanBordism
import Canon.Lemmas.Surface.FiniteOrderSimple.CollarSmoothing
import Canon.Lemmas.Topology.CylinderPlane
import Canon.Lemmas.TopologicalFour.InfiniteCyclic.Derivative.Twist

/-!
# Smoothing the annuli

An open annulus `e : Circle × ℝ → F` of a compact oriented surface `F ⊆ ℝ³` off its boundary is a
smooth surface with two punctures, so it has a smooth parametrization with the same image, whose
core is freely homotopic to the core of `e` inside the annulus.  If the cores of disjoint such
annuli do not disconnect `F`, neither do the cores of other annuli with the same images.

## Main results

* `TopologicalFour.InfiniteCyclic.Derivative.exists_smooth_annulus`
* `TopologicalFour.InfiniteCyclic.Derivative.isPreconnected_compl_cores`
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace TopologicalFour.InfiniteCyclic.Derivative

/-- The map `(t, s) ↦ (exp (i t), s)` of the plane onto the annulus is smooth, with injective
differential. -/
theorem contMDiff_cover :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (Circle.exp p.1, p.2)) ∧
      ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ))
        (fun p : ℝ × ℝ => (Circle.exp p.1, p.2)) p) := by
  have hπ : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => (Circle.exp p.1, p.2)) :=
    (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff
  refine ⟨hπ, fun p => ?_⟩
  -- followed by the inclusion into `ℂ × ℝ` it is a smooth map with injective differential
  let j : Circle × ℝ → ℂ × ℝ := fun q => ((q.1 : ℂ), q.2)
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hj : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ j :=
    ((show ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) from
      contMDiff_coe_sphere (n := 1) (E := ℂ)).comp contMDiff_fst).prodMk_space contMDiff_snd
  have hd : HasFDerivAt (fun p : ℝ × ℝ => (Complex.exp (p.1 * Complex.I), p.2))
      (((Complex.exp (p.1 * Complex.I) * Complex.I) • Complex.ofRealCLM.comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    refine HasFDerivAt.prodMk ?_ hasFDerivAt_snd
    have h := ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt
      (x := p)).mul_const Complex.I |>.cexp
    simpa [mul_smul] using h
  have he : (fun p : ℝ × ℝ => (Complex.exp (p.1 * Complex.I), p.2)) =
      j ∘ fun p : ℝ × ℝ => (Circle.exp p.1, p.2) := rfl
  have hc : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ × ℝ) (j ∘ fun p : ℝ × ℝ => (Circle.exp p.1, p.2)) p =
      (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) j (Circle.exp p.1, p.2)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (fun p : ℝ × ℝ => (Circle.exp p.1, p.2)) p) :=
    mfderiv_comp p (hj.mdifferentiableAt (by simp)) (hπ.mdifferentiableAt (by simp))
  rw [← he, mfderiv_eq_fderiv, hd.fderiv] at hc
  intro v w hvw
  have h : ((Complex.exp (p.1 * Complex.I) * Complex.I) * (v.1 : ℂ), v.2) =
      ((Complex.exp (p.1 * Complex.I) * Complex.I) * (w.1 : ℂ), w.2) := by
    have h1 := DFunLike.congr_fun hc v
    have h2 := DFunLike.congr_fun hc w
    exact (h1.trans (congrArg (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) j (Circle.exp p.1, p.2))
      hvw)).trans h2.symm
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Prod.ext (Complex.ofReal_inj.1
    (mul_left_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero) h1)) h2

/-- **Smoothing an open annulus.**  An open annulus of a two-sided spanning surface
has a parametrization with the same image which is a smooth immersion into space and whose core is
freely homotopic to the given one. -/
theorem exists_smooth_annulus {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : Knot.IsOrientedSpan L F ν)
    {e : Circle × ℝ → F} (he : IsOpenEmbedding e) :
    ∃ (A : Circle × ℝ → F) (hA : IsOpenEmbedding A), range A = range e ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => (A (Circle.exp p.1, p.2) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ p, Injective (fderiv ℝ
        (fun p : ℝ × ℝ => (A (Circle.exp p.1, p.2) : EuclideanSpace ℝ (Fin 3))) p)) ∧
      (core hA).Homotopic (core he) := by
  obtain ⟨cs, hm, hsd, hinj, hbd⟩ :=
    Knot.exists_chartedSpace_of_isSurfaceAt h.isSurfaceAt h.isSurfaceWithEdgeAt
  let _ := cs
  let b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1)) ℝ
      (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr (by simp))
  let o : Manifold.Orientation (𝓡∂ 2) F :=
    Manifold.Orientation.ofTransverse b (hsd.contMDiff.of_le (by simp)) h.continuousOn.domRestrict
      hinj (h.notMem_range_mfderiv hsd)
  let U : TopologicalSpace.Opens F := ⟨range e, he.isOpen_range⟩
  let hom : Circle × ℝ ≃ₜ U := he.isEmbedding.toHomeomorph
  obtain ⟨Ψ, -⟩ := Surface.exists_diffeomorph_of_isOfType_punctured
    (Surface.circleOrientation.prod Manifold3.realLine) (o.restrictOpens U)
    Surface.isOfType_circle_prod_real (Surface.isOfType_circle_prod_real.of_homeomorph hom)
  let f : Circle × ℝ ≃ₜ Circle × ℝ := Ψ.toHomeomorph.trans hom.symm
  -- the core of `Ψ` read in `e`, and the orientation of the circle that matches
  obtain ⟨ρ, hρ, hρhom⟩ : ∃ ρ : Circle × ℝ ≃ₜ Circle × ℝ,
      (ρ = Homeomorph.refl _ ∨ ρ = (Homeomorph.inv Circle).prodCongr (Homeomorph.refl ℝ)) ∧
      (((ρ.trans f : Circle × ℝ ≃ₜ Circle × ℝ) : C(Circle × ℝ, Circle × ℝ)).comp
          (Surface.FiniteOrderSimple.levelCircle 0)).Homotopic
        (Surface.FiniteOrderSimple.levelCircle 0) := by
    rcases Surface.FiniteOrderSimple.homotopic_levelCircle_or_inv f with hf | hf
    · exact ⟨Homeomorph.refl _, .inl rfl, hf⟩
    · refine ⟨(Homeomorph.inv Circle).prodCongr (Homeomorph.refl ℝ), .inr rfl, ?_⟩
      have := hf.comp (ContinuousMap.Homotopic.refl Circle.invMap)
      convert this using 1
      all_goals
        ext1 z
        simp [Surface.FiniteOrderSimple.levelCircle]
  let A : Circle × ℝ → F := fun p => (Ψ (ρ p) : F)
  have hA : IsOpenEmbedding A :=
    U.2.isOpenEmbedding_subtypeVal.comp
      (Ψ.toHomeomorph.isOpenEmbedding.comp ρ.isOpenEmbedding)
  -- the same map, seen as a smooth immersion
  let Φ : Circle × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => ((Ψ p : F) : EuclideanSpace ℝ (Fin 3))
  have hΦ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Φ :=
    hsd.contMDiff.comp (contMDiff_subtype_val.comp Ψ.contMDiff)
  have hΦi : ∀ q, Injective
      (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ q) := by
    intro q
    have h1 : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) Ψ q :=
      Ψ.contMDiff.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → F) (Ψ q) :=
      contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
    have h3 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) (Ψ q : F) :=
      hsd.contMDiff.mdifferentiableAt (by simp)
    have h21 : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2)
        ((Subtype.val : U → F) ∘ Ψ) q := h2.comp q h1
    have hc1 := mfderiv_comp q h3 h21
    have hc2 := mfderiv_comp q h2 h1
    rw [show Φ = (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) ∘ ((Subtype.val : U → F) ∘ Ψ)
      from rfl, hc1, hc2, Manifold.mfderiv_opens_subtype_val]
    exact (hinj _).comp (Ψ.mfderivToContinuousLinearEquiv (by simp) q).injective
  obtain ⟨hπ, hπi⟩ := contMDiff_cover
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ (Circle.exp p.1, p.2) :=
    contMDiff_iff_contDiff.1 (hΦ.comp hπ)
  have hsmi : ∀ p, Injective (fderiv ℝ (fun p : ℝ × ℝ => Φ (Circle.exp p.1, p.2)) p) := by
    intro p
    have hc := mfderiv_comp p (hΦ.mdifferentiableAt (by simp) (x := (Circle.exp p.1, p.2)))
      (hπ.mdifferentiableAt (by simp) (x := p))
    rw [mfderiv_eq_fderiv] at hc
    rw [show (fun p : ℝ × ℝ => Φ (Circle.exp p.1, p.2)) =
      Φ ∘ fun p : ℝ × ℝ => (Circle.exp p.1, p.2) from rfl, hc]
    exact (hΦi _).comp (hπi p)
  let neg : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine ⟨A, hA, ?_, ?_, ?_, ?_⟩
  · rw [show A = Subtype.val ∘ Ψ ∘ ρ from rfl, range_comp,
      ((EquivLike.surjective Ψ).comp ρ.surjective).range_eq, image_univ, Subtype.range_coe]
    rfl
  · rcases hρ with rfl | rfl
    · exact hsm
    · convert hsm.comp neg.contDiff using 1
      ext1 p
      simp [A, Φ, neg, Circle.exp_neg]
  · rcases hρ with rfl | rfl
    · exact hsmi
    · intro p
      have e1 : (fun p : ℝ × ℝ => (A (Circle.exp p.1, p.2) : EuclideanSpace ℝ (Fin 3))) =
          (fun p : ℝ × ℝ => Φ (Circle.exp p.1, p.2)) ∘ neg := by
        ext1 p
        simp [A, Φ, neg, Circle.exp_neg]
      rw [e1, fderiv_comp p (hsm.differentiable (by simp) _) neg.differentiableAt, neg.fderiv]
      refine (hsmi _).comp fun v w hvw => ?_
      simpa [neg, Prod.ext_iff] using hvw
  · have hcomp : core hA = (⟨e, he.continuous⟩ : C(Circle × ℝ, F)).comp
        (((ρ.trans f : Circle × ℝ ≃ₜ Circle × ℝ) : C(Circle × ℝ, Circle × ℝ)).comp
          (Surface.FiniteOrderSimple.levelCircle 0)) := by
      ext1 z
      show (Ψ (ρ (z, 0)) : F) = e (hom.symm (Ψ (ρ (z, 0))))
      exact (congrArg Subtype.val (hom.apply_symm_apply (Ψ (ρ (z, 0))))).symm
    rw [hcomp]
    exact (ContinuousMap.Homotopic.refl _).comp hρhom

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]

/-- **Other cores with connected complement.**  If the cores of finitely many disjoint open
annuli do not disconnect the connected space, neither do those of any annuli with the same
images. -/
theorem isPreconnected_compl_cores [PreconnectedSpace X] [Finite ι] {e A : ι → Circle × ℝ → X}
    (he : ∀ i, IsOpenEmbedding (e i)) (hA : ∀ i, IsOpenEmbedding (A i))
    (hr : ∀ i, range (A i) = range (e i)) (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (hc : IsPreconnected (⋃ i, range fun z => e i (z, 0))ᶜ) :
    IsPreconnected (⋃ i, range fun z => A i (z, 0))ᶜ := by
  set K' := ⋃ i, range fun z => A i (z, 0)
  set K := ⋃ i, range fun z => e i (z, 0)
  have hK' : IsClosed K' := isClosed_iUnion_of_finite fun i =>
    (isCompact_range ((hA i).continuous.comp (by fun_prop))).isClosed
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hne => ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨a, haK, hau⟩, b, hbK, hbv⟩ :
      (∃ a ∈ K'ᶜ, a ∉ u) ∧ ∃ b ∈ K'ᶜ, b ∉ v := ⟨not_subset.1 hcon.1, not_subset.1 hcon.2⟩
  classical
  -- a side of `u` or `v` is attached to each half of each annulus
  let side : X → Bool := fun x => decide (x ∈ u)
  have hside : ∀ s : Set X, s ⊆ K'ᶜ → IsPreconnected s → ∀ x ∈ s, ∀ y ∈ s, side x = side y := by
    intro s hs hsc x hx y hy
    rcases isPreconnected_iff_subset_of_disjoint.1 hsc u v hu hv (hs.trans huv)
      (subset_eq_empty (inter_subset_inter_left _ hs) hne) with h | h
    · simp [side, h hx, h hy]
    · have : ∀ z ∈ s, z ∉ u := fun z hz hzu =>
        (hne.le ⟨hs hz, hzu, h hz⟩ : z ∈ (∅ : Set X))
      simp [side, this x hx, this y hy]
  have hup : ∀ i (q : Circle × ℝ), q.2 ≠ 0 → A i q ∉ K' := by
    intro i q hq hmem
    obtain ⟨j, z, hz⟩ := mem_iUnion.1 hmem
    have hij : j = i := by
      by_contra hji
      exact Set.disjoint_left.1 (hd hji) (hr j ▸ ⟨(z, 0), hz⟩) (hr i ▸ mem_range_self q)
    subst hij
    exact hq (by rw [← (hA j).injective hz])
  have hhalf : ∀ i (T : Set ℝ), T = Ioi 0 ∨ T = Iio 0 → ∀ q ∈ univ ×ˢ T, ∀ q' ∈ univ ×ˢ T,
      side (A i q) = side (A i q') := by
    intro i T hT q hq q' hq'
    refine hside (A i '' (univ ×ˢ T)) ?_ ?_ _ (mem_image_of_mem _ hq) _ (mem_image_of_mem _ hq')
    · rintro _ ⟨r, hr', rfl⟩
      refine hup i r ?_
      rcases hT with rfl | rfl
      exacts [(hr'.2 : (0 : ℝ) < r.2).ne', (hr'.2 : r.2 < (0 : ℝ)).ne]
    · refine (isPreconnected_univ.prod ?_).image _ (hA i).continuous.continuousOn
      rcases hT with rfl | rfl
      exacts [isPreconnected_Ioi, isPreconnected_Iio]
  -- old halves contain the far ends of the new halves
  let h : ∀ i, Circle × ℝ ≃ₜ Circle × ℝ := fun i =>
    ((hA i).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (hr i))).trans
      (he i).isEmbedding.toHomeomorph.symm
  have hh : ∀ i q, e i (h i q) = A i q := fun i q =>
    congrArg Subtype.val (((he i).isEmbedding.toHomeomorph).apply_symm_apply
      (Homeomorph.setCongr (hr i) ((hA i).isEmbedding.toHomeomorph q)))
  have hends : ∀ i, ∃ (val : Bool → Bool) (N : ℝ), 0 < N ∧ ∀ q : Circle × ℝ, N < |q.2| →
      (h i q).2 ≠ 0 ∧ side (A i q) = val (decide ((h i q).2 < 0)) := by
    intro i
    let Sp := side (A i (1, 1))
    let Sm := side (A i (1, -1))
    have hp : ∀ q : Circle × ℝ, 0 < q.2 → side (A i q) = Sp := fun q hq =>
      hhalf i _ (.inl rfl) q ⟨mem_univ _, hq⟩ _ ⟨mem_univ _, by simp⟩
    have hm : ∀ q : Circle × ℝ, q.2 < 0 → side (A i q) = Sm := fun q hq =>
      hhalf i _ (.inr rfl) q ⟨mem_univ _, hq⟩ _ ⟨mem_univ _, by simp⟩
    have hev : ∀ (p : ℝ → Prop) (l : Filter ℝ), (∀ᶠ t in l, p t) → ∀ (l' : Filter ℝ),
        Tendsto (Prod.snd ∘ h i) (comap Prod.snd l') l →
        ∃ V ∈ l', ∀ q : Circle × ℝ, q.2 ∈ V → p (h i q).2 := by
      intro p l hp' l' ht
      obtain ⟨V, hV, hV'⟩ := mem_comap.1 (ht hp')
      exact ⟨V, hV, fun q hq => hV' hq⟩
    rcases Homeomorph.tendsto_snd_atTop_or_atBot (h i) with ⟨ht, hb⟩ | ⟨ht, hb⟩
    · obtain ⟨V, hV, hV'⟩ := hev _ _ (eventually_gt_atTop 0) _ ht
      obtain ⟨W, hW, hW'⟩ := hev _ _ (eventually_lt_atBot 0) _ hb
      obtain ⟨T, hT⟩ := mem_atTop_sets.1 hV
      obtain ⟨B, hB⟩ := mem_atBot_sets.1 hW
      refine ⟨fun b => if b then Sm else Sp, |T| + |B| + 1, by positivity, fun q hq => ?_⟩
      rcases le_or_gt 0 q.2 with h0 | h0
      · rw [abs_of_nonneg h0] at hq
        have hpos := hV' q (hT _ (by linarith [le_abs_self T, abs_nonneg B]))
        exact ⟨hpos.ne', by simp [hp q (by linarith [abs_nonneg T, abs_nonneg B]),
          not_lt.2 hpos.le]⟩
      · rw [abs_of_neg h0] at hq
        have hneg := hW' q (hB _ (by linarith [neg_abs_le B, abs_nonneg T]))
        exact ⟨hneg.ne, by simp [hm q h0, hneg]⟩
    · obtain ⟨V, hV, hV'⟩ := hev _ _ (eventually_lt_atBot 0) _ ht
      obtain ⟨W, hW, hW'⟩ := hev _ _ (eventually_gt_atTop 0) _ hb
      obtain ⟨T, hT⟩ := mem_atTop_sets.1 hV
      obtain ⟨B, hB⟩ := mem_atBot_sets.1 hW
      refine ⟨fun b => if b then Sp else Sm, |T| + |B| + 1, by positivity, fun q hq => ?_⟩
      rcases le_or_gt 0 q.2 with h0 | h0
      · rw [abs_of_nonneg h0] at hq
        have hneg := hV' q (hT _ (by linarith [le_abs_self T, abs_nonneg B]))
        exact ⟨hneg.ne, by simp [hp q (by linarith [abs_nonneg T, abs_nonneg B]), hneg]⟩
      · rw [abs_of_neg h0] at hq
        have hpos := hW' q (hB _ (by linarith [neg_abs_le B, abs_nonneg T]))
        exact ⟨hpos.ne', by simp [hm q h0, not_lt.2 hpos.le]⟩
  choose val N hNpos hN using hends
  -- the side, on the complement of the old cores
  let label : X → Bool := fun x =>
    if hx : ∃ i, x ∈ range (e i) then
      val hx.choose (decide ((Classical.choose hx.choose_spec).2 < 0)) else side x
  have hlabel : ∀ i q, label (e i q) = val i (decide (q.2 < 0)) := by
    intro i q
    have hx : ∃ j, e i q ∈ range (e j) := ⟨i, q, rfl⟩
    have hi : hx.choose = i := by
      by_contra hji
      exact Set.disjoint_left.1 (hd hji) hx.choose_spec (mem_range_self q)
    have hq := Classical.choose_spec hx.choose_spec
    simp only [label, dif_pos hx]
    have key : ∀ j (r : Circle × ℝ), j = i → e j r = e i q →
        val j (decide (r.2 < 0)) = val i (decide (q.2 < 0)) := by
      rintro j r rfl hr'
      rw [(he j).injective hr']
    exact key _ _ hi hq
  have hloc : ∀ x ∈ Kᶜ, ∀ᶠ y in 𝓝 x, label y = label x := by
    intro x hx
    by_cases hxP : ∃ i, x ∈ range (e i)
    · obtain ⟨i, q, rfl⟩ := hxP
      have hq : q.2 ≠ 0 := fun h0 => hx (mem_iUnion.2 ⟨i, q.1, by rw [← h0]⟩)
      have hev : ∀ᶠ r in 𝓝 q, decide (r.2 < 0) = decide (q.2 < 0) := by
        rcases lt_or_gt_of_ne hq with hlt | hgt
        · filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hlt)] with r hr'
          simp [hlt, hr']
        · filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hgt)] with r hr'
          simp [hgt.le.not_gt, hr'.le.not_gt]
      rw [← (he i).map_nhds_eq q, eventually_map]
      filter_upwards [hev] with r hr'
      rw [hlabel, hlabel, hr']
    · -- off the annuli the side and the far ends agree
      have hxK' : x ∈ K'ᶜ := by
        intro hmem
        obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hmem
        exact hxP ⟨i, hr i ▸ mem_range_self _⟩
      have hband : ∀ i, ∀ᶠ y in 𝓝 x, y ∉ A i '' (univ ×ˢ Icc (-N i) (N i)) := fun i =>
        ((isCompact_univ.prod isCompact_Icc).image (hA i).continuous).isClosed.isOpen_compl.mem_nhds
          fun ⟨q, _, hq⟩ => hxP ⟨i, hr i ▸ ⟨q, hq⟩⟩
      have hsd' : ∀ᶠ y in 𝓝 x, side y = side x := by
        rcases huv hxK' with hxu | hxv
        · filter_upwards [hu.mem_nhds hxu] with y hy
          simp [side, hxu, hy]
        · filter_upwards [hv.mem_nhds hxv, hK'.isOpen_compl.mem_nhds hxK'] with y hy hyK
          have h1 : y ∉ u := fun hyu => (hne.le ⟨hyK, hyu, hy⟩ : y ∈ (∅ : Set X))
          have h2 : x ∉ u := fun hxu => (hne.le ⟨hxK', hxu, hxv⟩ : x ∈ (∅ : Set X))
          simp [side, h1, h2]
      filter_upwards [eventually_all.2 hband, hsd'] with y hy hys
      rw [show label x = side x from dif_neg hxP, ← hys]
      by_cases hyP : ∃ i, y ∈ range (e i)
      · obtain ⟨i, q, rfl⟩ := hyP
        rw [hlabel, ← (h i).apply_symm_apply q, hh]
        refine (hN i _ ?_).2.symm
        by_contra hlt
        push Not at hlt
        exact hy i ⟨(h i).symm q, ⟨mem_univ _, abs_le.1 hlt⟩, by
          rw [← hh, (h i).apply_symm_apply]⟩
      · exact dif_neg hyP
  -- so it is constant, and the sides agree everywhere
  have hconst : ∀ x ∈ Kᶜ, ∀ y ∈ Kᶜ, label x = label y := fun x hx y hy =>
    hc.constant (fun z hz => (continuousAt_const.congr (Filter.EventuallyEq.symm (hloc z hz))
      ).continuousWithinAt) hx hy
  have hrep : ∀ x ∈ K'ᶜ, ∃ y ∈ Kᶜ, label y = side x := by
    intro x hx
    by_cases hxP : ∃ i, x ∈ range (e i)
    · obtain ⟨i, hi⟩ := hxP
      rw [← hr i] at hi
      obtain ⟨q, rfl⟩ := hi
      have hq : q.2 ≠ 0 := fun h0 => hx (mem_iUnion.2 ⟨i, q.1, by rw [← h0]⟩)
      have hNpos := hNpos i
      obtain ⟨r, hrN, hrs⟩ : ∃ r : Circle × ℝ, N i < |r.2| ∧ side (A i q) = side (A i r) := by
        rcases lt_or_gt_of_ne hq with hs | hs
        · exact ⟨(1, -(N i + 1)), by rw [abs_neg, abs_of_pos (by linarith)]; linarith,
            hhalf i _ (.inr rfl) q ⟨mem_univ _, hs⟩ _ ⟨mem_univ _, show -(N i + 1) < (0 : ℝ) by linarith⟩⟩
        · exact ⟨(1, N i + 1), by rw [abs_of_pos (by linarith)]; linarith,
            hhalf i _ (.inl rfl) q ⟨mem_univ _, hs⟩ _ ⟨mem_univ _, show (0 : ℝ) < N i + 1 by linarith⟩⟩
      refine ⟨A i r, fun hmem => ?_, ?_⟩
      · obtain ⟨j, z, hz⟩ := mem_iUnion.1 hmem
        have hij : j = i := by
          by_contra hji
          exact Set.disjoint_left.1 (hd hji) ⟨(z, 0), hz⟩ (hr i ▸ mem_range_self r)
        subst hij
        exact (hN j r hrN).1 (by rw [← (he j).injective (hz.trans (hh j r).symm)])
      · rw [hrs, (hN i r hrN).2, ← hh, hlabel]
    · refine ⟨x, fun hmem => ?_, dif_neg hxP⟩
      obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hmem
      exact hxP ⟨j, mem_range_self _⟩
  obtain ⟨a', ha', hae⟩ := hrep a haK
  obtain ⟨b', hb', hbe⟩ := hrep b hbK
  have hb_u : b ∈ u := (huv hbK).resolve_right hbv
  have := hconst a' ha' b' hb'
  rw [hae, hbe] at this
  simp [side, hau, hb_u] at this

end TopologicalFour.InfiniteCyclic.Derivative
