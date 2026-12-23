/-
A disc to which maps converge that miss points near a basepoint has multiplicity zero there.
-/
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceRegularity
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.PullbackBubbles
import Canon.Lemmas.FloerAnalysis.Stab.DiscAvoidance
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.PersistentPoints

/-!
# Multiplicities of limits

A disc of a path of the data of a diagram with positive multiplicity at a basepoint meets the
divisors of all points near it.  So maps that converge to the disc off finitely many points
eventually meet the divisors of all points of a small open set.  No equation is asked of the maps.

## Main results

* `RefinedNotions.SignedNaturality.isClassMultiplicity_zero_of_missed`: if the maps miss a point in
  every open set near the basepoint, the multiplicity is zero.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis SymmetricProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} {A : AnalyticData D}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **Missed points.**  If maps of the strip that converge to a disc off finitely many points miss a
point in every open set near a basepoint, the class of the disc has multiplicity zero there. -/
theorem isClassMultiplicity_zero_of_missed (hJ₀ : A.IsPath J₀) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ) {Y : Type*} [UniformSpace Y]
    {e : SymmetricProductSpace D.Surface D.d → Y} (he : Topology.IsInducing e)
    {B : Set (ℝ × ℝ)} (hB : B.Finite) {f : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hf : ∀ n, ContinuousOn (f n) (Ioo (0 : ℝ) 1 ×ˢ univ))
    (hlim : TendstoLocallyUniformlyOn (fun n z => e (f n z)) (fun z => e (stripForm v z)) atTop
      (Icc (0 : ℝ) 1 ×ˢ univ \ B)) (i : Fin D.k) {G : Set D.Surface} (hG : IsOpen G)
    (hwG : D.w i ∈ G) (hmiss : ∀ O ⊆ G, IsOpen O → O.Nonempty → ∃ᶠ n in atTop, ∃ q ∈ O,
      ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), q ∉ points (f n z)) :
    IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ 0 := by
  obtain ⟨F₀, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set T : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  set Ω : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) with hΩ
  have hΩo : IsOpen Ω := isOpen_Ioo.prod isOpen_univ
  have hΩT : Ω ⊆ T := prod_mono Ioo_subset_Icc_self subset_rfl
  set O : Set D.Surface := (⋃ i, (range ∘ D.lower) i ∪ (range ∘ D.upper) i)ᶜ with hO
  have hOo : IsOpen O := (isClosed_iUnion_of_finite fun i =>
    (D.isClosed_circles i).1.union (D.isClosed_circles i).2).isOpen_compl
  have hwO : D.w i ∈ O := by
    simp only [hO, mem_compl_iff, mem_iUnion, mem_union, not_exists, not_or]
    exact fun j => D.w_notMem_circle i j
  -- a point near the basepoint that is no point of the disc at the excluded points
  obtain ⟨P, -, ⟨q, hq⟩, -, hPsub⟩ := Bubble.exists_isPreconnected_closure_avoid
    ((hOo.connectedComponentIn (x := D.w i)).inter ((isOpen_setOf_divisor_subset hV).inter hG))
    ⟨_, mem_connectedComponentIn hwO, fun t ⟨j, hj⟩ => hBV ⟨t, ⟨j, hj ▸ A.w_mem i⟩, rfl⟩, hwG⟩
    (F := ⋃ z ∈ B, {q | q ∈ points (stripForm v z)})
    (hB.biUnion fun z _ => Multiset.finite_toSet _)
  obtain ⟨⟨hqO, hqV, hqG⟩, hqB⟩ := hPsub (subset_closure hq)
  have hqoff := connectedComponentIn_subset _ _ hqO
  simp only [hO, mem_compl_iff, mem_iUnion, mem_union, not_exists, not_or] at hqoff
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (fun k => (hqoff k).1) (fun k => (hqoff k).2) φ
  obtain ⟨hac, hW, hφ, hhol⟩ := hv
  obtain ⟨hfin, -⟩ := Bubble.finite_and_ncard_preimage_le hV (fun k => (hqoff k).1)
    (fun k => (hqoff k).2) hqV hn hW hφ (.of_mem_moduliSpace hJ₀.2.1 ⟨hac, hW, hφ, hhol⟩)
  by_contra hne
  -- the disc meets the divisor of this point
  obtain ⟨z, hz⟩ : ∃ z, q ∈ points (v z) := by
    by_contra! hno
    have h0 := Stab.hasClassMultiplicity_zero_of_notMem_points hW hno
    rw [hφ] at h0
    exact hne (CLS.hasClassMultiplicity_of_mem_connectedComponentIn
      (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2)
      (connectedComponentIn_subset _ _ hqO) (connectedComponentIn_eq hqO ▸
        mem_connectedComponentIn hwO) h0)
  have hz1 : ‖(z : ℂ)‖ < 1 := by
    refine (mem_closedBall_zero_iff.1 z.2).lt_of_ne fun h => ?_
    rcases le_total 0 (z : ℂ).re with hre | hre
    · exact Stab.notMem_points_of_mem_torus (fun k => (hqoff k).1) (hW.2.2.1 z h hre) hz
    · exact Stab.notMem_points_of_mem_torus (fun k => (hqoff k).2) (hW.2.2.2 z h hre) hz
  set ζ : ℝ × ℝ := ((stripInv z).re, (stripInv z).im)
  have hζ : ζ ∈ Ω := ⟨⟨re_stripInv_pos hz1, re_stripInv_lt_one hz1⟩, mem_univ _⟩
  have hqζ : q ∈ points (stripForm v ζ) := by
    show q ∈ points (diskExtension v (stripMap (_ + _ * Complex.I)))
    rwa [Complex.re_add_im, stripMap_stripInv hz1, StripDisc.diskExtension_apply z.2]
  have hζB : ζ ∉ B := fun h => hqB (mem_biUnion h hqζ)
  set Φ := Complex.equivRealProdCLM with hΦ
  obtain ⟨ρ, hρ, hρsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (hΩo.mem_nhds hζ)
    ((((hfin.subset sdiff_subset).union hB).isClosed.isOpen_compl).mem_nhds
      (x := ζ) (s := (_ \ {ζ} ∪ B)ᶜ) (by simp [hζB])))
  have hsub : ∀ w ∈ closedBall (Φ.symm ζ) ρ, Φ w ∈ closedBall ζ ρ := fun w hw => by
    simpa [hΦ] using Bubble.equivRealProd_mem_closedBall hw
  have hoff : ∀ w ∈ closedBall (Φ.symm ζ) ρ, Φ w ∈ T \ B := fun w hw =>
    ⟨hΩT (hρsub (hsub w hw)).1, fun h => (hρsub (hsub w hw)).2 (Or.inr h)⟩
  have hcont := (StripDisc.continuousOn_stripForm v).mono (sdiff_subset (t := B))
  have hsol := isStripSolution_stripForm (T₀ := torus (range ∘ D.upper))
    (T₁ := torus (range ∘ D.lower)) hac.1 hW hhol
    (isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ₀ hW hhol).1
  have hζζ : (stripForm v ∘ Φ) (Φ.symm ζ) = stripForm v ζ :=
    congrArg (stripForm v) (Φ.apply_symm_apply ζ)
  have key := eventually_exists_mem_points_of_continuousOn (l := atTop ×ˢ 𝓝 q)
    (f := fun a => f a.1 ∘ Φ) (g := stripForm v ∘ Φ) (q := Prod.snd) hV hρ (p := q)
    (z₀ := Φ.symm ζ)
    (by
      obtain ⟨t, ht⟩ := mk_surjective (stripForm v ζ)
      rw [hζζ, ← ht]
      exact hqV t (mem_points_mk.1 (ht ▸ hqζ)))
    (hζζ ▸ hqζ)
    (fun w hw hqw => by
      by_contra hne'
      refine (hρsub (hsub w hw)).2 (Or.inl ⟨⟨(hρsub (hsub w hw)).1, hqw⟩, fun h => hne' ?_⟩)
      rw [← mem_singleton_iff.1 h, Φ.symm_apply_apply])
    (hcont.comp Φ.continuous.continuousOn hoff)
    (fun w hw => by
      have h := Bubble.mdifferentiableAt_comp_equivRealProd hsol (w := w)
        ⟨mem_univ _, (hρsub (hsub w (ball_subset_closedBall hw))).1⟩
      exact ⟨h.1, fun hwV => h.2 (hJ₀.2.1 _ (Ioo_subset_Icc_self
        (hρsub (hsub w (ball_subset_closedBall hw))).1.1) _ hwV)⟩)
    (Eventually.of_forall fun a => (hf a.1).comp Φ.continuous.continuousOn fun w hw =>
      (hρsub (hsub w hw)).1)
    (fun w hw => (Bubble.tendsto_of_tendstoLocallyUniformlyOn he hlim hcont (hoff w hw)).comp
      ((tendsto_fst.comp tendsto_fst).prodMk
        ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (Φ.continuous.continuousWithinAt) (eventually_nhdsWithin_of_forall hoff)).comp
            tendsto_snd)))
    tendsto_snd
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 key
  obtain ⟨O', hO', hO'o, hqO'⟩ := eventually_nhds_iff.1 hpb
  obtain ⟨n, ⟨r, hr, hrn⟩, hn'⟩ := ((hmiss (O' ∩ G) inter_subset_right (hO'o.inter hG)
    ⟨q, hqO', hqG⟩).and_eventually hpa).exists
  obtain ⟨w, hw, hrw⟩ := hab hn' (hO' r hr.1)
  exact hrn (Φ w) (hρsub (hsub w hw)).1 hrw

end RefinedNotions.SignedNaturality
