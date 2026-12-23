import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Band
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PuncturedDichotomy

/-!
# A smooth curve bounding a disc is a round circle in plane coordinates

On a closed oriented surface a smooth simple closed curve that is the edge of a topological disc is
the unit circle in coordinates defined on the whole plane, in which the disc is the closed unit
disc: a band along the curve shows the disc as a region, and regions are discs.

## Main results

* `Canon.SimpleClosedCurve.exists_planeChart_of_isDiscMap`
-/

noncomputable section

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff

namespace Canon

variable {S : ClosedOrientedManifold 2}

/-- Coordinates along the core of a band at the parameter `t`, with heights less than one. -/
def coreCoord (t : ℝ) (z : ℂ) : ℝ × ℝ := (t + Real.arctan z.re / 8, Real.arctan z.im / 2)

lemma contDiff_coreCoord (t : ℝ) : ContDiff ℝ ∞ (coreCoord t) :=
  (contDiff_const.add ((Real.contDiff_arctan.comp Complex.reCLM.contDiff).div_const 8)).prodMk
    ((Real.contDiff_arctan.comp Complex.imCLM.contDiff).div_const 2)

lemma injective_fderiv_coreCoord (t : ℝ) (z : ℂ) : Injective (fderiv ℝ (coreCoord t) z) := by
  have h1 := (((Real.hasDerivAt_arctan z.re).div_const 8).hasFDerivAt.comp z
    (Complex.reCLM.hasFDerivAt (x := z))).const_add t
  have h2 := ((Real.hasDerivAt_arctan z.im).div_const 2).hasFDerivAt.comp z
    (Complex.imCLM.hasFDerivAt (x := z))
  rw [show fderiv ℝ (coreCoord t) z = _ from (h1.prodMk h2).fderiv]
  intro a b hab
  obtain ⟨ha, hb⟩ := Prod.ext_iff.1 hab
  have hre : (1 + z.re ^ 2) ≠ 0 := by positivity
  have him : (1 + z.im ^ 2) ≠ 0 := by positivity
  exact Complex.ext (by simpa [hre] using ha) (by simpa [him] using hb)

lemma abs_coreCoord_snd_lt (t : ℝ) (z : ℂ) : |(coreCoord t z).2| < 1 := by
  have := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan z.im, Real.arctan_lt_pi_div_two z.im⟩
  simp only [coreCoord, abs_div, abs_two]
  linarith [Real.pi_le_four]

/-- An injective differential from the plane to the tangent plane of a surface is bijective. -/
lemma bijective_mfderiv_of_injective {g : ℂ → S.carrier} {z : ℂ}
    (h : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g z)) : Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g z) := by
  let L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g z
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
    (Complex.finrank_real_complex.trans finrank_euclideanSpace_fin.symm)).1 h⟩

/-- An embedded curve with a band has plane coordinates along it in the band. -/
lemma IsAnnularBand.exists_coreChart {e : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e) (t : ℝ) :
    IsOpenEmbedding (e ∘ coreCoord t) ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (e ∘ coreCoord t) ∧
      ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (e ∘ coreCoord t) z) := by
  have hs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (e ∘ coreCoord t) :=
    he.contMDiff.comp (contDiff_coreCoord t).contMDiff
  have hd : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (e ∘ coreCoord t) z) := fun z => by
    rw [mfderiv_comp z (he.contMDiff.mdifferentiableAt (by simp))
      ((contDiff_coreCoord t).contMDiff.mdifferentiableAt (n := ∞) (by simp)), mfderiv_eq_fderiv]
    exact (he.bijective_mfderiv _).1.comp (injective_fderiv_coreCoord t z)
  refine ⟨.of_continuous_injective_isOpenMap hs.continuous (fun a b h => ?_)
    (isLocalDiffeomorph_of_bijective_mfderiv hs fun z =>
      bijective_mfderiv_of_injective (hd z)).isOpenMap, hs, hd⟩
  obtain ⟨h2, m, h1⟩ := he.injective_mod _ _ h
  have hm : (m : ℝ) = 0 := by
    simp only [coreCoord] at h1
    have ha := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan a.re, Real.arctan_lt_pi_div_two a.re⟩
    have hb := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan b.re, Real.arctan_lt_pi_div_two b.re⟩
    rw [abs_lt] at ha hb
    have h₁ : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [Real.pi_le_four]
    have h₂ : (((-1 : ℤ)) : ℝ) < m := by push_cast; linarith [Real.pi_le_four]
    rw [Int.cast_lt] at h₁ h₂
    exact_mod_cast (by omega : m = 0)
  simp only [coreCoord, hm, add_zero, add_right_inj, div_left_inj' (by norm_num : (8 : ℝ) ≠ 0),
    Real.arctan_inj] at h1
  simp only [coreCoord, div_left_inj' (two_ne_zero : (2 : ℝ) ≠ 0), Real.arctan_inj] at h2
  exact Complex.ext h1.symm h2

/-- A disc with the core of a band as edge lies on one of the sides of the band. -/
lemma IsDiscMap.exists_band_upper {f : ℂ → S.carrier} (hf : IsDiscMap f)
    {e : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e)
    (hcore : e '' {x | x.2 = 0} = f '' sphere 0 1) :
    ∃ e' : ℝ × ℝ → S.carrier, IsAnnularBand (𝓡 2) e' ∧ (∀ t, e' (t, 0) = e (t, 0)) ∧
      e' '' {x | 0 < x.2} ⊆ f '' ball 0 1 ∧
      Disjoint (e' '' {x | x.2 < 0}) (f '' closedBall 0 1) := by
  have hX := hasPlaneCharts_of_manifoldInterior_eq_univ (X := S.carrier)
    manifoldInterior_eq_univ_of_chartedSpace
  have hA := hf.isOpen_image_ball hX
  have hR := hf.isCompact_image.isClosed
  have hAR : f '' ball 0 1 ⊆ f '' closedBall 0 1 := image_mono ball_subset_closedBall
  have hoff : ∀ x : ℝ × ℝ, x.2 ≠ 0 → e x ∉ f '' sphere 0 1 := fun x hx h => by
    obtain ⟨y, (hy : y.2 = 0), hyx⟩ := hcore.ge h
    exact hx ((he.injective_mod _ _ hyx).1.symm.trans hy)
  have hhalf : ∀ s : Set ℝ, IsPreconnected s → 0 ∉ s →
      e '' {x | x.2 ∈ s} ⊆ f '' ball 0 1 ∨
        Disjoint (e '' {x | x.2 ∈ s}) (f '' closedBall 0 1) := fun s hs h0 => by
    have hpre : IsPreconnected {x : ℝ × ℝ | x.2 ∈ s} := by
      rw [show {x : ℝ × ℝ | x.2 ∈ s} = univ ×ˢ s by ext; simp]
      exact isPreconnected_univ.prod hs
    refine ((hpre.image _ he.contMDiff.continuous.continuousOn).subset_or_subset hA hR.isOpen_compl
      (disjoint_compl_right.mono_left hAR) ?_).imp_right subset_compl_iff_disjoint_right.1
    rintro _ ⟨x, hx, rfl⟩
    refine (em (e x ∈ f '' closedBall 0 1)).imp_left fun h => ?_
    rw [← ball_union_sphere, image_union] at h
    exact h.resolve_right (hoff x fun h' => h0 (h' ▸ hx))
  have hzero : e (0, 0) ∈ f '' sphere 0 1 := hcore ▸ ⟨(0, 0), rfl, rfl⟩
  have hnhds : range e ∈ 𝓝 (e (0, 0)) :=
    (isLocalDiffeomorph_of_bijective_mfderiv he.contMDiff he.bijective_mfderiv).isOpen_range.mem_nhds
      (mem_range_self _)
  have hpos := hhalf (Ioi 0) isPreconnected_Ioi (by simp)
  have hneg := hhalf (Iio 0) isPreconnected_Iio (by simp)
  simp only [mem_Ioi, mem_Iio] at hpos hneg
  rcases hpos with hp | hp <;> rcases hneg with hn | hn
  · obtain ⟨z, hz, hze⟩ := hzero
    refine absurd (mem_interior_iff_mem_nhds.2 (mem_of_superset (hze ▸ hnhds) ?_))
      (hf.notMem_interior hX (mem_sphere_zero_iff_norm.1 hz))
    rintro _ ⟨x, rfl⟩
    rcases lt_trichotomy x.2 0 with h | h | h
    exacts [hAR (hn ⟨x, h, rfl⟩), image_mono sphere_subset_closedBall (hcore ▸ ⟨x, h, rfl⟩),
      hAR (hp ⟨x, h, rfl⟩)]
  · exact ⟨e, he, fun _ => rfl, hp, hn⟩
  · refine ⟨fun x => e (x.1, -x.2), he.comp_height contDiff_neg neg_injective (fun s => by simp),
      fun t => by simp, ?_, hp.mono_left ?_⟩
    · rintro _ ⟨x, (hx : 0 < x.2), rfl⟩
      exact hn ⟨_, show -x.2 < 0 by linarith, rfl⟩
    · rintro _ ⟨x, (hx : x.2 < 0), rfl⟩
      exact ⟨_, show 0 < -x.2 by linarith, rfl⟩
  · obtain ⟨z, hz, hze⟩ := hzero
    obtain ⟨_, ⟨x, rfl⟩, hxA⟩ := mem_closure_iff_nhds.1
      (hf.mem_closure_image_ball (mem_sphere_zero_iff_norm.1 hz).le) _ (hze ▸ hnhds)
    rcases lt_trichotomy x.2 0 with h | h | h
    · exact absurd (hAR hxA) (disjoint_left.1 hn ⟨x, h, rfl⟩)
    · obtain ⟨a, ha, hax⟩ := hcore.le (⟨x, h, rfl⟩ : e x ∈ e '' {x | x.2 = 0})
      obtain ⟨b, hb, hbx⟩ := hxA
      obtain rfl := hf.injOn (sphere_subset_closedBall ha) (ball_subset_closedBall hb)
        (hax.trans hbx.symm)
      exact absurd (mem_sphere_zero_iff_norm.1 ha) (mem_ball_zero_iff.1 hb).ne
    · exact absurd (hAR hxA) (disjoint_left.1 hp ⟨x, h, rfl⟩)

section Embedded

variable {n : ℕ} {ι : S.carrier → EuclideanSpace ℝ (Fin n)}
  (hι : IsClosedEmbedding ι) (hιs : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ι)
  (himm : ∀ x, Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x))

include hι hιs himm

/-- A patch of the embedded complement of a point is a plane chart of the surface. -/
lemma exists_planeChart_of_patch {q : S.carrier} (φ : SurfacePatch (ι '' {q}ᶜ)) :
    ∃ g : ℂ → S.carrier, IsOpenEmbedding g ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ g ∧
      (∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g z)) ∧ ∀ z, ι (g z) = φ z := by
  choose g hgq hg using φ.mem
  have key : ∀ z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ g z ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g z) := fun z => by
    obtain ⟨e', he', he'q⟩ := Skein.exists_isPlaneChartAt finrank_euclideanSpace_fin (𝓡 2) (g z)
      BoundarylessManifold.isInteriorPoint (isOpen_compl_singleton.mem_nhds (hgq z))
    obtain ⟨P, hP⟩ := exists_patch_compl_point S hι hιs himm he'.isOpenEmbedding he'.contMDiff
      he'.injective_mfderiv fun w => he'q (mem_range_self w)
    have hev : ∀ᶠ y in 𝓝 z, φ y ∈ range P :=
      (tendsto_nhdsWithin_iff.2 ⟨φ.continuous.continuousAt, .of_forall φ.mem⟩).eventually
        (P.range_mem_nhdsWithin ⟨0, by rw [hP, he'.apply_zero, hg]⟩)
    have heq : g =ᶠ[𝓝 z] e' ∘ (P.inv ∘ φ) := hev.mono fun y hy =>
      hι.injective ((hg y).trans ((P.apply_inv hy).symm.trans (hP _)))
    have hc := P.contDiffAt_inv_comp φ.contDiff.contDiffAt hev
    refine ⟨((he'.contMDiff _).comp z hc.contMDiffAt).congr_of_eventuallyEq heq, ?_⟩
    have hd : Injective (fderiv ℝ (P.inv ∘ φ) z) :=
      P.injective_fderiv_inv_comp φ.contDiff.contDiffAt hev (φ.injective_fderiv z)
    rw [heq.mfderiv_eq, mfderiv_comp z (he'.contMDiff.mdifferentiableAt (by simp))
      (hc.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (he'.injective_mfderiv _).comp hd
  have hs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ g := fun z => (key z).1
  exact ⟨g, .of_continuous_injective_isOpenMap hs.continuous
    (fun a b h => φ.injective (by rw [← hg a, ← hg b, h]))
    (isLocalDiffeomorph_of_bijective_mfderiv hs fun z =>
      bijective_mfderiv_of_injective (key z).2).isOpenMap, hs, fun z => (key z).2, hg⟩

end Embedded

/-- **A smooth curve bounding a disc** is the unit circle in plane coordinates in which the disc is
the closed unit disc. -/
theorem SimpleClosedCurve.exists_planeChart_of_isDiscMap [ConnectedSpace S.carrier]
    (γ : SimpleClosedCurve (𝓡 2) S.carrier) {f : ℂ → S.carrier} (hf : IsDiscMap f)
    (hfC : f '' sphere 0 1 = γ.range) :
    ∃ g : ℂ → S.carrier, IsOpenEmbedding g ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ g ∧
      (∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g z)) ∧
      g '' closedBall 0 1 = f '' closedBall 0 1 ∧ g '' sphere 0 1 = γ.range := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨e₀, he₀, hc₀, -⟩ := γ.exists_band S.orientation (Module.finBasis ℝ (ℝ × ℝ)).orientation
  have hcore₀ : e₀ '' {x | x.2 = 0} = f '' sphere 0 1 := by
    rw [hfC]
    ext y
    constructor
    · rintro ⟨⟨t, s⟩, (rfl : s = 0), rfl⟩
      exact hc₀ t ▸ mem_range_self t
    · rintro ⟨t, rfl⟩
      exact ⟨(t, 0), rfl, hc₀ t⟩
  obtain ⟨e, he, hee, hup, hlow⟩ := hf.exists_band_upper he₀ hcore₀
  have hcγ : ∀ t, e (t, 0) = γ t := fun t => (hee t).trans (hc₀ t)
  set R := f '' closedBall 0 1
  have hγR : γ.range ⊆ R := hfC ▸ image_mono sphere_subset_closedBall
  set q := e (0, -2)
  have hqR : q ∉ R := disjoint_left.1 hlow ⟨(0, -2), show (-2 : ℝ) < 0 by norm_num, rfl⟩
  have hRq : R ⊆ {q}ᶜ := fun x hx h => hqR (h ▸ hx)
  obtain ⟨n, ι, hιs, hι, himm⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := S.carrier)
  have hreg : IsRegion (ι '' {q}ᶜ) (ι '' R) (ι '' γ.range) :=
    { isCompact := hf.isCompact_image.image hι.continuous
      subset := image_mono hRq
      isConnected := ⟨⟨_, _, ⟨0, mem_closedBall_self zero_le_one, rfl⟩, rfl⟩,
        hf.isPreconnected_image.image _ hι.continuous.continuousOn⟩
      isConnected_boundary := (isConnected_range γ.contMDiff_toFun.continuous).image _
        hι.continuous.continuousOn
      boundary_subset := image_mono hγR
      exists_lift := fun F => by
        have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
          (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
        have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
          (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
        have : CompactSpace (closedBall (0 : ℂ) 1) :=
          isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
        let d : closedBall (0 : ℂ) 1 → (ι '' R : Set _) := fun z =>
          ⟨ι (f z), mem_image_of_mem ι (mem_image_of_mem f z.2)⟩
        have hd : Continuous d :=
          (hι.continuous.comp hf.continuousOn.domRestrict).subtype_mk _
        have hdb : Bijective d := ⟨fun a b h => Subtype.ext (hf.injOn a.2 b.2
          (hι.injective (congrArg Subtype.val h))), by
            rintro ⟨_, _, ⟨z, hz, rfl⟩, rfl⟩
            exact ⟨⟨z, hz⟩, rfl⟩⟩
        let d' := hd.homeoOfEquivCompactToT2 (f := Equiv.ofBijective d hdb)
        obtain ⟨t₀, ht₀⟩ : ∃ t, Circle.exp t = F (d ⟨0, mem_closedBall_self zero_le_one⟩) :=
          ⟨_, Circle.exp_arg _⟩
        obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
          (F.comp ⟨d, hd⟩) ⟨0, mem_closedBall_self zero_le_one⟩ t₀ ht₀
        refine ⟨L.comp ⟨d'.symm, d'.symm.continuous⟩, fun x => ?_⟩
        exact (congrFun hL (d'.symm x)).trans (congrArg F (d'.apply_symm_apply x))
      mem_nhdsWithin := by
        rintro _ ⟨y, ⟨z, hz, rfl⟩, rfl⟩ hyC
        refine mem_of_superset (nhdsWithin_mono _ (image_subset_range _ _) ?_)
          (image_mono (image_mono ball_subset_closedBall))
        rw [← hι.isInducing.map_nhds_eq]
        refine image_mem_map ((hf.isOpen_image_ball (hasPlaneCharts_of_manifoldInterior_eq_univ
          manifoldInterior_eq_univ_of_chartedSpace)).mem_nhds (mem_image_of_mem f ?_))
        exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h => hyC
          (mem_image_of_mem ι (hfC ▸ mem_image_of_mem f (mem_sphere_zero_iff_norm.2 h))))
      exists_patch := by
        rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
        obtain ⟨hP, hPs, hPi⟩ := he.exists_coreChart t
        have hPq : ∀ z, (e ∘ coreCoord t) z ≠ q := fun z h => by
          have h2 : (coreCoord t z).2 = (-2 : ℝ) := (he.injective_mod _ _ h).1
          have := abs_coreCoord_snd_lt t z
          rw [h2] at this
          norm_num at this
        obtain ⟨φ, hφ⟩ := exists_patch_compl_point S hι hιs himm hP hPs hPi hPq
        refine ⟨φ, by simp [hφ, coreCoord, hcγ], fun z => ?_⟩
        rw [hφ, hι.injective.mem_set_image, hι.injective.mem_set_image]
        have hz : (coreCoord t z).2 = 0 ↔ z.im = 0 := by simp [coreCoord]
        have hC : e (coreCoord t z) ∈ γ.range ↔ z.im = 0 := by
          rw [← hz]
          refine ⟨fun ⟨s, hs⟩ => ?_, fun h => ⟨(coreCoord t z).1, ?_⟩⟩
          · exact (he.injective_mod _ _ ((hcγ s).trans hs)).1.symm
          · exact (hcγ _).symm.trans (congrArg e (Prod.ext rfl h.symm))
        refine ⟨⟨fun h => ?_, fun h => ?_⟩, hC⟩
        · by_contra! hlt
          exact disjoint_left.1 hlow ⟨coreCoord t z, show Real.arctan z.im / 2 < 0 by
            linarith [Real.arctan_lt_zero.2 hlt], rfl⟩ h
        · rcases h.eq_or_lt with h | h
          · exact hγR (hC.2 h.symm)
          · exact image_mono ball_subset_closedBall (hup ⟨coreCoord t z,
              show 0 < Real.arctan z.im / 2 from half_pos (Real.arctan_pos.2 h), rfl⟩) }
  have hopen : ∀ K ⊆ ι '' {q}ᶜ, IsCompact K → K.Nonempty →
      ∃ x ∈ K, K ∉ 𝓝[ι '' {q}ᶜ] x := by
    intro K hK hKc hKne
    by_contra! hopen
    have hcl : IsClopen (ι ⁻¹' K) := ⟨hKc.isClosed.preimage hι.continuous,
      isOpen_iff_mem_nhds.2 fun y hy => by
        obtain ⟨u, hu, huy⟩ := hK hy
        obtain rfl := hι.injective huy
        have ht : Tendsto ι (𝓝 u) (𝓝[ι '' {q}ᶜ] ι u) := tendsto_nhdsWithin_iff.2
          ⟨hι.continuous.continuousAt, eventually_of_mem (isOpen_compl_singleton.mem_nhds hu)
            fun v hv => mem_image_of_mem ι hv⟩
        exact ht (hopen _ hy)⟩
    obtain ⟨x, hx⟩ := hKne
    obtain ⟨u, -, rfl⟩ := hK hx
    obtain ⟨v, hv, hvq⟩ := hK ((hcl.eq_univ ⟨u, hx⟩).ge (mem_univ q))
    exact hv (hι.injective hvq)
  obtain ⟨φ, hφR, hφC⟩ := hreg.isClosedDisc (isSmoothSurface_compl_point S hι hιs himm q) hopen
  obtain ⟨g, hg, hgs, hgi, hgφ⟩ := exists_planeChart_of_patch hι hιs himm φ
  refine ⟨g, hg, hgs, hgi, hι.injective.image_injective ?_, hι.injective.image_injective ?_⟩
  · rw [hφR, ← image_comp]
    exact image_congr fun z _ => hgφ z
  · rw [hφC, ← image_comp]
    exact image_congr fun z _ => hgφ z

end Canon

end
