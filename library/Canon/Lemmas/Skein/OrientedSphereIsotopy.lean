import Canon.Lemmas.Skein.OrientedBandIsotopy
import Canon.Lemmas.Skein.SphereIsotopy

/-!
# Framed oriented links of the 3-sphere and of Euclidean 3-space

The inverse stereographic projection gives a bijection from the isotopy classes of framed oriented
links of `ℝ³` onto those of the 3-sphere.

## Main results

* `Skein.OrientedFramedLink.isotopic_of_signedStereoInv`: framed oriented links of `ℝ³` that are
  isotopic in the 3-sphere are isotopic.
* `Skein.exists_projection_sphere`: every framed oriented link of the 3-sphere is isotopic to the
  image of one of `ℝ³`, by a projection which is the same for all links in a compact set.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace OrientedFramedLink

section Maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [BoundarylessManifold I M]

/-- A framed oriented link is isotopic to its image under the end of a smooth family of maps that
are embeddings of the link and start with the identity. -/
theorem isotopic_comp_of_family {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {G : ℝ → M → M} (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => G p.1 p.2)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (G u) (bandSet b))
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ bandSet b, Injective (mfderiv I I (G u) x))
    (h0 : ∀ x ∈ bandSet b, G 0 x = x) (hb' : IsBandFamily I fun i p => G 1 (b i p)) :
    Isotopic (⟨n, b, hb⟩ : OrientedFramedLink I M) ⟨n, _, hb'⟩ := by
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I fun i p => G u (b i p) := fun u hu =>
    hb.comp_of_injOn (hG.comp (contMDiff_const.prodMk contMDiff_id)) (hinj u hu) (hd u hu)
      fun _ _ => BoundarylessManifold.isInteriorPoint
  exact (isotopic_of_eqOn_strip hb (hfam 0 (left_mem_Icc.2 zero_le_one))
    fun i s t ht => h0 _ ⟨i, s, t, ht, rfl⟩).trans
      (isotopic_of_family _ _ (F := fun u i p => G u (b i p)) (fun i =>
        contMDiff_bands_comp (F := fun _ => b i) hG (contMDiff_bands_const hb i)) hfam rfl rfl)

end Maps

/-- The two images in `ℝ³` of framed oriented links of the 3-sphere that are joined by an isotopy of
bands are isotopic, when the projection is an embedding away from a point that lies on none of
finitely many surfaces. -/
theorem BandIsotopic.exists_surfaces
    {L L' : OrientedFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : L.BandIsotopic L') :
    ∃ (ι : Type) (_ : Countable ι) (G : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin 4)),
      (∀ i, ContDiff ℝ 1 (G i)) ∧
      ∀ p : EuclideanSpace ℝ (Fin 4), ‖p‖ = 1 → (∀ i, p ∉ range (G i)) → ∃ η : ℝ, 0 < η ∧
        ∀ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3),
          ContMDiff (𝓡 3) (𝓡 3) ∞ g → InjOn g (awayFrom p η) →
          (∀ y ∈ awayFrom p η, Injective (mfderiv (𝓡 3) (𝓡 3) g y)) →
          ∃ (hb : IsBandFamily (𝓡 3) fun i q => g (L.2.1 i q))
            (hb' : IsBandFamily (𝓡 3) fun i q => g (L'.2.1 i q)),
            Isotopic (⟨_, _, hb⟩ : OrientedFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
              ⟨_, _, hb'⟩ := by
  obtain ⟨n, b, hb⟩ := L
  obtain ⟨n', b', hb'⟩ := L'
  dsimp only [BandIsotopic] at h
  obtain ⟨F, σ, e, hF, hfam, he, h0, h1⟩ := h
  obtain rfl : F 0 = b := h0
  obtain ⟨G, hG, hp⟩ := exists_surfaces_subset_awayFrom hF hfam
  refine ⟨_, inferInstance, G, hG, fun p hp1 hpG => ?_⟩
  obtain ⟨η, hη, hL, hL', hcore⟩ := hp p hp1 hpG
  refine ⟨η, hη, fun g hg hinj hd => ?_⟩
  have hint : ∀ y ∈ awayFrom p η, (𝓡 3).IsInteriorPoint (g y) :=
    fun _ _ => BoundarylessManifold.isInteriorPoint
  have key {m : ℕ} {c : Fin m → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
      (hc : IsBandFamily (𝓡 3) c) (hcW : bandSet c ⊆ awayFrom p η) :
      IsBandFamily (𝓡 3) fun i q => g (c i q) :=
    hc.comp_of_injOn hg (hinj.mono hcW) (fun x hx => hd x (hcW hx)) fun x hx => hint x (hcW hx)
  have hW : bandSet b' ⊆ awayFrom p η := by
    rintro _ ⟨i, s, t, ht, rfl⟩
    obtain ⟨i, rfl⟩ := σ.surjective i
    have h2 : F 1 i (s, e i * t) = b' (σ i) (s, e i * (e i * t)) := h1 i s (e i * t)
    rw [← mul_assoc, ← abs_mul_abs_self, he, one_mul, one_mul] at h2
    exact h2 ▸ hL' ⟨i, s, e i * t, by rwa [abs_mul, he, one_mul], rfl⟩
  have h3 := key (hfam 1 (right_mem_Icc.2 zero_le_one)) hL'
  exact ⟨key hb hL, key hb' hW, (isotopic_of_isBandGerm_family (Φ := fun u i q => g (F u i q))
    (fun i => hg.comp (hF i)) (fun u hu => (hfam u hu).isBandGerm_comp hg hinj hd hint (hcore u hu))
    (key hb hL) h3).trans (Relation.EqvGen.rel _ _ ⟨fun _ i q => g (F 1 i q), σ, e,
      contMDiff_bands_const h3, fun _ _ => h3, he, rfl, fun i s t => congrArg g (h1 i s t)⟩)⟩

/-- The same holds for isotopic framed oriented links and countably many surfaces. -/
theorem Isotopic.exists_surfaces
    {L L' : OrientedFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : L.Isotopic L') :
    ∃ (ι : Type) (_ : Countable ι) (G : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin 4)),
      (∀ i, ContDiff ℝ 1 (G i)) ∧
      ∀ p : EuclideanSpace ℝ (Fin 4), ‖p‖ = 1 → (∀ i, p ∉ range (G i)) → ∃ η : ℝ, 0 < η ∧
        ∀ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3),
          ContMDiff (𝓡 3) (𝓡 3) ∞ g → InjOn g (awayFrom p η) →
          (∀ y ∈ awayFrom p η, Injective (mfderiv (𝓡 3) (𝓡 3) g y)) →
          ∃ (hb : IsBandFamily (𝓡 3) fun i q => g (L.2.1 i q))
            (hb' : IsBandFamily (𝓡 3) fun i q => g (L'.2.1 i q)),
            Isotopic (⟨_, _, hb⟩ : OrientedFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
              ⟨_, _, hb'⟩ := by
  induction h with
  | rel L L' h => exact BandIsotopic.exists_surfaces h
  | refl L =>
    exact BandIsotopic.exists_surfaces ⟨fun _ => L.2.1, Equiv.refl _, fun _ => 1,
      contMDiff_bands_const L.2.2, fun _ _ => L.2.2, fun _ => abs_one, rfl, fun _ _ _ => by simp⟩
  | symm L L' _ ih =>
    obtain ⟨ι, hι, G, hG, h⟩ := ih
    refine ⟨ι, hι, G, hG, fun p hp hpG => ?_⟩
    obtain ⟨η, hη, h⟩ := h p hp hpG
    refine ⟨η, hη, fun g h1 h2 h3 => ?_⟩
    obtain ⟨hb, hb', h⟩ := h g h1 h2 h3
    exact ⟨hb', hb, h.symm⟩
  | trans L L' L'' _ _ ih ih' =>
    obtain ⟨ι, hι, G, hG, h⟩ := ih
    obtain ⟨ι', hι', G', hG', h'⟩ := ih'
    refine ⟨ι ⊕ ι', inferInstance, Sum.elim G G', Sum.rec hG hG', fun p hp hpG => ?_⟩
    obtain ⟨η, hη, h⟩ := h p hp fun i => hpG (.inl i)
    obtain ⟨η', hη', h'⟩ := h' p hp fun i => hpG (.inr i)
    have hs : awayFrom p η ⊆ awayFrom p (min η η') := awayFrom_mono p (min_le_left _ _)
    have hs' : awayFrom p η' ⊆ awayFrom p (min η η') := awayFrom_mono p (min_le_right _ _)
    refine ⟨min η η', lt_min hη hη', fun g h1 h2 h3 => ?_⟩
    obtain ⟨hb, _, h⟩ := h g h1 (h2.mono hs) fun y hy => h3 y (hs hy)
    obtain ⟨_, hb'', h'⟩ := h' g h1 (h2.mono hs') fun y hy => h3 y (hs' hy)
    exact ⟨hb, hb'', h.trans h'⟩

variable {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {ε : ℝ}

/-- **Isotopy in the 3-sphere gives isotopy in `ℝ³`.** Framed oriented links of `ℝ³` whose images
under the (signed) inverse stereographic projection are isotopic in the 3-sphere are isotopic. -/
theorem isotopic_of_signedStereoInv (hε : ε * ε = 1)
    (hεo : (Manifold.Orientation.euclidean 3).Preserves o (signedStereoInv ε))
    {L L' : OrientedFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hb : IsBandFamily (𝓡 3) fun i q => signedStereoInv ε (L.2.1 i q))
    (hb' : IsBandFamily (𝓡 3) fun i q => signedStereoInv ε (L'.2.1 i q))
    (h : Isotopic (⟨_, _, hb⟩ :
      OrientedFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ⟨_, _, hb'⟩) :
    L.Isotopic L' := by
  obtain ⟨ι, hι, G, hG, hp⟩ := h.exists_surfaces
  have hcomp {n : ℕ} {b : Fin n → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
      (hb : IsBandFamily (𝓡 3) b) : IsCompact (bandSet b) :=
    FramedLink.isCompact_coe ⟨_, _, b, hb, rfl⟩
  obtain ⟨R, η₀, hR0, hRs, hη₀, hpG, hstay⟩ :=
    exists_rotation_of_surfaces ((hcomp hb).union (hcomp hb')) (by
      rintro y (⟨i, s, t, -, rfl⟩ | ⟨i, s, t, -, rfl⟩) <;> exact signedStereoInv_ne_pole ε _) hG
  obtain ⟨η₁, hη₁, hg⟩ := hp _ (by simp) hpG
  have hη : 0 < min η₀ η₁ := lt_min hη₀ hη₁
  have hA : o.Preserves o (Manifold.sphereEquiv (R 1)) :=
    preserves_sphereEquiv_of_det_pos o (R 1) (det_pos_of_path hR0 hRs 1)
  have hsub : awayFrom ((R 1).symm (EuclideanSpace.single 3 1)) η₁ ⊆
      {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * min η₀ η₁} := by
    rw [setOf_apply_three_lt_eq_awayFrom]
    exact awayFrom_mono _ (min_le_right _ _)
  obtain ⟨hc, hc', h⟩ := hg _ (contMDiff_cutoffProjection ε hη (R 1))
    ((injOn_cutoffProjection hε hη (R 1)).mono hsub) fun y hy =>
      injective_mfderiv_of_preservesAt (preservesAt_cutoffProjection hε hεo hη hA (hsub hy))
  have key {K : OrientedFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
      (hK : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ bandSet K.2.1,
        (R u (signedStereoInv ε x : EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * η₀)
      (hc : IsBandFamily (𝓡 3) fun i q =>
        cutoffProjection ε (min η₀ η₁) (R 1) (signedStereoInv ε (K.2.1 i q))) :
      K.Isotopic ⟨_, _, hc⟩ := by
    obtain ⟨h1, h2, h3, h4⟩ := cutoffProjection_family hε hεo hη hR0 hRs fun u hu x hx =>
      (hK u hu x hx).trans_le (by linarith [min_le_left η₀ η₁])
    exact isotopic_comp_of_family K.2.2 h1 h2 h3 h4 hc
  refine ((key (fun u hu x hx => ?_) hc).trans h).trans (key (fun u hu x hx => ?_) hc').symm
  · obtain ⟨i, s, t, ht, rfl⟩ := hx
    exact hstay u hu _ (.inl ⟨i, s, t, ht, rfl⟩)
  · obtain ⟨i, s, t, ht, rfl⟩ := hx
    exact hstay u hu _ (.inr ⟨i, s, t, ht, rfl⟩)

end OrientedFramedLink

variable {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {ε : ℝ}

/-- **The 3-sphere has projections to `ℝ³`.** A compact proper subset of the 3-sphere lies in a set
on which some smooth map to `ℝ³` is an orientation-preserving embedding that takes every framed
oriented link to one whose image under the (signed) inverse stereographic projection is isotopic to
it. -/
theorem exists_projection_sphere (hε : ε * ε = 1)
    (hεo : (Manifold.Orientation.euclidean 3).Preserves o (signedStereoInv ε))
    {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hC : IsCompact C) (hCne : C ≠ univ) :
    ∃ (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3))
      (V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)), ContMDiff (𝓡 3) (𝓡 3) ∞ g ∧ C ⊆ V ∧
      InjOn g V ∧ (∀ y ∈ V, o.PreservesAt (Manifold.Orientation.euclidean 3) g y) ∧
      ∀ {n : ℕ} {b : Fin n → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
        (hb : IsBandFamily (𝓡 3) b), bandSet b ⊆ V →
          ∀ hb' : IsBandFamily (𝓡 3) fun i q => signedStereoInv ε (g (b i q)),
            OrientedLinkClass.mk _ hb' = OrientedLinkClass.mk b hb := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem C).1 hCne
  obtain ⟨R, hR0, hR1, hRs⟩ := exists_rotation_path_pole p
  obtain ⟨η, hη, hCη⟩ := exists_subset_awayFrom hC (p := p) (by simp) fun y hy h =>
    hp (Subtype.ext h ▸ hy)
  have hA : o.Preserves o (Manifold.sphereEquiv (R 1)) :=
    preserves_sphereEquiv_of_det_pos o (R 1) (det_pos_of_path hR0 hRs 1)
  refine ⟨cutoffProjection ε η (R 1), {y | (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * η},
    contMDiff_cutoffProjection ε hη (R 1), ?_, injOn_cutoffProjection hε hη (R 1),
    fun y hy => preservesAt_cutoffProjection hε hεo hη hA hy, fun {n b} hb hbV hb' => ?_⟩
  · rw [setOf_apply_three_lt_eq_awayFrom, ← hR1, LinearIsometryEquiv.symm_apply_apply]
    exact hCη
  · have hR (u : ℝ) : o.Preserves o (Manifold.sphereEquiv (R u)) :=
      preserves_sphereEquiv_of_det_pos o (R u) (det_pos_of_path hR0 hRs u)
    have hc : IsBandFamily (𝓡 3) fun i q => Manifold.sphereEquiv (R 1) (b i q) :=
      hb.comp_of_preserves ((Manifold.contMDiff_sphereEquiv (n := 3) (R 1)).of_le le_top)
        (Manifold.sphereEquiv (R 1)).injective hA
    refine (Quotient.sound ((OrientedFramedLink.isotopic_comp_of_family hb
      (contMDiff_sphereEquiv_family hRs) (fun u _ => (Manifold.sphereEquiv (R u)).injective.injOn)
      (fun u _ x _ => injective_mfderiv_of_preserves (hR u) x) (fun x _ => ?_) hc).trans
        (OrientedFramedLink.isotopic_of_eqOn_strip hc hb' fun i s t ht =>
          signedStereoInv_cutoffProjection hε hη (R 1) (hbV ⟨i, s, t, ht, rfl⟩).le))).symm
    rw [hR0]
    exact Subtype.ext rfl

end Skein
