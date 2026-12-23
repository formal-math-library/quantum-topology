import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Setting
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ThinGluing
import Canon.Other.Proofs.Lemmas.Manifold.TwoComplements

/-!
# Reducing spheres are counted near the new core

A collared sphere that bounds no ball and meets thin solid tori about the new core in the meridian
discs over finitely many points gives a reducing sphere with these marks, both tubes being
squeezed. So a minimal reducing sphere cannot be moved by a diffeomorphism to meet the new core
less often.

## Main results

* `Canon.IsSeifertFramedTube.comp_squeeze`
* `Canon.PropertyR.SurgerySphere.IsMinimal.card_le`
* `Canon.PropertyR.SurgerySphere.IsMinimal.card_le_of_diffeomorph`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

open BorromeanTubes (squeeze squeezeCoord)

/-- Squeezing a tube does not change its Seifert framing: the longitudes are homotopic along the
positive radii. -/
theorem IsSeifertFramedTube.comp_squeeze {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {K : Set M} {τ : Circle × ℂ → M}
    (h : IsSeifertFramedTube o K τ) {δ : ℝ} (hδ : 0 < δ) :
    IsSeifertFramedTube o K (τ ∘ fun q : Circle × ℂ => (q.1, squeeze δ q.2)) := by
  obtain ⟨hτ, hl⟩ := h
  have hG : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      fun q : Circle × ℂ => (q.1, squeeze δ q.2) := fun q =>
    SlamDunk.isLocalDiffeomorphAt_prod (SlamDunk.isLocalDiffeomorphAt_circle_id _)
      (BorromeanTubes.isLocalDiffeomorph_squeeze hδ.ne' _)
  have h' := SlamDunk.isOrientedTube_comp hτ hG
    (fun p q e => Prod.ext (congrArg Prod.fst e :)
      (BorromeanTubes.injective_squeeze hδ.ne' (congrArg Prod.snd e :)))
    (solidTorusCoord_squeezeCoord δ) (BorromeanTubes.hasFDerivAt_squeezeCoord _)
    (by rw [BorromeanTubes.det_diagonal]; exact sq_pos_of_pos hδ)
  have hK : coreCircle (τ ∘ fun q : Circle × ℂ => (q.1, squeeze δ q.2)) = K := by
    simp only [coreCircle, comp_apply, BorromeanTubes.squeeze_zero, hτ.range_core]
  rw [hK] at h'
  refine ⟨h', hl.of_homotopic ?_⟩
  set s : ℝ := δ * (√2)⁻¹
  have hs : squeeze δ 1 = (s : ℂ) := by
    simp [squeeze, s, OpenPartialHomeomorph.univUnitBall_apply, one_add_one_eq_two]
  have hpos : ∀ t : unitInterval, (((1 - t : ℝ) + t * s : ℝ) : ℂ) ≠ 0 := fun t => by
    have h2 : 0 < s := by positivity
    rw [Complex.ofReal_ne_zero]
    intro h0; rcases t.2.2.eq_or_lt with h1 | h1
    · rw [h1] at h0; linarith
    · nlinarith [mul_nonneg t.2.1 h2.le]
  refine ⟨{
    toFun := fun q => ⟨τ (q.2, (((1 - q.1 : ℝ) + q.1 * s : ℝ) : ℂ)), hτ.notMem (hpos q.1)⟩
    continuous_toFun := (hτ.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _
    map_zero_left := fun z => Subtype.ext (by simp [IsOrientedTube.longitude])
    map_one_left := fun z => Subtype.ext (by simp [IsOrientedTube.longitude, hs]) }⟩

namespace PropertyR.SurgerySphere

variable {K : Knot} {S : SurgerySphere K}

/-- A sphere bounding no ball that meets thin tori about the new core over the points of `Z`
has at least as many of them as a minimal one has marks. -/
theorem IsMinimal.card_le (hS : S.IsMinimal)
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → S.surgered.carrier}
    (hc : IsOpenEmbedding c)
    (hd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c)
    (hb : ¬ BoundsBall (range fun x => c (x, 0))) (Z : Finset Circle) {ε : ℝ} (hε : 0 < ε)
    (hZ : ∀ z w, ‖w‖ < ε → (S.newTube (z, w) ∈ range (fun x => c (x, 0)) ↔ z ∈ Z)) :
    S.marks.card ≤ Z.card :=
  hS.2 { surgered := S.surgered
         tube := S.tube ∘ fun q => (q.1, squeeze ε q.2)
         newTube := S.newTube ∘ fun q => (q.1, squeeze ε q.2)
         map := S.map
         seifert := S.seifert.comp_squeeze hε
         gluing := S.gluing.comp_squeeze (ε := fun _ : Unit => ε) (fun _ => hε)
          { tube := fun _ => by
              obtain ⟨h, -⟩ := S.seifert.comp_squeeze hε
              rwa [← h.range_core] at h
            disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
            finite := inferInstance }
         collar := c
         collar_isOpenEmbedding := hc
         collar_isLocalDiffeomorph := hd
         marks := Z
         newTube_mem_iff := fun z w => hZ z _ (BorromeanTubes.norm_squeeze_lt hε w) } hb

/-- A diffeomorphism that moves the new core to meet a minimal sphere only at some of the marks,
near which it is still, keeps all of them. -/
theorem IsMinimal.card_le_of_diffeomorph (hS : S.IsMinimal)
    (Φ : S.surgered.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ S.surgered.carrier) {Z : Finset Circle}
    (hsub : Z ⊆ S.marks) (hfix : ∀ z ∈ Z, ∀ᶠ p in 𝓝 (S.newTube (z, 0)), Φ p = p)
    (hmiss : ∀ z, Φ (S.newTube (z, 0)) ∈ S.carrier → z ∈ Z) :
    S.marks.card ≤ Z.card := by
  classical
  set c := Φ.symm ∘ S.collar
  have hc : range (fun x => c (x, 0)) = Φ.toHomeomorph.symm '' S.carrier := by
    rw [carrier, ← range_comp]; rfl
  have hmem : ∀ p, p ∈ range (fun x => c (x, 0)) ↔ Φ p ∈ S.carrier := fun p => by
    rw [hc, Homeomorph.image_symm]; rfl
  have hcl : IsClosed S.carrier :=
    (isCompact_range (S.collar_isOpenEmbedding.continuous.comp
      (by fun_prop : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (x, (0 : ℝ))))
      ).isClosed
  have hσ : Continuous S.newTube := (S.gluing.newTube_isOpenEmbedding ()).continuous
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z ∈ (univ : Set Circle),
      (S.newTube (z, w) ∈ range (fun x => c (x, 0)) ↔ z ∈ Z) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun z₀ _ => ?_
    simp only [hmem]
    have hT : Tendsto (fun q : ℂ × Circle => S.newTube (q.2, q.1)) (𝓝 (0, z₀))
        (𝓝 (S.newTube (z₀, 0))) := (hσ.comp (by fun_prop)).tendsto _
    have h2 : ∀ᶠ q : ℂ × Circle in 𝓝 (0, z₀), q.2 ∉ (S.marks.erase z₀ : Set Circle) :=
      ((S.marks.erase z₀).finite_toSet.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
        (Finset.notMem_erase z₀ S.marks)
    by_cases hz : z₀ ∈ Z
    · filter_upwards [hT.eventually (hfix z₀ hz), h2] with q hq hq2
      rw [hq, carrier, S.newTube_mem_iff]
      refine ⟨fun h => ?_, fun h => hsub h⟩
      rwa [show q.2 = z₀ from by_contra fun hne => hq2 (Finset.mem_erase.2 ⟨hne, h⟩)]
    · filter_upwards [hT.eventually ((hcl.isOpen_compl.preimage Φ.continuous).mem_nhds
        fun h => hz (hmiss z₀ h)), h2] with q hq hq2
      refine iff_of_false hq fun h => ?_
      exact hz ((show q.2 = z₀ from by_contra fun hne =>
        hq2 (Finset.mem_erase.2 ⟨hne, hsub h⟩)) ▸ h)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine hS.card_le (c := c) (Φ.toHomeomorph.symm.isOpenEmbedding.comp S.collar_isOpenEmbedding)
    (fun q => (S.collar_isLocalDiffeomorph q).comp _ _ (Φ.symm.isLocalDiffeomorph _))
    (fun h => hS.1 ?_) Z hε fun z w hw =>
      hball (by rwa [dist_zero_right]) z (mem_univ z)
  have := h.image Φ.toHomeomorph
  rwa [hc, Φ.toHomeomorph.image_symm, image_preimage_eq _ Φ.toHomeomorph.surjective] at this

end PropertyR.SurgerySphere

end Canon
