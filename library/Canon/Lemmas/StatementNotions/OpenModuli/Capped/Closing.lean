/-
Closing the ends of a surface by half discs.
-/
import Canon.Lemmas.Manifold.HalfSpaceT2
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Radius
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Squeeze

/-!
# Closing the ends of a surface

A surface with embedded half-annuli that run out of it is closed by half discs. It becomes a capped
surface without the closed half discs of radius `1` of its half plane charts.

## Main definitions

* `StatementNotions.OpenModuli.IsEnds`: half-annuli that run out of the surface.

## Main results

* `StatementNotions.OpenModuli.IsEnds.exists_cappedSurface`: the capped surface.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

open OpenClosedTFT Manifold

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {ι : Type}

/-- The maps `e i` embed the half-annulus `1 < |z| < R`, run out of the surface `S` as `|z|` tends
to `1` and leave a compact part. -/
structure IsEnds (R : ℝ) (o : Manifold.Orientation (𝓡∂ 2) S) (e : ι → EuclideanHalfSpace 2 → S) :
    Prop where
  isLocalDiffeomorphAt : ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ < R →
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (e i) z
  preservesAt : ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ < R → planeOrientation.PreservesAt o (e i) z
  eq_of_eq : ∀ i j z w, 1 < ‖z.1‖ → ‖z.1‖ < R → 1 < ‖w.1‖ → ‖w.1‖ < R → e i z = e j w →
    i = j ∧ z = w
  tendsto : ∀ i, Tendsto (e i) (comap (fun z => ‖z.1‖) (𝓝[>] 1)) (cocompact S)
  isCompact : ∀ r, 1 < r → r < R → IsCompact (⋃ i, e i '' {z | 1 < ‖z.1‖ ∧ ‖z.1‖ < r})ᶜ

/-- **Closing the ends**: the surface is a compact surface without the closed half discs of radius
`1` of disjoint half plane charts, and its ends are read in these charts. -/
theorem IsEnds.exists_cappedSurface [Finite ι] {R c : ℝ} {o : Manifold.Orientation (𝓡∂ 2) S}
    {e : ι → EuclideanHalfSpace 2 → S} (h : IsEnds R o e) (hc : 1 < c) (hcR : c < R) :
    ∃ (M : CappedSurface ι) (j : S → M.carrier), IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j ∧
      Injective j ∧ o.Preserves M.orientation j ∧ range j = M.opened ∧
      ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ ≤ c → j (e i z) = M.cap i z := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : CompactSpace S := ⟨by simpa using h.isCompact c hc hcR⟩
    let M : CappedSurface ι :=
      { carrier := S
        orientation := o
        cap := isEmptyElim
        isLocalDiffeomorph_cap := isEmptyElim
        injective_cap := isEmptyElim
        preserves_cap := isEmptyElim
        disjoint_cap := isEmptyElim }
    exact ⟨M, id, (Diffeomorph.refl (𝓡∂ 2) S ∞).isLocalDiffeomorph, injective_id,
      o.preservesAt_id, by simp [CappedSurface.opened], isEmptyElim⟩
  obtain ⟨q, hq, hqi, hqo, hqr, hqid, hqbig⟩ := exists_halfPlaneSqueeze (one_pos.trans hc) hcR
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let _ := copiesChartedSpace ι (EuclideanHalfSpace 2) (EuclideanHalfSpace 2)
  have : IsManifold (𝓡∂ 2) ∞ (ι × EuclideanHalfSpace 2) := isManifold_copies
  let U : TopologicalSpace.Opens (ι × EuclideanHalfSpace 2) :=
    ⟨{p | 1 < ‖p.2.1‖},
      isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd).norm⟩
  let σ : ι × EuclideanHalfSpace 2 → S := fun p => e p.1 (q p.2)
  have hq1 : ∀ y, 1 < ‖y.1‖ → 1 < ‖(q y).1‖ := fun y hy => by
    rcases le_or_gt ‖y.1‖ c with h1 | h1
    · rwa [hqid y h1]
    · linarith [hqbig y h1]
  have hq2 : ∀ y, ‖(q y).1‖ < R := fun y => hqr.le ⟨y, rfl⟩
  have hinj : InjOn σ U := fun p hp p' hp' hpp => by
    obtain ⟨h1, h2⟩ := h.eq_of_eq _ _ _ _ (hq1 _ hp) (hq2 _) (hq1 _ hp') (hq2 _) hpp
    exact Prod.ext h1 (hqi h2)
  have hev : ∀ p : ι × EuclideanHalfSpace 2,
      (fun r : ι × EuclideanHalfSpace 2 => e p.1 (q r.2)) =ᶠ[𝓝 p] σ := fun p =>
    (continuous_fst.continuousAt.eventually_mem (isOpen_discrete {p.1} |>.mem_nhds rfl)).mono
      fun r (hr : r.1 = p.1) => by rw [← hr]
  have hσ : ∀ p ∈ U, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ σ p := fun p hp => by
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_snd_copies p) (hq p.2))
        (h.isLocalDiffeomorphAt p.1 _ (hq1 _ hp) (hq2 _))) (hev p)
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ :=
    OpenGluing.exists_of_isLocalDiffeomorphAt (I := 𝓡∂ 2) (n := ∞) U σ hinj hσ
  have hn : Continuous fun y : EuclideanHalfSpace 2 => ‖y.1‖ := continuous_subtype_val.norm
  have : T2Space D.Space := by
    have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
    refine D.t2Space fun x y hx hy => ?_
    rw [hDU] at hx
    have hx1 : ‖x.2.1‖ ≤ 1 := not_lt.1 hx
    obtain ⟨K, hK, hyK⟩ := exists_compact_mem_nhds y
    obtain ⟨r, hr, hr'⟩ : ∃ r > 1, ∀ z, 1 < ‖z.1‖ → ‖z.1‖ < r → e x.1 z ∉ K := by
      have h1 := (h.tendsto x.1).eventually hK.compl_mem_cocompact
      rw [eventually_comap] at h1
      obtain ⟨r, hr, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
      exact ⟨r, hr, fun z h3 h4 => h2 ⟨h3, h4⟩ z rfl⟩
    refine ⟨{p | p.1 = x.1 ∧ ‖p.2.1‖ < min r c}, interior K, ?_, isOpen_interior, ?_,
      mem_interior_iff_mem_nhds.2 hyK, ?_⟩
    · exact ((isOpen_discrete {x.1}).preimage continuous_fst).inter
        (isOpen_lt (hn.comp continuous_snd) continuous_const)
    · exact ⟨rfl, hx1.trans_lt (lt_min hr hc)⟩
    · rintro ⟨i, z⟩ ⟨hi, hz⟩ hzU hK'
      rw [hDU] at hzU
      rw [hDσ] at hK'
      obtain rfl : i = x.1 := hi
      have h2 : q z = z := hqid z (hz.le.trans (min_le_right _ _))
      exact hr' z hzU (hz.trans_le (min_le_left _ _)) (interior_subset (h2 ▸ hK'))
  have : CompactSpace D.Space := by
    obtain ⟨s, hs, hsc⟩ := exists_between hc
    have h1 : IsCompact {p : ι × EuclideanHalfSpace 2 | ‖p.2.1‖ ≤ s} := by
      have h2 := (isCompact_univ (X := ι)).prod (CappedSurface.isCompact_halfPlane s)
      rwa [univ_prod] at h2
    refine D.compactSpace h1 (h.isCompact s hs (hsc.trans hcR)) (fun p => ?_)
      fun y => ?_
    · rw [hDU, hDσ]
      refine or_iff_not_imp_left.2 fun (hp : ¬ ‖p.2.1‖ ≤ s) => ?_
      have h2 : 1 < ‖p.2.1‖ := by linarith
      refine ⟨h2, fun hp' => ?_⟩
      obtain ⟨i, z, hz, hzp⟩ := mem_iUnion.1 hp'
      obtain ⟨-, rfl⟩ := h.eq_of_eq i p.1 z (q p.2) hz.1 (by linarith [hz.2]) (hq1 _ h2) (hq2 _) hzp
      rcases le_or_gt ‖p.2.1‖ c with h3 | h3
      · exact hp (hqid _ h3 ▸ hz.2.le)
      · linarith [hqbig _ h3, hz.2]
    · refine or_iff_not_imp_left.2 fun hy => ?_
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hy)
      have h2 : D.σ (i, z) = e i z := by
        rw [hDσ]
        exact congrArg (e i) (hqid z (by linarith [hz.2]))
      have h3 : (i, z) ∈ D.U := hDU ▸ hz.1
      rw [← h2, D.τ_σ _ h3]
      exact ⟨D.σ_mem _ h3, hz.2.le⟩
  have : IsManifold (𝓡∂ 2) ∞ D.Space := OpenGluing.isManifold hD
  have hsnd : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞
      (Prod.snd : ι × EuclideanHalfSpace 2 → EuclideanHalfSpace 2) :=
    fun p => isLocalDiffeomorphAt_snd_copies p
  let oC := planeOrientation.comap (Prod.snd : ι × EuclideanHalfSpace 2 → EuclideanHalfSpace 2)
    (hsnd.contMDiff.of_le (by simp)) fun p =>
      ((hsnd p).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hoC : oC.Preserves planeOrientation Prod.snd := Manifold.Orientation.preserves_comap _ _ _ _
  have hD1 : D.IsSmooth (𝓡∂ 2) 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩
  obtain ⟨oD, hol, hor⟩ := OpenGluing.exists_orientation hD1 oC o (by
    intro p hp
    rw [hDU] at hp
    rw [hDσ]
    have h1 := h.isLocalDiffeomorphAt p.1 (q p.2) (hq1 _ hp) (hq2 _)
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ (hev p)
    exact Manifold.Orientation.PreservesAt.comp (f := q ∘ Prod.snd) (g := e p.1)
      (h.preservesAt p.1 (q p.2) (hq1 _ hp) (hq2 _)) ((hqo p.2).comp (hoC p)
      ((hq _).mdifferentiableAt (by simp)) ((hsnd p).mdifferentiableAt (by simp)))
      (h1.mdifferentiableAt (by simp))
      (((hq _).mdifferentiableAt (by simp)).comp p ((hsnd p).mdifferentiableAt (by simp))))
  let M : CappedSurface ι :=
    { carrier := D.Space
      orientation := oD
      cap := fun i y => D.inl (i, y)
      isLocalDiffeomorph_cap := fun i y => IsLocalDiffeomorphAt.comp _ _
        (isLocalDiffeomorphAt_copy i y) (OpenGluing.isLocalDiffeomorphAt_inl hD (i, y))
      injective_cap := fun i => D.inl_injective.comp (Prod.mk_right_injective i)
      preserves_cap := fun i y => by
        have h1 : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun y : EuclideanHalfSpace 2 => (i, y)) y :=
          isLocalDiffeomorphAt_copy i y
        refine (hol (i, y)).comp ?_
          ((OpenGluing.isLocalDiffeomorphAt_inl hD (i, y)).mdifferentiableAt (by simp))
          (h1.mdifferentiableAt (by simp))
        exact Manifold.Orientation.PreservesAt.of_comp_left (g := Prod.snd) (hoC (i, y))
          (planeOrientation.preservesAt_id y) ((hsnd _).mdifferentiableAt (by simp))
          (h1.mdifferentiableAt (by simp))
      disjoint_cap := fun i j hij => disjoint_left.2 (by
        rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
        exact hij (congrArg Prod.fst (D.inl_injective hz)).symm) }
  refine ⟨M, D.inr, fun y => OpenGluing.isLocalDiffeomorphAt_inr hD y, D.inr_injective, hor, ?_,
    fun i z h1 h2 => ?_⟩
  · ext x
    simp only [CappedSurface.opened, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
    constructor
    · rintro ⟨y, rfl⟩ i z hz hzy
      have h1 : (i, z) ∈ D.U := (D.inl_eq_inr_iff.1 hzy).1
      rw [hDU] at h1
      exact (show 1 < ‖z.1‖ from h1).not_ge hz
    · intro hx
      obtain ⟨⟨i, z⟩ | y, rfl⟩ := D.surjective_proj x
      · exact ⟨_, D.inr_σ (hDU ▸ (not_le.1 fun hz => hx i z hz rfl : 1 < ‖z.1‖))⟩
      · exact ⟨y, rfl⟩
  · have h3 := D.inr_σ (x := (i, z)) (hDU ▸ h1)
    rw [hDσ] at h3
    exact (congrArg (fun w => D.inr (e i w)) (hqid z h2)).symm.trans h3

end StatementNotions.OpenModuli
