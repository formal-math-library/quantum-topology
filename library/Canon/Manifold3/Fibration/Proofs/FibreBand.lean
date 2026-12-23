/-
The band of a map to the circle cut along the surface of a finitely generated kernel.
-/
import Canon.Manifold3.Fibration.Proofs.CircleMap
import Canon.Lemmas.CircleFibration.RegularFibre
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductCut
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# The band of a class with finitely generated kernel

The map to the circle that winds a collar of the surface of a class with finitely generated kernel
is a product over a short arc about the surface.  The band over the other arc is path connected,
each of its two ends is a copy of the surface and carries its group, and that group is the kernel.

## Main results

* `Manifold3.exists_fibre_band`: the band.
-/

noncomputable section

open Set Function Topology Real
open scoped unitInterval Manifold ContDiff
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Manifold3

open Canon

/-- **The band of a class with finitely generated kernel.**  A smooth map to the circle inducing
the class is regular at the ends of an arc and a product over the rest of the circle; its band
over the arc is path connected, and each end is a copy of a connected surface, no sphere, that
carries the group of the band, injects into that of the manifold and has the kernel as its
group. -/
theorem exists_fibre_band {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : IsIrreducible M) {x₀ : M} {φ : FundamentalGroup M x₀ →* Multiplicative ℤ}
    (hφ : Surjective φ) (hfg : φ.ker.FG) :
    ∃ (F : C(M, Circle)) (a b : ℝ) (U : Set Circle) (S : Set M) (h : ↥(F ⁻¹' U) ≃ₜ ↥U × ↥S),
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (fun y => (F y : ℂ)) ∧ a < b ∧ b < a + 1 ∧
      (∀ γ, Circle.windingNumber (F x₀) (FundamentalGroup.map F x₀ γ) = φ γ) ∧
      (∀ c, c = a ∨ c = b → ∀ x, F x = Circle.exp (2 * π * c) →
        ∃ X : EuclideanSpace ℝ (Fin 3),
          ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ Circle.angularSpeed (𝓡∂ 3) F x X ≠ 0) ∧
      (∀ x, ((h x).1 : Circle) = F x) ∧
      MapsTo (fun t : ℝ => Circle.exp (2 * π * t)) (Icc b (a + 1)) U ∧
      IsSmoothTwoSidedSurface S ∧ IsPathConnected S ∧
      IsEmpty (↥S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      IsPathConnected (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) ∧
      ∀ c, c = a ∨ c = b →
        Nonempty (↥S ≃ₜ ↥(F ⁻¹' {Circle.exp (2 * π * c)})) ∧
        IsPathConnected (F ⁻¹' {Circle.exp (2 * π * c)}) ∧
        ∀ (hsub : F ⁻¹' {Circle.exp (2 * π * c)} ⊆
            F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b))
          (x : ↥(F ⁻¹' {Circle.exp (2 * π * c)})),
          Bijective (FundamentalGroup.map (ContinuousMap.inclusion hsub) x) ∧
          Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥(F ⁻¹' {Circle.exp (2 * π * c)}), M)) x) ∧
          Nonempty (FundamentalGroup _ x ≃* φ.ker) := by
  classical
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := M)
  have hnice : ∀ x : M, ∀ O ∈ 𝓝 x,
      ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := fun x O hO => by
    obtain ⟨N, hNO, hN, hxN, hs⟩ := exists_isOpen_isSimplyConnected_subset (𝓡∂ 3) x O hO
    exact ⟨N, hN, hxN, hNO, hs.simplyConnectedSpace⟩
  obtain ⟨S, s₀, hs₀, q, hS, hSp, hinj, hsph, hstab, horb, himg⟩ :=
    exists_fibre_surface hM hφ hfg
  obtain ⟨F, hF, hF1, hFr, hFφ⟩ := exists_circleMap_of_stabilizer hφ hS ⟨s₀, hs₀⟩ hstab horb
  obtain ⟨w, O, -, htan, hO, hSO, hw1⟩ := Circle.exists_field_angularSpeed_eq_one_near hF 1 hFr
  obtain ⟨U, h, hU, h1U, hh⟩ := Circle.exists_homeomorph_prod_of_regular hF 1 hFr
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.1.isCompact
  have : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.1 hSp
  -- an arc about `1` over which the map is regular and a product
  have hN : (fun t : ℝ => Circle.exp (2 * π * t)) ⁻¹' (U ∩ (F '' Oᶜ)ᶜ) ∈ 𝓝 0 := by
    refine (IsOpen.preimage (by fun_prop) (hU.inter (hO.isClosed_compl.isCompact.image
      F.continuous).isClosed.isOpen_compl)).mem_nhds ?_
    rw [mem_preimage, mul_zero, Circle.exp_zero]
    exact ⟨h1U, fun ⟨x, hx, hx1⟩ => hx (hSO hx1)⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
  set η := min (δ / 3) (1 / 5)
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hη5 : η ≤ 1 / 5 := min_le_right _ _
  have hηδ : η ≤ δ / 3 := min_le_left _ _
  have hηU : ∀ t, |t| ≤ 2 * η → Circle.exp (2 * π * t) ∈ U ∩ (F '' Oᶜ)ᶜ := fun t ht =>
    hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith)
  have hexp : ∀ u v : ℝ, Circle.exp (2 * π * u) = Circle.exp (2 * π * v) →
      ∃ k : ℤ, u = v + k := fun u v e => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e
    exact ⟨k, mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) (by linarith)⟩
  have hsym : ∀ z, F (h.symm z) = z.1 := fun z => by
    rw [← hh (h.symm z), h.apply_symm_apply]
  have hSU : ∀ x : S, (x : M) ∈ F ⁻¹' U := fun x => by
    rw [mem_preimage, show F x = 1 from hF1.ge x.2]
    exact h1U
  -- the surface parametrises the fibres of the product
  let ρ : C(S, ↥(F ⁻¹' {1})) := ⟨fun x => (h ⟨x, hSU x⟩).2,
    continuous_snd.comp (h.continuous.comp (continuous_subtype_val.subtype_mk _))⟩
  have hρ1 : ∀ x : S, h ⟨x, hSU x⟩ = (⟨1, h1U⟩, ρ x) := fun x =>
    Prod.ext (Subtype.ext ((hh _).trans (hF1.ge x.2))) rfl
  have hρb : Bijective ρ := by
    refine ⟨fun x y hxy => Subtype.ext (congrArg (fun z : ↥(F ⁻¹' U) => (z : M))
      (h.injective ((hρ1 x).trans (by rw [hρ1 y, hxy])))), fun z => ?_⟩
    refine ⟨⟨(h.symm (⟨1, h1U⟩, z) : M), hF1.le (hsym _)⟩, ?_⟩
    show (h (h.symm _)).2 = z
    rw [h.apply_symm_apply]
  let ρH : ↥S ≃ₜ ↥(F ⁻¹' {1}) :=
    ρ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ρ hρb)
  have hηt : ∀ t : Icc (-2 : ℝ) 2, |η * (t : ℝ)| ≤ 2 * η := fun t => by
    rw [abs_mul, abs_of_pos hη0]
    nlinarith [abs_le.2 ⟨t.2.1, t.2.2⟩]
  let band : S × Icc (-2 : ℝ) 2 → M := fun p =>
    (h.symm (⟨Circle.exp (2 * π * (η * p.2)), (hηU _ (hηt p.2)).1⟩, ρ p.1) : M)
  have hbandF : ∀ p, F (band p) = Circle.exp (2 * π * (η * p.2)) := fun p => hsym _
  have hbc : Continuous band := continuous_subtype_val.comp (h.symm.continuous.comp
    ((Continuous.subtype_mk (by fun_prop) _).prodMk (ρ.continuous.comp continuous_fst)))
  have hbi : Injective band := fun p p' e => by
    have e' := h.symm.injective (Subtype.ext e)
    obtain ⟨k, hk⟩ := hexp _ _ (congrArg (fun z : ↥U × _ => (z.1 : Circle)) e')
    have h4 : |η * (p.2 : ℝ) - η * p'.2| < 1 :=
      (abs_sub _ _).trans_lt (by linarith [hηt p.2, hηt p'.2])
    have hk0 : k = 0 := by
      rw [hk, add_sub_cancel_left, ← Int.cast_abs] at h4
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
    rw [hk0, Int.cast_zero, add_zero] at hk
    exact Prod.ext (hρb.1 (Prod.ext_iff.1 e').2)
      (Subtype.ext (mul_left_cancel₀ hη0.ne' hk))
  have himage : ∀ P : Set ℝ, (∀ t ∈ P, |t| ≤ 2) → band '' {p | (p.2 : ℝ) ∈ P} =
      F ⁻¹' ((fun t => Circle.exp (2 * π * (η * t))) '' P) := by
    intro P hP
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2, hp, (hbandF p).symm⟩
    · rintro ⟨t, ht, htx⟩
      let t' : Icc (-2 : ℝ) 2 := ⟨t, abs_le.1 (hP t ht)⟩
      have hxU : x ∈ F ⁻¹' U := mem_preimage.2 (htx ▸ (hηU _ (hηt t')).1)
      refine ⟨(ρH.symm (h ⟨x, hxU⟩).2, t'), ht, ?_⟩
      show (h.symm (_, ρH (ρH.symm _)) : M) = x
      rw [ρH.apply_symm_apply]
      refine (congrArg Subtype.val (h.symm_apply_eq.2 (?_ : _ = h ⟨x, hxU⟩)) :)
      exact Prod.ext (Subtype.ext (htx.trans (hh ⟨x, hxU⟩).symm)) rfl
  let u : SurfaceBand (∅ : Set M) S :=
    { band := band
      isClosedEmbedding := hbc.isClosedEmbedding hbi
      isOpen_inside := by
        have he : band '' {p | |(p.2 : ℝ)| < 2} =
            band '' {p | (p.2 : ℝ) ∈ {t : ℝ | |t| < 2}} := rfl
        rw [he, himage {t : ℝ | |t| < 2} fun t ht => le_of_lt ht]
        refine IsOpen.preimage F.continuous ?_
        have := isLocalHomeomorph_circleExp.isOpenMap _ ((Homeomorph.mulLeft₀ (2 * π * η)
          (by positivity)).isOpenMap _ (isOpen_lt continuous_abs continuous_const :
            IsOpen {t : ℝ | |t| < 2}))
        rw [image_image] at this
        convert this using 3 with t
        simp [mul_assoc]
      band_zero := fun x => by
        refine (congrArg Subtype.val (h.symm_apply_eq.2 (?_ : _ = h ⟨x, hSU x⟩)) :)
        rw [hρ1]
        exact Prod.ext (Subtype.ext (by simp)) rfl
      band_mem_iff := fun _ => Iff.rfl }
  -- what is left off the middle of the band
  have hcore : u.core = F ⁻¹' ((fun t => Circle.exp (2 * π * t)) '' Icc η (1 - η)) := by
    show (band '' {p | (p.2 : ℝ) ∈ {t : ℝ | |t| < 1}})ᶜ = _
    rw [himage _ fun t ht => by linarith [mem_ofPred.1 ht]]
    refine Subset.antisymm (fun x hx => ?_) ?_
    · let t := toIcoMod one_pos η (Complex.arg (F x : ℂ) / (2 * π))
      have ht : t ∈ Ico η (η + 1) := toIcoMod_mem_Ico _ _ _
      have htx : Circle.exp (2 * π * t) = F x := by
        conv_rhs => rw [← Circle.exp_arg (F x)]
        refine Circle.exp_eq_exp.2 ⟨-toIcoDiv one_pos η (Complex.arg (F x : ℂ) / (2 * π)), ?_⟩
        simp only [t, toIcoMod, zsmul_eq_mul, mul_one, Int.cast_neg]
        field_simp
        ring
      refine ⟨t, ⟨ht.1, le_of_not_gt fun hgt => hx ⟨(t - 1) / η, ?_, ?_⟩⟩, htx⟩
      · show |(t - 1) / η| < 1
        rw [abs_div, abs_of_pos hη0, div_lt_one hη0, abs_lt]
        constructor <;> linarith [ht.2]
      · rw [← htx]
        exact Circle.exp_eq_exp.2 ⟨-1, by field_simp; push_cast; ring⟩
    · rintro x ⟨t, ⟨ht1, ht2⟩, htx⟩ ⟨v, hv, hvx⟩
      obtain ⟨k, hk⟩ := hexp _ _ (htx.trans hvx.symm)
      obtain ⟨hv1, hv2⟩ := abs_lt.1 (mem_ofPred.1 hv)
      rcases lt_trichotomy k 0 with h0 | rfl | h0
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        nlinarith
      · simp only [Int.cast_zero, add_zero] at hk
        nlinarith
      · have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        nlinarith
  -- the kernel moves every piece and an end of an edge has no more symmetry than the edge
  have hfix : ∀ v : Piece x₀ Sᶜ, ∃ g : FundamentalGroup M x₀, g • v ≠ v := fun v => by
    obtain ⟨g, hg⟩ := hφ (Multiplicative.ofAdd 1)
    refine ⟨g, fun hgv => ?_⟩
    rw [← MulAction.mem_stabilizer_iff, hstab v, MonoidHom.mem_ker, hg] at hgv
    simpa using congrArg Multiplicative.toAdd hgv
  have : PathConnectedSpace (u.twoSidedCut hS.1.isCompact).surface := ‹PathConnectedSpace S›
  have hstab' : ∀ (e : Piece x₀ (u.twoSidedCut hS.1.isCompact).surface)
      (g : FundamentalGroup M x₀),
      g • (u.twoSidedCut hS.1.isCompact).minus e = (u.twoSidedCut hS.1.isCompact).minus e ∨
        g • (u.twoSidedCut hS.1.isCompact).plus e = (u.twoSidedCut hS.1.isCompact).plus e →
      g • e = e := fun e g hg => by
    have hk : g ∈ φ.ker := by
      rcases hg with hg | hg <;> rw [← MulAction.mem_stabilizer_iff] at hg <;>
        exact (hstab _).le hg
    refine (u.twoSidedCut hS.1.isCompact).ends_injective hloc ?_ ?_
    · rw [TwoSidedCut.minus_smul]
      exact MulAction.mem_stabilizer_iff.1 ((hstab _).ge hk)
    · rw [TwoSidedCut.plus_smul]
      exact MulAction.mem_stabilizer_iff.1 ((hstab _).ge hk)
  have : PathConnectedSpace u.core :=
    u.pathConnectedSpace_core hloc hS.1.isCompact hfix hstab'
  -- the ends are the copies
  refine ⟨F, η, 1 - η, U, S, h.trans ((Homeomorph.refl U).prodCongr ρH.symm), hF, by linarith,
    by linarith, hFφ, ?_, fun x => hh x, fun t ht => ?_, hS, hSp, hsph, ?_, fun c hc => ?_⟩
  · intro c hc x hx
    have hxO : x ∈ O := by
      by_contra hxO
      obtain ⟨c', hc', hcc'⟩ : ∃ c', |c'| ≤ 2 * η ∧
          Circle.exp (2 * π * c) = Circle.exp (2 * π * c') := by
        rcases hc with rfl | rfl
        · exact ⟨η, by rw [abs_of_pos hη0]; linarith, rfl⟩
        · exact ⟨-η, by rw [abs_neg, abs_of_pos hη0]; linarith,
            Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩⟩
      exact (hηU c' hc').2 ⟨x, hxO, hx.trans hcc'⟩
    exact ⟨w x, htan x, by rw [hw1 x hxO]; exact one_ne_zero⟩
  · show Circle.exp (2 * π * t) ∈ U
    rw [show Circle.exp (2 * π * t) = Circle.exp (2 * π * (t - 1)) from
      Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩]
    exact (hηU _ (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1
  · rw [← hcore]
    exact isPathConnected_iff_pathConnectedSpace.2 inferInstance
  obtain ⟨m, hm, hmc⟩ : ∃ m : Icc (-2 : ℝ) 2, |(m : ℝ)| = 1 ∧
      Circle.exp (2 * π * (η * m)) = Circle.exp (2 * π * c) := by
    rcases hc with rfl | rfl
    · exact ⟨⟨1, by norm_num⟩, by simp, by simp⟩
    · exact ⟨⟨-1, by norm_num⟩, by simp, Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩⟩
  let e : C(S, ↥(F ⁻¹' {Circle.exp (2 * π * c)})) := ⟨fun x => ⟨band (x, m),
    (hbandF (x, m)).trans hmc⟩, (hbc.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  have heb : Bijective e := by
    refine ⟨fun x y hxy => (Prod.ext_iff.1
      (hbi (a₁ := (x, m)) (a₂ := (y, m)) (Subtype.ext_iff.1 hxy :))).1, fun z => ?_⟩
    obtain ⟨⟨p, t⟩, ht, hp⟩ : (z : M) ∈ band '' {p | (p.2 : ℝ) ∈ ({(m : ℝ)} : Set ℝ)} := by
      rw [himage _ fun t ht => by rw [mem_singleton_iff.1 ht, hm]; norm_num, image_singleton,
        hmc]
      exact z.2
    exact ⟨p, Subtype.ext (by
      show band (p, m) = z
      rw [← hp, show t = m from Subtype.ext ht])⟩
  let eH : ↥S ≃ₜ ↥(F ⁻¹' {Circle.exp (2 * π * c)}) :=
    e.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e heb)
  have : PathConnectedSpace ↥(F ⁻¹' {Circle.exp (2 * π * c)}) :=
    eH.surjective.pathConnectedSpace eH.continuous
  refine ⟨⟨eH⟩, isPathConnected_iff_pathConnectedSpace.2 inferInstance, fun hsub x => ?_⟩
  obtain ⟨s, rfl⟩ := heb.2 x
  have hbe : Bijective (FundamentalGroup.map e s) :=
    bijective_fundamentalGroup_map_homeomorph eH s
  let cast : ↥u.core ≃ₜ ↥(F ⁻¹' ((fun t => Circle.exp (2 * π * t)) '' Icc η (1 - η))) :=
    Homeomorph.setCongr hcore
  have hincl : Bijective (FundamentalGroup.map (ContinuousMap.inclusion hsub) (e s)) := by
    refine (Bijective.of_comp_iff _ hbe).1 ?_
    have hcomp : FundamentalGroup.map (ContinuousMap.inclusion hsub) (e s) ∘
        FundamentalGroup.map e s = FundamentalGroup.map (cast : C(↥u.core,
          ↥(F ⁻¹' ((fun t => Circle.exp (2 * π * t)) '' Icc η (1 - η))))) (u.copy m hm s) ∘
          FundamentalGroup.map (u.copy m hm) s := funext fun γ => by
      induction γ using Path.Homotopic.Quotient.ind with | mk γ => rfl
    rw [hcomp]
    exact (bijective_fundamentalGroup_map_homeomorph cast _).comp
      (u.bijective_map_copy hS.1.isCompact hinj hnice hstab' m hm s)
  have hι : Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥(F ⁻¹' {Circle.exp (2 * π * c)}), M)) (e s)) := by
    refine (Injective.of_comp_iff' _ hbe).1 ?_
    have hcomp : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(F ⁻¹' {Circle.exp (2 * π * c)}), M)) (e s) ∘ FundamentalGroup.map e s =
        FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥u.core, M))
          (u.copy m hm s) ∘ FundamentalGroup.map (u.copy m hm) s := funext fun γ => by
      induction γ using Path.Homotopic.Quotient.ind with | mk γ => rfl
    rw [hcomp]
    exact (u.injective_map_core hnice hinj _ _).comp
      (u.bijective_map_copy hS.1.isCompact hinj hnice hstab' m hm s).1
  -- the group of the surface is the kernel
  refine ⟨hincl, hι, ⟨?_⟩⟩
  let j : FundamentalGroup S ⟨s₀, hs₀⟩ →* FundamentalGroup M x₀ :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm.toMonoidHom.comp
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) ⟨s₀, hs₀⟩)
  have hj : Injective j :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm.injective.comp (hinj ⟨s₀, hs₀⟩)
  exact (MulEquiv.ofBijective (FundamentalGroup.map e s) hbe).symm.trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected s ⟨s₀, hs₀⟩).trans
      ((MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr himg)))

end Manifold3
