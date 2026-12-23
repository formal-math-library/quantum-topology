import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.OfArcs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Links from open arcs

A compact union of smooth regular open arcs, each embedded as an open
part of the union, whose directions agree where two arcs pass one point, is a link that runs in
the directions of the arcs.

## Main results

* `Canon.exists_chart_of_arc`: a regular arc has straightening coordinates about each point.
* `Canon.Link.exists_of_openArcs`
* `Canon.Link.exists_of_overlaps`: the same for arcs that overlap where they meet.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- About a point of a smooth regular curve in space there are smooth coordinates in which the
nearby part of the curve is the first axis. -/
theorem exists_chart_of_arc {γ : ℝ → E3} {I : Set ℝ} (hI : IsOpen I) (hγ : ContDiffOn ℝ ∞ γ I)
    {t : ℝ} (ht : t ∈ I) (hv : deriv γ t ≠ 0) :
    ∃ (ψ : OpenPartialHomeomorph E3 (ℝ × ℂ)) (J : Set ℝ), IsOpen J ∧ t ∈ J ∧ J ⊆ I ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      (∀ s ∈ J, γ s ∈ ψ.source ∧ ψ (γ s) = (s, 0)) ∧
      ∀ y ∈ ψ.source, (ψ y).2 = 0 → (ψ y).1 ∈ J ∧ γ (ψ y).1 = y := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI t ht
  let χ : ContDiffBump t := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  set g₀ : ℝ → E3 := fun s => χ s • γ s with hg₀
  have hg₀s : ContDiff ℝ ∞ g₀ := contDiff_iff_contDiffAt.2 fun s => by
    by_cases hs : s ∈ closedBall t (ε / 2)
    · have hsI : s ∈ I := hball (closedBall_subset_ball (by linarith) hs)
      exact χ.contDiff.contDiffAt.smul (hγ.contDiffAt (hI.mem_nhds hsI))
    · refine (contDiffAt_const (c := (0 : E3))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hs] with u hu
      simp only [mem_compl_iff, mem_closedBall, not_le] at hu
      simp [hg₀, χ.zero_of_le_dist hu.le]
  have heq : EqOn g₀ γ (ball t (ε / 4)) := fun s hs => by
    simp [hg₀, χ.one_of_mem_closedBall (ball_subset_closedBall hs)]
  have hd : HasDerivAt g₀ (deriv γ t) t := by
    refine HasDerivAt.congr_of_eventuallyEq ?_
      (eventually_of_mem (ball_mem_nhds t (by positivity)) heq)
    exact ((hγ.contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  obtain ⟨Q, hQ⟩ := (ℝ ∙ deriv γ t).exists_isCompl
  have hrank : Module.finrank ℝ Q = 2 := by
    have h := Submodule.finrank_add_eq_of_isCompl hQ
    rw [finrank_span_singleton hv, finrank_euclideanSpace_fin] at h
    omega
  let eQ : ℂ ≃ₗ[ℝ] Q := LinearEquiv.ofFinrankEq ℂ Q (by rw [Complex.finrank_real_complex, hrank])
  let Lz : ℂ →L[ℝ] E3 := LinearMap.toContinuousLinearMap (Q.subtype.comp eQ.toLinearMap)
  set g : ℝ × ℂ → E3 := fun a => g₀ a.1 + Lz a.2 with hg
  have hgs : ContDiff ℝ ∞ g := (hg₀s.comp contDiff_fst).add (Lz.contDiff.comp contDiff_snd)
  have hgd : HasFDerivAt g
      (((1 : ℝ →L[ℝ] ℝ).smulRight (deriv γ t)).comp (ContinuousLinearMap.fst ℝ ℝ ℂ) +
        Lz.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 0) :=
    ((hd.hasFDerivAt.congr_fderiv (f' := (1 : ℝ →L[ℝ] ℝ).smulRight (deriv γ t))
      (by ext; simp)).comp (f := (Prod.fst : ℝ × ℂ → ℝ)) (t, (0 : ℂ)) hasFDerivAt_fst).add
      (Lz.hasFDerivAt.comp _ hasFDerivAt_snd)
  have hbij : Bijective (fderiv ℝ g (t, 0)) := by
    rw [hgd.fderiv]
    have hinj : Injective (((1 : ℝ →L[ℝ] ℝ).smulRight (deriv γ t)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℂ) + Lz.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) := by
      refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
      simp [Lz] at ha
      have h1 : a.1 • deriv γ t ∈ (ℝ ∙ deriv γ t) ⊓ Q := by
        refine ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
        rw [eq_neg_of_add_eq_zero_left ha]
        exact Q.neg_mem (eQ a.2).2
      rw [hQ.inf_eq_bot, Submodule.mem_bot, smul_eq_zero, or_iff_left hv] at h1
      rw [h1, zero_smul, zero_add] at ha
      exact Prod.ext h1 (eQ.map_eq_zero_iff.1 (Subtype.ext ha))
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self,
        finrank_euclideanSpace_fin])).1 hinj⟩
  obtain ⟨P, hP, hPe, hPs⟩ := exists_chart_of_bijective_fderiv hgs hbij
  set J : Set ℝ := ball t (ε / 4) ∩ (fun s : ℝ => ((s, 0) : ℝ × ℂ)) ⁻¹' P.source with hJ
  have hJo : IsOpen J :=
    isOpen_ball.inter (P.open_source.preimage (continuous_id.prodMk continuous_const))
  let P' := P.restrOpen (J ×ˢ (univ : Set ℂ)) (hJo.prod isOpen_univ)
  have hP'g : ∀ a, P' a = g a := fun a => hPe a
  have hmem : ∀ s ∈ J, (s, (0 : ℂ)) ∈ P'.source := fun s hs => ⟨hs.2, hs, mem_univ _⟩
  have hval : ∀ s ∈ J, P' (s, 0) = γ s := fun s hs => by
    rw [hP'g]
    simp [hg, heq hs.1]
  refine ⟨P'.symm, J, hJo, ⟨mem_ball_self (by positivity), hP⟩,
    fun s hs => hball (ball_subset_ball (by linarith) hs.1),
    hPs.mono fun y hy => hy.1, hgs.contDiffOn.congr fun a _ => hP'g a, fun s hs => ?_,
    fun y hy h0 => ?_⟩
  · rw [← hval s hs]
    exact ⟨P'.map_source (hmem s hs), P'.left_inv (hmem s hs)⟩
  · have hsrc := P'.map_target hy
    refine ⟨hsrc.2.1, ?_⟩
    rw [← hval _ hsrc.2.1, show ((P'.symm y).1, (0 : ℂ)) = P'.symm y from Prod.ext rfl h0.symm]
    exact P'.right_inv hy

namespace Link

/-- A compact union of smooth regular open arcs, each of whose open subarcs is open in the union,
with directions that agree where arcs meet, is a link that runs in the directions of the arcs. -/
theorem exists_of_openArcs {ι : Type*} {γ : ι → ℝ → E3} {I : ι → Set ℝ}
    (hI : ∀ a, IsOpen (I a)) (hγ : ∀ a, ContDiffOn ℝ ∞ (γ a) (I a))
    (hreg : ∀ a, ∀ t ∈ I a, deriv (γ a) t ≠ 0) (hS : IsCompact (⋃ a, γ a '' I a))
    (hopen : ∀ a J, IsOpen J → J ⊆ I a → ∃ U, IsOpen U ∧ U ∩ (⋃ b, γ b '' I b) = γ a '' J)
    (hdir : ∀ a b, ∀ s ∈ I a, ∀ t ∈ I b, γ a s = γ b t →
      ∃ r : ℝ, 0 < r ∧ deriv (γ b) t = r • deriv (γ a) s) :
    ∃ L : Link, L.image = ⋃ a, γ a '' I a ∧ ∀ i u a, ∀ s ∈ I a, L.curve i u = γ a s →
      ∃ r : ℝ, 0 < r ∧ deriv (L.curve i) u = r • deriv (γ a) s := by
  set S := ⋃ a, γ a '' I a with hSdef
  let T : E3 → Set E3 := fun y =>
    {v | ∀ a, ∀ s ∈ I a, γ a s = y → ∃ r : ℝ, 0 < r ∧ v = r • deriv (γ a) s}
  have hTd : ∀ a, ∀ s ∈ I a, deriv (γ a) s ∈ T (γ a s) := fun a s hs b t ht e =>
    hdir b a t ht s hs e
  have hrep : ∀ y ∈ S, ∃ a, ∃ s ∈ I a, γ a s = y := fun y hy => by
    obtain ⟨a, s, hs, rfl⟩ := mem_iUnion.1 hy
    exact ⟨a, s, hs, rfl⟩
  -- coordinates about each point, flattening the union and reading off the parameter
  have hloc : ∀ a, ∀ t ∈ I a, ∃ (ψ : OpenPartialHomeomorph E3 (ℝ × ℂ)) (J : Set ℝ),
      IsOpen J ∧ J ⊆ I a ∧ γ a t ∈ ψ.source ∧ ContDiffOn ℝ ∞ ψ ψ.source ∧
      ContDiffOn ℝ ∞ ψ.symm ψ.target ∧ (∀ y ∈ ψ.source, y ∈ S ↔ (ψ y).2 = 0) ∧
      ∀ y ∈ ψ.source, y ∈ S → (ψ y).1 ∈ J ∧ γ a (ψ y).1 = y := by
    intro a t ht
    obtain ⟨ψ, J, hJ, htJ, hJI, hs, hs', hJψ, hψJ⟩ :=
      exists_chart_of_arc (hI a) (hγ a) ht (hreg a t ht)
    obtain ⟨U, hU, hUJ⟩ := hopen a J hJ hJI
    have hy : ∀ y ∈ ψ.source, y ∈ U → y ∈ S → (ψ y).2 = 0 ∧ (ψ y).1 ∈ J ∧ γ a (ψ y).1 = y :=
      fun y hy hyU hyS => by
        obtain ⟨s, hs, rfl⟩ : y ∈ γ a '' J := hUJ ▸ ⟨hyU, hyS⟩
        rw [(hJψ s hs).2]
        exact ⟨rfl, hs, rfl⟩
    refine ⟨ψ.restrOpen U hU, J, hJ, hJI, ⟨(hJψ t htJ).1, (hUJ.ge ⟨t, htJ, rfl⟩).1⟩,
      hs.mono inter_subset_left, hs'.mono fun z hz => hz.1, fun y hy' => ⟨fun hyS =>
        (hy y hy'.1 hy'.2 hyS).1, fun h0 => ?_⟩, fun y hy' hyS => (hy y hy'.1 hy'.2 hyS).2⟩
    obtain ⟨hJy, e⟩ := hψJ y hy'.1 h0
    exact mem_iUnion.2 ⟨a, _, hJI hJy, e⟩
  refine (exists_of_orientedArcs hS (T := T) (fun y hy => ?_) (fun y hy h0 => ?_)
    (fun y hy => ?_) (fun y hy => ?_)).elim fun L ⟨hL, hd⟩ => ?_
  · intro v hv w hw c d hc hd' hcd a s hs e
    obtain ⟨r, hr, rfl⟩ := hv a s hs e
    obtain ⟨r', hr', rfl⟩ := hw a s hs e
    refine ⟨c * r + d * r', ?_, by rw [smul_smul, smul_smul, ← add_smul]⟩
    rcases hc.eq_or_lt with h | h
    · obtain rfl : d = 1 := by linarith
      simp [← h, hr']
    · exact add_pos_of_pos_of_nonneg (mul_pos h hr) (mul_nonneg hd' hr'.le)
  · obtain ⟨a, s, hs, e⟩ := hrep y hy
    obtain ⟨r, hr, h⟩ := h0 a s hs e
    exact hreg a s hs ((smul_eq_zero.1 h.symm).resolve_left hr.ne')
  · obtain ⟨a, t, ht, rfl⟩ := hrep y hy
    obtain ⟨ψ, J, hJ, hJI, hxψ, hs, hs', hmem, hpar⟩ := hloc a t ht
    refine ⟨ψ, hxψ, hs, hs', hmem, fun y hy hyS v hv => ?_⟩
    obtain ⟨hJy, e⟩ := hpar y hy hyS
    obtain ⟨r, hr, rfl⟩ := hv a _ (hJI hJy) e
    have hd := fderiv_chart_velocity (S := S) hs hmem
      (((hγ a).contDiffAt ((hI a).mem_nhds (hJI hJy))).differentiableAt (by simp)).hasDerivAt
      (eventually_of_mem (hJ.mem_nhds hJy) fun u hu => mem_iUnion.2 ⟨a, u, hJI hu, rfl⟩)
      (e.symm ▸ hy)
    rw [e] at hd
    rw [map_smul, Prod.smul_snd, hd, smul_zero]
  · obtain ⟨a, t, ht, rfl⟩ := hrep y hy
    obtain ⟨ψ, J, hJ, hJI, hxψ, hs, -, hmem, hpar⟩ := hloc a t ht
    set τ : E3 → ℝ := fun y => (ψ y).1
    obtain ⟨hJt, -⟩ := hpar _ hxψ hy
    refine ⟨ψ.source ∩ τ ⁻¹' J,
      ((ψ.continuousOn.fst).isOpen_inter_preimage ψ.open_source hJ).mem_nhds ⟨hxψ, hJt⟩,
      fun y => deriv (γ a) (τ y), ?_, fun y hy hyS => ?_⟩
    · exact (((hγ a).mono hJI).deriv_of_isOpen (m := ∞) hJ (by simp)).comp
        (hs.fst.mono inter_subset_left) fun y hy => hy.2
    · obtain ⟨hJy, e⟩ := hpar y hy.1 hyS
      have := hTd a _ (hJI hJy)
      rwa [e] at this
  · refine ⟨L, hL, fun i u a s hs e => ?_⟩
    obtain ⟨r, hr, v, hv, hd'⟩ := hd i u
    obtain ⟨r', hr', rfl⟩ := hv a s hs e.symm
    exact ⟨r * r', mul_pos hr hr', by rw [hd', smul_smul]⟩

/-- The link runs along the curve, in its direction for `d` true and against it otherwise. -/
def RunsAlong (L : Link) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ) (d : Bool) : Prop :=
  ∀ i u, ∀ t ∈ I, L.curve i u = γ t →
    ∃ r : ℝ, (if d then 0 < r else r < 0) ∧ deriv (L.curve i) u = r • deriv γ t

/-- Two arcs overlap at the parameters `s` and `t`, in the same direction: near `t` the second is
the first after an affine increasing change of parameter. -/
def Overlap (γ δ : ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ u in 𝓝 t, δ u = γ (s + c * (u - t))

theorem Overlap.refl (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Overlap γ γ t t :=
  ⟨1, one_pos, Eventually.of_forall fun u => by simp⟩

theorem Overlap.eq {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)} {s t : ℝ} (h : Overlap γ δ s t) :
    δ t = γ s := by
  obtain ⟨c, -, h⟩ := h
  simpa using h.self_of_nhds

theorem Overlap.symm {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)} {s t : ℝ} (h : Overlap γ δ s t) :
    Overlap δ γ t s := by
  obtain ⟨c, hc, h⟩ := h
  have hlim : Tendsto (fun u => t + c⁻¹ * (u - s)) (𝓝 s) (𝓝 t) := by
    have : Continuous fun u => t + c⁻¹ * (u - s) := by fun_prop
    simpa using this.tendsto s
  refine ⟨c⁻¹, inv_pos.2 hc, (hlim.eventually h).mono fun u hu => ?_⟩
  rw [hu, show s + c * (t + c⁻¹ * (u - s) - t) = u by field_simp; ring]

theorem Overlap.trans {γ δ ε : ℝ → EuclideanSpace ℝ (Fin 3)} {r s t : ℝ} (h : Overlap γ δ r s)
    (h' : Overlap δ ε s t) : Overlap γ ε r t := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  have hlim : Tendsto (fun u => s + c' * (u - t)) (𝓝 t) (𝓝 s) := by
    have : Continuous fun u => s + c' * (u - t) := by fun_prop
    simpa using this.tendsto t
  refine ⟨c * c', mul_pos hc hc', (h'.and (hlim.eventually h)).mono fun u hu => ?_⟩
  rw [hu.1, hu.2]
  ring_nf

/-- Finitely many smooth regular open arcs, which compact parts of them cover and which overlap in
one direction wherever they meet, make a link that runs in the directions of the arcs. -/
theorem exists_of_overlaps {ι : Type*} [Finite ι] {γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    {I K : ι → Set ℝ} (hI : ∀ a, IsOpen (I a)) (hγ : ∀ a, ContDiffOn ℝ ∞ (γ a) (I a))
    (hreg : ∀ a, ∀ t ∈ I a, deriv (γ a) t ≠ 0) (hK : ∀ a, IsCompact (K a))
    (hKI : ∀ a, K a ⊆ I a) (hcov : ∀ a, γ a '' I a ⊆ ⋃ b, γ b '' K b)
    (hover : ∀ a b, ∀ s ∈ I a, ∀ t ∈ I b, γ a s = γ b t → Overlap (γ a) (γ b) s t) :
    ∃ L : Link, L.image = ⋃ a, γ a '' I a ∧ ∀ a, L.RunsAlong (γ a) (I a) true := by
  have hS : ⋃ a, γ a '' I a = ⋃ b, γ b '' K b :=
    subset_antisymm (iUnion_subset hcov)
      (iUnion_mono fun b => image_mono (hKI b))
  have hcomp : IsCompact (⋃ a, γ a '' I a) := hS ▸ isCompact_iUnion fun b =>
    (hK b).image_of_continuousOn ((hγ b).continuousOn.mono (hKI b))
  refine (exists_of_openArcs hI hγ hreg hcomp (fun a J hJ hJI => ?_)
    fun a b s hs t ht e => ?_).elim fun L ⟨hL, hdir⟩ =>
      ⟨L, hL, fun a i u t ht e => by simpa using hdir i u a t ht e⟩
  · -- near a point of an open subarc the union is that subarc
    have key : ∀ y ∈ γ a '' J, ∀ᶠ z in 𝓝 y, z ∈ (⋃ b, γ b '' I b) → z ∈ γ a '' J := by
      rintro _ ⟨s, hs, rfl⟩
      have hb : ∀ b, ∀ᶠ z in 𝓝 (γ a s), ∀ t ∈ K b, γ b t = z → z ∈ γ a '' J := by
        intro b
        refine (hK b).eventually_forall_of_forall_eventually fun t ht => ?_
        have hcont : ContinuousAt (γ b) t :=
          ((hγ b).continuousOn.continuousAt ((hI b).mem_nhds (hKI b ht)))
        by_cases hts : γ b t = γ a s
        · obtain ⟨c, -, hev⟩ := hover a b s (hJI hs) t (hKI b ht) hts.symm
          have hlim : Tendsto (fun u => s + c * (u - t)) (𝓝 t) (𝓝 s) := by
            have : Continuous fun u => s + c * (u - t) := by fun_prop
            simpa using this.tendsto t
          rw [nhds_prod_eq]
          refine ((hev.and (hlim.eventually (hJ.mem_nhds hs))).prod_inr (𝓝 (γ a s))).mono ?_
          rintro ⟨z, u⟩ ⟨hu, huJ⟩ e
          exact ⟨_, huJ, hu.symm.trans e⟩
        · obtain ⟨A, B, hA, hB, htA, hsB, hd⟩ := t2_separation hts
          rw [nhds_prod_eq]
          refine ((hB.eventually_mem hsB).prod_mk
            (hcont.eventually_mem (hA.mem_nhds htA))).mono ?_
          rintro ⟨z, u⟩ ⟨hz, hu⟩ e
          exact absurd hz (disjoint_left.1 hd (e ▸ hu))
      filter_upwards [eventually_all.2 hb] with z hz hzS
      obtain ⟨b, t, ht, e⟩ := mem_iUnion.1 (hS ▸ hzS)
      exact hz b t ht e
    obtain ⟨U, hU, hU'⟩ : ∃ U, IsOpen U ∧
        ∀ z, z ∈ U ↔ ∀ᶠ w in 𝓝 z, w ∈ (⋃ b, γ b '' I b) → w ∈ γ a '' J :=
      ⟨{z | ∀ᶠ w in 𝓝 z, w ∈ (⋃ b, γ b '' I b) → w ∈ γ a '' J},
        isOpen_setOfPred_eventually_nhds, fun z => Iff.rfl⟩
    refine ⟨U, hU, subset_antisymm (fun z hz => ((hU' z).1 hz.1).self_of_nhds hz.2)
      fun z hz => ⟨(hU' z).2 (key z hz), mem_iUnion.2 ⟨a, image_mono hJI hz⟩⟩⟩
  · obtain ⟨c, hc, hev⟩ := hover a b s hs t ht e
    refine ⟨c, hc, ?_⟩
    have hd := (((hγ a).contDiffAt ((hI a).mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have hl : HasDerivAt (fun u => s + c * (u - t)) c t := by
      simpa using (((hasDerivAt_id t).sub_const t).const_mul c).const_add s
    have := (HasDerivAt.scomp t (show HasDerivAt (γ a) (deriv (γ a) s) (s + c * (t - t)) by
      simpa using hd) hl)
    exact (this.congr_of_eventuallyEq hev).deriv

end Link

end Canon

end
