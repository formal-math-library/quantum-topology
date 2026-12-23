import Canon.Other.Proofs.Lemmas.KnotPolynomial.ComplementTransport
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Class
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ReciprocalTwist
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Other.Proofs.Manifold.Casson.AlexanderPolynomial

/-!
# The core of a surgery with coefficient `1 / n`

The new solid torus of a surgery with coefficient `1 / n` is a Seifert-framed tube of its core,
whose complement is that of the knot. So the two knots have the same Alexander polynomials, and
surgery with coefficient `1 / m` on the knot is surgery with coefficient `1 / (m - n)` on the core.

## Main results

* `Canon.IsReciprocalGluing.comp_diffeomorph`
* `Canon.IsReciprocalGluing.isSeifertFramedTube_newTube`
* `Canon.IsReciprocalGluing.isNormalizedAlexanderPolynomialIn_core`
* `Canon.IsReciprocalGluing.isReciprocalSurgery_core`
-/

noncomputable section

open Topology Module Set Filter Function
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon

universe u

variable {M N N' : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
  [IsManifold (𝓡 3) ∞ N'] [T2Space M] {o : ManifoldOrientation (𝓡 3) M}
  {o' : ManifoldOrientation (𝓡 3) N} {o'' : ManifoldOrientation (𝓡 3) N'}
  {K : Set M} {n m : ℤ} {τ : Circle × ℂ → M} {σ : Circle × ℂ → N} {σ' : Circle × ℂ → N'}
  {ψ : M → N} {ψ' : M → N'}

namespace IsReciprocalGluing

omit [T2Space M] in
/-- Off its core the new solid torus is the image of the tube by the opposite twist. -/
theorem newTube_eq (h : IsReciprocalGluing o o' K n τ σ ψ) {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    σ q = ψ (τ (reciprocalTwist (-n) q)) := by
  rw [show ψ (τ (reciprocalTwist (-n) q)) = σ (reciprocalTwist n (reciprocalTwist (-n) q)) from
    h.gluing _ q.2 hq, reciprocalTwist_reciprocalTwist, add_neg_cancel, reciprocalTwist_zero]

omit [T2Space M] in
/-- The gluing map misses the core. -/
theorem map_notMem_core (h : IsReciprocalGluing o o' K n τ σ ψ) {p : M} (hp : p ∉ K) :
    ψ p ∉ coreCircle σ :=
  h.image_compl.subset (mem_image_of_mem ψ hp)

/-- A knot with a tube is closed. -/
theorem isOpen_compl (h : IsReciprocalGluing o o' K n τ σ ψ) : IsOpen Kᶜ := by
  obtain ⟨hτ, -⟩ := h.tube
  exact hτ.range_core ▸ (isCompact_range (hτ.isOpenEmbedding.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl

/-- The gluing map is a local diffeomorphism off the knot. -/
theorem isLocalDiffeomorphAt (h : IsReciprocalGluing o o' K n τ σ ψ) {p : M} (hp : p ∉ K) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ p :=
  have : Nonempty M := ⟨p⟩
  isLocalDiffeomorphAt_of_injOn h.isOpen_compl h.contMDiffOn h.injOn
    (fun _ hy => PreservesOrientation.bijective (E := EuclideanSpace ℝ (Fin 3))
      (F := EuclideanSpace ℝ (Fin 3)) (h.orientation _ hy)) hp

/-- A gluing of surgery is carried along an orientation-preserving diffeomorphism of the result. -/
theorem comp_diffeomorph (h : IsReciprocalGluing o o' K n τ σ ψ)
    (D : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') (hD : IsOrientationPreserving o' o'' D) :
    IsReciprocalGluing o o'' K n τ (D ∘ σ) (D ∘ ψ) where
  tube := h.tube
  newTube_isOpenEmbedding := D.toHomeomorph.isOpenEmbedding.comp h.newTube_isOpenEmbedding
  newTube_isLocalDiffeomorph := fun p =>
    (h.newTube_isLocalDiffeomorph p).comp (K := 𝓡 3) (P := N') (D.isLocalDiffeomorph _)
  contMDiffOn := D.contMDiff.comp_contMDiffOn h.contMDiffOn
  injOn := fun _ hx _ hy e => h.injOn hx hy (D.injective e)
  image_compl := by
    rw [image_comp, h.image_compl, show (range fun z : Circle => (D ∘ σ) (z, 0)) =
      D '' range fun z : Circle => σ (z, 0) from (by rw [← range_comp]; rfl)]
    exact image_compl_eq (f := ⇑D) D.bijective
  orientation := fun p hp => PreservesOrientationAt.comp (g := D) (f := ψ) (o' := o') (hD _)
    (h.orientation p hp) (D.contMDiff.mdifferentiableAt (by simp))
    ((h.contMDiffOn.contMDiffAt (h.isOpen_compl.mem_nhds hp)).mdifferentiableAt (by simp))
  gluing := fun z w hw => congrArg D (h.gluing z w hw)

/-- The new solid torus is an oriented tube of its core. -/
theorem isOrientedTube_newTube (h : IsReciprocalGluing o o' K n τ σ ψ) :
    IsOrientedTube o' (coreCircle σ) σ := by
  obtain ⟨hτ, -⟩ := id h.tube
  have hc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (σ ∘ solidTorusCoord) := fun v =>
    (TubeGluing.isLocalDiffeomorph_solidTorusCoord v).comp _ _ (h.newTube_isLocalDiffeomorph _)
  refine .of_preservesOrientationAt h.newTube_isOpenEmbedding h.newTube_isLocalDiffeomorph rfl
    fun v => ?_
  let v₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
  have hv₀ : (⟨v₀ 1, v₀ 2⟩ : ℂ) ≠ 0 := by simp [v₀, Complex.ext_iff]
  have hq : (reciprocalTwist (-n) (solidTorusCoord v₀)).2 ≠ 0 := hv₀
  have hτc : MDifferentiableAt (𝓡 3) (𝓡 3) (τ ∘ reciprocalTwist (-n) ∘ solidTorusCoord) v₀ := by
    refine ((hτ.isLocalDiffeomorph _).mdifferentiableAt (by simp)).comp _ ?_
    exact ((contMDiffAt_reciprocalTwist (-n) (p := solidTorusCoord v₀) hv₀).mdifferentiableAt
      (by simp)).comp _
      ((TubeGluing.isLocalDiffeomorph_solidTorusCoord v₀).mdifferentiableAt (by simp))
  have h₀ : PreservesOrientationAt (standardOrientation 3) o' (σ ∘ solidTorusCoord) v₀ := by
    refine (PreservesOrientationAt.comp (f := τ ∘ reciprocalTwist (-n) ∘ solidTorusCoord)
      (h.orientation _ (hτ.notMem hq)) (hτ.preservesOrientationAt_twist (-n) hv₀)
      ((h.isLocalDiffeomorphAt (hτ.notMem hq)).mdifferentiableAt (by simp)) hτc).congr ?_
    filter_upwards [((isOpen_ne.preimage continuous_snd).preimage
      TubeGluing.isLocalDiffeomorph_solidTorusCoord.contMDiff.continuous).mem_nhds hv₀] with w hw
    exact h.newTube_eq (q := solidTorusCoord w) hw
  exact PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => (hc y).contMDiffAt.of_le (by simp))
    (fun y _ => bijective_differential (hc y) (by simp)) (mem_univ v₀) h₀ (mem_univ v)

/-- The gluing map is a homeomorphism of the complement of the knot and that of the core. -/
theorem exists_homeomorph_compl (h : IsReciprocalGluing o o' K n τ σ ψ) :
    ∃ φ : {p : M // p ∉ K} ≃ₜ {q : N // q ∉ coreCircle σ}, ∀ p, (φ p : N) = ψ p := by
  let f : {p : M // p ∉ K} → {q : N // q ∉ coreCircle σ} := fun p =>
    ⟨ψ p, h.map_notMem_core p.2⟩
  have hf : Continuous f :=
    (continuousOn_iff_continuous_domRestrict.1 h.contMDiffOn.continuousOn).subtype_mk _
  have hb : Bijective f := ⟨fun p q e => Subtype.ext (h.injOn p.2 q.2 (congrArg Subtype.val e)),
    fun q => by
      obtain ⟨p, hp, e⟩ := h.image_compl.symm.subset (show (q : N) ∈ (coreCircle σ)ᶜ from q.2)
      exact ⟨⟨p, hp⟩, Subtype.ext e⟩⟩
  have ho : IsOpenMap f := by
    refine fun U hU => isOpen_induced_iff.2 ⟨ψ '' (Subtype.val '' U), ?_, ?_⟩
    · refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      obtain ⟨Φ, hpΦ, heq⟩ := h.isLocalDiffeomorphAt p.2
      have hn : Filter.map ψ (𝓝 (p : M)) = 𝓝 (ψ p) := by
        rw [Filter.map_congr (heq.eventuallyEq_of_mem (Φ.open_source.mem_nhds hpΦ)),
          heq hpΦ]
        exact Φ.toOpenPartialHomeomorph.map_nhds_eq hpΦ
      exact hn ▸ image_mem_map
        ((h.isOpen_compl.isOpenMap_subtype_val U hU).mem_nhds (mem_image_of_mem _ hp))
    · ext q
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, e⟩
        exact ⟨p, hp, Subtype.ext e⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, mem_image_of_mem _ hp, rfl⟩
  exact ⟨(Equiv.ofBijective f hb).toHomeomorphOfContinuousOpen hf ho, fun _ => rfl⟩

/-- The new solid torus is Seifert framed: its longitude is the image of the longitude. -/
theorem isSeifertFramedTube_newTube (h : IsReciprocalGluing o o' K n τ σ ψ) :
    IsSeifertFramedTube o' (coreCircle σ) σ := by
  obtain ⟨hτ, hl⟩ := id h.tube
  obtain ⟨φ, hφ⟩ := h.exists_homeomorph_compl
  refine ⟨h.isOrientedTube_newTube, ?_⟩
  have e : h.isOrientedTube_newTube.longitude =
      (⟨φ, φ.continuous⟩ : C(↥Kᶜ, ↥(coreCircle σ)ᶜ)).comp hτ.longitude :=
    ContinuousMap.ext fun z => Subtype.ext <| by
      show σ (z, 1) = (φ (hτ.longitude z) : N)
      rw [hφ, h.newTube_eq one_ne_zero]
      simp [IsOrientedTube.longitude, reciprocalTwist]
  rw [e]
  exact hl.comp _

/-- The core has the normalised Alexander polynomial of the knot. -/
theorem isNormalizedAlexanderPolynomialIn_core (h : IsReciprocalGluing o o' K n τ σ ψ)
    {Δ : ℤ[T;T⁻¹]} (hΔ : IsNormalizedAlexanderPolynomialIn M K Δ) :
    IsNormalizedAlexanderPolynomialIn N (coreCircle σ) Δ :=
  let ⟨φ, _⟩ := h.exists_homeomorph_compl
  ⟨hΔ.1.of_homeomorph_compl φ, hΔ.2⟩

/-- Of two surgeries on the same tube the second is a surgery on the core of the first. -/
theorem isReciprocalSurgery_core [T2Space N] (h : IsReciprocalGluing o o' K n τ σ ψ)
    (h' : IsReciprocalGluing o o'' K m τ σ' ψ') :
    IsReciprocalSurgery o' o'' (coreCircle σ) (m - n) := by
  obtain ⟨hτ, -⟩ := id h.tube
  have : Nonempty M := ⟨τ (1, 0)⟩
  let g : N → M := invFunOn ψ Kᶜ
  have hg : ∀ p ∉ K, g (ψ p) = p := fun p hp => h.injOn.leftInvOn_invFunOn hp
  have hsurj : ∀ q ∉ coreCircle σ, ∃ p ∉ K, ψ p = q := fun q hq => by
    obtain ⟨p, hp, e⟩ := h.image_compl.symm.subset hq
    exact ⟨p, hp, e⟩
  have hgd : ∀ p ∉ K, ∀ᶠ x in 𝓝 p, (ψ' ∘ g) (ψ x) = ψ' x := fun p hp => by
    filter_upwards [h.isOpen_compl.mem_nhds hp] with x hx using congrArg ψ' (hg x hx)
  have hs : ∀ q ∉ coreCircle σ, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (ψ' ∘ g) q := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := hsurj q hq
    exact (h.isLocalDiffeomorphAt hp).contMDiffAt_comp_iff_o.1
      ((h'.contMDiffOn.contMDiffAt (h.isOpen_compl.mem_nhds hp)).congr_of_eventuallyEq
        (hgd p hp))
  refine ⟨σ, σ', ψ' ∘ g, h.isSeifertFramedTube_newTube, h'.newTube_isOpenEmbedding,
    h'.newTube_isLocalDiffeomorph, fun q hq => (hs q hq).contMDiffWithinAt, ?_, ?_, ?_, ?_⟩
  · intro q₁ hq₁ q₂ hq₂ e
    obtain ⟨p₁, hp₁, rfl⟩ := hsurj q₁ hq₁
    obtain ⟨p₂, hp₂, rfl⟩ := hsurj q₂ hq₂
    simp only [comp_apply, hg p₁ hp₁, hg p₂ hp₂] at e
    rw [h'.injOn hp₁ hp₂ e]
  · refine Set.ext fun q => ⟨?_, fun hq => ?_⟩
    · rintro ⟨_, hy, rfl⟩
      obtain ⟨p, hp, rfl⟩ := hsurj _ hy
      rw [comp_apply, hg p hp]
      exact h'.map_notMem_core hp
    · obtain ⟨p, hp, rfl⟩ := h'.image_compl.symm.subset hq
      exact ⟨ψ p, h.map_notMem_core hp, congrArg ψ' (hg p hp)⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := hsurj q hq
    have hcomp : PreservesOrientationAt o o'' ((ψ' ∘ g) ∘ ψ) p :=
      PreservesOrientationAt.congr (h'.orientation p hp) <| by
        filter_upwards [hgd p hp] with x hx using hx
    exact PreservesOrientationAt.of_comp_right (h.orientation p hp) hcomp
      ((hs _ hq).mdifferentiableAt (by simp))
      ((h.isLocalDiffeomorphAt hp).mdifferentiableAt (by simp))
  · intro z x hx
    have hq : (reciprocalTwist (-n) (z, x)).2 ≠ 0 := hx
    show ψ' (g (σ (z, x))) = _
    rw [h.newTube_eq (q := (z, x)) hx, hg _ (hτ.notMem hq)]
    rw [show ψ' (τ (reciprocalTwist (-n) (z, x))) =
      σ' (reciprocalTwist m (reciprocalTwist (-n) (z, x))) from h'.gluing _ x hx,
      reciprocalTwist_reciprocalTwist, ← sub_eq_add_neg]

end IsReciprocalGluing

end Canon

end
