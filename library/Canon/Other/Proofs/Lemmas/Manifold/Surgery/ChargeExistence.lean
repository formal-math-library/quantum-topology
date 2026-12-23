import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AdaptedField
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Closed
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpatialLocus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgerySpatialPart
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FieldHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SectionReplace

/-!
# Every smooth Euler structure has a charge

On the result of surgery a nonsingular field is homotopic to one running backwards along the new
solid tori. A second field, radial there and independent of it at the added point, is brought into
general position inside space, so that the two are dependent along an oriented link: the charge is
its linking numbers with the components.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_hasCharge`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace Link.IsSurgeryGluing

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Link} {o : ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- Every smooth Euler structure of the result of surgery on a link has a charge. -/
theorem exists_hasCharge [ConnectedSpace M] (g : L.IsSurgeryGluing o τ ψ σ)
    (u : NonsingularVectorField 3 M) : ∃ k, L.HasCharge o τ ψ σ u k := by
  have := g.t2Space
  have := g.compactSpace
  have hsys := g.isTubeSystem_solid
  obtain ⟨v, hhv, hv⟩ := g.exists_areHomotopicOn_adapted u
  -- the radial field on the new solid tori
  let η : ℂ → ℝ := fun z => max 0 (min 1 (2 - ‖z‖))
  obtain ⟨H, hHc, hH, hHu⟩ := hsys.exists_field_extension (X := Unit)
    (u := fun x => (0 : TangentSpace (𝓡 3) x))
    (Bundle.Trivialization.continuous_zeroSection ℝ)
    (fun _ (q : Unit × ℝ × ℂ) => ((0 : ℝ), η q.2.2 • q.2.2)) (fun _ => by fun_prop)
    (fun _ _ _ _ => rfl) fun i _ p hp => by
      have : η p.2 = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      simp only [this, zero_smul]
      exact map_zero _
  -- the added point lies off the tubes
  set q₀ := ψ SphereThree.northPole with hq₀
  have hN : SphereThree.northPole ∉ L.sphereImage := fun ⟨x, _, hx⟩ =>
    toSphereThree_ne_northPole x hx
  have hq₀σ : ∀ i p, σ i p ≠ q₀ := by
    intro i p e
    by_cases hz : p.2 = 0
    · exact g.core_notMem i p.1 ⟨_, hN, e.symm.trans (congrArg (σ i) (Prod.ext rfl hz))⟩
    · obtain ⟨r, b, hr, hp⟩ := exists_polar hz
      rw [← onSolidTorus_tubeCover (g.solid_periodic i) p, show tubeCover p =
        ((tubeCover p).1, (r : ℂ) * (b : ℂ)) from Prod.ext rfl hp,
        g.onSolidTorus_eq i _ b hr] at e
      have hne : ((r : ℂ) * ((tubeCover p).1 : ℂ)) ≠ 0 := by
        simp [hr.ne', Circle.coe_ne_zero]
      exact toSphereThree_ne_northPole _
        (g.exterior_injective (g.tubes.sphereTube_notMem hne) hN e)
  have hσc : ∀ i, Continuous (σ i) := fun i =>
    (hsys.isLocalDiffeomorph i).contMDiff.continuous
  let T : ℝ → Set M := fun R => ⋃ i, σ i '' (Icc 0 1 ×ˢ closedBall 0 R)
  have hTc : ∀ R, IsClosed (T R) := fun R => isClosed_iUnion_of_finite fun i =>
    ((isCompact_Icc.prod (isCompact_closedBall 0 R)).image (hσc i)).isClosed
  have hT : ∀ R q, q ∈ T R ↔ ∃ i p, ‖p.2‖ ≤ R ∧ σ i p = q := fun R q => by
    refine ⟨fun hq => ?_, fun ⟨i, p, hp, hq⟩ => ?_⟩
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hq
      exact ⟨i, p, mem_closedBall_zero_iff.1 hp.2, rfl⟩
    · refine mem_iUnion.2 ⟨i, (Int.fract p.1, p.2),
        ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, mem_closedBall_zero_iff.2 hp⟩, ?_⟩
      have hP : Function.Periodic (fun t => σ i (t, p.2)) 1 := fun t => g.solid_periodic i t p.2
      have h1 := hP.sub_int_mul_eq ⌊p.1⌋ (x := p.1)
      rw [mul_one] at h1
      exact h1.trans hq
  have hq₀T : q₀ ∈ (T 2)ᶜ := fun hq => by
    obtain ⟨i, p, -, e⟩ := (hT 2 q₀).1 hq
    exact hq₀σ i p e
  obtain ⟨w₁, hw₁, hw₁0, hw₁i⟩ :=
    exists_field_linearIndependent_at v ((hTc 2).isOpen_compl.mem_nhds hq₀T)
  let vv : M → E3 := fun q => v q
  let ww : M → E3 := fun q => w₁ q
  let w₀ : M → E3 := fun q => H () q + ww q
  have hw₀ : Continuous fun q => (⟨q, w₀ q⟩ : TangentBundle (𝓡 3) M) := by
    refine continuous_iff_continuousAt.2 fun q => (FiberBundle.continuousAt_totalSpace _ _).2
      ⟨continuousAt_id, ?_⟩
    set e := trivializationAt E3 (TangentSpace (𝓡 3) : M → Type _) q
    have h1 := ((FiberBundle.continuousAt_totalSpace _ _).1
      ((hHc.comp (continuous_const.prodMk continuous_id (f := fun _ => ()))).continuousAt
        (x := q))).2
    have h2 := ((FiberBundle.continuousAt_totalSpace _ _).1 (hw₁.continuousAt (x := q))).2
    refine (h1.add h2).congr ?_
    filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' _)] with y hy
    show (e ⟨y, (H () y : TangentSpace (𝓡 3) y)⟩).2 + (e ⟨y, w₁ y⟩).2 =
      (e ⟨y, (H () y + ww y : E3)⟩).2
    exact ((e.linear ℝ hy).map_add _ _).symm
  have hw₀tube : ∀ i p, ‖p.2‖ ≤ 1 → w₀ (σ i p) =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (0, p.2) := fun i p hp => by
    have h1 : η p.2 = 1 := by
      rw [show η p.2 = max 0 (min 1 (2 - ‖p.2‖)) from rfl, min_eq_left (by linarith),
        max_eq_right zero_le_one]
    have h2 : (ww (σ i p)) = 0 :=
      hw₁0 _ fun h => h ((hT 2 _).2 ⟨i, p, by linarith, rfl⟩)
    show H () (σ i p) + (ww (σ i p)) = _
    rw [h2, add_zero, hH i () p (by linarith)]
    simp [h1]
  have hwq₀ : LinearIndependent ℝ ![(vv q₀), w₀ q₀] := by
    have : H () q₀ = 0 := hHu () q₀ fun i p _ => hq₀σ i p
    rwa [show w₀ q₀ = (ww q₀) by simp [w₀, this]]
  have hindtube : ∀ i p, ‖p.2‖ ≤ 1 → p.2 ≠ 0 →
      LinearIndependent ℝ ![(vv (σ i p)), w₀ (σ i p)] := by
    intro i p hp hz
    rw [hw₀tube i p hp, show vv (σ i p) = _ from hv i p hp, LinearIndependent.pair_iff]
    intro s t hst
    rw [smul_smul, ← map_smul, ← map_smul, ← map_add] at hst
    have h0 := (bijective_differential (g.solid_localDiffeomorph i p) (by simp)).1
      (hst.trans (map_zero _).symm)
    simp [Prod.ext_iff, g.tubes.tubeSign_ne_zero i] at h0
    exact ⟨h0.1, h0.2.resolve_right hz⟩
  -- read in space
  set f := ψ ∘ toSphereThree
  set U := L.imageᶜ ∩ f ⁻¹' (T 1)ᶜ
  have hf : ∀ x ∈ L.imageᶜ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x := fun x hx =>
    g.isLocalDiffeomorphAt_exterior hx
  have hfc : ContinuousOn f L.imageᶜ := fun x hx =>
    (hf x hx).contMDiffAt.continuousAt.continuousWithinAt
  have hU : IsOpen U :=
    hfc.isOpen_inter_preimage L.isCompact_image.isClosed.isOpen_compl (hTc 1).isOpen_compl
  have hemb : IsOpenEmbedding (U.domRestrict f) :=
    g.isOpenEmbedding_spatial.comp (IsOpenEmbedding.of_comp (f := inclusion inter_subset_left)
      L.isCompact_image.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
      hU.isOpenEmbedding_subtypeVal)
  have hrange : ∀ q, q ∉ T 1 → q ≠ q₀ → ∃ x ∈ U, f x = q := by
    intro q hq hq0
    rcases g.cover q with ⟨x, hx, rfl⟩ | ⟨i, t, rfl⟩
    · have hx' : x ≠ SphereThree.northPole := fun e => hq0 (congrArg ψ e)
      obtain ⟨y, rfl⟩ : x ∈ range toSphereThree := range_toSphereThree ▸ hx'
      exact ⟨y, ⟨fun hy => hx ⟨y, hy, rfl⟩, hq⟩, rfl⟩
    · exact absurd ((hT 1 _).2 ⟨i, (t, 0), by simp, rfl⟩) hq
  -- the dependent set is compact in space
  set D := {q | ¬LinearIndependent ℝ ![(vv q), w₀ q]} ∩
    (⋃ i, σ i '' {p | ‖p.2‖ < 1})ᶜ
  have hD : IsCompact D := IsClosed.isCompact
    ((isOpen_setOf_linearIndependent_fields v.continuous_toFun hw₀).isClosed_compl.inter
      (isOpen_iUnion fun i => (hsys.isLocalDiffeomorph i).isLocalHomeomorph.isOpenMap _
        (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl)
  have hDT : ∀ q ∈ D, q ∉ T 1 := by
    intro q hq hq1
    obtain ⟨i, p, hp, rfl⟩ := (hT 1 q).1 hq1
    exact hq.1 (hindtube i p hp fun hz => hq.2 (mem_iUnion.2 ⟨i, p, by simp [hz], rfl⟩))
  have hDU : ∀ q ∈ D, q ∈ f '' U := fun q hq =>
    hrange q (hDT q hq) fun e => hq.1 (e ▸ hwq₀)
  set K := U ∩ f ⁻¹' D
  have hK : IsCompact K := by
    have h1 : IsCompact (U.domRestrict f ⁻¹' D) :=
      hemb.isInducing.isCompact_preimage' hD fun q hq => by
        obtain ⟨x, hx, e⟩ := hDU q hq
        exact ⟨⟨x, hx⟩, e⟩
    have h2 := h1.image continuous_subtype_val
    rwa [show U.domRestrict f ⁻¹' D = Subtype.val ⁻¹' (f ⁻¹' D) from rfl,
      Subtype.image_preimage_coe] at h2
  have hfU : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x := fun x hx => hf x hx.1
  let A : E3 → E3 := pullVector f v
  let B : E3 → E3 := pullVector f fun q => (w₀ q : TangentSpace (𝓡 3) q)
  have hdA : ∀ x ∈ U, differential (𝓡 3) (𝓡 3) f x (A x) = (vv (f x)) :=
    fun x hx => differential_pullVector (hfU x hx)
  have hdB : ∀ x ∈ U, differential (𝓡 3) (𝓡 3) f x (B x) = w₀ (f x) :=
    fun x hx => differential_pullVector (hfU x hx)
  have hinj : ∀ x ∈ U, Injective (differential (𝓡 3) (𝓡 3) f x) := fun x hx =>
    (bijective_differential (hfU x hx) (by simp)).1
  have hpair : ∀ x ∈ U, ∀ a b, LinearIndependent ℝ ![a, b] →
      LinearIndependent ℝ ![differential (𝓡 3) (𝓡 3) f x a,
        differential (𝓡 3) (𝓡 3) f x b] := by
    intro x hx a b hab
    rw [LinearIndependent.pair_iff] at hab ⊢
    intro s t hst
    rw [← map_smul, ← map_smul, ← map_add] at hst
    exact hab s t (hinj x hx (hst.trans (map_zero _).symm))
  have hA0 : ∀ x ∈ U, A x ≠ 0 := fun x hx e =>
    v.ne_zero (f x) (by
      show vv (f x) = 0
      rw [← hdA x hx, e]; exact map_zero _)
  have hind : ∀ x ∈ U, x ∉ K → LinearIndependent ℝ ![A x, B x] := by
    intro x hx hxK
    have h : LinearIndependent ℝ ![(vv (f x)), w₀ (f x)] := by
      refine not_not.1 fun hn => hxK ⟨hx, hn, fun hm => hx.2 ?_⟩
      obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 hm
      exact (hT 1 _).2 ⟨i, p, le_of_lt hp, e⟩
    rw [← hdA x hx, ← hdB x hx, LinearIndependent.pair_iff] at h
    exact LinearIndependent.pair_iff.2 fun s t hst => h s t (by
      rw [← map_smul, ← map_smul, ← map_add, hst, map_zero])
  obtain ⟨K', A', B', C, hK', hK'U, hA'K, hB'K, hA'c, hB'c, hseg, hCK, hCind, hC0⟩ :=
    exists_transverseLocus hU
      (fun x hx => (continuousAt_pullVector (hfU x hx) v.continuous_toFun).continuousWithinAt)
      (fun x hx => (continuousAt_pullVector (hfU x hx) hw₀).continuousWithinAt) hA0 hK
      inter_subset_left hind
  -- back on the manifold
  let As : unitInterval → E3 → E3 := fun s x => (1 - (s : ℝ)) • A x + (s : ℝ) • A' x
  obtain ⟨V, hVc, hVf, hVout⟩ := exists_field_replace hU hfU hemb v.continuous_toFun hK' hK'U As
    (by
      have hA : ContinuousOn A U := fun x hx =>
        (continuousAt_pullVector (hfU x hx) v.continuous_toFun).continuousWithinAt
      have h1 : ContinuousOn (fun q : unitInterval × E3 => A q.2) (univ ×ˢ U) :=
        hA.comp continuous_snd.continuousOn fun q hq => hq.2
      have h2 : ContinuousOn (fun q : unitInterval × E3 => A' q.2) (univ ×ˢ U) :=
        hA'c.comp continuous_snd.continuousOn fun q hq => hq.2
      have hs : Continuous fun q : unitInterval × E3 => (q.1 : ℝ) := by fun_prop
      exact ((continuous_const.sub hs).continuousOn.smul h1).add (hs.continuousOn.smul h2))
    fun s x hx hxK => by
      rw [show As s x = A x by simp only [As, hA'K hxK]; module]
      exact hdA x hx
  obtain ⟨Wf, hWc, hWf, hWout⟩ := exists_field_replace (X := Unit) hU hfU hemb hw₀ hK' hK'U
    (fun _ => B') (hB'c.comp continuous_snd.continuousOn fun q hq => hq.2) fun _ x hx hxK => by
      rw [hB'K hxK]
      exact hdB x hx
  have hV0 : ∀ s q, V s q ≠ 0 := by
    intro s q
    by_cases hq : q ∈ f '' K'
    · obtain ⟨x, hx, rfl⟩ := hq
      rw [hVf s x (hK'U hx)]
      exact fun e => hseg x (hK'U hx) s s.2 (hinj x (hK'U hx) (e.trans (map_zero _).symm))
    · rw [hVout s q hq]
      exact v.ne_zero q
  let v' : NonsingularVectorField 3 M :=
    ⟨fun q => V 1 q, hVc.comp (continuous_const.prodMk continuous_id), hV0 1⟩
  have hhv' : AreHomotopicOn univ v v' := by
    refine ⟨fun s x => V s x,
      hVc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)),
      fun s x => hV0 s x, fun x => ?_, fun x => rfl⟩
    show V 0 x.1 = (vv x.1)
    by_cases hq : x.1 ∈ f '' K'
    · obtain ⟨y, hy, e⟩ := hq
      rw [← e, hVf 0 y (hK'U hy), show As 0 y = A y by simp [As]]
      exact hdA y (hK'U hy)
    · exact hVout 0 x hq
  have hfK : ∀ q ∈ f '' K', q ∉ T 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hK'U hx).2
  have htube : ∀ i p, ‖p.2‖ ≤ 1 → σ i p ∉ f '' K' := fun i p hp h =>
    hfK _ h ((hT 1 _).2 ⟨i, p, hp, rfl⟩)
  have hC : ∀ j t, C.curve j t ∈ U := fun j t => hK'U (hCK (mem_iUnion.2 ⟨j, t, rfl⟩))
  have hCL : ∀ i j, AreDisjointLoops (C.curve j) (L.curve i) := fun i j =>
    ⟨(C.smooth j).of_le (by simp), (L.smooth i).of_le (by simp), C.periodic j, L.periodic i,
      fun s t e => (hC j s).1 (mem_iUnion.2 ⟨i, t, e.symm⟩)⟩
  obtain ⟨p₀⟩ : Nonempty M := inferInstance
  refine ⟨L.locusCharge C hCL, g, v', fun q => (Wf () q : TangentSpace (𝓡 3) q), C, hCL,
    ⟨p₀, (hhv.trans hhv').mono (subset_univ _)⟩,
    ⟨hWc.comp (continuous_const.prodMk continuous_id), fun i p hp => ?_, fun i p hp => ?_,
      fun j t => (hC j t).1, fun j t => ?_, fun q h1 h2 => ?_, fun j t => ?_⟩, fun i => rfl⟩
  · show V 1 (σ i p) = _
    rw [hVout 1 _ (htube i p hp.le)]
    exact hv i p hp.le
  · show Wf () (σ i p) = _
    rw [hWout () _ (htube i p hp.le)]
    exact hw₀tube i p hp.le
  · show Wf () (f (C.curve j t)) = 0
    rw [hWf () _ (hC j t), (hC0 j t).1, map_zero]
  · show LinearIndependent ℝ ![V 1 q, Wf () q]
    by_cases hq : q ∈ f '' K'
    · obtain ⟨x, hx, rfl⟩ := hq
      rw [hVf 1 x (hK'U hx), hWf () x (hK'U hx), show As 1 x = A' x by simp [As]]
      refine hpair x (hK'U hx) _ _ (hCind x (hK'U hx) fun hxC => ?_)
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hxC
      exact h2 j t rfl
    · rw [show V 1 q = vv q from hVout 1 q hq, show Wf () q = w₀ q from hWout () q hq]
      by_cases hqT : q ∈ T 1
      · obtain ⟨i, p, hp, rfl⟩ := (hT 1 q).1 hqT
        exact hindtube i p hp fun hz => h1 i p.1 (congrArg (σ i) (Prod.ext rfl hz))
      · by_cases hq0 : q = q₀
        · exact hq0 ▸ hwq₀
        · obtain ⟨x, hx, rfl⟩ := hrange q hqT hq0
          have hxK' : x ∉ K' := fun h => hq ⟨x, h, rfl⟩
          rw [← hdA x hx, ← hdB x hx, show A x = A' x from (hA'K hxK').symm,
            show B x = B' x from (hB'K hxK').symm]
          exact hpair x hx _ _ (hCind x hx fun h => hxK' (hCK h))
  · refine ⟨A' (C.curve j t), B', ?_, ?_, (hC0 j t).2.1, (hC0 j t).2.2⟩
    · show _ = V 1 (f (C.curve j t))
      rw [hVf 1 _ (hC j t), show As 1 (C.curve j t) = A' (C.curve j t) by simp [As]]
    · exact eventually_of_mem (hU.mem_nhds (hC j t)) fun y hy => (hWf () y hy).symm

end Link.IsSurgeryGluing

end Canon

end
