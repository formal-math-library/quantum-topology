/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.StatedSummand
import Canon.Lemmas.Skein.SLnCut.FramedPoints
import Canon.Lemmas.Skein.SLnCut.Diffeotopy
import Canon.Skein.SLn.Stated

/-!
# The part of a web over a summand of the surface

Let `j : S₁ → S` be the inclusion of a summand of a surface (`Skein.IsSummand`).  A circle or an
edge of a web lies over the summand or over its complement, so the preimages of the oriented
framed points, the vertices and the end points of a web form a web of `S₁`, its part.  Isotopic
webs have isotopic parts, the part of a stack is a stack of the parts, and a relation of the
`SLₙ` skein theory is a relation between the parts over the summand in which its picture lies,
while over any other summand the parts of all its webs coincide.

## Main statements

* `Skein.IsSummand.exists_webPart`, `Skein.IsSummand.webPart`: the part of a web.
* `Skein.IsSummand.webPart_isotopic`, `Skein.IsSummand.isStack_webPart`.
* `Skein.IsSummand.mapDomain_mem_relators`: the relators.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

namespace IsSummand

variable {o₁ : Manifold.Orientation I S₁} {o : Manifold.Orientation I S} {j : S₁ → S}
  {r : S → S₁} {n nC nE k k' : ℕ}

/-- Retracting a pair of tangent vectors of the summand gives it back. -/
theorem tangentPairMap_retraction (h : IsSummand o₁ o j r)
    (x : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S₁ × ℝ)) :
    tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) (Prod.map r (id : ℝ → ℝ))
      (tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) (Prod.map j (id : ℝ → ℝ)) x) = x := by
  obtain ⟨p, v, w⟩ := x
  have hJ : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map j (id : ℝ → ℝ)) p :=
    (h.contMDiff.prodMap contMDiff_id).mdifferentiableAt (by simp)
  have hR : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map r (id : ℝ → ℝ))
      (Prod.map j (id : ℝ → ℝ) p) :=
    h.contMDiff_retraction_prodMap.mdifferentiableAt (by simp)
  have hc := mfderiv_comp p hR hJ
  rw [show Prod.map r (id : ℝ → ℝ) ∘ Prod.map j (id : ℝ → ℝ) = id from funext h.retraction_prodMap,
    mfderiv_id] at hc
  exact tangentPair_ext (h.retraction_prodMap p)
    (congrArg (fun L : E × ℝ →L[ℝ] E × ℝ => L v) hc).symm
    (congrArg (fun L : E × ℝ →L[ℝ] E × ℝ => L w) hc).symm

/-- Including a pair of tangent vectors retracted from over the summand gives it back. -/
theorem tangentPairMap_inclusion (h : IsSummand o₁ o j r)
    {y : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hy : y.1 ∈ range (Prod.map j (id : ℝ → ℝ))) :
    tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) (Prod.map j (id : ℝ → ℝ))
      (tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) (Prod.map r (id : ℝ → ℝ)) y) = y := by
  obtain ⟨q, v, w⟩ := y
  have hR : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map r (id : ℝ → ℝ)) q :=
    h.contMDiff_retraction_prodMap.mdifferentiableAt (by simp)
  have hJ : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map j (id : ℝ → ℝ))
      (Prod.map r (id : ℝ → ℝ) q) :=
    (h.contMDiff.prodMap contMDiff_id).mdifferentiableAt (by simp)
  have hc := mfderiv_comp q hJ hR
  have he : Prod.map j (id : ℝ → ℝ) ∘ Prod.map r (id : ℝ → ℝ) =ᶠ[𝓝 q] id :=
    Filter.eventuallyEq_of_mem (h.isClopen_range_prodMap.2.mem_nhds hy) fun z hz =>
      h.prodMap_retraction hz
  rw [he.mfderiv_eq, mfderiv_id] at hc
  exact tangentPair_ext (h.prodMap_retraction hy)
    (congrArg (fun L : E × ℝ →L[ℝ] E × ℝ => L v) hc).symm
    (congrArg (fun L : E × ℝ →L[ℝ] E × ℝ => L w) hc).symm

/-- The differential of the thickened retraction over the summand is injective. -/
theorem injective_mfderiv_retraction (h : IsSummand o₁ o j r) {q : S × ℝ}
    (hq : q ∈ range (Prod.map j (id : ℝ → ℝ))) :
    Injective (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map r (id : ℝ → ℝ)) q) := by
  intro v v' hv
  have h1 := h.tangentPairMap_inclusion (y := ⟨q, v, v⟩) hq
  have h2 := h.tangentPairMap_inclusion (y := ⟨q, v', v'⟩) hq
  have h3 : tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) (Prod.map r (id : ℝ → ℝ))
      (⟨q, v, v⟩ : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) =
      tangentPairMap (Prod.map r (id : ℝ → ℝ)) ⟨q, v', v'⟩ := tangentPair_ext rfl hv hv
  rw [h3, h2] at h1
  exact (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h1).2)).symm

/-- The image under the thickened retraction of a path of tangent vectors. -/
def retractCurve (r : S → S₁) (F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S₁ × ℝ) :=
  fun t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map r (id : ℝ → ℝ)) (F t)

variable {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set ℝ}

/-- The velocity of a retracted framed curve. -/
theorem curveVelocity_retractCurve (h : IsSummand o₁ o j r) (hs : UniqueDiffOn ℝ s)
    (hF : IsFramedCurve F s) {t : ℝ} (ht : t ∈ s) :
    @Eq (E × ℝ) (curveVelocity (retractCurve r F) s t)
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map r (id : ℝ → ℝ)) (F t).proj
        (curveVelocity F s t)) :=
  curveVelocity_comp_map (fun _ => h.contMDiff_retraction_prodMap.mdifferentiableAt (by simp))
    (hs t ht) ht ((hF.1 t ht).mdifferentiableWithinAt (by simp)) fun _ _ => rfl

/-- A framed curve over the summand retracts to a framed curve. -/
theorem isFramedCurve_retractCurve (h : IsSummand o₁ o j r) (hs : UniqueDiffOn ℝ s)
    (hF : IsFramedCurve F s) (hmem : ∀ t ∈ s, (F t).proj ∈ range (Prod.map j (id : ℝ → ℝ))) :
    IsFramedCurve (retractCurve r F) s := by
  refine ⟨h.contMDiff_retraction_prodMap.comp_contMDiffOn hF.1,
    (h.contMDiff_retraction_prodMap.continuous_tangentMap (by simp)).comp_continuousOn hF.2.1,
    fun t ht => ?_⟩
  refine LinearIndependent.pair_iff.2 fun a b hab =>
    LinearIndependent.pair_iff.1 (hF.2.2 t ht) a b (h.injective_mfderiv_retraction (hmem t ht) ?_)
  rw [map_zero, map_add, map_smul, map_smul]
  refine Eq.trans ?_ hab
  exact congrArg₂ (fun x y : E × ℝ => a • x + b • y)
    (h.curveVelocity_retractCurve hs hF ht).symm rfl

/-- The framed points of a retracted curve over the summand are the preimage. -/
theorem framedPoints_retractCurve (h : IsSummand o₁ o j r) (hs : UniqueDiffOn ℝ s)
    (hF : IsFramedCurve F s) (hmem : ∀ t ∈ s, (F t).proj ∈ range (Prod.map j (id : ℝ → ℝ))) :
    framedPoints (retractCurve r F) s =
      tangentPairMap (Prod.map j (id : ℝ → ℝ)) ⁻¹' framedPoints F s := by
  have key : ∀ t ∈ s, ∀ a b d : ℝ,
      tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) (Prod.map r (id : ℝ → ℝ))
        ⟨(F t).proj, a • curveVelocity F s t, b • (F t).2 + d • curveVelocity F s t⟩ =
      ⟨(retractCurve r F t).proj, a • curveVelocity (retractCurve r F) s t,
        b • (retractCurve r F t).2 + d • curveVelocity (retractCurve r F) s t⟩ := fun t ht =>
    tangentPairMap_framed rfl (h.curveVelocity_retractCurve hs hF ht)
  ext x
  constructor
  · rintro ⟨t, ht, a, b, d, ha, hb, rfl⟩
    refine ⟨t, ht, a, b, d, ha, hb, ?_⟩
    rw [← key t ht a b d]
    exact h.tangentPairMap_inclusion (hmem t ht)
  · rintro ⟨t, ht, a, b, d, ha, hb, hx⟩
    refine ⟨t, ht, a, b, d, ha, hb, ?_⟩
    rw [← key t ht a b d, ← hx, h.tangentPairMap_retraction]

omit [IsManifold I ∞ S₁] [IsManifold I ∞ S] in
/-- Preimages of ends over the summand. -/
theorem endFrame_retractCurve_proj (eE : Fin k' → Fin nE) (x : Fin k' × Bool) :
    (endFrame (fun i => retractCurve r (e (eE i))) x).proj =
      Prod.map r (id : ℝ → ℝ) (endFrame e (eE x.1, x.2)).proj :=
  rfl

/-- **The circles and edges over a summand form a web.** -/
theorem isWebParam_retract (h : IsSummand o₁ o j r) (hw : IsWebParam n c e)
    {eC : Fin k → Fin nC} {eE : Fin k' → Fin nE} (heC : Injective eC) (heE : Injective eE)
    (hmC : ∀ i t, (c (eC i) t).proj ∈ range (Prod.map j (id : ℝ → ℝ)))
    (hmE : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (e (eE i) t).proj ∈ range (Prod.map j (id : ℝ → ℝ)))
    (hsE : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (e i t).proj ∈ range (Prod.map j (id : ℝ → ℝ)) →
      ∃ l, eE l = i) :
    IsWebParam n (fun i => retractCurve r (c (eC i))) (fun i => retractCurve r (e (eE i))) := by
  obtain ⟨hc, he, hcc, hce, hee, hbd, hht, hv⟩ := hw
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hend : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have hback : ∀ {p : S × ℝ}, p ∈ range (Prod.map j (id : ℝ → ℝ)) → j (r p.1) = p.1 := fun hp =>
    congrArg Prod.fst (h.prodMap_retraction hp)
  have hbdy : ∀ {p : S × ℝ}, p ∈ range (Prod.map j (id : ℝ → ℝ)) →
      (r p.1 ∈ I.boundary S₁ ↔ p.1 ∈ I.boundary S) := fun hp => by
    rw [← h.mem_boundary_iff, hback hp]
  have hint : ∀ {p : S × ℝ}, p ∈ range (Prod.map j (id : ℝ → ℝ)) →
      (r p.1 ∈ I.interior S₁ ↔ p.1 ∈ I.interior S) := fun hp => by
    rw [← I.compl_boundary, ← I.compl_boundary, mem_compl_iff, mem_compl_iff, hbdy hp]
  have hinj : ∀ {p q : S × ℝ}, p ∈ range (Prod.map j (id : ℝ → ℝ)) →
      q ∈ range (Prod.map j (id : ℝ → ℝ)) →
      Prod.map r (id : ℝ → ℝ) p = Prod.map r (id : ℝ → ℝ) q → p = q := fun hp hq he => by
    rw [← h.prodMap_retraction hp, ← h.prodMap_retraction hq, he]
  have hm : ∀ x : Fin k' × Bool, (endFrame e (eE x.1, x.2)).proj ∈
      range (Prod.map j (id : ℝ → ℝ)) := fun x => hmE x.1 _ (hend x.2)
  refine ⟨fun i => ⟨h.isFramedCurve_retractCurve uniqueDiffOn_univ (hc _).1 fun t _ => hmC i t,
      fun t => by simp only [retractCurve, (hc (eC i)).2.1 t],
      fun t => (hint (hmC i t)).2 ((hc _).2.2 t)⟩,
    fun i => ⟨h.isFramedCurve_retractCurve hI (he _).1 (hmE i),
      fun t ht => (hint (hmE i t (Ioo_subset_Icc_self ht))).2 ((he _).2 t ht)⟩,
    fun i i' t t' heq => (hcc _ _ t t' (hinj (hmC i t) (hmC i' t') heq)).imp_left (@heC i i'),
    fun i i' t t' ht' heq => hce _ _ t t' ht' (hinj (hmC i t) (hmE i' t' ht') heq),
    fun i i' t ht t' ht' heq => ?_, fun x hx => ?_, fun x y hx hy h1 h2 => ?_, fun x hx => ?_⟩
  · rcases hee _ _ t ht t' ht' (hinj (hmE i t ht) (hmE i' t' ht') heq) with h' | h'
    · exact Or.inl ⟨heE h'.1, h'.2⟩
    · exact Or.inr ⟨h'.1, h'.2.1, (hint (hmE i t ht)).2 h'.2.2⟩
  · obtain ⟨ρ, hρ, hv'⟩ := hbd (eE x.1, x.2) ((hbdy (hm x)).1 hx)
    refine ⟨ρ, hρ, ?_⟩
    show mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map r (id : ℝ → ℝ))
      (endFrame e (eE x.1, x.2)).proj (endFraming e (eE x.1, x.2)) = _
    rw [hv', mfderiv_prodMap (h.contMDiff_retraction.mdifferentiableAt (by simp))
      mdifferentiableAt_id, mfderiv_id]
    exact Prod.ext (map_zero (mfderiv I I r (endFrame e (eE x.1, x.2)).proj.1)) rfl
  · have := hht (eE x.1, x.2) (eE y.1, y.2) ((hbdy (hm x)).1 hx) ((hbdy (hm y)).1 hy) ?_ h2
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 this
      exact Prod.ext (heE e1) e2
    · rw [← hback (hm x), ← hback (hm y),
        connectedComponentIn_image_of_isClopen_range h.isInducing h.isClopen_range,
        connectedComponentIn_image_of_isClopen_range h.isInducing h.isClopen_range,
        h.preimage_boundary]
      exact congrArg (j '' ·) h1
  · obtain ⟨hcard, hall⟩ := hv (eE x.1, x.2) ((hint (hm x)).1 hx)
    have hiff : ∀ y : Fin k' × Bool,
        (endFrame (fun i => retractCurve r (e (eE i))) y).proj =
          (endFrame (fun i => retractCurve r (e (eE i))) x).proj ↔
        (endFrame e (eE y.1, y.2)).proj = (endFrame e (eE x.1, x.2)).proj := fun y =>
      ⟨fun h' => hinj (hm y) (hm x) h', fun h' => congrArg (Prod.map r (id : ℝ → ℝ)) h'⟩
    refine ⟨?_, fun y hy => ?_⟩
    · rw [← hcard]
      refine Set.ncard_congr (fun y _ => (eE y.1, y.2)) (fun y hy => (hiff y).1 hy)
        (fun y y' _ _ hyy => Prod.ext (heE (Prod.ext_iff.1 hyy).1) (Prod.ext_iff.1 hyy).2)
        fun z hz => ?_
      obtain ⟨l, hl⟩ := hsE z.1 _ (hend z.2) (by
        show (endFrame e z).proj ∈ _
        rw [show (endFrame e z).proj = _ from hz]
        exact hm x)
      exact ⟨(l, z.2), (hiff _).2 (by rw [show (eE l, z.2) = z from Prod.ext hl rfl]; exact hz),
        Prod.ext hl rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hall _ ((hiff y).1 hy)
      refine ⟨h1, congrArg (tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
        (Prod.map r (id : ℝ → ℝ))) h2, ?_⟩
      rcases h3 with h4 | h4
      · exact Or.inl (Prod.ext (heE (Prod.ext_iff.1 h4).1) (Prod.ext_iff.1 h4).2)
      refine Or.inr fun a ρ ha heq => h4 a ρ ha (h.injective_mfderiv_retraction (hm x) ?_)
      refine Eq.trans ?_
        ((map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))).symm
      have e1 := h.curveVelocity_retractCurve hI (he (eE y.1)).1 (hend y.2)
      have e2 := h.curveVelocity_retractCurve hI (he (eE x.1)).1 (hend x.2)
      have e3 : (endFrame e (eE y.1, y.2)).proj = (endFrame e (eE x.1, x.2)).proj := (hiff y).1 hy
      refine Eq.trans ?_ ((heq :).trans (congrArg (fun v : E × ℝ => a • v + ρ • _) e2))
      rw [← e3]
      exact e1.symm

/-- The oriented framed points of the circles and edges over a summand are the preimage. -/
theorem webFrames_retract (h : IsSummand o₁ o j r) (hw : IsWebParam n c e)
    {eC : Fin k → Fin nC} {eE : Fin k' → Fin nE}
    (hmC : ∀ i t, (c (eC i) t).proj ∈ range (Prod.map j (id : ℝ → ℝ)))
    (hmE : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (e (eE i) t).proj ∈ range (Prod.map j (id : ℝ → ℝ)))
    (hsC : ∀ i t, (c i t).proj ∈ range (Prod.map j (id : ℝ → ℝ)) → ∃ l, eC l = i)
    (hsE : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (e i t).proj ∈ range (Prod.map j (id : ℝ → ℝ)) →
      ∃ l, eE l = i) :
    webFrames (fun i => retractCurve r (c (eC i))) (fun i => retractCurve r (e (eE i))) =
      tangentPairMap (Prod.map j (id : ℝ → ℝ)) ⁻¹' webFrames c e := by
  have hCp : ∀ i, framedPoints (retractCurve r (c (eC i))) univ =
      tangentPairMap (Prod.map j (id : ℝ → ℝ)) ⁻¹' framedPoints (c (eC i)) univ := fun i =>
    h.framedPoints_retractCurve uniqueDiffOn_univ (hw.1 _).1 fun t _ => hmC i t
  have hEp : ∀ i, framedPoints (retractCurve r (e (eE i))) (Icc 0 1) =
      tangentPairMap (Prod.map j (id : ℝ → ℝ)) ⁻¹' framedPoints (e (eE i)) (Icc 0 1) := fun i =>
    h.framedPoints_retractCurve (uniqueDiffOn_Icc zero_lt_one) (hw.2.1 _).1 (hmE i)
  ext x
  simp only [webFrames, mem_preimage, mem_union, mem_iUnion, hCp, hEp]
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact Or.inl ⟨_, hi⟩
    · exact Or.inr ⟨_, hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · obtain ⟨t, -, a, b, d, -, -, hx⟩ := id hi
      obtain ⟨l, rfl⟩ := hsC i t ⟨x.1, congrArg Sigma.fst hx⟩
      exact Or.inl ⟨l, hi⟩
    · obtain ⟨t, ht, a, b, d, -, -, hx⟩ := id hi
      obtain ⟨l, rfl⟩ := hsE i t ht ⟨x.1, congrArg Sigma.fst hx⟩
      exact Or.inr ⟨l, hi⟩

/-- The vertices and the end points over a summand are the preimages. -/
theorem webVertices_webStates_retract (h : IsSummand o₁ o j r) {eE : Fin k' → Fin nE}
    (hmE : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (e (eE i) t).proj ∈ range (Prod.map j (id : ℝ → ℝ)))
    (hsE : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (e i t).proj ∈ range (Prod.map j (id : ℝ → ℝ)) →
      ∃ l, eE l = i) (st : Fin nE → Bool → Fin n) :
    webVertices (fun i => retractCurve r (e (eE i))) =
        Prod.map j (id : ℝ → ℝ) ⁻¹' webVertices e ∧
      webStates (fun i => retractCurve r (e (eE i))) (fun i => st (eE i)) =
        fun l => Prod.map j (id : ℝ → ℝ) ⁻¹' webStates e st l := by
  have hend : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have hfrom : ∀ (p : S₁ × ℝ) (x : Fin nE × Bool),
      (endFrame e x).proj = Prod.map j (id : ℝ → ℝ) p → ∃ y : Fin k' × Bool,
        (endFrame (fun i => retractCurve r (e (eE i))) y).proj = p ∧ eE y.1 = x.1 ∧ y.2 = x.2 := by
    intro p x hx
    obtain ⟨l, hl⟩ := hsE x.1 _ (hend x.2) ⟨p, hx.symm⟩
    refine ⟨(l, x.2), ?_, hl, rfl⟩
    rw [endFrame_retractCurve_proj, show (eE l, x.2) = x from Prod.ext hl rfl, hx,
      h.retraction_prodMap]
  have hto : ∀ y : Fin k' × Bool, Prod.map j (id : ℝ → ℝ)
      (endFrame (fun i => retractCurve r (e (eE i))) y).proj = (endFrame e (eE y.1, y.2)).proj :=
    fun y => h.prodMap_retraction (hmE y.1 _ (hend y.2))
  have hintr : ∀ p : S₁ × ℝ, (Prod.map j (id : ℝ → ℝ) p).1 ∈ I.interior S ↔
      p.1 ∈ I.interior S₁ := fun p => by
    rw [← I.compl_boundary, ← I.compl_boundary, mem_compl_iff, mem_compl_iff, Prod.map_fst,
      h.mem_boundary_iff]
  refine ⟨?_, funext fun l => ?_⟩
  · ext p
    constructor
    · rintro ⟨hp, y, rfl⟩
      exact ⟨(hintr _).2 hp, (eE y.1, y.2), (hto y).symm⟩
    · rintro ⟨hp, x, hx⟩
      obtain ⟨y, hy, -, -⟩ := hfrom p x hx
      exact ⟨(hintr p).1 hp, y, hy⟩
  · ext p
    constructor
    · rintro ⟨hp, y, rfl, hl⟩
      exact ⟨h.mem_boundary_iff.2 hp, (eE y.1, y.2), (hto y).symm, hl⟩
    · rintro ⟨hp, x, hx, hl⟩
      obtain ⟨y, hy, h1, h2⟩ := hfrom p x hx
      exact ⟨h.mem_boundary_iff.1 hp, y, hy, by show st (eE y.1) y.2 = l; rw [h1, h2]; exact hl⟩

/-- A web has a part over a summand. -/
theorem exists_webPart (h : IsSummand o₁ o j r) (W : FramedWeb I S n) :
    ∃ W₁ : FramedWeb I S₁ n,
      W₁.frames = tangentPairMap (Prod.map j (id : ℝ → ℝ)) ⁻¹' W.frames ∧
      W₁.vertices = Prod.map j (id : ℝ → ℝ) ⁻¹' W.vertices ∧
      W₁.states = fun l => Prod.map j (id : ℝ → ℝ) ⁻¹' W.states l := by
  obtain ⟨nC, nE, c, e, st, hw, hf, hv, hs⟩ := W.exists_param
  obtain ⟨k, eC, heC, hmC, hsC⟩ := exists_enumeration_of_isClopen
    (g := fun i t => (c i t).proj)
    (fun i => (contMDiffOn_univ.1 (hw.1 i).1.1).continuous) h.isClopen_range_prodMap
  obtain ⟨k', eE, heE, hmE, hsE⟩ := exists_enumeration_of_isClopen_on
    (g := fun i t => (e i t).proj) isPreconnected_Icc
    (fun i => (hw.2.1 i).1.1.continuousOn) h.isClopen_range_prodMap
  refine ⟨⟨_, _, _, k, k', _, _, fun i => st (eE i),
    h.isWebParam_retract hw heC heE hmC hmE hsE, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · rw [hf]
    exact h.webFrames_retract hw hmC hmE hsC hsE
  · rw [hv]
    exact (h.webVertices_webStates_retract hmE hsE st).1
  · rw [hs]
    exact (h.webVertices_webStates_retract hmE hsE st).2

/-- The part of a web over a summand. -/
def webPart (h : IsSummand o₁ o j r) (W : FramedWeb I S n) : FramedWeb I S₁ n :=
  (h.exists_webPart W).choose

/-- The framed points of a part are the preimage of those of the web. -/
theorem webPart_frames (h : IsSummand o₁ o j r) (W : FramedWeb I S n) :
    (h.webPart W).frames = tangentPairMap (Prod.map j (id : ℝ → ℝ)) ⁻¹' W.frames :=
  (h.exists_webPart W).choose_spec.1

/-- The vertices of a part are the preimage of those of the web. -/
theorem webPart_vertices (h : IsSummand o₁ o j r) (W : FramedWeb I S n) :
    (h.webPart W).vertices = Prod.map j (id : ℝ → ℝ) ⁻¹' W.vertices :=
  (h.exists_webPart W).choose_spec.2.1

/-- The points of each state of a part are the preimage of those of the web. -/
theorem webPart_states (h : IsSummand o₁ o j r) (W : FramedWeb I S n) (l : Fin n) :
    (h.webPart W).states l = Prod.map j (id : ℝ → ℝ) ⁻¹' W.states l :=
  congrFun (h.exists_webPart W).choose_spec.2.2 l

/-- The points of the part are the preimage of the points. -/
theorem webPart_carrier (h : IsSummand o₁ o j r) (W : FramedWeb I S n) :
    (h.webPart W).carrier = Prod.map j (id : ℝ → ℝ) ⁻¹' W.carrier := by
  rw [FramedWeb.carrier, FramedWeb.carrier, h.webPart_frames]
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, rfl⟩
  · rintro ⟨y, hy, hp⟩
    refine ⟨tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) (Prod.map r (id : ℝ → ℝ)) y, ?_, ?_⟩
    · rw [mem_preimage, h.tangentPairMap_inclusion ⟨p, hp.symm⟩]
      exact hy
    · show Prod.map r (id : ℝ → ℝ) y.1 = p
      rw [hp, h.retraction_prodMap]

/-- The part of the empty web is empty. -/
theorem webPart_empty (h : IsSummand o₁ o j r) : h.webPart (∅ : FramedWeb I S n) = ∅ :=
  FramedWeb.ext ((h.webPart_frames _).trans preimage_empty)
    ((h.webPart_vertices _).trans preimage_empty)
    (funext fun l => (h.webPart_states _ l).trans preimage_empty)

/-- One step of an isotopy gives one step between the parts. -/
theorem webPart_deformation (h : IsSummand o₁ o j r) {W W' : FramedWeb I S n}
    (hW : W.Deformation W') : (h.webPart W).Deformation (h.webPart W') := by
  obtain ⟨nC, nE, c, e, st, hc, he, hce, hf, hv, hs, hf', hv', hs'⟩ := hW
  obtain ⟨k, eC, heC, hmC, hsC⟩ := exists_enumeration_of_isClopen
    (g := fun i (p : ℝ × ℝ) => (c p.1 i p.2).proj) (fun i => (hc i).1.continuous)
    h.isClopen_range_prodMap
  obtain ⟨k', eE, heE, hmE, hsE⟩ := exists_enumeration_of_isClopen_on
    (g := fun i (p : ℝ × ℝ) => (e p.1 i p.2).proj) (isPreconnected_univ.prod isPreconnected_Icc)
    (fun i => (he i).1.continuousOn) h.isClopen_range_prodMap
  have mC : ∀ u i t, (c u (eC i) t).proj ∈ range (Prod.map j (id : ℝ → ℝ)) := fun u i t =>
    hmC i (u, t)
  have mE : ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1,
      (e u (eE i) t).proj ∈ range (Prod.map j (id : ℝ → ℝ)) := fun u i t ht =>
    hmE i (u, t) ⟨mem_univ u, ht⟩
  have sC : ∀ u i t, (c u i t).proj ∈ range (Prod.map j (id : ℝ → ℝ)) → ∃ l, eC l = i :=
    fun u i t => hsC i (u, t)
  have sE : ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, (e u i t).proj ∈ range (Prod.map j (id : ℝ → ℝ)) →
      ∃ l, eE l = i := fun u i t ht => hsE i (u, t) ⟨mem_univ u, ht⟩
  have hT := h.contMDiff_retraction_prodMap.continuous_tangentMap (by simp)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨k, k', fun u i => retractCurve r (c u (eC i)), fun u i => retractCurve r (e u (eE i)),
    fun i => st (eE i),
    fun i => ⟨h.contMDiff_retraction_prodMap.comp (hc _).1, hT.comp (hc _).2⟩,
    fun i => ⟨h.contMDiff_retraction_prodMap.comp_contMDiffOn (he _).1,
      hT.comp_continuousOn (he _).2⟩,
    fun u hu => h.isWebParam_retract (hce u hu) heC heE (mC u) (mE u) (sE u), ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [h.webPart_frames, hf, h.webFrames_retract (hce 0 h0) (mC 0) (mE 0) (sC 0) (sE 0)]
  · rw [h.webPart_vertices, hv, (h.webVertices_webStates_retract (mE 0) (sE 0) st).1]
  · rw [(h.webVertices_webStates_retract (mE 0) (sE 0) st).2, ← hs]
    exact funext (h.webPart_states W)
  · rw [h.webPart_frames, hf', h.webFrames_retract (hce 1 h1) (mC 1) (mE 1) (sC 1) (sE 1)]
  · rw [h.webPart_vertices, hv', (h.webVertices_webStates_retract (mE 1) (sE 1) st).1]
  · rw [(h.webVertices_webStates_retract (mE 1) (sE 1) st).2, ← hs']
    exact funext (h.webPart_states W')

/-- **Isotopic webs have isotopic parts.** -/
theorem webPart_isotopic (h : IsSummand o₁ o j r) {W W' : FramedWeb I S n}
    (hW : W.Isotopic W') : (h.webPart W).Isotopic (h.webPart W') := by
  induction hW with
  | rel W W' hd => exact .rel _ _ (h.webPart_deformation hd)
  | refl W => exact .refl _
  | symm W W' _ ih => exact .symm _ _ ih
  | trans W W' W'' _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- **The part of a stack is a stack of the parts.** -/
theorem isStack_webPart (h : IsSummand o₁ o j r) {W₁ W₂ W : FramedWeb I S n}
    (hW : FramedWeb.IsStack W₁ W₂ W) :
    FramedWeb.IsStack (h.webPart W₁) (h.webPart W₂) (h.webPart W) := by
  obtain ⟨U₁, U₂, h₁, h₂, hU₁, hU₂, hf, hv, hs⟩ := hW
  refine ⟨h.webPart U₁, h.webPart U₂, h.webPart_isotopic h₁, h.webPart_isotopic h₂, fun z hz => ?_,
    fun z hz => ?_, ?_, ?_, fun l => ?_⟩
  · rw [h.webPart_carrier] at hz
    exact hU₁ _ hz
  · rw [h.webPart_carrier] at hz
    exact hU₂ _ hz
  · rw [h.webPart_frames, h.webPart_frames, h.webPart_frames, hf, preimage_union]
  · rw [h.webPart_vertices, h.webPart_vertices, h.webPart_vertices, hv, preimage_union]
  · rw [h.webPart_states, h.webPart_states, h.webPart_states, hs l, preimage_union]

section Pictures

variable [FiniteDimensional ℝ E] {ι : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'} {P : Type*}
  [TopologicalSpace P] [ChartedSpace H' P]

omit [FiniteDimensional ℝ E] in
/-- A picture in a chart of the summand, seen in the part. -/
theorem hasPicture_webPart (h : IsSummand o₁ o j r) {W : FramedWeb I S n} {φ : P → S₁ × ℝ}
    (hφ : MDifferentiable J' (I.prod 𝓘(ℝ, ℝ)) φ) {B : Set P} {A : Set (TangentPair J' P)}
    {V : Set P} {T : Fin n → Set P}
    (hW : W.HasPicture (Prod.map j (id : ℝ → ℝ) ∘ φ) B A V T) :
    (h.webPart W).HasPicture φ B A V T := by
  have hJ : MDifferentiable (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map j (id : ℝ → ℝ)) :=
    (h.contMDiff.prodMap contMDiff_id).mdifferentiable (by simp)
  have hcomp : ∀ y : TangentPair J' P,
      tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) (Prod.map j (id : ℝ → ℝ) ∘ φ) y =
        tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) (Prod.map j (id : ℝ → ℝ))
          (tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) φ y) := by
    rintro ⟨q, v, w⟩
    unfold tangentPairMap
    refine tangentPair_ext rfl ?_ ?_ <;>
    · rw [mfderiv_comp q (hJ _) (hφ q)]
      rfl
  have hinjJ : Injective (tangentPairMap (J := I.prod 𝓘(ℝ, ℝ)) (J' := I.prod 𝓘(ℝ, ℝ))
      (Prod.map j (id : ℝ → ℝ))) := fun x y hxy => by
    rw [← h.tangentPairMap_retraction x, hxy, h.tangentPairMap_retraction]
  have himage : ∀ A : Set P, Prod.map j (id : ℝ → ℝ) ⁻¹'
      ((Prod.map j (id : ℝ → ℝ) ∘ φ) '' A) = φ '' A := fun A => by
    rw [image_comp, preimage_image_eq _ h.injective_prodMap]
  refine ⟨?_, ?_, fun l => ?_⟩
  · have hover : tangentPairMap (Prod.map j (id : ℝ → ℝ)) ⁻¹'
        pairsOver (J := I.prod 𝓘(ℝ, ℝ)) ((Prod.map j (id : ℝ → ℝ) ∘ φ) '' B) =
          pairsOver (J := I.prod 𝓘(ℝ, ℝ)) (φ '' B) := by
      rw [← himage B]
      rfl
    rw [h.webPart_frames, ← hover, ← preimage_inter, hW.1,
      show tangentPairMap (J := J') (J' := I.prod 𝓘(ℝ, ℝ)) (Prod.map j (id : ℝ → ℝ) ∘ φ) =
        tangentPairMap (Prod.map j (id : ℝ → ℝ)) ∘ tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) φ from
          funext hcomp,
      image_comp, preimage_image_eq _ hinjJ]
  · rw [h.webPart_vertices, ← himage B, ← preimage_inter, hW.2.1, himage]
  · rw [h.webPart_states, ← himage B, ← preimage_inter, hW.2.2 l, himage]

omit [FiniteDimensional ℝ E] in
/-- Webs that agree outside a set have parts that agree outside its preimage. -/
theorem agreeOutside_webPart (h : IsSummand o₁ o j r) {B : Set (S × ℝ)} {W W' : FramedWeb I S n}
    (hW : FramedWeb.AgreeOutside B W W') :
    FramedWeb.AgreeOutside (Prod.map j (id : ℝ → ℝ) ⁻¹' B) (h.webPart W) (h.webPart W') := by
  refine ⟨?_, ?_, fun l => ?_⟩
  · rw [h.webPart_frames, h.webPart_frames]
    exact congrArg (tangentPairMap (Prod.map j (id : ℝ → ℝ)) ⁻¹' ·) hW.1
  · rw [h.webPart_vertices, h.webPart_vertices]
    exact congrArg (Prod.map j (id : ℝ → ℝ) ⁻¹' ·) hW.2.1
  · rw [h.webPart_states, h.webPart_states]
    exact congrArg (Prod.map j (id : ℝ → ℝ) ⁻¹' ·) (hW.2.2 l)

omit [FiniteDimensional ℝ E] in
/-- Webs that agree outside a set off the summand have the same part. -/
theorem webPart_eq_of_agreeOutside (h : IsSummand o₁ o j r) {B : Set (S × ℝ)}
    (hB : Disjoint B (range (Prod.map j (id : ℝ → ℝ)))) {W W' : FramedWeb I S n}
    (hW : FramedWeb.AgreeOutside B W W') : h.webPart W = h.webPart W' := by
  refine FramedWeb.ext ?_ ?_ (funext fun l => ?_)
  · rw [h.webPart_frames, h.webPart_frames]
    refine preimage_eq_of_diff_eq hW.1 (disjoint_left.2 fun x hx hr => ?_)
    obtain ⟨y, rfl⟩ := hr
    exact disjoint_left.1 hB hx ⟨y.1, rfl⟩
  · rw [h.webPart_vertices, h.webPart_vertices]
    exact preimage_eq_of_diff_eq hW.2.1 hB
  · rw [h.webPart_states, h.webPart_states]
    exact preimage_eq_of_diff_eq (hW.2.2 l) hB

/-- A move in a ball over the summand is one of the parts. -/
theorem isBallMove_webPart (h : IsSummand o₁ o j r) {W : ι → FramedWeb I S n}
    {A : ι → Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
    {V : ι → Set (EuclideanSpace ℝ (Fin 3))} {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (h0 : φ 0 ∈ range (Prod.map j (id : ℝ → ℝ)))
    (hp : ∀ i, (W i).HasPicture φ standardBall (A i) (V i) fun _ => ∅)
    (ha : ∀ i i', FramedWeb.AgreeOutside (φ '' standardBall) (W i) (W i')) :
    FramedWeb.IsBallMove o₁ (fun i => h.webPart (W i)) A V := by
  obtain ⟨φ₁, hφ₁, rfl⟩ := h.exists_isOrientedBall hφ h0
  refine ⟨φ₁, hφ₁, fun i => h.hasPicture_webPart (hφ₁.1.mdifferentiable (by simp)) (hp i),
    fun i i' => ?_⟩
  have := h.agreeOutside_webPart (ha i i')
  rwa [image_comp, preimage_image_eq _ h.injective_prodMap] at this

omit [FiniteDimensional ℝ E] in
/-- A move in a half-ball over the summand is one of the parts. -/
theorem isWallMove_webPart (h : IsSummand o₁ o j r) {W : ι → FramedWeb I S n}
    {A : ι → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    {V : ι → Set (EuclideanHalfSpace 2 × ℝ)} {T : ι → Fin n → Set (EuclideanHalfSpace 2 × ℝ)}
    {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) (h0 : ψ 0 ∈ range j)
    (hp : ∀ i, (W i).HasPicture (Prod.map ψ f) standardHalfBall (A i) (V i) (T i))
    (ha : ∀ i i', FramedWeb.AgreeOutside (Prod.map ψ f '' standardHalfBall) (W i) (W i'))
    (hn : ∀ i, NoEndBetween I ((W i).carrier \ Prod.map ψ f '' standardHalfBall) (ψ 0)
      {(ψ 0, f (-1))} {(ψ 0, f 1)}) :
    FramedWeb.IsWallMove o₁ (fun i => h.webPart (W i)) A V T := by
  obtain ⟨ψ₁, hψ₁, rfl⟩ := h.exists_isOrientedHalfDisc hψ h0
  have hc : Prod.map (j ∘ ψ₁) f = Prod.map j (id : ℝ → ℝ) ∘ Prod.map ψ₁ f := rfl
  rw [hc] at hp ha hn
  have hd : MDifferentiable ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map ψ₁ f) :=
    (hψ₁.1.prodMap (contMDiff_iff_contDiff.2 hf.1)).mdifferentiable (by simp)
  refine ⟨ψ₁, f, hψ₁, hf, fun i => h.hasPicture_webPart hd (hp i), fun i i' => ?_, fun i => ?_⟩
  · have := h.agreeOutside_webPart (ha i i')
    rwa [image_comp, preimage_image_eq _ h.injective_prodMap] at this
  · have := h.noEndBetween_preimage (V := {(ψ₁ 0, f (-1))}) (U := {(ψ₁ 0, f 1)}) (x := ψ₁ 0)
      (by rw [image_singleton, image_singleton]; exact hn i)
    rwa [preimage_sdiff, ← h.webPart_carrier, image_comp,
      preimage_image_eq _ h.injective_prodMap] at this

variable {F : Type*} {jf : F → S₁ → S} {rf : F → S → S₁} {R : Type*} [CommRing R]

/-- **The relators over a disjoint union of summands.** The parts of a relator over one summand
form a relator, and over every other summand the parts of all its webs coincide. -/
theorem mapDomain_mem_relators (h : ∀ f, IsSummand o₁ o (jf f) (rf f))
    (hcover : ∀ x, ∃ f, x ∈ range (jf f))
    (hdisj : ∀ f g, f ≠ g → Disjoint (range (jf f)) (range (jf g))) (v : Rˣ)
    {c : FramedWeb I S n →₀ R}
    (hc : c ∈ FramedWeb.interiorRelators n o (v ^ 2) ∪ FramedWeb.wallRelators n o v) :
    ∃ f₀, Finsupp.mapDomain (h f₀).webPart c ∈
        FramedWeb.interiorRelators n o₁ (v ^ 2) ∪ FramedWeb.wallRelators n o₁ v ∧
      ∀ f, f ≠ f₀ → ∀ W ∈ c.support, ∀ W' ∈ c.support, (h f).webPart W = (h f).webPart W' := by
  classical
  have ball : ∀ {κ : Type} {W : κ → FramedWeb I S n}
      {A : κ → Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
      {V : κ → Set (EuclideanSpace ℝ (Fin 3))}, FramedWeb.IsBallMove o W A V →
      ∃ f₀, FramedWeb.IsBallMove o₁ (fun i => (h f₀).webPart (W i)) A V ∧
        ∀ f, f ≠ f₀ → ∀ i i', (h f).webPart (W i) = (h f).webPart (W i') := by
    rintro κ W A V ⟨φ, hφ, hp, ha⟩
    obtain ⟨f₀, hf₀⟩ := hcover (φ 0).1
    obtain ⟨y, hy⟩ := hf₀
    refine ⟨f₀, (h f₀).isBallMove_webPart hφ ⟨(y, (φ 0).2), Prod.ext hy rfl⟩ hp ha,
      fun f hf i i' => (h f).webPart_eq_of_agreeOutside ?_ (ha i i')⟩
    refine ((h f).disjoint_range_of_notMem hφ.1.continuous ?_).mono_left (image_subset_range _ _)
    rintro ⟨p, hp'⟩
    exact disjoint_left.1 (hdisj f f₀ hf) ⟨p.1, congrArg Prod.fst hp'⟩ ⟨y, hy⟩
  have wall : ∀ {κ : Type} {W : κ → FramedWeb I S n}
      {A : κ → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
      {V : κ → Set (EuclideanHalfSpace 2 × ℝ)} {T : κ → Fin n → Set (EuclideanHalfSpace 2 × ℝ)},
      FramedWeb.IsWallMove o W A V T →
      ∃ f₀, FramedWeb.IsWallMove o₁ (fun i => (h f₀).webPart (W i)) A V T ∧
        ∀ f, f ≠ f₀ → ∀ i i', (h f).webPart (W i) = (h f).webPart (W i') := by
    rintro κ W A V T ⟨ψ, g, hψ, hg, hp, ha, hn⟩
    obtain ⟨f₀, hf₀⟩ := hcover (ψ 0)
    refine ⟨f₀, (h f₀).isWallMove_webPart hψ hg hf₀ hp ha hn,
      fun f hf i i' => (h f).webPart_eq_of_agreeOutside ?_ (ha i i')⟩
    exact ((h f).disjoint_range_prodMap_of_notMem hψ.1.continuous
      (disjoint_right.1 (hdisj f f₀ hf) hf₀) g).mono_left (image_subset_range _ _)
  have sup : ∀ {κ : Type} (W : κ → FramedWeb I S n),
      c ∈ Finsupp.supported R R (range W) → ∀ x ∈ c.support, ∃ i, W i = x := fun W hW x hx => hW hx
  have sgl : ∀ {κ : Type} (W : κ → FramedWeb I S n) (i : κ) (a : R),
      Finsupp.single (W i) a ∈ Finsupp.supported R R (range W) := fun W i a =>
    Finsupp.single_mem_supported R a ⟨i, rfl⟩
  have close : ∀ {κ : Type} (W : κ → FramedWeb I S n) (f₀ : F),
      c ∈ Finsupp.supported R R (range W) →
      (∀ f, f ≠ f₀ → ∀ i i', (h f).webPart (W i) = (h f).webPart (W i')) →
      Finsupp.mapDomain (h f₀).webPart c ∈
        FramedWeb.interiorRelators n o₁ (v ^ 2) ∪ FramedWeb.wallRelators n o₁ v →
      ∃ f₀, Finsupp.mapDomain (h f₀).webPart c ∈
          FramedWeb.interiorRelators n o₁ (v ^ 2) ∪ FramedWeb.wallRelators n o₁ v ∧
        ∀ f, f ≠ f₀ → ∀ W ∈ c.support, ∀ W' ∈ c.support, (h f).webPart W = (h f).webPart W' :=
    fun W f₀ hW he hm => ⟨f₀, hm, fun f hf x hx x' hx' => by
      obtain ⟨i, rfl⟩ := sup W hW x hx
      obtain ⟨i', rfl⟩ := sup W hW x' hx'
      exact he f hf i i'⟩
  rcases hc with (((⟨W, hW, rfl⟩ | ⟨W, hW, rfl⟩) | ⟨W, hW, rfl⟩) | ⟨W₀, W, hW, rfl⟩) |
    (((⟨b, W₀, W, hW, rfl⟩ | ⟨b, i, k, W, hW, rfl⟩) | ⟨b, W₀, W, hW, rfl⟩) |
      ⟨b, i, k, W, hW, rfl⟩)
  · obtain ⟨f₀, hm, he⟩ := ball hW
    refine close W f₀ (sub_mem (sub_mem (sgl W _ _) (sgl W _ _)) (sgl W _ _)) he
      (.inl (.inl (.inl (.inl ⟨_, hm, ?_⟩))))
    simp [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
  · obtain ⟨f₀, hm, he⟩ := ball hW
    refine close W f₀ (sub_mem (sgl W _ _) (sgl W _ _)) he (.inl (.inl (.inl (.inr ⟨_, hm, ?_⟩))))
    simp [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
  · obtain ⟨f₀, hm, he⟩ := ball hW
    refine close W f₀ (sub_mem (sgl W _ _) (sgl W _ _)) he (.inl (.inl (.inr ⟨_, hm, ?_⟩)))
    simp [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
  · obtain ⟨f₀, hm, he⟩ := ball hW
    refine close (fun i : Option _ => i.elim W₀ W) f₀
      (sub_mem (sgl (fun i : Option _ => i.elim W₀ W) none 1)
        (sum_mem fun σ _ => sgl (fun i : Option _ => i.elim W₀ W) (some σ) _)) he
      (.inl (.inr ⟨(h f₀).webPart W₀, fun σ => (h f₀).webPart (W σ), ?_, ?_⟩))
    · convert hm using 1
      funext i
      cases i <;> rfl
    · simp [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_finsetSum]
  · obtain ⟨f₀, hm, he⟩ := wall hW
    refine close (fun i : Option _ => i.elim W₀ W) f₀
      (sub_mem (sgl (fun i : Option _ => i.elim W₀ W) none 1)
        (sum_mem fun σ _ => sgl (fun i : Option _ => i.elim W₀ W) (some σ) _)) he
      (.inr (.inl (.inl (.inl ⟨b, (h f₀).webPart W₀, fun σ => (h f₀).webPart (W σ), ?_, ?_⟩))))
    · convert hm using 1
      funext i
      cases i <;> rfl
    · simp [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_finsetSum]
  · obtain ⟨f₀, hm, he⟩ := wall hW
    refine close W f₀ (sub_mem (sgl W _ _) (sgl W _ _)) he
      (.inr (.inl (.inl (.inr ⟨b, i, k, _, hm, ?_⟩))))
    simp [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
  · obtain ⟨f₀, hm, he⟩ := wall hW
    refine close (fun i : Option _ => i.elim W₀ W) f₀
      (sub_mem (sgl (fun i : Option _ => i.elim W₀ W) none 1)
        (sum_mem fun σ _ => sgl (fun i : Option _ => i.elim W₀ W) (some σ) _)) he
      (.inr (.inl (.inr ⟨b, (h f₀).webPart W₀, fun σ => (h f₀).webPart (W σ), ?_, ?_⟩)))
    · convert hm using 1
      funext i
      cases i <;> rfl
    · simp [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_finsetSum]
  · obtain ⟨f₀, hm, he⟩ := wall hW
    refine close W f₀ (sub_mem (sub_mem (sgl W _ _) (sgl W _ _)) (sgl W _ _)) he
      (.inr (.inr ⟨b, i, k, _, hm, ?_⟩))
    simp [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]

end Pictures

end IsSummand

end Skein
