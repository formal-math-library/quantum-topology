import Canon.Other.Proofs.Knot.Tangle.Basic
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OfPieces
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Carrying ribbon graphs along diffeomorphisms

Being carried from one ribbon graph to another composes along smooth maps, is inverted along
diffeomorphisms, and takes the subset covered by the one graph onto that covered by the other.

## Main results

* `Canon.EmbeddedRibbonGraph.IsCarriedBy.trans`, `trans_of_contMDiffOn`
* `Canon.EmbeddedRibbonGraph.IsCarriedBy.symm`, `symm_of_leftInverse`
* `Canon.EmbeddedRibbonGraph.IsCarriedBy.image_eq`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]
  {T : EmbeddedRibbonGraph κ Coupon I M} {T' : EmbeddedRibbonGraph κ Coupon J N}
  {T'' : EmbeddedRibbonGraph κ Coupon K P}

omit [FiniteDimensional ℝ E] in
/-- The core of a strand is differentiable within its parameters. -/
lemma mdifferentiableWithinAt_curve (T : EmbeddedRibbonGraph κ Coupon I M) (e : T.Strand) {t : ℝ}
    (ht : t ∈ T.domain e) : MDifferentiableWithinAt 𝓘(ℝ) I (T.curve e) (T.domain e) t := by
  rcases e with i | i
  · exact ((Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp
      (T.isFramedLinkBand.smooth i)).contMDiffOn.mdifferentiableOn (by simp) t ht
  · exact T.mdifferentiableWithinAt_edge i ht

omit [FiniteDimensional ℝ E] in
/-- The parameters of a strand form a set with unique derivatives. -/
lemma uniqueMDiffWithinAt_domain (T : EmbeddedRibbonGraph κ Coupon I M) (e : T.Strand) {t : ℝ}
    (ht : t ∈ T.domain e) : UniqueMDiffWithinAt 𝓘(ℝ) (T.domain e) t := by
  rcases e with i | i
  · exact uniqueMDiffWithinAt_univ 𝓘(ℝ)
  · exact uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A map that takes a strand to a strand takes its velocity to the velocity times the derivative
of the change of parameter. -/
lemma velocity_eq_smul {f : M → N} {e : T.Strand} {e' : T'.Strand}
    {h : ℝ → ℝ} (hh : Differentiable ℝ h) (hmaps : MapsTo h (T.domain e) (T'.domain e'))
    (hc : ∀ t ∈ T.domain e, f (T.curve e t) = T'.curve e' (h t)) {t : ℝ} (ht : t ∈ T.domain e)
    (hf : MDifferentiableAt I J f (T.curve e t)) :
    (differential I J f (T.curve e t) (T.velocity e t) : E') =
      deriv h t • T'.velocity e' (h t) := by
  have hu := T.uniqueMDiffWithinAt_domain e ht
  have e₁ : (mfderivWithin 𝓘(ℝ) J (f ∘ T.curve e) (T.domain e) t (1 : ℝ) : E') =
      differential I J f (T.curve e t) (T.velocity e t) := by
    rw [mfderiv_comp_mfderivWithin t hf (T.mdifferentiableWithinAt_curve e ht) hu]
    rfl
  have e₂ : mfderivWithin 𝓘(ℝ) J (f ∘ T.curve e) (T.domain e) t =
      mfderivWithin 𝓘(ℝ) J (T'.curve e' ∘ h) (T.domain e) t :=
    mfderivWithin_congr (fun s hs => hc s hs) (hc t ht)
  have e₃ : (mfderivWithin 𝓘(ℝ) J (T'.curve e' ∘ h) (T.domain e) t (1 : ℝ) : E') =
      deriv h t • T'.velocity e' (h t) := by
    rw [mfderivWithin_comp t (T'.mdifferentiableWithinAt_curve e' (hmaps ht))
      (mdifferentiableWithinAt_iff_differentiableWithinAt.2 (hh t).differentiableWithinAt) hmaps hu]
    show mfderivWithin 𝓘(ℝ) J (T'.curve e') (T'.domain e') (h t)
      (mfderivWithin 𝓘(ℝ) 𝓘(ℝ) h (T.domain e) t (1 : ℝ)) = _
    rw [mfderivWithin_eq_fderivWithin, fderivWithin_eq_fderiv
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.1 hu) (hh t)]
    let L : ℝ →L[ℝ] E' := mfderivWithin 𝓘(ℝ) J (T'.curve e') (T'.domain e') (h t)
    show L (fderiv ℝ h t 1) = deriv h t • L 1
    rw [fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
  exact e₁.symm.trans ((DFunLike.congr_fun e₂ _).trans e₃)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [IsManifold J ∞ N] in
/-- An injective differential keeps velocity and framing independent. -/
lemma linearIndependent_differential {f : M → N} {x : M}
    (hinj : Function.Injective (differential I J f x)) {v w : E} {v' : E'} {c : ℝ}
    (hv : (differential I J f x v : E') = c • v') (hi : LinearIndependent ℝ ![v, w]) :
    LinearIndependent ℝ ![v', (differential I J f x w : E')] := by
  let D : E →L[ℝ] E' := differential I J f x
  change D v = c • v' at hv
  change Function.Injective D at hinj
  show LinearIndependent ℝ ![v', D w]
  rw [LinearIndependent.pair_iff] at hi ⊢
  intro a b hab
  have hc : c ≠ 0 := fun hc => by
    have : v = 0 := hinj (by rw [hv, hc, zero_smul, map_zero])
    exact one_ne_zero (hi 1 0 (by simp [this])).1
  obtain ⟨ha, hb⟩ := hi _ _ (hinj (a₁ := (a / c) • v + b • w) (a₂ := 0)
    (by rw [map_add, map_smul, map_smul, hv, smul_smul, div_mul_cancel₀ _ hc, hab, map_zero]))
  exact ⟨by simpa [hc] using ha, hb⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A map smooth on an open set has its differential smooth over it. -/
lemma contMDiffOn_tangentMap {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I J ∞ f U) :
    ContMDiffOn I.tangent J.tangent ∞ (tangentMap I J f) (Bundle.TotalSpace.proj ⁻¹' U) :=
  (hf.contMDiffOn_tangentMapWithin (by simp) hU.uniqueMDiffOn).congr fun p hp =>
    (tangentMapWithin_eq_tangentMap (hU.uniqueMDiffOn _ hp)
      ((hf.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E''] in
/-- A strand carried first and then carried on: the deformations of the framing are run one after
the other. -/
lemma CarriesStrand.trans {f : M → N} {g : N → P} {U : Set N} (hU : IsOpen U)
    (hg : ContMDiffOn J K ∞ g U) {e : T.Strand} {e' : T'.Strand} {e'' : T''.Strand}
    {h₁ h₂ : ℝ → ℝ} {S₁ S₂ : Set ℝ}
    {F₁ : ℝ × ℝ → TangentBundle J N} {F₂ : ℝ × ℝ → TangentBundle K P}
    (hh₁ : ContDiff ℝ ∞ h₁) (hm₁ : MapsTo h₁ (T.domain e) (T'.domain e'))
    (hS : MapsTo h₁ S₁ S₂) (hh₂ : Differentiable ℝ h₂)
    (hm₂ : MapsTo h₂ (T'.domain e') (T''.domain e''))
    (hf : ∀ t ∈ T.domain e, MDifferentiableAt I J f (T.curve e t))
    (hcU : MapsTo (T'.curve e') (T'.domain e') U)
    (hgi : ∀ t ∈ T'.domain e', Function.Injective (differential J K g (T'.curve e' t)))
    (H₁ : CarriesStrand f T T' e e' h₁ S₁ F₁) (H₂ : CarriesStrand g T' T'' e' e'' h₂ S₂ F₂)
    (hSd : S₁ ⊆ T.domain e) :
    ∃ F : ℝ × ℝ → TangentBundle K P,
      CarriesStrand (g ∘ f) T T'' e e'' (h₂ ∘ h₁) S₁ F ∧
        ((∀ u t, F₁ (u, t + 1) = F₁ (u, t)) → (∀ u t, F₂ (u, t + 1) = F₂ (u, t)) →
          (∀ t, h₁ (t + 1) = h₁ t + 1) → ∀ u t, F (u, t + 1) = F (u, t)) := by
  obtain ⟨c₁, s₁, i₁, b₁, a₁⟩ := H₁
  obtain ⟨c₂, s₂, i₂, b₂, a₂⟩ := H₂
  have hgd : ∀ t ∈ T'.domain e', MDifferentiableAt J K g (T'.curve e' t) := fun t ht =>
    (hg.contMDiffAt (hU.mem_nhds (hcU ht))).mdifferentiableAt (by simp)
  let σ := Real.smoothTransition
  have hσ : ∀ x, σ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let G₁ : ℝ × ℝ → TangentBundle K P := fun p => tangentMap J K g (F₁ p)
  let G₂ : ℝ × ℝ → TangentBundle K P := fun p => F₂ (p.1, h₁ p.2)
  -- the first deformation, pushed on, ends where the second begins
  have hjoin : ∀ t ∈ T.domain e, G₁ (1, t) = G₂ (0, t) := fun t ht => by
    have p₁ := (i₁ 1 h11 t ht).1
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · show g (F₁ (1, t)).proj = _
      rw [p₁, c₂ _ (hm₁ ht)]
      exact (i₂ 0 h01 _ (hm₁ ht)).1.symm
    · show (differential J K g (F₁ (1, t)).proj (F₁ (1, t)).2 : E'') = (F₂ (0, h₁ t)).2
      rw [p₁, (b₂ _ (hm₁ ht)).1, (b₁ t ht).2]
  let F : ℝ × ℝ → TangentBundle K P := fun p =>
    if p.1 ≤ 1 / 2 then G₁ (σ (3 * p.1), p.2) else G₂ (σ (3 * p.1 - 2), p.2)
  have hF₁ : ∀ u t, u ≤ 1 / 2 → F (u, t) = G₁ (σ (3 * u), t) := fun u t h => if_pos h
  have hF₂ : ∀ u t, ¬u ≤ 1 / 2 → F (u, t) = G₂ (σ (3 * u - 2), t) := fun u t h => if_neg h
  have hlow : ∀ u < 2 / 3, ∀ t ∈ T.domain e, F (u, t) = G₁ (σ (3 * u), t) := fun u hu t ht => by
    by_cases hu' : u ≤ 1 / 2
    · exact hF₁ u t hu'
    · rw [hF₂ u t hu', show σ (3 * u) = 1 from Real.smoothTransition.one_of_one_le (by linarith),
        show σ (3 * u - 2) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]
      exact (hjoin t ht).symm
  have hhigh : ∀ u > 1 / 3, ∀ t ∈ T.domain e, F (u, t) = G₂ (σ (3 * u - 2), t) :=
    fun u hu t ht => by
      by_cases hu' : u ≤ 1 / 2
      · rw [hF₁ u t hu', show σ (3 * u) = 1 from Real.smoothTransition.one_of_one_le (by linarith),
          show σ (3 * u - 2) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]
        exact hjoin t ht
      · exact hF₂ u t hu'
  have hτ₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => (σ (3 * p.1), p.2) :=
    contMDiff_iff_contDiff.2
      ((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)
  have hτ₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => (σ (3 * p.1 - 2), h₁ p.2) :=
    contMDiff_iff_contDiff.2
      ((Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk (hh₁.comp contDiff_snd))
  refine ⟨F, ⟨fun t ht => (congrArg g (c₁ t ht)).trans (c₂ _ (hm₁ ht)), ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    by_cases hp' : p.1 < 2 / 3
    · refine (ContMDiffWithinAt.mono_of_mem_nhdsWithin ?_
        (inter_mem_nhdsWithin _ ((isOpen_lt continuous_fst continuous_const).mem_nhds hp')))
      refine (((contMDiffOn_tangentMap hU hg).comp
        (s₁.comp hτ₁.contMDiffOn fun q hq => ⟨hσ _, hq.2⟩) (fun q hq => by
          show (F₁ (σ (3 * q.1), q.2)).proj ∈ U
          rw [(i₁ _ (hσ _) _ hq.2).1]
          exact hcU (hm₁ hq.2)) p hp).mono inter_subset_left).congr
        (fun q hq => hlow q.1 hq.2 q.2 hq.1.2) (hlow p.1 hp' p.2 hp.2)
    · have hp'' : 1 / 3 < p.1 := by linarith [not_lt.1 hp']
      refine (ContMDiffWithinAt.mono_of_mem_nhdsWithin ?_
        (inter_mem_nhdsWithin _ ((isOpen_lt continuous_const continuous_fst).mem_nhds hp'')))
      refine ((s₂.comp hτ₂.contMDiffOn (fun q hq => ⟨hσ _, hm₁ hq.2⟩) p hp).mono
        inter_subset_left).congr (fun q hq => hhigh q.1 hq.2 q.2 hq.1.2)
          (hhigh p.1 hp'' p.2 hp.2)
  · intro u _ t ht
    by_cases hu : u ≤ 1 / 2
    · obtain ⟨hp, hi⟩ := i₁ _ (hσ (3 * u)) t ht
      rw [hF₁ u t hu]
      refine ⟨(congrArg g hp).trans (c₂ _ (hm₁ ht)), ?_⟩
      show LinearIndependent ℝ ![T''.velocity e'' (h₂ (h₁ t)),
        (differential J K g (F₁ (σ (3 * u), t)).proj (F₁ (σ (3 * u), t)).2 : E'')]
      rw [hp]
      exact linearIndependent_differential (hgi _ (hm₁ ht))
        (velocity_eq_smul hh₂ hm₂ c₂ (hm₁ ht) (hgd _ (hm₁ ht))) hi
    · rw [hF₂ u t hu]
      exact i₂ _ (hσ (3 * u - 2)) _ (hm₁ ht)
  · intro t ht
    refine ⟨?_, ?_⟩
    · rw [hlow 0 (by norm_num) t ht, show σ (3 * 0) = 0 by simp [σ]]
      show (differential J K g (F₁ (0, t)).proj (F₁ (0, t)).2 : E'') = _
      rw [(i₁ 0 h01 t ht).1, (b₁ t ht).1, ← c₁ t ht]
      exact (DFunLike.congr_fun (mfderiv_comp (T.curve e t)
        ((c₁ t ht).symm ▸ hgd _ (hm₁ ht)) (hf t ht)) _).symm
    · rw [hhigh 1 (by norm_num) t ht,
        show σ (3 * 1 - 2) = 1 from Real.smoothTransition.one_of_one_le (by norm_num)]
      exact (b₂ _ (hm₁ ht)).2
  · intro u _ t ht
    have ht' := hSd ht
    have h0 : ((F (0, t)).2 : E'') = differential J K g (T'.curve e' (h₁ t)) (F₁ (0, t)).2 := by
      rw [hlow 0 (by norm_num) t ht', show σ (3 * 0) = 0 by simp [σ]]
      exact congrArg (fun y => (differential J K g y (F₁ (0, t)).2 : E'')) (i₁ 0 h01 t ht').1
    by_cases hu : u ≤ 1 / 2
    · obtain ⟨a, ha, hav⟩ := a₁ _ (hσ (3 * u)) t ht
      refine ⟨a, ha, ?_⟩
      rw [hF₁ u t hu, h0]
      show (differential J K g (F₁ (σ (3 * u), t)).proj (F₁ (σ (3 * u), t)).2 : E'') = _
      rw [(i₁ _ (hσ _) t ht').1, hav]
      exact map_smul _ a _
    · obtain ⟨a, ha, hav⟩ := a₂ _ (hσ (3 * u - 2)) _ (hS ht)
      obtain ⟨a', ha', hav'⟩ := a₁ 1 h11 t ht
      refine ⟨a * a', mul_pos ha ha', ?_⟩
      rw [hF₂ u t hu, h0]
      show ((F₂ (σ (3 * u - 2), h₁ t)).2 : E'') = _
      rw [hav, (b₂ _ (hm₁ ht')).1, ← (b₁ t ht').2, hav']
      let D : E' →L[ℝ] E'' := differential J K g (T'.curve e' (h₁ t))
      show a • D (a' • (F₁ (0, t)).2) = (a * a') • D (F₁ (0, t)).2
      exact (congrArg (a • ·) (D.map_smul a' _)).trans (smul_smul a a' _)
  · intro p₁ p₂ p₃ u t
    by_cases hu : u ≤ 1 / 2
    · rw [hF₁ _ _ hu, hF₁ _ _ hu]
      exact congrArg (tangentMap J K g) (p₁ _ t)
    · rw [hF₂ _ _ hu, hF₂ _ _ hu]
      show F₂ (_, h₁ (t + 1)) = _
      rw [p₃, p₂]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A carried strand is carried back along an inverse near it: the deformation of the framing is
run backwards. -/
lemma CarriesStrand.symm {φ : M → N} {ψ : N → M} {U : Set N} (hU : IsOpen U)
    (hψ : ContMDiffOn J I ∞ ψ U) {e : T.Strand} {e' : T'.Strand} {h k : ℝ → ℝ}
    {S : Set ℝ} {F : ℝ × ℝ → TangentBundle J N} (hh : Differentiable ℝ h)
    (hpos : ∀ t, 0 < deriv h t) (hk : ContDiff ℝ ∞ k)
    (hhk : ∀ t, h (k t) = t) (hm : MapsTo h (T.domain e) (T'.domain e'))
    (hkm : MapsTo k (T'.domain e') (T.domain e)) (hkS : MapsTo k S S)
    (hS : S ⊆ T'.domain e')
    (hφ : ∀ t ∈ T.domain e, MDifferentiableAt I J φ (T.curve e t) ∧
      ψ ∘ φ =ᶠ[𝓝 (T.curve e t)] id)
    (hcU : MapsTo (T'.curve e') (T'.domain e') U)
    (hψi : ∀ t ∈ T'.domain e', Function.Injective (differential J I ψ (T'.curve e' t)))
    (H : CarriesStrand φ T T' e e' h S F) :
    CarriesStrand ψ T' T e' e k S
      fun p => tangentMap J I ψ (F (1 - p.1, k p.2)) := by
  obtain ⟨c, s, i, b, a⟩ := H
  have hback : ∀ t ∈ T'.domain e', ψ (T'.curve e' t) = T.curve e (k t) := fun t ht => by
    have := c _ (hkm ht)
    rw [hhk] at this
    rw [← this]
    exact (hφ _ (hkm ht)).2.self_of_nhds
  have hu : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hinv : ∀ t ∈ T.domain e, ∀ v, (differential J I ψ (φ (T.curve e t))
      (differential I J φ (T.curve e t) v) : E) = v := fun t ht v => by
    obtain ⟨hd, he⟩ := hφ t ht
    have e₁ := mfderiv_comp (I := I) (T.curve e t)
      ((hψ.contMDiffAt (hU.mem_nhds ((c t ht).symm ▸ hcU (hm ht)))).mdifferentiableAt (by simp)) hd
    rw [he.mfderiv_eq, mfderiv_id] at e₁
    exact (DFunLike.congr_fun e₁ v).symm
  have hpt : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ T'.domain e', (F (v, k t)).proj = T'.curve e' t :=
    fun v hv t ht => ((i v hv _ (hkm ht)).1).trans (congrArg _ (hhk t))
  refine ⟨hback, ?_, fun u hu' t ht => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_⟩, fun u hu' t ht => ?_⟩
  · refine (contMDiffOn_tangentMap hU hψ).comp
      (s.comp (contMDiff_iff_contDiff.2 ((contDiff_const.sub contDiff_fst).prodMk
        (hk.comp contDiff_snd))).contMDiffOn fun p hp => ⟨hu _ hp.1, hkm hp.2⟩) fun p hp => ?_
    show (F (1 - p.1, k p.2)).proj ∈ U
    rw [hpt _ (hu _ hp.1) _ hp.2]
    exact hcU hp.2
  · show ψ (F (1 - u, k t)).proj = _
    rw [hpt _ (hu u hu') t ht, hback t ht]
  · show LinearIndependent ℝ ![T.velocity e (k t),
      (differential J I ψ (F (1 - u, k t)).proj (F (1 - u, k t)).2 : E)]
    rw [hpt _ (hu u hu') t ht]
    have hi := (i _ (hu u hu') _ (hkm ht)).2
    rw [hhk] at hi
    have hv := velocity_eq_smul hh hm c (hkm ht) (hφ _ (hkm ht)).1
    rw [hhk] at hv
    refine linearIndependent_differential (c := (deriv h (k t))⁻¹) (hψi t ht) ?_ hi
    have ev : (differential J I ψ (φ (T.curve e (k t))) (deriv h (k t) • T'.velocity e' t) : E) =
        T.velocity e (k t) := by rw [← hv]; exact hinv _ (hkm ht) _
    rw [← (c _ (hkm ht)).trans (congrArg _ (hhk t))]
    let D : E' →L[ℝ] E := differential J I ψ (φ (T.curve e (k t)))
    change D (deriv h (k t) • T'.velocity e' t) = _ at ev
    show D (T'.velocity e' t) = _
    rw [← ev, map_smul, smul_smul, inv_mul_cancel₀ (hpos _).ne', one_smul]
  · show (differential J I ψ (F (1 - 0, k t)).proj (F (1 - 0, k t)).2 : E) = _
    rw [sub_zero, hpt 1 (right_mem_Icc.2 zero_le_one) t ht, (b _ (hkm ht)).2, hhk]
  · show (differential J I ψ (F (1 - 1, k t)).proj (F (1 - 1, k t)).2 : E) = _
    rw [sub_self, hpt 0 (left_mem_Icc.2 zero_le_one) t ht, (b _ (hkm ht)).1,
      ← (c _ (hkm ht)).trans (congrArg _ (hhk t))]
    exact hinv _ (hkm ht) _
  · obtain ⟨a', ha', hav⟩ := a _ (hu u hu') _ (hkS ht)
    obtain ⟨a'', ha'', hav'⟩ := a 1 (right_mem_Icc.2 zero_le_one) _ (hkS ht)
    refine ⟨a' / a'', div_pos ha' ha'', ?_⟩
    show (differential J I ψ (F (1 - u, k t)).proj (F (1 - u, k t)).2 : E) =
      _ • (differential J I ψ (F (1 - 0, k t)).proj (F (1 - 0, k t)).2 : E)
    rw [sub_zero, hpt _ (hu u hu') t (hS ht), hpt 1 (right_mem_Icc.2 zero_le_one) t (hS ht),
      hav, hav']
    let D : E' →L[ℝ] E := differential J I ψ (T'.curve e' t)
    show D (a' • (F (0, k t)).2) = (a' / a'') • D (a'' • (F (0, k t)).2)
    refine (D.map_smul a' _).trans (Eq.trans ?_ (congrArg _ (D.map_smul a'' _).symm))
    rw [smul_smul, div_mul_cancel₀ _ ha''.ne']

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E''] in
/-- Being carried composes along maps smooth near the graphs. -/
theorem IsCarriedBy.trans_of_contMDiffOn {f : M → N} {g : N → P}
    (hf : ∀ x ∈ T.image, MDifferentiableAt I J f x) {U : Set N} (hU : IsOpen U)
    (hTU : T'.image ⊆ U) (hg : ContMDiffOn J K ∞ g U)
    (hgi : ∀ y ∈ T'.image, Function.Injective (differential J K g y))
    (h₁ : IsCarriedBy f T T') (h₂ : IsCarriedBy g T' T'') : IsCarriedBy (g ∘ f) T T'' := by
  have hmem : ∀ e, MapsTo (T'.curve e) (T'.domain e) T'.image := fun e t ht =>
    .inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)
  obtain ⟨eL, eE, eC, hL, hE, hC, hc, hl, he⟩ := h₁
  obtain ⟨eL', eE', eC', hL', hE', hC', hc', hl', he'⟩ := h₂
  refine ⟨eL.trans eL', eE.trans eE', eC.trans eC', fun i => (hL' _).trans (hL i),
    fun i => (hE' _).trans (hE i), fun c => (hC' _).trans (hC c), fun c => ?_, fun i => ?_,
    fun i => ?_⟩
  · obtain ⟨ρ, hρ, hb, hfix, hp⟩ := hc c
    obtain ⟨ρ', hρ', hb', hfix', hp'⟩ := hc' (eC c)
    refine ⟨ρ' ∘ ρ, hρ'.comp hρ, hb'.comp hb, fun p hq => ?_, fun p hq => ?_⟩
    · show ρ' (ρ p) = p
      rw [show ρ p = p from hfix hq]
      exact hfix' (by rwa [hC c])
    · exact (congrArg g (hp p hq)).trans (hp' _ (hb.mapsTo hq))
  · obtain ⟨h, F, H, hper⟩ := hl i
    obtain ⟨h', F', H', hper'⟩ := hl' (eL i)
    obtain ⟨G, hG, hGp⟩ := H.trans hU hg h.smooth (mapsTo_univ _ _)
      (fun x hx => hx.elim) h'.differentiable (mapsTo_univ _ _)
      (fun t ht => hf _ (.inl (mem_iUnion.2 ⟨.inl i, t, ht, rfl⟩)))
      (fun t ht => hTU (hmem _ ht)) (fun t ht => hgi _ (hmem _ ht)) H' (empty_subset _)
    exact ⟨h.trans h', G, hG, hGp hper hper' h.map_add_one⟩
  · obtain ⟨h, F, H⟩ := he i
    obtain ⟨h', F', H'⟩ := he' (eE i)
    have hS : MapsTo h.toFun ({0, 1} : Set ℝ) {0, 1} := by
      rintro x (rfl | rfl) <;> simp [h.map_zero, h.map_one]
    obtain ⟨G, hG, -⟩ := CarriesStrand.trans (e := .inr i) (e' := .inr (eE i))
      (e'' := .inr (eE' (eE i))) (T := T) (T' := T') (T'' := T'') hU hg h.smooth
      (show MapsTo h.toFun (Icc 0 1) (Icc 0 1) from fun x hx => h.mem_Icc hx) hS
      h'.differentiable (show MapsTo h'.toFun (Icc 0 1) (Icc 0 1) from fun x hx => h'.mem_Icc hx)
      (fun t ht => hf _ (.inl (mem_iUnion.2 ⟨.inr i, t, ht, rfl⟩)))
      (fun t ht => hTU (hmem _ ht)) (fun t ht => hgi _ (hmem _ ht)) H H'
      (by rintro x (rfl | rfl) <;> exact ⟨by norm_num, by norm_num⟩)
    exact ⟨h.trans h', G, hG⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E''] in
/-- Being carried composes. -/
theorem IsCarriedBy.trans {f : M → N} {g : N → P} (hf : ContMDiff I J ∞ f)
    (hg : ContMDiff J K ∞ g) (hgi : ∀ y, Function.Injective (differential J K g y))
    (h₁ : IsCarriedBy f T T') (h₂ : IsCarriedBy g T' T'') : IsCarriedBy (g ∘ f) T T'' :=
  h₁.trans_of_contMDiffOn (fun _ _ => hf.mdifferentiable (by simp) _) isOpen_univ (subset_univ _)
    hg.contMDiffOn (fun y _ => hgi y) h₂

/-- A smooth map of the plane that is injective on the square and immersive there is inverted on
its image by a smooth map of the plane. -/
lemma exists_contDiff_leftInverse {ρ : ℝ × ℝ → ℝ × ℝ} (hρ : ContDiff ℝ ∞ ρ) {s : Set (ℝ × ℝ)}
    (hs : IsCompact s) (hi : InjOn ρ s) (hd : ∀ p ∈ s, Function.Injective (fderiv ℝ ρ p)) :
    ∃ k : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ k ∧ ∀ p ∈ s, k (ρ p) = p := by
  have hloc : ∀ p, Function.Injective (fderiv ℝ ρ p) →
      ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), p ∈ e.source ∧ ⇑e = ρ ∧
        ContDiffAt ℝ ∞ e.symm (ρ p) := fun p hp => by
    let D : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (LinearEquiv.ofBijective (fderiv ℝ ρ p).toLinearMap
      ⟨hp, LinearMap.injective_iff_surjective.1 hp⟩).toContinuousLinearEquiv
    have h' : HasFDerivAt ρ (D : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) p :=
      ((hρ.differentiable (by simp)) p).hasFDerivAt
    exact ⟨hρ.contDiffAt.toOpenPartialHomeomorph ρ h' (by simp),
      hρ.contDiffAt.mem_toOpenPartialHomeomorph_source h' (by simp),
      hρ.contDiffAt.toOpenPartialHomeomorph_coe h' (by simp),
      hρ.contDiffAt.to_localInverse h' (by simp)⟩
  obtain ⟨U, hU, hUi⟩ := hi.exists_mem_nhdsSet hs (fun p _ => hρ.continuous.continuousAt)
    fun p hp => by
      obtain ⟨e, hpe, he, -⟩ := hloc p (hd p hp)
      exact ⟨e.source, e.open_source.mem_nhds hpe, he ▸ e.injOn⟩
  obtain ⟨V₀, hV₀, hsV₀, hV₀U⟩ := mem_nhdsSet_iff_exists.1 hU
  let V := V₀ ∩ {p | Function.Injective (fderiv ℝ ρ p)}
  have hVo : IsOpen V := hV₀.inter
    (ContinuousLinearMap.isOpen_injective.preimage (hρ.continuous_fderiv (by simp)))
  have hsV : s ⊆ V := fun p hp => ⟨hsV₀ hp, hd p hp⟩
  have hVi : InjOn ρ V := hUi.mono fun p hp => hV₀U hp.1
  have hopen : IsOpen (ρ '' V) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨e, hpe, he, -⟩ := hloc p hp.2
    rw [← he]
    exact Filter.mem_of_superset ((e.isOpen_image_source_inter hVo).mem_nhds ⟨p, ⟨hpe, hp⟩, rfl⟩)
      (image_mono inter_subset_right)
  have hinv : ∀ p ∈ V, ContDiffAt ℝ ∞ (Function.invFunOn ρ V) (ρ p) := fun p hp => by
    obtain ⟨e, hpe, he, hsymm⟩ := hloc p hp.2
    have hW : e '' (e.source ∩ V) ∈ 𝓝 (ρ p) := by
      rw [← he]
      exact (e.isOpen_image_source_inter hVo).mem_nhds ⟨p, ⟨hpe, hp⟩, rfl⟩
    refine hsymm.congr_of_eventuallyEq (eventually_of_mem hW ?_)
    rintro _ ⟨q, ⟨hq, hqV⟩, rfl⟩
    rw [e.left_inv hq, he]
    exact hVi.leftInvOn_invFunOn hqV
  obtain ⟨W, hW, hsW, hWV⟩ := exists_compact_between (hs.image hρ.continuous) hopen
    (image_mono hsV)
  obtain ⟨χ, hone, hzero, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, ℝ × ℝ) (n := (⊤ : ℕ∞)) (hs.image hρ.continuous).isClosed hsW
  refine ⟨fun y => χ y • Function.invFunOn ρ V y, contDiff_iff_contDiffAt.2 fun y => ?_,
    fun p hp => ?_⟩
  · by_cases hy : y ∈ W
    · obtain ⟨p, hp, rfl⟩ := hWV hy
      exact (contMDiff_iff_contDiff.1 χ.contMDiff).contDiffAt.smul (hinv p hp)
    · exact (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq
        (eventually_of_mem (hW.isClosed.isOpen_compl.mem_nhds hy) fun z hz => by
          simp [hzero z hz])
  · show χ (ρ p) • Function.invFunOn ρ V (ρ p) = p
    rw [hone.self_of_nhdsSet _ ⟨p, hp, rfl⟩, one_smul, hVi.leftInvOn_invFunOn (hsV hp)]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Being carried is reversed along an inverse near the graphs. -/
theorem IsCarriedBy.symm_of_leftInverse {φ : M → N} {ψ : N → M} {U : Set N} (hU : IsOpen U)
    (hTU : T'.image ⊆ U) (hψ : ContMDiffOn J I ∞ ψ U)
    (hψi : ∀ y ∈ T'.image, Function.Injective (differential J I ψ y))
    (hφ : ∀ x ∈ T.image, MDifferentiableAt I J φ x ∧ ψ ∘ φ =ᶠ[𝓝 x] id)
    (h : IsCarriedBy φ T T') : IsCarriedBy ψ T' T := by
  have hmem : ∀ e, MapsTo (T'.curve e) (T'.domain e) T'.image := fun e t ht =>
    .inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)
  obtain ⟨eL, eE, eC, hL, hE, hC, hc, hl, he⟩ := h
  refine ⟨eL.symm, eE.symm, eC.symm, fun i => ?_, fun i => ?_, fun c => ?_, ?_, ?_, ?_⟩
  · simpa using (hL (eL.symm i)).symm
  · simpa using (hE (eE.symm i)).symm
  · simpa using (hC (eC.symm c)).symm
  · intro c'
    obtain ⟨c, rfl⟩ := eC.surjective c'
    obtain ⟨ρ, hρ, hb, hfix, hp⟩ := hc c
    rw [eC.symm_apply_apply]
    have hd : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, Function.Injective (fderiv ℝ ρ p) := fun p hq => by
      have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ × ℝ) 1) p :=
        uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (by
          rw [Icc_prod_eq] at hq ⊢
          exact ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) p hq)
      have e₁ := mfderivWithin_congr (I := 𝓘(ℝ, ℝ × ℝ)) (I' := J) (f₁ := φ ∘ T.coupon c)
        (f := T'.coupon (eC c) ∘ ρ) (fun q hq' => hp q hq') (hp p hq)
      obtain ⟨hφp, hψφ⟩ := hφ _ (.inr (mem_iUnion.2 ⟨c, p, hq, rfl⟩))
      rw [mfderivWithin_eq_mfderiv hu (hφp.comp p
          ((T.smooth_coupon c).mdifferentiable (by simp) p)),
        mfderivWithin_eq_mfderiv hu (((T'.smooth_coupon _).mdifferentiable (by simp) _).comp p
          (mdifferentiableAt_iff_differentiableAt.2 (hρ.differentiable (by simp) p))),
        mfderiv_comp p hφp ((T.smooth_coupon c).mdifferentiable (by simp) p),
        mfderiv_comp p ((T'.smooth_coupon _).mdifferentiable (by simp) _)
          (mdifferentiableAt_iff_differentiableAt.2 (hρ.differentiable (by simp) p)),
        mfderiv_eq_fderiv] at e₁
      intro v w hvw
      have hinj : Function.Injective (mfderiv I J φ (T.coupon c p)) := fun v w hvw => by
        have hd : MDifferentiableAt J I ψ (φ (T.coupon c p)) := (hψ.contMDiffAt (hU.mem_nhds
          (hTU (.inr (mem_iUnion.2 ⟨eC c, ρ p, hb.mapsTo hq, (hp p hq).symm⟩))))).mdifferentiableAt
            (by simp)
        have e₂ := mfderiv_comp (I := I) (T.coupon c p) hd hφp
        rw [hψφ.mfderiv_eq, mfderiv_id] at e₂
        exact (DFunLike.congr_fun e₂ v).trans
          ((congrArg (mfderiv J I ψ (φ (T.coupon c p))) hvw).trans
            (DFunLike.congr_fun e₂ w).symm)
      refine T.immersed_coupon c p hq (hinj ?_)
      exact (DFunLike.congr_fun e₁ v).trans
        ((congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) J (T'.coupon (eC c)) (ρ p)) hvw).trans
          (DFunLike.congr_fun e₁ w).symm)
    obtain ⟨k, hk, hkρ⟩ := exists_contDiff_leftInverse hρ isCompact_Icc hb.injOn hd
    have hkρ' : ∀ q ∈ Icc (0 : ℝ × ℝ) 1, ρ (k q) = q ∧ k q ∈ Icc (0 : ℝ × ℝ) 1 := fun q hq => by
      obtain ⟨p, hp', rfl⟩ := hb.surjOn hq
      rw [hkρ p hp']
      exact ⟨rfl, hp'⟩
    refine ⟨k, hk, BijOn.mk (fun q hq => (hkρ' q hq).2) ?_ ?_, fun q hq => ?_, fun q hq => ?_⟩
    · exact fun q hq q' hq' e => (hkρ' q hq).1.symm.trans ((congrArg ρ e).trans (hkρ' q' hq').1)
    · exact fun p hp' => ⟨ρ p, hb.mapsTo hp', hkρ p hp'⟩
    · have hq' := hq
      rw [hC c] at hq'
      have hmem : q ∈ Icc (0 : ℝ × ℝ) 1 := by
        rcases hq' with hv | ⟨a, rfl⟩
        · rcases hv with rfl | rfl | rfl | rfl <;>
            simp [Prod.le_def]
        · exact (T.label c).portPoint_mem a
      have := hkρ q hmem
      rwa [show ρ q = q from hfix hq'] at this
    · have := hp _ (hkρ' q hq).2
      rw [(hkρ' q hq).1] at this
      rw [← this]
      exact (hφ _ (.inr (mem_iUnion.2 ⟨c, _, (hkρ' q hq).2, rfl⟩))).2.self_of_nhds
  · intro i'
    obtain ⟨i, rfl⟩ := eL.surjective i'
    obtain ⟨h, F, H, hper⟩ := hl i
    rw [eL.symm_apply_apply]
    refine ⟨h.symm, _, H.symm hU hψ h.differentiable h.deriv_pos h.symm.smooth h.toFun_symm
      (mapsTo_univ _ _) (mapsTo_univ _ _) (fun x hx => hx.elim) (empty_subset _)
      (fun t ht => hφ _ (.inl (mem_iUnion.2 ⟨.inl i, t, ht, rfl⟩)))
      (fun t ht => hTU (hmem _ ht)) (fun t ht => hψi _ (hmem _ ht)), fun u t => ?_⟩
    show tangentMap J I ψ (F (1 - u, h.symm.toFun (t + 1))) = _
    rw [h.symm.map_add_one, hper]
  · intro i'
    obtain ⟨i, rfl⟩ := eE.surjective i'
    obtain ⟨h, F, H⟩ := he i
    rw [eE.symm_apply_apply]
    refine ⟨h.symm, _, H.symm hU hψ h.differentiable h.deriv_pos h.symm.smooth h.toFun_symm
      (show MapsTo h.toFun (Icc 0 1) (Icc 0 1) from fun x hx => h.mem_Icc hx)
      (show MapsTo h.symm.toFun (Icc 0 1) (Icc 0 1) from fun x hx => h.symm.mem_Icc hx) ?_
      (by rintro x (rfl | rfl) <;> exact ⟨by norm_num, by norm_num⟩)
      (fun t ht => hφ _ (.inl (mem_iUnion.2 ⟨.inr i, t, ht, rfl⟩)))
      (fun t ht => hTU (hmem _ ht)) (fun t ht => hψi _ (hmem _ ht))⟩
    rintro x (rfl | rfl) <;> simp [h.symm.map_zero, h.symm.map_one]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Being carried along a diffeomorphism is symmetric. -/
theorem IsCarriedBy.symm {φ : M ≃ₘ^∞⟮I, J⟯ N} (h : IsCarriedBy φ T T') :
    IsCarriedBy φ.symm T' T :=
  h.symm_of_leftInverse isOpen_univ (subset_univ _) φ.symm.contMDiff.contMDiffOn
    (fun y _ => (φ.symm.mfderivToContinuousLinearEquiv (by simp) y).injective) fun x _ =>
      ⟨φ.mdifferentiable (by simp) x, .of_eq (funext φ.symm_apply_apply)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The subset covered by a graph goes onto that covered by the graph it is carried to. -/
theorem IsCarriedBy.image_eq {f : M → N} (h : IsCarriedBy f T T') :
    f '' T.image = T'.image := by
  obtain ⟨eL, eE, eC, -, -, -, hc, hl, he⟩ := h
  have hs : ∀ e : T.Strand, f '' (T.curve e '' T.domain e) =
      T'.curve (Equiv.sumCongr eL eE e) '' T'.domain (Equiv.sumCongr eL eE e) := by
    rintro (i | i)
    · obtain ⟨ρ, F, ⟨hcur, -⟩, -⟩ := hl i
      rw [← image_comp, show (f ∘ T.curve (.inl i)) '' _ =
        (T'.curve (.inl (eL i)) ∘ ρ.toFun) '' _ from image_congr hcur, image_comp]
      show _ '' (ρ.toFun '' univ) = _
      rw [image_univ_of_surjective ρ.surjective]
      rfl
    · obtain ⟨ρ, F, hcur, -⟩ := he i
      rw [← image_comp, show (f ∘ T.curve (.inr i)) '' _ =
        (T'.curve (.inr (eE i)) ∘ ρ.toFun) '' _ from image_congr hcur, image_comp]
      show _ '' (ρ.toFun '' Icc 0 1) = _
      rw [show ρ.toFun '' Icc 0 1 = Icc 0 1 from Subset.antisymm
        (image_subset_iff.2 fun x hx => ρ.mem_Icc hx)
        fun y (hy : y ∈ Icc (0 : ℝ) 1) =>
          show y ∈ ρ.toFun '' Icc (0 : ℝ) 1 from ⟨_, ρ.symm.mem_Icc hy, ρ.toFun_symm y⟩]
      rfl
  have hq : ∀ c, f '' (T.coupon c '' Icc (0 : ℝ × ℝ) 1) =
      T'.coupon (eC c) '' Icc (0 : ℝ × ℝ) 1 := fun c => by
    obtain ⟨ρ, -, hb, -, hp⟩ := hc c
    rw [← image_comp, show (f ∘ T.coupon c) '' _ = (T'.coupon (eC c) ∘ ρ) '' _ from image_congr hp,
      image_comp, hb.image_eq]
  simp only [image, image_union, image_iUnion, hs, hq,
    (Equiv.sumCongr eL eE).surjective.iUnion_comp fun e => T'.curve e '' T'.domain e,
    eC.surjective.iUnion_comp fun c => T'.coupon c '' Icc (0 : ℝ × ℝ) 1]

end Canon.EmbeddedRibbonGraph

end
