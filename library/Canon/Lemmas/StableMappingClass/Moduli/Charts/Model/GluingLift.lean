/-
A chart at a glued curve mapped holomorphically into charts at the curves glued.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.Reorient
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.NodeChart
import Canon.Lemmas.StableMappingClass.Moduli.Covers.RestrictedModel
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Dimension
import Canon.Lemmas.StableMappingClass.Moduli.Maps.DisjointUnion
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Unstable

/-!
# Charts at glued curves

At a stable curve there is one chart serving all the ways in which the curve is glued: for each of
them a holomorphic map near the centre into the product of charts at the curves glued, such that a
curve keeping the joined nodes is glued from the curves at the image, and to first order the forms
of the remaining nodes are those of the nodes of the curves glued.

## Main results

* `IsGluingVia.exists_extend_automorphism`: automorphisms of a curve glued extend.
* `exists_nodeChart_gluingLift`.
-/

open Set Metric Filter Topology Function Module
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

variable {g n g' n' : ℕ}

/-- A part of a curve with two poles on every component contains a critical point. -/
theorem PartMap.nonempty_critical {C' : StableNodalCurve g' n'} {C : StableNodalCurve g n}
    (I : PartMap C' C) {F : CoverDiscs C} {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ}
    (hF : F.Normalises f P r) (hf0 : ∀ p ∈ P, f p = 0)
    (hmany : ∀ x, 2 ≤ ((P : Set C.carrier) ∩ connectedComponent x).ncard) :
    Nonempty (I.Critical F) := by
  obtain ⟨x⟩ := nonempty_carrier C'
  have h := (hF.isGenericCover hf0).ncard_critical (I.toFun x)
  have h2 := hmany (I.toFun x)
  obtain ⟨y, ⟨hy, hy2⟩, hyx⟩ := Set.nonempty_of_ncard_ne_zero
    (s := {y | y ∉ P ∧ RiemannSurface.order (fun z => f z - f y) y = ((2 : ℤ) : WithTop ℤ)} ∩
      connectedComponent (I.toFun x))
    fun h0 => absurd (h.symm.trans (congrArg Nat.cast h0)) (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, y = F.center (.inl (.inl j)) := by
    by_contra hj
    have h12 := (hF.regular y hy (not_exists.1 hj)).symm.trans hy2
    simp at h12
  exact ⟨j, I.isClopen_range.connectedComponent_subset (mem_range_self x) hyx⟩

variable {ι : Type} {gs ns : ι → ℕ} {C : StableNodalCurve g n}
  {Cs : ∀ v, StableNodalCurve (gs v) (ns v)} {joins : Set (Sym2 (Σ v, Fin (ns v)))}
  {leg : Fin n → Σ v, Fin (ns v)} {i : ∀ v, (Cs v).carrier → C.carrier}

attribute [local instance] sigmaChartedSpace riemannSurface_sigma

/-- **An automorphism of a curve glued extends to the glued curve** by the identity elsewhere. -/
theorem IsGluingVia.exists_extend_automorphism (hG : IsGluingVia C Cs joins leg i) (v : ι)
    {γ : Equiv.Perm (Cs v).carrier} (hγ : γ ∈ automorphisms (Cs v)) :
    ∃ Γ ∈ automorphisms C, (∀ x, Γ (i v x) = i v (γ x)) ∧ ∀ u, u ≠ v → ∀ x, Γ (i u x) = i u x := by
  classical
  obtain ⟨eγ, heγ, rfl⟩ := mem_automorphisms.1 hγ
  let φ : ∀ u, RiemannSurface.Biholomorph (Cs u).carrier (Cs u).carrier :=
    update (fun u => biholRefl (Cs u).carrier) v eγ
  have hφ : ∀ u, IsNodalIso (Cs u) (Cs u) (φ u) := fun u => by
    rcases eq_or_ne u v with rfl | hu
    · simpa [φ] using heγ
    · simpa [φ, hu] using isNodalIso_refl (Cs u)
  obtain ⟨E, hE⟩ := exists_biholomorph_of_bijective
    (mdifferentiable_of_comp_sigmaMk hG.mdifferentiable)
    (isOpenEmbedding_of_partition hG.isOpenEmbedding hG.bijective.1) hG.bijective
  obtain ⟨H, hH⟩ := exists_biholomorph_of_bijective
    (f := fun p : Σ u, (Cs u).carrier => i p.1 ((φ p.1).toEquiv p.2))
    (mdifferentiable_of_comp_sigmaMk fun u =>
      (hG.mdifferentiable u).comp (φ u).mdifferentiable_toFun)
    (isOpenEmbedding_of_partition
      (fun u => (hG.isOpenEmbedding u).comp (biholHomeomorph (φ u)).isOpenEmbedding)
      (hG.bijective.1.comp (Equiv.sigmaCongrRight fun u => (φ u).toEquiv).injective))
    (hG.bijective.comp (Equiv.sigmaCongrRight fun u => (φ u).toEquiv).bijective)
  have key : ∀ u x, (biholTrans (biholSymm E) H).toEquiv (i u x) = i u ((φ u).toEquiv x) :=
    fun u x => by
      have hs : E.toEquiv.symm (i u x) = ⟨u, x⟩ :=
        E.toEquiv.symm_apply_eq.2 (congrFun hE ⟨u, x⟩).symm
      show H.toEquiv (E.toEquiv.symm (i u x)) = _
      rw [hs, hH]
  refine ⟨_, ⟨biholTrans (biholSymm E) H, ⟨?_, fun j => ?_⟩, rfl⟩, fun x => ?_, fun u hu x => ?_⟩
  · have hm : ∀ p : Σ u, Fin (ns u),
        i p.1 ((φ p.1).toEquiv ((Cs p.1).mark p.2)) = i p.1 ((Cs p.1).mark p.2) := fun p =>
      congrArg _ ((hφ p.1).2 p.2).symm
    rw [hG.nodePairs_eq, image_union, image_iUnion]
    congr 1
    · refine iUnion_congr fun u => ?_
      conv_rhs => rw [← (hφ u).1]
      simp only [← image_comp, comp_def, Sym2.map_map, key]
    · simp only [← image_comp, comp_def, Sym2.map_map, key, hm]
  · rw [hG.mark_eq, key, ← (hφ _).2]
  · rw [key]
    simp [φ]
  · rw [key]
    simp [φ, hu, biholRefl]

/-- A curve glued has no more independent forms than the glued curve. -/
theorem IsGluingVia.finrank_holomorphicOneForms_le [Finite ι] (hG : IsGluingVia C Cs joins leg i)
    (v : ι) :
    finrank ℂ (RiemannSurface.holomorphicOneForms (Cs v).carrier) ≤
      finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) := by
  have := Fintype.ofFinite ι
  have := C.compactSpace
  have := fun u => (Cs u).compactSpace
  have : ∀ u, Finite (ConnectedComponents (Cs u).carrier) := fun u =>
    finite_connectedComponents (Cs u).carrier
  rw [finrank_holomorphicOneForms_eq_finsum_genus, finrank_holomorphicOneForms_eq_finsum_genus,
    (sum_genus_and_card_of_partition hG.isOpenEmbedding hG.bijective).1]
  exact Finset.single_le_sum (f := fun u => ∑ᶠ K : ConnectedComponents (Cs u).carrier,
    Surface.genus {x // ConnectedComponents.mk x = K}) (fun u _ => Nat.zero_le _)
    (Finset.mem_univ v)

open scoped Classical in
/-- The poles in a curve glued are as many as are needed there. -/
theorem IsGluingVia.le_ncard_poles [Finite ι] (hG : IsGluingVia C Cs joins leg i) {v : ι}
    (I : PartMap (Cs v) C) (hI : I.toFun = i v) {P : Finset C.carrier}
    (hmany : ∀ x, 2 * finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 +
      2 * C.nodes ≤ ((P : Set C.carrier) ∩ connectedComponent x).ncard) (x : (Cs v).carrier) :
    2 * finrank ℂ (RiemannSurface.holomorphicOneForms (Cs v).carrier) + 1 + 2 * (Cs v).nodes ≤
      ((I.poles P : Set (Cs v).carrier) ∩ connectedComponent x).ncard := by
  have h₁ := hG.finrank_holomorphicOneForms_le v
  have h₂ : (Cs v).nodes ≤ C.nodes := by
    simpa using Fintype.card_le_of_injective _ I.node_injective
  have h₃ := hmany (I.toFun x)
  have h₄ : (P : Set C.carrier) ∩ connectedComponent (I.toFun x) =
      I.toFun '' ((I.poles P : Set (Cs v).carrier) ∩ connectedComponent x) := by
    rw [hI, connectedComponent_apply hG.isOpenEmbedding hG.bijective, PartMap.poles,
      Finset.coe_preimage, ← hI, image_preimage_inter]
  rw [h₄, ncard_image_of_injective _ I.isOpenEmbedding.injective] at h₃
  omega

/-- **Charts serving all gluings.**  At every stable curve there is a chart with node parameters
such that, however the curve is glued from curves, there are charts with node parameters at these
and a holomorphic map into them from a neighbourhood of the centre: where the joined nodes are kept
the curve is glued from those at the image, and to first order the forms at the other nodes are
those of the curves glued. -/
theorem exists_nodeChart_gluingLift (hg : 2 < 2 * g + n) (C : StableNodalCurve g n) :
    ∃ (c : OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n))
      (ℓ : Fin C.nodes → (Fin (3 * g + n - 3) → ℂ) →L[ℂ] ℂ),
      c.toFun 0 = StableNodalCurve.Moduli.mk C ∧
      (∀ x ∈ c.source, ∀ C', StableNodalCurve.Moduli.mk C' = c.toFun x →
        Nat.card (automorphisms C') = c.stabilizerCard x) ∧
      HasFamilies c ∧ LiftsFamilies c ∧ Surjective (fun x k => ℓ k x) ∧
      (∀ (γ : c.G) k, ∃ j, ∀ x, ℓ k x = 0 → ℓ j (c.act γ x) = 0) ∧
      (∀ x ∈ c.source, ∀ C', StableNodalCurve.Moduli.mk C' = c.toFun x →
        C'.nodes = Nat.card {k // ℓ k x = 0}) ∧
      ∀ {ι : Type} [Finite ι] {gs ns : ι → ℕ} {joins : Set (Sym2 (Σ v, Fin (ns v)))}
        {leg : Fin n → Σ v, Fin (ns v)} (Cs : ∀ v, StableNodalCurve (gs v) (ns v))
        (i : ∀ v, (Cs v).carrier → C.carrier), IsGluingVia C Cs joins leg i →
      ∃ (c' : ∀ v, OrbifoldChart (3 * gs v + ns v - 3)
          (StableNodalCurve.Moduli (gs v) (ns v)))
        (ℓ' : ∀ v, Fin (Cs v).nodes → (Fin (3 * gs v + ns v - 3) → ℂ) →L[ℂ] ℂ)
        (κ : (Σ v, Fin (Cs v).nodes) → Fin C.nodes) (W : Set (Fin (3 * g + n - 3) → ℂ))
        (ψ : (Fin (3 * g + n - 3) → ℂ) → ∀ v, Fin (3 * gs v + ns v - 3) → ℂ),
        (∀ v, (c' v).toFun 0 = StableNodalCurve.Moduli.mk (Cs v) ∧
          (∀ x ∈ (c' v).source, ∀ C', StableNodalCurve.Moduli.mk C' = (c' v).toFun x →
            Nat.card (automorphisms C') = (c' v).stabilizerCard x) ∧
          HasFamilies (c' v) ∧ LiftsFamilies (c' v) ∧ Surjective (fun x k => ℓ' v k x) ∧
          (∀ (γ : (c' v).G) k, ∃ j, ∀ x, ℓ' v k x = 0 → ℓ' v j ((c' v).act γ x) = 0) ∧
          ∀ x ∈ (c' v).source, ∀ C', StableNodalCurve.Moduli.mk C' = (c' v).toFun x →
            C'.nodes = Nat.card {k // ℓ' v k x = 0}) ∧
        Injective κ ∧
        (∀ v j, s((C.node (κ ⟨v, j⟩)).1, (C.node (κ ⟨v, j⟩)).2) =
          Sym2.map (i v) s(((Cs v).node j).1, ((Cs v).node j).2)) ∧
        IsOpen W ∧ 0 ∈ W ∧ W ⊆ c.source ∧ ψ 0 = 0 ∧ DifferentiableOn ℂ ψ W ∧
        (∀ x ∈ W, ∀ v, ψ x v ∈ (c' v).source) ∧
        (∀ x ∈ W, (∀ k ∉ range κ, ℓ k x = 0) →
          ∃ (C' : StableNodalCurve g n) (Cs' : ∀ v, StableNodalCurve (gs v) (ns v)),
            StableNodalCurve.Moduli.mk C' = c.toFun x ∧
            (∀ v, StableNodalCurve.Moduli.mk (Cs' v) = (c' v).toFun (ψ x v)) ∧
            C'.IsGluing Cs' joins leg) ∧
        ∀ v j u, ℓ' v j (fderiv ℂ (fun x => ψ x v) 0 u) = ℓ (κ ⟨v, j⟩) u := by
  classical
  obtain ⟨F₀, f, P, r₀, hF₀, hf0, hk⟩ := exists_coverDiscs C
    (2 * finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 + 2 * C.nodes + 1)
  have hmany : ∀ x, 2 * finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 +
      2 * C.nodes ≤ ((P : Set C.carrier) ∩ connectedComponent x).ncard := fun x =>
    (Nat.le_succ _).trans (hk x)
  have := (hF₀.exists_isSliceData hf0 hg hmany).1
  obtain ⟨F, r, hF, hsep⟩ := hF₀.exists_separate
  obtain ⟨c, ℓ, hc0, hcard, hfam, hlifts, hℓ, hperm, hnodes, w, -, -, hw0, hwd, hw, hdw, -⟩ :=
    hF.exists_nodeChart hf0 hg hmany hsep
  refine ⟨c, ℓ, hc0, hcard, hfam, hlifts, hℓ, hperm, hnodes, ?_⟩
  intro ι _ gs ns joins leg Cs i hG
  choose κ₁ hκ₁ using hG.exists_node
  -- the branches of the nodes of the parts listed as in the glued curve
  let flip : ∀ v, Fin (Cs v).nodes → Bool := fun v j =>
    !decide (C.node (κ₁ v j) = (i v ((Cs v).node j).1, i v ((Cs v).node j).2))
  let Ds : ∀ v, StableNodalCurve (gs v) (ns v) := fun v => reorient (Cs v) (flip v)
  have hκ : ∀ v j, C.node (κ₁ v j) = (i v ((Ds v).node j).1, i v ((Ds v).node j).2) := by
    intro v j
    have h := hκ₁ v j
    simp only [Sym2.map_mk] at h
    by_cases hb : C.node (κ₁ v j) = (i v ((Cs v).node j).1, i v ((Cs v).node j).2)
    · simp [Ds, flip, reorient, hb]
    · rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact absurd (Prod.ext h₁ h₂) hb
      · simp [Ds, flip, reorient, hb, Prod.ext_iff, h₁, h₂]
  have hD : IsGluingVia C Ds joins leg i :=
    ⟨hG.covers, hG.mdifferentiable, hG.isOpenEmbedding, hG.bijective,
      hG.nodePairs_eq.trans (by simp only [Ds, nodePairs_reorient]; rfl), hG.mark_eq⟩
  choose I hI hIn using fun v => hD.exists_part (hκ v)
  have hD' : IsGluingVia C Ds joins leg fun v => (I v).toFun := by
    rw [funext hI]
    exact hD
  have hc : ∀ v, Nonempty ((I v).Critical F) := fun v =>
    (I v).nonempty_critical hF hf0 fun x => by have := hk x; omega
  have hN' : ∀ v, ((I v).restrict F (hc v)).Normalises (f ∘ (I v).toFun) ((I v).poles P) r :=
    fun v => (I v).normalises_restrict (hc v) hF
  have hsep' : ∀ v, ∀ γ ∈ automorphisms (Ds v), ∀ δ ∈ automorphisms (Ds v), γ ≠ δ →
      ∃ x ∈ ((I v).restrict F (hc v)).testSet (3 / 2),
        γ x ∈ ((I v).restrict F (hc v)).testSet (3 / 2) ∧ γ x ≠ δ x := by
    intro v γ hγ δ hδ hne
    obtain ⟨Γ, hΓ, hΓv, hΓu⟩ := hD.exists_extend_automorphism v hγ
    obtain ⟨Δ, hΔ, hΔv, hΔu⟩ := hD.exists_extend_automorphism v hδ
    obtain ⟨y, hy, hy', hy''⟩ := hsep Γ hΓ Δ hΔ fun h => hne (Equiv.ext fun x =>
      (hD.isOpenEmbedding v).injective ((hΓv x).symm.trans (h ▸ hΔv x)))
    obtain ⟨⟨u, x⟩, rfl⟩ := hD.bijective.2 y
    rcases eq_or_ne u v with rfl | hu
    · have h2 : (3 / 2 : ℝ) ≤ 2 := by norm_num
      refine ⟨x, ((I u).mem_testSet_restrict_iff (hc u) h2).2 (by rwa [hI]),
        ((I u).mem_testSet_restrict_iff (hc u) h2).2 (by rwa [hI, ← hΓv]), fun h => hy'' ?_⟩
      exact (hΓv x).trans ((congrArg _ h).trans (hΔv x).symm)
    · exact absurd ((hΓu u hu x).trans (hΔu u hu x).symm) hy''
  have hgs : ∀ v, 2 < 2 * gs v + ns v := fun v => by
    have := card_components_le (Ds v)
    omega
  choose c' ℓ' hc'0 hcard' hfam' hlifts' hℓ' hperm' hnodes' w' O lift hw'0 _ _ _ hO h0O hlift0
    hliftd hliftm hlift hdlift using fun v => (hN' v).exists_nodeChart
      (fun p hp => hf0 _ (Finset.mem_preimage.1 hp)) (hgs v)
      (hD.le_ncard_poles (I v) (hI v) hmany) (hsep' v)
  let L : ∀ v, Param F.crit C.nodes n →L[ℂ] Param (Fintype.card ((I v).Critical F))
      (Ds v).nodes (ns v) := fun v => (I v).paramMap F
  let W := c.source ∩ ⋂ v, (c.source ∩ (L v ∘ w) ⁻¹' O v)
  have hLw : ∀ v, DifferentiableOn ℂ (L v ∘ w) c.source := fun v =>
    (L v).differentiable.comp_differentiableOn hwd
  have hmem : ∀ {x}, x ∈ W → ∀ v, L v (w x) ∈ O v := fun hx v => (mem_iInter.1 hx.2 v).2
  refine ⟨c', ℓ', fun p => κ₁ p.1 p.2, W, fun x v => lift v (L v (w x)), fun v => ?_, ?_, hκ₁,
    c.isOpen_source.inter (isOpen_iInter_of_finite fun v =>
      (hLw v).continuousOn.isOpen_inter_preimage c.isOpen_source (hO v)), ?_,
    inter_subset_left, ?_, ?_, fun x hx v => hliftm v (hmem hx v), ?_, fun v j u => ?_⟩
  · exact ⟨(hc'0 v).trans (mk_reorient (Cs v) (flip v)), hcard' v, hfam' v, hlifts' v, hℓ' v,
      hperm' v, hnodes' v⟩
  · rintro ⟨v, j⟩ ⟨v', j'⟩ h
    simp only at h
    obtain rfl : v = v' := hD.eq_of_apply_eq (congrArg Prod.fst
      ((hκ v j).symm.trans ((congrArg C.node h).trans (hκ v' j'))))
    rw [← congrFun (hIn v) j, ← congrFun (hIn v) j'] at h
    rw [(I v).node_injective h]
  · refine ⟨c.zero_mem, mem_iInter.2 fun v => ⟨c.zero_mem, ?_⟩⟩
    simpa [hw0] using h0O v
  · funext v
    simp [hw0, hlift0]
  · exact differentiableOn_pi.2 fun v =>
      (hliftd v).comp ((hLw v).mono inter_subset_left) fun x hx => hmem hx v
  · intro x hx hkept
    obtain ⟨hwx, hcx, hzero⟩ := hw x hx.1
    choose hwv hcv using fun v => hlift v _ (hmem hx v)
    refine ⟨_, _, hcx.symm, fun v => (hcv v).symm,
      hD'.isGluing_curve hc hwv hwx ?_ ⟨f, P, r, hF⟩ fun v => ⟨_, _, _, hN' v⟩⟩
    intro v a p hp
    refine (hzero p.1).1 (hkept _ ?_)
    rintro ⟨⟨u, j⟩, hu⟩
    simp only at hu
    have hr : (toNodalCurve C).branch p ∈ range (i v) := by
      refine ⟨(Ds v).mark a, ?_⟩
      rw [← hI v, (I v).mark_eq, hp]
      rfl
    obtain ⟨y, hy⟩ : (toNodalCurve C).branch p ∈ range (i u) := by
      obtain ⟨k, b⟩ := p
      simp only at hu
      subst hu
      cases b <;> exact ⟨_, by simp [NodalCurve.branch, hκ u j]; rfl⟩
    obtain ⟨z, hz⟩ := hr
    obtain rfl := hD.eq_of_apply_eq (hy.trans hz.symm)
    exact (I u).mark_ne_node hp j ((congrFun (hIn u) j).trans hu)
  · have hs : c.source ∈ 𝓝 0 := c.isOpen_source.mem_nhds c.zero_mem
    have h0 : L v (w 0) = 0 := by rw [hw0, map_zero]
    have hl : HasFDerivAt (lift v) (fderiv ℂ (lift v) 0) (L v (w 0)) := by
      rw [h0]
      exact ((hliftd v).differentiableAt ((hO v).mem_nhds (h0O v))).hasFDerivAt
    have hd := hl.comp 0 ((L v).hasFDerivAt.comp 0 (hwd.differentiableAt hs).hasFDerivAt)
    rw [show (fun x => lift v (L v (w x))) = lift v ∘ L v ∘ w from rfl, hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    rw [← hdw, ← congrFun (hIn v) j]
    exact hdlift v j _

end StableMappingClass.Moduli
