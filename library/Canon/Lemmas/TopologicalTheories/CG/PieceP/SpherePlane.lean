/-
The sphere of the trace without a point is a plane.
-/
import Canon.Lemmas.TopologicalTheories.CG.PieceP.DegreePieces

/-!
# The sphere of the trace without a point

The sphere of the trace is the disc with the core of the handle glued on along the knot.
Without the centre of the core it is a plane: the unit disc goes to the disc and the outside,
inverted, to the punctured core.

## Main results

* `FarTopology.CG.exists_spherePlane`: the plane.
-/

open Set Metric Topology Function TopManifold TopManifold.SolidTorusGluing
open scoped Manifold

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {Q : Type} [TopologicalSpace Q] [CompactSpace Q]
  {e : C(Sphere₃, Q)} {D : Set Q}

/-- **The sphere without a point is a plane.** -/
theorem exists_spherePlane (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (hD : IsSliceDisc D (e '' L.carrier)) :
    ∃ x₀ ∈ traceSphere T e D, ∃ g : C(ℝ × ℝ, Glued (e ∘ T.circleTubeMap) handleTorus),
      IsEmbedding g ∧ range g = traceSphere T e D \ {x₀} := by
  have := hQ.t2Space
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  have := t2Space_glued hQ hj isTopologicalManifold_handle isEmbedding_handleTorus
  set l := inlMap (e ∘ T.circleTubeMap) handleTorus
  set r := inrMap (e ∘ T.circleTubeMap) handleTorus
  have hl : Injective l :=
    (isClosedEmbedding_inlMap hQ hj isTopologicalManifold_handle isEmbedding_handleTorus).injective
  have hr : IsClosedEmbedding r :=
    isClosedEmbedding_inrMap hQ hj isTopologicalManifold_handle isEmbedding_handleTorus
  -- the knot in the two parametrisations
  let c : C(Circle, Q) :=
    ⟨fun u => e (T.circleTubeMap (u, 0)), e.continuous.comp (by fun_prop)⟩
  have hc : IsEmbedding c := (c.continuous.isClosedEmbedding fun u v h =>
    (Prod.ext_iff.1 (T.isOpenEmbedding_circleTubeMap.injective (he.injective h))).1).isEmbedding
  have hcK : range c = e '' L.carrier := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      refine mem_image_of_mem e (mem_iUnion.2 ⟨0, u.1.arg, ?_⟩)
      rw [← T.core, ← T.circleTubeMap_exp, Circle.exp_arg]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ⟨Circle.exp t, congrArg e ((T.circleTubeMap_exp t 0).trans (T.core 0 t))⟩
  obtain ⟨-, d, hd⟩ := id hD
  let dQ : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Q) :=
    ⟨fun p => (d p : Q), continuous_subtype_val.comp d.continuous⟩
  have hdQ : Injective dQ := fun p q h => d.injective (Subtype.ext h)
  have hdir : ∀ s : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      dQ ⟨s, sphere_subset_closedBall s.2⟩ ∈ range c := fun s => by
    rw [hcK, ← hd]
    exact mem_image_of_mem (fun p => (d p : Q)) (mem_sphere_zero_iff_norm.1 s.2)
  let δ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle) :=
    ⟨fun s => hc.toHomeomorph.symm ⟨_, hdir s⟩, hc.toHomeomorph.symm.continuous.comp
      ((dQ.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _)⟩
  have hδ : ∀ s, c (δ s) = dQ ⟨s, sphere_subset_closedBall s.2⟩ := fun s =>
    congrArg Subtype.val (hc.toHomeomorph.apply_symm_apply ⟨_, hdir s⟩)
  have hδinj : Injective δ := fun s t h => Subtype.ext (congrArg Subtype.val
    (hdQ (((hδ s).symm.trans (congrArg c h)).trans (hδ t))) :)
  -- the outer part
  let Out : Set (EuclideanSpace ℝ (Fin 2)) := {v | 1 ≤ ‖v‖}
  have hpos : ∀ v : ↥Out, ‖(v : EuclideanSpace ℝ (Fin 2))‖ ≠ 0 := fun v =>
    (one_pos.trans_le v.2).ne'
  let dir : C(↥Out, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun v => ⟨‖v.1‖⁻¹ • v.1, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos v)])⟩,
      (((continuous_norm.comp continuous_subtype_val).inv₀ hpos).smul
        continuous_subtype_val).subtype_mk _⟩
  let core : C(↥Out, Handle) :=
    ⟨fun v => ⟨(0, ‖v.1‖⁻¹ • (δ (dir v) : ℂ)), mem_closedBall_zero_iff.2 (by
      rw [Prod.norm_mk, norm_zero, norm_smul, Circle.norm_coe, mul_one, norm_inv, norm_norm]
      exact max_le zero_le_one (inv_le_one_of_one_le₀ v.2))⟩,
      ((continuous_const.prodMk (((continuous_norm.comp continuous_subtype_val).inv₀ hpos).smul
        (continuous_subtype_val.comp (δ.continuous.comp dir.continuous)))).subtype_mk _)⟩
  have hcore : ∀ v, ‖(core v).1.2‖ = ‖(v : EuclideanSpace ℝ (Fin 2))‖⁻¹ := fun v => by
    show ‖(‖v.1‖⁻¹ • (δ (dir v) : ℂ))‖ = _
    rw [norm_smul, Circle.norm_coe, mul_one, norm_inv, norm_norm]
  let G : EuclideanSpace ℝ (Fin 2) → Glued (e ∘ T.circleTubeMap) handleTorus := fun v =>
    if h : ‖v‖ ≤ 1 then l (dQ ⟨v, mem_closedBall_zero_iff.2 h⟩)
    else r (core ⟨v, (lt_of_not_ge h).le⟩)
  have hG₁ : ∀ v (h : ‖v‖ ≤ 1), G v = l (dQ ⟨v, mem_closedBall_zero_iff.2 h⟩) :=
    fun v h => dif_pos h
  have hseam : ∀ (x : Q) (p : Handle), l x = r p → ‖p.1.2‖ = 1 := fun x p h => by
    obtain ⟨q, hq, -, rfl⟩ :=
      (inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).1 h
    rw [handleTorus_of_norm_le hq]
    exact Circle.norm_coe q.1
  have hG₂ : ∀ v : ↥Out, G v = r (core v) := fun v => by
    by_cases h : ‖(v : EuclideanSpace ℝ (Fin 2))‖ ≤ 1
    · have h1 := le_antisymm h v.2
      rw [hG₁ _ h]
      refine (inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).2
        ⟨(δ (dir v), 0), by simp, ?_, Subtype.ext ?_⟩
      · refine (hδ (dir v)).trans (congrArg dQ (Subtype.ext ?_))
        show ‖v.1‖⁻¹ • v.1 = v.1
        rw [h1, inv_one, one_smul]
      · rw [handleTorus_of_norm_le (by simp)]
        show ((0 : ℂ), (δ (dir v) : ℂ)) = (0, ‖v.1‖⁻¹ • (δ (dir v) : ℂ))
        rw [h1, inv_one, one_smul]
    · exact dif_neg h
  -- continuity
  have hGc : Continuous G := by
    rw [← continuousOn_univ, ← (eq_univ_of_forall fun v => (le_total ‖v‖ 1).imp id id :
      {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ ≤ 1} ∪ Out = univ)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le continuous_norm continuous_const)
      (isClosed_le continuous_const continuous_norm)
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (l.continuous.comp (dQ.continuous.comp (continuous_subtype_val.subtype_mk
        fun v => mem_closedBall_zero_iff.2 v.2))).congr fun v => (hG₁ v.1 v.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (r.continuous.comp core.continuous).congr fun v => (hG₂ v).symm
  -- injectivity
  have hmix : ∀ v w, ‖v‖ ≤ 1 → 1 < ‖w‖ → G v ≠ G w := fun v w hv hw h => by
    rw [hG₁ v hv, hG₂ ⟨w, hw.le⟩] at h
    have h1 := hseam _ _ h
    rw [hcore, inv_eq_one] at h1
    exact hw.ne' h1
  have hGi : Injective G := fun v w h => by
    rcases le_or_gt ‖v‖ 1 with hv | hv <;> rcases le_or_gt ‖w‖ 1 with hw | hw
    · rw [hG₁ v hv, hG₁ w hw] at h
      exact congrArg Subtype.val (hdQ (hl h))
    · exact absurd h (hmix v w hv hw)
    · exact absurd h.symm (hmix w v hw hv)
    · rw [hG₂ ⟨v, hv.le⟩, hG₂ ⟨w, hw.le⟩] at h
      have h2 := hr.injective h
      have hn : ‖v‖ = ‖w‖ := by
        have h3 := congrArg (fun p : Handle => ‖p.1.2‖) h2
        simpa only [hcore, inv_inj] using h3
      have h3 : ‖v‖⁻¹ • (δ (dir ⟨v, hv.le⟩) : ℂ) = ‖v‖⁻¹ • (δ (dir ⟨w, hw.le⟩) : ℂ) :=
        (Prod.ext_iff.1 (congrArg Subtype.val h2)).2.trans (by rw [hn]; rfl)
      have hne : ‖v‖⁻¹ ≠ 0 := inv_ne_zero (one_pos.trans hv).ne'
      have h4 : ‖v‖⁻¹ • v = ‖w‖⁻¹ • w :=
        congrArg Subtype.val (hδinj (Circle.ext (smul_right_injective ℂ hne h3)))
      rw [← hn] at h4
      exact smul_right_injective _ hne h4
  -- the range
  let p₀ : Handle := ⟨(0, 0), mem_closedBall_self zero_le_one⟩
  have hGrange : range G = traceSphere T e D \ {r p₀} := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      rcases le_or_gt ‖v‖ 1 with hv | hv
      · rw [hG₁ v hv]
        exact ⟨Or.inl ⟨_, (d _).2, rfl⟩, fun h => by simpa [p₀] using hseam _ _ h⟩
      · rw [hG₂ ⟨v, hv.le⟩]
        refine ⟨Or.inr ⟨_, rfl, rfl⟩, fun h => ?_⟩
        have h1 := congrArg (fun p : Handle => ‖p.1.2‖) (hr.injective h)
        simp only [hcore, p₀, norm_zero, inv_eq_zero] at h1
        exact (one_pos.trans hv).ne' h1
    · rintro _ ⟨⟨y, hy, rfl⟩ | ⟨p, hp : p.1.1 = 0, rfl⟩, hne⟩
      · exact ⟨d.symm ⟨y, hy⟩, (hG₁ _ (mem_closedBall_zero_iff.1 (d.symm ⟨y, hy⟩).2)).trans
          (congrArg l (congrArg Subtype.val (d.apply_symm_apply ⟨y, hy⟩)))⟩
      · have hp2 : p.1.2 ≠ 0 := fun h => hne (congrArg r (Subtype.ext (Prod.ext hp h)))
        obtain ⟨⟨s, hsb⟩, hs, hsu⟩ : c (Complex.circleArg p.1.2) ∈
            (fun q => (d q : Q)) '' {q | ‖(q : EuclideanSpace ℝ (Fin 2))‖ = 1} := by
          rw [hd, ← hcK]
          exact mem_range_self _
        have hs1 : ‖s‖ = 1 := hs
        have hw : 0 < ‖p.1.2‖ := norm_pos_iff.2 hp2
        have hnv : ‖‖p.1.2‖⁻¹ • s‖ = ‖p.1.2‖⁻¹ := by
          rw [norm_smul, norm_inv, norm_norm, hs1, mul_one]
        let v : ↥Out := ⟨‖p.1.2‖⁻¹ • s,
          show (1 : ℝ) ≤ ‖‖p.1.2‖⁻¹ • s‖ from
            ((one_le_inv₀ hw).2 (norm_snd_handle p)).trans_eq hnv.symm⟩
        have hdv : dir v = ⟨s, mem_sphere_zero_iff_norm.2 hs1⟩ := Subtype.ext (by
          show ‖‖p.1.2‖⁻¹ • s‖⁻¹ • ‖p.1.2‖⁻¹ • s = s
          rw [hnv, inv_inv, smul_inv_smul₀ hw.ne'])
        have hδv : δ (dir v) = Complex.circleArg p.1.2 := hc.injective <| by
          rw [hδ, ← hsu]
          simp only [hdv]
          rfl
        refine ⟨v, (hG₂ v).trans (congrArg r (Subtype.ext (Prod.ext hp.symm ?_)))⟩
        show ‖‖p.1.2‖⁻¹ • s‖⁻¹ • (δ (dir v) : ℂ) = p.1.2
        rw [hnv, inv_inv, hδv, Complex.real_smul]
        exact Complex.norm_mul_circleArg p.1.2
  -- inducing
  have hGe : IsEmbedding G := by
    refine ⟨isInducing_iff_nhds.2 fun v => le_antisymm (hGc.tendsto v).le_comap ?_, hGi⟩
    intro U hU
    set R := max ‖v‖ 1 + 1
    have hR : ‖v‖ < R ∧ 1 < R :=
      ⟨(le_max_left _ _).trans_lt (lt_add_one _), (le_max_right _ _).trans_lt (lt_add_one _)⟩
    let O : Set (Glued (e ∘ T.circleTubeMap) handleTorus) :=
      (r '' {p | p.1.1 = 0 ∧ ‖p.1.2‖ ≤ R⁻¹} ∪ G '' (closedBall 0 R \ interior U))ᶜ
    have hOo : IsOpen O := ((hr.isClosedMap _ (IsClosed.and (isClosed_eq (by fun_prop)
      continuous_const) (isClosed_le (by fun_prop) continuous_const))).union
      (((isCompact_closedBall _ _).diff isOpen_interior).image hGc).isClosed).isOpen_compl
    refine Filter.mem_comap.2 ⟨O, hOo.mem_nhds ?_, fun w hw => ?_⟩
    · rintro (⟨p, ⟨-, hp⟩, h⟩ | ⟨w, hw, h⟩)
      · rcases le_or_gt ‖v‖ 1 with hv | hv
        · rw [hG₁ v hv] at h
          rw [hseam _ _ h.symm] at hp
          exact hp.not_gt (inv_lt_one_of_one_lt₀ hR.2)
        · rw [hG₂ ⟨v, hv.le⟩] at h
          rw [hr.injective h, hcore] at hp
          exact hp.not_gt ((inv_lt_inv₀ (one_pos.trans hR.2) (one_pos.trans hv)).2 hR.1)
      · exact hw.2 (hGi h ▸ mem_interior_iff_mem_nhds.2 hU)
    · by_contra hwU
      rcases le_or_gt R ‖w‖ with hwR | hwR
      · have hw1 : 1 ≤ ‖w‖ := hR.2.le.trans hwR
        refine hw (Or.inl ⟨core ⟨w, hw1⟩, ⟨rfl, ?_⟩, (hG₂ ⟨w, hw1⟩).symm⟩)
        rw [hcore]
        exact inv_anti₀ (one_pos.trans hR.2) hwR
      · exact hw (Or.inr ⟨w, ⟨mem_closedBall_zero_iff.2 hwR.le,
          fun h => hwU (interior_subset h)⟩, rfl⟩)
  let ψ : ℝ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    Complex.equivRealProdCLM.toHomeomorph.symm.trans
      Complex.orthonormalBasisOneI.repr.toHomeomorph
  exact ⟨r p₀, Or.inr ⟨p₀, rfl, rfl⟩, ⟨G ∘ ψ, hGc.comp ψ.continuous⟩, hGe.comp ψ.isEmbedding,
    (ψ.surjective.range_comp G).trans hGrange⟩

end FarTopology.CG
