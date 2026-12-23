import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HomologySphereDet
import Mathlib.Geometry.Manifold.HasGroupoid

/-!
# Characters of a surgery off a closed set

Let a closed set of the sphere miss the link. A homomorphism to any group of the group
of the complement of the link and the set that kills the longitudes of all thin tubes extends to
the group of the surgery off the image of the set, onto which the group of that complement maps.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_hom_offSet`
-/

noncomputable section

open Set Topology Filter Metric
open scoped Manifold ContDiff

namespace Canon

open SolidTorusCore Link Link.IsOpenTubeFamily

/-- An action by translations of a group on itself comes from a homomorphism. -/
theorem exists_hom_of_mulRight {A B G : Type*} [Group A] [Group B] [Group G] (f : A →* B)
    (hf : Function.Surjective f) (Q : A →* G) (Φ : B →* Equiv.Perm G)
    (h : ∀ a, Φ (f a) = Equiv.mulRight (Q a)⁻¹) : ∃ χ : B →* G, ∀ a, χ (f a) = Q a := by
  have key : ∀ a, (Φ (f a) 1)⁻¹ = Q a := fun a => by
    rw [h]; simp [Equiv.coe_mulRight]
  refine ⟨MonoidHom.mk' (fun b => (Φ b 1)⁻¹) fun b b' => ?_, key⟩
  obtain ⟨a, rfl⟩ := hf b
  obtain ⟨a', rfl⟩ := hf b'
  rw [← map_mul f, key, key, key, map_mul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}

namespace Link

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : SphereThree → M} {σ : Fin L.numComponents → ℝ × ℂ → M} {Z : Set SphereThree}

/-- The exterior map of a surgery gluing, from the complement of the link and a further set to the
surgery off the image of that set. -/
def IsSurgeryGluing.offSetMap (g : L.IsSurgeryGluing o τ ψ σ) (hZ : Disjoint Z L.sphereImage) :
    C(↥(L.sphereImage ∪ Z)ᶜ, ↥(ψ '' Z)ᶜ) where
  toFun q := ⟨ψ q.1, fun ⟨_, hz, e⟩ => q.2 (Or.inr (g.exterior_injective
    (fun h => disjoint_left.1 hZ hz h) (fun h => q.2 (Or.inl h)) e ▸ hz))⟩
  continuous_toFun := (g.exteriorMap.continuous.comp
    (continuous_inclusion (s := (L.sphereImage ∪ Z)ᶜ) (t := L.sphereImageᶜ)
      (compl_subset_compl.2 subset_union_left))).subtype_mk _

/-- A homomorphism of the group of the complement of a link and a closed set that kills the
longitudes of all thin tubes extends to the surgery off the image of the set, and the group of
the complement maps onto the group of this space. -/
theorem IsSurgeryGluing.exists_hom_offSet (g : L.IsSurgeryGluing o τ ψ σ) (hZc : IsClosed Z)
    (hZ : Disjoint Z L.sphereImage) [PathConnectedSpace ↥(L.sphereImage ∪ Z)ᶜ]
    (u₀ : ↥(L.sphereImage ∪ Z)ᶜ) {G : Type*} [Group G]
    (Q : FundamentalGroup ↥(L.sphereImage ∪ Z)ᶜ u₀ →* G)
    (hQ : ∀ i, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (y : ↥(L.sphereImage ∪ Z)ᶜ) (c : Path u₀ y)
      (l : Path y y), (∀ t : unitInterval, (l t).1 = toSphereThree (τ i ((t : ℝ), (r : ℂ)))) →
        Q (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm))) = 1) :
    Function.Surjective (FundamentalGroup.map (g.offSetMap hZ) u₀) ∧
      ∃ χ : FundamentalGroup ↥(ψ '' Z)ᶜ (g.offSetMap hZ u₀) →* G,
        ∀ a, χ (FundamentalGroup.map (g.offSetMap hZ) u₀ a) = Q a := by
  have := g.t2Space
  obtain ⟨hT, hTd, -, hm, hE⟩ := g.exists_coresHomeomorph
  let E : ↥(L.sphereImage)ᶜ ≃ₜ coresCompl (newSolidTorus σ) := hE.homeomorph
  let T := newSolidTorus σ
  let X : Set M := (ψ '' Z)ᶜ
  have hZsub : Z ⊆ L.sphereImageᶜ := fun z hz h => disjoint_left.1 hZ hz h
  have hψZ : IsCompact (ψ '' Z) := by
    have e : ψ '' Z = g.exteriorMap '' (Subtype.val ⁻¹' Z) := by
      ext p
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hZsub hz⟩, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨z.1, hz, rfl⟩
    rw [e]
    exact ((Topology.IsEmbedding.subtypeVal.isCompact_iff).2 (by
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hZsub]
      exact hZc.isCompact)).image g.exteriorMap.continuous
  have hXo : IsOpen X := hψZ.isClosed.isOpen_compl
  -- radii at which the new solid tori miss the set
  have hthin : ∀ i, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p : SolidTorus, ‖(p.2 : ℂ)‖ ≤ r → T i p ∈ X := by
    intro i
    have hK : IsCompact (T i ⁻¹' (ψ '' Z)) :=
      (hψZ.isClosed.preimage (hT i).continuous).isCompact
    have hpos : ∀ p ∈ T i ⁻¹' (ψ '' Z), 0 < ‖(p.2 : ℂ)‖ := fun p hp => by
      refine norm_pos_iff.2 fun h0 => g.core_notMem i (Complex.arg p.1 / (2 * Real.pi)) ?_
      obtain ⟨z, hz, e⟩ := hp
      exact ⟨z, hZsub hz, e.trans (by simp [T, newSolidTorus, onSolidTorus, h0])⟩
    obtain ⟨ρ, hρ, hle⟩ : ∃ ρ > 0, ∀ p ∈ T i ⁻¹' (ψ '' Z), ρ ≤ ‖(p.2 : ℂ)‖ := by
      rcases (T i ⁻¹' (ψ '' Z)).eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun p hp => absurd hp (he ▸ notMem_empty p)⟩
      · obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne
          (f := fun p : SolidTorus => ‖(p.2 : ℂ)‖) (by fun_prop)
        exact ⟨_, hpos q hq, fun p hp => hmin hp⟩
    filter_upwards [Ioo_mem_nhdsGT hρ] with r hr p hp
    exact fun h => (hle p h).not_gt (hp.trans_lt hr.2)
  obtain ⟨r, ⟨⟨hr, hr1⟩, hrX⟩, hrQ⟩ := (((eventually_mem_set.2 (Ioc_mem_nhdsGT one_pos)).and
    (eventually_all.2 hthin)).and (eventually_all.2 hQ)).exists
  have hscale : ∀ p : SolidTorus, ‖(r : ℂ) * (p.2 : ℂ)‖ ≤ r := fun p => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 p.2.2)
  let s : SolidTorus → SolidTorus := fun p =>
    (p.1, ⟨(r : ℂ) * (p.2 : ℂ), mem_closedBall_zero_iff.2 ((hscale p).trans hr1)⟩)
  have hsc : Continuous s := continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)
  have hsi : Function.Injective s := fun p q e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne')
      (congrArg (fun z : SolidTorus => (z.2 : ℂ)) e :)))
  let h : Fin L.numComponents → SolidTorus → X := fun i p => ⟨T i (s p), hrX i _ (hscale p)⟩
  have : T2Space X := inferInstance
  have hh : ∀ i, IsClosedEmbedding (h i) := fun i =>
    (((hT i).continuous.comp hsc).subtype_mk _).isClosedEmbedding
      fun p q e => hsi ((hT i).injective (congrArg Subtype.val e))
  have hhd : ∀ i j p q, h i p = h j q → i = j := fun i j p q e =>
    hTd i j _ _ (congrArg Subtype.val e)
  have hho : ∀ i, IsOpen (h i '' SolidTorus.openPart) := fun i => by
    have e : h i '' SolidTorus.openPart =
        Subtype.val ⁻¹' (σ i '' (tubeCover ⁻¹' (univ ×ˢ ball 0 r))) := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨(Complex.arg p.1 / (2 * Real.pi), (r : ℂ) * p.2), ⟨mem_univ _, ?_⟩, rfl⟩
        rw [mem_ball_zero_iff]
        show ‖(r : ℂ) * (p.2 : ℂ)‖ < r
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
        exact mul_lt_of_lt_one_right hr (show ‖(p.2 : ℂ)‖ < 1 from hp)
      · rintro ⟨q, ⟨-, hq⟩, e⟩
        have hn : ‖(r : ℂ)⁻¹ * q.2‖ < 1 := by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le,
            inv_mul_lt_iff₀ hr, mul_one]
          exact mem_ball_zero_iff.1 hq
        refine ⟨((tubeCover q).1, ⟨(r : ℂ)⁻¹ * q.2, mem_closedBall_zero_iff.2 hn.le⟩), hn,
          Subtype.ext ?_⟩
        rw [← e]
        show onSolidTorus (σ i) ((tubeCover q).1, (r : ℂ) * ((r : ℂ)⁻¹ * q.2)) = σ i q
        rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne'), one_mul]
        exact onSolidTorus_tubeCover (g.solid_periodic i) q
    rw [e]
    exact ((IsLocalDiffeomorph.isLocalHomeomorph
      fun p => g.solid_localDiffeomorph i p).isOpenMap _
      ((isOpen_univ.prod isOpen_ball).preimage (by unfold tubeCover; fun_prop))).preimage
        continuous_subtype_val
  -- off these tori lies the complement of the link and the set
  have hcores : coresCompl h = Subtype.val ⁻¹' coresCompl T := by
    have e : ∀ i z, (h i (SolidTorus.core z)).1 = T i (SolidTorus.core z) := fun i z =>
      congrArg (T i) (Prod.ext rfl (Subtype.ext (by simp [s, SolidTorus.core])))
    ext x
    simp only [coresCompl, mem_preimage, mem_compl_iff, mem_iUnion, mem_range, Function.comp_apply,
      Subtype.ext_iff, e]
  have hJ : ∀ q, g.offSetMap hZ q ∈ coresCompl h := fun q => by
    rw [hcores]; exact hm ⟨q.1, fun hq => q.2 (Or.inl hq)⟩
  have hback : ∀ x : coresCompl h, x.1.1 ∈ coresCompl T := fun x => hcores.subset x.2
  have hE' : ∀ y, ψ (E.symm y).1 = y.1 := fun y =>
    congrArg Subtype.val (E.apply_symm_apply y)
  have hbackZ : ∀ x : coresCompl h,
      (E.symm ⟨x.1.1, hback x⟩).1 ∈ (L.sphereImage ∪ Z)ᶜ := fun x hx => by
    rcases hx with hx | hx
    · exact (E.symm ⟨x.1.1, hback x⟩).2 hx
    · exact x.1.2 ⟨_, hx, hE' _⟩
  let e : ↥(L.sphereImage ∪ Z)ᶜ ≃ₜ coresCompl h :=
    { toFun := fun q => ⟨g.offSetMap hZ q, hJ q⟩
      invFun := fun x => ⟨(E.symm ⟨x.1.1, hback x⟩).1, hbackZ x⟩
      left_inv := fun q => Subtype.ext (by
        show (E.symm ⟨ψ q.1, _⟩).1 = q.1
        exact congrArg Subtype.val (E.symm_apply_apply ⟨q.1, fun hq => q.2 (Or.inl hq)⟩))
      right_inv := fun x => Subtype.ext (Subtype.ext (hE' _))
      continuous_toFun := (g.offSetMap hZ).continuous.subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (E.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_mk _ }
  have : PathConnectedSpace (coresCompl h) := e.surjective.pathConnectedSpace e.continuous
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : LocallyPathConnectedSpace X := hXo.locallyPathConnectedSpace
  let O : TopologicalSpace.Opens M := ⟨X, hXo⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X :=
    (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) O)
  let R : C(↥(coresCompl h), ↥(L.sphereImage ∪ Z)ᶜ) := ⟨e.symm, e.symm.continuous⟩
  have hR : R (e u₀) = u₀ := e.symm_apply_apply u₀
  let Q' : FundamentalGroup (coresCompl h) (e u₀) →* G := Q.comp (FundamentalGroup.mapOfEq R hR)
  have hkill : ∀ i, KillsLoopsThrough Q' (coresMeridian hh hhd i) := fun i => by
    let c := PathConnectedSpace.somePath (e u₀) (coresMeridian hh hhd i 1)
    refine killsLoopsThrough_of_curve Q' _ c ?_
    show Q (FundamentalGroup.mapOfEq R hR _) = 1
    rw [mapOfEq_conj R hR]
    refine hrQ i _ _ _ fun t => ?_
    let x := coresMeridian hh hhd i (circlePath t)
    show (E.symm ⟨x.1.1, hback x⟩).1 = _
    have hoff : toSphereThree (τ i ((t : ℝ), (r : ℂ))) ∈ L.sphereImageᶜ := fun hq => by
      obtain ⟨j, a, he⟩ := g.tubes.mem_sphereImage_iff.1 hq
      have := sphereTube_eq g.tubes (he.trans (show toSphereThree (τ i ((t : ℝ), (r : ℂ))) =
        sphereTube τ i (tubeCover ((t : ℝ), (r : ℂ))) from
          congrArg toSphereThree (onSolidTorus_tubeCover (g.tubes.periodic i) _).symm))
      have h0 : (0 : ℂ) = (r : ℂ) := congrArg Prod.snd this.2
      exact hr.ne (by exact_mod_cast h0)
    refine congrArg Subtype.val (E.injective (a₂ := ⟨_, hoff⟩) ?_)
    rw [E.apply_symm_apply]
    refine Subtype.ext ?_
    show onSolidTorus (σ i) (1, (r : ℂ) * ((circlePath t : Circle) : ℂ)) = ψ _
    rw [g.onSolidTorus_eq i 1 (circlePath t) hr, Circle.coe_one, mul_one]
    exact congrArg (fun p => ψ (toSphereThree p))
      (onSolidTorus_tubeCover (g.tubes.periodic i) ((t : ℝ), (r : ℂ)))
  have hU := isOpen_coresCompl hh
  obtain ⟨Φ, hΦ⟩ := Canon.exists_perm_extending Q' hU
    (fun p hp V hV => by
      obtain ⟨i, a, δ, h0, hδ, hpW, hWV⟩ := exists_piece_subset_cores hh hp hV
      exact ⟨_, isOpen_image_piece (hh i) (hho i) a hδ, hpW, hWV,
        isPathConnected_piece_coresCompl hh hhd i a h0 hδ⟩)
    fun p => by
      by_cases hp : p ∈ coresCompl h
      · obtain ⟨V, hV, hnull⟩ :=
          exists_nhds_loops_nullhomotopic (EuclideanSpace ℝ (Fin 3)) hU ⟨p, hp⟩
        refine ⟨Subtype.val '' V, hU.isOpenMap_subtype_val.image_mem_nhds hV, fun a c l hl => ?_⟩
        have hl' := Path.Homotopic.Quotient.eq.2 (hnull a l fun t => by
          obtain ⟨y, hy, e⟩ := hl t
          rwa [← Subtype.val_injective e])
        rw [show Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm) =
            Path.Homotopic.Quotient.refl _ by
          simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hl']]
        exact map_one Q'
      · obtain ⟨i, a, δ, -, hδ, hpW, -⟩ := exists_piece_subset_cores hh hp Filter.univ_mem
        exact ⟨_, (isOpen_image_piece (hh i) (hho i) a hδ).mem_nhds hpW, fun b c l hl =>
          kills_piece hh hhd Q' (hkill i) hδ c l hl⟩
  let J := g.offSetMap hZ
  have hsurj : Function.Surjective (FundamentalGroup.map J u₀) := fun γ => by
    obtain ⟨β, rfl⟩ := surjective_map_coresCompl hh hhd hho (e u₀) γ
    obtain ⟨α, rfl⟩ := surjective_map_of_homotopic_id
      (f := (⟨e, e.continuous⟩ : C(↥(L.sphereImage ∪ Z)ᶜ, ↥(coresCompl h))))
      (r := R) hR
      (by rw [show ContinuousMap.comp ⟨e, e.continuous⟩ R = ContinuousMap.id _ from
        ContinuousMap.ext e.apply_symm_apply]) β
    exact ⟨α, fundamentalGroup_map_comp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(coresCompl h, X))
      ⟨e, e.continuous⟩ α⟩
  refine ⟨hsurj, exists_hom_of_mulRight _ hsurj Q Φ fun a => ?_⟩
  refine ((congrArg Φ (fundamentalGroup_map_comp
    (⟨Subtype.val, continuous_subtype_val⟩ : C(coresCompl h, X))
    (⟨e, e.continuous⟩ : C(↥(L.sphereImage ∪ Z)ᶜ, ↥(coresCompl h))) a)).trans (hΦ _)).trans ?_
  congr 3
  show Q (FundamentalGroup.mapOfEq R hR _) = _
  refine congrArg Q ?_
  rw [FundamentalGroup.mapOfEq_apply]
  induction a using Quotient.inductionOn with | _ q
  exact congrArg _ (Path.ext (funext fun t => e.symm_apply_apply (q t)))

end Link

end Canon

end
