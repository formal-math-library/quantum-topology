import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.LoopDisc
import Canon.Other.Proofs.Lemmas.Manifold.Circle.Power
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Retraction
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere

/-!
# Spheres in a surgery that meet the new core in one point or in none

Let `ψ` carry the complement of a knot in the 3-sphere onto the complement of the core of a new
solid torus, the longitude becoming the meridian. A tame sphere that misses the new core bounds a
ball, on the side away from the knot. A sphere that meets the new solid torus in one meridian disc
makes the longitude null-homotopic in the exterior, so the knot is an unknot.

## Main results

* `Canon.exists_ball_disjoint`: the ball of a sphere in the 3-sphere away from a connected set;
* `Canon.boundsBall_of_disjoint_newCore`
* `Canon.isUnknotInSphere_of_meridianDisc`
-/

noncomputable section

open Set Metric Topology

namespace Canon

/-- A compact two-sided surface has collars inside each of its neighbourhoods. -/
theorem IsTwoSided.exists_collar_subset {M : Type*} [TopologicalSpace M] {S U : Set M}
    (h : IsTwoSided S) (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ c : S × Ioo (-1 : ℝ) 1 → M, IsOpenEmbedding c ∧ (∀ x : S, c (x, ⟨0, by simp⟩) = x) ∧
      range c ⊆ U := by
  obtain ⟨b, hb, hb₀⟩ := h
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := S))
    (isCompact_singleton (x := (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1))) (hU.preimage hb.continuous)
    (fun q hq => by
      rw [mem_preimage, show q = (q.1, ⟨0, by simp⟩) from Prod.ext rfl hq.2, hb₀]
      exact hSU q.1.2)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv _ (h0 rfl)
  obtain ⟨δ, hδ, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ ε :=
    ⟨min 1 ε, lt_min one_pos hε, min_le_left _ _, min_le_right _ _⟩
  let m : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1 := fun t => ⟨δ * t, by
    constructor <;> nlinarith [t.2.1, t.2.2]⟩
  have hm : IsOpenEmbedding m :=
    IsOpenEmbedding.of_comp _ isOpen_Ioo.isOpenEmbedding_subtypeVal
      ((Homeomorph.mulLeft₀ δ hδ.ne').isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal)
  refine ⟨b ∘ Prod.map id m, hb.comp (IsOpenEmbedding.id.prodMap hm), fun x => ?_, ?_⟩
  · show b (x, m ⟨0, by simp⟩) = x
    rw [show m ⟨0, by simp⟩ = ⟨0, by simp⟩ from Subtype.ext (mul_zero δ), hb₀]
  · rintro _ ⟨⟨x, t⟩, rfl⟩
    refine huv (mk_mem_prod (hu (mem_univ x)) (hball ?_))
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
    show |δ * (t : ℝ) - 0| < ε
    rw [sub_zero, abs_mul, abs_of_pos hδ]
    nlinarith [abs_lt.2 t.2, abs_nonneg (t : ℝ)]

/-- A tame sphere in the 3-sphere bounds a ball that avoids a given connected set off it. -/
theorem exists_ball_disjoint {S K : Set SphereThree}
    (g : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hS : IsTwoSided S)
    (hK : IsPreconnected K) (hne : K.Nonempty) (hd : Disjoint S K) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → SphereThree, IsEmbedding f ∧
      f '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ = 1} = S ∧ Disjoint (range f) K := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  obtain ⟨p, hp⟩ := hne
  have : CompactSpace S := g.symm.compactSpace
  obtain ⟨c, hc, hc₀, hcp⟩ := hS.exists_collar_subset (isCompact_iff_compactSpace.2 ‹_›)
    isOpen_compl_singleton (fun x hx => fun e : x = p => disjoint_left.1 hd hx (e ▸ hp))
  let e := stereographic' 3 p
  have hes : e.source = {p}ᶜ := stereographic'_source p
  have het : e.target = univ := stereographic'_target p
  have hcs : ∀ q, c q ∈ e.source := fun q => hes.symm.subset (hcp (mem_range_self q))
  let d : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioo (-1 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun q => e (c (g.symm q.1, q.2))
  have hd' : IsOpenEmbedding d := by
    have h := hc.comp (g.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding
    refine .of_continuous_injective_isOpenMap
      (e.continuousOn.comp_continuous h.continuous fun q => hcs _)
      (fun q q' hqq => h.injective (e.injOn (hcs _) (hcs _) hqq)) fun V hV => ?_
    show IsOpen ((e ∘ (c ∘ g.symm.prodCongr (Homeomorph.refl (Ioo (-1 : ℝ) 1)))) '' V)
    rw [image_comp]
    exact e.isOpen_image_of_subset_source (h.isOpenMap V hV)
      (image_subset_iff.2 fun q _ => hcs _)
  obtain ⟨B, hBc, hfr, -, -, -, φ, hφ⟩ :=
    exists_ball_of_collar one_lt_rank_euclideanSpace_three hd'
  have hmem : ∀ v, e.symm v ∈ e.source := fun v => e.map_target (het.symm ▸ mem_univ v)
  have hfrS : e.symm '' frontier B = S := by
    rw [hfr, ← range_comp]
    refine subset_antisymm (range_subset_iff.2 fun u => ?_) fun x hx => ⟨g ⟨x, hx⟩, ?_⟩
    · show e.symm (e (c (g.symm u, _))) ∈ S
      rw [e.left_inv (hcs _), hc₀]
      exact (g.symm u).2
    · show e.symm (e (c (g.symm (g ⟨x, hx⟩), _))) = x
      rw [e.left_inv (hcs _), g.symm_apply_apply, hc₀]
  -- the inside of the ball and the rest separate the connected set
  have hsym : IsOpenEmbedding e.symm :=
    e.symm.isOpenEmbedding (by rw [e.symm_source, het])
  have hBK : IsClosed (e.symm '' B) := (hBc.image hsym.continuous).isClosed
  have hsub : K ⊆ (e.symm '' B)ᶜ := by
    refine (hK.subset_or_subset hBK.isOpen_compl (hsym.isOpenMap _ isOpen_interior)
      (disjoint_compl_left.mono_right (image_mono interior_subset)) fun x hx => ?_).resolve_right
        fun h => ?_
    · by_cases hxB : x ∈ e.symm '' B
      · obtain ⟨v, hv, rfl⟩ := hxB
        refine Or.inr ⟨v, by_contra fun hvi => ?_, rfl⟩
        exact disjoint_left.1 hd (hfrS.subset ⟨v, ⟨subset_closure hv, hvi⟩, rfl⟩) hx
      · exact Or.inl hxB
    · obtain ⟨v, -, hv⟩ := h hp
      exact hes.subset (hmem v) hv
  have hinj : InjOn e.symm B := hsym.injective.injOn
  have : CompactSpace B := isCompact_iff_compactSpace.1 hBc
  refine ⟨fun v => e.symm (φ.symm v : B), (hsym.isEmbedding.comp IsEmbedding.subtypeVal).comp
    φ.symm.isEmbedding, ?_, disjoint_left.2 ?_⟩
  · rw [← hfrS]
    refine subset_antisymm (image_subset_iff.2 fun v hv => ⟨_, (hφ _).1 ?_, rfl⟩) ?_
    · rwa [φ.apply_symm_apply]
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨φ ⟨x, hBc.isClosed.frontier_subset hx⟩, (hφ _).2 hx, by simp⟩
  · rintro _ ⟨v, rfl⟩ hK'
    exact hsub hK' ⟨_, (φ.symm v).2, rfl⟩

variable {N : Type*} [TopologicalSpace N] {f : Circle × ℂ → SphereThree} {σ : Circle × ℂ → N}
  {ψ : SphereThree → N}

/-- A sphere that misses the core of the new solid torus bounds a ball. -/
theorem boundsBall_of_disjoint_newCore (hf : IsOpenEmbedding f)
    (hψ : IsOpenEmbedding ((coreCircle f)ᶜ.domRestrict ψ))
    (himg : ψ '' (coreCircle f)ᶜ = (coreCircle σ)ᶜ) {S : Set N}
    (g : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hS : IsTwoSided S)
    (hd : Disjoint S (coreCircle σ)) : BoundsBall S := by
  have hrange : range ((coreCircle f)ᶜ.domRestrict ψ) = (coreCircle σ)ᶜ := by
    rw [← himg, domRestrict_eq, range_comp, Subtype.range_coe]
  have : CompactSpace S := g.symm.compactSpace
  have hsub : S ⊆ range ((coreCircle f)ᶜ.domRestrict ψ) := by
    rw [hrange]; exact fun x hx => disjoint_left.1 hd hx
  obtain ⟨c, hc, hc₀, hcU⟩ := hS.exists_collar_subset (isCompact_iff_compactSpace.2 ‹_›)
    hψ.isOpen_range hsub
  -- the sphere and its collar pulled back
  set h := hψ.isEmbedding.toHomeomorph
  set S' : Set SphereThree := (coreCircle f)ᶜ ∩ ψ ⁻¹' S
  let j : S' ≃ₜ S :=
    { toFun := fun x => ⟨ψ x, x.2.2⟩
      invFun := fun y => ⟨h.symm ⟨y, hsub y.2⟩, (h.symm ⟨y, hsub y.2⟩).2, by
        rw [mem_preimage]
        convert y.2
        exact congrArg Subtype.val (h.apply_symm_apply _)⟩
      left_inv := fun x => Subtype.ext (congrArg (Subtype.val : ↥(coreCircle f)ᶜ → SphereThree)
        (h.symm_apply_eq.2
        (Subtype.ext rfl : (⟨ψ x, _⟩ : range ((coreCircle f)ᶜ.domRestrict ψ)) = h ⟨x, x.2.1⟩)))
      right_inv := fun y => Subtype.ext (congrArg
        (Subtype.val : range ((coreCircle f)ᶜ.domRestrict ψ) → N) (h.apply_symm_apply _))
      continuous_toFun := ((hψ.continuous.comp
        (continuous_subtype_val.subtype_mk fun x : S' => x.2.1))).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (h.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  have hC : IsOpen (coreCircle f)ᶜ := (isCompact_range (hf.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  let c' : S' × Ioo (-1 : ℝ) 1 → SphereThree := fun q =>
    (h.symm ⟨c (j q.1, q.2), hcU (mem_range_self _)⟩).1
  have hc' : IsOpenEmbedding c' := by
    refine hC.isOpenEmbedding_subtypeVal.comp (h.symm.isOpenEmbedding.comp ?_)
    exact IsOpenEmbedding.of_comp _ hψ.isOpen_range.isOpenEmbedding_subtypeVal
      (hc.comp (j.prodCongr (Homeomorph.refl _)).isOpenEmbedding)
  have hS' : IsTwoSided S' := ⟨c', hc', fun x => by
    refine congrArg Subtype.val (h.symm_apply_eq.2 (Subtype.ext ?_) :
      _ = (⟨x, x.2.1⟩ : ↥(coreCircle f)ᶜ))
    exact hc₀ (j x)⟩
  have hconn : IsPreconnected (coreCircle f) := by
    have : PreconnectedSpace Circle :=
      (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
    exact isPreconnected_range (hf.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨b, hb, hbS, hbK⟩ := exists_ball_disjoint (j.trans g) hS' hconn
    (range_nonempty _) (disjoint_left.2 fun x hx => hx.1)
  have hmem : ∀ v, b v ∈ (coreCircle f)ᶜ := fun v => disjoint_left.1 hbK (mem_range_self v)
  refine ⟨fun v => ψ (b v), hψ.isEmbedding.comp (hb.codRestrict _ hmem), ?_⟩
  rw [show (fun v => ψ (b v)) = ψ ∘ b from rfl, image_comp, hbS]
  refine subset_antisymm (image_subset_iff.2 fun x hx => hx.2) fun y hy => ?_
  exact ⟨(j.symm ⟨y, hy⟩).1, (j.symm ⟨y, hy⟩).2, congrArg Subtype.val (j.apply_symm_apply ⟨y, hy⟩)⟩

/-- **One meridian disc makes an unknot.** If a sphere meets the new solid torus in one meridian
disc only, the longitude of the tube is null-homotopic in the exterior and the core is an
unknot. -/
theorem isUnknotInSphere_of_meridianDisc {τ : SolidTorus → SphereThree} (hτ : IsSmoothTube τ)
    (hτf : ∀ q : SolidTorus, τ q = f (q.1, q.2))
    (hψ : IsOpenEmbedding ((coreCircle f)ᶜ.domRestrict ψ))
    (himg : ψ '' (coreCircle f)ᶜ = (coreCircle σ)ᶜ)
    (hσ : IsOpenEmbedding σ)
    (hglue : ∀ (u : Circle) (x : ℂ), x ≠ 0 → ψ (f (u, x)) = σ (exchangeCircles (u, x)))
    {S : Set N} (g : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {z : Circle}
    (hz : ∀ (p : Circle) (w : ℂ), σ (p, w) ∈ S ↔ p = z) :
    IsUnknotInSphere (tubeCore τ) := by
  have hT : IsTube τ := let ⟨F, hF, _, _, hFτ⟩ := hτ; ⟨F, hF, hFτ⟩
  have hcore : coreCircle f = tubeCore τ :=
    congrArg range (funext fun p : Circle => (hτf (SolidTorus.core p)).symm)
  obtain ⟨r, hr⟩ := hT.exists_retraction
  set o : S := ⟨σ (z, 0), (hz z 0).2 rfl⟩
  have hoff : ∀ x : ({o}ᶜ : Set S), (x.1 : N) ∈ range ((coreCircle f)ᶜ.domRestrict ψ) := by
    intro x
    rw [domRestrict_eq, range_comp, Subtype.range_coe, himg]
    rintro ⟨p, hp⟩
    obtain rfl : p = z := (hz p 0).1 (by
      have hxS := x.1.2
      rw [← hp] at hxS
      exact hxS)
    exact x.2 (Subtype.ext hp.symm)
  let h := hψ.isEmbedding.toHomeomorph
  let lift : C(({o}ᶜ : Set S), ↥(tubeCore τ)ᶜ) :=
    ⟨fun x => ⟨(h.symm ⟨x.1, hoff x⟩).1, hcore ▸ (h.symm ⟨x.1, hoff x⟩).2⟩,
      (continuous_subtype_val.comp (h.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_mk _⟩
  -- the meridian of the new solid torus in the sphere
  let m : C(Circle, ({o}ᶜ : Set S)) :=
    ⟨fun u => ⟨⟨σ (z, (u : ℂ)), (hz z u).2 rfl⟩, fun e => Circle.coe_ne_zero u
      (congrArg Prod.snd (hσ.injective (congrArg Subtype.val e)))⟩,
      ((hσ.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk
        _).subtype_mk _⟩
  have hE : knotExterior τ = (τ '' SolidTorus.openPart)ᶜ := by
    simp only [tubeExterior, iUnion_const]
  let γ : C(Circle, Torus) := ⟨fun u => (u, z), by fun_prop⟩
  have hγ : ¬γ.Nullhomotopic := fun hn => one_ne_zero (Circle.eq_zero_of_nullhomotopic_zpow
    (n := 1) (f := (⟨Prod.fst, continuous_fst⟩ : C(Torus, Circle)).comp γ)
    (fun u => (zpow_one u).symm) (hn.comp_right _))
  let i : C(knotExterior τ, ↥(τ '' SolidTorus.openPart)ᶜ) :=
    ⟨Set.inclusion hE.subset, continuous_inclusion hE.subset⟩
  refine isUnknotInSphere_of_nullhomotopic hτ hγ (i.comp (r.comp (lift.comp m))) (fun u => ?_) ?_
  · -- the meridian is the longitude
    have hexch : exchangeCircles (u, (z : ℂ)) = (z, (u : ℂ)) :=
      Prod.ext (Circle.exp_arg z) (by simp [exchangeCircles, Circle.norm_coe])
    have hlift : lift (m u) = knotExteriorToCompl τ (hT.isTubeFamily.boundaryTorus () (u, z)) := by
      refine Subtype.ext ?_
      have hmem : f (u, (z : ℂ)) ∈ (coreCircle f)ᶜ := fun ⟨p, hp⟩ => by
        have hp' : τ (SolidTorus.core p) = τ (SolidTorus.boundaryMap (u, z)) := by
          rw [hτf, hτf]; exact hp
        exact Circle.coe_ne_zero z
          (congrArg (fun q : SolidTorus => (q.2 : ℂ)) (hT.isEmbedding.injective hp')).symm
      refine (congrArg Subtype.val (h.symm_apply_eq.2 (Subtype.ext ?_) :
        h.symm _ = (⟨f (u, (z : ℂ)), hmem⟩ : ↥(coreCircle f)ᶜ))).trans
          (hτf (SolidTorus.boundaryMap (u, z))).symm
      show σ (z, (u : ℂ)) = ψ (f (u, (z : ℂ)))
      rw [hglue u z (Circle.coe_ne_zero z), hexch]
    show ((r (lift (m u))) : SphereThree) = _
    rw [hlift, hr]
    rfl
  · -- the sphere less a point is contractible
    have : ContractibleSpace ({g o}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
      contractibleSpace_sphere_compl (mem_sphere_zero_iff_norm.1 (g o).2)
    have : ContractibleSpace ({o}ᶜ : Set S) :=
      (g.subtype (p := fun x => x ∈ ({o}ᶜ : Set S)) (q := fun y => y ∈ ({g o}ᶜ : Set _))
        fun x => by simp [g.injective.eq_iff]).contractibleSpace
    have hm : m.Nullhomotopic := by
      obtain ⟨x, hx⟩ := id_nullhomotopic ({o}ᶜ : Set S)
      exact ⟨x, hx.comp (ContinuousMap.Homotopic.refl m)⟩
    exact hm.comp_right (i.comp (r.comp lift))

end Canon
