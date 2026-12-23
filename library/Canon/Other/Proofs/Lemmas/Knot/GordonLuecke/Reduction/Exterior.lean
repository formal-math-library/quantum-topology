import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Reduction.Absorb
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Reduction.TubeImage

/-!
# From the complements to the exteriors

A homeomorphism between the complements of two tame knots in the three-sphere makes both knots
unknots, or gives a homeomorphism of tube exteriors: when the second knot lies in the solid torus
bounded by the image of a boundary torus, the region between that torus and a small tube of the
second knot is a product, and absorbing it leaves the map unchanged on an open set.

## Main results

* `Canon.GordonLuecke.isUnknotInSphere_or_exists_homeomorph_knotExterior`
-/

noncomputable section

open Set Metric Topology Function
open scoped unitInterval

namespace Canon.GordonLuecke

open SolidTorus Smoothing

variable {f f₂ : Circle × ℂ → SphereThree}

/-- A homeomorphism of knot complements gives one of exteriors, unless the first knot is an
unknot. -/
theorem isUnknotInSphere_or_exists_homeomorph_of_openPartialHomeomorph (hf : IsOpenEmbedding f)
    (hf₂ : IsOpenEmbedding f₂) (E : OpenPartialHomeomorph SphereThree SphereThree)
    (hEs : E.source = (range fun z => f (z, 0))ᶜ) (hEt : E.target = (range fun z => f₂ (z, 0))ᶜ) :
    IsUnknotInSphere (range fun z => f (z, 0)) ∨ ∃ f₃ : Circle × ℂ → SphereThree,
      IsOpenEmbedding f₃ ∧ (range fun z => f₃ (z, 0)) = (range fun z => f₂ (z, 0)) ∧
      ∃ (h : knotExterior (fun p : SolidTorus => f (p.1, p.2)) ≃ₜ
          knotExterior (fun p : SolidTorus => f₃ (p.1, p.2))) (θ : Torus ≃ₜ Torus),
        (∀ (t : Torus) ht,
          (h ⟨f (t.1, t.2), ht⟩ : SphereThree) = f₃ ((θ t).1, (θ t).2)) ∧
        ∃ U : Set SphereThree, IsOpen U ∧ U.Nonempty ∧ U ⊆ E.source ∧
          ∀ x ∈ U, ∃ hx, (h ⟨x, hx⟩ : SphereThree) = E x := by
  obtain hu | ⟨g, hg, hK₂, hEX, M, hM⟩ := isUnknotInSphere_or_exists_tube_image hf hf₂ E hEs hEt
  · exact Or.inl hu
  right
  obtain ⟨r, ⟨hr0, -⟩, hr⟩ := exists_pos_image_subset hf₂.continuous
    (hg.isOpenMap _ (isOpen_univ.prod isOpen_ball)) fun z => hK₂ ⟨z, rfl⟩
  set K := range fun z => f (z, 0) with hK
  set K₂ := range fun z => f₂ (z, 0) with hK₂def
  let f₃ : Circle × ℂ → SphereThree := f₂ ∘ squeezeTube r
  have hf₃ : IsOpenEmbedding f₃ := hf₂.comp (isOpenEmbedding_squeezeTube r)
  have hcore : (range fun z => f₃ (z, 0)) = K₂ := by simp [f₃, hK₂def]
  have hall : ∀ p, f₃ p ∈ g '' (univ ×ˢ ball 0 1) := fun p => hr ⟨squeezeTube r p,
    ⟨mem_univ _, mem_closedBall_zero_iff.2 (norm_squeezeTube_lt hr0 p).le⟩, rfl⟩
  have hsub : ∀ s : Set (Circle × ℂ), f₃ '' s ⊆ g '' (univ ×ˢ ball 0 1) := fun s =>
    image_subset_iff.2 fun p _ => hall p
  set X := knotExterior (fun p : SolidTorus => f (p.1, p.2))
  have hX : X = (f '' (univ ×ˢ ball 0 1))ᶜ := knotExterior_eq f
  have hXs : X ⊆ E.source := fun x hx => hEs ▸ fun ⟨z, hz⟩ =>
    hX.le hx ⟨(z, 0), ⟨mem_univ _, by simp⟩, hz⟩
  have hg1 := hEX.trans (knotExterior_eq g)
  -- the punctured solid torus goes onto the solid torus off the second knot
  set C := g ⁻¹' (f₃ '' (univ ×ˢ {0})) with hC
  have hC' : ∀ p, p ∈ C ↔ g p ∈ K₂ := fun p => by
    rw [hC, mem_preimage, ← hcore]
    exact ⟨fun ⟨⟨z, w⟩, ⟨_, hw⟩, e⟩ => ⟨z, by rw [mem_singleton_iff] at hw; subst hw; exact e⟩,
      fun ⟨z, e⟩ => ⟨(z, 0), ⟨mem_univ _, rfl⟩, e⟩⟩
  let F₁ : {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ (univ : Set Circle) ×ˢ {0}} → SphereThree :=
    fun p => E (f (p.1.1, p.1.2))
  have hF₁s : ∀ p : {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ (univ : Set Circle) ×ˢ {0}},
      f (p.1.1, p.1.2) ∈ E.source := fun p => hEs ▸ fun ⟨z, hz⟩ =>
    p.2 ⟨mem_univ _, (congrArg Prod.snd (hf.injective hz)).symm⟩
  have hval : IsEmbedding fun p : SolidTorus => (p.1, (p.2 : ℂ)) :=
    IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have hF₁ : IsEmbedding F₁ := by
    let j : {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ (univ : Set Circle) ×ˢ {0}} → E.source :=
      fun p => ⟨_, hF₁s p⟩
    have hj : IsEmbedding j :=
      ((hf.isEmbedding.comp hval).comp IsEmbedding.subtypeVal).codRestrict _ hF₁s
    exact (IsEmbedding.subtypeVal.comp E.toHomeomorphSourceTarget.isEmbedding).comp hj
  let F₂ : {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ C} → SphereThree := fun p => g (p.1.1, p.1.2)
  have hF₂ : IsEmbedding F₂ := (hg.isEmbedding.comp hval).comp IsEmbedding.subtypeVal
  have hrange : range F₁ = range F₂ := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      have ht : F₁ p ∉ K₂ := by
        have := E.map_source (hF₁s p)
        rwa [hEt] at this
      obtain ⟨q, hq, e⟩ : F₁ p ∈ g '' (univ ×ˢ closedBall 0 1) := by
        rcases (mem_closedBall_zero_iff.1 p.1.2.2).lt_or_eq with h' | h'
        · refine image_mono (prod_mono_right ball_subset_closedBall) ?_
          by_contra h
          obtain ⟨x, hx, e⟩ := hg1.ge h
          rw [E.injOn (hXs hx) (hF₁s p) e] at hx
          exact hX.le hx ⟨_, ⟨mem_univ _, mem_ball_zero_iff.2 h'⟩, rfl⟩
        · obtain ⟨u, hu⟩ := M.surjective (p.1.1, ⟨p.1.2, mem_sphere_zero_iff_norm.2 h'⟩)
          refine ⟨(u.1, (u.2 : ℂ)), ⟨mem_univ _, by simp [Circle.norm_coe]⟩, ?_⟩
          rw [← hM u, hu]
      exact ⟨⟨(q.1, ⟨q.2, hq.2⟩), fun h => ht (e ▸ (hC' _).1 h)⟩, e⟩
    · rintro ⟨q, rfl⟩
      have ht : F₂ q ∈ E.target := hEt ▸ fun h => q.2 ((hC' _).2 h)
      rcases (mem_closedBall_zero_iff.1 q.1.2.2).lt_or_eq with h' | h'
      · have hx : E.symm (F₂ q) ∈ f '' (univ ×ˢ ball 0 1) := by
          by_contra h
          have h2 := hg1.le (mem_image_of_mem E (hX.ge h))
          rw [E.right_inv ht] at h2
          exact h2 ⟨_, ⟨mem_univ _, mem_ball_zero_iff.2 h'⟩, rfl⟩
        obtain ⟨p, ⟨-, hp⟩, e⟩ := hx
        refine ⟨⟨(p.1, ⟨p.2, ball_subset_closedBall hp⟩), fun h => ?_⟩, ?_⟩
        · have h2 := E.map_target ht
          rw [← e, hEs] at h2
          exact h2 ⟨p.1, congrArg f (Prod.ext rfl h.2.symm)⟩
        · show E (f (p.1, p.2)) = _
          rw [e, E.right_inv ht]
      · set u : Torus := (q.1.1, ⟨q.1.2, mem_sphere_zero_iff_norm.2 h'⟩)
        refine ⟨⟨boundaryMap (M u), fun h => Circle.coe_ne_zero (M u).2 h.2⟩, ?_⟩
        exact hM u
  let Θ := hF₁.toHomeomorph.trans
    ((Homeomorph.setCongr hrange).trans hF₂.toHomeomorph.symm)
  have hΘ : ∀ p, F₂ (Θ p) = F₁ p := fun p =>
    congrArg Subtype.val (hF₂.toHomeomorph.apply_symm_apply _)
  have hbC : ∀ u : Torus, (u.1, (u.2 : ℂ)) ∉ C := fun u h =>
    boundary_notMem_image_ball hg u (hK₂ ((hC' _).1 h))
  let ι₀ : C(Torus, {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ C}) :=
    ⟨fun u => ⟨boundaryMap u, hbC u⟩,
      (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)).subtype_mk _⟩
  let A : C(Torus, {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ (univ : Set Circle) ×ˢ {0}}) :=
    ⟨fun x => ⟨boundaryMap x, fun h => Circle.coe_ne_zero x.2 h.2⟩,
      (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)).subtype_mk _⟩
  have hπ : ∀ x, Bijective (FundamentalGroup.map ι₀ x) := by
    intro x
    have hι : ι₀ = ((⟨Θ, Θ.continuous⟩ : C(_, _)).comp A).comp (M : C(Torus, Torus)) :=
      ContinuousMap.ext fun u => hF₂.injective (by
        show g (u.1, (u.2 : ℂ)) = F₂ (Θ (A (M u)))
        rw [hΘ]
        exact (hM u).symm)
    have hE : ∀ {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] (k : P ≃ₜ Q) (z : P),
        Bijective (FundamentalGroup.map (⟨k, k.continuous⟩ : C(P, Q)) z) := fun k z =>
      (FundamentalGroupoidFunctor.equivOfHomotopyEquiv k.toHomotopyEquiv).fullyFaithfulFunctor
        |>.map_bijective _ _
    rw [hι]
    convert ((hE Θ _).comp (bijective_map_boundary_compl_core A (fun _ => rfl) (M x))).comp
      (hE M x) using 1
    funext γ
    exact (Path.Homotopic.Quotient.map_comp).trans Path.Homotopic.Quotient.map_comp
  obtain ⟨k, hk, hk0, hk1, hkr⟩ := exists_product_of_bijective_nested handleStraightens hg hf₃
    (hsub _) hC.symm ι₀ (fun _ => rfl) hπ
  obtain ⟨-, -, -, b, hbc, hbi, hb⟩ := exists_parallelMap_fills hg hf₃ (hsub _) hk.continuous
    hk.injective hk0 hk1 fun w => (hkr.le (mem_range_self w)).2
  have hk1e : IsEmbedding fun u : Torus => k (u, 1) :=
    hk.isEmbedding.comp (isEmbedding_prodMkLeft 1)
  obtain ⟨M₁, hM₁⟩ := exists_homeomorph_of_range_eq hk1e
    (hf₃.continuous.comp (by fun_prop : Continuous fun v : Torus => (v.1, (v.2 : ℂ))))
    (hf₃.injective.comp fun u v h =>
      Prod.ext (Prod.ext_iff.1 h).1 (Subtype.ext (Prod.ext_iff.1 h).2))
    (Subset.antisymm (range_subset_iff.2 fun u => by
        obtain ⟨p, ⟨-, hp⟩, e⟩ := hk1 u
        exact ⟨(p.1, ⟨p.2, hp⟩), e⟩)
      (range_subset_iff.2 fun v => ⟨b v, hb v⟩))
  obtain ⟨Ψ, hΨid, hΨb⟩ := exists_homeomorph_knotExterior_of_product hg hk hk0 hkr (hsub _)
  let η : X ≃ₜ knotExterior (fun p : SolidTorus => g (p.1, p.2)) :=
    ((Homeomorph.setCongr rfl).trans
      (E.homeomorphOfImageSubsetSource hXs hEX))
  have hη : ∀ x : X, (η x : SphereThree) = E x := fun x => rfl
  refine ⟨f₃, hf₃, hcore, η.trans Ψ, M.symm.trans M₁.symm, fun t ht => ?_,
    E.source ∩ E ⁻¹' (g '' (univ ×ˢ closedBall 0 2))ᶜ, ?_, ?_, inter_subset_left, fun x hx => ?_⟩
  · set u := M.symm t with hu
    have h1 : η ⟨f (t.1, t.2), ht⟩ = ⟨g (u.1, (u.2 : ℂ)), (knotExterior_eq g).ge
        (boundary_notMem_image_ball hg u)⟩ := Subtype.ext (by
      show E (f (t.1, (t.2 : ℂ))) = g (u.1, (u.2 : ℂ))
      rw [← hM u, hu, M.apply_symm_apply])
    show (Ψ (η ⟨_, ht⟩) : SphereThree) = f₃ ((M₁.symm u).1, (M₁.symm u).2)
    rw [h1, hΨb]
    exact (congrArg (fun v => k (v, 1)) (M₁.apply_symm_apply u).symm).trans (hM₁ _)
  · exact E.isOpen_inter_preimage
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image hg.continuous).isClosed.isOpen_compl
  · have hout : g (1, 3) ∉ g '' (univ ×ˢ closedBall (0 : ℂ) 2) := by
      rintro ⟨q, ⟨-, hq⟩, e⟩
      rw [hg.injective e, mem_closedBall_zero_iff] at hq
      norm_num at hq
    have ht : g (1, 3) ∈ E.target := hEt ▸ fun h => hout
      (image_mono (prod_mono_right (ball_subset_closedBall.trans
        (closedBall_subset_closedBall one_le_two))) (hK₂ h))
    exact ⟨E.symm (g (1, 3)), E.map_target ht, by rwa [mem_preimage, E.right_inv ht]⟩
  · have hxX : x ∈ X := by
      refine hX.ge fun hxf => hx.2 (image_mono (prod_mono_right (ball_subset_closedBall.trans
        (closedBall_subset_closedBall one_le_two))) ?_)
      by_contra h
      obtain ⟨y, hy, e⟩ := hg1.ge h
      rw [E.injOn (hXs hy) hx.1 e] at hy
      exact hX.le hy hxf
    refine ⟨hxX, ?_⟩
    exact (hΨid (η ⟨x, hxX⟩) hx.2).trans (hη _)

/-- A homeomorphism between the complements of two tame knots in the three-sphere makes both of
them unknots, or gives a homeomorphism of exteriors which carries boundary torus to boundary
torus and agrees with it on a nonempty open set. -/
theorem isUnknotInSphere_or_exists_homeomorph_knotExterior {K₁ K₂ : Set SphereThree}
    (h₁ : IsTameKnot K₁) (h₂ : IsTameKnot K₂) (e : ↥K₁ᶜ ≃ₜ ↥K₂ᶜ) :
    (IsUnknotInSphere K₁ ∧ IsUnknotInSphere K₂) ∨
      ∃ (τ₁ τ₂ : SolidTorus → SphereThree) (hτ₁ : IsTube τ₁) (hτ₂ : IsTube τ₂),
        tubeCore τ₁ = K₁ ∧ tubeCore τ₂ = K₂ ∧
        ∃ (h : knotExterior τ₁ ≃ₜ knotExterior τ₂) (θ : Torus ≃ₜ Torus),
          (∀ t, h (hτ₁.isTubeFamily.boundaryTorus () t) =
            hτ₂.isTubeFamily.boundaryTorus () (θ t)) ∧
          ∃ U : Set SphereThree, IsOpen U ∧ U.Nonempty ∧
            ∀ x ∈ U, ∃ (hx : x ∈ knotExterior τ₁) (hx' : x ∈ K₁ᶜ),
              (h ⟨x, hx⟩ : SphereThree) = e ⟨x, hx'⟩ := by
  obtain ⟨τ₁, ⟨f, hf, hfτ⟩, rfl⟩ := h₁
  obtain ⟨τ₂, ⟨f₂, hf₂, hfτ₂⟩, rfl⟩ := h₂
  obtain rfl : τ₁ = fun p => f (p.1, p.2) := funext hfτ
  obtain rfl : τ₂ = fun p => f₂ (p.1, p.2) := funext hfτ₂
  have hcr : ∀ k : Circle × ℂ → SphereThree,
      tubeCore (fun p : SolidTorus => k (p.1, p.2)) = range fun z => k (z, 0) := fun k => rfl
  have hclosed : ∀ k : Circle × ℂ → SphereThree, Continuous k →
      IsClosed (tubeCore fun p : SolidTorus => k (p.1, p.2)) := fun k hk =>
    hcr k ▸ (isCompact_range (hk.comp (by fun_prop))).isClosed
  have : Nonempty ↥(tubeCore fun p : SolidTorus => f (p.1, p.2))ᶜ := ⟨⟨f (1, 1), fun h => by
    obtain ⟨z, hz⟩ := (hcr f).le h
    exact one_ne_zero (congrArg Prod.snd (hf.injective hz)).symm⟩⟩
  obtain ⟨E, hEs, hEt, hE⟩ := exists_openPartialHomeomorph_of_homeomorph_compl
    (hclosed f hf.continuous) (hclosed f₂ hf₂.continuous) e
  obtain hu₁ | ⟨f₃, hf₃, hcore, h, θ, hθ, U, hUo, hUn, hUs, hU⟩ :=
    isUnknotInSphere_or_exists_homeomorph_of_openPartialHomeomorph hf hf₂ E hEs hEt
  · obtain hu₂ | ⟨f₃, hf₃, hcore, h, θ, hθ, U, hUo, hUn, hUs, hU⟩ :=
      isUnknotInSphere_or_exists_homeomorph_of_openPartialHomeomorph hf₂ hf E.symm hEt hEs
    · exact Or.inl ⟨hu₁, hu₂⟩
    refine Or.inr ⟨_, _, ⟨f₃, hf₃, fun _ => rfl⟩, ⟨f₂, hf₂, fun _ => rfl⟩, hcore, rfl,
      h.symm, θ.symm, fun t => h.symm_apply_eq.2 (Subtype.ext ?_),
      E.symm '' U, E.symm.isOpen_image_of_subset_source hUo hUs, hUn.image _, ?_⟩
    · exact ((hθ (θ.symm t) _).trans (by rw [θ.apply_symm_apply]; rfl)).symm
    · rintro _ ⟨x, hxU, rfl⟩
      obtain ⟨hx, hval⟩ := hU x hxU
      have hs : E.symm x ∈ E.source := E.map_target (hUs hxU)
      rw [hEs] at hs
      refine ⟨hval ▸ (h ⟨x, hx⟩).2, hs, ?_⟩
      rw [show (⟨E.symm x, hval ▸ (h ⟨x, hx⟩).2⟩ : knotExterior _) = h ⟨x, hx⟩ from
        Subtype.ext hval.symm, h.symm_apply_apply, ← hE ⟨_, hs⟩, E.right_inv (hUs hxU)]
  · refine Or.inr ⟨_, _, ⟨f, hf, fun _ => rfl⟩, ⟨f₃, hf₃, fun _ => rfl⟩, rfl, hcore, h, θ,
      fun t => Subtype.ext (hθ t _), U, hUo, hUn, fun x hxU => ?_⟩
    obtain ⟨hx, hval⟩ := hU x hxU
    have hs := hUs hxU
    rw [hEs] at hs
    exact ⟨hx, hs, hval.trans (hE ⟨x, hs⟩)⟩

end Canon.GordonLuecke

end
