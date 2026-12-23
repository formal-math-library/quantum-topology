import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.EssentialTorusSatellite
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.InjectiveTorus
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening

/-!
# A tube's boundary torus under a homeomorphism of complements

A homeomorphism between the complements of two tame knots carries the boundary torus of a tube of
the first knot to a torus, which bounds a solid torus. Either the second knot lies in that solid
torus, and then the exterior goes onto the exterior, or a meridian disc pulls back and the first
knot is an unknot.

## Main results

* `Canon.GordonLuecke.exists_openPartialHomeomorph_of_homeomorph_compl`: the homeomorphism as a
  partial homeomorphism of the sphere.
* `Canon.GordonLuecke.isUnknotInSphere_or_exists_tube_image`: the dichotomy.
-/

noncomputable section

open Set Metric Topology Function
open scoped unitInterval

namespace Canon.GordonLuecke

open SolidTorus Smoothing
open Manifold.CollaredDisc (direction)

variable {f f₂ : Circle × ℂ → SphereThree}

/-- A homeomorphism between the complements of two closed sets, as a partial homeomorphism. -/
theorem exists_openPartialHomeomorph_of_homeomorph_compl {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (e : ↥Aᶜ ≃ₜ ↥Bᶜ) [Nonempty ↥Aᶜ] :
    ∃ E : OpenPartialHomeomorph X X,
      E.source = Aᶜ ∧ E.target = Bᶜ ∧ ∀ x : ↥Aᶜ, E x = e x := by
  have : Nonempty ↥Bᶜ := ‹Nonempty ↥Aᶜ›.map e
  let i := hA.isOpen_compl.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  let j := hB.isOpen_compl.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  refine ⟨i.symm.trans (e.toOpenPartialHomeomorph.trans j), by simp [i, j]; rfl,
    by simp [i, j]; rfl, fun x => ?_⟩
  simp [i, j, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

/-- A homeomorphism of knot complements carries the exterior of a tube of the first knot onto that
of a solid torus containing the second knot, unless the first knot is an unknot. -/
theorem isUnknotInSphere_or_exists_tube_image (hf : IsOpenEmbedding f) (hf₂ : IsOpenEmbedding f₂)
    (E : OpenPartialHomeomorph SphereThree SphereThree)
    (hEs : E.source = (range fun z => f (z, 0))ᶜ) (hEt : E.target = (range fun z => f₂ (z, 0))ᶜ) :
    IsUnknotInSphere (range fun z => f (z, 0)) ∨ ∃ g : Circle × ℂ → SphereThree,
      IsOpenEmbedding g ∧ (range fun z => f₂ (z, 0)) ⊆ g '' (univ ×ˢ ball 0 1) ∧
      E '' knotExterior (fun p : SolidTorus => f (p.1, p.2)) =
        knotExterior (fun p : SolidTorus => g (p.1, p.2)) ∧
      ∃ M : Torus ≃ₜ Torus, ∀ u, E (f ((M u).1, (M u).2)) = g (u.1, u.2) := by
  set K := range fun z => f (z, 0) with hK
  set K₂ := range fun z => f₂ (z, 0) with hK₂
  set X := knotExterior (fun p : SolidTorus => f (p.1, p.2)) with hXdef
  have hX : X = (f '' (univ ×ˢ ball 0 1))ᶜ := knotExterior_eq f
  have hXK : X ⊆ Kᶜ := fun x hx hxK => by
    obtain ⟨z, rfl⟩ := hxK
    exact hX.le hx ⟨(z, 0), ⟨mem_univ _, by simp⟩, rfl⟩
  have hXs : X ⊆ E.source := hEs ▸ hXK
  have hXc : IsCompact X := by
    rw [hX]; exact ((hf.isOpenMap _ (isOpen_univ.prod isOpen_ball)).isClosed_compl).isCompact
  set Y := E '' X with hY
  have hYc : IsClosed Y := (hXc.image_of_continuousOn (E.continuousOn.mono hXs)).isClosed
  have hne : ∀ p : Circle × ℂ, p.2 ≠ 0 → f p ∈ Kᶜ := fun p hp ⟨z, hz⟩ =>
    hp (congrArg Prod.snd (hf.injective hz)).symm
  have hcp : ∀ x, (collarPoint x).2 ≠ 0 := fun x =>
    smul_ne_zero (Real.exp_pos x.2).ne' (Circle.coe_ne_zero x.1.2)
  -- the bicollar
  let c : Torus × ℝ → SphereThree := fun x => E (f (collarPoint x))
  have hc : IsOpenEmbedding c := by
    have h1 : IsOpenEmbedding (f ∘ collarPoint) := hf.comp isOpenEmbedding_collarPoint
    have hsub : ∀ x, f (collarPoint x) ∈ E.source := fun x => hEs ▸ hne _ (hcp x)
    refine .of_continuous_injective_isOpenMap
      (E.continuousOn.comp_continuous h1.continuous hsub)
      (fun x y h => h1.injective (E.injOn (hsub x) (hsub y) h)) fun W hW => ?_
    rw [show c = E ∘ (f ∘ collarPoint) from rfl, image_comp]
    exact E.isOpen_image_of_subset_source (h1.isOpenMap W hW)
      (image_subset_iff.2 fun x _ => hsub x)
  obtain ⟨χ, ⟨g, hg, hgχ⟩, hχb⟩ := exists_tube_of_bicollared_torus handleStraightens hc
  obtain rfl : χ = fun p => g (p.1, p.2) := funext hgχ
  have hemb : IsEmbedding fun u : Torus => c (u, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  obtain ⟨M, hM⟩ := exists_homeomorph_of_range_eq hemb
    (hg.continuous.comp (by fun_prop : Continuous fun v : Torus => (v.1, (v.2 : ℂ))))
    (hg.injective.comp fun u v h =>
      Prod.ext (Prod.ext_iff.1 h).1 (Subtype.ext (Prod.ext_iff.1 h).2))
    (by rw [← hχb, ← range_comp]; rfl)
  have hM' : ∀ u, E (f ((M u).1, (M u).2)) = g (u.1, u.2) := fun u => by
    simpa [c, collarPoint] using hM u
  have hTY : ∀ u : Torus, g (u.1, u.2) ∈ Y := fun u =>
    ⟨_, hX ▸ boundary_notMem_image_ball hf (M u), hM' u⟩
  -- the open part `O`, the punctured tube together with the second knot
  set A := E '' (f '' (collarPoint '' (univ ×ˢ Iio 0))) with hA
  have hlt : ∀ x : Torus × ℝ, ‖(collarPoint x).2‖ = Real.exp x.2 := fun x => by
    simp [collarPoint, Circle.norm_coe, abs_of_pos (Real.exp_pos _), -Complex.ofReal_exp]
  have hfA : f '' (collarPoint '' (univ ×ˢ Iio 0)) = Kᶜ \ X := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, ⟨-, hx⟩, rfl⟩, rfl⟩
      refine ⟨hne _ (hcp x), fun h => hX.le h ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩⟩
      rw [mem_ball_zero_iff, hlt]
      exact Real.exp_lt_one_iff.2 hx
    · rintro ⟨hy, hyX⟩
      rw [hX, mem_compl_iff, not_not] at hyX
      obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hyX
      have hp0 : p.2 ≠ 0 := fun h => hy ⟨p.1, congrArg f (Prod.ext rfl h.symm)⟩
      refine ⟨p, ⟨((p.1, direction p.2), Real.log ‖p.2‖), ⟨mem_univ _,
        Real.log_neg (norm_pos_iff.2 hp0) (mem_ball_zero_iff.1 hp)⟩, ?_⟩, rfl⟩
      simp [collarPoint, Complex.real_smul, -Complex.ofReal_exp,
        Real.exp_log (norm_pos_iff.2 hp0), Manifold.PantsDomain.norm_mul_coe_direction hp0]
  have hAY : A = K₂ᶜ \ Y := by
    rw [hA, hfA, ← hEs, E.injOn.image_sdiff, inter_eq_right.2 hXs, E.image_source_eq_target, hEt]
  have hOdef : Yᶜ = A ∪ K₂ := by
    have hYK : Y ⊆ K₂ᶜ := hEt ▸ (image_mono hXs).trans E.image_source_eq_target.le
    rw [hAY]
    ext x
    by_cases hx : x ∈ K₂
    · simp [hx, show x ∉ Y from fun h => hYK h hx]
    · simp [hx]
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hO : IsPreconnected Yᶜ := by
    have hAc : IsPreconnected A := by
      have hsub : f '' (collarPoint '' (univ ×ˢ Iio 0)) ⊆ E.source := by
        rw [hfA, hEs]; exact sdiff_subset
      refine IsPreconnected.image ?_ _ (E.continuousOn.mono hsub)
      exact ((isPreconnected_univ.prod isPreconnected_Iio).image _
        isOpenEmbedding_collarPoint.continuous.continuousOn).image _ hf.continuous.continuousOn
    refine hAc.subset_closure (hOdef ▸ subset_union_left) ?_
    rw [hOdef]
    refine union_subset subset_closure fun x hx => mem_closure_iff.2 fun N hN hxN => ?_
    by_contra hempty
    have hNO : N ∩ Yᶜ ⊆ K₂ := fun y hy =>
      (hOdef.le hy.2).resolve_left fun h => hempty ⟨y, hy.1, h⟩
    obtain ⟨z, rfl⟩ := hx
    have hopen : IsOpen (f₂ ⁻¹' (N ∩ Yᶜ)) :=
      (hN.inter hYc.isOpen_compl).preimage hf₂.continuous
    have hz : (0 : ℂ) ∈ (fun w => (z, w)) ⁻¹' (f₂ ⁻¹' (N ∩ Yᶜ)) :=
      ⟨hxN, hOdef.ge (Or.inr ⟨z, rfl⟩)⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hopen.preimage (by fun_prop)) 0 hz
    obtain ⟨z', hz'⟩ := hNO (hball (show ((ε / 2 : ℝ) : ℂ) ∈ ball 0 ε by
      simp [abs_of_pos hε, hε]))
    exact absurd (Complex.ofReal_eq_zero.1 (congrArg Prod.snd (hf₂.injective hz')).symm)
      (half_pos hε).ne'
  set U := g '' (univ ×ˢ ball (0 : ℂ) 1)
  set V := (g '' (univ ×ˢ closedBall (0 : ℂ) 1))ᶜ
  have hUo : IsOpen U := hg.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have hVo : IsOpen V :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hg.continuous).isClosed.isOpen_compl
  have hdis : Disjoint U V :=
    disjoint_compl_right.mono_left (image_mono (prod_mono_right ball_subset_closedBall))
  have hoff : ∀ x, (∀ u : Torus, g (u.1, u.2) ≠ x) → x ∈ U ∪ V := fun x hx => by
    by_cases h : x ∈ g '' (univ ×ˢ closedBall (0 : ℂ) 1)
    · obtain ⟨q, ⟨-, hq⟩, rfl⟩ := h
      rcases (mem_closedBall_zero_iff.1 hq).lt_or_eq with h' | h'
      · exact Or.inl ⟨q, ⟨mem_univ _, mem_ball_zero_iff.2 h'⟩, rfl⟩
      · exact absurd rfl (hx (q.1, ⟨q.2, mem_sphere_zero_iff_norm.2 h'⟩))
    · exact Or.inr h
  have hOUV : Yᶜ ⊆ U ∪ V := fun x hx => hoff x fun u e => hx (e ▸ hTY u)
  by_cases hmeet : (Yᶜ ∩ U).Nonempty
  · -- the second knot is inside: the exterior goes onto the exterior
    right
    have hOU : Yᶜ ⊆ U := hO.subset_left_of_subset_union hUo hVo hdis hOUV hmeet
    have hUc : IsPreconnected U := (isPreconnected_univ.prod
      (convex_ball (0 : ℂ) 1).isPreconnected).image _ hg.continuous.continuousOn
    have hUO : U ⊆ Yᶜ := by
      -- off the torus, the image of the exterior is open
      have hopen : IsOpen (E '' (f '' (univ ×ˢ closedBall 0 1))ᶜ) := by
        refine E.isOpen_image_of_subset_source ?_ ?_
        · exact ((isCompact_univ.prod (isCompact_closedBall _ _)).image
            hf.continuous).isClosed.isOpen_compl
        · intro x hx
          rw [hEs]
          rintro ⟨z, rfl⟩
          exact hx ⟨(z, 0), ⟨mem_univ _, by simp⟩, rfl⟩
      refine hUc.subset_left_of_subset_union hYc.isOpen_compl hopen ?_ (fun x hx => ?_)
        (hmeet.mono fun x hx => ⟨hx.2, hx.1⟩)
      · refine disjoint_compl_left.mono_right (image_mono fun x hx => hX.ge fun h => hx ?_)
        exact image_mono (prod_mono_right ball_subset_closedBall) h
      · by_cases hxY : x ∈ Y
        · obtain ⟨y, hy, rfl⟩ := hxY
          refine Or.inr ⟨y, fun hy' => ?_, rfl⟩
          obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hy'
          rcases (mem_closedBall_zero_iff.1 hp).lt_or_eq with h' | h'
          · exact hX.le hy ⟨p, ⟨mem_univ _, mem_ball_zero_iff.2 h'⟩, rfl⟩
          · obtain ⟨u, hu⟩ := M.surjective (p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 h'⟩)
            refine boundary_notMem_image_ball hg u ?_
            rw [← hM' u, hu]
            exact hx
        · exact Or.inl hxY
    have hYU : Y = Uᶜ := by rw [← compl_compl Y, hOU.antisymm hUO]
    exact ⟨g, hg, fun x hx => hOU (hOdef.ge (Or.inr hx)), hYU.trans (knotExterior_eq g).symm, M,
      hM'⟩
  · -- the second knot is outside: a meridian disc pulls back to the exterior
    left
    have hin : ∀ w : ℂ, ‖w‖ ≤ 1 → g (1, w) ∈ Y := fun w hw => by
      by_contra h
      exact (hOUV h).elim (fun h' => hmeet ⟨_, h, h'⟩)
        fun h' => h' ⟨(1, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩, rfl⟩
    have hback : ∀ y ∈ Y, E.symm y ∈ X := by
      rintro _ ⟨x, hx, rfl⟩
      rwa [E.left_inv (hXs hx)]
    have hYt : Y ⊆ E.target := (image_mono hXs).trans E.image_source_eq_target.le
    let μ : C(Circle, Torus) := ⟨fun z => (1, z), by fun_prop⟩
    have hμ : ¬ ((M : C(Torus, Torus)).comp μ).Nullhomotopic := fun h => by
      refine not_nullhomotopic_meridianCurve ?_
      convert h.comp_right (M.symm : C(Torus, Torus)) using 1
      exact ContinuousMap.ext fun z => (M.symm_apply_apply (1, z)).symm
    have hdisc : ∀ w : ℂ, ‖w‖ ≤ 1 → E.symm (g (1, w)) ∈ X := fun w hw => hback _ (hin w hw)
    let D : C(closedBall (0 : ℂ) 1, ↥X) := ⟨fun w => ⟨E.symm (g (1, (w : ℂ))),
        hdisc _ (mem_closedBall_zero_iff.1 w.2)⟩,
      (E.continuousOn_symm.comp_continuous (hg.continuous.comp (by fun_prop))
        fun w => hYt (hin _ (mem_closedBall_zero_iff.1 w.2))).subtype_mk _⟩
    let rim : C(Circle, closedBall (0 : ℂ) 1) :=
      ⟨fun z => ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩, by fun_prop⟩
    have htube : IsTube fun p : SolidTorus => f (p.1, p.2) := ⟨f, hf, fun _ => rfl⟩
    have hu := htube.isUnknotInSphere_of_nullhomotopic handleStraightens hμ (D.comp rim)
      (fun z => by
        show E.symm (g (1, (z : ℂ))) = f ((M (1, z)).1, ((M (1, z)).2 : ℂ))
        rw [← hM' (1, z), E.left_inv (hEs ▸ hne _ (Circle.coe_ne_zero _))]) ?_
    · rwa [show tubeCore (fun p : SolidTorus => f (p.1, p.2)) = K from congrArg range
        (funext fun z => by simp [SolidTorus.core])] at hu
    · have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
        (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
      exact (((id_nullhomotopic _).comp_left rim)).comp_right D

end Canon.GordonLuecke

end
