/-
Sides of spheres that embed in the three-sphere are balls.
-/
import Canon.Bridge.Proofs.KneserMilnor.Sides
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.Cap
import Canon.Lemmas.Schoenflies.Bounded
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homotopy.Lifting

/-!
# Sides of spheres

Alexander's theorem, in the forms used for necks and caps: a side of a bicollared sphere is a ball
if a neighbourhood of it embeds in the three-sphere, as it does when it is simply connected and
lies in a space covered by the three-sphere.

* `NecksCaps.isBallWith_of_isOpenEmbedding_sphere`.
* `NecksCaps.exists_isOpenEmbedding_lift`.
* `NecksCaps.IsBallWith.isPuncturedWith_sphere`: a ball is a cap modelled on the three-sphere.
-/

open Set Metric Topology

noncomputable section

namespace NecksCaps

private theorem one_lt_rank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num

/-- A side of a bicollared sphere whose neighbourhood, the side with the bicollar, embeds openly in
the three-sphere is a ball with the sphere as rim. -/
theorem isBallWith_of_isOpenEmbedding_sphere {X : Type*} [TopologicalSpace X]
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → X} (hc : IsOpenEmbedding c) {N : Set X}
    (hN : IsOpen N) (hNc : IsPreconnected N) (hNA : Disjoint N (range fun v => c (v, 0)))
    (hR : IsCompact (N ∪ range fun v => c (v, 0))) (hn : ∀ v t, t < 0 → c (v, t) ∈ N)
    {ι : (N ∪ range c : Set X) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hι : IsOpenEmbedding ι) :
    IsBallWith (EuclideanSpace ℝ (Fin 3)) (N ∪ range fun v => c (v, 0))
      (range fun v => c (v, 0)) := by
  let U : Set X := N ∪ range c
  let c₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → U := fun q =>
    ⟨c q, Or.inr (mem_range_self q)⟩
  have hcι : IsOpenEmbedding (ι ∘ c₀) := by
    refine hι.comp ((hN.union hc.isOpen_range).isOpenEmbedding_subtypeVal.of_comp_iff _ |>.1 hc)
  set A := range fun v => c (v, 0)
  set A' := range fun v => (ι ∘ c₀) (v, 0)
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  obtain ⟨v₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨P, T, hP, hT, hPT, hu, hPc, hTc, hcP, hcT⟩ := KneserMilnor.exists_sides hcι
    (KneserMilnor.not_isPreconnected_compl_sphere_of_homeomorph (Homeomorph.refl _) hcι)
  -- an open set off the sphere whose union with it is closed is one side
  have side : ∀ S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsOpen S → IsPreconnected S →
      S ⊆ A'ᶜ → IsClosed (S ∪ A') → S.Nonempty → S = P ∨ S = T := by
    intro S hS hSc hSA hScl ⟨x, hx⟩
    have hsub : ∀ V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsPreconnected V →
        V ⊆ A'ᶜ → (V ∩ S).Nonempty → V ⊆ S := fun V hV hVA hVS =>
      hV.subset_left_of_subset_union hS hScl.isOpen_compl
        (disjoint_compl_right.mono_left subset_union_left)
        (fun y hy => or_iff_not_imp_left.2 fun hyS h => h.elim hyS (hVA hy)) hVS
    rcases hu.symm.subset (hSA hx) with hxP | hxT
    · exact Or.inl (subset_antisymm (hSc.subset_left_of_subset_union hP hT hPT
        (hSA.trans hu.symm.subset) ⟨x, hx, hxP⟩)
        (hsub P hPc (fun y hy => hu.subset (Or.inl hy)) ⟨x, hxP, hx⟩))
    · exact Or.inr (subset_antisymm (hSc.subset_left_of_subset_union hT hP hPT.symm
        (hSA.trans (hu.symm.subset.trans (union_comm P T).subset)) ⟨x, hx, hxT⟩)
        (hsub T hTc (fun y hy => hu.subset (Or.inr hy)) ⟨x, hxT, hx⟩))
  let N' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ι '' {x : U | (x : X) ∈ N}
  let R : Set U := {x : U | (x : X) ∈ N ∪ A}
  have hRc : IsCompact R := by
    refine Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    convert hR using 1
    refine subset_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx) fun x hx => ?_
    have hxU : x ∈ U := hx.imp id fun ⟨v, hv⟩ => ⟨(v, 0), hv⟩
    exact ⟨⟨x, hxU⟩, hx, rfl⟩
  have hRimg : ι '' R = N' ∪ A' := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨x, hx | ⟨v, hv⟩, rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨v, congrArg ι (Subtype.ext hv)⟩
    · rintro _ (⟨x, hx, rfl⟩ | ⟨v, rfl⟩)
      · exact ⟨x, Or.inl hx, rfl⟩
      · exact ⟨c₀ (v, 0), Or.inr ⟨v, rfl⟩, rfl⟩
  have hN'T : N' = T := by
    have hN'o : IsOpen N' := hι.isOpenMap _ (hN.preimage continuous_subtype_val)
    have hN'c : IsPreconnected N' := by
      refine IsPreconnected.image ?_ ι hι.continuous.continuousOn
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      convert hNc using 1
      exact subset_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx) fun x hx =>
        ⟨⟨x, Or.inl hx⟩, hx, rfl⟩
    have hN'A : N' ⊆ A'ᶜ := by
      rintro _ ⟨x, hx, rfl⟩ ⟨v, hv⟩
      exact disjoint_left.1 hNA hx ⟨v, congrArg Subtype.val (hι.injective hv)⟩
    have hmem : ι (c₀ (v₀, -1)) ∈ N' := ⟨_, hn v₀ (-1) (by norm_num), rfl⟩
    refine (side N' hN'o hN'c hN'A (hRimg ▸ (hRc.image hι.continuous).isClosed)
      ⟨_, hmem⟩).resolve_left fun e => ?_
    exact disjoint_left.1 hPT (e ▸ hmem) (hcT v₀ (-1) (by norm_num))
  -- stereographic projection from a point of the other side
  set q := (ι ∘ c₀) (v₀, 1)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let e := stereographic' 3 q
  have he : IsOpenEmbedding e.symm := by
    exact e.symm.isOpenEmbedding (by simp [e])
  have her : range e.symm = {q}ᶜ := by
    rw [← image_univ, ← stereographic'_target q, e.symm_image_target_eq_source,
      stereographic'_source]
  have hq : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ,
      (ι ∘ c₀) (p.1, Real.arctan p.2 / 2) ∈ ({q}ᶜ : Set _) := fun p h => by
    have h' : Real.arctan p.2 / 2 = 1 := congrArg Prod.snd (hcι.injective h)
    linarith [Real.arctan_lt_pi_div_two p.2, Real.pi_le_four]
  let ψ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    e ((ι ∘ c₀) (p.1, Real.arctan p.2 / 2))
  have hsψ : ∀ p, e.symm (ψ p) = (ι ∘ c₀) (p.1, Real.arctan p.2 / 2) := fun p =>
    e.left_inv (by rw [stereographic'_source]; exact hq p)
  have hψ : IsOpenEmbedding ψ := by
    refine (he.of_comp_iff ψ).1 ?_
    rw [show e.symm ∘ ψ = (ι ∘ c₀) ∘ fun p => (p.1, Real.arctan p.2 / 2) from funext hsψ]
    exact hcι.comp (IsOpenEmbedding.id.prodMap ((Homeomorph.mulRight₀ (2 : ℝ)⁻¹
      (by norm_num)).isOpenEmbedding.comp
      (Real.tanPartialHomeomorph.symm.isOpenEmbedding (by simp [Real.tanPartialHomeomorph]))))
  obtain ⟨f, hf, hfo, hfs⟩ := Schoenflies.exists_ball_of_bicollar one_lt_rank hψ
  let g : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    e.symm ∘ f
  have hg : IsEmbedding g := he.isEmbedding.comp hf
  have hA' : A' = range fun v => e.symm (ψ (v, 0)) :=
    congrArg range (funext fun v => by rw [hsψ]; simp [Real.arctan_zero])
  let O := g '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}
  have hgS : g '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = A' := by
    rw [image_comp, hfs, hA', ← range_comp]
    rfl
  have hgr : range g = O ∪ A' := by
    rw [← hgS, ← image_union, ← image_univ]
    refine congrArg (g '' ·) (eq_univ_of_forall fun x => ?_).symm
    exact (mem_closedBall_zero_iff.1 x.2).lt_or_eq
  have hOc : IsPreconnected O := by
    refine IsPreconnected.image ?_ g hg.continuous.continuousOn
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).isPreconnected using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact mem_ball_zero_iff.2 hy
    · intro hx; exact ⟨⟨x, ball_subset_closedBall hx⟩, mem_ball_zero_iff.1 hx, rfl⟩
  have hOA : O ⊆ A'ᶜ := by
    rw [← hgS]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    rw [hg.injective hyx] at hy
    exact hx.ne hy
  have hqO : q ∉ O := by
    rintro ⟨x, -, hx⟩
    have : e.symm (f x) ∈ range e.symm := mem_range_self _
    rw [her] at this
    exact this hx
  have hOT : O = T := by
    refine (side O ?_ hOc hOA (hgr ▸ (isCompact_range hg.continuous).isClosed)
      ⟨g ⟨0, by simp⟩, ⟨0, by simp⟩, by simp, rfl⟩).resolve_left fun e' => ?_
    · show IsOpen ((e.symm ∘ f) '' _)
      rw [image_comp]
      exact he.isOpenMap _ hfo
    · exact hqO (e'.symm ▸ hcP v₀ 1 one_pos)
  have hgR : range g = ι '' R := by rw [hgr, hRimg, hN'T, hOT]
  have hgι : ∀ x, g x ∈ range ι := fun x =>
    image_subset_range ι R (hgR.subset (mem_range_self x))
  obtain ⟨F, hF, hFe⟩ : ∃ F : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → U,
      (∀ x, ι (F x) = g x) ∧ IsEmbedding F :=
    ⟨hι.isEmbedding.toHomeomorph.symm ∘ codRestrict g (range ι) hgι,
      fun x => congrArg Subtype.val (hι.isEmbedding.toHomeomorph.apply_symm_apply ⟨g x, hgι x⟩),
      hι.isEmbedding.toHomeomorph.symm.isEmbedding.comp (hg.codRestrict _ hgι)⟩
  clear_value g
  refine ⟨fun x => (F x : X), IsEmbedding.subtypeVal.comp hFe, ?_, ?_⟩
  · refine subset_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨z, hz, hzx⟩ := hgR.subset (mem_range_self x)
      rw [← hF] at hzx
      show (F x : X) ∈ N ∪ A
      rw [← hι.injective hzx]
      exact hz
    · have hxU : x ∈ U := hx.imp id fun ⟨v, hv⟩ => ⟨(v, 0), hv⟩
      obtain ⟨y, hy⟩ := hgR.symm.subset ⟨⟨x, hxU⟩, hx, rfl⟩
      rw [← hF] at hy
      exact ⟨y, congrArg Subtype.val (hι.injective hy)⟩
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨θ, rfl⟩
      obtain ⟨v, hv⟩ : g ⟨θ, sphere_subset_closedBall θ.2⟩ ∈ A' :=
        hgS.subset (mem_image_of_mem g (show (⟨θ, sphere_subset_closedBall θ.2⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈
          {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1}
          from norm_eq_of_mem_sphere θ))
      rw [← hF] at hv
      exact ⟨v, congrArg Subtype.val (hι.injective hv)⟩
    · rintro _ ⟨v, rfl⟩
      obtain ⟨x, hx, hxv⟩ := hgS.symm.subset ⟨v, rfl⟩
      rw [← hF] at hxv
      exact ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, congrArg Subtype.val (hι.injective hxv)⟩

/-- An open embedding of a simply connected manifold in a space covered by `E` lifts to an open
embedding in `E`. -/
theorem exists_isOpenEmbedding_lift {U Q E : Type*} [TopologicalSpace U] [TopologicalSpace Q]
    [TopologicalSpace E] [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] {p : E → Q}
    (hp : IsCoveringMap p) (hsurj : Function.Surjective p) {j : U → Q} (hj : IsOpenEmbedding j) :
    ∃ ι : U → E, IsOpenEmbedding ι ∧ p ∘ ι = j := by
  obtain ⟨u⟩ : Nonempty U := inferInstance
  obtain ⟨e, he⟩ := hsurj (j u)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨j, hj.continuous⟩ u e he
  have hF' : p ∘ F = j := hF
  have hloc : IsLocalHomeomorph F :=
    (hF' ▸ hj.isLocalHomeomorph).of_comp hp.isLocalHomeomorph F.continuous
  exact ⟨F, .of_continuous_injective_isOpenMap F.continuous
    (fun a b h => hj.injective (by rw [← hF', Function.comp_apply, h]; rfl)) hloc.isOpenMap, hF'⟩

/-- A ball is a cap modelled on the three-sphere. -/
theorem IsBallWith.isPuncturedWith_sphere {X : Type*} [TopologicalSpace X] {K A : Set X}
    (h : IsBallWith (EuclideanSpace ℝ (Fin 3)) K A) :
    IsPuncturedWith (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (EuclideanSpace ℝ (Fin 3)) K A := by
  obtain ⟨b, hb, rfl, rfl⟩ := h
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let i := (stereographic' 3 (⟨EuclideanSpace.single 0 1, by simp⟩ :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).symm
  have hi : IsOpenEmbedding i := i.isOpenEmbedding (by simp [i])
  obtain ⟨k, hk, -, hkB, hkS⟩ := KneserMilnor.exists_ball_compl (Homeomorph.refl _) hi
  let e : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      ((i '' ball 0 1)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    (hk.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr hkB)
  refine ⟨i, b ∘ e.symm, hi, hb.comp e.symm.isEmbedding, e.symm.surjective.range_comp b, ?_⟩
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨v, hv, hvq⟩ := hkS.symm.subset hq
    exact ⟨⟨v, hv⟩, congrArg b (e.symm_apply_eq.2 (Subtype.ext hvq.symm)).symm⟩
  · rintro _ ⟨θ, rfl⟩
    exact ⟨e ⟨θ, sphere_subset_closedBall θ.2⟩, hkS.subset ⟨θ, θ.2, rfl⟩,
      congrArg b (e.symm_apply_apply _)⟩

end NecksCaps

end
