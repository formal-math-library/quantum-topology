/-
Taking an open ball out of a space.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Punctured
import Canon.Other.Proofs.Lemmas.Topology.ClosedUnionConnected

/-!
# Taking out a ball keeps the fundamental group

The outside of the open unit ball of a chart by three-space is a deformation retract of the
outside of its centre.  So in a connected manifold, possibly with boundary, it is path connected
and has the fundamental group of the whole.

## Main results

* `NormalSurfaces.Haken.bijective_map_of_retraction`
* `NormalSurfaces.Haken.isConnected_compl_ball`
* `NormalSurfaces.Haken.bijective_map_compl_ball`
-/

open Set Metric Topology Function
open scoped unitInterval

namespace NormalSurfaces.Haken

/-- A deformation retract, fixed through the deformation, has the fundamental group of the
space. -/
theorem bijective_map_of_retraction {U : Type*} [TopologicalSpace U] {S : Set U}
    (H : C(I × U, U)) (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) ∈ S)
    (hS : ∀ t, ∀ x ∈ S, H (t, x) = x) (x : S) :
    Bijective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, U)) x) := by
  let r : C(U, S) := ⟨fun y => ⟨H (1, y), h1 y⟩, (H.continuous.comp (by fun_prop)).subtype_mk _⟩
  refine ⟨(injective_iff_map_eq_one _).2 fun a => ?_, fun b => ?_⟩
  · induction a using Path.Homotopic.Quotient.ind with | mk γ =>
    intro ha
    have hx : x = r x := Subtype.ext (hS 1 x x.2).symm
    have h := ((Path.Homotopic.Quotient.eq.1 ha).map r).pathCast hx hx
    refine Path.Homotopic.Quotient.eq.2 ?_
    have e₁ : γ = ((γ.map continuous_subtype_val).map r.continuous).cast hx hx :=
      Path.ext (funext fun t => Subtype.ext (hS 1 _ (γ t).2).symm)
    have e₂ : Path.refl x = ((Path.refl (x : U)).map r.continuous).cast hx hx :=
      Path.ext (funext fun t => Subtype.ext (hS 1 x x.2).symm)
    exact e₁ ▸ e₂ ▸ h
  · induction b using Path.Homotopic.Quotient.ind with | mk γ =>
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((γ.map r.continuous).cast
      (Subtype.ext (hS 1 x x.2).symm) (Subtype.ext (hS 1 x x.2).symm))), ?_⟩
    refine (Path.Homotopic.Quotient.eq.2 ?_).symm
    exact ⟨{
      toFun := fun p => H (p.1, γ p.2)
      continuous_toFun := H.continuous.comp (by fun_prop)
      map_zero_left := fun s => h0 _
      map_one_left := fun s => rfl
      prop' := fun t s hs => by
        rcases hs with rfl | rfl
        · simpa using hS t x x.2
        · simpa using hS t x x.2 }⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X] {g : (EuclideanSpace ℝ (Fin 3)) → X}

/-- Off the open unit ball and the closed one: closed, covering, meeting in the sphere. -/
theorem compl_ball_pieces (hg : IsOpenEmbedding g) :
    IsClosed (g '' ball 0 1)ᶜ ∧ IsClosed (g '' closedBall 0 1) ∧
      (g '' ball 0 1)ᶜ ∪ g '' closedBall 0 1 = univ ∧
      (g '' ball 0 1)ᶜ ∩ g '' closedBall 0 1 = g '' sphere 0 1 := by
  refine ⟨(hg.isOpenMap _ isOpen_ball).isClosed_compl,
    ((isCompact_closedBall 0 1).image hg.continuous).isClosed,
    eq_univ_of_forall fun y => (em (y ∈ g '' ball 0 1)).symm.imp id fun h =>
      image_mono ball_subset_closedBall h, ext fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨hy, v, hv, rfl⟩
    exact ⟨v, (lt_or_eq_of_le hv).resolve_left fun h => hy ⟨v, h, rfl⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨?_, v, sphere_subset_closedBall hv, rfl⟩
    rintro ⟨w, hw, hwv⟩
    exact (mem_ball.1 (hg.injective hwv ▸ hw)).ne hv

/-- In a connected manifold the outside of the open unit ball of a chart, and that of its centre,
are connected. -/
theorem isConnected_compl_ball [ConnectedSpace X]
    (hg : IsOpenEmbedding g) :
    IsConnected (g '' ball 0 1)ᶜ ∧ IsConnected ({g 0}ᶜ : Set X) := by
  obtain ⟨hS, hB, hu, hi⟩ := compl_ball_pieces hg
  obtain ⟨u, hu1⟩ := (NormedSpace.sphere_nonempty (x := (0 :
      (EuclideanSpace ℝ (Fin 3)))) (r := 1)).2 zero_le_one
  have hsph : IsPreconnected (g '' sphere 0 1) :=
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1).image _
      hg.continuous.continuousOn
  have hcS : IsPreconnected (g '' ball 0 1)ᶜ :=
    Canon.isPreconnected_of_union_of_inter hS hB (hu ▸ isPreconnected_univ) (hi ▸ hsph)
  have hgu : g u ∈ (g '' ball 0 1)ᶜ :=
    (hi.symm.subset (mem_image_of_mem g hu1)).1
  refine ⟨⟨⟨_, hgu⟩, hcS⟩, ⟨⟨g u, fun h => hgu ⟨0, mem_ball_self one_pos, h.symm⟩⟩, ?_⟩⟩
  have hpunct : IsPreconnected (g '' ((fun p : ℝ ×
      (EuclideanSpace ℝ (Fin 3)) => p.1 • p.2) '' (Ioc 0 1 ×ˢ sphere 0 1))) :=
    (((isPreconnected_Ioc).prod (isPreconnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1)
      ).image _ (by fun_prop : Continuous fun p : ℝ ×
          (EuclideanSpace ℝ (Fin 3)) => p.1 • p.2).continuousOn).image _
        hg.continuous.continuousOn
  rw [show ({g 0}ᶜ : Set X) = (g '' ball 0 1)ᶜ ∪
      g '' ((fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => p.1 • p.2) '' (Ioc 0 1 ×ˢ sphere 0 1)) from
          ?_]
  · exact hcS.union' ⟨_, hgu, u, ⟨(1, u), ⟨⟨one_pos, le_rfl⟩, hu1⟩, one_smul _ _⟩, rfl⟩ hpunct
  ext y
  constructor
  · intro hy
    by_cases hb : y ∈ g '' ball 0 1
    · obtain ⟨v, hv, rfl⟩ := hb
      have hv0 : v ≠ 0 := fun h => hy (by rw [h]; rfl)
      refine .inr ⟨v, ⟨(‖v‖, ‖v‖⁻¹ • v), ⟨⟨norm_pos_iff.2 hv0, (mem_ball_zero_iff.1 hv).le⟩, ?_⟩,
        smul_inv_smul₀ (norm_ne_zero_iff.2 hv0) v⟩, rfl⟩
      simpa using norm_smul_inv_norm (𝕜 := ℝ) hv0
    · exact .inl hb
  · rintro (hy | ⟨_, ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩, rfl⟩) h
    · exact hy ⟨0, mem_ball_self one_pos, h.symm⟩
    · exact smul_ne_zero ht.1.ne' (ne_of_mem_sphere hv one_ne_zero) (hg.injective h)

/-- The outside of the open unit ball of three-space is connected. -/
theorem isConnected_compl_unitBall : IsConnected (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ := by
  simpa using (isConnected_compl_ball (IsOpenEmbedding.id (X := EuclideanSpace ℝ (Fin 3)))).1

/-- The punctured ball of a chart is pushed out to its sphere, the outside staying fixed. -/
theorem exists_push_out (hg : IsOpenEmbedding g) :
    ∃ H : C(I × ↥({g 0}ᶜ : Set X), ↥({g 0}ᶜ : Set X)), (∀ y, H (0, y) = y) ∧
      (∀ y, (H (1, y) : X) ∈ (g '' ball 0 1)ᶜ) ∧
      ∀ (t : I) (y : ↥({g 0}ᶜ : Set X)), (y : X) ∈ (g '' ball 0 1)ᶜ → H (t, y) = y := by
  classical
  set U : Set X := {g 0}ᶜ
  -- push the punctured ball out to its sphere
  let coord : X → (EuclideanSpace ℝ (Fin 3)) := invFun g
  have hcoord : ∀ v, coord (g v) = v := leftInverse_invFun hg.injective
  let D : I × U → U := fun p => if h : (p.2 : X) ∈ g '' closedBall 0 1 then
      ⟨g (((1 - (p.1 : ℝ)) + p.1 / ‖coord p.2‖) • coord p.2), fun e => by
        obtain ⟨v, hv, hvp⟩ := h
        rw [← hvp, hcoord] at e
        have hv0 : v ≠ 0 := fun h0 => p.2.2 (by rw [← hvp, h0]; rfl)
        refine smul_ne_zero ?_ hv0 (hg.injective e)
        have h0 := norm_pos_iff.2 hv0
        have := p.1.2.1
        have := p.1.2.2
        rcases p.1.2.2.lt_or_eq with h1 | h1
        · positivity
        · rw [h1]; positivity⟩
    else p.2
  have hD0 : ∀ t v (hv : g v ∈ U), ‖v‖ ≤ 1 → (D (t, ⟨g v, hv⟩) : X) =
      g (((1 - (t : ℝ)) + t / ‖v‖) • v) := fun t v hv h1 => by
    simp only [D, dif_pos (show g v ∈ g '' closedBall 0 1 from
      ⟨v, mem_closedBall_zero_iff.2 h1, rfl⟩), hcoord]
  have hfix : ∀ t (y : U), (y : X) ∈ (g '' ball 0 1)ᶜ → D (t, y) = y := fun t y hy => by
    by_cases h : (y : X) ∈ g '' closedBall 0 1
    · obtain ⟨y, hyU⟩ := y
      obtain ⟨v, hv, rfl⟩ := h
      obtain ⟨w, hw, hwy⟩ := ((compl_ball_pieces hg).2.2.2).subset ⟨hy, v, hv, rfl⟩
      have hwv : w = v := hg.injective hwy
      refine Subtype.ext ((hD0 t v _ (mem_closedBall_zero_iff.1 hv)).trans ?_)
      rw [show ‖v‖ = 1 from mem_sphere_zero_iff_norm.1 (hwv ▸ hw)]
      simp
    · exact dif_neg h
  have hDc : Continuous D := by
    refine continuous_induced_rng.2 ?_
    obtain ⟨hS, hB, hu, -⟩ := compl_ball_pieces hg
    have hp : Continuous fun p : I × U => (p.2 : X) :=
      continuous_subtype_val.comp continuous_snd
    rw [← continuousOn_univ, ← preimage_univ (f := fun p : I × U => (p.2 : X)), ← hu,
      preimage_union]
    refine (hp.continuousOn.congr fun p hp' => congrArg Subtype.val (hfix p.1 p.2 hp'))
      |>.union_of_isClosed (ContinuousOn.congr (f := fun p : I × U =>
        g (((1 - (p.1 : ℝ)) + p.1 / ‖coord p.2‖) • coord p.2)) ?_ fun p hp' =>
          congrArg Subtype.val (dif_pos hp')) (hS.preimage hp) (hB.preimage hp)
    have hc : ContinuousOn coord (range g) := by
      rintro _ ⟨v, rfl⟩
      refine ContinuousAt.continuousWithinAt ?_
      rw [← hg.continuousAt_iff, show coord ∘ g = id from funext hcoord]
      exact continuousAt_id
    have hc' : ContinuousOn (fun p : I × U => coord p.2)
        ((fun p : I × U => (p.2 : X)) ⁻¹' (g '' closedBall 0 1)) :=
      hc.comp hp.continuousOn fun p hp' => image_subset_range _ _ hp'
    refine hg.continuous.comp_continuousOn (ContinuousOn.smul ((continuousOn_const.sub
      (by fun_prop)).add (ContinuousOn.div (by fun_prop) hc'.norm fun p hp' => ?_)) hc')
    obtain ⟨v, -, hv⟩ := hp'
    show ‖coord (p.2 : X)‖ ≠ 0
    rw [show (p.2 : X) = g v from hv.symm, hcoord, norm_ne_zero_iff]
    exact fun h => p.2.2 (by rw [show (p.2 : X) = g v from hv.symm, h]; rfl)
  let T : Set U := Subtype.val ⁻¹' (g '' ball 0 1)ᶜ
  have hT : ∀ y : U, D (1, y) ∈ T := fun y => by
    by_cases h : (y : X) ∈ g '' ball 0 1
    · obtain ⟨y, hyU⟩ := y
      obtain ⟨v, hv, rfl⟩ := h
      have hv0 : v ≠ 0 := fun h0 => hyU (by rw [h0]; rfl)
      show (D _ : X) ∉ _
      rw [hD0 1 v _ (mem_ball_zero_iff.1 hv).le]
      rintro ⟨w, hw, hwv⟩
      rw [hg.injective hwv, mem_ball_zero_iff, norm_smul] at hw
      simp [norm_ne_zero_iff.2 hv0] at hw
    · show (D _ : X) ∉ _
      rwa [hfix 1 y h]
  have hD00 : ∀ y : U, D (0, y) = y := fun y => by
    by_cases h : (y : X) ∈ g '' closedBall 0 1
    · obtain ⟨y, hyU⟩ := y
      obtain ⟨v, hv, rfl⟩ := h
      exact Subtype.ext ((hD0 0 v _ (mem_closedBall_zero_iff.1 hv)).trans (by simp))
    · exact dif_neg h
  exact ⟨⟨D, hDc⟩, hD00, hT, hfix⟩

/-- **Taking out a ball.** The outside of the open unit ball of a chart by three-space has the
fundamental group of the manifold. -/
theorem bijective_map_compl_ball {H : Type*} [TopologicalSpace H] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (J : ModelWithCorners ℝ F H) [ChartedSpace H X]
    [ConnectedSpace X] (hg : IsOpenEmbedding g) :
    IsPathConnected (g '' ball 0 1)ᶜ ∧ ∀ x : ((g '' ball 0 1)ᶜ : Set X),
      Bijective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(((g '' ball 0 1)ᶜ : Set X), X)) x) := by
  have : LocallyPathConnectedSpace X := Canon.locallyPathConnectedSpace_of_modelWithCorners J
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  set U : Set X := {g 0}ᶜ
  have hUo : IsOpen U := isOpen_compl_singleton
  have : LocallyPathConnectedSpace U := hUo.locallyPathConnectedSpace
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 (isConnected_compl_ball hg).2
  have : PathConnectedSpace U := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hnhds : ∀ y ∈ U, ∃ W ⊆ U, IsOpen W ∧ y ∈ W ∧ IsSimplyConnected W := fun y hy => by
    obtain ⟨W, hWU, hW, hyW, hs⟩ :=
      Canon.exists_isOpen_isSimplyConnected_subset J y U (hUo.mem_nhds hy)
    exact ⟨W, hWU, hW, hyW, hs⟩
  let T : Set U := Subtype.val ⁻¹' (g '' ball 0 1)ᶜ
  obtain ⟨D, hD00, hT, hfix⟩ := exists_push_out hg
  refine ⟨?_, fun x => ?_⟩
  · have h := isPathConnected_range (f := fun y : U => (D (1, y) : X))
      (continuous_subtype_val.comp (D.continuous.comp (Continuous.prodMk_right 1)))
    rwa [show range (fun y : U => (D (1, y) : X)) = (g '' ball 0 1)ᶜ from
      Subset.antisymm (range_subset_iff.2 hT) fun y hy =>
        ⟨⟨y, fun h => hy ⟨0, mem_ball_self one_pos, h.symm⟩⟩,
          congrArg Subtype.val (hfix 1 ⟨y, _⟩ hy)⟩] at h
  have hxU : (x : X) ∈ U := fun h => x.2 ⟨0, mem_ball_self one_pos, h.symm⟩
  let e : ((g '' ball 0 1)ᶜ : Set X) ≃ₜ T :=
    { toFun := fun y => ⟨⟨y, fun h => y.2 ⟨0, mem_ball_self one_pos, h.symm⟩⟩, y.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h1 : Bijective (FundamentalGroup.map (e : C(_, T)) x) :=
    bijective_iff_has_inverse.2 ⟨fun a => FundamentalGroup.map
      (e.symm : C(T, ((g '' ball 0 1)ᶜ : Set X))) (e x) a, fun a => by
      induction a using Path.Homotopic.Quotient.ind with | mk γ => rfl, fun a => by
      induction a using Path.Homotopic.Quotient.ind with | mk γ => rfl⟩
  have h2 := bijective_map_of_retraction D hD00 hT (fun t y hy => hfix t y hy) (e x)
  have h3 := Canon.bijective_map_compl_singleton (X := X) (E :=
      (EuclideanSpace ℝ (Fin 3))) (by simp) hg hUo rfl hnhds
    ⟨x, hxU⟩
  have hcomp : (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(((g '' ball 0 1)ᶜ : Set X), X)) x : _ → _) =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) ⟨x, hxU⟩ ∘
        FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(T, U)) (e x) ∘
          FundamentalGroup.map (e : C(_, T)) x := funext fun a => by
    induction a using Path.Homotopic.Quotient.ind with | mk γ => rfl
  rw [hcomp]
  exact h3.comp (h2.comp h1)

end NormalSurfaces.Haken
