/-
Surgery systems of stabilisations placed in a ball.
-/
import Canon.Lemmas.SimplyConnectedFour.Proofs.Isometry.SurgeryClasses
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.GlueSystem

/-!
# Surgery systems placed in a ball

The stabilisations of a simply connected closed four-manifold are formed one after the other in
small balls inside a given ball, each apart from the earlier ones.  So the circles lie in a compact
subset `C` of that ball, the classes from the complement of `C` keep their meaning, and the new
classes form the orthogonal hyperbolic planes.  The interchange of the two halves of all planes is
a diffeomorphism, because it is one in each summand.

## Main results

* `SimplyConnectedFour.exists_swapDiffeo`: the interchange in one product of two spheres.
* `SimplyConnectedFour.exists_placedStep`: one more circle in a small ball.
* `SimplyConnectedFour.exists_placedSystem`: the placed systems.
-/

open Set Function Filter Topology Metric Manifold
open HandleCalculus HandleCalculus.Wall
open BordismB (IsInteriorSum IsSphereProductSum IsStabilisation IsSumData)
open Manifold.CircleSurgery (sphereChart poleMap poleMap_zero toSphere coe_toSphere flipSphere
  coe_flipSphere negCoord_apply circleVector)
open IntegralForm
open scoped Manifold ContDiff

noncomputable section

/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

namespace SimplyConnectedFour

variable {S : ClosedFour}

/-- **The interchange in `S² × S²`**: an isotropic class with a dual is carried to a dual isotropic
class, and that one back, by a positive diffeomorphism. -/
theorem exists_swapDiffeo [SimplyConnectedSpace S.carrier]
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯ S2 × S2)
    (hψ : S.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2)) ψ)
    {P : LinearMap.BilinForm ℤ (H₂ S.carrier)} (hP : IsHomologyIntersectionForm S.orientation P)
    {u : H₂ S.carrier} (huu : P u u = 0) (hux : ∃ x, P u x = 1) :
    ∃ (τ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ S.carrier) (w : H₂ S.carrier),
      S.orientation.Preserves S.orientation τ ∧
      push₂ (⟨τ, τ.continuous⟩ : C(S.carrier, S.carrier)) u = w ∧
      push₂ (⟨τ, τ.continuous⟩ : C(S.carrier, S.carrier)) w = u ∧
      P w w = 0 ∧ P u w = 1 ∧ ∀ z, z = P z w • u + P z u • w := by
  obtain ⟨w, hww, huw, hS⟩ := exists_summandClasses ψ hψ hP huu hux
  have hwu : P w u = 1 := (form_symm hP _ _).trans huw
  have hspan : ∀ z, z = P z w • u + P z u • w := fun z => by
    refine sub_eq_zero.1 (hS _ ?_ ?_) <;> simp [map_sub, map_zsmul, huu, hww, huw, hwu]
  let σ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ S.carrier :=
    (ψ.trans (Diffeomorph.prodComm (𝓡 2) (𝓡 2) S2 S2 ∞)).trans ψ.symm
  have hsw : ((sphereOrientation 2).prod (sphereOrientation 2)).Preserves
      ((sphereOrientation 2).prod (sphereOrientation 2))
      (Diffeomorph.prodComm (𝓡 2) (𝓡 2) S2 S2 ∞) :=
    Manifold.Orientation.preserves_prod_swap_of_even _ _ (by simp; decide)
  have hσ : S.orientation.Preserves S.orientation σ := fun x =>
    ((hψ.diffeomorph_trans hsw).diffeomorph_trans hψ.diffeomorph_symm) x
  set s := push₂ (⟨σ, σ.continuous⟩ : C(S.carrier, S.carrier)) with hs
  have hss : ∀ x, s (s x) = x := fun x => by
    rw [hs, push₂_comp, show (⟨σ, σ.continuous⟩ : C(S.carrier, S.carrier)).comp ⟨σ, σ.continuous⟩ =
      ContinuousMap.id _ from ContinuousMap.ext fun p => by simp [σ], push₂_id]
  have hiso : ∀ x y, P (s x) (s y) = P x y := fun x y => hP.apply_map_diffeomorph hP σ hσ x y
  obtain ⟨a, c, hac⟩ : ∃ a c : ℤ, s u = a • u + c • w := ⟨_, _, hspan (s u)⟩
  obtain ⟨a', c', hac'⟩ : ∃ a c : ℤ, s w = a • u + c • w := ⟨_, _, hspan (s w)⟩
  have huu' : a * c = 0 := by
    have h := (hiso u u).trans huu
    rw [hac] at h
    simp [map_zsmul, huu, hww, huw, hwu] at h
    linarith
  have huw' : a * c' + c * a' = 1 := by
    have h := (hiso u w).trans huw
    rw [hac, hac'] at h
    simp [map_zsmul, huu, hww, huw, hwu] at h
    linarith
  have hww' : a' * c' = 0 := by
    have h := (hiso w w).trans hww
    rw [hac'] at h
    simp [map_zsmul, huu, hww, huw, hwu] at h
    linarith
  -- the interchange does not fix the two axes
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_mul, add_zero] at huw'
    have ha' : a' = 0 := by
      rcases mul_eq_zero.1 hww' with h | h
      · exact h
      · simp [h] at huw'
    obtain rfl : c' = a := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one huw' with h | h <;> subst h <;> linarith
    have hall : ∀ x, s x = c' • x := fun x => by
      conv_lhs => rw [hspan x]
      conv_rhs => rw [hspan x]
      simp only [map_add, map_zsmul, hac, hac', ha', zero_smul, add_zero, zero_add, zsmul_add,
        ← mul_zsmul, mul_comm]
    obtain ⟨f⟩ := AlgebraicTopology.nonempty_singularHomology_sphere_linearEquiv
      (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (d := 2) two_ne_zero
    let ε : H₂ S2 ≃ₗ[ℤ] ℤ := f.trans ULift.moduleEquiv
    let o : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let g : C(S2, S.carrier) := ⟨fun t => ψ.symm (t, o), by fun_prop⟩
    let pr₁ : C(S.carrier, S2) := ⟨fun y => (ψ y).1, continuous_fst.comp ψ.continuous⟩
    have : ContractibleSpace ↥({o} : Set S2) :=
      (Homeomorph.homeomorphOfUnique PUnit.{1} ↥({o} : Set S2)).symm.contractibleSpace
    have h0 : push₂ pr₁ (s (push₂ g (ε.symm 1))) = 0 := by
      rw [hs, push₂_comp, push₂_comp]
      exact LinearMap.congr_fun (push₂_eq_zero (D := {o}) fun t => by simp [pr₁, g, σ]) _
    rw [hall, map_zsmul, push₂_comp, show pr₁.comp g = ContinuousMap.id S2 from
      ContinuousMap.ext fun t => by simp [pr₁, g], push₂_id] at h0
    have h1 := congrArg ε h0
    rw [map_zsmul, ε.apply_symm_apply, map_zero, smul_eq_mul, mul_one] at h1
    simp [h1] at huw'
  obtain rfl : a = 0 := (mul_eq_zero.1 huu').resolve_right hc
  rw [zero_mul, zero_add] at huw'
  rcases Int.eq_one_or_neg_one_of_mul_eq_one huw' with rfl | rfl
  · rw [zero_smul, zero_add, one_smul] at hac
    exact ⟨σ, w, hσ, hac, by rw [← hac, ← hs, hss], hww, huw, hspan⟩
  · obtain ⟨ν, hν, hνx⟩ := exists_diffeomorph_sphereProduct_neg ψ hψ
    have hτ : ∀ x, push₂ (⟨σ.trans ν, (σ.trans ν).continuous⟩ : C(S.carrier, S.carrier)) x =
        -s x := fun x => by
      rw [show (⟨σ.trans ν, (σ.trans ν).continuous⟩ : C(S.carrier, S.carrier)) =
        (⟨ν, ν.continuous⟩ : C(S.carrier, S.carrier)).comp ⟨σ, σ.continuous⟩ from rfl,
        ← push₂_comp, hνx]
    rw [zero_smul, zero_add, neg_one_zsmul] at hac
    refine ⟨σ.trans ν, w, fun x => (hσ.diffeomorph_trans hν) x, ?_, ?_, hww, huw, hspan⟩
    · rw [hτ, hac, neg_neg]
    · rw [hτ, ← map_neg, ← hac, hss]

variable {X : ClosedFour}

/-- **A small ball beside a compact set** in a given ball. -/
theorem exists_placedBall {b : R4 → X.carrier} (hb : X.IsBall b) {C : Set X.carrier}
    (hC : IsCompact C) (hCb : C ⊆ b '' ball 0 1) :
    ∃ (β : R4 → X.carrier) (L : Set X.carrier), X.IsBall β ∧ IsCompact L ∧ L ⊆ b '' ball 0 1 ∧
      Disjoint L C ∧ range β ⊆ L := by
  obtain ⟨v, hv, hvC⟩ : ∃ v ∈ ball (0 : R4) 1, b v ∉ C := by
    by_contra! hall
    obtain ⟨x, hx, he⟩ := hCb (closure_minimal hall
      (hC.isClosed.preimage hb.isOpenEmbedding.continuous)
      (show EuclideanSpace.single 0 1 ∈ closure (ball (0 : R4) 1) by
        rw [closure_ball (0 : R4) one_ne_zero, mem_closedBall_zero_iff]; simp))
    rw [mem_ball_zero_iff, hb.2.1 he] at hx
    simp at hx
  obtain ⟨ε, hε, hεsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_ball.inter (hC.isClosed.isOpen_compl.preimage
      hb.isOpenEmbedding.continuous)).mem_nhds ⟨hv, hvC⟩)
  have hin : IsLocalDiffeomorph 𝓘(ℝ, R4) 𝓘(ℝ, R4) ∞ fun x => v + squash ε x := fun x =>
    IsLocalDiffeomorphAt.comp (g := fun y => v + y) (f := squash ε) _ _
      (isLocalDiffeomorph_squash hε x)
      (({ toEquiv := Equiv.addLeft v
          contMDiff_toFun := contMDiff_const.add contMDiff_id
          contMDiff_invFun := contMDiff_const.add contMDiff_id } :
        R4 ≃ₘ^∞⟮𝓘(ℝ, R4), 𝓘(ℝ, R4)⟯ R4).isLocalDiffeomorph _)
  have hino : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4)
      fun x : R4 => v + squash ε x := fun x => by
    refine Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 ?_
    have h := Manifold.Orientation.euclidean_preservesAt_iff_det_pos.1
      (preserves_squash (n := 4) hε x)
    rwa [fderiv_const_add]
  refine ⟨fun x => b (v + squash ε x), b '' closedBall v ε,
    ⟨fun x => IsLocalDiffeomorphAt.comp _ _ (hin x) (hb.1 _),
      fun x y e => injective_squash hε (add_left_cancel (hb.2.1 e)), fun x =>
        Manifold.Orientation.PreservesAt.comp (hb.2.2 _) (hino x)
          ((hb.1 _).contMDiffAt.mdifferentiableAt (by simp))
          ((hin x).contMDiffAt.mdifferentiableAt (by simp))⟩,
    (isCompact_closedBall v ε).image hb.isOpenEmbedding.continuous,
    image_mono fun x hx => (hεsub hx).1,
    disjoint_left.2 (by rintro _ ⟨x, hx, rfl⟩; exact (hεsub hx).2), ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨_, by simpa [mem_closedBall, dist_eq_norm] using (norm_squash_lt hε x).le, rfl⟩

/-- **One more placed surgery**: a surgery system with one circle more, in a ball apart from the
circles, whose new plane may be interchanged while any diffeomorphism acts on the old part. -/
theorem exists_placedStep {γ : H₂ S2} (hγ : ∀ y, ∃ k : ℤ, y = k • γ) {V : ClosedFour}
    [SimplyConnectedSpace V.carrier] {n : ℕ} {U : Fin n → CircleModel → X.carrier}
    {G : Fin n → SphereModel → V.carrier} {K : X.carrier → V.carrier}
    (hK : IsSurgerySystem X V U G K) {Q₁ : LinearMap.BilinForm ℤ (H₂ V.carrier)}
    (hQ₁ : IsHomologyIntersectionForm V.orientation Q₁) {β : R4 → X.carrier} (hβ : X.IsBall β)
    {C L : Set X.carrier} (hcores : circleCores U ⊆ C) (hUC : ∀ i, range (U i) ⊆ C)
    (hLC : Disjoint L C) (hβL : range β ⊆ L) :
    ∃ (W : ClosedFour) (U' : Fin (n + 1) → CircleModel → X.carrier)
      (G' : Fin (n + 1) → SphereModel → W.carrier) (K' : X.carrier → W.carrier)
      (h' : IsSurgerySystem X W U' G' K') (Q : LinearMap.BilinForm ℤ (H₂ W.carrier))
      (Ψ : H₂ W.carrier ≃+ H₂ V.carrier × ℤ × ℤ),
      IsSphereProductSum V W ∧ (∀ i, range (U' i) ⊆ C ∪ L) ∧
      IsHomologyIntersectionForm W.orientation Q ∧
      (∀ z z', Q z z' = Q₁ (Ψ z).1 (Ψ z').1 +
        ((Ψ z).2.1 * (Ψ z').2.2 + (Ψ z).2.2 * (Ψ z').2.1)) ∧
      Ψ (coreClass γ (h'.sphereTube 0)) = (0, 0, 1) ∧
      (∀ i : Fin n, Ψ (coreClass γ (h'.sphereTube i.succ)) =
        (coreClass γ (hK.sphereTube i), 0, 0)) ∧
      (∀ (f : C(↥(C ∪ L)ᶜ, W.carrier)) (g : C(↥(C ∪ L)ᶜ, V.carrier)), (∀ x, f x = K' x) →
        (∀ x, g x = K x) → ∀ z, Ψ (push₂ f z) = (push₂ g z, 0, 0)) ∧
      ∀ σ : V.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ V.carrier, V.orientation.Preserves V.orientation σ →
        ∃ φ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W.carrier, W.orientation.Preserves W.orientation φ ∧
          ∀ z, Ψ (push₂ (⟨φ, φ.continuous⟩ : C(W.carrier, W.carrier)) z) =
            (push₂ (⟨σ, σ.continuous⟩ : C(V.carrier, V.carrier)) (Ψ z).1,
              (Ψ z).2.2, (Ψ z).2.1) := by
  have hβC : ∀ x, β x ∉ circleCores U := fun x hx =>
    disjoint_left.1 hLC (hβL (mem_range_self x)) (hcores hx)
  set b₁ : R4 → V.carrier := K ∘ β
  have hb₁d : IsLocalDiffeomorph 𝓘(ℝ, R4) (𝓡∂ 4) ∞ b₁ := fun x =>
    IsLocalDiffeomorphAt.comp _ _ (hβ.1 x) (hK.isLocalDiffeomorphAt _ (hβC x))
  have hb₁i : Injective b₁ := fun x y e => hβ.2.1 (hK.injOn (hβC x) (hβC y) e)
  have hb₁o : (Manifold.Orientation.euclidean 4).Preserves V.orientation b₁ := fun x =>
    Manifold.Orientation.PreservesAt.comp (hK.preservesAt _ (hβC x)) (hβ.2.2 x)
      ((hK.isLocalDiffeomorphAt _ (hβC x)).contMDiffAt.mdifferentiableAt (by simp))
      ((hβ.1 x).contMDiffAt.mdifferentiableAt (by simp))
  -- the sum in this ball
  obtain ⟨V₀, S, ψ, hψ, hs⟩ := BordismB.exists_isSphereProductSum V
    (isInteriorPoint (b₁ 0))
  obtain ⟨_, b₂, _, _, hd₀⟩ := hs.exists_euclidean
  obtain ⟨W, c₁, c₂, hsum⟩ := BordismB.exists_isSumData (o := BordismB.stdOrientation) hb₁d hb₁i
    hd₀.right hd₀.right_inj hb₁o hd₀.reverses
  obtain ⟨T, F, k, hT, hF, hloc, hinj, himg, htube, hin', hout', o, i₁, i₂, j₁, j₂, e, hd, hpole,
    hFP, hj₁, hi₁, hsupp, hcoreT⟩ := hsum.exists_surgeryMap_supported ψ
  subst hj₁
  have hW : IsStabilisation 1 V W :=
    ⟨V, BordismB.Equiv.refl V, S, ψ, hψ, hsum.isInteriorSum⟩
  have := simplyConnectedSpace_stabilisation hW
  have := simplyConnectedSpace_of_sphereProduct ψ
  obtain ⟨P, hP, -⟩ := existsUnique_form S.orientation
  obtain ⟨Q, hQ, -⟩ := existsUnique_form W.orientation
  have hTt : IsCircleTubeIn V T := ⟨hT.1, hT.2.1, hT.2.2⟩
  have hFt : IsSphereTubeIn W F := ⟨hF.1, hF.2.1, hF.2.2⟩
  have hb₁C : ∀ x, b₁ x ∉ sphereCores G := fun x => hK.apply_notMem (hβC x)
  have hTb : ∀ θ, T (0, θ) ∈ range b₁ := fun θ => image_subset_range _ _ (hcoreT θ)
  -- the tubes made small
  obtain ⟨r, hr, hrd⟩ := hTt.exists_thin_disjoint
    (C := (range b₁)ᶜ) hb₁d.isOpen_range.isClosed_compl.isCompact fun θ h => h (hTb θ)
  obtain ⟨ρ, c, hρ, hc, hTG⟩ := exists_thin_apart hK.sphereTube (hTt.thin hr) fun i s θ he => by
    obtain ⟨x, hx⟩ := hTb θ
    refine hb₁C x (mem_iUnion.2 ⟨i, s, ?_⟩)
    show G i (s, 0) = b₁ x
    rw [he, hx]
    simp [thinCircle, HandleCalculus.Wall.squash_zero]
  set T' : CircleModel → V.carrier := thinCircle c (thinCircle r T) with hT'
  set F' : SphereModel → W.carrier := thinSphere c (thinSphere r F) with hF'
  have hcoreT' : (range fun θ => T' ((0 : EuclideanSpace ℝ (Fin 3)), θ)) =
      T '' {p | p.1 = 0} := by
    ext y
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨((0 : EuclideanSpace ℝ (Fin 3)), θ), rfl, by
        simp [T', thinCircle, HandleCalculus.Wall.squash_zero]⟩
    · rintro ⟨⟨a, θ⟩, rfl : a = 0, rfl⟩
      exact ⟨θ, by simp [T', thinCircle, HandleCalculus.Wall.squash_zero]⟩
  have hcoreF' : (range fun s => F' (s, (0 : EuclideanSpace ℝ (Fin 2)))) =
      F '' {q | q.2 = 0} := by
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨(s, (0 : EuclideanSpace ℝ (Fin 2))), rfl, by
        simp [F', thinSphere, HandleCalculus.Wall.squash_zero]⟩
    · rintro ⟨⟨s, v⟩, rfl : v = 0, rfl⟩
      exact ⟨s, by simp [F', thinSphere, HandleCalculus.Wall.squash_zero]⟩
  obtain ⟨U₀, hU₀, h'⟩ := (hK.thin hρ).exists_cons ((hTt.thin hr).thin hc)
    ((hFt.thin hr).thin hc) (k := k)
    (fun y hy => hloc y fun hy' => by
      obtain ⟨θ, hθ⟩ := hcoreT'.symm.subset hy'
      exact hy θ hθ)
    (by rw [hcoreT']; exact hinj) (by rw [hcoreT', hcoreF']; exact himg)
    (fun a ha θ => by
      show k (T (squash r (squash c a), θ)) = F (_, squash r (squash c (‖a‖ • circleVector θ)))
      have ha' : squash c a ≠ 0 := mt (HandleCalculus.Wall.squash_eq_zero_iff hc).1 ha
      obtain ⟨e2, e3⟩ := Prod.mk.inj (meridian_squash hc ha θ)
      rw [htube _ (mt (HandleCalculus.Wall.squash_eq_zero_iff hr).1 ha') θ,
        meridian_squash hr ha' θ, e2, e3])
    hin' hout' hTG
  set G' : Fin (n + 1) → SphereModel → W.carrier :=
    Fin.cons F' fun i => k ∘ thinSphere (ρ i) (G i) with hG'def
  set U' : Fin (n + 1) → CircleModel → X.carrier :=
    Fin.cons U₀ fun i => thinCircle (ρ i) (U i) with hU'def
  have hG' : IsSurgerySystem X W U' G' (k ∘ K) := h'
  -- the classes in the sum
  obtain ⟨Φ, hΦ, hΦ₁, hΦ₂⟩ :=
    exists_sumData_formEquiv hd hQ₁ hP hQ (form_injective hQ₁) (form_injective hP)
  have hold : ∀ i : Fin n, Φ (coreClass γ (hG'.sphereTube i.succ)) =
      (coreClass γ (hK.sphereTube i), 0) := fun i => by
    have hc' : ∀ s, G i (s, 0) ∈ ({i₁ 0}ᶜ : Set V.carrier) := fun s he =>
      hb₁C 0 (mem_iUnion.2 ⟨i, s, (mem_singleton_iff.1 he).trans hi₁⟩)
    let g : C(S2, ({i₁ 0}ᶜ : Set V.carrier)) :=
      ⟨fun s => ⟨coreMap (hK.sphereTube i) s, hc' s⟩,
        (coreMap (hK.sphereTube i)).continuous.subtype_mk _⟩
    have e1 : coreMap (hG'.sphereTube i.succ) = (isNeck_of_sumData hd).glueLeft.comp g :=
      ContinuousMap.ext fun s => by
        show G' i.succ (s, 0) = j₁ (G i (s, 0))
        simp only [G', Fin.cons_succ, comp_apply, thinSphere, HandleCalculus.Wall.squash_zero]
        exact hsupp _ fun ⟨x, _, hx⟩ => hb₁C x (mem_iUnion.2 ⟨i, s, hx.symm⟩)
    show Φ (push₂ (coreMap (hG'.sphereTube i.succ)) γ) =
      (push₂ (coreMap (hK.sphereTube i)) γ, 0)
    rw [e1, ← push₂_comp, hΦ₁, push₂_comp]
    rfl
  obtain ⟨u, hnew⟩ : ∃ u, Φ (coreClass γ (hG'.sphereTube 0)) = (0, u) := by
    have hg : ∀ s : S2, e.symm (sphereChart (s, 0)) ∈ ({i₂ 0}ᶜ : Set S.carrier) := fun s he => by
      have h1 := congrArg (fun y => ((e y).2 : EuclideanSpace ℝ (Fin 3)) 2)
        (mem_singleton_iff.1 he)
      simp only [e.apply_symm_apply, hpole] at h1
      have h0 := CircleSurgery.toSphere_toPlane (v := (poleMap 0).2)
        (CircleSurgery.modelMap_mem (z := 0) (CircleSurgery.axisCoord_ne_zero (by simp))).1
      rw [poleMap_zero.2] at h0
      rw [← h0] at h1
      simp [sphereChart, coe_flipSphere, negCoord_apply, coe_toSphere] at h1
      norm_num at h1
    have hcont : Continuous fun s : S2 => e.symm (sphereChart (s, 0)) :=
      e.symm.continuous.comp (CircleSurgery.isLocalDiffeomorph_sphereChart.contMDiff.continuous.comp
        (continuous_id.prodMk continuous_const))
    let g : C(S2, ({i₂ 0}ᶜ : Set S.carrier)) := ⟨fun s => ⟨_, hg s⟩, hcont.subtype_mk _⟩
    have e1 : coreMap (hG'.sphereTube 0) = (isNeck_of_sumData hd).symm.glueLeft.comp g :=
      ContinuousMap.ext fun s => by
        show G' 0 (s, 0) = j₂ (e.symm (sphereChart (s, 0)))
        simp only [G', F', Fin.cons_zero, thinSphere, HandleCalculus.Wall.squash_zero]
        exact hFP _
    refine ⟨push₂ ((inclCompl (i₂ 0)).comp g) γ, ?_⟩
    show Φ (push₂ (coreMap (hG'.sphereTube 0)) γ) = _
    rw [e1, ← push₂_comp, hΦ₂, push₂_comp]
  have hu : P u u = 0 ∧ ∃ x, P u x = 1 := by
    have ex : IsExchange V W T F k :=
      ⟨⟨hT.1, hT.2.1, hT.2.2⟩, ⟨hF.1, hF.2.1, hF.2.2⟩, fun z hz => (hloc z hz).1,
        fun z hz => (hloc z hz).2, hinj, himg, htube⟩
    have hf : coreClass γ (hG'.sphereTube 0) = push₂ ex.sphereTube.coreMap γ :=
      LinearMap.congr_fun (congrArg push₂ (ContinuousMap.ext fun s => by
        show G' 0 (s, 0) = F (s, 0)
        simp [G', F', thinSphere, HandleCalculus.Wall.squash_zero])) γ
    obtain ⟨a, ⟨a', ha'⟩, haa, -, hsurj'⟩ := ex.sphereTube.exists_dualClass hQ
    obtain ⟨z, hz⟩ := hsurj' ex.subsingleton_homologyOne_compl 1
    obtain ⟨m, rfl⟩ := hγ a'
    rw [map_zsmul, ← hf] at ha'
    subst ha'
    rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, hΦ, hnew] at hz
    simp only [map_zero, LinearMap.zero_apply, zero_add] at hz
    refine ⟨?_, m • (Φ z).2, by rw [map_zsmul, smul_eq_mul]; exact hz⟩
    have hm : m * m = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hz with h1 | h1 <;> simp [h1]
    have h1 : m * m * P u u = 0 := by
      simpa [hΦ, hnew, map_zsmul, mul_assoc] using haa
    rwa [hm, one_mul] at h1
  obtain ⟨τ, w, hτ, hτu, hτw, hww, huw, hspan⟩ := exists_swapDiffeo ψ hψ hP hu.1 hu.2
  have hwu : P w u = 1 := (form_symm hP _ _).trans huw
  let Ψ : H₂ W.carrier ≃+ H₂ V.carrier × ℤ × ℤ :=
    { toFun := fun z => ((Φ z).1, P (Φ z).2 u, P (Φ z).2 w)
      invFun := fun p => Φ.symm (p.1, p.2.2 • u + p.2.1 • w)
      left_inv := fun z => by simp [← hspan (Φ z).2]
      right_inv := fun p => by simp [map_zsmul, hu.1, hww, huw, hwu]
      map_add' := fun z z' => by simp }
  refine ⟨W, U', G', k ∘ K, hG', Q, Ψ, ⟨S, ψ, hψ, hsum.isInteriorSum⟩, ?_, hQ, fun z z' => ?_,
    by simp [Ψ, hnew, hu.1, huw], fun i => by simp [Ψ, hold], fun f g hf hg z => ?_,
    fun σ hσ => ?_⟩
  · refine Fin.cases ?_ fun i => ?_
    · rintro _ ⟨p, rfl⟩
      obtain ⟨x, hx⟩ : T' p ∈ range b₁ := not_not.1 fun h =>
        disjoint_left.1 hrd (range_thinCircle_subset c _ (mem_range_self p)) h
      refine Or.inr ?_
      have hp : U₀ p ∉ circleCores U := circleCores_thin U ρ ▸ (hU₀ p).1
      show U₀ p ∈ L
      rw [hK.injOn hp (hβC x) ((hU₀ p).2.trans hx.symm)]
      exact hβL (mem_range_self x)
    · show range (thinCircle (ρ i) (U i)) ⊆ C ∪ L
      exact ((range_thinCircle_subset _ _).trans (hUC i)).trans subset_union_left
  · have h2 : P (Φ z).2 (Φ z').2 =
        P (Φ z).2 u * P (Φ z').2 w + P (Φ z).2 w * P (Φ z').2 u := by
      conv_lhs => rw [hspan (Φ z').2]
      simp [map_zsmul, mul_comm]
    simp [Ψ, hΦ, h2]
  · have hx : ∀ x : ↥(C ∪ L)ᶜ, (x : X.carrier) ∉ circleCores U := fun x h =>
      x.2 (Or.inl (hcores h))
    have hne : ∀ (x : ↥(C ∪ L)ᶜ) y, K x ≠ b₁ y := fun x y h =>
      x.2 (Or.inr (hK.injOn (hx x) (hβC y) h ▸ hβL (mem_range_self y)))
    let g' : C(↥(C ∪ L)ᶜ, ({i₁ 0}ᶜ : Set V.carrier)) :=
      ⟨fun x => ⟨g x, fun he => hne x 0 ((hg x).symm.trans
        ((mem_singleton_iff.1 he).trans hi₁))⟩, g.continuous.subtype_mk _⟩
    have e1 : f = (isNeck_of_sumData hd).glueLeft.comp g' := ContinuousMap.ext fun x => by
      rw [hf]
      show k (K x) = j₁ (g x)
      rw [hg]
      exact hsupp _ fun ⟨y, _, hy⟩ => hne x y hy.symm
    rw [e1, ← push₂_comp]
    simp only [Ψ, AddEquiv.coe_mk, Equiv.coe_fn_mk, hΦ₁]
    rw [push₂_comp, show (inclCompl (i₁ 0)).comp g' = g from rfl]
    simp
  · obtain ⟨φl, hφl, hφlz⟩ := exists_leftDiffeo hd Φ hΦ₁ hΦ₂ σ hσ
    obtain ⟨φr, hφr, hφrz⟩ := exists_rightDiffeo hd Φ hΦ₁ hΦ₂ τ hτ
    refine ⟨φl.trans φr, fun x => (hφl.diffeomorph_trans hφr) x, fun z => ?_⟩
    have hiso : ∀ x y, P (push₂ (⟨τ, τ.continuous⟩ : C(S.carrier, S.carrier)) x)
        (push₂ (⟨τ, τ.continuous⟩ : C(S.carrier, S.carrier)) y) = P x y := fun x y =>
      hP.apply_map_diffeomorph hP τ hτ x y
    have e₁ := hiso (Φ z).2 w
    rw [hτw] at e₁
    have e₂ := hiso (Φ z).2 u
    rw [hτu] at e₂
    rw [show (⟨φl.trans φr, (φl.trans φr).continuous⟩ : C(W.carrier, W.carrier)) =
      (⟨φr, φr.continuous⟩ : C(W.carrier, W.carrier)).comp ⟨φl, φl.continuous⟩ from rfl,
      ← push₂_comp]
    simp [Ψ, hφrz, hφlz, e₁, e₂]

/-- **Placed surgery systems.**  For each `n` the manifold has an `n`-fold stabilisation which is
the surgery on circles in a compact set `C` of the given ball, with the second homology split into
that of the manifold, read on the complement of `C`, and the planes of the spheres, whose two
halves a diffeomorphism interchanges. -/
theorem exists_placedSystem [SimplyConnectedSpace X.carrier] {γ : H₂ S2}
    (hγ : ∀ y, ∃ k : ℤ, y = k • γ) {Q₀ : LinearMap.BilinForm ℤ (H₂ X.carrier)}
    (hQ₀ : IsHomologyIntersectionForm X.orientation Q₀) {b : R4 → X.carrier} (hb : X.IsBall b) :
    ∀ n : ℕ, ∃ (W : ClosedFour) (U : Fin n → CircleModel → X.carrier)
      (G : Fin n → SphereModel → W.carrier) (K : X.carrier → W.carrier)
      (h : IsSurgerySystem X W U G K) (C : Set X.carrier)
      (Q : LinearMap.BilinForm ℤ (H₂ W.carrier))
      (E : H₂ W.carrier ≃+ H₂ X.carrier × (Fin n → ℤ) × (Fin n → ℤ))
      (σ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W.carrier),
      IsStabilisation n X W ∧ IsCompact C ∧ C ⊆ b '' ball 0 1 ∧ (∀ i, range (U i) ⊆ C) ∧
      IsHomologyIntersectionForm W.orientation Q ∧
      (∀ z z', Q z z' = Q₀ (E z).1 (E z').1 +
        ∑ i, ((E z).2.1 i * (E z').2.2 i + (E z).2.2 i * (E z').2.1 i)) ∧
      (∀ i, E (coreClass γ (h.sphereTube i)) = (0, 0, Pi.single i 1)) ∧
      (∀ k : C(↥Cᶜ, W.carrier), (∀ x, k x = K x) → ∀ z,
        E (push₂ k z) = (push₂ (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Cᶜ, X.carrier)) z,
          0, 0)) ∧
      W.orientation.Preserves W.orientation σ ∧
      ∀ z, E (push₂ (⟨σ, σ.continuous⟩ : C(W.carrier, W.carrier)) z) =
        ((E z).1, (E z).2.2, (E z).2.1)
  | 0 => by
    let E : H₂ X.carrier ≃+ H₂ X.carrier × (Fin 0 → ℤ) × (Fin 0 → ℤ) :=
      { toFun := fun x => (x, 0, 0)
        invFun := Prod.fst
        left_inv := fun x => rfl
        right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
        map_add' := fun x y => by simp }
    refine ⟨X, fun i => i.elim0, fun i => i.elim0, id,
      { circleTube := fun i => i.elim0
        sphereTube := fun i => i.elim0
        disjoint_circles := fun i => i.elim0
        disjoint_spheres := fun i => i.elim0
        isLocalDiffeomorphAt := fun x _ =>
          (Diffeomorph.refl (𝓡∂ 4) X.carrier ∞).isLocalDiffeomorph x
        preservesAt := fun x _ => X.orientation.preservesAt_id x
        injOn := injective_id.injOn
        image_eq := by simp [circleCores, sphereCores]
        map_tube := fun i => i.elim0
        map_inEnd := fun a => rfl
        map_outEnd := fun a => rfl },
      ∅, Q₀, E, Diffeomorph.refl (𝓡∂ 4) X.carrier ∞, BordismB.Equiv.refl X, isCompact_empty,
      empty_subset _, fun i => i.elim0, hQ₀, fun z z' => by simp [E], fun i => i.elim0,
      fun k hk z => ?_, fun x => X.orientation.preservesAt_id x, fun z => ?_⟩
    · show (push₂ k z, 0, 0) = _
      rw [show k = (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(∅ : Set X.carrier)ᶜ, X.carrier))
        from ContinuousMap.ext hk]
    · show (push₂ _ z, 0, 0) = (z, 0, 0)
      rw [show (⟨Diffeomorph.refl (𝓡∂ 4) X.carrier ∞, _⟩ : C(X.carrier, X.carrier)) =
        ContinuousMap.id _ from rfl, push₂_id]
  | n + 1 => by
    obtain ⟨V, U, G, K, hK, C, Q₁, E, σ, hV, hC, hCb, hUC, hQ₁, hE, hEa, hEk, hσ, hEσ⟩ :=
      exists_placedSystem hγ hQ₀ hb n
    have := simplyConnectedSpace_stabilisation hV
    have hcores : circleCores U ⊆ C := iUnion_subset fun i =>
      (range_subset_iff.2 fun θ => mem_range_self _).trans (hUC i)
    obtain ⟨β, L, hβ, hL, hLb, hLC, hβL⟩ := exists_placedBall hb hC hCb
    obtain ⟨W, U', G', K', h', Q, Ψ, hVW, hU', hQ, hΨ, hΨ0, hΨs, hΨk, hΨσ⟩ :=
      exists_placedStep hγ hK hQ₁ hβ hcores hUC hLC hβL
    obtain ⟨φ, hφ, hφz⟩ := hΨσ σ hσ
    let E' : H₂ W.carrier ≃+ H₂ X.carrier × (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) :=
      { toFun := fun z => ((E (Ψ z).1).1, Fin.cons (Ψ z).2.1 (E (Ψ z).1).2.1,
          Fin.cons (Ψ z).2.2 (E (Ψ z).1).2.2)
        invFun := fun p => Ψ.symm (E.symm (p.1, Fin.tail p.2.1, Fin.tail p.2.2),
          p.2.1 0, p.2.2 0)
        left_inv := fun z => by simp
        right_inv := fun p => by simp [Fin.cons_self_tail]
        map_add' := fun z z' => by
          refine Prod.ext (by simp) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
            induction i using Fin.cases <;> simp }
    refine ⟨W, U', G', K', h', C ∪ L, Q, E', φ, ⟨V, hV, hVW⟩, hC.union hL,
      union_subset hCb hLb, hU', hQ, fun z z' => ?_, fun i => ?_, fun f hf z => ?_, hφ,
      fun z => ?_⟩
    · simp [E', hΨ, hE, Fin.sum_univ_succ]
      abel
    · induction i using Fin.cases with
      | zero =>
        refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
        · simp [E', hΨ0]
        · induction j using Fin.cases <;> simp [E', hΨ0]
        · induction j using Fin.cases <;> simp [E', hΨ0]
      | succ i =>
        refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
        · simp [E', hΨs, hEa]
        · induction j using Fin.cases <;> simp [E', hΨs, hEa]
        · induction j using Fin.cases <;> simp [E', hΨs, hEa, Pi.single_apply]
    · let ι : C(↥(C ∪ L)ᶜ, ↥Cᶜ) :=
        ContinuousMap.inclusion (compl_subset_compl.2 subset_union_left)
      let kold : C(↥Cᶜ, V.carrier) := ⟨fun x => K x,
        continuousOn_iff_continuous_domRestrict.1 fun x hx =>
          (hK.isLocalDiffeomorphAt x fun h => hx (hcores h)).contMDiffAt.continuousAt
            |>.continuousWithinAt⟩
      simp only [E', AddEquiv.coe_mk, Equiv.coe_fn_mk, hΨk f (kold.comp ι) hf fun _ => rfl]
      rw [← push₂_comp, hEk kold fun _ => rfl, push₂_comp]
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
        induction i using Fin.cases <;> simp
    · simp [E', hφz, hEσ]

end SimplyConnectedFour

end
