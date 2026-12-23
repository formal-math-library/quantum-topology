import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Torus
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorus.Disc
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# Irreducibility and orientability of the solid torus

`S¹ × ℂ` is covered by space, so a tame sphere in the solid torus bounds a ball there; this ball
lies in the solid torus, as the rest of `S¹ × ℂ` is connected and not compact.
-/

noncomputable section

open Set Metric Topology

namespace Canon

/-- The covering of `S¹ × ℂ` by three-space. -/
def circleComplexProj (x : EuclideanSpace ℝ (Fin 3)) : Circle × ℂ :=
  (Circle.exp (x 0), ⟨x 1, x 2⟩)

theorem isLocalHomeomorph_circleComplexProj : IsLocalHomeomorph circleComplexProj := by
  let e : EuclideanSpace ℝ (Fin 3) ≃ₜ ℝ × ℂ :=
    { toFun := fun x => (x 0, Complex.equivRealProdCLM.symm (x 1, x 2))
      invFun := fun q => WithLp.toLp 2 ![q.1, q.2.re, q.2.im]
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun q => Prod.ext rfl (Complex.equivRealProdCLM.symm_apply_apply q.2)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h : circleComplexProj = Prod.map Circle.exp id ∘ e := funext fun x =>
    Prod.ext rfl (Complex.ext (by simp [circleComplexProj, e]) (by simp [circleComplexProj, e]))
  rw [h]
  exact (isLocalHomeomorph_prodMap Circle.isCoveringMap_exp.isLocalHomeomorph
    (Homeomorph.refl ℂ).isLocalHomeomorph).comp e.isLocalHomeomorph

theorem surjective_circleComplexProj : Function.Surjective circleComplexProj := fun y => by
  obtain ⟨s, hs⟩ := Circle.exp_surjective y.1
  exact ⟨WithLp.toLp 2 ![s, y.2.re, y.2.im], Prod.ext (by simpa [circleComplexProj] using hs)
    (Complex.ext (by simp [circleComplexProj]) (by simp [circleComplexProj]))⟩

theorem circleComplexProj_add_sub {x y : EuclideanSpace ℝ (Fin 3)}
    (h : circleComplexProj x = circleComplexProj y) (z : EuclideanSpace ℝ (Fin 3)) :
    circleComplexProj (z + (y - x)) = circleComplexProj z := by
  simp only [circleComplexProj, Prod.ext_iff, Complex.ext_iff] at h ⊢
  simp [exp_add_sub h.1, ← h.2.1, ← h.2.2]

/-- A map to `S¹ × ℂ` from a simply connected space lifts to three-space. -/
theorem exists_lift_circleComplexProj {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (f : C(A, Circle × ℂ)) :
    ∃ F : C(A, EuclideanSpace ℝ (Fin 3)), circleComplexProj ∘ F = f := by
  obtain ⟨a⟩ : Nonempty A := PathConnectedSpace.nonempty
  obtain ⟨t, ht⟩ := Circle.exp_surjective (f a).1
  obtain ⟨H, hH⟩ := (Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun b => (f b).1, by fun_prop⟩ a t ht).exists.imp fun _ h => h.2
  exact ⟨⟨fun b => WithLp.toLp 2 ![H b, (f b).2.re, (f b).2.im], by fun_prop⟩, funext fun b =>
    Prod.ext (by simpa [circleComplexProj] using congrFun hH b)
      (Complex.ext (by simp [circleComplexProj]) (by simp [circleComplexProj]))⟩

/-- `S¹ × ℂ` is irreducible. -/
theorem isIrreducible_circle_prod_complexPlane : IsIrreducible (Circle × ℂ) :=
  isIrreducible_of_euclidean_cover isLocalHomeomorph_circleComplexProj
    surjective_circleComplexProj (fun f => exists_lift_circleComplexProj f) fun x y hxy hne =>
    ⟨Homeomorph.addRight (y - x), circleComplexProj_add_sub hxy, by simp,
      fun _ hK hK' => not_mapsTo_addRight (sub_ne_zero.2 (Ne.symm hne)) hK hK'⟩

/-- The open solid torus as a common open part of the solid torus and `S¹ × ℂ`. -/
def solidTorusInteriorChart : OpenPartialHomeomorph SolidTorus (Circle × ℂ) where
  toFun p := (p.1, p.2)
  invFun q := (q.1, if h : ‖q.2‖ ≤ 1 then ⟨q.2, mem_closedBall_zero_iff.2 h⟩ else ⟨0, by simp⟩)
  source := SolidTorus.openPart
  target := {q | ‖q.2‖ < 1}
  map_source' p hp := hp
  map_target' q hq := by
    simp [SolidTorus.openPart, le_of_lt (show ‖q.2‖ < 1 from hq), show ‖q.2‖ < 1 from hq]
  left_inv' p hp := by simp [le_of_lt (show ‖(p.2 : ℂ)‖ < 1 from hp)]
  right_inv' q hq := by
    simp [le_of_lt (show ‖q.2‖ < 1 from hq)]
  open_source := isOpen_lt (by fun_prop) continuous_const
  open_target := isOpen_lt (by fun_prop) continuous_const
  continuousOn_toFun := (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)).continuousOn
  continuousOn_invFun := continuous_fst.continuousOn.prodMk <| by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2
      (continuous_snd.continuousOn.congr fun q hq => ?_)
    simp [le_of_lt (show ‖q.2‖ < 1 from hq)]

theorem manifoldInterior_solidTorus_subset :
    manifoldInterior 3 SolidTorus ⊆ SolidTorus.openPart := fun p hp =>
  lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.2.2) fun h =>
    (mem_manifoldBoundary_solidTorus_iff p).2 h hp

/-- The solid torus is orientable. -/
theorem isOrientableManifold_solidTorus : IsOrientableManifold 3 SolidTorus :=
  isOrientableManifold_of_partialHomeomorph isTopologicalManifoldWithBoundary_solidTorus
    (isOrientableManifold_of_translation_cover isLocalHomeomorph_circleComplexProj
      surjective_circleComplexProj fun _ _ h => circleComplexProj_add_sub h)
    solidTorusInteriorChart manifoldInterior_solidTorus_subset

/-- The solid torus is irreducible. -/
theorem isIrreducible_solidTorus : IsIrreducible SolidTorus := by
  refine ⟨isTopologicalManifoldWithBoundary_solidTorus, fun S ⟨g⟩ ⟨c, hc, hc₀⟩ => ?_⟩
  let ι : SolidTorus → Circle × ℂ := fun p => (p.1, p.2)
  have hι : IsEmbedding ι := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  let u₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have : Nonempty (S × Ioo (-1 : ℝ) 1) := ⟨(g.symm u₀, ⟨0, by simp⟩)⟩
  have hin : ∀ q, c q ∈ SolidTorus.openPart := fun q => manifoldInterior_solidTorus_subset <| by
    let sh : Ioo (-1 : ℝ) 1 → Ioi (0 : ℝ) := fun t => ⟨t.1 + 2, by
      show 0 < t.1 + 2
      linarith [t.2.1]⟩
    have hsh : IsOpenEmbedding sh := by
      refine IsOpenEmbedding.of_comp _ isOpen_Ioi.isOpenEmbedding_subtypeVal ?_
      exact (Homeomorph.addRight (2 : ℝ)).isOpenEmbedding.comp
        isOpen_Ioo.isOpenEmbedding_subtypeVal
    let i : S × Ioo (-1 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) := fun q =>
      ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm (g q.1, sh q.2)).1
    have hi : IsOpenEmbedding i := isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
      ((homeomorphUnitSphereProd _).symm.isOpenEmbedding.comp (g.isOpenEmbedding.prodMap hsh))
    exact ⟨(hc.toOpenPartialHomeomorph c).symm.trans (hi.toOpenPartialHomeomorph i), by simp⟩
  have hsub : S ⊆ SolidTorus.openPart := fun x hx => by
    have := hin (⟨x, hx⟩, ⟨0, by simp⟩)
    rwa [hc₀] at this
  let eT : S ≃ₜ ι '' S := hι.homeomorphImage S
  have hT : IsTwoSided (ι '' S) := by
    refine ⟨fun q => ι (c (eT.symm q.1, q.2)), ?_, fun x =>
      (congrArg ι (hc₀ (eT.symm x))).trans (congrArg Subtype.val (eT.apply_symm_apply x))⟩
    have h := hc.comp (eT.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding
    exact IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hι.continuous.comp h.continuous) (hι.injective.comp h.injective) fun V hV => by
        show IsOpen ((ι ∘ (c ∘ fun q : _ × Ioo (-1 : ℝ) 1 => (eT.symm q.1, q.2))) '' V)
        rw [image_comp ι]
        exact solidTorusInteriorChart.isOpen_image_of_subset_source (h.isOpenMap V hV)
          (image_subset_iff.2 fun q _ => hin _)
  obtain ⟨f, hf, hfS⟩ := isIrreducible_circle_prod_complexPlane.2 _ ⟨eT.symm.trans g⟩ hT
  -- the open ball is sent onto an open set
  have : SimplyConnectedSpace (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    have := (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace ⟨0, by simp⟩
    inferInstance
  have : LocallyPathConnectedSpace (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isOpen_ball.locallyPathConnectedSpace
  let f₀ : C(ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Circle × ℂ) :=
    ⟨fun v => f ⟨v, ball_subset_closedBall v.2⟩,
      hf.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  obtain ⟨F, hF⟩ := exists_lift_circleComplexProj f₀
  classical
  let F' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v =>
    if h : v ∈ ball 0 1 then F ⟨v, h⟩ else 0
  have hF' : ∀ v (h : v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1),
      circleComplexProj (F' v) = f ⟨v, ball_subset_closedBall h⟩ := fun v h => by
    simp only [F', dif_pos h]
    exact congrFun hF ⟨v, h⟩
  let U : Set (Circle × ℂ) := circleComplexProj '' (F' '' ball 0 1)
  have hU : IsOpen U := by
    refine isLocalHomeomorph_circleComplexProj.isOpenMap _
      (isOpen_image_of_continuousOn_injOn isOpen_ball ?_ fun v hv w hw h => ?_)
    · rw [continuousOn_iff_continuous_domRestrict]
      refine F.continuous.congr fun v => ?_
      show F v = F' v.1
      simp only [F']
      rw [dif_pos v.2]
    · have := hf.injective ((hF' v hv).symm.trans ((congrArg circleComplexProj h).trans (hF' w hw)))
      exact congrArg Subtype.val this
  -- the outside is connected and not compact, so the ball misses it
  let W : Set (Circle × ℂ) := {q | 1 ≤ ‖q.2‖}
  have hWc : IsPreconnected W := by
    have : PreconnectedSpace Circle :=
      (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
    have hW : W = (fun q : Circle × Circle × ℝ => (q.1, q.2.2 • (q.2.1 : ℂ))) ''
        (univ ×ˢ univ ×ˢ Ici (1 : ℝ)) := by
      ext q
      constructor
      · intro hq
        have hne : q.2 ≠ 0 := fun h => by simp [W, h] at hq; linarith
        refine ⟨(q.1, ⟨q.2 / ‖q.2‖, mem_sphere_zero_iff_norm.2 (by simp [hne])⟩, ‖q.2‖),
          ⟨mem_univ _, mem_univ _, hq⟩, Prod.ext rfl ?_⟩
        simp [Complex.real_smul, mul_div_cancel₀, hne]
      · rintro ⟨q', ⟨-, -, (h : (1 : ℝ) ≤ q'.2.2)⟩, rfl⟩
        simpa [W, Circle.norm_coe] using h.trans (le_abs_self _)
    rw [hW]
    exact (isPreconnected_univ.prod (isPreconnected_univ.prod isPreconnected_Ici)).image _
      (by fun_prop)
  have hK : IsCompact (range f) := by
    have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    exact isCompact_range hf.continuous
  have hWU : W ∩ range f ⊆ U := by
    rintro y ⟨hy, v, rfl⟩
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 v.2) with h | h
    · exact ⟨_, ⟨v.1, mem_ball_zero_iff.2 h, rfl⟩, hF' v.1 (mem_ball_zero_iff.2 h)⟩
    · obtain ⟨x, hx, hxv⟩ : f v ∈ ι '' S := hfS ▸ ⟨v, h, rfl⟩
      exact absurd (hxv ▸ hsub hx : ‖(f v).2‖ < 1) (not_lt.2 hy)
  have hUf : U ⊆ range f := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, (hF' v hv).symm⟩
  have hdisj : ∀ y ∈ W, y ∉ range f := by
    intro y hy hyf
    have hall : W ⊆ range f := fun z hz => by
      by_contra hzf
      obtain ⟨w, hw, hw₁, hw₂⟩ := hWc U (range f)ᶜ hU hK.isClosed.isOpen_compl
        (fun w hw => or_iff_not_imp_right.2 fun h => hWU ⟨hw, not_not.1 h⟩)
        ⟨y, hy, hWU ⟨hy, hyf⟩⟩ ⟨z, hz, hzf⟩
      exact hw₂ (hUf hw₁)
    obtain ⟨R, hR⟩ := (hK.image continuous_snd).isBounded.exists_norm_le
    have hm : ((1 : Circle), ((|R| + 1 : ℝ) : ℂ)) ∈ W := by
      show 1 ≤ ‖((|R| + 1 : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < |R| + 1)]
      linarith [abs_nonneg R]
    have := hR _ ⟨_, hall hm, rfl⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < |R| + 1)] at this
    linarith [le_abs_self R]
  have hle : ∀ v, (f v).2 ∈ closedBall (0 : ℂ) 1 := fun v =>
    mem_closedBall_zero_iff.2 (le_of_not_ge fun h => hdisj _ h ⟨v, rfl⟩)
  let f' := fun v => (((f v).1, ⟨(f v).2, hle v⟩) : SolidTorus)
  have hf' : IsEmbedding f' := IsEmbedding.of_comp (by fun_prop) hι.continuous hf
  exact ⟨f', hf', hι.injective.image_injective (by rw [← image_comp]; exact hfS)⟩

end Canon
