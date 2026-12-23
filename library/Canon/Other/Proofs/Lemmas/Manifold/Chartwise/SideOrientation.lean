import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.CollapseComparison
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelModel
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SidePi1
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveDual
import Canon.Other.Proofs.Lemmas.Topology.CircleMapHomotopy

/-!
# Orientation of a diffeomorphism matched on the sides of an end surface

A diffeomorphism of closed connected oriented 3-manifolds which carries the sides of an end
surface to those of the end surface moved by an orientation-preserving homeomorphism, and does on
the surface what the homeomorphism does up to homotopy and conjugation, preserves orientation.
Two curves of the surface crossing once give two circle maps with one regular common point; with
the side function they give a collapse to the three-sphere, of the same class on pulling back by
both maps.

## Main results

* `IsLevelProduct.map`
* `isOrientationPreserving_of_sides`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff unitInterval Real

namespace Canon

/-- A homeomorphism carries a product between the two extreme heights to one. -/
theorem IsLevelProduct.map {Sig N N' : Type*} [TopologicalSpace Sig] [TopologicalSpace N]
    [TopologicalSpace N'] {f : C(N, ℝ)} {e : Sig × ℝ → N} (hl : IsLevelProduct f e) (h : N ≃ₜ N') :
    IsLevelProduct (f.comp (h.symm : C(N', N))) (h ∘ e) := by
  obtain ⟨k, hk, hfk⟩ := hl.exists_level
  refine ⟨h.isOpenEmbedding.comp hl.isOpenEmbedding, fun x => hl.mem _, ?_, k, hk, fun a t => ?_⟩
  · rw [range_comp, hl.range_eq]
    exact Homeomorph.image_eq_preimage_symm h _
  · change f (h.symm (h (e (a, t)))) = k t
    rw [h.symm_apply_apply, hfk]

namespace Chartwise

private theorem coe_exp_pi : (Circle.exp π : ℂ) = -1 := by
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]

/-- Two curves crossing once give two circle maps with one regular common point over `-1`. -/
private theorem exists_circle_pair (S : ClosedOrientedManifold 2)
    (γ δ : SimpleClosedCurve (𝓡 2) S.carrier) (hγδ : γ.IsTransverse δ)
    (hone : (γ.range ∩ δ.range).ncard = 1) :
    ∃ (a b : C(S.carrier, Circle)) (p : S.carrier),
      MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (fun s => (a s : ℂ)) p ∧
      MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (fun s => (b s : ℂ)) p ∧
      (∀ s, (a s : ℂ) = -1 ∧ (b s : ℂ) = -1 ↔ s = p) ∧
      ∀ w, (differential (𝓡 2) 𝓘(ℝ, ℂ) (fun s => (a s : ℂ)) p w).im = 0 →
        (differential (𝓡 2) 𝓘(ℝ, ℂ) (fun s => (b s : ℂ)) p w).im = 0 → w = 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨p, hp⟩ := ncard_eq_one.1 hone
  obtain ⟨⟨t₁, ht₁⟩, t₂, ht₂⟩ : p ∈ γ.range ∩ δ.range := hp ▸ mem_singleton p
  obtain ⟨a, has, ha, hda, -⟩ := γ.exists_dualMap S.orientation
  obtain ⟨b, hbs, hb, hdb, -⟩ := δ.exists_dualMap S.orientation
  have hcont : ∀ {q : S.carrier → Circle}, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => (q x : ℂ)) →
      Continuous q := fun hq => (continuous_induced_rng).2 hq.continuous
  have hiff : ∀ {q : S.carrier → Circle} {θ : SimpleClosedCurve (𝓡 2) S.carrier},
      (∀ x, q x = Circle.exp π ↔ x ∈ θ.range) → ∀ x, (q x : ℂ) = -1 ↔ x ∈ θ.range := fun h x => by
    rw [← coe_exp_pi, ← h x]
    exact Subtype.coe_inj
  -- on a curve the differential of its circle map kills the velocity and has no real part
  have key : ∀ {q : S.carrier → Circle} {θ : SimpleClosedCurve (𝓡 2) S.carrier} (t : ℝ),
      θ t = p → ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => (q x : ℂ)) →
      (∀ x, (q x : ℂ) = -1 ↔ x ∈ θ.range) →
      differential (𝓡 2) 𝓘(ℝ, ℂ) (fun x => (q x : ℂ)) p (θ.velocity t) = 0 ∧
        ∀ w, (differential (𝓡 2) 𝓘(ℝ, ℂ) (fun x => (q x : ℂ)) p w).re = 0 := by
    intro q θ t ht hq hθ
    subst ht
    have hd := (hq (θ t)).mdifferentiableAt (by simp)
    refine ⟨?_, fun w => ?_⟩
    · have h1 := mfderiv_comp t hd ((θ.contMDiff_toFun t).mdifferentiableAt (by simp))
      rw [show (fun x => (q x : ℂ)) ∘ θ.toFun = fun _ => (-1 : ℂ) from
        funext fun u => (hθ _).2 ⟨u, rfl⟩, mfderiv_const] at h1
      exact (DFunLike.congr_fun h1 (1 : ℝ)).symm
    · have h1 : HasFDerivAt ((fun x => (q x : ℂ)) ∘ (extChartAt (𝓡 2) (θ t)).symm)
          (differential (𝓡 2) 𝓘(ℝ, ℂ) (fun x => (q x : ℂ)) (θ t))
          (extChartAt (𝓡 2) (θ t) (θ t)) := by
        have h2 := hd.hasMFDerivAt.2
        rw [show range (𝓡 2) = univ from range_id] at h2
        exact hasFDerivWithinAt_univ.1 h2
      have h2 : IsLocalMin (fun v => (q ((extChartAt (𝓡 2) (θ t)).symm v) : ℂ).re)
          (extChartAt (𝓡 2) (θ t) (θ t)) := Eventually.of_forall fun v => by
        change (q ((extChartAt (𝓡 2) (θ t)).symm (extChartAt (𝓡 2) (θ t) (θ t))) : ℂ).re ≤ _
        rw [extChartAt_to_inv, (hθ _).2 ⟨t, rfl⟩]
        have := (abs_le.1 ((Complex.abs_re_le_norm _).trans
          (Circle.norm_coe (q ((extChartAt (𝓡 2) (θ t)).symm v))).le)).1
        simpa using this
      exact DFunLike.congr_fun (h2.hasFDerivAt_eq_zero
        (Complex.reCLM.hasFDerivAt.comp _ h1)) w
  obtain ⟨ha₁, ha₂⟩ := key t₁ ht₁ has (hiff ha)
  obtain ⟨hb₁, hb₂⟩ := key t₂ ht₂ hbs (hiff hb)
  refine ⟨⟨a, hcont has⟩, ⟨b, hcont hbs⟩, p, (has p).mdifferentiableAt (by simp),
    (hbs p).mdifferentiableAt (by simp), fun s => ?_, fun w hwa hwb => ?_⟩
  · exact ((hiff ha s).and (hiff hb s)).trans (by rw [← mem_inter_iff, hp, mem_singleton_iff])
  have hspan := hγδ t₁ t₂ (ht₁.trans ht₂.symm)
  obtain ⟨r, r', rfl⟩ := Submodule.mem_span_pair.1 (hspan ▸ Submodule.mem_top (x := w))
  -- a map killing one velocity kills the other only if it vanishes
  have hne : ∀ {q : S.carrier → Circle} {u v : EuclideanSpace ℝ (Fin 2)},
      Submodule.span ℝ {u, v} = ⊤ →
      differential (𝓡 2) 𝓘(ℝ, ℂ) (fun x => (q x : ℂ)) p u = 0 →
      (∀ w, (differential (𝓡 2) 𝓘(ℝ, ℂ) (fun x => (q x : ℂ)) p w).re = 0) →
      mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun x => (q x : ℂ)) p ≠ 0 → ∀ c d : ℝ,
      (differential (𝓡 2) 𝓘(ℝ, ℂ) (fun x => (q x : ℂ)) p (c • u + d • v)).im = 0 → d = 0 := by
    intro q u v huv hu hre h0 c d him
    set D := differential (𝓡 2) 𝓘(ℝ, ℂ) (fun x => (q x : ℂ)) p
    rw [map_add, map_smul, map_smul, hu, smul_zero, zero_add] at him
    by_contra hd
    have hv : D v = 0 := Complex.ext (hre v) (by simpa [hd] using him)
    have hz : ∀ z : EuclideanSpace ℝ (Fin 2), D z = 0 := fun z => by
      obtain ⟨r, r', rfl⟩ := Submodule.mem_span_pair.1 (huv ▸ Submodule.mem_top (x := z))
      simp [hu, hv]
    exact h0 (ContinuousLinearMap.ext fun z => hz z)
  have h2 : r' = 0 := hne hspan ha₁ ha₂ (hda p ⟨t₁, ht₁⟩) r r' hwa
  have h1 : r = 0 := hne (Set.pair_comm (δ.velocity t₂) (γ.velocity t₁) ▸ hspan) hb₁ hb₂
    (hdb p ⟨t₂, ht₂⟩) r' r (by rwa [add_comm])
  simp [h1, h2]

variable {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {o' : ManifoldOrientation (𝓡 3) M'} {g : M' → ℝ}

/-- Functions read off the surface of a model are differentiable on it, and with the level
function they have independent differentials when their imaginary parts do on the surface. -/
private theorem injective_differentials (m : LevelModel o' g) {p : m.surface.carrier}
    (hgd : MDifferentiableAt (𝓡 3) 𝓘(ℝ) g (m.collar (p, 0)))
    (hg : mfderiv (𝓡 3) 𝓘(ℝ) g (m.collar (p, 0)) ≠ 0) {a b : m.surface.carrier → ℂ}
    (had : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) a p) (hbd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) b p)
    (hab : ∀ w, (differential (𝓡 2) 𝓘(ℝ, ℂ) a p w).im = 0 →
      (differential (𝓡 2) 𝓘(ℝ, ℂ) b p w).im = 0 → w = 0)
    {A B : M' → ℂ} (hA : ∀ z, A (m.collar z) = a z.1) (hB : ∀ z, B (m.collar z) = b z.1) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) A (m.collar (p, 0)) ∧
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) B (m.collar (p, 0)) ∧
      ∀ v, differential (𝓡 3) 𝓘(ℝ) g (m.collar (p, 0)) v = 0 →
        (differential (𝓡 3) 𝓘(ℝ, ℂ) A (m.collar (p, 0)) v).im = 0 →
        (differential (𝓡 3) 𝓘(ℝ, ℂ) B (m.collar (p, 0)) v).im = 0 → v = 0 := by
  set c := m.collar
  have hread : ∀ {u : m.surface.carrier → ℂ} {U : M' → ℂ}, (∀ z, U (c z) = u z.1) →
      MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) u p → MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) U (c (p, 0)) ∧
        ∀ w τ, differential (𝓡 3) 𝓘(ℝ, ℂ) U (c (p, 0))
          (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c (p, 0) (w, τ)) =
          differential (𝓡 2) 𝓘(ℝ, ℂ) u p w := by
    intro u U hU hu
    obtain ⟨F, hpF, hF⟩ := m.isLocalDiffeomorph (p, 0)
    have hy : c (p, 0) ∈ F.target := by
      rw [show c (p, 0) = F (p, 0) from hF hpF]
      exact F.map_source hpF
    have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) U (c (p, 0)) := by
      have hev : U =ᶠ[𝓝 (c (p, 0))] (fun z => u z.1) ∘ F.symm := by
        filter_upwards [F.open_target.mem_nhds hy] with y hy'
        change U y = u (F.symm y).1
        rw [← hU, show c (F.symm y) = y from (hF (F.map_target hy')).trans (F.right_inv hy')]
      refine MDifferentiableAt.congr_of_eventuallyEq ?_ hev
      have e : F.symm (c (p, 0)) = (p, 0) :=
        (congrArg F.symm (hF hpF)).trans (F.left_inv hpF)
      refine MDifferentiableAt.comp _ ?_
        ((F.contMDiffOn_invFun.contMDiffAt (F.open_target.mem_nhds hy)).mdifferentiableAt (by simp))
      rw [e]
      exact hu.comp _ mdifferentiableAt_fst
    refine ⟨hd, fun w τ => ?_⟩
    have h1 := mfderiv_comp (p, (0 : ℝ)) hd
      ((m.isLocalDiffeomorph.contMDiff (p, 0)).mdifferentiableAt (by simp))
    have h2 := mfderiv_comp (I' := 𝓡 2) (p, (0 : ℝ)) (f := Prod.fst) hu
      (mdifferentiableAt_fst (I' := 𝓘(ℝ)))
    rw [show U ∘ m.collar = u ∘ Prod.fst from funext hU, h2, mfderiv_fst] at h1
    exact (DFunLike.congr_fun h1 (w, τ)).symm
  obtain ⟨hAd, hA'⟩ := hread hA had
  obtain ⟨hBd, hB'⟩ := hread hB hbd
  refine ⟨hAd, hBd, fun v hv hvA hvB => ?_⟩
  set Dc := differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c (p, 0)
  have hbij := bijective_differential (m.isLocalDiffeomorph (p, 0)) (by simp)
  obtain ⟨⟨w, τ⟩, rfl⟩ := hbij.2 v
  rw [hA'] at hvA
  rw [hB'] at hvB
  obtain rfl : w = 0 := hab w hvA hvB
  set Dg := differential (𝓡 3) 𝓘(ℝ) g (c (p, 0))
  -- the level function is zero along the surface
  have hsurf : ∀ w, Dg (Dc (w, 0)) = 0 := fun w => by
    have h1 := mfderiv_comp p (g := g ∘ c) (f := fun s => (s, (0 : ℝ)))
      (hgd.comp (p, (0 : ℝ)) ((m.isLocalDiffeomorph.contMDiff (p, 0)).mdifferentiableAt (by simp)))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    rw [show (g ∘ c) ∘ (fun s => (s, (0 : ℝ))) = fun _ => (0 : ℝ) from
      funext fun s => (m.zero_iff s 0).2 rfl, mfderiv_const, mfderiv_prod_left,
      mfderiv_comp (p, (0 : ℝ)) hgd
        ((m.isLocalDiffeomorph.contMDiff (p, 0)).mdifferentiableAt (by simp))] at h1
    exact (DFunLike.congr_fun h1 w).symm
  suffices τ = 0 by subst this; exact map_zero Dc
  by_contra hτ
  refine hg (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨⟨w, θ⟩, rfl⟩ := hbij.2 v
  change Dg (Dc (w, θ)) = 0
  have e : ((w, θ) : EuclideanSpace ℝ (Fin 2) × ℝ) = (w, 0) + (θ / τ) • (0, τ) := by
    simp [hτ]
  rw [e, map_add, map_smul, map_add, map_smul, hsurf, hv]
  simp

end Chartwise

open Chartwise in
/-- A diffeomorphism that carries the sides of an end surface to those of the one moved by an
orientation-preserving homeomorphism, and loops of the surface to loops conjugate in the product
to their images under the homeomorphism, preserves orientation. -/
theorem isOrientationPreserving_of_sides {M M' : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [PreconnectedSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) M'} {h : M ≃ₜ M'}
    (hh : IsTopologicallyOrientationPreserving o o' h) (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M') {Sig : Type}
    [TopologicalSpace Sig] [CompactSpace Sig] [ConnectedSpace Sig] {f : C(M, ℝ)} {e : Sig × ℝ → M}
    (hl : IsLevelProduct f e) {H g : M → ℝ} {H' g' : M' → ℝ} (hH : IsEndSurface e H)
    (hH' : IsEndSurface (h ∘ e) H') (hg : IsSideFunction f e H g)
    (hg' : IsSideFunction (f.comp (h.symm : C(M', M))) (h ∘ e) H' g') (m' : LevelModel o' g')
    (hpos : ∀ x, 0 < g' (Φ x) ↔ 0 < g x) (hzero : ∀ x, g' (Φ x) = 0 ↔ g x = 0)
    (p p' : C(endZeros e H, range (h ∘ e))) (hp : ∀ x, (p x : M') = h x)
    (hp' : ∀ x, (p' x : M') = Φ x) {x₀ : endZeros e H} (q : Path (p x₀) (p' x₀))
    (hmark : ∀ c : Path x₀ x₀,
      ((c.map p.continuous).trans q).Homotopic (q.trans (c.map p'.continuous)))
    (γ δ : SimpleClosedCurve (𝓡 2) m'.surface.carrier) (hγδ : γ.IsTransverse δ)
    (hone : (γ.range ∩ δ.range).ncard = 1) :
    IsOrientationPreserving o o' Φ := by
  classical
  obtain ⟨a, b, s₀, had, hbd, hab, habd⟩ := exists_circle_pair m'.surface γ δ hγδ hone
  have hl' := hl.map h
  let W' := range (h ∘ e)
  have hW' : IsOpen W' := hl'.isOpenEmbedding.isOpen_range
  have hhW : ∀ x, h x ∈ W' ↔ x ∈ range e := fun x =>
    ⟨fun ⟨z, hz⟩ => ⟨z, h.injective hz⟩, fun ⟨z, hz⟩ => ⟨z, congrArg h hz⟩⟩
  have hz' : range (fun s => m'.collar (s, 0)) = endZeros (h ∘ e) H' :=
    m'.range_zero.trans (hg'.zeros_eq hl')
  have hzM : ∀ x, g x = 0 ↔ x ∈ endZeros e H := fun x => by rw [← hg.zeros_eq hl]; rfl
  -- the band of the product outside which both functions are constant
  obtain ⟨R₁, hR₁⟩ := hH.eq_sign
  obtain ⟨R₂, hR₂⟩ := hH'.eq_sign
  set R := max R₁ R₂
  set L := e '' univ ×ˢ Icc (-R) R
  have hout : ∀ x ∉ L, g x = -1 ∧ g' (h x) = -1 ∨ g x = 1 ∧ g' (h x) = 1 := fun x hx => by
    have hf : (f.comp (h.symm : C(M', M))) (h x) = f x := congrArg f (h.symm_apply_apply x)
    rcases hl.cases x with h0 | h1 | ⟨⟨u, t⟩, rfl⟩
    · exact .inl ⟨hg.neg_one x h0, hg'.neg_one _ (hf.trans h0)⟩
    · exact .inr ⟨hg.one x h1, hg'.one _ (hf.trans h1)⟩
    · rw [hg.eqOn (mem_range_self _), hg'.eqOn (⟨(u, t), rfl⟩ : h (e (u, t)) ∈ W')]
      rcases lt_or_ge t (-R) with ht | ht
      · exact .inl ⟨(hR₁ u t).1 (by linarith [le_max_left R₁ R₂]),
          (hR₂ u t).1 (by linarith [le_max_right R₁ R₂])⟩
      · have ht' : R < t := not_le.1 fun ht' => hx ⟨(u, t), ⟨mem_univ _, ht, ht'⟩, rfl⟩
        exact .inr ⟨(hR₁ u t).2 (by linarith [le_max_left R₁ R₂]),
          (hR₂ u t).2 (by linarith [le_max_right R₁ R₂])⟩
  have hzL : ∀ x, g x = 0 → x ∈ e '' univ ×ˢ Ioo (-R) R := fun x hx => by
    obtain ⟨⟨⟨u, t⟩, rfl⟩, -⟩ := (hzM x).1 hx
    refine ⟨(u, t), ⟨mem_univ _, ?_, ?_⟩, rfl⟩ <;> by_contra hcon
    · have := (hg.eqOn (mem_range_self _)).symm.trans hx
      rw [(hR₁ u t).1 (by linarith [le_max_left R₁ R₂])] at this
      norm_num at this
    · have := (hg.eqOn (mem_range_self _)).symm.trans hx
      rw [(hR₁ u t).2 (by linarith [le_max_left R₁ R₂])] at this
      norm_num at this
  set O := W' ∩ Φ '' (e '' univ ×ˢ Ioo (-R) R)
  have hO : IsOpen O := hW'.inter (Φ.toHomeomorph.isOpenMap _
    (hl.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)))
  have hzO : ∀ y, g' y = 0 → y ∈ O := fun y hy => by
    refine ⟨?_, Φ.symm y, hzL _ ((hzero _).1 (by rwa [Φ.apply_symm_apply])), Φ.apply_symm_apply y⟩
    exact ((hg'.zeros_eq hl').subset hy).1
  -- a short collar inside
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_univ (X := m'.surface.carrier)) (isCompact_singleton (x := (0 : ℝ)))
    (hO.preimage m'.isLocalDiffeomorph.contMDiff.continuous)
    fun z hz => hzO _ ((m'.zero_iff z.1 z.2).2 hz.2)
  obtain ⟨η, hη, hηv⟩ := Metric.mem_nhds_iff.1 (hv.mem_nhds (hv0 rfl))
  set C' := m'.collar '' univ ×ˢ Metric.ball (0 : ℝ) η
  have hC' : IsOpen C' := m'.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball)
  have hC'O : C' ⊆ O := image_subset_iff.2 fun z hz =>
    huv ⟨hu (mem_univ z.1), hηv hz.2⟩
  have hzC : ∀ y, g' y = 0 → y ∈ C' := fun y hy => by
    obtain ⟨⟨s, t⟩, rfl⟩ := m'.zeros_subset hy
    obtain rfl := (m'.zero_iff s t).1 hy
    exact mem_image_of_mem _ ⟨mem_univ _, Metric.mem_ball_self hη⟩
  -- the level below which we stay in it
  have hgc : Continuous g' := hg'.smooth.continuous
  obtain ⟨ε, hε, hε1, hεC⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ y, |g' y| ≤ ε → y ∈ C' := by
    rcases (C'ᶜ).eq_empty_or_nonempty with he | he
    · exact ⟨1, one_pos, le_rfl, fun y _ => by simpa using (compl_empty_iff.1 he).symm ▸ mem_univ y⟩
    · obtain ⟨y₀, hy₀, hmin⟩ := hC'.isClosed_compl.isCompact.exists_isMinOn he
        hgc.abs.continuousOn
      have : 0 < |g' y₀| := abs_pos.2 fun h0 => hy₀ (hzC _ h0)
      exact ⟨min (|g' y₀| / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, fun y hy =>
        by_contra fun hyC => by
          linarith [isMinOn_iff.1 hmin y hyC, min_le_left (|g' y₀| / 2) 1]⟩
  let gc : C(M', ℝ) := ⟨g', hgc⟩
  let gδ : C(M', ℝ) := ⟨fun y => g' y / ε, hgc.div_const ε⟩
  have hcl : closure (gδ ⁻¹' Ioo (-1) 1) ⊆ C' :=
    (closure_minimal (t := {y | |g' y| ≤ ε}) (fun y hy => by
      obtain ⟨h1, h2⟩ : -1 < g' y / ε ∧ g' y / ε < 1 := hy
      rw [lt_div_iff₀ hε] at h1
      rw [div_lt_iff₀ hε] at h2
      change |g' y| ≤ ε
      exact abs_le.2 ⟨by linarith, by linarith⟩) (isClosed_le hgc.abs continuous_const)).trans hεC
  -- the retraction of the collar to the surface
  let κ := m'.isOpenEmbedding.isEmbedding.homeomorphImage (univ ×ˢ Metric.ball (0 : ℝ) η)
  let ι : C(m'.surface.carrier, C') :=
    ⟨fun s => κ ⟨(s, 0), mem_univ _, Metric.mem_ball_self hη⟩, by fun_prop⟩
  have hι : ∀ s, (ι s : M') = m'.collar (s, 0) := fun s => rfl
  let r : C(C', m'.surface.carrier) := ⟨fun y => (κ.symm y).1.1, by fun_prop⟩
  have hretr : (ι.comp r).Homotopic (ContinuousMap.id C') := by
    refine ⟨{
      toFun := fun z => κ ⟨((κ.symm z.2).1.1, (z.1 : ℝ) * (κ.symm z.2).1.2), mem_univ _, ?_⟩
      continuous_toFun := κ.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
      map_zero_left := fun y => congrArg κ (Subtype.ext (Prod.ext rfl (by simp)))
      map_one_left := fun y => ?_ }⟩
    · have := mem_ball_zero_iff.1 (κ.symm z.2).2.2
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_nonneg z.1.2.1]
      rw [Real.norm_eq_abs] at this
      exact (mul_le_of_le_one_left (abs_nonneg _) z.1.2.2).trans_lt this
    · refine Eq.trans (congrArg κ ?_) (κ.apply_symm_apply y)
      exact Subtype.ext (Prod.ext rfl (by simp))
  -- the circle maps extended to the product
  have hCW : C' ⊆ W' := hC'O.trans inter_subset_left
  let j : C(C', W') := ⟨inclusion hCW, continuous_inclusion _⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M'
  have := hW'.locallyPathConnectedSpace
  have hconn : IsConnected W' := isConnected_range hl'.isOpenEmbedding.continuous
  have := Subtype.connectedSpace hconn
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := W')
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) m'.surface.carrier
  let θ : m'.surface.carrier ≃ₜ endZeros (h ∘ e) H' :=
    ((m'.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)).toHomeomorph).trans
      (Homeomorph.setCongr hz')
  have := Subtype.connectedSpace hH'.isConnected_zeros
  have : ConnectedSpace m'.surface.carrier := θ.symm.surjective.connectedSpace θ.symm.continuous
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := m'.surface.carrier)
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M'
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M'
  have := hW'.locallyCompactSpace
  have hloc : ∀ y : W', ∃ U : Set W', IsOpen U ∧ y ∈ U ∧ SimplyConnectedSpace U := fun y => by
    obtain ⟨V, hV, hyV, hVW, hVs⟩ := exists_simplyConnected_nhds (y : M') W' (hW'.mem_nhds y.2)
    refine ⟨Subtype.val ⁻¹' V, hV.preimage continuous_subtype_val, hyV, ?_⟩
    let φ : (Subtype.val ⁻¹' V : Set W') ≃ₜ V :=
      { toFun := fun z => ⟨z.1.1, z.2⟩
        invFun := fun z => ⟨⟨z, hVW z.2⟩, z.2⟩
        left_inv := fun z => rfl
        right_inv := fun z => rfl }
    exact φ.toHomotopyEquiv.simplyConnectedSpace
  have hbij : Bijective (FundamentalGroup.map (j.comp ι) s₀) := by
    refine (congrArg Bijective (funext fun z => ?_)).mp
      ((hH'.bijective (θ s₀)).comp (fundamentalGroup_map_bijective_of_homeomorph θ s₀))
    induction z using Path.Homotopic.Quotient.ind with | mk γ => rfl
  obtain ⟨α, hα⟩ := CircleMaps.exists_comp_homotopic hloc (j.comp ι) hbij a
  obtain ⟨β, hβ⟩ := CircleMaps.exists_comp_homotopic hloc (j.comp ι) hbij b
  -- on the surface the two pullbacks agree
  have hΦC : ∀ x, Φ x ∈ C' → h x ∈ W' := fun x hx => by
    obtain ⟨-, x', hx', e'⟩ := hC'O hx
    obtain rfl := Φ.injective e'
    exact (hhW _).2 (image_subset_range _ _ hx')
  let ψ : m'.surface.carrier ≃ₜ endZeros e H := θ.trans
    ((Φ.toHomeomorph.subtype (p := (· ∈ endZeros e H)) (q := (· ∈ endZeros (h ∘ e) H')) fun x => by
      rw [← hzM, ← hg'.zeros_eq hl', ← hzero]; rfl).symm)
  have hψ : ∀ s, Φ (ψ s) = m'.collar (s, 0) := fun s => Φ.toHomeomorph.apply_symm_apply _
  have := ψ.surjective.pathConnectedSpace ψ.continuous
  have := ψ.symm.isOpenEmbedding.locallyPathConnectedSpace
  let hU : C(Φ ⁻¹' C', W') := ⟨fun x => ⟨h x, hΦC x x.2⟩, by fun_prop⟩
  let ΦU : C(Φ ⁻¹' C', C') := ⟨fun x => ⟨Φ x, x.2⟩,
    (Φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let ΦV : C(C', Φ ⁻¹' C') := ⟨fun y => ⟨Φ.symm y, show Φ (Φ.symm y) ∈ C' by
      rw [Φ.apply_symm_apply]; exact y.2⟩,
    (Φ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hVU : ΦV.comp ΦU = ContinuousMap.id _ :=
    ContinuousMap.ext fun x => Subtype.ext (Φ.symm_apply_apply x)
  have hextend : ∀ (α : C(W', Circle)) (a : C(m'.surface.carrier, Circle)),
      (α.comp (j.comp ι)).Homotopic a → (α.comp j).Homotopic (a.comp r) ∧
        (α.comp hU).Homotopic ((a.comp r).comp ΦU) := by
    intro α a hαa
    refine ⟨((ContinuousMap.Homotopic.refl (α.comp j)).comp hretr).symm.trans
      (hαa.comp (ContinuousMap.Homotopic.refl r)), ?_⟩
    have h1 : (hU.comp (ΦV.comp ι)) = p.comp (ψ : C(m'.surface.carrier, endZeros e H)) :=
      ContinuousMap.ext fun s => Subtype.ext (by
        refine (congrArg h ?_).trans (hp (ψ s)).symm
        exact (congrArg Φ.symm ((hι s).trans (hψ s).symm)).trans (Φ.symm_apply_apply _))
    have h2 : p'.comp (ψ : C(m'.surface.carrier, endZeros e H)) = j.comp ι :=
      ContinuousMap.ext fun s => Subtype.ext (by
        change (p' (ψ s) : M') = (ι s : M')
        rw [hp', hψ, hι])
    have h3 : (α.comp (hU.comp (ΦV.comp ι))).Homotopic a := by
      refine ContinuousMap.Homotopic.trans ?_ hαa
      rw [h1, ← h2]
      exact (CircleMaps.homotopic_comp_of_conjugate (x₀ := x₀) p p' α q hmark).comp
        (ContinuousMap.Homotopic.refl (ψ : C(m'.surface.carrier, endZeros e H)))
    have h4 : (α.comp hU).Homotopic ((α.comp (hU.comp (ΦV.comp ι))).comp (r.comp ΦU)) := by
      have := ((ContinuousMap.Homotopic.refl ((α.comp hU).comp ΦV)).comp hretr).symm.comp
        (ContinuousMap.Homotopic.refl ΦU)
      simp only [ContinuousMap.comp_id, ContinuousMap.comp_assoc] at this ⊢
      rwa [hVU, ContinuousMap.comp_id] at this
    exact h4.trans (h3.comp (ContinuousMap.Homotopic.refl (r.comp ΦU)))
  obtain ⟨hαj, hαU⟩ := hextend α a hα
  obtain ⟨hβj, hβU⟩ := hextend β b hβ
  have hhom := homotopic_pairCollapse_comp h Φ.toHomeomorph hW' hC' hCW hΦC (g := gc) (gδ := gδ)
    hε hε1 (fun _ => rfl)
    (K := h '' L) (h.isClosedMap _ ((isCompact_endBand hl.isOpenEmbedding.continuous _ _).isClosed))
    (image_subset_iff.2 fun x hx => (hhW x).2 (image_subset_range _ _ hx))
    (fun y hy => by
      by_contra hyL
      have hx : h.symm y ∉ L := fun hx => hyL ⟨_, hx, h.apply_symm_apply y⟩
      obtain ⟨h1, h2⟩ : -1 < g' y ∧ g' y < 1 := hy
      rcases hout _ hx with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rw [h.apply_symm_apply] at h' <;> linarith)
    (L := L) (isCompact_endBand hl.isOpenEmbedding.continuous _ _).isClosed
    (fun x hx => (hhW x).2 (image_subset_range _ _ hx))
    (fun x hx => by
      have hfar : ε < |g' (Φ x)| := not_le.1 fun hle => by
        obtain ⟨-, x', hx', e'⟩ := hC'O (hεC _ hle)
        obtain rfl := Φ.injective e'
        exact hx (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) hx')
      rcases hout x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : g' (Φ x) ≤ 0 := not_lt.1 fun h' => by linarith [(hpos x).1 h']
        refine .inr ⟨h2.le, ?_⟩
        change g' (Φ x) / ε ≤ -1
        rw [div_le_iff₀ hε]
        rw [abs_of_nonpos this] at hfar
        linarith
      · have : 0 < g' (Φ x) := (hpos x).2 (by linarith)
        refine .inl ⟨h2.ge, ?_⟩
        change 1 ≤ g' (Φ x) / ε
        rw [le_div_iff₀ hε]
        rw [abs_of_pos this] at hfar
        linarith)
    hcl α β (a.comp r) (b.comp r) hαj hβj hαU hβU
  -- the one regular point
  have hr : ∀ (z : m'.surface.carrier × ℝ) (hz : m'.collar z ∈ C'), r ⟨m'.collar z, hz⟩ = z.1 :=
    fun z hz => congrArg Prod.fst (m'.injective
      (congrArg Subtype.val (κ.apply_symm_apply ⟨m'.collar z, hz⟩)))
  have : Nonempty m'.surface.carrier := ⟨s₀⟩
  let ext : (m'.surface.carrier → ℂ) → M' → ℂ := fun u y => u (invFun m'.collar y).1
  have hext : ∀ u z, ext u (m'.collar z) = u z.1 := fun u z =>
    congrArg (fun z => u z.1) (leftInverse_invFun m'.injective z)
  set y₀ := m'.collar (s₀, 0)
  have hy₀ : g' y₀ = 0 := (m'.zero_iff s₀ 0).2 rfl
  have hy₀C : y₀ ∈ C' := hzC _ hy₀
  have hGy : pairCollapse hC' gδ (a.comp r) (b.comp r) hcl y₀ = collapseCentre := by
    refine (pairCollapse_eq_centre_iff hcl).2 ⟨by simp [gδ, hy₀], hy₀C, ?_⟩
    simp only [ContinuousMap.comp_apply, y₀, hr]
    exact (hab s₀).2 rfl
  have huniq : ∀ y, pairCollapse hC' gδ (a.comp r) (b.comp r) hcl y = collapseCentre → y = y₀ := by
    intro y hy
    obtain ⟨h0, hyC, hab'⟩ := (pairCollapse_eq_centre_iff hcl).1 hy
    obtain ⟨⟨s, t⟩, rfl⟩ := image_subset_range _ _ hyC
    have h0' : g' (m'.collar (s, t)) = 0 := by simpa [gδ, hε.ne'] using h0
    obtain rfl := (m'.zero_iff s t).1 h0'
    simp only [ContinuousMap.comp_apply, hr] at hab'
    rw [(hab s).1 hab']
  have hgd : MDifferentiableAt (𝓡 3) 𝓘(ℝ) g' y₀ := hg'.smooth.mdifferentiable (by simp) y₀
  have hg0 : mfderiv (𝓡 3) 𝓘(ℝ) g' y₀ ≠ 0 := by
    have hy : y₀ ∈ endZeros (h ∘ e) H' := hg'.zeros_eq hl' ▸ hy₀
    rw [(eventuallyEq_of_mem (hW'.mem_nhds hy.1) hg'.eqOn).mfderiv_eq]
    exact hH'.regular _ hy.1 hy.2
  obtain ⟨hAd, hBd, hinj⟩ := injective_differentials m' hgd hg0 had hbd habd
    (hext fun s => (a s : ℂ)) (hext fun s => (b s : ℂ))
  have hAeq : ∀ (u : C(m'.surface.carrier, Circle)), ∀ᶠ y in 𝓝 y₀, ∀ hy : y ∈ C',
      ext (fun s => (u s : ℂ)) y = (u.comp r ⟨y, hy⟩ : ℂ) := fun u => .of_forall fun y hy => by
    obtain ⟨z, rfl⟩ := image_subset_range _ _ hy
    refine (hext (fun s => (u s : ℂ)) z).trans ?_
    rw [ContinuousMap.comp_apply, hr]
  have hsmul := hgd.hasMFDerivAt.const_smul ε⁻¹
  have hδeq : (gδ : M' → ℝ) = ε⁻¹ • g' := funext fun y => by simp [gδ, div_eq_inv_mul]
  exact isOrientationPreserving_of_homotopic_pairCollapse hh Φ hGy huniq
    (mdifferentiableAt_pairCollapse hcl hGy (by rw [hδeq]; exact hsmul.mdifferentiableAt)
      (hAeq a) (hAeq b) hAd hBd fun v hv hva hvb => hinj v (by
        rw [hδeq, differential, hsmul.mfderiv] at hv
        exact (smul_eq_zero.1 hv).resolve_left (inv_ne_zero hε.ne')) hva hvb)
    hhom

end Canon

end
