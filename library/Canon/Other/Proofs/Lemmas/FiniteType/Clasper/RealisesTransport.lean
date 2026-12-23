import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.ChangeCoordinates
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Realises
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Transport
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Compact
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.IsotopicNear
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPostcomp

/-!
# A realised motion in other coordinates

The end of a plane motion, applied at every height, carries an upright tree to an upright tree
when it is a product of increasing maps on the rectangle of the leaf. The new tree realises the
motion seen in the new coordinates. A realised motion is realised over larger plans too.

## Main results

* `Canon.Clasper.Realises.exists_changeCoordinates`, `Canon.Clasper.Realises.mono`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open UnknotTube (V)

/-- The end of an ambient isotopy as a diffeomorphism. -/
def AmbientIsotopy.endDiffeomorph (ψ : AmbientIsotopy) : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V where
  toFun := ψ.toFun 1
  invFun := ψ.invFun 1
  left_inv := ψ.left_inv 1
  right_inv := ψ.right_inv 1
  contMDiff_toFun := (ψ.smooth_at 1).contMDiff
  contMDiff_invFun := (ψ.smooth_inv_at 1).contMDiff

/-- The end of an ambient isotopy pushes all of space. -/
theorem AmbientIsotopy.isOpenPush_end (ψ : AmbientIsotopy) :
    IsOpenPush (standardOrientation 3) (standardOrientation 3) univ ψ.endDiffeomorph :=
  ⟨isOpen_univ, ψ.endDiffeomorph.injective.injOn, fun _ _ => ψ.endDiffeomorph.isLocalDiffeomorph _,
    fun p _ => ψ.preservesOrientationAt_toFun 1 p⟩

/-- A taming map seen through the end of an ambient isotopy tames the carried clasper. -/
theorem GraphClasper.IsTamingMap.transport_end {G : GraphClasper (standardOrientation 3)}
    {χ : V → V} (h : G.IsTamingMap χ) (ψ : AmbientIsotopy) :
    (G.transport ψ.isOpenPush_end (subset_univ _)).IsTamingMap
      (ψ.endDiffeomorph ∘ χ ∘ ψ.endDiffeomorph.symm) := by
  obtain ⟨τ, σ, hτ, hg, hfix⟩ := h
  have hD : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3)
      ψ.endDiffeomorph := fun p => ψ.preservesOrientationAt_toFun 1 p
  refine ⟨fun i => ψ.endDiffeomorph ∘ τ i, fun i => ψ.endDiffeomorph ∘ σ i,
    G.isSurgeryLink_transport _ _ hτ,
    (hg.comp_diffeomorph ψ.endDiffeomorph hD).postcomp_diffeomorph ψ.endDiffeomorph hD,
    fun x hx => ?_⟩
  have hx' : ψ.endDiffeomorph.symm x ∉ G.region := fun hm => hx <| by
    rw [GraphClasper.transport_region]
    exact ⟨_, hm, ψ.endDiffeomorph.apply_symm_apply x⟩
  simp [hfix _ hx']

namespace Clasper

open PlaneMotion (shadow point MeetsInLines IsTracks)

variable {f f' : Fin 3 → ℝ → ℝ} {C S : Set ℂ} {F : PlaneMotion}
  {T : GraphClasper (standardOrientation 3)} {v : Fin T.numConstituents}

/-- The end of `G`, at every height, carries a tree that realises `F` to one that realises `F` in
the new coordinates: `G` ends as a product of increasing maps on the rectangle of the leaf. -/
theorem Realises.exists_changeCoordinates (h : Realises T v f C S F) (G : PlaneMotion)
    (hf : ∀ i, ContDiff ℝ ∞ (f' i)) (hmono : ∀ i, StrictMono (f' i)) (hf₂ : f' 2 = f 2)
    (hbox : ∀ a ∈ Icc (-5 : ℝ) 7, ∀ b : ℝ, |b| ≤ 4 →
      G.toFun 1 ⟨f 0 a, f 1 b⟩ = ⟨f' 0 a, f' 1 b⟩) :
    ∃ T' v', Realises T' v' f' (G.toFun 1 '' C) (G.toFun 1 '' S) (F.changeCoordinates G) ∧
      T'.treeDegree = T.treeDegree := by
  set ψ := G.isotopy (φ := fun _ => 1) contDiff_const
  set Φ := ψ.endDiffeomorph
  have hΦ : ∀ y, Φ y = point (G.toFun 1 (shadow y)) (y 2) := fun y =>
    G.isotopy_toFun_one (φ := fun _ => 1) contDiff_const y
  set T' := T.transport ψ.isOpenPush_end (subset_univ _)
  have hchart : T'.constituentChart v = Φ ∘ T.constituentChart v :=
    T.pushedConstituent_of_eq_univ ψ.isOpenPush_end (subset_univ _) rfl v
  have hregion : T'.region = Φ '' T.region := T.transport_region _ _
  have hplan : ∀ a b c d : ℝ, -5 ≤ a → b ≤ 7 → -4 ≤ c → d ≤ 4 →
      G.toFun 1 '' planRect f a b c d = planRect f' a b c d := fun a b c d ha hb hc hd => by
    rw [planRect, planRect, image_image]
    refine image_congr fun x hx => hbox _ ⟨ha.trans hx.1.1, hx.1.2.trans hb⟩ _ (abs_le.2 ?_)
    exact ⟨hc.trans hx.2.1, hx.2.2.trans hd⟩
  have haxis : G.toFun 1 '' leafAxis f = leafAxis f' := by
    rw [leafAxis, leafAxis, image_image]
    exact image_congr fun a ha => hbox a ⟨by linarith [ha.1], by linarith [ha.2]⟩ 0 (by norm_num)
  have hcolumn : freeColumn f' ⊆ G.toFun 1 '' freeColumn f :=
    (hplan (-5) 3 (-3) 3 le_rfl (by norm_num) (by norm_num) (by norm_num)).symm.subset
  have hside : G.toFun 1 '' leafSide f = leafSide f' := by
    rw [leafSide, leafSide, image_image]
    exact image_congr fun b hb => hbox 0 (by norm_num) b
      (abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩)
  refine ⟨T', v, ⟨h.isTree, h.isStrict, ⟨h.upright.kind_eq, hf, hmono, fun p hp => ?_,
    h.upright.isCompact.image G.endHomeomorph.continuous, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_,
    fun R' hR' Q' hQ' K' hK' => ?_, ?_⟩, rfl⟩
  · rw [hchart, comp_apply, hΦ, h.upright.shadow_chart hp, hbox _ hp.1 _ hp.2.1,
      h.upright.chart_eq hp]
    ext j
    fin_cases j <;> simp [point, productMap, hf₂]
  · rw [hregion]
    have himg : Φ '' PlaneMotion.slab C ⊆ PlaneMotion.slab (G.toFun 1 '' C) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [hΦ]
      exact ⟨by simpa using mem_image_of_mem _ hy.1, by simpa using hy.2⟩
    exact ((image_mono h.upright.region_subset).trans
      (Φ.toHomeomorph.image_interior _).subset).trans (interior_mono himg)
  · rw [hregion]
    rintro _ ⟨x, hx, rfl⟩ hs
    rw [hΦ, PlaneMotion.shadow_point] at hs
    obtain ⟨u, hu, he⟩ := hcolumn hs
    obtain ⟨p, hp, rfl⟩ := h.upright.column_subset x hx (G.injective 1 he ▸ hu)
    exact ⟨p, hp, by rw [hchart]; rfl⟩
  · rw [← hplan (-3) 6 (-2) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      ← image_sdiff (G.injective 1)]
    exact h.supportedIn.changeCoordinates G
  · rw [← hside]
    rintro _ ⟨w, hw, rfl⟩
    rw [PlaneMotion.changeCoordinates_toFun, G.left_inv, h.side_back w hw]
  · rintro _ ⟨w, hw, rfl⟩
    rw [PlaneMotion.changeCoordinates_toFun, G.left_inv, h.others_back w hw]
  · rw [← hplan (-3) 6 (-2) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    refine (disjoint_image_iff (G.injective 1)).2 h.others_outside |>.mono_right ?_
    rw [image_union]
    exact union_subset_union_right _ hcolumn
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨w, hw, hk, x, hx, e⟩ := h.others_cover u hu
    refine ⟨w, hw, hk, x, hx, ?_⟩
    rw [show T'.constituentChart w x = Φ (T.constituentChart w x) from
      congrFun (T.pushedConstituent_of_eq_univ ψ.isOpenPush_end (subset_univ _) rfl w) x,
      hΦ, PlaneMotion.shadow_point, e]
  all_goals
    set g := G.invFun 1
    have hg : ∀ A : Set ℂ, g '' (G.toFun 1 '' A) = A := fun A => by
      simp [g, image_image, G.left_inv]
  · have hsub : g '' R' ⊆ leafAxis f ∧ g '' Q' ⊆ leafSide f :=
      ⟨hg (leafAxis f) ▸ image_mono (haxis.symm ▸ hR'), hg (leafSide f) ▸
        image_mono (hside.symm ▸ hQ')⟩
    obtain ⟨K, hK, -, hcur, -⟩ := hK'.exists_changeCoordinates G.symm
    simp only [PlaneMotion.symm_toFun_one, image_union] at hK hcur
    change MeetsInLines K (g '' (G.toFun 1 '' C)) (g '' (G.toFun 1 '' S) ∪ g '' R' ∪ g '' Q') at hK
    rw [hg, hg] at hK
    obtain ⟨hfor, hothers⟩ := h.isFor _ hsub.1 _ hsub.2 K hK
    have himg : Φ '' range K.curve = range K'.curve := by
      rw [← range_comp]
      refine congrArg range (funext fun t => ?_)
      rw [comp_apply, hcur, hΦ]
      simp [G.right_inv]
    refine ⟨himg ▸ (T.isFor_transport _ _ (subset_univ _)).1 hfor, fun w hw hk => ?_⟩
    obtain ⟨P, hP, hc⟩ := hothers w hw hk
    exact ⟨P, himg ▸ T.diskLeafMeets_transport _ _ (subset_univ _) hk hP, hc⟩
  · obtain ⟨χ, hχ, hs⟩ := h.surgery
    refine ⟨_, hχ.transport_end ψ, fun R' hR' Q' hQ' K' hK' hγ' => ?_⟩
    have hsub : g '' R' ⊆ leafAxis f ∧ g '' Q' ⊆ leafSide f :=
      ⟨hg (leafAxis f) ▸ image_mono (haxis.symm ▸ hR'), hg (leafSide f) ▸
        image_mono (hside.symm ▸ hQ')⟩
    obtain ⟨K, hK, -, hcur, hins⟩ := hK'.exists_changeCoordinates G.symm
    have hset : G.symm.toFun 1 '' (G.toFun 1 '' S ∪ R' ∪ Q') = S ∪ g '' R' ∪ g '' Q' := by
      simp [image_union, image_image, g, G.left_inv]
    have hCset : G.symm.toFun 1 '' (G.toFun 1 '' C) = C := by simp [image_image, G.left_inv]
    have hK₀ : MeetsInLines K C (S ∪ g '' R' ∪ g '' Q') := hCset ▸ hset ▸ hK
    obtain ⟨L, hL, hLt⟩ := hs _ hsub.1 _ hsub.2 K hK₀ (h.isTracks hsub.1 hsub.2 hK₀)
    obtain ⟨L', hL'⟩ : ∃ L' : Knot, L'.curve = Φ ∘ L.curve :=
      ⟨L.move ψ, funext fun t => rfl⟩
    refine ⟨L', ?_, ?_⟩
    · funext t
      rw [hL', comp_apply, hL, comp_apply, comp_apply, comp_apply, comp_apply]
      have : K'.curve t = Φ (K.curve t) := by
        rw [hcur, hΦ]
        simp [G.right_inv]
      rw [this, Φ.symm_apply_apply]
    · have himg : ψ.toFun 1 '' PlaneMotion.slab C = PlaneMotion.slab (G.toFun 1 '' C) := by
        show Φ '' _ = _
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [hΦ]
          exact ⟨by simpa using mem_image_of_mem _ hx.1, by simpa using hx.2⟩
        · rintro ⟨⟨w, hw, e⟩, hy⟩
          exact ⟨point w (y 2), ⟨by simpa using hw, by simpa using hy⟩, by rw [hΦ]; simp [e]⟩
      have hnear := hLt.move ψ (K' := L.move ψ) (fun _ => rfl)
        (L' := (hK₀.insert (h.isTracks hsub.1 hsub.2 hK₀)).move ψ) (fun _ => rfl)
        himg.subset
      refine ((Knot.IsotopicNear.of_curve_eq ?_).trans hnear).trans (.of_curve_eq ?_)
      · rw [hL']
        rfl
      have hmap : G.symm.mapTracks (F.changeCoordinates G).tracks = F.tracks := by
        funext q z
        simp [PlaneMotion.mapTracks, PlaneMotion.tracks, PlaneMotion.changeCoordinates_toFun,
          PlaneMotion.symm, G.left_inv, G.invFun_before le_rfl]
      have hγ₀ := hγ'.mapTracks G.symm
      funext t
      have e := congrFun (hins _ hγ' hγ₀).2 t
      simp only [MeetsInLines.insert_curve, hmap, hCset, comp_apply] at e
      simp only [PlaneMotion.symm_toFun_one] at e
      show Φ (PlaneMotion.insertCurve C F.tracks K.curve t) = _
      rw [e, hΦ]
      simp [G.right_inv]

/-- A tree that realises a motion over a plan realises it over every larger compact one. -/
theorem Realises.mono {C' : Set ℂ} (h : Realises T v f C S F) (hC : C ⊆ C') (hC' : IsCompact C')
    (hS : S ∪ leafAxis f ∪ leafSide f ⊆ interior C) : Realises T v f C' S F := by
  have hsub : ∀ R ⊆ leafAxis f, ∀ Q ⊆ leafSide f, S ∪ R ∪ Q ⊆ interior C := fun R hR Q hQ =>
    (union_subset_union (union_subset_union_right S hR) hQ).trans hS
  refine ⟨h.isTree, h.isStrict,
    { h.upright with
      isCompact := hC'
      region_subset := h.upright.region_subset.trans
        (interior_mono (PlaneMotion.slab_mono hC)) },
    h.supportedIn.mono (sdiff_le_sdiff_right hC), h.side_back, h.others_back, h.others_outside,
    h.others_cover,
    fun R hR Q hQ K hK =>
      h.isFor R hR Q hQ K (hK.anti hC h.upright.isCompact.isClosed (hsub R hR Q hQ)), ?_⟩
  obtain ⟨χ, hχ, hs⟩ := h.surgery
  refine ⟨χ, hχ, fun R hR Q hQ K hK hγ => ?_⟩
  have hK₀ := hK.anti hC h.upright.isCompact.isClosed (hsub R hR Q hQ)
  obtain ⟨K', hK', ht⟩ := hs R hR Q hQ K hK₀ (h.isTracks hR hQ hK₀)
  exact ⟨K', hK', (ht.mono (PlaneMotion.slab_mono hC)).trans (hK.insert_anti hC hK₀ hγ _)⟩

end Clasper

end Canon
