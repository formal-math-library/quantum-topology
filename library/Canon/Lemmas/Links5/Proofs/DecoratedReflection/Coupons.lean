import Canon.Bridge.Proofs.CGP.Exists.Lift
import Canon.Lemmas.Links5.Proofs.DecoratedReflection.Squares

/-!
# Turned coupons

A ribbon graph of the other part of the library that follows the figure of a ribbon graph gives every coupon a
new colour when it is turned around.  With these new colours the coupons of the turned graph are
those of every graph that follows the reversed figure.

## Main definitions

* `Links5.HasTurnedColours T G J g`: the new colours `g` are those of the turned graph.

## Main results

* `Links5.exists_hasTurnedColours`: there are such new colours.
* `Links5.exists_couponEquiv`: the correspondence of the coupons.
-/

open scoped Manifold ContDiff
open CategoryTheory QuantumGroup.UnrolledSl2 RibbonGraphB Set Function
open CGP

noncomputable section

namespace Links5

attribute [local instance] CGP.Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {S S' : DecoratedSurface r}
  {W : BordismB S.surface S'.surface} {T : CobordismGraph (S := S) (S' := S') W}
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) Y]
  [IsManifold (Canon.collarModel 2) ∞ Y]
  {G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) Y}

/-- The new colours `g` of the coupons are those of the turned graph: the coupon of `G` on the
square `w` becomes the coupon with the arrow `g w`. -/
def HasTurnedColours (T : CobordismGraph (S := S) (S' := S') W)
    (G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) Y)
    (J : W.carrier → Y) (g : (unitSquare → W.carrier) → Arrow (WeightModuleB r)) :
    Prop :=
  ∀ c, ∀ w ∈ T.figure.2, G.coupon c '' Icc (0 : ℝ × ℝ) 1 = J '' range w.1 →
    ∃ (s t : List (Canon.TangleEnd (WeightModuleB r)))
      (hX : (g w.1).left = tensorList (s.map (Canon.endObject id)))
      (hY : (g w.1).right = tensorList (t.map (Canon.endObject id))),
      Canon.turnedLabel (G.label c) = (CGP.Bridge.transfer r).boxLabel s t hX hY (g w.1).hom

omit [NeZero r] in
/-- Coupons that cover the same points are one coupon. -/
theorem coupon_injective {c c' : Fin G.numCoupons}
    (h : G.coupon c '' Icc (0 : ℝ × ℝ) 1 = G.coupon c' '' Icc (0 : ℝ × ℝ) 1) : c = c' := by
  obtain ⟨q, hq, e⟩ : G.coupon c 0 ∈ G.coupon c' '' Icc (0 : ℝ × ℝ) 1 :=
    h ▸ mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)
  exact (congrArg Prod.fst (G.injOn_coupon (x₁ := (c', q)) (x₂ := (c, 0)) hq
    (left_mem_Icc.2 zero_le_one) e)).symm

/-- Every label of the other part of the library is that of a morphism of weight modules. -/
theorem exists_boxLabel_eq (L : Canon.CouponLabel (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r))) :
    ∃ (s t : List (Canon.TangleEnd (WeightModuleB r)))
      (f : tensorList (s.map (Canon.endObject id)) ⟶ tensorList (t.map (Canon.endObject id))),
      L = (CGP.Bridge.transfer r).boxLabel s t rfl rfl f := by
  have hobj : Bijective (CGP.Bridge.toOtherModule r).obj := (CGP.Bridge.moduleEquiv r).bijective
  obtain ⟨a, b, f⟩ := L
  obtain ⟨s, rfl⟩ := (CGP.Bridge.RibbonTransfer.bijective_map_ends hobj).2 a
  obtain ⟨t, rfl⟩ := (CGP.Bridge.RibbonTransfer.bijective_map_ends hobj).2 b
  obtain ⟨f, rfl⟩ := (CGP.Bridge.transfer r).translateCoupon_surjective f
  refine ⟨s, t, (endsTensorIso s).hom ≫ f ≫ (endsTensorIso t).inv, ?_⟩
  simp [CGP.Bridge.RibbonTransfer.boxLabel]

/-- There are new colours that are those of the turned graph. -/
theorem exists_hasTurnedColours (T : CobordismGraph (S := S) (S' := S') W)
    (G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) Y)
    (J : W.carrier → Y) : ∃ g, HasTurnedColours T G J g := by
  have key : ∀ v : unitSquare → W.carrier, ∃ a : Arrow (WeightModuleB r),
      ∀ c, G.coupon c '' Icc (0 : ℝ × ℝ) 1 = J '' range v →
        ∃ (s t : List (Canon.TangleEnd (WeightModuleB r)))
          (hX : a.left = tensorList (s.map (Canon.endObject id)))
          (hY : a.right = tensorList (t.map (Canon.endObject id))),
          Canon.turnedLabel (G.label c) = (CGP.Bridge.transfer r).boxLabel s t hX hY a.hom := by
    intro v
    by_cases hv : ∃ c, G.coupon c '' Icc (0 : ℝ × ℝ) 1 = J '' range v
    swap
    · exact ⟨Arrow.mk (𝟙 (MonoidalCategory.tensorUnit _)), fun c hc => absurd ⟨c, hc⟩ hv⟩
    obtain ⟨c, hc⟩ := hv
    obtain ⟨s, t, f, hf⟩ := exists_boxLabel_eq (Canon.turnedLabel (G.label c))
    refine ⟨Arrow.mk f, fun c' hc' => ⟨s, t, rfl, rfl, ?_⟩⟩
    rw [coupon_injective (hc'.trans hc.symm)]
    exact hf
  choose g hg using key
  exact ⟨g, fun c w _ hc => hg w.1 c hc⟩

variable {R R' : DecoratedSurface r} {W' : BordismB R.surface R'.surface}
  {T' : CobordismGraph (S := R) (S' := R') W'}
  {Y' : Type} [TopologicalSpace Y']
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) Y']
  [IsManifold (Canon.collarModel 2) ∞ Y']
  {G' : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) Y'}
  {J : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ Y}
  {J' : W'.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ Y'}
  {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier}
  {g : (unitSquare → W.carrier) → Arrow (WeightModuleB r)}

omit [NeZero r] in
/-- The square of a figure on which a coupon lies. -/
theorem image_coupon_eq {c : Fin G.numCoupons} {v : unitSquare → W.carrier} {ρ : ℝ × ℝ → ℝ × ℝ}
    (hρ : IsLevelChange ρ)
    (h : ∀ q ∈ Icc (0 : ℝ × ℝ) 1, ∀ hq : ρ q ∈ unitSquare, G.coupon c q = J (v ⟨ρ q, hq⟩)) :
    G.coupon c '' Icc (0 : ℝ × ℝ) 1 = J '' range v := by
  have hsq : unitSquare = Icc (0 : ℝ × ℝ) 1 := (Icc_prod_eq (0 : ℝ × ℝ) 1).symm
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, (h q hq (hsq.superset (hρ.bijOn.mapsTo hq))).symm⟩
  · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    obtain ⟨q, hq, e⟩ := hρ.bijOn.surjOn (hsq.subset p.2)
    exact ⟨q, hq, (h q hq (hsq.superset (hρ.bijOn.mapsTo hq))).trans
      (congrArg (fun p' => J (v p')) (Subtype.ext e))⟩

/-- A turned coupon is, up to a change of parameter that keeps the bases, a coupon of every graph
that follows the reversed figure, and has its label. -/
theorem exists_coupon (h : T.IsFollowedBy G J) (h' : T'.IsFollowedBy G' J')
    (hs : ((turnedFigure T.figure g).map ψ).IsSame T'.figure)
    {φ : Y → Y'} (hφ : ∀ x, φ (J x) = J' (ψ x)) (hg : HasTurnedColours T G J g)
    (c : Fin G.numCoupons) :
    ∃ c' : Fin G'.numCoupons,
      (∃ σ, IsBaseChange σ ∧ ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
        φ (G.coupon c (Canon.rectTurn q)) = G'.coupon c' (σ q)) ∧
      ((G'.label c').bottom = (Canon.turnedLabel (G.label c)).bottom →
        (G'.label c').top = (Canon.turnedLabel (G.label c)).top →
          G'.label c' = Canon.turnedLabel (G.label c)) := by
  have hsq : unitSquare = Icc (0 : ℝ × ℝ) 1 := (Icc_prod_eq (0 : ℝ × ℝ) 1).symm
  obtain ⟨w, hwT, ⟨ρ, hρ, hq⟩, -⟩ := h.coupon c
  obtain ⟨w', hw', harr, hcp⟩ := hs.2.1 _ ⟨_, ⟨w, hwT, rfl⟩, rfl⟩
  obtain ⟨c', hc'⟩ := h'.coupon_surj w' hw'
  obtain ⟨w'', hw'', ⟨ρ', hρ', hq'⟩, s', t', hX', hY', hl'⟩ := h'.coupon c'
  obtain rfl : w'' = w' := by
    obtain ⟨q, hqI, e⟩ := hc'.superset (mem_image_of_mem J'
      (mem_range_self (⟨0, hsq.superset (left_mem_Icc.2 zero_le_one)⟩ : unitSquare)))
    rw [hq' q hqI (hsq.superset (hρ'.bijOn.mapsTo hqI))] at e
    exact T'.figure_snd_eq hw'' hw' (J'.injective e)
  refine ⟨c', ?_, fun hb ht => ?_⟩
  · obtain ⟨hn, d, rfl⟩ := T.exists_of_mem_figure_snd hwT
    obtain ⟨hn', d', rfl⟩ := T'.exists_of_mem_figure_snd hw'
    obtain ⟨σ, hσ, hσe⟩ := exists_isBaseChange_turned ψ hn hn' d d' hcp
    obtain ⟨τ, hτ, hτe⟩ := isLevelChange_id.exists_comp_inverse hρ'
    have hρt := isLevelChange_turn hρ
    refine ⟨τ ∘ σ ∘ Canon.rectTurn ∘ ρ ∘ Canon.rectTurn,
      hτ.isBaseChange.comp (hσ.comp hρt.isBaseChange), fun q hqI => ?_⟩
    have h1 := hρt.bijOn.mapsTo hqI
    have h2 := hσ.bijOn.mapsTo h1
    have h3 := Canon.mapsTo_rectTurn hqI
    refine (congrArg φ (hq _ h3 (hsq.superset (hρ.bijOn.mapsTo h3)))).trans ((hφ _).trans ?_)
    refine Eq.trans (congrArg J' ?_) (hq' _ (hτ.bijOn.mapsTo h2)
      (hsq.superset (hρ'.bijOn.mapsTo (hτ.bijOn.mapsTo h2)))).symm
    have h4 := hσe _ (hsq.superset h1)
    simp only [Function.comp_apply, Canon.rectTurn_rectTurn] at h4
    refine h4.trans ?_
    show _ = T'.chart hn' (T'.diagram.plaque d' (ρ' (τ _)))
    rw [hτe _ h2]
    rfl
  · obtain ⟨s, t, hX, hY, hl⟩ := hg c w hwT (image_coupon_eq hρ hq)
    rw [hl', hl] at hb ht ⊢
    have hobj : Function.Injective (Prod.map (CGP.Bridge.toOtherModule r).obj (id : Bool → Bool)) :=
      Function.Injective.prodMap (CGP.Bridge.moduleEquiv r).injective injective_id
    exact (CGP.Bridge.transfer r).boxLabel_eq (List.map_injective_iff.2 hobj hb)
      (List.map_injective_iff.2 hobj ht) harr

/-- **The turned coupons are the coupons of every graph that follows the reversed figure.** -/
theorem exists_couponEquiv (h : T.IsFollowedBy G J) (h' : T'.IsFollowedBy G' J')
    (hs : ((turnedFigure T.figure g).map ψ).IsSame T'.figure)
    {φ : Y → Y'} (hi : Injective φ) (hφ : ∀ x, φ (J x) = J' (ψ x))
    (hg : HasTurnedColours T G J g) :
    ∃ (e : Fin G.numCoupons ≃ Fin G'.numCoupons) (σ : Fin G.numCoupons → ℝ × ℝ → ℝ × ℝ),
      (∀ c, IsBaseChange (σ c)) ∧
      (∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, φ (G.coupon c (Canon.rectTurn q)) = G'.coupon (e c) (σ c q)) ∧
      ∀ c, (G'.label (e c)).bottom = (Canon.turnedLabel (G.label c)).bottom →
        (G'.label (e c)).top = (Canon.turnedLabel (G.label c)).top →
          G'.label (e c) = Canon.turnedLabel (G.label c) := by
  have hsq : unitSquare = Icc (0 : ℝ × ℝ) 1 := (Icc_prod_eq (0 : ℝ × ℝ) 1).symm
  choose f hσ hlab using exists_coupon h h' hs hφ hg
  choose σ hσ hσe using hσ
  have himg : ∀ c, φ '' (G.coupon c '' Icc (0 : ℝ × ℝ) 1) =
      G'.coupon (f c) '' Icc (0 : ℝ × ℝ) 1 := fun c => by
    rw [← Canon.image_rectTurn (G.coupon c), image_image]
    refine (image_congr (hσe c)).trans ?_
    rw [← image_image (G'.coupon (f c)), (hσ c).bijOn.image_eq]
  refine ⟨Equiv.ofBijective f ⟨fun c c₂ e => coupon_injective (hi.image_injective ?_),
    fun c' => ?_⟩, σ, hσ, hσe, hlab⟩
  · exact (himg c).trans ((congrArg (fun k => G'.coupon k '' Icc (0 : ℝ × ℝ) 1) e).trans
      (himg c₂).symm)
  · obtain ⟨w', hw', ⟨ρ', hρ', hq'⟩, -⟩ := h'.coupon c'
    obtain ⟨_, ⟨_, ⟨w, hw₀, rfl⟩, rfl⟩, -, ⟨ρ, hρe, -⟩⟩ := hs.2.2 w' hw'
    obtain ⟨c, hc₀⟩ := h.coupon_surj w hw₀
    refine ⟨c, ?_⟩
    have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hm : G'.coupon c' 0 ∈ φ '' (G.coupon c '' Icc (0 : ℝ × ℝ) 1) := by
      rw [hc₀, hq' 0 h0 (hsq.superset (hρ'.bijOn.mapsTo h0)), hρe]
      exact ⟨_, mem_image_of_mem J (mem_range_self _), hφ _⟩
    rw [himg] at hm
    obtain ⟨q, hqI, e⟩ := hm
    exact congrArg Prod.fst (G'.injOn_coupon (x₁ := (f c, q)) (x₂ := (c', 0)) hqI h0 e)

end Links5

end
