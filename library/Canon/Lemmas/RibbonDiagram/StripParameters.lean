import Canon.Lemmas.FurtherNotions.CouponTurn.SquarePaths
import Canon.Lemmas.FurtherNotions.CouponTurn.Turn
import Canon.Lemmas.RibbonDiagram.StripGraph

/-!
# The parameters of the coupons of a ribbon graph in the strip

A coupon of a coloured ribbon graph in the strip `ℝ² × [0, 1]` is recorded by a parametrisation of a
square embedded in the strip.  The isotopy class of the graph does not depend on it: two graphs with
the same ribbons and the same coupons, as surfaces with a bottom base and a top base, are isotopic.

## Main definitions

* `RibbonGraphB.StripGraph.turn`: a ribbon graph with new parameters on its coupons.

## Main results

* `RibbonGraphB.StripGraph.isIsotopic_of_forgetParameters_eq`: the isotopy class does not depend on
  the parameters of the coupons.
-/

open CategoryTheory MonoidalCategory Set Function FurtherNotions.CouponTurn
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace RibbonGraphB.StripGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} (E : StripGraph A B) {ρ ρ' : Fin E.graph.coupons → ℝ × ℝ → ℝ × ℝ}

/-- A ribbon graph in the strip with new parameters on its coupons. -/
def turn (H : ∀ c, IsSquareMap (ρ c)) : StripGraph A B where
  __ := E
  plaque c q := E.plaque c (ρ c q)
  plaque_contDiff c := (E.plaque_contDiff c).comp (H c).smooth
  plaque_immersion c q hq := by
    have hd := (H c).smooth.differentiable (by simp) q
    rw [fderiv_fun_comp q ((E.plaque_contDiff c).differentiable (by simp) _) hd]
    exact (E.plaque_immersion c _ ((H c).bijOn.mapsTo hq)).comp
      ((injective_fderiv_pair_iff hd.fst hd.snd).2 ((H c).jac_pos q hq).ne')
  plaque_injective c c' q q' hq hq' h := by
    obtain ⟨rfl, e⟩ := E.plaque_injective c c' _ _ ((H c).bijOn.mapsTo hq)
      ((H c').bijOn.mapsTo hq') h
    exact ⟨rfl, (H c).bijOn.injOn hq hq' e⟩
  strand_plaque r c s q hs hq h := by
    obtain ⟨e, top, hl, hse, hp⟩ := E.strand_plaque r c s _ hs ((H c).bijOn.mapsTo hq) h
    have h1 := (H c).snd_iff q hq
    exact ⟨e, top, hl, hse, by cases top; exacts [h1.1.1 hp, h1.2.1 hp]⟩
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := E.legs_attached c top
    exact (H c).exists_positions (fun b _ _ => (H c).isLegAt (E.plaque_contDiff c)
      (γ := E.strand b.1) (ν := E.framing b.1) (e := b.2)) h1 h2 h3
  plaque_height c q hq := E.plaque_height c _ ((H c).bijOn.mapsTo hq)

/-- The figure depends on the parameters of the coupons on the unit square only. -/
theorem figure_turn_eq (H : ∀ c, IsSquareMap (ρ c)) (H' : ∀ c, IsSquareMap (ρ' c))
    (h : ∀ c, EqOn (ρ c) (ρ' c) unitSquare) : (E.turn H).figure = (E.turn H').figure :=
  Prod.ext rfl (congrArg range (funext fun c =>
    Prod.ext (funext fun q => congrArg (E.plaque c) (h c q.2)) rfl))

/-- **A ribbon graph in the strip is isotopic to the same graph with new parameters on its
coupons.** -/
theorem isIsotopic_turn (H : ∀ c, IsSquareMap (ρ c)) : E.IsIsotopic (E.turn H) := by
  choose σ hσ hσ' h0 h1 using fun c => (H c).isJoined_id
  have l0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have l1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine .trans _ _ _ (.rel _ _ (.inl (E.figure_turn_eq (fun _ => isSquareMap_id)
    (fun c => hσ' c 0 l0) fun c => (h0 c).symm))) (.trans _ _ _ (.rel _ _ (.inr ?_))
      (.rel _ _ (.inl (E.figure_turn_eq (fun c => hσ' c 1 l1) H h1))))
  exact ⟨fun r p => E.strand r p.2, fun r p => E.framing r p.2, fun c p => E.plaque c (σ c p),
    fun r => ((E.strand_contDiff r).comp contDiff_snd).contDiffOn,
    fun r => ((E.framing_contDiff r).comp contDiff_snd).contDiffOn,
    fun c => ((E.plaque_contDiff c).comp (hσ c)).contDiffOn,
    fun t ht => ⟨E.turn fun c => hσ' c t ht, rfl⟩, rfl, rfl⟩

variable {E} {E' : StripGraph A B}

/-- **The isotopy class of a ribbon graph in the strip does not depend on the parameters of its
coupons**: two graphs with the same ribbons and the same coupons, as surfaces with a bottom base and
a top base, are isotopic. -/
theorem isIsotopic_of_forgetParameters_eq
    (h : forgetParameters E.figure = forgetParameters E'.figure) : E.IsIsotopic E' := by
  obtain ⟨h1, h2, h3⟩ := forgetParameters_eq_iff.1 h
  have h4 : ∀ c, ∃ c', Arrow.mk (E.colouring.coupon c) = Arrow.mk (E'.colouring.coupon c') ∧
      IsSameCoupon (unitSquare.domRestrict (E.plaque c))
        (unitSquare.domRestrict (E'.plaque c')) := fun c => by
    obtain ⟨σ, hσ, c', hc'⟩ := h2 _ ⟨c, rfl⟩
    exact ⟨c', (congrArg Prod.snd hc').symm,
      isSameCoupon_iff.2 ⟨σ, hσ, (congrArg Prod.fst hc').symm⟩⟩
  have hd : ∀ (S : StripGraph A B) c, ∀ q ∈ unitSquare,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (S.plaque c) q) := fun S c q hq => by
    rw [mfderiv_eq_fderiv]
    exact S.plaque_immersion c q hq
  choose f hf hfs using h4
  choose ρ hρ hρE using fun c => exists_isSquareMap (E.plaque_contDiff c).contMDiff (hd E c)
    (E'.plaque_contDiff (f c)).contMDiff (hd E' (f c)) (hfs c)
  have hfig : ∀ c, unitSquare.domRestrict ((E.turn hρ).plaque c) =
      unitSquare.domRestrict (E'.plaque (f c)) := fun c => funext fun q => (hρE c q q.2).symm
  refine .trans _ _ _ (E.isIsotopic_turn hρ) (.rel _ _ (.inl (Prod.ext h1 (Subset.antisymm ?_ ?_))))
  · rintro _ ⟨c, rfl⟩
    exact ⟨f c, Prod.ext (hfig c).symm (hf c).symm⟩
  · rintro _ ⟨c', rfl⟩
    obtain ⟨σ, -, c, hc⟩ := h3 _ ⟨c', rfl⟩
    have h5 : f c = c' := by
      have h00 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [unitSquare]
      obtain ⟨q, hq, hq'⟩ := (hρ c).bijOn.surjOn h00
      refine (E'.plaque_injective (f c) c' q (σ ⟨_, h00⟩) hq (Subtype.prop _) ?_).1
      rw [hρE c q hq, hq']
      exact congrFun (congrArg Prod.fst hc) ⟨_, h00⟩
    exact ⟨c, Prod.ext (h5 ▸ hfig c) (h5 ▸ hf c)⟩

end RibbonGraphB.StripGraph

end
