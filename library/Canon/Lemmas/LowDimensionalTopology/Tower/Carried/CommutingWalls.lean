/-
The translations that keep a class of the lift of a torus commute.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.LiftedSheets

/-!
# Commuting translations of a class

A translation that keeps a class of lifted flags of flat coordinates is the value of a loop of the
surface, conjugated to the place of the flag.  When the surface is a torus its loops commute, so
the translations of one class do.

## Main results

* `LowDimensionalTopology.Tower.exists_loop_of_wallSetoid_translate`: a loop for a translation of a class.
* `LowDimensionalTopology.Tower.commute_of_wallSetoid_translate`: the translations of one class commute.
-/

open Set Equiv NormalSurface TetrahedralGluing FlagSurface NormalSurfaces NormalSurfaces.Haken

namespace LowDimensionalTopology.Tower

/-- The group of a space homeomorphic to the torus is commutative. -/
theorem commute_of_homeomorph_torus {X : Type*} [TopologicalSpace X] (e : X ≃ₜ Circle × Circle)
    (x : X) (a b : FundamentalGroup X x) : Commute a b := by
  let f := (MulEquiv.prodCongr (Circle.fundamentalGroupEquiv (e x).1)
    (Circle.fundamentalGroupEquiv (e x).2)).toMonoidHom.comp
      ((FundamentalGroup.prodMulEquiv (e x).1 (e x).2).toMonoidHom.comp
        (FundamentalGroup.map (e : C(X, Circle × Circle)) x))
  have hf : Function.Injective f := fun a b h =>
    (FundamentalGroup.map_homeomorph_bijective e x).1
      ((FundamentalGroup.prodMulEquiv (e x).1 (e x).2).injective
        ((MulEquiv.prodCongr (Circle.fundamentalGroupEquiv (e x).1)
          (Circle.fundamentalGroupEquiv (e x).2)).injective h))
  exact hf (by rw [map_mul, map_mul, mul_comm])

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {V : Set g.space} {T : PathTransport V G}
  {place : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → G}

/-- **A translation that keeps a class is the value of a loop of the surface**, conjugated to
the place of the flag. -/
theorem exists_loop_of_wallSetoid_translate (hx : IsFlatCoordinates g x)
    (hV : flatSurface x g ⊆ V) (hT : FollowsInTetrahedra V T place)
    (hκ' : DiffersByTranslations V place κ) (hκ : ∀ f, κ f * κ (g.partner f) = 1)
    {ψ : CellFlag (liftCoordinates G x)} {c : G}
    (hc : Carried.wallSetoid hx.matching hκ ψ (translate c ψ)) :
    ∃ γ : Path (⟨_, liftedEnd_mem hx hV ψ⟩ : flatSurface x g) ⟨_, liftedEnd_mem hx hV ψ⟩,
      liftedValue place ψ * T.toFun (γ.map (continuous_inclusion hV)) =
        c * liftedValue place ψ := by
  obtain ⟨φ, k, rfl⟩ := exists_liftFlag ψ
  obtain ⟨ρ, hρ, hρe⟩ := liftedIn_surface_of_wallSetoid hx hV hT hκ' hκ hc
  refine ⟨{ toFun := fun r => ⟨ρ r, hρ r⟩
            continuous_toFun := (continuous_subtype_val.comp ρ.continuous).subtype_mk _
            source' := Subtype.ext (congrArg Subtype.val ρ.source :)
            target' := Subtype.ext (congrArg Subtype.val ρ.target :) }, ?_⟩
  refine hρe.trans ?_
  show c * k * _ = c * (k * _)
  rw [mul_assoc]
  rfl

/-- **The translations that keep a class of the lift of a flat torus commute.** -/
theorem commute_of_wallSetoid_translate (hx : IsFlatCoordinates g x) (hV : flatSurface x g ⊆ V)
    (hT : FollowsInTetrahedra V T place) (hκ' : DiffersByTranslations V place κ)
    (hκ : ∀ f, κ f * κ (g.partner f) = 1)
    (htorus : Nonempty (flatSurface x g ≃ₜ Circle × Circle))
    (ψ : CellFlag (liftCoordinates G x)) (a b : G)
    (ha : Carried.wallSetoid hx.matching hκ ψ (translate a ψ))
    (hb : Carried.wallSetoid hx.matching hκ ψ (translate b ψ)) : Commute a b := by
  obtain ⟨e⟩ := htorus
  let i : C(flatSurface x g, V) := ⟨Set.inclusion hV, continuous_inclusion hV⟩
  obtain ⟨γ, hγ⟩ := exists_loop_of_wallSetoid_translate hx hV hT hκ' hκ ha
  obtain ⟨δ, hδ⟩ := exists_loop_of_wallSetoid_translate hx hV hT hκ' hκ hb
  set v := liftedValue place ψ
  have hh : (γ.trans δ).Homotopic (δ.trans γ) := by
    have h := commute_of_homeomorph_torus e _
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    exact Path.Homotopic.Quotient.exact h
  have h := T.map_homotopic (hh.map i)
  change T.toFun ((γ.trans δ).map (continuous_inclusion hV)) = _ at h
  rw [Path.map_trans, Path.map_trans, T.map_trans, T.map_trans, eq_inv_mul_iff_mul_eq.2 hγ,
    eq_inv_mul_iff_mul_eq.2 hδ] at h
  refine mul_left_cancel (a := v⁻¹) (mul_right_cancel (b := v) ?_)
  simpa [mul_assoc] using h

end LowDimensionalTopology.Tower
