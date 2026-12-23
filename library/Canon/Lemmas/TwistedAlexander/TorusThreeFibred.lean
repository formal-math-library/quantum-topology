/-
The degree formula of Friedl and Vidussi on the 3-torus.
-/
import Canon.Lemmas.TwistedAlexander.FibredSpine
import Canon.Lemmas.TwistedAlexander.TorusThreeSpace
import Canon.Lemmas.TwistedAlexander.CircleProduct
import Canon.Lemmas.TwistedAlexander.IndexCount
import Canon.Lemmas.TwistedAlexander.InvertClass
import Canon.Lemmas.LaurentPolynomial.BreadthMul
import Canon.Lemmas.CircleFibration.CompactTotalSpace
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.TwistedAlexander.IndexFactor
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace
import Canon.Lemmas.Manifold3.BettiThree
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.ChiMinus
import Canon.Lemmas.Topology.CircleClass

/-!
# Fibred classes of the 3-torus

The 3-torus `S¹ × S¹ × S¹` is a closed, connected, oriented 3-manifold, and it is homeomorphic
neither to `S¹ × S²` nor to `S¹ × D²`, whose fundamental groups are cyclic.  So the theorem that
surface bundles over the circle have monic twisted Alexander polynomials of the expected degree
(`TwistedAlexanderB.isMonic_and_breadth_of_surface_bundle`) applies to it; here it is stated on
the product `Circle × Circle × Circle` itself.

* `TwistedAlexanderB.not_nonempty_homeomorph_torusThree_circle_prod`: the 3-torus is not
  homeomorphic to a product of the circle and a simply connected space.
* `TwistedAlexanderB.isMonic_and_breadth_torusThree_of_surface_bundle`: the degree formula for
  every class of the 3-torus that is induced by a locally trivial map to the circle whose fibre
  is a compact orientable surface.
* `TwistedAlexanderB.toNat_bettiNumber_three_torusThree`: `b₃ = 1`.
* `TwistedAlexanderB.thurstonNormOfHom_torusThreeClass_one`: the winding number of the first
  coordinate has Thurston norm `0`.
* `TwistedAlexanderB.breadth_eq_of_isTwistedAlexanderPolynomial_torusThree`: for that class and
  a surjection `α` onto a finite group, every twisted Alexander polynomial of degree one has
  breadth `2 div φ_α`.
* `TwistedAlexanderB.exists_surjective_zmod_two_torusThree`: the reduction modulo `2` of the
  first winding number, a surjection `α` onto a group of order two with `div φ_α = 2`.
* `TwistedAlexanderB.divisibility_restrict_ker_pos`: the restriction of a non-trivial class
  to the kernel of a surjection onto a finite group has positive divisibility.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Bundle

namespace TwistedAlexanderB

/-- The 3-torus is not homeomorphic to the product of the circle and a simply connected space:
the fundamental group of such a product is cyclic, and `ℤ³` is not. -/
theorem not_nonempty_homeomorph_torusThree_circle_prod (F : Type) [TopologicalSpace F]
    [SimplyConnectedSpace F] : ¬ Nonempty (Circle × Circle × Circle ≃ₜ Circle × F) := by
  rintro ⟨h⟩
  obtain ⟨z, hz⟩ := AlgebraicTopology.exists_forall_mem_zpowers_fundamentalGroup_circle_prod F
    (h (1, 1, 1))
  have hbij := FundamentalGroup.map_homeomorph_bijective h ((1, 1, 1) : Circle × Circle × Circle)
  obtain ⟨y, rfl⟩ := hbij.2 z
  -- every element of `ℤ³` is a power of the image `(a, b, c)` of `y`
  let E := FundamentalGroup.torusThreeEquiv 1 1 1
  have hgen : ∀ w : Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ,
      ∃ k : ℤ, w = E y ^ k := by
    intro w
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
      (hz (FundamentalGroup.map (h : C(Circle × Circle × Circle, Circle × F)) (1, 1, 1)
        (E.symm w)))
    refine ⟨k, ?_⟩
    rw [← map_zpow] at hk
    have h2 := hbij.1 hk
    rw [← map_zpow, h2, MulEquiv.apply_symm_apply]
  obtain ⟨k, hk⟩ := hgen (Multiplicative.ofAdd 1, 1, 1)
  obtain ⟨l, hl⟩ := hgen (1, Multiplicative.ofAdd 1, 1)
  have hk1 := congrArg (fun w => Multiplicative.toAdd w.1) hk
  have hk2 := congrArg (fun w => Multiplicative.toAdd w.2.1) hk
  have hl2 := congrArg (fun w => Multiplicative.toAdd w.2.1) hl
  simp only [Prod.pow_fst, Prod.pow_snd, toAdd_ofAdd, toAdd_one, toAdd_zpow, smul_eq_mul]
    at hk1 hk2 hl2
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk1
  rcases mul_eq_zero.1 hk2.symm with h0 | h0
  · exact hk0 h0
  · rw [h0, mul_zero] at hl2
    exact one_ne_zero hl2

/-- The 3-torus is locally path connected: it is a manifold. -/
theorem locallyPathConnectedSpace_torusThree :
    LocallyPathConnectedSpace (Circle × Circle × Circle) := by
  obtain ⟨e, he⟩ : ∃ e : Fin 1 ⊕ Fin 2 ≃ Fin 3, e (Sum.inr 0) = 0 :=
    ⟨(Equiv.sumComm (Fin 1) (Fin 2)).trans finSumFinEquiv, rfl⟩
  exact ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
    (Manifold.EuclideanProdOverHalfSpace e he (Circle × Manifold.TorusOverHalfSpace))

/-- **Fibred classes of the 3-torus.**  Let `φ` be a non-trivial class of the 3-torus
`S¹ × S¹ × S¹` that is induced by a locally trivial map `f` to the circle whose fibre over
`f x₀` is a compact orientable surface.  Then for every surjection `α` of the fundamental group
onto a finite group `G` the twisted Alexander polynomial of `(φ, α)` has a representative that
is monic of breadth `|G| ‖φ‖_T + (1 + b₃) div φ_α`: the 3-torus, charted over the half-space of
dimension three, is a closed, connected, oriented 3-manifold other than `S¹ × S²` and
`S¹ × D²`. -/
theorem isMonic_and_breadth_torusThree_of_surface_bundle
    (x₀ : Circle × Circle × Circle)
    (φ : FundamentalGroup (Circle × Circle × Circle) x₀ →* Multiplicative ℤ) (hφ : φ ≠ 1)
    (f : C(Circle × Circle × Circle, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet)
    (hfφ : ∀ γ : FundamentalGroup (Circle × Circle × Circle) x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ)
    (hsurf : ∃ c, Surface.HasChiMinus ↥(f ⁻¹' {f x₀}) c)
    (G : Type) [Group G] [Finite G] (α : FundamentalGroup (Circle × Circle × Circle) x₀ →* G)
    (hα : Function.Surjective α) :
    ∃ Δ : ℤ[T;T⁻¹],
      IsModuleOrder φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧ Δ.IsMonic ∧
      WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
        ((Nat.card G * Manifold3.thurstonNormOfHom φ +
          ((1 + (AlgebraicTopology.bettiNumber 3 (Circle × Circle × Circle)).toNat) *
            (φ.comp α.ker.subtype).divisibility : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨e, he⟩ : ∃ e : Fin 1 ⊕ Fin 2 ≃ Fin 3, e (Sum.inr 0) = 0 :=
    ⟨(Equiv.sumComm (Fin 1) (Fin 2)).trans finSumFinEquiv, rfl⟩
  have hS2 : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hD2 : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  exact isMonic_and_breadth_of_surface_bundle
    (N := Manifold.EuclideanProdOverHalfSpace e he (Circle × Manifold.TorusOverHalfSpace))
    (Manifold.EuclideanProdOverHalfSpace.orientation e he
      (Surface.circleOrientation.prod Manifold.TorusOverHalfSpace.orientation))
    (k := 0) ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      (Set.iUnion_of_empty _).trans ModelWithCorners.Boundaryless.boundary_eq_empty.symm⟩⟩
    (not_nonempty_homeomorph_torusThree_circle_prod _)
    (not_nonempty_homeomorph_torusThree_circle_prod _) x₀ φ hφ f hf hfφ hsurf G α hα

/-- The third Betti number of the 3-torus is `1`: it is a closed, connected, oriented
3-manifold. -/
theorem toNat_bettiNumber_three_torusThree :
    (AlgebraicTopology.bettiNumber 3 (Circle × Circle × Circle)).toNat = 1 := by
  obtain ⟨e, he⟩ : ∃ e : Fin 1 ⊕ Fin 2 ≃ Fin 3, e (Sum.inr 0) = 0 :=
    ⟨(Equiv.sumComm (Fin 1) (Fin 2)).trans finSumFinEquiv, rfl⟩
  exact Manifold3.toNat_bettiNumber_three_of_boundary_eq_empty
    (N := Manifold.EuclideanProdOverHalfSpace e he (Circle × Manifold.TorusOverHalfSpace))
    (Manifold.EuclideanProdOverHalfSpace.orientation e he
      (Surface.circleOrientation.prod Manifold.TorusOverHalfSpace.orientation))
    ModelWithCorners.Boundaryless.boundary_eq_empty

/-- The projection of the 3-torus to its first circle is locally trivial. -/
theorem exists_trivialization_fst_torusThree (b : Circle) :
    ∃ e : Trivialization ((ContinuousMap.fst : C(Circle × Circle × Circle, Circle)) ⁻¹' {b})
      (ContinuousMap.fst : C(Circle × Circle × Circle, Circle)), b ∈ e.baseSet :=
  Trivialization.exists_fst b

/-- The projection of the 3-torus to its first circle induces the class `torusThreeClass 1`:
the winding number of the first coordinate. -/
theorem windingNumber_map_fst_torusThree
    (γ : FundamentalGroup (Circle × Circle × Circle) (1, 1, 1)) :
    Circle.windingNumber 1 (FundamentalGroup.map ContinuousMap.fst (1, 1, 1) γ) =
      torusThreeClass 1 γ := by
  rw [torusThreeClass_apply, zpow_one]
  exact Circle.ofAdd_round_monodromy_exp _ _

/-- The fibre over `1` of the projection of the 3-torus to its first circle is a torus, a
compact orientable surface of complexity `0`. -/
theorem hasChiMinus_fibre_fst_torusThree :
    Surface.HasChiMinus
      ↥((ContinuousMap.fst : C(Circle × Circle × Circle, Circle)) ⁻¹' {(1 : Circle)}) 0 := by
  let h : Circle × Circle ≃ₜ
      ↥((ContinuousMap.fst : C(Circle × Circle × Circle, Circle)) ⁻¹' {(1 : Circle)}) :=
    { toFun := fun y => ⟨(1, y), rfl⟩
      invFun := fun q => q.1.2
      left_inv := fun _ => rfl
      right_inv := fun q => Subtype.ext (Prod.ext q.2.symm rfl)
      continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
      continuous_invFun := continuous_snd.comp continuous_subtype_val }
  exact Surface.HasChiMinus.of_homeomorph (Surface.IsOfType.hasChiMinus Surface.isOfType_torus) h

/-- The class `torusThreeClass 1` of the 3-torus, the winding number of the first coordinate,
takes every integer value. -/
theorem torusThreeClass_one_surjective : Function.Surjective (torusThreeClass 1) := by
  intro k
  refine ⟨(FundamentalGroup.torusThreeEquiv 1 1 1).symm (k, 1, 1), ?_⟩
  simp [torusThreeClass]

/-- The winding number of the first coordinate is a non-trivial class of the 3-torus. -/
theorem torusThreeClass_one_ne_one : torusThreeClass 1 ≠ 1 := by
  intro h
  obtain ⟨g, hg⟩ := torusThreeClass_one_surjective (Multiplicative.ofAdd 1)
  rw [h] at hg
  exact one_ne_zero (congrArg Multiplicative.toAdd hg).symm

/-- The class of the projection of the 3-torus to its first circle, written with the winding
number of the circle, is `torusThreeClass 1`. -/
theorem windingNumber_comp_map_fst_torusThree :
    (Circle.windingNumber 1).comp
        (FundamentalGroup.map ContinuousMap.fst ((1, 1, 1) : Circle × Circle × Circle)) =
      torusThreeClass 1 :=
  MonoidHom.ext windingNumber_map_fst_torusThree

/-- For a surjection `α` of a group onto a finite group and a non-trivial homomorphism `φ` to
the integers, the restriction of `φ` to the kernel of `α` has positive divisibility. -/
theorem divisibility_restrict_ker_pos {Γ : Type} [Group Γ] (φ : Γ →* Multiplicative ℤ)
    (hφ : φ ≠ 1) {G : Type} [Group G] [Finite G] (α : Γ →* G) (hα : Function.Surjective α) :
    0 < (φ.comp α.ker.subtype).divisibility := by
  have h := card_map_ker_mul_divisibility φ hφ α hα
  have hG : 0 < Nat.card G := Nat.card_pos
  have hd : 0 < φ.divisibility := by
    unfold MonoidHom.divisibility
    rw [if_neg hφ]
    exact sSup_rootSet_pos hφ
  exact Nat.pos_of_mul_pos_left (h ▸ Nat.mul_pos hG hd)

/-- The winding number of the first coordinate is a primitive class of the 3-torus: its
divisibility is `1`. -/
theorem divisibility_torusThreeClass_one : (torusThreeClass 1).divisibility = 1 := by
  unfold MonoidHom.divisibility
  rw [if_neg torusThreeClass_one_ne_one]
  refine (sSup_rootSet_eq_iff torusThreeClass_one_ne_one 1).2
    ⟨fun x => by simp, fun m hm => ?_⟩
  obtain ⟨g, hg⟩ := torusThreeClass_one_surjective (Multiplicative.ofAdd 1)
  have h := hm g
  rw [intVal, hg] at h
  exact Int.natCast_dvd_natCast.1 (by simpa using h)

/-- The winding number of the first coordinate of the 3-torus has Thurston norm `0`: it is dual
to a torus. -/
theorem thurstonNormOfHom_torusThreeClass_one :
    Manifold3.thurstonNormOfHom (torusThreeClass 1) = 0 := by
  refine le_antisymm ?_ zero_le
  have h := Topology.CircleBundle.thurstonNormOfHom_le_of_hasChiMinus_fibre
    (N := Circle × Circle × Circle) (x₀ := (1, 1, 1)) ContinuousMap.fst
    (φ := torusThreeClass 1) exists_trivialization_fst_torusThree
    windingNumber_map_fst_torusThree hasChiMinus_fibre_fst_torusThree
  exact_mod_cast h

/-- For the winding number `φ` of the first coordinate of the 3-torus and a surjection `α` of
the fundamental group onto a finite group, every twisted Alexander polynomial of degree one of
`(φ, α)` has breadth `2 div φ_α`: the Thurston norm of `φ` vanishes and `b₃ = 1`. -/
theorem breadth_eq_of_isTwistedAlexanderPolynomial_torusThree (G : Type) [Group G] [Finite G]
    (α : FundamentalGroup (Circle × Circle × Circle) (1, 1, 1) →* G)
    (hα : Function.Surjective α) (Δ : ℤ[T;T⁻¹])
    (hΔ : IsTwistedAlexanderPolynomial (torusThreeClass 1)
      ((Representation.leftRegular ℤ G).comp α) 1 Δ) :
    Δ.breadth =
      ((2 * ((torusThreeClass 1).comp α.ker.subtype).divisibility : ℕ) : WithBot ℕ) := by
  have := LaurentPolynomial.uniqueFactorizationMonoid ℤ
  obtain ⟨Δ₀, hΔ₀, -, hb⟩ := isMonic_and_breadth_torusThree_of_surface_bundle (1, 1, 1)
    (torusThreeClass 1) torusThreeClass_one_ne_one ContinuousMap.fst
    exists_trivialization_fst_torusThree windingNumber_map_fst_torusThree
    ⟨0, hasChiMinus_fibre_fst_torusThree⟩ G α hα
  rw [thurstonNormOfHom_torusThreeClass_one, toNat_bettiNumber_three_torusThree, mul_zero,
    zero_add] at hb
  change IsModuleOrder _ _ 1 Δ at hΔ
  rw [isModuleOrder_leftRegular_iff_isOrderB_regularRep] at hΔ hΔ₀
  rw [LaurentPolynomial.breadth_congr_of_associated (hΔ.associated hΔ₀)]
  refine WithBot.map_injective Nat.cast_injective (hb.trans ?_)
  rw [show (1 + 1 : ℕ) = 2 from rfl]
  rfl

/-- The reduction `α` modulo `2` of the first winding number `φ` of the 3-torus maps the
fundamental group onto a group of order two, and the restriction of `φ` to the kernel of `α`
has divisibility `2`. -/
theorem surjective_and_divisibility_of_reduction_torusThree
    (α : FundamentalGroup (Circle × Circle × Circle) (1, 1, 1) →* Multiplicative (ZMod 2))
    (hα : ∀ g, α g =
      Multiplicative.ofAdd ((Multiplicative.toAdd (torusThreeClass 1 g) : ℤ) : ZMod 2)) :
    Function.Surjective α ∧ ((torusThreeClass 1).comp α.ker.subtype).divisibility = 2 := by
  have hsurj : Function.Surjective α := by
    intro k
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective (Multiplicative.toAdd k)
    obtain ⟨g, hg⟩ := torusThreeClass_one_surjective (Multiplicative.ofAdd m)
    refine ⟨g, ?_⟩
    rw [hα, hg, toAdd_ofAdd, hm, ofAdd_toAdd]
  refine ⟨hsurj, ?_⟩
  have hbot : (torusThreeClass 1).ker.map α = ⊥ := by
    rw [eq_bot_iff, Subgroup.map_le_iff_le_comap]
    intro g hg
    rw [Subgroup.mem_comap, Subgroup.mem_bot, hα, MonoidHom.mem_ker.1 hg]
    simp
  have h := card_map_ker_mul_divisibility (torusThreeClass 1) torusThreeClass_one_ne_one α hsurj
  rw [hbot, Subgroup.card_bot, one_mul, divisibility_torusThreeClass_one, mul_one,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at h
  exact h

/-- There is a surjection `α` of the fundamental group of the 3-torus onto a group of order two
such that the restriction of the first winding number to the kernel of `α` has divisibility
`2`: the reduction of that winding number modulo `2`. -/
theorem exists_surjective_zmod_two_torusThree :
    ∃ α : FundamentalGroup (Circle × Circle × Circle) (1, 1, 1) →* Multiplicative (ZMod 2),
      Function.Surjective α ∧
        ((torusThreeClass 1).comp α.ker.subtype).divisibility = 2 :=
  ⟨(AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))).comp (torusThreeClass 1),
    surjective_and_divisibility_of_reduction_torusThree _ fun _ => rfl⟩

end TwistedAlexanderB
