/-
Fillings in which every rational class of degree two lifts relative to the boundary.
-/
import Canon.Bordism.Glue
import Canon.FloerAnalysis.RelativeClass
import Canon.Lemmas.AlgebraicTopology.RelativeCup
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.Oriented.SelfPairing
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.NegativeDefiniteFilling.Domain.Square
import Canon.Lemmas.RelativeCohomology.Forget
import Canon.Lemmas.RelativeCohomology.GluedSpace

/-!
# The intersection form without radical

If every rational class of degree two of a filling `Z` lifts relative to the boundary, the lift is
unique.  Indeed a relative class with zero image extends by zero to a class of the double of `Z`,
which is orthogonal to every class, hence zero by Poincaré duality; and the classes of the double
relative to one half inject into its classes, as the fold retracts the double onto that half.

## Main results

* `FloerAnalysis.isRelativeRestrictionBijective_of_surjective`.
-/

open scoped Manifold ContDiff NNReal
open Set Function Topology AlgebraicTopology

noncomputable section

namespace FloerAnalysis

/-- A cup product with a coboundary takes the value zero on a chain with boundary where the other
factor vanishes. -/
theorem linearCombination_cup_eq_zero {U : Type} [TopologicalSpace U] {S : Set U}
    {φ ψ : singularCochain U ℚ 2} {w : singularChain U (2 + 2)}
    (hw : singularChainBoundary U (2 + 2) w ∈ singularChainsIn U S (2 + 2 - 1))
    (h : φ ∈ relativeCocycles ℚ U ℚ S 2 ∧ ψ ∈ relativeCoboundaries ℚ U ℚ ∅ 2 ∨
      φ ∈ relativeCoboundaries ℚ U ℚ ∅ 2 ∧ ψ ∈ relativeCocycles ℚ U ℚ S 2) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ ψ) w = 0 := by
  obtain ⟨θ, hθ, e⟩ : ∃ θ ∈ relativeCochains ℚ U ℚ S (2 + 2 - 1),
      singularCoboundaryTo ℚ U ℚ (2 + 2) θ = cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ ψ := by
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · obtain ⟨θ, hθ, e⟩ := exists_coboundaryTo_eq_cochainCup_right (LinearMap.mul ℚ ℚ) h₁ h₂
      exact ⟨θ, hθ.1, e⟩
    · obtain ⟨θ, hθ, e⟩ := exists_coboundaryTo_eq_cochainCup_left (LinearMap.mul ℚ ℚ) h₁ h₂
      exact ⟨θ, hθ.2, e⟩
  rw [← e, linearCombination_singularCoboundaryTo]
  exact linearCombination_eq_zero_of_mem_relativeCochains hθ hw

/-- A relative cocycle with zero image is the coboundary of a cochain. -/
theorem mem_relativeCoboundaries_empty_of_forget_eq_zero {U : Type} [TopologicalSpace U]
    {S : Set U} {n : ℕ} (φ : relativeCocycles ℚ U ℚ S n)
    (h : relativeCohomology.forget ℚ U ℚ S n (Submodule.Quotient.mk φ) = 0) :
    φ.1 ∈ relativeCoboundaries ℚ U ℚ ∅ n := by
  have e := (relativeCohomology.forget_empty_bijective ℚ ℚ rfl n).1
    (((relativeCohomology.forget_map_id ℚ ℚ n (mapsTo_empty _ S) _).trans h).trans
      (map_zero _).symm)
  rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff] at e
  change singularCochainMap ℚ ℚ n (ContinuousMap.id U) φ.1 ∈ _ at e
  rwa [singularCochainMap_id, LinearMap.id_apply] at e

/-- A class is zero when its space retracts onto the subspace which it is relative to and its
image is zero. -/
theorem eq_zero_of_forget_eq_zero_of_retraction {D U : Type} [TopologicalSpace D]
    [TopologicalSpace U] {n : ℕ} (f : C(U, D)) (r : C(D, U)) (hr : ∀ u, r (f u) = u)
    (e : relativeCohomology ℚ D ℚ (range f) (n + 1))
    (he : relativeCohomology.forget ℚ D ℚ (range f) (n + 1) e = 0) : e = 0 := by
  have hid : MapsTo (ContinuousMap.id D) (∅ : Set D) (range f) := mapsTo_empty _ _
  obtain ⟨b, rfl⟩ := relativeCohomology.exists_connecting_eq_of_map_id_eq_zero ℚ ℚ n hid e
    ((relativeCohomology.forget_empty_bijective ℚ ℚ rfl _).1
      (by rw [relativeCohomology.forget_map_id, he, map_zero]))
  let s : C(U, ↥(range f)) := ⟨fun u => ⟨f u, mem_range_self u⟩, f.continuous.subtype_mk _⟩
  let S₀ : Set ↥(range f) := Subtype.val ⁻¹' (∅ : Set D)
  have hι : MapsTo ((ContinuousMap.id D).restrict (range f)) S₀ (∅ : Set D) := fun _ hy => hy
  suffices h : relativeCohomology.map ℚ ℚ n ((ContinuousMap.id D).restrict (range f)) hι
      (relativeCohomology.map ℚ ℚ n r (mapsTo_empty _ (∅ : Set U))
        (relativeCohomology.map ℚ ℚ n s (mapsTo_empty _ S₀) b)) = b by
    rw [← h]
    exact relativeCohomology.connecting_map_restrict ℚ ℚ n hι _
  have e₁ : s.comp (r.comp ((ContinuousMap.id D).restrict (range f))) =
      ContinuousMap.id ↥(range f) := by
    ext ⟨_, u, rfl⟩
    exact congrArg f (hr u)
  obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  show singularCochainMap ℚ ℚ n _ (singularCochainMap ℚ ℚ n r (singularCochainMap ℚ ℚ n s β.1)) = _
  rw [← LinearMap.comp_apply, ← singularCochainMap_comp, ← LinearMap.comp_apply,
    ← singularCochainMap_comp, e₁, singularCochainMap_id, LinearMap.id_apply]

variable {L : BordismB.ClosedOrientedManifold 3}

/-- **No radical.**  In a filling in which every rational class of degree two has a lift relative
to the boundary, the lift is unique. -/
theorem isRelativeRestrictionBijective_of_surjective
    (Z : BordismB (BordismB.ClosedOrientedManifold.empty 3) L)
    (hsurj : Surjective
      (relativeCohomology.forget ℚ Z.carrier ℚ ((𝓡∂ 4).boundary Z.carrier) 2)) :
    IsRelativeRestrictionBijective ℚ Z.carrier ℚ ((𝓡∂ 4).boundary Z.carrier) 2 := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, hsurj⟩
  let D := BordismB.glue Z Z.reverse
  have hG : BordismB.IsGluing Z Z.reverse D _ _ := BordismB.isGluing_glue Z Z.reverse
  let f₁ : C(Z.carrier, D.carrier) := ⟨_, hG.continuous_left⟩
  let f₂ : C(Z.carrier, D.carrier) := ⟨BordismB.glueInr Z Z.reverse, hG.continuous_right⟩
  have hb : (𝓡∂ 4).boundary Z.carrier = range Z.outEnd := by
    rw [boundary_eq_range_ends, range_eq_empty Z.inEnd, empty_union]
  let e₀ := (Manifold.halfLineHomeomorph.prodCongr (Homeomorph.refl L.carrier))
  have hm : MapsTo f₁ ((𝓡∂ 4).boundary Z.carrier) (range f₂) := by
    rw [hb]
    rintro _ ⟨y, rfl⟩
    exact ⟨_, (DFunLike.congr_fun hG.comp_outEnd_eq_comp_inEnd y).symm⟩
  have hexc : ∀ {S : Set Z.carrier}, S = range Z.outEnd → ∀ h : MapsTo f₁ S (range f₂),
      Surjective (relativeCohomology.map ℚ ℚ 2 f₁ h) := by
    rintro S rfl h
    exact (GluedSpace.bijective_relativeCohomology_inl (R := ℚ) (K := ℚ)
      (a := Z.outEnd) (b := Z.reverse.inEnd) Z.isClosedEmbedding_outCollar_zero
      Z.reverse.isClosedEmbedding_inCollar_zero
      (c₁ := ⟨_, Z.continuous_outCollar.comp e₀.continuous⟩)
      (c₂ := ⟨_, Z.reverse.continuous_inCollar.comp e₀.continuous⟩)
      (Z.isOpenEmbedding_outCollar.comp e₀.isOpenEmbedding)
      (Z.reverse.isOpenEmbedding_inCollar.comp e₀.isOpenEmbedding) (fun _ => rfl) (fun _ => rfl)
      2 h).2
  obtain ⟨e, rfl⟩ := hexc hb hm a
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ e
  rw [relativeCohomology.map_mk] at ha ⊢
  set φ₁ := relativeCocycleMap ℚ ℚ 2 f₁ hm φ
  have hφ₁ := mem_relativeCoboundaries_empty_of_forget_eq_zero φ₁ ha
  suffices h0 : relativeCohomology.forget ℚ D.carrier ℚ (range f₂) 2 (Submodule.Quotient.mk φ) =
      0 by
    rw [← relativeCohomology.map_mk, eq_zero_of_forget_eq_zero_of_retraction f₂
      ⟨GluedSpace.desc (id : Z.carrier → Z.carrier) (id : Z.reverse.carrier → Z.carrier)
        (fun _ => rfl), GluedSpace.continuous_desc _ continuous_id continuous_id⟩
      (fun _ => rfl) _ h0, map_zero]
  obtain ⟨w₁, w₂, hw₁, -, hz⟩ := exists_isFundamentalCycle_pieces hG
  have hbD : (𝓡∂ 4).boundary D.carrier = ∅ := by
    rw [boundary_eq_range_ends, range_eq_empty D.inEnd, range_eq_empty D.outEnd, empty_union]
  have hint : ∀ x : D.carrier, (𝓡∂ 4).IsInteriorPoint x := fun x =>
    ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h => hbD.le h
  have hO : IsOrientation fun (c : singularChain D.carrier 4) x =>
      Manifold.IsLocalCycleAt D.orientation c x :=
    Manifold.isOrientation_isLocalCycleAt D.orientation finrank_euclideanSpace_fin (by norm_num)
      hint
  refine Oriented.eq_zero_of_selfPairing hO (by norm_num) (k := 2) rfl
    (x := relativeCohomology.forget ℚ D.carrier ℚ (range f₂) 2 (Submodule.Quotient.mk φ))
    fun y => ?_
  obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq y
  refine (Oriented.selfPairing_mk_eq hO rfl φ.2.2 hψ isCompact_univ ?_
    ⟨?_, fun x _ => hz.2.2 x (hint x)⟩).trans ?_
  · rw [compl_univ]
    exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim
  · rw [compl_univ, ← hbD]
    exact hz.2.1
  rw [← cochainCup_eq_cochainCupAux, map_add]
  have h₂ : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ.1 ψ)
      (singularChainPush (2 + 2) f₂ w₂) = 0 :=
    linearCombination_eq_zero_of_mem_relativeCochains
      (cochainCup_mem_relativeCochains_left _ 2 φ.2.1 ψ)
      (singularChainPush_mem_singularChainsIn_of_forall (2 + 2) f₂ mem_range_self w₂)
  refine (congrArg₂ (· + ·) ?_ h₂).trans (add_zero 0)
  rw [← linearCombination_singularCochainMap_eq (R := ℚ)]
  show Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ (2 + 2) f₁
    (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ.1 ψ)) w₁ = 0
  rw [singularCochainMap_cochainCup]
  show Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ₁.1
    (singularCochainMap ℚ ℚ 2 f₁ ψ)) w₁ = 0
  -- the restriction of the test class has a relative lift
  have hψ₁ : singularCochainMap ℚ ℚ 2 f₁ ψ ∈ singularCocyclesB ℚ Z.carrier ℚ 2 :=
    mem_singularCocycles_iff.2 (by
      rw [← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 hψ, map_zero])
  obtain ⟨d, hd⟩ := hsurj (Submodule.Quotient.mk ⟨_, hψ₁⟩)
  obtain ⟨ρ, rfl⟩ := Submodule.Quotient.mk_surjective _ d
  have hdiff : singularCochainMap ℚ ℚ 2 f₁ ψ - ρ.1 ∈ relativeCoboundaries ℚ Z.carrier ℚ ∅ 2 := by
    have hψ₀ : singularCochainMap ℚ ℚ 2 f₁ ψ - ρ.1 ∈ relativeCocycles ℚ Z.carrier ℚ ∅ 2 :=
      ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim,
        Submodule.sub_mem _ hψ₁ ρ.2.2⟩
    refine mem_relativeCoboundaries_empty_of_forget_eq_zero ⟨_, hψ₀⟩ ?_
    exact (sub_eq_zero.2 hd.symm :)
  rw [show singularCochainMap ℚ ℚ 2 f₁ ψ = ρ.1 + (singularCochainMap ℚ ℚ 2 f₁ ψ - ρ.1) by abel,
    map_add, linearCombination_add_cochain,
    linearCombination_cup_eq_zero hw₁.2.1 (.inr ⟨hφ₁, ρ.2⟩),
    linearCombination_cup_eq_zero hw₁.2.1 (.inl ⟨φ₁.2, hdiff⟩), add_zero]

end FloerAnalysis

end
