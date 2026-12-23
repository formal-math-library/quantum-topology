/-
The space of piecewise-linear homeomorphisms that fix the boundary.
-/
import Canon.Lemmas.SingularHomology.Subdivision
import Canon.Lemmas.StatementNotions.ContinuousFamilies.Basic

/-!
# The space of piecewise-linear homeomorphisms

The piecewise-linear homeomorphisms of a manifold that fix the boundary form a subspace of the space
of its maps.  Its singular simplices are the simplices of `PLBlob.continuousHomeoMonoid`.

## Main definitions

* `PLBlob.HomeoSpace X`: the space of these homeomorphisms.
* `PLBlob.HomeoSpace.simplexEquiv`: its singular simplices.
-/

open CategoryTheory Function Opposite Set Simplicial Topology
open SingularSubdivision StatementNotions.SimplicialMonoid

universe w

noncomputable section

namespace PLBlob

/-- Affine maps of standard simplices are piecewise linear. -/
theorem isPL_affine {m n : ℕ} (w : Fin (m + 1) → Splx n) : IsPL (affine w) :=
  isPL_of_affine (affine w).continuous
    (Fintype.linearCombination ℝ fun i => (w i).1).toAffineMap fun t => funext fun l => by
      show ∑ i, t.1 i * (w i).1 l = Fintype.linearCombination ℝ (fun i => (w i).1) t.1 l
      rw [Fintype.linearCombination_apply, Finset.sum_apply]
      rfl

variable {k : ℕ} (X : Manifold (k + 1))

/-- The space of the piecewise-linear homeomorphisms of `X` that fix the boundary. -/
def HomeoSpace : Type :=
  {p : HomeomorphSpace X X // IsPL p.1.1 ∧ ∀ x, p.1.1 (X.incl x) = X.incl x}

namespace HomeoSpace

instance : TopologicalSpace (HomeoSpace X) := inferInstanceAs (TopologicalSpace (Subtype _))

variable {X}

instance : FunLike (HomeoSpace X) X X where
  coe f := f.1.1.1
  coe_injective _ _ h := Subtype.ext <| Subtype.ext <| Subtype.ext <| DFunLike.coe_injective h

theorem isPL (f : HomeoSpace X) : IsPL f := f.2.1

theorem bijective (f : HomeoSpace X) : Bijective f := ⟨f.1.1.2.injective, f.1.2⟩

theorem apply_incl (f : HomeoSpace X) (x : X.boundary) : f (X.incl x) = X.incl x := f.2.2 x

/-- The homeomorphism given by a piecewise-linear bijection. -/
def mk (f : X → X) (hp : IsPL f) (hb : Bijective f) (hi : ∀ x, f (X.incl x) = X.incl x) :
    HomeoSpace X :=
  ⟨⟨⟨⟨f, hp.continuous⟩, (Continuous.homeoOfEquivCompactToT2
    (f := .ofBijective _ hb) hp.continuous).isOpenEmbedding⟩, hb.2⟩, hp, hi⟩

@[simp] theorem mk_apply (f : X → X) (hp : IsPL f) (hb : Bijective f)
    (hi : ∀ x, f (X.incl x) = X.incl x) (x : X) : mk f hp hb hi x = f x := rfl

/-- A member of the space, as a homeomorphism. -/
def toHomeomorph (f : HomeoSpace X) : X ≃ₜ X :=
  f.isPL.continuous.homeoOfEquivCompactToT2 (f := .ofBijective _ f.bijective)

@[simp] theorem symm_apply (f : HomeoSpace X) (x : X) : f.toHomeomorph.symm (f x) = x :=
  f.toHomeomorph.symm_apply_apply x

@[simp] theorem apply_symm (f : HomeoSpace X) (x : X) : f (f.toHomeomorph.symm x) = x :=
  f.toHomeomorph.apply_symm_apply x

/-- Maps to the space of homeomorphisms are continuous if they are so in parameter and point. -/
theorem continuous_iff {T : Type*} [TopologicalSpace T] {f : T → HomeoSpace X} :
    Continuous f ↔ Continuous fun z : T × X => f z.1 z.2 :=
  ⟨fun h => ContinuousMap.continuous_uncurry_of_continuous ⟨fun t => (f t).1.1.1,
    continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_subtype_val.comp h))⟩,
    fun h => .subtype_mk (.subtype_mk (.subtype_mk
      (ContinuousMap.continuous_of_continuous_uncurry _ h) _) _) _⟩

/-- The singular simplices of the space of homeomorphisms. -/
def simplexEquiv (X : Manifold (k + 1)) (n : ℕ) :
    (simplices.{0, w}.obj (continuousHomeoMonoid X)) _⦋n⦌ ≃ C(Splx n, HomeoSpace X) where
  toFun σ := ⟨fun t => ⟨TopCat.toSSetObjEquiv _ (op ⦋n⦌) σ.down.1 t, σ.down.2 t⟩,
    .subtype_mk (ContinuousMap.continuous _) _⟩
  invFun τ := ⟨⟨(TopCat.toSSetObjEquiv _ (op ⦋n⦌)).symm
    ⟨fun t => (τ t).1, continuous_subtype_val.comp τ.continuous⟩, fun t => by
      rw [Equiv.apply_symm_apply]
      exact (τ t).2⟩⟩
  left_inv σ := ULift.ext _ _ <| Subtype.ext <|
    (TopCat.toSSetObjEquiv _ (op ⦋n⦌)).symm_apply_apply σ.down.1
  right_inv τ := ContinuousMap.ext fun t => Subtype.ext <| by
    show TopCat.toSSetObjEquiv _ (op ⦋n⦌) _ t = _
    rw [Equiv.apply_symm_apply]
    rfl

theorem simplexEquiv_apply {n : ℕ} (σ : (simplices.{0, w}.obj (continuousHomeoMonoid X)) _⦋n⦌)
    (t : Splx n) (x : X) :
    simplexEquiv X n σ t x = continuousHomeoSimplices.eval σ.down t x := rfl

theorem simplexEquiv_δ {n : ℕ} (i : Fin (n + 2))
    (σ : (simplices.{0, w}.obj (continuousHomeoMonoid X)) _⦋n + 1⦌) :
    simplexEquiv X n ((simplices.{0, w}.obj (continuousHomeoMonoid X)).δ i σ) =
      (simplexEquiv X (n + 1) σ).comp (face n i) := rfl

/-- The piecewise-linear families over the standard simplices. -/
def families (X : Manifold (k + 1)) (n : ℕ) : Set C(Splx n, HomeoSpace X) :=
  {σ | IsPLFamily fun t => ⇑(σ t)}

/-- The chains on the simplices of homeomorphisms are the singular chains. -/
def chainEquiv (X : Manifold (k + 1)) (n : ℕ) :
    ((simplices.{0, w}.obj (continuousHomeoMonoid X)) _⦋n⦌ →₀ ℤ) ≃ₗ[ℤ] SChain (HomeoSpace X) n :=
  Finsupp.domLCongr (simplexEquiv X n)

theorem chainEquiv_intBoundary (n : ℕ)
    (c : (simplices.{0, w}.obj (continuousHomeoMonoid X)) _⦋n + 1⦌ →₀ ℤ) :
    chainEquiv X n (SingularHomology.intBoundary _ n c) = sbdry _ n (chainEquiv X (n + 1) c) := by
  suffices h : (chainEquiv X n).toLinearMap ∘ₗ SingularHomology.intBoundary _ n =
      sbdry _ n ∘ₗ (chainEquiv.{w} X (n + 1)).toLinearMap from LinearMap.congr_fun h c
  refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lsingle_apply, chainEquiv,
    SingularHomology.intBoundary_single, map_sum, map_smul, Finsupp.domLCongr_single, sbdry_single,
    simplexEquiv_δ]

theorem chainEquiv_mem_iff {n : ℕ}
    (c : (simplices.{0, w}.obj (continuousHomeoMonoid X)) _⦋n⦌ →₀ ℤ) :
    chainEquiv X n c ∈ Finsupp.supported ℤ ℤ (families X n) ↔ c ∈ Finsupp.supported ℤ ℤ
      (range ((simplices.{0, w}.map (homeoMonoidInclusion X)).app (op ⦋n⦌))) := by
  have h (σ : (simplices.{0, w}.obj (continuousHomeoMonoid X)) _⦋n⦌) :
      simplexEquiv X n σ ∈ families X n ↔
        σ ∈ range ((simplices.{0, w}.map (homeoMonoidInclusion X)).app (op ⦋n⦌)) :=
    ⟨fun h => ⟨⟨⟨σ.down.1, h, fun t => (σ.down.2 t).2⟩⟩, rfl⟩, by rintro ⟨τ, rfl⟩; exact τ.down.2.1⟩
  have hc : (chainEquiv X n c).support =
      c.support.map (simplexEquiv X n).toEmbedding := rfl
  rw [Finsupp.mem_supported, Finsupp.mem_supported, hc, Finset.coe_map, image_subset_iff]
  exact forall₂_congr fun σ _ => h σ

end HomeoSpace

instance : Mono (simplices.{0, w}.map (homeoMonoidInclusion X)) :=
  have : ∀ n, Mono ((simplices.{0, w}.map (homeoMonoidInclusion X)).app n) := fun n =>
    (mono_iff_injective _).2 fun σ τ h => by
      have h' := congrArg (fun σ => σ.down.1) h
      exact ULift.ext _ _ (Subtype.ext h')
  NatTrans.mono_of_mono_app _

end PLBlob

end
