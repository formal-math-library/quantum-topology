/-
The Johnson homomorphism of a surface with one boundary circle: existence, uniqueness, base point.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Lemmas.StableMappingClass.Gluing.Existence
import Canon.Lemmas.Surface.JohnsonValue
import Canon.Lemmas.Surface.SymplecticForm
import Canon.Surface.JohnsonHomomorphism

/-!
# The Johnson homomorphism: existence, uniqueness and independence of the choices

On a surface with one boundary circle the form in the definition of the Johnson homomorphism is
unique, so the definition says the same for every intersection form; there is exactly one Johnson
homomorphism at each base point of the circle, and a change of base point along the boundary does
not change it.

## Main results

* `Surface.isJohnsonHomomorphism_iff_forall`: the choice of the form does not matter.
* `Surface.existsUnique_isJohnsonHomomorphism_of_isOfType`: exactly one Johnson homomorphism.
* `Surface.isJohnsonHomomorphism_iff_of_path`: the base point moves along the boundary.
* `Surface.exists_surface_with_johnsonHomomorphism`: in every genus there is such a surface.
* `Surface.isJohnsonHomomorphism_eq_of_boundary`: it is one map for all base points of the circle.
-/

open scoped Manifold ContDiff commutatorElement
open CategoryTheory AlgebraicTopology FundamentalGroup

noncomputable section

namespace Surface

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

/-- **The choice of the form does not matter**: a homomorphism is the Johnson homomorphism iff
there is an intersection form and with every one of them its values are the Johnson values. -/
theorem isJohnsonHomomorphism_iff_forall {x₀ : S} {hx₀ : x₀ ∈ I.boundary S}
    {τ : torelliGroup o →* Multiplicative (⋀[ℤ]^3 (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))} :
    IsJohnsonHomomorphism o x₀ hx₀ τ ↔
      (∃ Q, Manifold.IsHomologyIntersectionForm o (k := 1) Q) ∧
        ∀ Q, Manifold.IsHomologyIntersectionForm o (k := 1) Q →
          ∀ (φ : torelliGroup o) (f : diffeoGroup o (∅ : Set S)),
            (QuotientGroup.mk f : Mod o (∅ : Set S)) = φ →
            IsJohnsonValue (fun x : (FundamentalGroup S x₀)ᵐᵒᵖ =>
                Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
                  (Additive.ofMul x.unop)) Q
              (fun x => MulOpposite.op (FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S))
                (f.2.1.2 x₀ hx₀) x.unop))
              (Multiplicative.toAdd (τ φ)) := by
  refine ⟨fun ⟨Q, hQ, h⟩ => ⟨⟨Q, hQ⟩, fun Q' hQ' => ?_⟩, fun ⟨⟨Q, hQ⟩, h⟩ => ⟨Q, hQ, h Q hQ⟩⟩
  obtain ⟨⟨μ, hμ, hsurj⟩, hval⟩ := hQ
  obtain rfl : Q' = Q := LinearMap.ext fun x => LinearMap.ext fun y => by
    obtain ⟨α, hα⟩ := hsurj x
    obtain ⟨β, hβ⟩ := hsurj y
    rw [hval μ α β x y hμ hα hβ, hQ'.2 μ α β x y hμ hα hβ]
  exact h

/-- A map that fixes a path pointwise commutes with the change of base point along it. -/
private theorem mapOfEq_equivOfPath {X : Type*} [TopologicalSpace X] (f : C(X, X)) {x y : X} (r : Path x y)
    (hr : ∀ t, f (r t) = r t) (hx : f x = x) (hy : f y = y) (a : FundamentalGroup X x) :
    mapOfEq f hy (fundamentalGroupMulEquivOfPath r a) =
      fundamentalGroupMulEquivOfPath r (mapOfEq f hx a) := by
  induction a using Path.Homotopic.Quotient.ind with | mk α => ?_
  rw [mapOfEq_apply, mapOfEq_apply]
  change ((Path.Homotopic.Quotient.mk (r.symm.trans (α.trans r))).map f).cast hy.symm hy.symm =
    (Path.Homotopic.Quotient.mk r).symm.trans
      ((((Path.Homotopic.Quotient.mk α).map f).cast hx.symm hx.symm).trans
        (Path.Homotopic.Quotient.mk r))
  simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
  refine congrArg _ (Path.ext (funext fun t => ?_))
  simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
  split_ifs <;> simp [hr]

/-- **The base point moves along the boundary**: for a path in the boundary the homomorphisms at
its two ends are the same. -/
theorem isJohnsonHomomorphism_iff_of_path {x y : S} (r : Path x y)
    (hr : ∀ t, r t ∈ I.boundary S) (hx : x ∈ I.boundary S) (hy : y ∈ I.boundary S)
    (τ : torelliGroup o →* Multiplicative (⋀[ℤ]^3 (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))) :
    IsJohnsonHomomorphism o x hx τ ↔ IsJohnsonHomomorphism o y hy τ := by
  let e : (FundamentalGroup S x)ᵐᵒᵖ ≃* (FundamentalGroup S y)ᵐᵒᵖ :=
    MulEquiv.op (fundamentalGroupMulEquivOfPath r)
  have key : ∀ (Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))) (f : diffeoGroup o (∅ : Set S))
      (t : ⋀[ℤ]^3 (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))),
      IsJohnsonValue (fun a : (FundamentalGroup S x)ᵐᵒᵖ =>
          Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x (Additive.ofMul a.unop)) Q
        (fun a => MulOpposite.op (FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S))
          (f.2.1.2 x hx) a.unop)) t ↔
      IsJohnsonValue (fun a : (FundamentalGroup S y)ᵐᵒᵖ =>
          Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) y (Additive.ofMul a.unop)) Q
        (fun a => MulOpposite.op (FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S))
          (f.2.1.2 y hy) a.unop)) t := fun Q f t => by
    refine isJohnsonValue_iff_of_mulEquiv e (fun a => ?_) fun a => ?_
    · exact Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ r a.unop
    · exact congrArg MulOpposite.op (mapOfEq_equivOfPath ((f : S ≃ₜ S) : C(S, S)) r
        (fun s => f.2.1.2 _ (hr s)) (f.2.1.2 x hx) (f.2.1.2 y hy) a.unop).symm
  exact exists_congr fun Q => and_congr_right fun _ =>
    forall_congr' fun φ => forall_congr' fun f => forall_congr' fun _ => key Q f _

end General

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ} {x₀ : S}

/-- The first homology of the surface. -/
private abbrev firstHomology (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)

/-- The class of a loop. -/
private abbrev loopCls {X : Type} [TopologicalSpace X] (x : X) :
    Additive (FundamentalGroup X x) →+ firstHomology X :=
  Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x

/-- The induced map on loops of a diffeomorphism that fixes the boundary. -/
private def loopMap (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (f : diffeoGroup o (∅ : Set S)) :
    FundamentalGroup S x₀ →* FundamentalGroup S x₀ :=
  FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀)

private theorem loopMap_mul (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (f f' : diffeoGroup o (∅ : Set S)) :
    loopMap hx₀ (f * f') = (loopMap hx₀ f).comp (loopMap hx₀ f') :=
  (FundamentalGroup.mapOfEq_comp ((f' : S ≃ₜ S) : C(S, S)) ((f : S ≃ₜ S) : C(S, S))
    (f'.2.1.2 x₀ hx₀) (f.2.1.2 x₀ hx₀) ((f * f').2.1.2 x₀ hx₀)).symm

private theorem loopMap_eq_of_mk_eq (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    {f f' : diffeoGroup o (∅ : Set S)}
    (h : (QuotientGroup.mk f : Mod o (∅ : Set S)) = QuotientGroup.mk f') :
    loopMap hx₀ f = loopMap hx₀ f' := by
  obtain ⟨F, hF, hs, h0, h1⟩ := Mod.mk_eq_mk_iff.1 h
  refine FundamentalGroup.mapOfEq_eq_of_homotopicRel ⟨⟨⟨⟨fun p => F (p.1 : ℝ) p.2, ?_⟩, ?_, ?_⟩,
    ?_⟩⟩ _ _
  · exact hs.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · intro x
    simp [h0]
  · intro x
    simp [h1]
  · intro t x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ((hF t).1.2 _ hx₀).trans (f.2.1.2 _ hx₀).symm

/-- The class of the image of a loop is the image of its class. -/
private theorem cls_loopMap (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (f : diffeoGroup o (∅ : Set S))
    (a : FundamentalGroup S x₀) :
    loopCls x₀ (Additive.ofMul (loopMap hx₀ f a)) =
      (torelliGroup.diffeoAction o f).hom.hom (loopCls x₀ (Additive.ofMul a)) := by
  suffices key : ∀ (u : C(S, S)) {y : S} (hy : u x₀ = y),
      loopCls y (Additive.ofMul (FundamentalGroup.mapOfEq u hy a)) =
        (torelliGroup.homology.map (TopCat.ofHom u)).hom (loopCls x₀ (Additive.ofMul a)) from
    key _ (f.2.1.2 x₀ hx₀)
  intro u y hy
  subst hy
  rw [FundamentalGroup.mapOfEq_rfl_apply]
  exact (Hurewicz.loopClass_map _ u x₀ (Additive.ofMul a)).symm

section Free

variable {A : Type*} [AddCommGroup A] [Module ℤ A]
  {hF : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative A} {Q : LinearMap.BilinForm ℤ A} {k : ℤ}

/-- Generating classes on which the form is plus or minus the symplectic one form a basis. -/
private theorem exists_basis_of_symplectic (hk : k * k = 1)
    (hsurj : ∀ b, ∃ a, (hF a).toAdd = b)
    (hQv : ∀ x y, Q (hF (FreeGroup.of x)).toAdd (hF (FreeGroup.of y)).toAdd =
      k * symplecticSum (Pi.single x 1) (Pi.single y 1)) :
    ∃ c : Module.Basis (Fin g ⊕ Fin g) ℤ A, ∀ x, (hF (FreeGroup.of x)).toAdd = c x := by
  classical
  set v : Fin g ⊕ Fin g → A := fun x => (hF (FreeGroup.of x)).toAdd
  have hli : LinearIndependent ℤ v := by
    refine Fintype.linearIndependent_iff.2 fun a ha x => ?_
    have h := fun y => congrArg (fun z => k * Q z (v y)) ha
    simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, map_smul, LinearMap.smul_apply,
      map_zero, LinearMap.zero_apply, mul_zero, v, hQv, smul_eq_mul, Finset.mul_sum] at h
    rcases x with i | i
    · have h' := h (.inr i)
      rw [Finset.sum_eq_single (.inl i)] at h'
      · rw [symplecticSum_single, mul_one, mul_left_comm, hk, mul_one] at h'
        exact h'
      · rintro (j | j) - hj <;> simp_all [symplecticSum, Pi.single_apply]
      · simp
    · have h' := h (.inl i)
      rw [Finset.sum_eq_single (.inr i)] at h'
      · have hJ : symplecticSum (Pi.single (Sum.inr i : Fin g ⊕ Fin g) 1) (Pi.single (.inl i) 1) =
            -1 := by simp [symplecticSum, Pi.single_apply]
        rw [hJ, mul_neg_one, mul_neg, mul_neg, mul_left_comm, hk, mul_one, neg_eq_zero] at h'
        exact h'
      · rintro (j | j) - hj <;> simp_all [symplecticSum, Pi.single_apply]
      · simp
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range v) := fun b _ => by
    obtain ⟨a, rfl⟩ := hsurj b
    induction a using FreeGroup.induction_on with
    | C1 => simp
    | of x => exact Submodule.subset_span ⟨x, rfl⟩
    | inv_of x hx => rw [map_inv, toAdd_inv]; exact neg_mem (hx trivial)
    | mul p q hp hq => rw [map_mul, toAdd_mul]; exact add_mem (hp trivial) (hq trivial)
  exact ⟨Module.Basis.mk hli hspan, fun x => (Module.Basis.mk_apply hli hspan x).symm⟩

end Free

variable [T2Space S]

/-- **Exactly one Johnson homomorphism.**  A surface of genus `g` with one boundary circle has
one and only one Johnson homomorphism at each point of the circle. -/
theorem existsUnique_isJohnsonHomomorphism_of_isOfType (hS : IsOfType S g 1 0)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) : ∃! τ, IsJohnsonHomomorphism o x₀ hx₀ τ := by
  have := hS.pathConnectedSpace
  obtain ⟨γ, hγx, E, hγi, hrange, hE'⟩ := hS.exists_boundaryFrame hx₀
  obtain ⟨Q, hQ, huniq, k, hk, hQv⟩ :=
    hS.exists_symplectic_isHomologyIntersectionForm o γ hγi hrange hγx E hE'
  have hγ : ∀ t, ((FundamentalGroup.circleLoop γ).cast hγx.symm hγx.symm) t ∈
      (𝓡∂ 2).boundary S := fun t => hrange ▸ ⟨_, rfl⟩
  have hE := hE'
  classical
  -- loops compose as paths, so the group is the opposite one
  let e : (FundamentalGroup S x₀)ᵐᵒᵖ ≃* FreeGroup (Fin g ⊕ Fin g) :=
    (MulEquiv.inv' (FundamentalGroup S x₀)).symm.trans E
  let hP : (FundamentalGroup S x₀)ᵐᵒᵖ →* Multiplicative (firstHomology S) :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd (loopCls x₀ (Additive.ofMul x.unop))) fun x y => by
      rw [← ofAdd_add, MulOpposite.unop_mul, ofMul_mul, map_add, add_comm]
  let hF : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative (firstHomology S) := hP.comp e.symm.toMonoidHom
  have hv : ∀ x, (hF (FreeGroup.of x)).toAdd =
      -loopCls x₀ (Additive.ofMul (E.symm (FreeGroup.of x))) := fun x => by
    rw [← map_neg, ← ofMul_inv]
    rfl
  have hQF : ∀ x y, Q (hF (FreeGroup.of x)).toAdd (hF (FreeGroup.of y)).toAdd =
      k * symplecticSum (Pi.single x 1) (Pi.single y 1) := fun x y => by
    rw [hv, hv, map_neg, map_neg, LinearMap.neg_apply, neg_neg, hQv]
  obtain ⟨c, hc⟩ := exists_basis_of_symplectic hk (fun b => by
    obtain ⟨a, rfl⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ b
    exact ⟨e (MulOpposite.op a.toMul), by simp [hF, hP]⟩) hQF
  have hQb : ∀ x y, Q (c x) (c y) = k * symplecticSum (Pi.single x 1) (Pi.single y 1) :=
    fun x y => by rw [← hc, ← hc, hQF]
  -- the endomorphism of the free group of a diffeomorphism
  let θ : diffeoGroup o (∅ : Set S) → (FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g)) :=
    fun f => E.toMonoidHom.comp ((loopMap hx₀ f).comp E.symm.toMonoidHom)
  have hθe : ∀ f x, e (MulOpposite.op (loopMap hx₀ f x.unop)) = θ f (e x) := fun f x => by
    simp [e, θ, map_inv]
  have hval : ∀ f t, IsJohnsonValue
      (fun x : (FundamentalGroup S x₀)ᵐᵒᵖ => loopCls x₀ (Additive.ofMul x.unop)) Q
      (fun x => MulOpposite.op (loopMap hx₀ f x.unop)) t ↔
      IsJohnsonValue (fun a => (hF a).toAdd) Q (θ f) t := fun f t =>
    isJohnsonValue_iff_of_mulEquiv e (fun x => by simp [hF, hP]) (hθe f)
  have hζ : ∀ f, θ f (surfaceRelator g) = surfaceRelator g := fun f => by
    simp only [θ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← hE,
      MulEquiv.symm_apply_apply]
    refine congrArg E ?_
    rw [loopMap, FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg _ (Path.ext (funext fun t => f.2.1.2 _ (hγ t)))
  -- membership in the Torelli group
  have hmem : ∀ f : diffeoGroup o (∅ : Set S),
      (QuotientGroup.mk f : Mod o (∅ : Set S)) ∈ torelliGroup o ↔
        ∀ a, (hF (θ f a)).toAdd = (hF a).toAdd := by
    intro f
    have hcomm : ∀ a, (hF (θ f a)).toAdd =
        (torelliGroup.diffeoAction o f).hom.hom (hF a).toAdd := fun a => by
      obtain ⟨x, rfl⟩ := e.surjective a
      rw [← hθe]
      simp [hF, hP, cls_loopMap]
      rfl
    simp only [hcomm]
    change torelliGroup.diffeoAction o f = 1 ↔ _
    refine ⟨fun h a => by rw [h]; rfl, fun h => ?_⟩
    ext : 1
    refine ModuleCat.hom_ext (c.ext fun x => ?_)
    rw [← hc]
    exact h _
  have hexists : ∀ φ : torelliGroup o, ∃ t : ⋀[ℤ]^3 (firstHomology S), ∀ f : diffeoGroup o (∅ : Set S),
      (QuotientGroup.mk f : Mod o (∅ : Set S)) = φ →
        IsJohnsonValue (fun a => (hF a).toAdd) Q (θ f) t := by
    rintro ⟨φ, hφ⟩
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    obtain ⟨t, ht⟩ := exists_isJohnsonValue c hc hk hQb ((hmem f).1 hφ) (hζ f)
    refine ⟨t, fun f' hf' => ?_⟩
    rwa [show θ f' = θ f by simp only [θ, loopMap_eq_of_mk_eq hx₀ hf']]
  choose T hT using hexists
  have hTmul : ∀ φ ψ, T (φ * ψ) = T φ + T ψ := by
    intro φ ψ
    obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Mod o (∅ : Set S))
    obtain ⟨f', hf'⟩ := QuotientGroup.mk_surjective (ψ : Mod o (∅ : Set S))
    have h := hT (φ * ψ) (f * f') (by rw [QuotientGroup.mk_mul, hf, hf']; rfl)
    rw [show θ (f * f') = (θ f).comp (θ f') from MonoidHom.ext fun a => by
      simp [θ, loopMap_mul]] at h
    exact h.eq c hc hk hQb ((hT φ f hf).comp c hc (hT ψ f' hf'))
  let τ : torelliGroup o →* Multiplicative (⋀[ℤ]^3 (firstHomology S)) :=
    MonoidHom.mk' (fun φ => Multiplicative.ofAdd (T φ)) fun φ ψ => by rw [hTmul]; rfl
  have hτ : IsJohnsonHomomorphism o x₀ hx₀ τ :=
    ⟨Q, hQ, fun φ f hf => (hval f _).2 (hT φ f hf)⟩
  have heq : ∀ τ', IsJohnsonHomomorphism o x₀ hx₀ τ' → τ' = τ := by
    rintro τ' ⟨Q', hQ', h⟩
    rw [huniq Q' hQ'] at h
    refine MonoidHom.ext fun φ => ?_
    obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Mod o (∅ : Set S))
    exact Multiplicative.toAdd.injective
      (((hval f _).1 (h φ f hf)).eq c hc hk hQb (hT φ f hf))
  exact ⟨τ, hτ, heq⟩

/-- **One homomorphism for the whole circle**: Johnson homomorphisms at two base points on the
boundary circle are equal. -/
theorem isJohnsonHomomorphism_eq_of_boundary (hS : IsOfType S g 1 0) {x₁ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (hx₁ : x₁ ∈ (𝓡∂ 2).boundary S)
    {τ τ' : torelliGroup o →* Multiplicative (⋀[ℤ]^3 (firstHomology S))}
    (h : IsJohnsonHomomorphism o x₀ hx₀ τ) (h' : IsJohnsonHomomorphism o x₁ hx₁ τ') : τ = τ' := by
  obtain ⟨γ, -, -, -, hrange, -⟩ := hS.exists_boundaryFrame hx₀
  obtain ⟨r, hr⟩ := (isPathConnected_range γ.continuous).joinedIn x₀ (hrange ▸ hx₀) x₁
    (hrange ▸ hx₁)
  exact (existsUnique_isJohnsonHomomorphism_of_isOfType hS hx₁).unique
    ((isJohnsonHomomorphism_iff_of_path r (fun t => hrange ▸ hr t) hx₀ hx₁ τ).1 h) h'

end Surface

/-- **The surfaces exist**: in every genus there is a smooth oriented surface with one boundary
circle, and it has exactly one Johnson homomorphism at a point of the circle. -/
theorem exists_surface_with_johnsonHomomorphism (g : ℕ) :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) BordismB.circle) (x₀ : W.carrier)
      (hx₀ : x₀ ∈ (𝓡∂ 2).boundary W.carrier),
      IsOfType W.carrier g 1 0 ∧ ∃! τ, IsJohnsonHomomorphism W.orientation x₀ hx₀ τ := by
  obtain ⟨W, -, hW⟩ := StableMappingClass.exists_isOfType_one_circle g
  obtain ⟨p⟩ : Nonempty BordismB.circle.carrier := ⟨(1 : Circle)⟩
  exact ⟨W, _, W.outEnd_mem_boundary p, hW,
    existsUnique_isJohnsonHomomorphism_of_isOfType hW (W.outEnd_mem_boundary p)⟩

end Surface
