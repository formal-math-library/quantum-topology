/-
Homotopy invariance of the homology of a space twisted by a representation of its fundamental
group.
-/
import Canon.Lemmas.TwistedAlexander.TwistedHomotopy
import Canon.Lemmas.TwistedAlexander.Cylinder
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Homotopy invariance of twisted homology

The homology of a pointed space `(X, x₀)` twisted by a representation `A` of its fundamental
group is the homology of `(universalCoverChains k X x₀).coinvariantsTensorObj A`.  A continuous
map `f : X → Y` induces maps from the chains of `X` twisted by `A` to the chains of `Y` twisted
by `B`, for every linear map `A → B` that intertwines the representations along
`FundamentalGroup.map f x₀`.  This file shows that they are quasi-isomorphisms when `f` is a
homotopy equivalence.

* `IsTwistedHomologyEquivAt k f x₀`: for all `A` and `B`, every such linear bijection induces a
  quasi-isomorphism of twisted chains.  The property holds for homeomorphisms, is stable under
  composition and cancellation (`IsTwistedHomologyEquivAt.comp`, `.of_comp`,
  `.of_comp_of_comp`) and does not depend on the base point in its path component
  (`IsTwistedHomologyEquivAt.of_path`).
* `isTwistedHomologyEquivAt_sndRetraction`, `isTwistedHomologyEquivAt_sndInclusion`,
  `isTwistedHomologyEquivAt_snd`: for a contractible space `W`, the retraction
  `(w, x) ↦ (w₀, x)`, the inclusion `x ↦ (w, x)` and the projection `W × X → X` have the
  property.  The first is simplicially homotopic to the identity on the lifted simplices, by a
  homotopy that commutes with the deck transformations.
* `IsTwistedHomologyEquivAt.of_homotopy`: the property passes to homotopic maps: a homotopy
  from `f` to `g` is a map of `[0, 1] × X` that restricts to `f` and `g` on the two ends.
* `isTwistedHomologyEquivAt_homotopyEquiv`, `homotopyEquivTwistedHomologyIso`: a homotopy
  equivalence has the property, and so induces isomorphisms on twisted homology.
* `sndTwistedHomologyIso`: the twisted homology of `W × X`, for `W` contractible, is that of
  `X`.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable {W : Type} [TopologicalSpace W] {X Y Z V : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace V]

/-- The homomorphism of fundamental groups induced by a composite is the composite of the
induced homomorphisms. -/
lemma fundamentalGroup_map_comp (g : C(Y, Z)) (f : C(X, Y)) (x₀ : X)
    (γ : FundamentalGroup X x₀) :
    FundamentalGroup.map (g.comp f) x₀ γ =
      FundamentalGroup.map g (f x₀) (FundamentalGroup.map f x₀ γ) :=
  Path.Homotopic.Quotient.map_comp

/-- The homomorphism of fundamental groups induced by a map commutes with the change of base
point along a path and its image. -/
lemma fundamentalGroup_map_mulEquivOfPath (f : C(X, Y)) {x₀ x₁ : X} (p : Path x₀ x₁)
    (γ : FundamentalGroup X x₀) :
    FundamentalGroup.map f x₁ (FundamentalGroup.fundamentalGroupMulEquivOfPath p γ) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)
        (FundamentalGroup.map f x₀ γ) := by
  change ((Path.Homotopic.Quotient.mk p).symm.trans
      ((FundamentalGroup.toPath γ).trans (Path.Homotopic.Quotient.mk p))).map f =
    (Path.Homotopic.Quotient.mk (p.map f.continuous)).symm.trans
      (((FundamentalGroup.toPath γ).map f).trans (Path.Homotopic.Quotient.mk (p.map f.continuous)))
  rw [quotient_map_trans, quotient_map_trans, quotient_map_symm]
  rfl

/-- The image of lifted simplices under a map commutes with the change of base point along a
path and its image. -/
lemma LiftedSimplex.push_basePointChange (f : C(X, Y)) {x₀ x₁ : X} (p : Path x₀ x₁)
    {n : SimplexCategoryᵒᵖ} (s : LiftedSimplex X x₀ n) :
    LiftedSimplex.push f (LiftedSimplex.basePointChange (Path.Homotopic.Quotient.mk p) s) =
      LiftedSimplex.basePointChange (Path.Homotopic.Quotient.mk (p.map f.continuous))
        (LiftedSimplex.push f s) := by
  obtain ⟨σ, c⟩ := s
  refine congrArg (Sigma.mk _) ?_
  change ((Path.Homotopic.Quotient.mk p).symm.trans c).map f =
    (Path.Homotopic.Quotient.mk (p.map f.continuous)).symm.trans (c.map f)
  rw [quotient_map_trans, quotient_map_symm]
  rfl

/-- The inclusion `x ↦ (w, x)` of `X` in `W × X`. -/
def sndInclusion (w : W) : C(X, W × X) :=
  (ContinuousMap.const X w).prodMk (ContinuousMap.id X)

/-- The projection of `W × X` to `X` induces a left inverse of the homomorphism of fundamental
groups induced by the inclusion `x ↦ (w, x)`. -/
lemma fundamentalGroupSnd_map_sndInclusion (w : W) (x₀ : X) (γ : FundamentalGroup X x₀) :
    fundamentalGroupSnd w x₀ (FundamentalGroup.map (sndInclusion w) x₀ γ) = γ :=
  (fundamentalGroup_map_comp ContinuousMap.snd (sndInclusion w) x₀ γ).symm.trans
    (quotient_map_id (FundamentalGroup.toPath γ))

/-- For `W` simply connected, the projection of `W × X` to `X` induces a right inverse of the
homomorphism of fundamental groups induced by the inclusion `x ↦ (w, x)`. -/
lemma fundamentalGroup_map_sndInclusion_fundamentalGroupSnd [SimplyConnectedSpace W] (w : W)
    (x₀ : X) (γ : FundamentalGroup (W × X) (w, x₀)) :
    FundamentalGroup.map (sndInclusion w) x₀ (fundamentalGroupSnd w x₀ γ) = γ :=
  (fundamentalGroup_map_comp (sndInclusion w) ContinuousMap.snd (w, x₀) γ).symm.trans
    (fundamentalGroup_map_sndRetraction w x₀ γ)

/-- For `W` simply connected, the projection of `W × X` to `X` induces an isomorphism of
fundamental groups. -/
lemma bijective_fundamentalGroupSnd [SimplyConnectedSpace W] (w : W) (x₀ : X) :
    Function.Bijective (fundamentalGroupSnd w x₀) :=
  Function.bijective_iff_has_inverse.2 ⟨_,
    fundamentalGroup_map_sndInclusion_fundamentalGroupSnd w x₀,
    fundamentalGroupSnd_map_sndInclusion w x₀⟩

section Equiv

variable (k : Type u) [CommRing k]

/-- A continuous map `f : X → Y` is a *twisted homology equivalence at `x₀`* when, for all
representations `A` of the fundamental group of `X` at `x₀` and `B` of the fundamental group of
`Y` at `f x₀`, every linear bijection `φ : A → B` that intertwines the two representations
along `FundamentalGroup.map f x₀` induces a quasi-isomorphism from the chains of `X` twisted by
`A` to the chains of `Y` twisted by `B`. -/
def IsTwistedHomologyEquivAt (f : C(X, Y)) (x₀ : X) : Prop :=
  ∀ (A : Rep.{u} k (FundamentalGroup X x₀)) (B : Rep.{u} k (FundamentalGroup Y (f x₀)))
    (φ : A ⟶ Rep.res (FundamentalGroup.map f x₀) B), Function.Bijective φ.hom.toLinearMap →
    QuasiIso (Rep.twistedChainsMap (FundamentalGroup.map f x₀) φ (liftedSimplicesPush f x₀))

variable {k}

/-- A homeomorphism is a twisted homology equivalence. -/
theorem isTwistedHomologyEquivAt_homeomorph (h : X ≃ₜ Y) (x₀ : X) :
    IsTwistedHomologyEquivAt k (h : C(X, Y)) x₀ := by
  intro A B φ hφ
  have := Rep.isIso_twistedChainsMap (FundamentalGroup.map (h : C(X, Y)) x₀)
    (bijective_fundamentalGroup_map_homeomorph h x₀) φ hφ
    (liftedSimplicesPush (h : C(X, Y)) x₀) (bijective_appRes_liftedSimplicesPush_homeomorph h x₀)
  infer_instance

/-- The identity is a twisted homology equivalence. -/
theorem isTwistedHomologyEquivAt_id (x₀ : X) :
    IsTwistedHomologyEquivAt k (ContinuousMap.id X) x₀ :=
  isTwistedHomologyEquivAt_homeomorph (Homeomorph.refl X) x₀

/-- A composite of twisted homology equivalences is one. -/
theorem IsTwistedHomologyEquivAt.comp {g : C(Y, Z)} {f : C(X, Y)} {x₀ : X}
    (hg : IsTwistedHomologyEquivAt k g (f x₀)) (hf : IsTwistedHomologyEquivAt k f x₀) :
    IsTwistedHomologyEquivAt k (g.comp f) x₀ := by
  intro A C φ hφ
  let φ₁ : A ⟶ Rep.res (FundamentalGroup.map f x₀) (Rep.res (FundamentalGroup.map g (f x₀)) C) :=
    Rep.homRes _ φ.hom.toLinearMap fun γ a => (Rep.hom_res_apply _ φ γ a).trans
      (congrArg (fun z => C.ρ z (φ.hom.toLinearMap a)) (fundamentalGroup_map_comp g f x₀ γ))
  have h1 := hf A _ φ₁ hφ
  have h2 := hg (Rep.res (FundamentalGroup.map g (f x₀)) C) C (𝟙 _) Function.bijective_id
  have key : Rep.twistedChainsMap _ φ₁ (liftedSimplicesPush f x₀) ≫
      Rep.twistedChainsMap _ (𝟙 _) (liftedSimplicesPush g (f x₀)) =
      Rep.twistedChainsMap _ φ (liftedSimplicesPush (g.comp f) x₀) :=
    Rep.twistedChainsMap_comp (fun a => rfl) (fun n s => LiftedSimplex.push_push g f s)
  rw [← key]
  infer_instance

/-- If `g ∘ f` and `f` are twisted homology equivalences, then so is `g`. -/
theorem IsTwistedHomologyEquivAt.of_comp {g : C(Y, Z)} {f : C(X, Y)} {x₀ : X}
    (hgf : IsTwistedHomologyEquivAt k (g.comp f) x₀) (hf : IsTwistedHomologyEquivAt k f x₀) :
    IsTwistedHomologyEquivAt k g (f x₀) := by
  intro B C ψ hψ
  let φ : Rep.res (FundamentalGroup.map f x₀) B ⟶
      Rep.res (FundamentalGroup.map (g.comp f) x₀) C :=
    Rep.homRes _ ψ.hom.toLinearMap fun γ b =>
      (Rep.hom_res_apply _ ψ (FundamentalGroup.map f x₀ γ) b).trans
        (congrArg (fun z => C.ρ z (ψ.hom.toLinearMap b)) (fundamentalGroup_map_comp g f x₀ γ).symm)
  have h1 := hf (Rep.res (FundamentalGroup.map f x₀) B) B (𝟙 _) Function.bijective_id
  have h2 := hgf _ C φ hψ
  have key : Rep.twistedChainsMap _ (𝟙 _) (liftedSimplicesPush f x₀) ≫
      Rep.twistedChainsMap _ ψ (liftedSimplicesPush g (f x₀)) =
      Rep.twistedChainsMap _ φ (liftedSimplicesPush (g.comp f) x₀) :=
    Rep.twistedChainsMap_comp (fun a => rfl) (fun n s => LiftedSimplex.push_push g f s)
  rw [← key] at h2
  exact quasiIso_of_comp_left (Rep.twistedChainsMap _ (𝟙 _) (liftedSimplicesPush f x₀))
    (Rep.twistedChainsMap _ ψ (liftedSimplicesPush g (f x₀)))

/-- If `g ∘ f` and `h ∘ g` are twisted homology equivalences and `g`, `h` induce isomorphisms
of fundamental groups, then `f` is a twisted homology equivalence. -/
theorem IsTwistedHomologyEquivAt.of_comp_of_comp {f : C(X, Y)} {g : C(Y, Z)} {h : C(Z, V)}
    {x₀ : X} (hgf : IsTwistedHomologyEquivAt k (g.comp f) x₀)
    (hhg : IsTwistedHomologyEquivAt k (h.comp g) (f x₀))
    (bg : Function.Bijective (FundamentalGroup.map g (f x₀)))
    (bh : Function.Bijective (FundamentalGroup.map h (g (f x₀)))) :
    IsTwistedHomologyEquivAt k f x₀ := by
  intro A B φ hφ
  let eg := MulEquiv.ofBijective (FundamentalGroup.map g (f x₀)) bg
  let eh := MulEquiv.ofBijective (FundamentalGroup.map h (g (f x₀))) bh
  let C : Rep.{u} k (FundamentalGroup Z (g (f x₀))) := Rep.res eg.symm.toMonoidHom B
  let D : Rep.{u} k (FundamentalGroup V (h (g (f x₀)))) := Rep.res eh.symm.toMonoidHom C
  let ψ : B ⟶ Rep.res (FundamentalGroup.map g (f x₀)) C :=
    Rep.homRes _ LinearMap.id fun y b =>
      congrArg (fun z => B.ρ z b) (eg.symm_apply_apply y).symm
  let χ : C ⟶ Rep.res (FundamentalGroup.map h (g (f x₀))) D :=
    Rep.homRes _ LinearMap.id fun y c =>
      congrArg (fun z => C.ρ z c) (eh.symm_apply_apply y).symm
  let φ' : A ⟶ Rep.res (FundamentalGroup.map (g.comp f) x₀) C :=
    Rep.homRes _ φ.hom.toLinearMap fun γ a => (Rep.hom_res_apply _ φ γ a).trans
      (congrArg (fun z => B.ρ z (φ.hom.toLinearMap a))
        ((eg.symm_apply_apply _).symm.trans
          (congrArg eg.symm (fundamentalGroup_map_comp g f x₀ γ).symm)))
  let ψ' : B ⟶ Rep.res (FundamentalGroup.map (h.comp g) (f x₀)) D :=
    Rep.homRes _ LinearMap.id fun y b =>
      congrArg (fun z => B.ρ z b) ((eg.symm_apply_apply y).symm.trans
        (congrArg eg.symm ((eh.symm_apply_apply _).symm.trans
          (congrArg eh.symm (fundamentalGroup_map_comp h g (f x₀) y).symm))))
  have key1 : Rep.twistedChainsMap _ φ (liftedSimplicesPush f x₀) ≫
      Rep.twistedChainsMap _ ψ (liftedSimplicesPush g (f x₀)) =
      Rep.twistedChainsMap _ φ' (liftedSimplicesPush (g.comp f) x₀) :=
    Rep.twistedChainsMap_comp (fun a => rfl) (fun n s => LiftedSimplex.push_push g f s)
  have key2 : Rep.twistedChainsMap _ ψ (liftedSimplicesPush g (f x₀)) ≫
      Rep.twistedChainsMap _ χ (liftedSimplicesPush h (g (f x₀))) =
      Rep.twistedChainsMap _ ψ' (liftedSimplicesPush (h.comp g) (f x₀)) :=
    Rep.twistedChainsMap_comp (fun a => rfl) (fun n s => LiftedSimplex.push_push h g s)
  have q1 := hgf A C φ' hφ
  have q2 := hhg B D ψ' Function.bijective_id
  rw [← key1] at q1
  rw [← key2] at q2
  have qb : QuasiIso (Rep.twistedChainsMap _ ψ (liftedSimplicesPush g (f x₀))) :=
    HomologicalComplex.quasiIso_of_comp_of_comp
      (Rep.twistedChainsMap _ φ (liftedSimplicesPush f x₀)) _
      (Rep.twistedChainsMap _ χ (liftedSimplicesPush h (g (f x₀))))
  exact quasiIso_of_comp_right (Rep.twistedChainsMap _ φ (liftedSimplicesPush f x₀))
    (Rep.twistedChainsMap _ ψ (liftedSimplicesPush g (f x₀)))

/-- Being a twisted homology equivalence does not depend on the base point within a path
component. -/
theorem IsTwistedHomologyEquivAt.of_path {f : C(X, Y)} {x₀ x₁ : X} (p : Path x₀ x₁)
    (h : IsTwistedHomologyEquivAt k f x₀) : IsTwistedHomologyEquivAt k f x₁ := by
  intro A₁ B₁ φ₁ hφ₁
  let φ₀ : Rep.res (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom A₁ ⟶
      Rep.res (FundamentalGroup.map f x₀)
        (Rep.res (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (p.map f.continuous)).toMonoidHom B₁) :=
    Rep.homRes _ φ₁.hom.toLinearMap fun γ a => (Rep.hom_res_apply _ φ₁ _ a).trans
      (congrArg (fun z => B₁.ρ z (φ₁.hom.toLinearMap a))
        (fundamentalGroup_map_mulEquivOfPath f p γ))
  have q0 := h _ _ φ₀ hφ₁
  have sq : Rep.twistedChainsMap _ φ₀ (liftedSimplicesPush f x₀) ≫
      basePointTwistedChainsMap k (p.map f.continuous) B₁ =
      basePointTwistedChainsMap k p A₁ ≫
        Rep.twistedChainsMap _ φ₁ (liftedSimplicesPush f x₁) :=
    Rep.twistedChainsMap_comp_eq_comp (fun a => rfl)
      (fun n s => (LiftedSimplex.push_basePointChange f p s).symm)
  have i1 := isIso_basePointTwistedChainsMap k (p.map f.continuous) B₁
  have i2 := isIso_basePointTwistedChainsMap k p A₁
  have q1 : QuasiIso (basePointTwistedChainsMap k p A₁ ≫
      Rep.twistedChainsMap _ φ₁ (liftedSimplicesPush f x₁)) := by
    rw [← sq]
    infer_instance
  exact quasiIso_of_comp_left (basePointTwistedChainsMap k p A₁)
    (Rep.twistedChainsMap _ φ₁ (liftedSimplicesPush f x₁))

/-- For a contractible space `W`, the retraction `(w, x) ↦ (w₀, x)` of `W × X` is a twisted
homology equivalence. -/
theorem isTwistedHomologyEquivAt_sndRetraction [ContractibleSpace W] (w₀ : W) (x₀ : X) :
    IsTwistedHomologyEquivAt k (sndRetraction w₀ : C(W × X, W × X)) (w₀, x₀) := by
  intro A B φ hφ
  obtain ⟨Hs⟩ := nonempty_homotopy_id_const w₀
  have he : Function.Bijective (FundamentalGroup.map (sndRetraction w₀) (w₀, x₀)) :=
    ⟨fun a b hab => by
      rwa [fundamentalGroup_map_sndRetraction, fundamentalGroup_map_sndRetraction] at hab,
      fun b => ⟨b, fundamentalGroup_map_sndRetraction w₀ x₀ b⟩⟩
  have := Rep.isIso_twistedChainsMap _ he φ hφ (liftedSimplicesSndRetractionId w₀ x₀)
    (fun n => Function.bijective_id)
  exact HomologicalComplex.quasiIso_of_homotopy
    (Rep.twistedChainsMapHomotopy _ φ (liftedSimplicesSndRetractionHomotopy w₀ x₀ Hs))

/-- For a contractible space `W`, the inclusion `x ↦ (w, x)` of `X` in `W × X` is a twisted
homology equivalence. -/
theorem isTwistedHomologyEquivAt_sndInclusion [ContractibleSpace W] (w : W) (x₀ : X) :
    IsTwistedHomologyEquivAt k (sndInclusion w : C(X, W × X)) x₀ :=
  IsTwistedHomologyEquivAt.of_comp_of_comp (g := (ContinuousMap.snd : C(W × X, X)))
    (h := sndInclusion w) (isTwistedHomologyEquivAt_id x₀)
    (isTwistedHomologyEquivAt_sndRetraction w x₀)
    (bijective_fundamentalGroupSnd w x₀)
    (Function.bijective_iff_has_inverse.2 ⟨_, fundamentalGroupSnd_map_sndInclusion w x₀,
      fundamentalGroup_map_sndInclusion_fundamentalGroupSnd w x₀⟩)

/-- **Homotopic maps are twisted homology equivalences together.** -/
theorem IsTwistedHomologyEquivAt.of_homotopy {f g : C(X, Y)} (F : f.Homotopy g) {x₀ : X}
    (hf : IsTwistedHomologyEquivAt k f x₀) : IsTwistedHomologyEquivAt k g x₀ := by
  have e0 : f = F.toContinuousMap.comp (sndInclusion 0) :=
    ContinuousMap.ext fun x => (F.apply_zero x).symm
  have e1 : g = F.toContinuousMap.comp (sndInclusion 1) :=
    ContinuousMap.ext fun x => (F.apply_one x).symm
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  rw [e0] at hf
  have h0 : IsTwistedHomologyEquivAt k F.toContinuousMap (sndInclusion 0 x₀) :=
    hf.of_comp (isTwistedHomologyEquivAt_sndInclusion 0 x₀)
  have h1 : IsTwistedHomologyEquivAt k F.toContinuousMap (sndInclusion 1 x₀) :=
    h0.of_path ((PathConnectedSpace.somePath (0 : unitInterval) 1).prod (Path.refl x₀))
  rw [e1]
  exact h1.comp (isTwistedHomologyEquivAt_sndInclusion 1 x₀)

/-- A homotopy equivalence induces isomorphisms of fundamental groups. -/
lemma bijective_fundamentalGroup_map_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y)
    (x₀ : X) : Function.Bijective (FundamentalGroup.map e.toFun x₀) :=
  ⟨fun _ _ h => (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).functor.map_injective h,
    fun b => (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).functor.map_surjective b⟩

/-- **A homotopy equivalence is a twisted homology equivalence.** -/
theorem isTwistedHomologyEquivAt_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) (x₀ : X) :
    IsTwistedHomologyEquivAt k e.toFun x₀ := by
  obtain ⟨F⟩ := e.left_inv
  obtain ⟨G⟩ := e.right_inv
  exact IsTwistedHomologyEquivAt.of_comp_of_comp (g := e.invFun) (h := e.toFun)
    ((isTwistedHomologyEquivAt_id x₀).of_homotopy F.symm)
    ((isTwistedHomologyEquivAt_id (e.toFun x₀)).of_homotopy G.symm)
    (bijective_fundamentalGroup_map_homotopyEquiv e.symm (e.toFun x₀))
    (bijective_fundamentalGroup_map_homotopyEquiv e (e.invFun (e.toFun x₀)))

/-- For a contractible space `W`, the projection of `W × X` to `X` is a twisted homology
equivalence. -/
theorem isTwistedHomologyEquivAt_snd [ContractibleSpace W] (w : W) (x₀ : X) :
    IsTwistedHomologyEquivAt k (ContinuousMap.snd : C(W × X, X)) (w, x₀) :=
  IsTwistedHomologyEquivAt.of_comp (f := sndInclusion w) (isTwistedHomologyEquivAt_id x₀)
    (isTwistedHomologyEquivAt_sndInclusion w x₀)

variable (k)

/-- **Twisted homology is invariant under homotopy equivalences.**  For a homotopy equivalence
`e` from `X` to `Y` and a representation `A` of the fundamental group of `Y` at `e x₀`, the
twisted homology of `(X, x₀)` with coefficients in the pull-back of `A` along `e` is the twisted
homology of `(Y, e x₀)` with coefficients in `A`. -/
def homotopyEquivTwistedHomologyIso (e : ContinuousMap.HomotopyEquiv X Y) (x₀ : X)
    (A : Rep.{u} k (FundamentalGroup Y (e.toFun x₀))) (i : ℕ) :
    ((universalCoverChains k X x₀).coinvariantsTensorObj
        (Rep.res (FundamentalGroup.map e.toFun x₀) A)).homology i ≅
      ((universalCoverChains k Y (e.toFun x₀)).coinvariantsTensorObj A).homology i :=
  have : QuasiIso (pushTwistedChainsMap k e.toFun x₀ A) :=
    isTwistedHomologyEquivAt_homotopyEquiv e x₀ _ A (𝟙 _) Function.bijective_id
  isoOfQuasiIsoAt (pushTwistedChainsMap k e.toFun x₀ A) i

/-- **Twisted homology of a product with a contractible space.**  For a contractible space `W`
and a representation `A` of the fundamental group of `X` at `x₀`, the twisted homology of
`W × X` at `(w, x₀)` with coefficients in the pull-back of `A` along the projection is the
twisted homology of `(X, x₀)` with coefficients in `A`. -/
def sndTwistedHomologyIso [ContractibleSpace W] (w : W) (x₀ : X)
    (A : Rep.{u} k (FundamentalGroup X x₀)) (i : ℕ) :
    ((universalCoverChains k (W × X) (w, x₀)).coinvariantsTensorObj
        (Rep.res (fundamentalGroupSnd w x₀) A)).homology i ≅
      ((universalCoverChains k X x₀).coinvariantsTensorObj A).homology i :=
  have : QuasiIso (pushTwistedChainsMap k (ContinuousMap.snd : C(W × X, X)) (w, x₀) A) :=
    isTwistedHomologyEquivAt_snd w x₀ _ A (𝟙 _) Function.bijective_id
  isoOfQuasiIsoAt
    (pushTwistedChainsMap k (ContinuousMap.snd : C(W × X, X)) (w, x₀) A) i

end Equiv

end AlgebraicTopology
