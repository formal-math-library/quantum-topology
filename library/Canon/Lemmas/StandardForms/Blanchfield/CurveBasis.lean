/-
Bases of the first homology by closed curves, for spaces with several components.
-/
import Canon.Lemmas.FundamentalGroup.LoopBasis
import Canon.Lemmas.SingularHomology.PairAdditivity
import Canon.Lemmas.StandardForms.Blanchfield.CurveClass

/-!
# Curves that form a basis of the first homology

The first homology of a space with open path components is the sum of that of the components, and
the first homology of a component is the abelianised fundamental group.

## Main results

* `StandardForms.Blanchfield.exists_basis_sigma`: bases of the pieces form a basis of the whole.
* `StandardForms.Blanchfield.exists_basis_curveClass`: curves whose classes form a basis.
-/

open CategoryTheory AlgebraicTopology Set Topology

noncomputable section

namespace StandardForms.Blanchfield

/-- Bases of the summands form a basis of a direct sum. -/
theorem exists_basis_of_bijective_toModule {R ι N : Type*} [Ring R] [DecidableEq ι] {M : ι → Type*}
    [∀ c, AddCommGroup (M c)] [∀ c, Module R (M c)] [AddCommGroup N] [Module R N]
    {φ : ∀ c, M c →ₗ[R] N} (hφ : Function.Bijective (DirectSum.toModule R ι N φ))
    {κ : ι → Type*} (b : ∀ c, Module.Basis (κ c) R (M c)) :
    ∃ d : Module.Basis (Σ c, κ c) R N, ∀ c i, d ⟨c, i⟩ = φ c (b c i) := by
  classical
  refine ⟨Module.Basis.map (DFinsupp.basis b) (LinearEquiv.ofBijective _ hφ), fun c i => ?_⟩
  have hD : DFinsupp.basis b ⟨c, i⟩ = DFinsupp.single c (b c i) := by
    refine Module.Basis.apply_eq_iff.2 ?_
    refine (sigmaFinsuppLequivDFinsupp (N := R) R).injective ?_
    refine Eq.trans ?_ (sigmaFinsuppEquivDFinsupp_single _ _).symm
    simp [DFinsupp.basis]
  rw [Module.Basis.map_apply, hD]
  exact DirectSum.toModule_lof R c (b c i)

variable {X : Type} [TopologicalSpace X]

/-- Bases of the first homology of disjoint open pieces form a basis of that of the whole space. -/
theorem exists_basis_sigma {ι : Type*} {W : ι → Set X} (hopen : ∀ c, IsOpen (W c))
    (hdisj : Pairwise (Function.onFun Disjoint W)) (huniv : ⋃ c, W c = univ) {κ : ι → Type*}
    (b : ∀ c, Module.Basis (κ c) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (W c)))) :
    ∃ d : Module.Basis (Σ c, κ c) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of X)), ∀ c i, d ⟨c, i⟩ =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(W c, X)))).hom (b c i) := by
  classical
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  let e : ↥(⋃ c, W c) ≃ₜ X := (Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ X)
  let J : H.obj (TopCat.of ↥(⋃ c, W c)) ≃ₗ[ℤ] H.obj (TopCat.of X) :=
    (H.mapIso (TopCat.isoOfHomeo e)).toLinearEquiv
  obtain ⟨D, hD⟩ := exists_basis_of_bijective_toModule (bijective_toModule_homologyMap_iUnion ℤ W
    hdisj (fun c => ⟨W c, hopen c, inter_eq_left.2 (subset_iUnion W c)⟩) 1) b
  refine ⟨D.map J, fun c i => ?_⟩
  refine (Module.Basis.map_apply D J ⟨c, i⟩).trans ((congrArg J (hD c i)).trans ?_)
  have h := H.map_comp (TopCat.ofHom (restrictPair (ContinuousMap.id X)
    (SingularHomology.mapsTo_id_iUnion W c))) (TopCat.ofHom (e : C(↥(⋃ c, W c), X)))
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (b c i)).symm

/-- A path-connected, open and closed piece `W` of a space: a basis of the abelianised fundamental
group at a point of `W` by classes of curves gives a basis of the first homology of `W` that
consists of the classes of the curves. -/
theorem exists_basis_piece {W : Set X} (hW : IsClopen W) [PathConnectedSpace W] (x₀ : W)
    {κ : Type*} (a : κ → C(Circle, X))
    (b : Module.Basis κ ℤ (Additive (Abelianization (FundamentalGroup X x₀))))
    (hb : ∀ i, ∃ g : FundamentalGroup X x₀, FundamentalGroup.RepresentsLoop g (a i) ∧
      b i = Additive.ofMul (Abelianization.of g)) :
    ∃ B : Module.Basis κ ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of W)), ∀ i,
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(W, X)))).hom (B i) =
          curveClass (a i) := by
  let M : FundamentalGroup W x₀ ≃* FundamentalGroup X x₀ :=
    MulEquiv.ofBijective _ (FundamentalGroup.map_subtypeVal_bijective_of_isClopen hW x₀)
  let η := Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) x₀
  let e := (MulEquiv.toAdditive M.abelianizationCongr).symm.trans η
  refine ⟨b.map e.toIntLinearEquiv, fun i => ?_⟩
  obtain ⟨g, hg, hbg⟩ := hb i
  obtain ⟨g', rfl⟩ := M.surjective g
  have h1 : e (b i) = Hurewicz.loopClass (coeffEquiv.{0} ℤ) x₀ (Additive.ofMul g') := by
    rw [hbg]
    refine (congrArg η ((AddEquiv.symm_apply_eq _).2 ?_)).trans
      (Hurewicz.hurewiczAddEquiv_apply (coeffEquiv.{0} ℤ) x₀ g')
    simp
  rw [Module.Basis.map_apply]
  refine (congrArg _ h1).trans ((Hurewicz.loopClass_map _ _ _ _).trans ?_)
  rw [curveClass_eq]
  exact (cycleClass_loopChain hg).symm

/-- **Curves that form a basis of the first homology.**  Let the path components of `X` be open, and
let `a i` be closed curves of `X` such that at every point `x₀` the classes of those that can be
joined to `x₀` form a basis of the abelianised fundamental group.  Then the classes of all the
curves form a basis of the first homology of `X`. -/
theorem exists_basis_curveClass (hX : ∀ x : X, IsOpen (pathComponent x)) {ι : Type*}
    (a : ι → C(Circle, X))
    (hb : ∀ x₀ : X, ∃ b : Module.Basis {i // Joined x₀ (a i 1)} ℤ
        (Additive (Abelianization (FundamentalGroup X x₀))),
      ∀ i, ∃ g : FundamentalGroup X x₀, FundamentalGroup.RepresentsLoop g (a i.1) ∧
        b i = Additive.ofMul (Abelianization.of g)) :
    ∃ d : Module.Basis ι ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of X)), ∀ i, d i = curveClass (a i) := by
  let x : ZerothHomotopy X → X := Quotient.out
  have hx : ∀ y : X, Joined (x (Quotient.mk (pathSetoid X) y)) y := fun y =>
    Quotient.exact (s := pathSetoid X) (Quotient.out_eq (Quotient.mk (pathSetoid X) y))
  let W : ZerothHomotopy X → Set X := fun c => pathComponent (x c)
  have hdisj : _root_.Pairwise (Function.onFun Disjoint W) := fun c c' hcc => disjoint_left.2
    fun y hy hy' => hcc (by
      have h : Joined (x c) (x c') := hy.trans (Joined.symm hy')
      rw [← Quotient.out_eq c, ← Quotient.out_eq c']
      exact Quotient.sound h)
  have huniv : ⋃ c, W c = univ := eq_univ_of_forall fun y => mem_iUnion.2 ⟨_, hx y⟩
  have hclopen : ∀ c, IsClopen (W c) := fun c => ⟨⟨by
    have h : (W c)ᶜ = ⋃ c' : {c' // c' ≠ c}, W c' := by
      ext y
      refine ⟨fun hy => ?_, fun hy hy' => ?_⟩
      · obtain ⟨c', hc'⟩ := mem_iUnion.1 (huniv ▸ mem_univ y)
        exact mem_iUnion.2 ⟨⟨c', fun h => hy (h ▸ hc')⟩, hc'⟩
      · obtain ⟨⟨c', hc'⟩, hyc⟩ := mem_iUnion.1 hy
        exact disjoint_left.1 (hdisj hc') hyc hy'
    rw [h]
    exact isOpen_iUnion fun c' => hX _⟩, hX _⟩
  have hpc : ∀ c, PathConnectedSpace (W c) := fun c =>
    isPathConnected_iff_pathConnectedSpace.1 isPathConnected_pathComponent
  choose b hb' using hb
  choose B hB using fun c => exists_basis_piece (hclopen c) ⟨x c, mem_pathComponent_self _⟩
    (fun i => a i.1) (b (x c)) (hb' (x c))
  obtain ⟨d, hd⟩ := exists_basis_sigma (fun c => hX _) hdisj huniv B
  let E : (Σ c, {i // Joined (x c) (a i 1)}) ≃ ι := Equiv.ofBijective (fun p => p.2.1)
    ⟨by
      rintro ⟨c, i, hi⟩ ⟨c', i', hi'⟩ (rfl : i = i')
      obtain rfl : c = c' := by
        rw [← Quotient.out_eq c, ← Quotient.out_eq c']
        exact Quotient.sound (hi.trans hi'.symm)
      rfl, fun i => ⟨⟨_, i, hx _⟩, rfl⟩⟩
  refine ⟨d.reindex E, fun i => ?_⟩
  obtain ⟨⟨c, i⟩, rfl⟩ := E.surjective i
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, hd, hB]
  rfl

/-- A homeomorphism carries a basis of classes of curves to the basis of their images. -/
theorem exists_basis_curveClass_comp {Y : Type} [TopologicalSpace Y] (e : X ≃ₜ Y) {ι : Type*}
    {a : ι → C(Circle, X)}
    {d : Module.Basis ι ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of X))} (hd : ∀ i, d i = curveClass (a i)) :
    ∃ d' : Module.Basis ι ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of Y)), ∀ i, d' i = curveClass ((e : C(X, Y)).comp (a i)) := by
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  refine ⟨d.map (H.mapIso (TopCat.isoOfHomeo e)).toLinearEquiv, fun i => ?_⟩
  rw [Module.Basis.map_apply, hd, ← homologyMap_curveClass]
  rfl

end StandardForms.Blanchfield
