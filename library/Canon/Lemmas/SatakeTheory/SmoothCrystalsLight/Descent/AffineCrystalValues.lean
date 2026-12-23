import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.AffineBridgeValues
import Canon.Lemmas.SatakeTheory.SmoothCrystalsLight.Descent.LiftedClassicalPoints
import Canon.Lemmas.SatakeTheory.SmoothCrystalsLight.Descent.PointTuples

/-!
# The crystal of a D-module at points of an affine open

Let `W` be an affine open of a smooth separated scheme with functions `R`. For two classical points
of `R`, maps of their spectra into `W` that pull functions back as the points, and a map of points
over a map of the classical points, the crystal is on global sections the map of fibres given by
Taylor expansion. The general points are compared with `algSpecPoint` by equations, so that the
kernel never unfolds the functor of points.

## Main results

* `SatakeTheory.SmoothCrystalsLight.topValue_crystalMap_algSpecPoint`;
* `SatakeTheory.SmoothCrystalsLight.topValue_crystalMap_liftMap`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TensorProduct DerivedGeometry
open DerivedGeometry.SmoothCrystals
open AlgebraicGeometry.Scheme (KFlatTuple GradedSection)
open AlgebraicGeometry.Scheme.Modules (pullbackSectionHom res)

namespace SatakeTheory.SmoothCrystalsLight

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra functionsModule Scheme.functionsAlgebraStructure

/-- The Taylor element of a map of points, written with generators, expands its composite. -/
theorem exists_taylor_expansion {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
    [∀ n, Module.Projective R (PrincipalParts k R n)] {z w : ClassicalPoint k R} (g : z ⟶ w) :
    ∃ (p : ℕ) (b : Fin p → w.alg) (Q : Fin p → operators k R R),
      taylor (g.toAlgHom.comp (IsScalarTower.toAlgHom k R z.alg)) g.finiteOrder =
          ∑ i, b i ⊗ₜ[R] Q i ∧
        ∀ r, g.toAlgHom (z.pt r) = ∑ i, b i * w.pt ((Q i).1 r) := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (R := R)
    (taylor (g.toAlgHom.comp (IsScalarTower.toAlgHom k R z.alg)) g.finiteOrder)
  have hsum : ∑ s ∈ S, s.1 ⊗ₜ[R] s.2 = ∑ i : Fin S.card,
      (S.equivFin.symm i).1.1 ⊗ₜ[R] (S.equivFin.symm i).1.2 := by
    rw [← Finset.sum_attach, ← Finset.univ_eq_attach, ← S.equivFin.symm.sum_comp]
  refine ⟨S.card, _, _, hS.trans hsum, fun r => ?_⟩
  refine (contract_taylor _ g.finiteOrder r).symm.trans ?_
  rw [hS.trans hsum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [contractOn_tmul, Algebra.smul_def, mul_comm]
  rfl

/-- The fibre map on the unit tensor, from generators of the Taylor element. -/
theorem fibreHom_one_tmul_eq_sum {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
    [∀ n, Module.Projective R (PrincipalParts k R n)] {z w : ClassicalPoint k R} (g : z ⟶ w)
    {p : ℕ} {b : Fin p → w.alg} {Q : Fin p → operators k R R}
    (hτ : taylor (g.toAlgHom.comp (IsScalarTower.toAlgHom k R z.alg)) g.finiteOrder =
      ∑ i, b i ⊗ₜ[R] Q i)
    {M N : ModuleCat.{u} (differentialOperators k R)} (u : M ⟶ N) (x : M) :
    fibreHom g u ((1 : z.alg) ⊗ₜ[R] x) =
      ∑ i, b i ⊗ₜ[R] u.hom (actionMap M (mulOperator_smul M) x (Q i)) := by
  rw [fibreHom_apply, transport_tmul, map_one, one_smul]
  change LinearMap.lTensor w.alg _ (LinearMap.lTensor w.alg _ (taylor _ _)) = _
  rw [hτ, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => rfl

/-- The whole spectrum of an algebra is an affine open. -/
theorem isAffineOpen_top_algSpec {k : Type u} [CommRing k] (A : CommAlgCat.{u} k) :
    IsAffineOpen (⊤ : ((algSpec (CommRingCat.of k)).obj (op A)).left.Opens) :=
  @isAffineOpen_top ((algSpec (CommRingCat.of k)).obj (op A)).left
    (isAffine_Spec (CommRingCat.of A))

variable {k : Type u} [Field k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

open DerivedGeometry.SmoothCrystals.CrystalPoint (crystalTop toPoint crystalMap transportedUnit)

section General

variable {Q : ObjectProperty (Over (Spec (CommRingCat.of k)))} {z : CrystalPoint P Q}

/-- A map out of the inverse images takes pullbacks of sections to the values of its composite
with the units. -/
theorem res_app_toPoint_comp [Subsingleton (Fin z.tuple.arity)]
    {C : KFlatTuple (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k))))}
    {W : z.tuple.base.obj.left.Opens} (hp : ⊤ ≤ z.point.left ⁻¹ᵁ W) (Φ : crystalTop z ⟶ C)
    (l : Fin C.arity) (hC : ⊤ ≤ (toPoint z ≫ Φ).base.left ⁻¹ᵁ W)
    (x : ∀ i, GradedSection ((forgetActionComplex z.tuple.base.obj).obj (z.tuple.complex i).obj) W)
    (n : ℤ) :
    ((C.complex l).obj.X n).res hC (((toPoint z ≫ Φ).map l).app W (fun a => x a.1) n) =
      KFlatTuple.topValue Φ l
        (fun i => ⟨(x i).1, pullbackSectionHom z.point.left _ hp (x i).2⟩) n := by
  have : Subsingleton (Fin (underlyingTuple z.tuple).arity) := ‹_›
  refine (congrArg (((C.complex l).obj.X n).res hC)
    (KFlatTuple.app_comp (toPoint z) Φ l W x n)).trans ?_
  refine ((Φ.map l).naturality (homOfLE hp) _ n).trans ?_
  refine congrArg (fun y => (Φ.map l).app ⊤ y n) (funext fun j => ?_)
  let := KFlatTuple.uniqueFiber j.1
  refine (congrArg (fun s => GradedSection.restrict (homOfLE hp) s)
    (Scheme.ComplexMultilinearMap.out_eq _ _ _
      (Fintype.sum_unique fun a : {i : Fin z.tuple.arity // some i = some j.1} =>
        (x a.1).1))).trans ?_
  exact congrArg (Sigma.mk (x j.1).1) (congrArg
    (fun y => res _ hp (Scheme.Modules.pullbackSec z.point.left _ W y))
    (GradedSection.component_self (x j.1)))

/-- A map into a tuple followed by the units takes sections to the pullbacks of its values. -/
theorem res_app_comp_toPoint {A : KFlatTuple (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k))))}
    [Subsingleton (Fin A.arity)] (f : A ⟶ underlyingTuple z.tuple) (j : Fin z.tuple.arity)
    (U : A.base.obj.left.Opens) (x : ∀ i, GradedSection (A.complex i).obj U) (n : ℤ)
    {V : z.source.obj.left.Opens} (h : V ≤ z.point.left ⁻¹ᵁ (f.base.left ⁻¹ᵁ U)) :
    res _ h (((f ≫ toPoint z).map j).app U (fun a => x a.1) n) =
      pullbackSectionHom z.point.left
        (((forgetActionComplex z.tuple.base.obj).obj (z.tuple.complex j).obj).X n) h
        ((f.map j).app U (fun a => x a.1) n) := by
  refine congrArg (res _ h) ((KFlatTuple.app_comp f (toPoint z) j U x n).trans
    (congrArg (Scheme.Modules.pullbackSec z.point.left _ (f.base.left ⁻¹ᵁ U)) ?_))
  change GradedSection.component ((f.map j).out U fun a => x a.1) n = _
  by_cases hd : ∑ a : {i : Fin A.arity // f.index i = some j}, (x a.1).1 = n
  · rw [Scheme.ComplexMultilinearMap.out_eq (f.map j) U _ hd]
    exact GradedSection.component_self _
  · exact (GradedSection.component_of_ne _ hd).trans ((f.map j).app_eq_zero U _ n hd).symm

variable [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom] {w : CrystalPoint P Q}

/-- The transported unit takes sections to the values of every expansion. -/
theorem res_app_transportedUnit_eq_sum (F : z ⟶ w) (j : Fin w.tuple.arity)
    [Unique {i : Fin z.tuple.arity // (underlyingHom F.tuple ≫ toPoint w).index i = some j}]
    {W : z.tuple.base.obj.left.Opens} (hW : IsAffineOpen W)
    (hS : IsAffineOpen (⊤ : w.source.obj.left.Opens))
    (hg : ⊤ ≤ (F.source ≫ z.point).left ⁻¹ᵁ W)
    (hh : ⊤ ≤ (w.point ≫ F.tuple.1.base).left ⁻¹ᵁ W) {N : ℕ}
    {c : Fin N → Γ(w.source.obj.left, ⊤)}
    {O : Fin N → operators k Γ(z.tuple.base.obj.left, W) Γ(z.tuple.base.obj.left, W)}
    (hexp : ∀ {ι : Type} [Fintype ι] [Unique ι],
      IsExpansion (pointMap (w.point ≫ F.tuple.1.base) W ⊤ hh)
        (fun r : ι → Γ(z.tuple.base.obj.left, W) =>
          ∏ a, pointMap (F.source ≫ z.point) W ⊤ hg (r a))
        c (fun i _ => O i))
    (x : ∀ i, GradedSection ((forgetActionComplex z.tuple.base.obj).obj (z.tuple.complex i).obj) W)
    (n : ℤ) :
    res _ hg (((transportedUnit F).map j).app W (fun a => x a.1) n) =
      ∑ i, c i • res _ hh (((underlyingHom F.tuple ≫ toPoint w).map j).app W
        (fun a => ⟨(x a.1).1, termOrbit hW (z.tuple.complex a.1).obj (x a.1).2 (O i)⟩) n) :=
  isTransport_transportComplex
    (K := fun i : {i : Fin z.tuple.arity //
      (underlyingHom F.tuple ≫ toPoint w).index i = some j} => (z.tuple.complex i.1).obj)
    F.close ((underlyingHom F.tuple ≫ toPoint w).map j) n W hW ⊤ hS hg hh _ (Fin N) _ _ hexp

/-- The same, with the values pulled back along the point. -/
private theorem res_app_transportedUnit_eq_sum_pullback [Subsingleton (Fin z.tuple.arity)]
    (F : z ⟶ w) (j : Fin w.tuple.arity)
    [Unique {i : Fin z.tuple.arity // (underlyingHom F.tuple ≫ toPoint w).index i = some j}]
    {W : z.tuple.base.obj.left.Opens} (hW : IsAffineOpen W)
    (hS : IsAffineOpen (⊤ : w.source.obj.left.Opens))
    (hg : ⊤ ≤ (F.source ≫ z.point).left ⁻¹ᵁ W)
    (hh : ⊤ ≤ (w.point ≫ F.tuple.1.base).left ⁻¹ᵁ W) {N : ℕ}
    {c : Fin N → Γ(w.source.obj.left, ⊤)}
    {O : Fin N → operators k Γ(z.tuple.base.obj.left, W) Γ(z.tuple.base.obj.left, W)}
    (hexp : ∀ {ι : Type} [Fintype ι] [Unique ι],
      IsExpansion (pointMap (w.point ≫ F.tuple.1.base) W ⊤ hh)
        (fun r : ι → Γ(z.tuple.base.obj.left, W) =>
          ∏ a, pointMap (F.source ≫ z.point) W ⊤ hg (r a))
        c (fun i _ => O i))
    (x : ∀ i, GradedSection ((forgetActionComplex z.tuple.base.obj).obj (z.tuple.complex i).obj) W)
    (n : ℤ) :
    res _ hg (((transportedUnit F).map j).app W (fun a => x a.1) n) =
      ∑ i, c i • pullbackSectionHom w.point.left
        (((forgetActionComplex w.tuple.base.obj).obj (w.tuple.complex j).obj).X n)
        (U := F.tuple.1.base.left ⁻¹ᵁ W) hh (((underlyingHom F.tuple).map j).app W
          (fun a => ⟨(x a.1).1, termOrbit hW (z.tuple.complex a.1).obj (x a.1).2 (O i)⟩) n) := by
  have : Subsingleton (Fin (underlyingTuple z.tuple).arity) := ‹_›
  refine (res_app_transportedUnit_eq_sum F j hW hS hg hh hexp x n).trans
    (Finset.sum_congr rfl fun i _ => congrArg (c i • ·) ?_)
  exact res_app_comp_toPoint (underlyingHom F.tuple) j W
    (fun a => ⟨(x a).1, termOrbit hW (z.tuple.complex a).obj (x a).2 (O i)⟩) n hh

end General

/-- A map from the spectrum of an algebra and a complex of D-modules, as a point of tuples. -/
abbrev algSpecPoint {X : P.FullSubcategory} {A : CommAlgCat.{u} k}
    (p : (algSpec (CommRingCat.of k)).obj (op A) ⟶ X.obj)
    (K : (isKFlatDModuleComplex X.obj).FullSubcategory) : CrystalPoint P (qcsSchemes k) :=
  ⟨DModuleTuple.singleObj X K,
    ⟨(algSpec (CommRingCat.of k)).obj (op A), quasicompactSeparated_algSpec _⟩, p⟩

variable {X : P.FullSubcategory} {W : X.obj.left.Opens} (hW : IsAffineOpen W)
  {z w : ClassicalPoint k Γ(X.obj.left, W)}
  {p : (algSpec (CommRingCat.of k)).obj (op z.alg) ⟶ X.obj}
  {q : (algSpec (CommRingCat.of k)).obj (op w.alg) ⟶ X.obj}
  {hp : ⊤ ≤ p.left ⁻¹ᵁ W} {hq : ⊤ ≤ q.left ⁻¹ᵁ W}
  {hpt : ∀ r, p.left.appLE W ⊤ hp r = pointFunctions z (z.pt r)}
  {hqt : ∀ r, q.left.appLE W ⊤ hq r = pointFunctions w (w.pt r)}
  {K L : (isKFlatDModuleComplex X.obj).FullSubcategory}

/-- The operators of the functions act on sections over the open as sections of the sheaf of
operators. -/
theorem sectionOrbit_openSections (N : DModule X.obj) (x : (openSections hW).obj N)
    (Q : operators k Γ(X.obj.left, W) Γ(X.obj.left, W)) :
    (show (openSections hW).obj N from sectionOrbit hW N.obj x Q) =
      actionMap ((openSections hW).obj N) (mulOperator_smul _) x Q := by
  have h : (openOperatorsEquiv hW).symm (toDifferentialOperator k _ Q) = sheafOperator hW Q :=
    eq_sheafOperator _ (congrArg Subtype.val ((openOperatorsEquiv hW).apply_symm_apply _))
  exact congrArg (fun v => operatorSMul N.obj v x) h.symm

/-- A map of complexes as a map of tuples of length one takes a section to its image. -/
theorem app_underlyingHom_singleMap (u : K ⟶ L) (m : ℤ)
    (y : Γ(((forgetActionComplex X.obj).obj K.obj).X m, W)) :
    ((underlyingHom (DModuleTuple.singleMap X u)).map (0 : Fin 1)).app W (fun _ => ⟨m, y⟩) m =
      (((forgetActionComplex X.obj).map u.hom).f m).app W y :=
  congrArg ((((underlyingKFlat X.obj).map u).hom.f m).app W) (GradedSection.component_self _)

variable [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom] [Algebra.Smooth k Γ(X.obj.left, W)]

omit [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom] [Algebra.Smooth k Γ(X.obj.left, W)] in
/-- Generators of the Taylor element of a map of points give an expansion in one variable. -/
theorem isExpansion_algSpec (φ : (algSpec (CommRingCat.of k)).obj (op w.alg) ⟶
      (algSpec (CommRingCat.of k)).obj (op z.alg)) (g : z ⟶ w)
    (hφ : ∀ a, φ.left.appTop (pointFunctions z a) = pointFunctions w (g.toAlgHom a))
    (hpt : ∀ r, p.left.appLE W ⊤ hp r = pointFunctions z (z.pt r))
    (hqt : ∀ r, q.left.appLE W ⊤ hq r = pointFunctions w (w.pt r))
    (hg : ⊤ ≤ (φ ≫ p).left ⁻¹ᵁ W) (hh : ⊤ ≤ (q ≫ 𝟙 X.obj).left ⁻¹ᵁ W)
    {N : ℕ} {b : Fin N → w.alg} {Q : Fin N → operators k Γ(X.obj.left, W) Γ(X.obj.left, W)}
    (hb : ∀ r, g.toAlgHom (z.pt r) = ∑ i, b i * w.pt ((Q i).1 r))
    {ι : Type} [Fintype ι] [Unique ι] :
    IsExpansion (pointMap (q ≫ 𝟙 X.obj) W ⊤ hh)
      (fun r : ι → Γ(X.obj.left, W) => ∏ a, pointMap (φ ≫ p) W ⊤ hg (r a))
      (fun i => pointScalar w (b i)) (fun i _ => Q i) := by
  have htarget : ∀ r, pointMap (q ≫ 𝟙 X.obj) W ⊤ hh r = pointFunctions w (w.pt r) := fun r => by
    have e : pointMap (q ≫ 𝟙 X.obj) W ⊤ hh = pointMap q W ⊤ hq := by
      simp only [Category.comp_id]
    exact (congrArg (fun φ : Γ(X.obj.left, W) →ₐ[k] _ => φ r) e).trans (hqt r)
  have hsource : ∀ r, pointMap (φ ≫ p) W ⊤ hg r = pointFunctions w (g.toAlgHom (z.pt r)) :=
    fun r => by
      refine (congr($(Scheme.Hom.appLE_comp_appLE φ.left p.left W ⊤ ⊤ hp le_rfl) r)).symm.trans ?_
      refine (congrArg (φ.left.appLE ⊤ ⊤ le_rfl) (hpt r)).trans ?_
      exact (congr($(Scheme.Hom.app_eq_appLE (f := φ.left) (U := ⊤))
        (pointFunctions z (z.pt r)))).symm.trans (hφ _)
  intro r
  refine (Fintype.prod_unique _).trans ((hsource _).trans
    ((congrArg _ (hb _)).trans ((map_sum (pointFunctions w) _ _).trans ?_)))
  exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).trans (congrArg (_ * ·)
    ((Fintype.prod_unique fun a : ι => pointMap (q ≫ 𝟙 X.obj) W ⊤ hh ((Q i).1 (r a))).trans
      (htarget _)).symm)

omit [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom] [Algebra.Smooth k Γ(X.obj.left, W)] in
/-- An open that holds the image of a map holds that of its composite with the identity. -/
private theorem top_le_preimage_comp_id {Y X : Over (Spec (CommRingCat.of k))} {f : Y ⟶ X}
    {W : X.left.Opens} (h : ⊤ ≤ f.left ⁻¹ᵁ W) : ⊤ ≤ (f ≫ 𝟙 X).left ⁻¹ᵁ W := by
  rwa [Category.comp_id]

omit [Algebra.Smooth k Γ(X.obj.left, W)] in
/-- The transported unit takes a section to the pullbacks of the images of its expansion. -/
private theorem res_app_transportedUnit_eq_sum_map (F : algSpecPoint p K ⟶ algSpecPoint q L)
    (u : K ⟶ L) (hu : F.tuple = DModuleTuple.singleMap X u) (g : z ⟶ w)
    (hφ : ∀ a, F.source.left.appTop (pointFunctions z a) = pointFunctions w (g.toAlgHom a))
    (hpt : ∀ r, p.left.appLE W ⊤ hp r = pointFunctions z (z.pt r))
    (hqt : ∀ r, q.left.appLE W ⊤ hq r = pointFunctions w (w.pt r)) (m : ℤ)
    (hg : ⊤ ≤ (F.source ≫ p).left ⁻¹ᵁ W)
    {N : ℕ} {b : Fin N → w.alg} {Q : Fin N → operators k Γ(X.obj.left, W) Γ(X.obj.left, W)}
    (hb : ∀ r, g.toAlgHom (z.pt r) = ∑ i, b i * w.pt ((Q i).1 r))
    (x : ((openSectionsComplex hW).obj K).X m) :
    ((((Scheme.Modules.pullback q.left).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((forgetActionComplex X.obj).obj L.obj)).X m).res hg
        (((CrystalPoint.transportedUnit F).map (0 : Fin 1)).app W (fun _ => ⟨m, x⟩) m) =
      ∑ i, (pointScalar w (b i) : Γ(((algSpec (CommRingCat.of k)).obj (op w.alg)).left, ⊤)) •
        pullbackSectionHom q.left (((forgetActionComplex X.obj).obj L.obj).X m) hq
        ((((forgetActionComplex X.obj).map u.hom).f m).app W (termOrbit hW K.obj x (Q i))) := by
  have hh : ⊤ ≤ (q ≫ 𝟙 X.obj).left ⁻¹ᵁ W := top_le_preimage_comp_id hq
  obtain ⟨T, φ, hclose⟩ := F
  obtain rfl : T = DModuleTuple.singleMap X u := hu
  let Ψ := underlyingHom (DModuleTuple.singleMap X u) ≫ CrystalPoint.toPoint (algSpecPoint q L)
  let : Unique {i : Fin 1 // Ψ.index i = some (0 : Fin 1)} :=
    { default := ⟨0, rfl⟩, uniq := fun a => Subtype.ext (Subsingleton.elim _ _) }
  have : Subsingleton (Fin (algSpecPoint p K).tuple.arity) := (inferInstance : Subsingleton (Fin 1))
  refine (res_app_transportedUnit_eq_sum_pullback
    (⟨DModuleTuple.singleMap X u, φ, hclose⟩ : algSpecPoint p K ⟶ algSpecPoint q L) (0 : Fin 1) hW
    (isAffineOpen_top_algSpec w.alg) hg hh (c := fun i => pointScalar w (b i)) (O := Q)
    (fun {_} _ _ => isExpansion_algSpec φ g hφ hpt hqt hg hh hb) (fun _ => ⟨m, x⟩) m).trans ?_
  exact Finset.sum_congr rfl fun i _ => congrArg (pointScalar w (b i) • ·)
    (congrArg (pullbackSectionHom q.left _ hq)
      (app_underlyingHom_singleMap u m (termOrbit hW K.obj x (Q i))))

set_option maxHeartbeats 400000 in -- unifying the instances of smoothness is slow
/-- The transported unit takes a section to the transport of its image. -/
theorem res_app_transportedUnit (F : algSpecPoint p K ⟶ algSpecPoint q L) (u : K ⟶ L)
    (hu : F.tuple = DModuleTuple.singleMap X u) (g : z ⟶ w)
    (hφ : ∀ a, F.source.left.appTop (pointFunctions z a) = pointFunctions w (g.toAlgHom a))
    (hpt : ∀ r, p.left.appLE W ⊤ hp r = pointFunctions z (z.pt r)) (m : ℤ)
    (hg : ⊤ ≤ (F.source ≫ p).left ⁻¹ᵁ W) (x : ((openSectionsComplex hW).obj K).X m) :
    ((((Scheme.Modules.pullback q.left).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((forgetActionComplex X.obj).obj L.obj)).X m).res hg
        (((CrystalPoint.transportedUnit F).map (0 : Fin 1)).app W (fun _ => ⟨m, x⟩) m) =
      pointSections hW w q hq hqt L m (fibreMap g ((openSectionsComplex hW).map u) m
        ((1 : z.alg) ⊗ₜ[Γ(X.obj.left, W)] x)) := by
  obtain ⟨N, b, Q, hτ, hb⟩ := exists_taylor_expansion g
  refine (res_app_transportedUnit_eq_sum_map hW F u hu g hφ hpt hqt m hg hb x).trans ?_
  refine Eq.trans ?_ (congrArg (pointSections hW w q hq hqt L m)
    (fibreHom_one_tmul_eq_sum g hτ (((openSectionsComplex hW).map u).f m) x)).symm
  refine Eq.trans ?_ (map_sum (pointSections hW w q hq hqt L m) _ _).symm
  refine Finset.sum_congr rfl fun i _ => Eq.trans ?_
    (moduleSectionsAddHom_tmul hW w q hq hqt (((fromKFlat X.obj).obj L).X m) (b i)
      ((((openSectionsComplex hW).map u).f m).hom
        (actionMap (((openSectionsComplex hW).obj K).X m) (mulOperator_smul _) x (Q i)))).symm
  refine congrArg (pointScalar w (b i) • ·) ?_
  exact congrArg (fun y => pulledSection hW w q hq _
    ((((openSectionsComplex hW).map u).f m).hom y))
      (sectionOrbit_openSections hW (((fromKFlat X.obj).obj K).X m) x (Q i))

/-- **The crystal is given by transport.** On global sections the map of inverse images of a map
of points in an affine open is the map of fibres. -/
theorem topValue_crystalMap_algSpecPoint (F : algSpecPoint p K ⟶ algSpecPoint q L) (u : K ⟶ L)
    (hu : F.tuple = DModuleTuple.singleMap X u) (g : z ⟶ w)
    (hφ : ∀ a, F.source.left.appTop (pointFunctions z a) = pointFunctions w (g.toAlgHom a))
    (m : ℤ) (t : (fibreComplex z ((openSectionsComplex hW).obj K)).X m) :
    KFlatTuple.topValue (CrystalPoint.crystalMap F) (0 : Fin 1)
        (fun _ => ⟨m, pointSections hW z p hp hpt K m t⟩) m =
      pointSections hW w q hq hqt L m (fibreMap g ((openSectionsComplex hW).map u) m t) := by
  let Φ := CrystalPoint.crystalMap F
  let A := (CrystalPoint.crystalTop (algSpecPoint p K)).complex
  let y₀ : ∀ i, GradedSection (A i).obj ⊤ := fun _ => ⟨m, 0⟩
  have hi : Φ.index (0 : Fin 1) = some (0 : Fin 1) :=
    (congrFun (CrystalPoint.crystalMap_index F) (0 : Fin 1)).trans
      (congrArg (fun T : DModuleTuple.singleObj X K ⟶ DModuleTuple.singleObj X L =>
        T.1.index (0 : Fin 1)) hu)
  have hupd : ∀ v, (fun _ => ⟨m, v⟩ : ∀ i, GradedSection (A i).obj ⊤) =
      Function.update y₀ (0 : Fin 1) ⟨m, v⟩ := fun v => funext fun i => by
    obtain rfl : i = (0 : Fin 1) := Fin.fin_one_eq_zero i
    exact (Function.update_self (0 : Fin 1) _ y₀).symm
  let val : pulledModule z p (((fromKFlat X.obj).obj K).X m) →+
      pulledModule w q (((fromKFlat X.obj).obj L).X m) :=
    AddMonoidHom.mk' (fun v => KFlatTuple.topValue Φ (0 : Fin 1) (fun _ => ⟨m, v⟩) m) fun v v' => by
      simp only [hupd]
      exact KFlatTuple.topValue_add Φ (0 : Fin 1) hi y₀ m v v' m
  have hlin : ∀ (a : z.alg) v, val (pointScalar z a • v) =
      pointScalar w (g.toAlgHom a) • val v := fun a v => by
    refine (congrArg (fun y => KFlatTuple.topValue Φ (0 : Fin 1) y m) (hupd _)).trans ?_
    refine (KFlatTuple.topValue_smul Φ (0 : Fin 1) hi y₀ m _ _ m).trans ?_
    exact congrArg₂ (fun (c : Γ(((algSpec (CommRingCat.of k)).obj (op w.alg)).left, ⊤))
        (t : pulledModule w q (((fromKFlat X.obj).obj L).X m)) => c • t)
      ((congrArg (fun b : (algSpec (CommRingCat.of k)).obj (op w.alg) ⟶
        (algSpec (CommRingCat.of k)).obj (op z.alg) => b.left.appTop (pointFunctions z a))
        (CrystalPoint.crystalMap_base F)).trans (hφ a))
      (congrArg (fun y => KFlatTuple.topValue Φ (0 : Fin 1) y m) (hupd _)).symm
  have hunit : ∀ x, val (pulledSection hW z p hp _ x) = pointSections hW w q hq hqt L m
      (fibreMap g ((openSectionsComplex hW).map u) m ((1 : z.alg) ⊗ₜ[Γ(X.obj.left, W)] x)) := by
    intro x
    have key : ∀ Ψ : underlyingTuple (algSpecPoint p K).tuple ⟶
        CrystalPoint.crystalTop (algSpecPoint q L), Ψ = CrystalPoint.transportedUnit F →
        ∀ h : ⊤ ≤ Ψ.base.left ⁻¹ᵁ W, res _ h ((Ψ.map (0 : Fin 1)).app W (fun _ => ⟨m, x⟩) m) =
          pointSections hW w q hq hqt L m (fibreMap g ((openSectionsComplex hW).map u) m
            ((1 : z.alg) ⊗ₜ[Γ(X.obj.left, W)] x)) := by
      rintro _ rfl h
      exact res_app_transportedUnit hW F u hu g hφ hpt m h x
    have hC : ⊤ ≤ (CrystalPoint.toPoint (algSpecPoint p K) ≫ Φ).base.left ⁻¹ᵁ W :=
      fun y _ => hp (show Φ.base.left.base y ∈ ⊤ from trivial)
    have : Subsingleton (Fin (algSpecPoint p K).tuple.arity) :=
      (inferInstance : Subsingleton (Fin 1))
    exact (res_app_toPoint_comp hp Φ (0 : Fin 1) hC (fun _ => ⟨m, x⟩) m).symm.trans
      (key _ (CrystalPoint.toPoint_crystalMap F) hC)
  let G := pointSections hW z p hp hpt K m
  let G' := pointSections hW w q hq hqt L m
  let H := fibreMap g ((openSectionsComplex hW).map u) m
  change val (G t) = G' (H t)
  induction t using TensorProduct.induction_on with
  | zero =>
    exact ((congrArg val (map_zero G)).trans (map_zero val)).trans
      ((congrArg G' (map_zero H)).trans (map_zero G')).symm
  | add s t hs ht =>
    exact (congrArg val (map_add G s t)).trans ((map_add val _ _).trans
      ((congrArg₂ (· + ·) hs ht).trans
        ((congrArg G' (map_add H s t)).trans (map_add G' _ _)).symm))
  | tmul a x =>
    have h₁ : val (G (a ⊗ₜ[Γ(X.obj.left, W)] x)) =
        pointScalar w (g.toAlgHom a) • val (pulledSection hW z p hp _ x) :=
      (congrArg val (moduleSectionsAddHom_tmul hW z p hp hpt _ a x)).trans (hlin a _)
    have h₃ : H (a ⊗ₜ[Γ(X.obj.left, W)] x) = g.toAlgHom a •
        H ((1 : z.alg) ⊗ₜ[Γ(X.obj.left, W)] x) :=
      (congrArg H ((TensorProduct.smul_tmul' a (1 : z.alg) x).trans
        (congrArg (· ⊗ₜ[Γ(X.obj.left, W)] x)
          ((smul_eq_mul a (1 : z.alg)).trans (mul_one a))))).symm.trans
        (LinearMap.map_smulₛₗ H a _)
    exact h₁.trans ((congrArg (_ • ·) (hunit x)).trans
      ((LinearMap.map_smulₛₗ G' (g.toAlgHom a) _).symm.trans (congrArg G' h₃.symm)))

/-- The same, with the two points written in any form. -/
theorem topValue_crystalMap_of_eq {z' w' : CrystalPoint P (qcsSchemes k)}
    (ez : z' = algSpecPoint p K) (ew : w' = algSpecPoint q L) (F : z' ⟶ w') (u : K ⟶ L)
    (hu : HEq F.tuple (DModuleTuple.singleMap X u)) (g : z ⟶ w)
    (φ : (algSpec (CommRingCat.of k)).obj (op w.alg) ⟶ (algSpec (CommRingCat.of k)).obj (op z.alg))
    (hF : HEq F.source φ)
    (hφ : ∀ a, φ.left.appTop (pointFunctions z a) = pointFunctions w (g.toAlgHom a))
    (m : ℤ) (t : (fibreComplex z ((openSectionsComplex hW).obj K)).X m)
    (j : Fin w'.tuple.arity) (hj : HEq j (0 : Fin 1))
    (y : ∀ i, GradedSection ((CrystalPoint.crystalTop z').complex i).obj ⊤)
    (hy : HEq y ((fun _ => ⟨m, pointSections hW z p hp hpt K m t⟩) :
      ∀ i, GradedSection ((CrystalPoint.crystalTop (algSpecPoint p K)).complex i).obj ⊤))
    (r : Γ(((CrystalPoint.crystalTop w').complex j).obj.X m, ⊤))
    (hr : HEq r (pointSections hW w q hq hqt L m
      (fibreMap g ((openSectionsComplex hW).map u) m t))) :
    KFlatTuple.topValue (CrystalPoint.crystalMap F) j y m = r := by
  subst ez ew
  cases hj
  cases hy
  cases hr
  exact topValue_crystalMap_algSpecPoint hW F u (eq_of_heq hu) g (eq_of_heq hF ▸ hφ) m t

/-- At the chosen lifts of points of the functions, the crystal is the map of fibres. -/
theorem topValue_crystalMap_liftMap
    {x y : (finiteTypePoints k Γ(X.obj.left, W)).FullSubcategory ×
      (isKFlatDModuleComplex X.obj).FullSubcategory} (f : x ⟶ y) (m : ℤ)
    (t : (fibreComplex (liftedPoint hW x.1) ((openSectionsComplex hW).obj x.2)).X m) :
    KFlatTuple.topValue (CrystalPoint.crystalMap ((ReductionPoint.crystalPoint X).map
        (((toLandsIn hW ⋙ (ReductionPoint.landsIn W).ι).map f.1, f.2) :
          ((((toLandsIn hW).obj x.1).obj, x.2) : ReductionPoint X.obj × _) ⟶
            (((toLandsIn hW).obj y.1).obj, y.2))))
        (0 : Fin 1)
        (fun _ => ⟨m, pointSections hW (liftedPoint hW x.1) (liftMap hW x.1)
          (top_le_preimage_liftMap hW x.1) (appLE_liftMap hW x.1) x.2 m t⟩) m =
      pointSections hW (liftedPoint hW y.1) (liftMap hW y.1)
        (top_le_preimage_liftMap hW y.1) (appLE_liftMap hW y.1) y.2 m
        (fibreMap ((liftedPoints hW).map f.1) ((openSectionsComplex hW).map f.2) m t) :=
  topValue_crystalMap_of_eq hW (z := liftedPoint hW x.1) (w := liftedPoint hW y.1)
    (p := liftMap hW x.1) (q := liftMap hW y.1) (K := x.2) (L := y.2)
    (hp := top_le_preimage_liftMap hW x.1) (hq := top_le_preimage_liftMap hW y.1)
    (hpt := appLE_liftMap hW x.1) (hqt := appLE_liftMap hW y.1)
    (z' := (ReductionPoint.crystalPoint X).obj
      ((((toLandsIn hW).obj x.1).obj, x.2) : ReductionPoint X.obj × _))
    (w' := (ReductionPoint.crystalPoint X).obj
      ((((toLandsIn hW).obj y.1).obj, y.2) : ReductionPoint X.obj × _))
    rfl rfl _ f.2 HEq.rfl ((liftedPoints hW).map f.1) _ HEq.rfl
    (fun a => (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom ((liftedPoints hW).map f.1).toAlgHom.toRingHom)) a).symm) m t _ HEq.rfl _
    HEq.rfl _ HEq.rfl

end SatakeTheory.SmoothCrystalsLight

end
