import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.CanonicalRoots
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.CutTransport

/-!
# Roots with vectors of square one

For a commutative group let the roots of the runs of a chain on discs have vectors whose squares
have scalar one.  Then the unit roots of the chain map to its roots.  If the vectors are natural,
classes at the chains are those at the chains with the unit roots.

## Main definitions and results

* `SatakeTheory.Tori.IsUnitVector`: vectors of square one.
* `SatakeTheory.Tori.ofUnitVectors`: the map from the unit roots.
* `SatakeTheory.Tori.pullbackClass_eq_unitRoots`: the comparison of classes.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
open SatakeTheory.OneLabel (chainsOver)
open SatakeTheory.LocalHecke (localFibre)
open scoped TensorProduct

namespace SatakeTheory.Tori

/-- A vector whose square goes to one generates an invertible module. -/
theorem span_eq_top_of_square {R : Type u} [CommRing R] {M N : ModuleCat.{u} R}
    [Module.Invertible R M] {s : N →ₗ[R] R} {q : M ⊗[R] M →ₗ[R] N} {m : M}
    (h : s (q (m ⊗ₜ m)) = 1) : Submodule.span R {m} = ⊤ := by
  let g : M →ₗ[R] R := s ∘ₗ q ∘ₗ (TensorProduct.mk R M M).flip m
  have hg (a : R) : g (a • m) = a := by
    rw [map_smul]
    exact (congrArg (a • ·) h).trans (mul_one a)
  have hb := Module.Invertible.bijective_of_surjective (f := g) fun a => ⟨a • m, hg a⟩
  exact top_unique fun x _ => Submodule.mem_span_singleton.2 ⟨g x, hb.1 (hg _)⟩

theorem apply_square_smul {R : Type u} [CommRing R] {M N : ModuleCat.{u} R} {s : N →ₗ[R] R}
    {q : M ⊗[R] M →ₗ[R] N} {m : M} (h : s (q (m ⊗ₜ m)) = 1) (a b : R) :
    s (q ((a • m) ⊗ₜ (b • m))) = a * b := by
  rw [TensorProduct.smul_tmul_smul, map_smul, map_smul, h, smul_eq_mul, mul_one]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Coalgebra.IsCocomm k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)
  {A : RootedChainPoint.{u, w} k H X}

/-- A vector of the root of a run whose square has scalar one. -/
def IsUnitVector {D : RootSet A.chain.operation} (m : A.root D) : Prop :=
  runScalar A.chain D (A.square D (m ⊗ₜ m)) = 1

variable {D : RootSet A.chain.operation} {m : A.root D}

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- It generates the root. -/
theorem IsUnitVector.span_eq_top (h : IsUnitVector m) : Submodule.span A.chain.algebra {m} = ⊤ := by
  have := A.invertible D
  unfold IsUnitVector at h
  with_reducible exact span_eq_top_of_square h

/-- The multiples of a vector. -/
def vectorMultiples (m : A.root D) :
    ModuleCat.of A.chain.algebra A.chain.algebra →ₛₗ[(ChainPoint.Hom.id A.chain).map.hom.toRingHom]
      A.root D where
  toFun := fun a : A.chain.algebra => a • m
  map_add' _ _ := add_smul _ _ _
  map_smul' _ _ := mul_smul _ _ _

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
theorem span_vectorMultiples (h : IsUnitVector m) :
    Submodule.span A.chain.algebra (Set.range (vectorMultiples m)) = ⊤ :=
  top_unique (h.span_eq_top.ge.trans (Submodule.span_mono (Set.singleton_subset_iff.2
    ⟨(1 : A.chain.algebra), one_smul _ m⟩)))

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
theorem runScalar_square_vectorMultiples (h : IsUnitVector m) (a b : A.chain.algebra) :
    runScalar A.chain D (A.square D (vectorMultiples m a ⊗ₜ vectorMultiples m b)) = a * b := by
  unfold IsUnitVector at h
  change runScalar A.chain D (A.square D ((a • m) ⊗ₜ (b • m))) = a * b
  with_reducible exact apply_square_smul h a b

theorem isRootSquare_vectorMultiples {E : RootSet A.chain.operation} (h : IsUnitVector m)
    (hE : RootSet.IsComap (ChainPoint.Hom.id A.chain).operation E D) :
    ∀ x y, ChainPoint.IsRunPushed (ChainPoint.Hom.id A.chain) hE (unitSquare hH A.chain E (x ⊗ₜ y))
      (A.square D (vectorMultiples m x ⊗ₜ vectorMultiples m y)) := fun x y => by
  obtain ⟨p, -, hp⟩ := LanglandsTheory.exists_runPushMap hH (ChainPoint.Hom.id A.chain) hE
  refine (hp _ _).2 ((runScalar_bijective hH D).1 ?_)
  rw [runScalar_of_isRunPushed hH (ChainPoint.Hom.id A.chain) hE ((hp _ _).2 rfl),
    runScalar_unitSquare, runScalar_square_vectorMultiples h]
  rfl

/-- **The unit roots map to roots with unit vectors.** -/
def ofUnitVectors (m : ∀ D, A.root D) (hm : ∀ D, IsUnitVector (m D))
    (hs : ∀ {D₁ D₂ D₃ : RootSet A.chain.operation}, ¬ RootSet.IsSplit D₁ D₂ D₃) :
    withUnitRoots hH A.chain ⟶ A where
  chain := ChainPoint.Hom.id A.chain
  root {_ E} _ := vectorMultiples (m E)
  span_root {_ E} _ := span_vectorMultiples (hm E)
  root_square {_ E} h := isRootSquare_vectorMultiples hH (hm E) h
  root_mul _ _ _ h := absurd h hs

section Transformation

variable {ρ : FactorisationOperation.{u + 1}}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- Forgetting the roots of the chains over an operation. -/
abbrev forgetLocalRoots (ρ : FactorisationOperation.{u + 1}) :
    (localFibre hL ρ).toBasedCategory ⥤ᵇ (chainsOver k H X ρ).toBasedCategory :=
  forgetRoots (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
    chainBase_exists_lift chainBase_existsUnique_factor ρ

variable {V : ClassicalPrestack k} {hL}
  {G : V.toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory}

theorem not_isSplit_of_eq {σ : FactorisationOperation.{u + 1}} (e : σ = ρ)
    (hs : ∀ {D₁ D₂ D₃ : RootSet ρ}, ¬ RootSet.IsSplit D₁ D₂ D₃) {D₁ D₂ D₃ : RootSet σ} :
    ¬ RootSet.IsSplit D₁ D₂ D₃ := by
  subst e
  exact hs

theorem ofUnitVectors_naturality {A B : RootedChainPoint.{u, w} k H X} (φ : A ⟶ B)
    {m : ∀ D, A.root D} (hm : ∀ D, IsUnitVector (m D))
    (hs : ∀ {D₁ D₂ D₃ : RootSet A.chain.operation}, ¬ RootSet.IsSplit D₁ D₂ D₃)
    {n : ∀ D, B.root D} (hn : ∀ D, IsUnitVector (n D))
    (hs' : ∀ {D₁ D₂ D₃ : RootSet B.chain.operation}, ¬ RootSet.IsSplit D₁ D₂ D₃)
    (hmn : ∀ {D E} (h : RootSet.IsComap (RootedChainPoint.Hom.chain φ).operation D E),
      φ.root h (m D) = n E) :
    unitRootsMap hH (RootedChainPoint.Hom.chain φ) ≫ ofUnitVectors hH n hn hs' =
      ofUnitVectors hH m hm hs ≫ φ := by
  have h₁ : (unitRootsMap hH (RootedChainPoint.Hom.chain φ) ≫ ofUnitVectors hH n hn hs').chain =
      RootedChainPoint.Hom.chain φ := ChainPoint.Hom.comp_id (RootedChainPoint.Hom.chain φ)
  have h₂ : (ofUnitVectors hH m hm hs ≫ φ).chain = RootedChainPoint.Hom.chain φ :=
    ChainPoint.Hom.id_comp (RootedChainPoint.Hom.chain φ)
  refine RootedChainPoint.Hom.ext' (h₁.trans h₂.symm) fun {D E} h h' (x : A.chain.algebra) => ?_
  have h₃ : RootSet.IsComap (RootedChainPoint.Hom.chain φ).operation D E := h₂ ▸ h'
  refine (RootedChainPoint.Hom.comp_root (unitRootsMap hH (RootedChainPoint.Hom.chain φ))
    (ofUnitVectors hH n hn hs') h h₃ (RootSet.isComap_id_iff.2 rfl) x).trans (Eq.trans ?_
      (RootedChainPoint.Hom.comp_root (ofUnitVectors hH m hm hs) φ h' (RootSet.isComap_id_iff.2 rfl)
        h₃ x).symm)
  exact (congrArg ((RootedChainPoint.Hom.chain φ).map.hom x • ·) (hmn h₃).symm).trans
    ((φ.root h₃).map_smulₛₗ x (m D)).symm

theorem id_eq_conj {C : Type*} [Category* C] {a b : C} (e : a = b) :
    𝟙 a = eqToHom e ≫ 𝟙 b ≫ eqToHom e.symm := by
  subst e
  simp

/-- **Roots with natural unit vectors are the unit roots.** -/
def unitRootsTrans (hs : ∀ {D₁ D₂ D₃ : RootSet ρ}, ¬ RootSet.IsSplit D₁ D₂ D₃)
    (m : ∀ (v : V.obj) D, (G.obj v).1.root D) (hm : ∀ v D, IsUnitVector (m v D))
    (hmap : ∀ {v v' : V.obj} (φ : v ⟶ v') {D E} (h : RootSet.IsComap
      (RootedChainPoint.Hom.chain (G.map φ).1).operation D E),
        (G.map φ).1.root h (m v D) = m v' E) :
    (G.comp (forgetLocalRoots hL ρ)).comp (unitRoots hH ρ hL) ⟶ G where
  app v := ⟨ofUnitVectors hH (m v) (hm v) (not_isSplit_of_eq (G.obj v).2 hs),
    IsHomLift.of_fac' _ _ _ (G.obj v).2 (G.obj v).2 (id_eq_conj (G.obj v).2)⟩
  naturality v v' φ := Subtype.ext (ofUnitVectors_naturality hH (G.map φ).1 (hm v)
    (not_isSplit_of_eq (G.obj v).2 hs) (hm v') (not_isSplit_of_eq (G.obj v').2 hs) (hmap φ))
  isHomLift' v := IsHomLift.of_fac' _ _ _ (G.w_obj v) (G.w_obj v) (id_eq_conj (G.w_obj v))

include hH in
/-- **Classes at roots with natural unit vectors** are those at the unit roots. -/
theorem pullbackClass_eq_unitRoots (hs : ∀ {D₁ D₂ D₃ : RootSet ρ}, ¬ RootSet.IsSplit D₁ D₂ D₃)
    (m : ∀ (v : V.obj) D, (G.obj v).1.root D) (hm : ∀ v D, IsUnitVector (m v D))
    (hmap : ∀ {v v' : V.obj} (φ : v ⟶ v') {D E} (h : RootSet.IsComap
      (RootedChainPoint.Hom.chain (G.map φ).1).operation D E), (G.map φ).1.root h (m v D) = m v' E)
    (c : Prestack.SheafClasses (localFibre hL ρ).deRham) :
    Prestack.pullbackClass (ClassicalPrestack.deRhamMap G) c =
      Prestack.pullbackClass (ClassicalPrestack.deRhamMap (G.comp (forgetLocalRoots hL ρ)))
        (Prestack.pullbackClass (ClassicalPrestack.deRhamMap (unitRoots hH ρ hL)) c) := by
  rw [← pullbackClass_eq_of_natTrans (unitRootsTrans hH hs m hm hmap), deRhamMap_comp,
    Prestack.pullbackClass_pullbackClass]

end Transformation

end SatakeTheory.Tori
