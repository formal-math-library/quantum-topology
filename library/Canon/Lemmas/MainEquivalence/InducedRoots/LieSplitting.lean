import Canon.Lemmas.MainEquivalence.InducedRoots.HyperbolicSums
import Canon.Lemmas.MainEquivalence.InducedRoots.NodeBundles
import Canon.Lemmas.SatakeTheory.Existence.Spinor.AdjointForm

/-!
# Adjoint sections of the bundles of an induced chain

The Lie algebra of a group is the sum of that of another group `M` and of two isotropic parts.  So
the adjoint sections of a chain induced from `M` are those of the chain of `M`-bundles and those of
the bundles of the two parts.

## Main definitions

* `MainEquivalence.LieSplitting`: the sum of Lie algebras.
* `MainEquivalence.LieSplitting.leviPart`: the adjoint sections of the chain of `M`-bundles.
* `MainEquivalence.LieSplitting.toPos`: the first isotropic part of an adjoint section.

## Main results

* `MainEquivalence.LieSplitting.isHyperbolicSum`: the sum of adjoint sections off the points.
* `MainEquivalence.LieSplitting.outerRange_chain`: the sections of a bundle around the points.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral LanglandsTheory.LoopFamilies SatakeTheory QuadraticMap
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsStatement.FactorisationOperation (colour Label)
open LanglandsTheory.Hecke (topNode le_topNode)
open SatakeTheory.OneLabel (wholeDisc)

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {F₁ : AdjointForm k H₁} {F : AdjointForm k H₂}

variable (φ F₁ F) in
/-- The Lie algebra of a group, as a representation of another group, as the sum of the Lie algebra
of the latter and of two isotropic parts orthogonal to it.  The second part need not be embedded:
`inr` may have a kernel, and only its range counts. -/
structure LieSplitting where
  /-- The first isotropic part. -/
  pos : FDComod.{u, u} k H₁
  /-- The second isotropic part. -/
  neg : FDComod.{u, u} k H₁
  /-- The inclusion of the Lie algebra of the second group. -/
  levi : adjointComodule k H₁ ⟶ (adjointComodule k H₂).restrict φ.toCoalgHom
  /-- The inclusion of the first isotropic part. -/
  inl : pos ⟶ (adjointComodule k H₂).restrict φ.toCoalgHom
  /-- The inclusion of the second isotropic part. -/
  inr : neg ⟶ (adjointComodule k H₂).restrict φ.toCoalgHom
  /-- The projection to the Lie algebra of the second group. -/
  toLevi : (adjointComodule k H₂).restrict φ.toCoalgHom ⟶ adjointComodule k H₁
  /-- The projection to the first isotropic part. -/
  fst : (adjointComodule k H₂).restrict φ.toCoalgHom ⟶ pos
  /-- The projection to the second isotropic part. -/
  snd : (adjointComodule k H₂).restrict φ.toCoalgHom ⟶ neg
  inl_fst : inl ≫ fst = 𝟙 pos
  add_eq_id : toLevi ≫ levi + (fst ≫ inl + snd ≫ inr) = 𝟙 _
  form_levi (v v') : F.form (FDComod.Hom.toLinearMap levi v) (FDComod.Hom.toLinearMap levi v') =
    F₁.form v v'
  form_levi_inl (v y) :
    F.form (FDComod.Hom.toLinearMap levi v) (FDComod.Hom.toLinearMap inl y) = 0
  form_levi_inr (v y) :
    F.form (FDComod.Hom.toLinearMap levi v) (FDComod.Hom.toLinearMap inr y) = 0
  form_inl (y y') : F.form (FDComod.Hom.toLinearMap inl y) (FDComod.Hom.toLinearMap inl y') = 0
  form_inr (y y') : F.form (FDComod.Hom.toLinearMap inr y) (FDComod.Hom.toLinearMap inr y') = 0

variable {X : Over (Spec (CommRingCat.of k))} (S : LieSplitting φ F₁ F)

namespace LieSplitting

section Proper

variable [IsProper X.hom] {A : ChainPoint.{u, w} X (hopfGroup k H₁)} (T : InducedBundles φ A)

/-- Adjoint sections of the first chain as ones of the induced chain. -/
def leviPart (n : ChainNode A.operation) : NodeSections A n →ₗ[A.algebra] NodeSections T.chain n :=
  nodePart T n S.levi

/-- The first isotropic part of an adjoint section. -/
def toPos (n : ChainNode A.operation) :
    NodeSections T.chain n →ₗ[functionsFunctor.obj (n.disc A.points)] NodeBundle A S.pos n :=
  BundleSections.map S.fst ∘ₗ (inducedAdjoint (T.along n)).toLinearMap

theorem toPos_nodePart (n : ChainNode A.operation) (x : NodeBundle A S.pos n) :
    S.toPos T n (nodePart T n S.inl x) = x := by
  refine (congrArg (BundleSections.map S.fst) (inducedAdjoint_inducedMap _ _ x)).trans ?_
  rw [BundleSections.map_map, S.inl_fst, BundleSections.map_id]

theorem toPos_nodeRestrict {n N : ChainNode A.operation} (h : n ≤ N) (s : NodeSections T.chain n) :
    S.toPos T N (nodeRestrict (A := T.chain) h s) = bundleRestrict h (S.toPos T n s) :=
  (congrArg (BundleSections.map S.fst) (pullback_inducedAdjoint (T.along n) (T.along N)
    (A.restrict h) (T.restrict h) (T.restrict_along h) s).symm).trans
      (BundleSections.pullback_map S.fst (A.restrict h) _).symm

theorem injective_nodePart (n : ChainNode A.operation) :
    Function.Injective (nodePart T n S.inl) :=
  Function.LeftInverse.injective (g := S.toPos T n) (S.toPos_nodePart T n)

/-- An adjoint section is the sum of its parts. -/
theorem exists_add_eq (n : ChainNode A.operation) (s : NodeSections T.chain n) :
    ∃ x z, S.leviPart T n x + (nodePart T n S.inl (S.toPos T n s) + nodePart T n S.inr z) = s := by
  let t := inducedAdjoint (T.along n) s
  refine ⟨BundleSections.ofAdjoint.symm (BundleSections.map S.toLevi t),
    BundleSections.map S.snd t, (inducedAdjoint (T.along n)).injective ?_⟩
  have h := (BundleSections.map_id t).symm
  rw [← S.add_eq_id, BundleSections.map_add_apply, BundleSections.map_add_apply,
    ← BundleSections.map_map, ← BundleSections.map_map, ← BundleSections.map_map] at h
  refine Eq.trans ?_ h.symm
  rw [map_add, map_add]
  exact congrArg₂ (· + ·) (inducedAdjoint_inducedMap _ _ _)
    (congrArg₂ (· + ·) (inducedAdjoint_inducedMap _ _ _) (inducedAdjoint_inducedMap _ _ _))

end Proper

variable [CharZero k] [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  {A : ChainPoint.{u, w} X (hopfGroup k H₁)} (T : InducedBundles φ A)
  (hA : (colour A.operation).isHecke = true) (i : 𝒜.Chart)

variable (F) in
/-- The quadratic form of a chart on the sections of an induced chain off the points. -/
abbrev inducedForm : QuadraticForm A.algebra (OuterSections T.chain hA) :=
  chartForm 𝒜 F T.chain hA i

/-- **The sections off the points are a hyperbolic sum.** -/
theorem isHyperbolicSum : IsHyperbolicSum (inducedForm F 𝒜 T hA i)
    (chartForm 𝒜 F₁ A hA i) (S.leviPart T (topNode hA))
    (LinearMap.range (nodePart T (topNode hA) S.inl))
    (LinearMap.range (nodePart T (topNode hA) S.inr)) := by
  have h₂ := isUnit_two (wholeDisc A)
  have h₀ (s : OuterSections T.chain hA)
      (hs : discForm (T.torsor (topNode hA)) F.basis F.invariant s s = 0) :
      chartForm 𝒜 F T.chain hA i s = 0 := by
    refine (h₂.mul_right_eq_zero).1 ((two_mul_residueForm (D := wholeDisc A) 𝒜 i
      (T.torsor (topNode hA)) F.basis F.invariant s).trans ?_)
    exact (congrArg _ hs).trans (map_zero _)
  constructor
  · intro x
    refine h₂.mul_left_cancel ((two_mul_residueForm (D := wholeDisc A) 𝒜 i
      (T.torsor (topNode hA)) F.basis F.invariant _).trans (Eq.trans ?_
        (two_mul_residueForm (D := wholeDisc A) 𝒜 i _ F₁.basis F₁.invariant x).symm))
    exact congrArg _ (discForm_inducedMap (T.along (topNode hA)) F.basis F.invariant F₁.basis
      F₁.invariant S.levi S.form_levi x x)
  · rintro _ ⟨y, rfl⟩
    exact h₀ _ (discForm_inducedMap_eq_zero (T.along (topNode hA)) S.inl S.inl F.basis F.invariant
      S.form_inl y y)
  · rintro _ ⟨y, rfl⟩
    exact h₀ _ (discForm_inducedMap_eq_zero (T.along (topNode hA)) S.inr S.inr F.basis F.invariant
      S.form_inr y y)
  · intro x _ hy
    obtain ⟨_, ⟨y, rfl⟩, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
    refine (polar_outerForm 𝒜 T.chain hA i F.basis F.invariant F.isSymm _ _).trans ?_
    refine (congrArg _ ((map_add _ _ _).trans (congrArg₂ (· + ·)
      (discForm_inducedMap_eq_zero (T.along (topNode hA)) S.levi S.inl F.basis F.invariant
        S.form_levi_inl x y) (discForm_inducedMap_eq_zero (T.along (topNode hA)) S.levi S.inr
          F.basis F.invariant S.form_levi_inr x z)))).trans ?_
    rw [add_zero, map_zero]
  · intro s
    obtain ⟨x, z, h⟩ := S.exists_add_eq T (topNode hA) s
    exact ⟨x, _, ⟨_, rfl⟩, _, ⟨z, rfl⟩, h⟩

/-- The first isotropic part of the sections of an induced bundle around the points. -/
def posRange (n : ChainNode A.operation) : Submodule A.algebra (OuterSections T.chain hA) :=
  (bundleRange S.pos hA n).map (nodePart T (topNode hA) S.inl)

omit [CharZero k] in
theorem leviPart_mem (n : ChainNode A.operation) {x : OuterSections A hA}
    (hx : x ∈ outerRange hA n) : S.leviPart T (topNode hA) x ∈ outerRange (A := T.chain) hA n := by
  obtain ⟨x, rfl⟩ := hx
  exact ⟨S.leviPart T (n.around Set.univ) x, nodeRestrict_nodePart T S.levi (le_topNode hA n ∅) x⟩

omit [CharZero k] in
theorem posRange_le (n : ChainNode A.operation) :
    S.posRange T hA n ≤ outerRange (A := T.chain) hA n := by
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  exact ⟨nodePart T (n.around Set.univ) S.inl y,
    nodeRestrict_nodePart T S.inl (le_topNode hA n ∅) y⟩

omit [CharZero k] in
theorem exists_add_eq_of_mem_outerRange (n : ChainNode A.operation) {s : OuterSections T.chain hA}
    (hs : s ∈ outerRange (A := T.chain) hA n) : ∃ x ∈ outerRange hA n, ∃ y ∈ S.posRange T hA n,
      ∃ z ∈ LinearMap.range (nodePart T (topNode hA) S.inr),
        z ∈ outerRange (A := T.chain) hA n ∧ S.leviPart T (topNode hA) x + (y + z) = s := by
  obtain ⟨t, rfl⟩ := hs
  obtain ⟨x, z, h⟩ := S.exists_add_eq T (n.around Set.univ) t
  generalize S.toPos T _ t = y at h
  subst h
  refine ⟨_, ⟨x, rfl⟩, _, ⟨_, ⟨y, rfl⟩, rfl⟩, nodePart T (topNode hA) S.inr
    (bundleRestrict (le_topNode hA n ∅) z), ⟨_, rfl⟩, ⟨nodePart T (n.around Set.univ) S.inr z,
      nodeRestrict_nodePart T S.inr (le_topNode hA n ∅) z⟩, ?_⟩
  rw [map_add, map_add]
  exact (congrArg₂ (· + ·) (nodeRestrict_nodePart T S.levi (le_topNode hA n ∅) x)
    (congrArg₂ (· + ·) (nodeRestrict_nodePart T S.inl (le_topNode hA n ∅) y)
      (nodeRestrict_nodePart T S.inr (le_topNode hA n ∅) z))).symm

/-- The sections of an induced bundle are the sum of their parts. -/
theorem outerRange_chain (n : ChainNode A.operation)
    (h : IsLagrangian (inducedForm F 𝒜 T hA i) (outerRange (A := T.chain) hA n)) :
    outerRange (A := T.chain) hA n = (outerRange hA n).map (S.leviPart T (topNode hA)) ⊔
      polarSum (inducedForm F 𝒜 T hA i)
        (LinearMap.range (nodePart T (topNode hA) S.inr)) (S.posRange T hA n) := by
  have H := S.isHyperbolicSum 𝒜 T hA i
  refine le_antisymm (fun s hs => ?_) (sup_le ?_ (sup_le (S.posRange_le T hA n) fun y hy => ?_))
  · obtain ⟨x, hx, y, hy, z, hz, hz', rfl⟩ := S.exists_add_eq_of_mem_outerRange T hA n hs
    exact add_mem (Submodule.mem_sup_left ⟨x, hx, rfl⟩) (Submodule.mem_sup_right
      (add_mem (Submodule.mem_sup_left hy) (Submodule.mem_sup_right ⟨hz, fun t ht =>
        polar_eq_zero_of_isotropic (R := A.algebra) h.isotropic (S.posRange_le T hA n ht) hz'⟩)))
  · rintro _ ⟨x, hx, rfl⟩
    exact S.leviPart_mem T hA n hx
  · refine h.mem_of_forall_polar fun s hs => ?_
    obtain ⟨x, hx, t, ht, z, hz, -, rfl⟩ := S.exists_add_eq_of_mem_outerRange T hA n hs
    rw [polar_add_left, polar_add_left, H.polar_eq_zero _ _ (Submodule.mem_sup_right hy.1),
      polar_eq_zero_of_isotropic H.isotropic' hz hy.1, zero_add, add_zero]
    exact hy.2 t ht

end LieSplitting

end MainEquivalence
