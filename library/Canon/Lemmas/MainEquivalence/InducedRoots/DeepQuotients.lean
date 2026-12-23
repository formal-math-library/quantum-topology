import Canon.Lemmas.MainEquivalence.InducedRoots.DeepParts

/-!
# Quotients of the isotropic part of adjoint sections

## Main results

* `MainEquivalence.LieSplitting.exists_finite_projective`: the quotients of the sections of a bundle
  by multiples are finite and projective.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral LanglandsTheory.LoopFamilies SatakeTheory
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsStatement.FactorisationOperation (colour Label)
open LanglandsTheory.Hecke (topNode le_topNode)
open SatakeTheory.OneLabel (wholeDisc)

namespace MainEquivalence

/-- Retracts of finite projective quotients. -/
theorem finite_and_projective_of_retract {R S Y N : Type*} [CommRing R] [CommRing S] [SMul R S]
    [AddCommGroup Y] [Module R Y] [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    {L : Submodule S N} {K : Submodule R Y} (_ : Module.Finite R (N ⧸ L))
    (_ : Module.Projective R (N ⧸ L)) (i : Y →ₗ[R] N) (r : N →ₗ[R] Y) (hri : ∀ y, r (i y) = y)
    (hi : ∀ y ∈ K, i y ∈ L) (hr : ∀ x ∈ L, r x ∈ K) :
    Module.Finite R (Y ⧸ K) ∧ Module.Projective R (Y ⧸ K) := by
  let e := Submodule.Quotient.restrictScalarsEquiv R L
  let i' := e.toLinearMap ∘ₗ K.mapQ (L.restrictScalars R) i hi
  let r' := (L.restrictScalars R).mapQ K r hr ∘ₗ e.symm.toLinearMap
  have h : r' ∘ₗ i' = LinearMap.id :=
    Submodule.linearMap_qext _ (LinearMap.ext fun y => congrArg K.mkQ (hri y))
  exact ⟨.of_surjective r' fun y => ⟨i' y, LinearMap.congr_fun h y⟩, .of_split i' r' h⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [CharZero k] [IsAlgClosed k]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) [IsSmoothProjectiveCurve X.hom]

include hH in
/-- Multiples of sections of a bundle are sections of another one, with finite projective
quotients; and so are their retracts. -/
theorem exists_finite_projective_retract (C : ChainPoint.{u, w} X (hopfGroup k H))
    (hC : (colour C.operation).isHecke = true) (n m : ChainNode C.operation) :
    ∃ e₀, ∀ e, e₀ ≤ e → (∀ x ∈ (C.graphsSumIdeal Set.univ ^ e • ⊤ : Submodule
        (functionsFunctor.obj (C.discOn Set.univ)) (C.SectionsOn Set.univ m)),
          ∃ y : C.SectionsOn Set.univ n,
            nodeRestrict (le_topNode hC m ∅) x = nodeRestrict (le_topNode hC n ∅) y) ∧
      ∀ {Y : Type u} [AddCommGroup Y] [Module C.algebra Y] {K : Submodule C.algebra Y}
        (i : Y →ₗ[C.algebra] C.SectionsOn Set.univ n) (r : C.SectionsOn Set.univ n →ₗ[C.algebra] Y),
        (∀ y, r (i y) = y) → (∀ y ∈ K, ∃ x ∈ (C.graphsSumIdeal Set.univ ^ e • ⊤ : Submodule
          (functionsFunctor.obj (C.discOn Set.univ)) (C.SectionsOn Set.univ m)),
            nodeRestrict (le_topNode hC m ∅) x = nodeRestrict (le_topNode hC n ∅) (i y)) →
        (∀ x ∈ (C.graphsSumIdeal Set.univ ^ e • ⊤ : Submodule
          (functionsFunctor.obj (C.discOn Set.univ)) (C.SectionsOn Set.univ m)), ∀ y,
            nodeRestrict (le_topNode hC m ∅) x = nodeRestrict (le_topNode hC n ∅) y → r y ∈ K) →
        Module.Finite C.algebra (Y ⧸ K) ∧ Module.Projective C.algebra (Y ⧸ K) := by
  refine (exists_isStage_agreeing hH C (agreesOff_of_eq_univ rfl m n)).imp fun _ h e he => ?_
  obtain ⟨⟨-, -, h₁, -⟩, h₂⟩ := h e he
  have hL (p) : p ∈ powerStage (C.graphsSumIdeal Set.univ)
      (C.agreeing (agreesOff_of_eq_univ rfl m n)) e ↔
        nodeRestrict (le_topNode hC m ∅) p.1 = nodeRestrict (le_topNode hC n ∅) p.2 ∧
          p.1 ∈ (C.graphsSumIdeal Set.univ ^ e • ⊤ : Submodule
            (functionsFunctor.obj (C.discOn Set.univ)) (C.SectionsOn Set.univ m)) :=
    Submodule.mem_inf.trans (and_congr (mem_agreeing_iff _ _ _ rfl p) Submodule.mem_comap)
  refine ⟨fun x hx => ?_, fun i r hri hi hr => ?_⟩
  · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := h₂.ge hx
    exact ⟨y, ((hL _).1 hxy).1⟩
  · refine finite_and_projective_of_retract h₁.1 h₁.2.1 i r hri (fun y hy => ?_) ?_
    · obtain ⟨x, hx, h⟩ := hi y hy
      exact ⟨(x, i y), (hL _).2 ⟨h, hx⟩, rfl⟩
    · rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
      exact hr x ((hL _).1 hxy).2 y ((hL _).1 hxy).1

variable {H₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] {φ : H →ₐc[k] H₁}
  {F₁ : AdjointForm k H₁} {F : AdjointForm k H} (S : LieSplitting φ F₁ F)
  {A : ChainPoint.{u, w} X (hopfGroup k H₁)} (T : InducedBundles φ A)
  (hA : (colour A.operation).isHecke = true)

omit [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The first isotropic parts of adjoint sections that agree at a node. -/
theorem LieSplitting.bundleRestrict_toPos {n m N : ChainNode A.operation} (hn : n ≤ N) (hm : m ≤ N)
    {x : NodeSections T.chain m} {y : NodeSections T.chain n}
    (h : nodeRestrict (A := T.chain) hm x = nodeRestrict (A := T.chain) hn y) :
    bundleRestrict hm (S.toPos T m x) = bundleRestrict hn (S.toPos T n y) :=
  (S.toPos_nodeRestrict T hm x).symm.trans ((congrArg (S.toPos T N) h).trans
    (S.toPos_nodeRestrict T hn y))

omit [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The first isotropic part of a section that is a multiple off the points. -/
theorem LieSplitting.toPos_mem_deepRange {n m : ChainNode A.operation} {e : ℕ}
    {x : T.chain.SectionsOn Set.univ m} (hx : x ∈ (T.chain.graphsSumIdeal Set.univ ^ e • ⊤ :
      Submodule (functionsFunctor.obj (T.chain.discOn Set.univ)) (T.chain.SectionsOn Set.univ m)))
    {y : T.chain.SectionsOn Set.univ n} (h : nodeRestrict (A := T.chain) (n := m.around Set.univ)
      (le_topNode hA m ∅) x = nodeRestrict (A := T.chain) (n := n.around Set.univ)
        (le_topNode hA n ∅) y) :
    bundleRestrict (A := A) (n := n.around Set.univ) (le_topNode hA n ∅)
      (S.toPos T (n.around Set.univ) y) ∈ deepRange S.pos hA m e :=
  ⟨S.toPos T (m.around Set.univ) x, apply_mem_smul_top (S.toPos T (m.around Set.univ)) hx,
    S.bundleRestrict_toPos T (le_topNode hA n ∅) (le_topNode hA m ∅) h⟩

omit [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Multiples of sections of the first isotropic part. -/
theorem LieSplitting.nodePart_mem_smul {m : ChainNode A.operation} {e : ℕ}
    {x : BundleAround A S.pos m} (hx : x ∈ (A.graphsSumIdeal Set.univ ^ e • ⊤ : Submodule
      (functionsFunctor.obj (A.discOn Set.univ)) (BundleAround A S.pos m))) :
    (show T.chain.SectionsOn Set.univ m from nodePart T (m.around Set.univ) S.inl x) ∈
      (T.chain.graphsSumIdeal Set.univ ^ e • ⊤ : Submodule
        (functionsFunctor.obj (T.chain.discOn Set.univ)) (T.chain.SectionsOn Set.univ m)) :=
  apply_mem_smul_top (inducedMap (T.along (m.around Set.univ)) S.inl) hx

omit [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A section of the first isotropic part that is a multiple off the points. -/
theorem LieSplitting.exists_eq_of_mem_deepRange {n m : ChainNode A.operation} {e : ℕ}
    {y : BundleAround A S.pos n} (hy : bundleRestrict (A := A) (n := n.around Set.univ)
      (le_topNode hA n ∅) y ∈ deepRange S.pos hA m e) :
    ∃ x ∈ (T.chain.graphsSumIdeal Set.univ ^ e • ⊤ : Submodule
      (functionsFunctor.obj (T.chain.discOn Set.univ)) (T.chain.SectionsOn Set.univ m)),
        nodeRestrict (A := T.chain) (n := m.around Set.univ) (le_topNode hA m ∅) x =
          nodeRestrict (A := T.chain) (n := n.around Set.univ) (le_topNode hA n ∅)
            (nodePart T (n.around Set.univ) S.inl y) := by
  obtain ⟨x, hx, hxy⟩ := hy
  exact ⟨nodePart T (m.around Set.univ) S.inl x, S.nodePart_mem_smul T hx,
    (nodeRestrict_nodePart T S.inl (le_topNode hA m ∅) x).trans ((congrArg
      (nodePart T (topNode hA) S.inl) hxy).trans
        (nodeRestrict_nodePart T S.inl (le_topNode hA n ∅) y).symm)⟩

include hH T in
/-- **Quotients by multiples** are finite and projective. -/
theorem LieSplitting.exists_finite_projective (n m : ChainNode A.operation) :
    ∃ e₀, ∀ e, e₀ ≤ e → deepRange S.pos hA m e ≤ bundleRange S.pos hA n ∧
      Module.Finite A.algebra (BundleAround A S.pos n ⧸ (deepRange S.pos hA m e).comap
        (bundleRestrict (A := A) (n := n.around Set.univ) (le_topNode hA n ∅))) ∧
      Module.Projective A.algebra (BundleAround A S.pos n ⧸ (deepRange S.pos hA m e).comap
        (bundleRestrict (A := A) (n := n.around Set.univ) (le_topNode hA n ∅))) := by
  refine (exists_finite_projective_retract hH T.chain hA n m).imp fun _ h e he => ?_
  obtain ⟨h₁, h₂⟩ := h e he
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := h₁ _ (S.nodePart_mem_smul T hx)
    exact ⟨S.toPos T (n.around Set.univ) y, (S.bundleRestrict_toPos T (le_topNode hA n ∅)
      (le_topNode hA m ∅) hy).symm.trans (congrArg (bundleRestrict _) (S.toPos_nodePart T _ x))⟩
  · let : Module T.chain.algebra (BundleAround A S.pos n) :=
      BundleSections.moduleAlgebra (D := A.discOn Set.univ)
    let : Module T.chain.algebra (T.chain.SectionsOn Set.univ n) :=
      DiscSections.moduleAlgebra (D := T.chain.discOn Set.univ)
    let i : BundleAround A S.pos n →ₗ[T.chain.algebra] T.chain.SectionsOn Set.univ n :=
      { toFun := nodePart T (n.around Set.univ) S.inl, map_add' := map_add _
        map_smul' := (nodePart T (n.around Set.univ) S.inl).map_smul' }
    let r : T.chain.SectionsOn Set.univ n →ₗ[T.chain.algebra] BundleAround A S.pos n :=
      { toFun := S.toPos T (n.around Set.univ), map_add' := map_add _
        map_smul' := fun a x => (S.toPos T (n.around Set.univ)).map_smul
          (((n.around Set.univ).disc A.points).baseHom a) x }
    have hri (y) : r (i y) = y := S.toPos_nodePart T (n.around Set.univ) y
    exact h₂ i r hri (fun y hy => S.exists_eq_of_mem_deepRange T hA (e := e) (y := y) hy)
      fun x hx y h => S.toPos_mem_deepRange T hA hx h

end MainEquivalence
