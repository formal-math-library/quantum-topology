import Canon.Lemmas.LanglandsTheory.Tori.OnePointDisc
import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.PoleOrders
import Canon.Lemmas.MainEquivalence.StandardChains.SmallPoles

/-!
# Moves of modifications with small poles

The moves from the last bundle of a chain with one point to the first are loops in a coordinate at
this point.  If the modification has small poles, so have these loops.

## Main results

* `MainEquivalence.hasPoleLE_of_hasSmallPoles`: the poles of the moves.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra LanglandsStatement
  PositiveGradedBialgebra
open LanglandsTheory.ChainMoves (Disc IsMove sectionAt eq_sectionAt discMap pointMap_comp_testHom)
open LanglandsSpectral (graphsFunctionsIdeal)
open LanglandsStatement.ChainPoint
open LanglandsStatement.FactorisationOperation
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.MainEquivalence (pointDisc)
open SatakeTheory.PointFibre (puncture allPunctured)

namespace MainEquivalence

/-- Maps of discs that keep the points and the punctures are isomorphisms if those of algebras
are. -/
theorem isIso_of_isIso_map {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    {D E : PuncturedDiscData X} (f : D ⟶ E) [IsIso f.map]
    (h : ∀ p ∈ D.points, testHom f.map ≫ p ∈ E.points)
    (h' : ∀ p ∈ E.punctured, ∃ q ∈ D.punctured, testHom f.map ≫ q = p) : IsIso f := by
  have e (q : testScheme D.algebra ⟶ X) : testHom (inv f.map) ≫ testHom f.map ≫ q = q := by
    rw [← Category.assoc, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id,
      PuncturedDiscData.testHom_id, Category.id_comp]
  let g : E ⟶ D := ⟨inv f.map, fun q hq => ⟨_, h q hq, e q⟩, fun p hp => by
    obtain ⟨q, hq, rfl⟩ := h' p hp
    exact Or.inl ((e q).symm ▸ hq)⟩
  exact ⟨g, PuncturedDiscData.Hom.ext (IsIso.hom_inv_id f.map),
    PuncturedDiscData.Hom.ext (IsIso.inv_hom_id f.map)⟩

/-- **Moves of torsors of a chain on discs isomorphic to those of its nodes** are moves of
sections. -/
theorem exists_isMove_of_isTorsorMove {k : Type u} [CommRing k]
    {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))}
    [GrpObj G] {C : ChainPoint.{u, u + 1} X G} {n₀ n₁ N : ChainNode C.operation} {h₀ : n₀ ≤ N}
    {h₁ : n₁ ≤ N} {Z₀ Z : Over (Spec (CommRingCat.of k))} {d : Z ⟶ Z₀} {z₀ : Z₀ ⟶ Disc C n₀}
    {z₁ : Z₀ ⟶ Disc C n₁} {z : Z ⟶ Disc C N} [IsIso z₀] [IsIso z₁] [IsIso z] {b : Z ⟶ G}
    (h : IsTorsorMove (C.restrict h₀) (C.restrict h₁) d z₀ z₁ z b)
    (w₀ : z ≫ discMap h₀ = d ≫ z₀) (w₁ : z ≫ discMap h₁ = d ≫ z₁) :
    ∃ (s₀ : Disc C n₀ ⟶ (C.torsor n₀).tot) (hs₀ : s₀ ≫ (C.torsor n₀).proj = 𝟙 _)
      (s₁ : Disc C n₁ ⟶ (C.torsor n₁).tot) (hs₁ : s₁ ≫ (C.torsor n₁).proj = 𝟙 _),
      IsMove h₁ h₀ hs₁ hs₀ (inv z ≫ b) := by
  obtain ⟨s₀, s₁, t₀, t₁, ⟨hs₀, hs₁, ht₀, ht₁⟩, e₀, e₁, hb⟩ := h
  have hs₀' : (inv z₀ ≫ s₀) ≫ (C.torsor n₀).proj = 𝟙 _ := by
    rw [Category.assoc, hs₀, IsIso.inv_hom_id]
  have hs₁' : (inv z₁ ≫ s₁) ≫ (C.torsor n₁).proj = 𝟙 _ := by
    rw [Category.assoc, hs₁, IsIso.inv_hom_id]
  have k₀ : inv z ≫ d = discMap h₀ ≫ inv z₀ := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, w₀, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have k₁ : inv z ≫ d = discMap h₁ ≫ inv z₁ := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, w₁, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have e₀' : inv z ≫ t₀ = sectionAt h₀ _ hs₀' := eq_sectionAt h₀ _ _
    (by rw [Category.assoc, ht₀, IsIso.inv_hom_id])
    (by rw [Category.assoc, e₀, ← Category.assoc, k₀, Category.assoc])
  have e₁' : inv z ≫ t₁ = sectionAt h₁ _ hs₁' := eq_sectionAt h₁ _ _
    (by rw [Category.assoc, ht₁, IsIso.inv_hom_id])
    (by rw [Category.assoc, e₁, ← Category.assoc, k₁, Category.assoc])
  refine ⟨_, hs₀', _, hs₁', ?_⟩
  rw [IsMove, ← e₀', ← e₁', ← hb, ← Category.assoc, comp_lift]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ} {κ : Λ →+ ℤ}
  {C : ChainPoint.{u, u + 1} X (hopfGroup k H)} {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  {ψ : C.algebra ⟶ R}

/-- **The moves of a modification with small poles** at one point have small poles. -/
theorem hasPoleLE_of_hasSmallPoles (hC : HasSmallPoles T κ C) [IsIso ψ]
    (hx : ∀ i, testHom ψ ≫ C.points i = x)
    {t : testScheme (functionsFunctor.obj (allPunctured (pointDisc x))) ⟶ hopfGroup k H}
    (ht : IsChainMove C (D := pointDisc x) ψ t) {W : FDComod.{u, u} k H} {χ : Λ} [Simple W]
    (hW : T.IsHighestWeight W χ) (η : W →ₗ[k] k) (w : W) :
    HasPoleLE (κ χ) (FDComod.coeffMap W η w) t := by
  obtain ⟨h, f, f', hf, hf', ht⟩ := ht
  intro g v hg hv
  have : IsIso f.map := hf ▸ ‹_›
  have : IsIso f'.map := hf' ▸ ‹_›
  have hq : ∀ p ∈ ChainNode.pointsAt C.points Set.univ, testHom ψ ≫ p = x := fun p hp => by
    obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
    exact hx i
  have : IsIso f := isIso_of_isIso_map f (fun p hp => Finset.mem_singleton.2 (hf ▸ hq p hp))
    fun p hp => (Finset.notMem_empty p hp).elim
  have : IsIso f' := isIso_of_isIso_map f' (fun p hp => Finset.mem_singleton.2 (hf' ▸ hq p hp))
    fun p hp => f'.exists_eq p hp
  have hi {D E : PuncturedDiscData X} (g : D ⟶ E) [IsIso g] : IsIso (functionsTestHom X g) :=
    inferInstanceAs (IsIso (testHom (functionsFunctor.map g)))
  have e : ChainNode.discHom C.disjoint (start_le_off h) ≫ f' = f ≫ puncture (pointDisc x) :=
    PuncturedDiscData.Hom.ext ((Category.id_comp _).trans
      (hf'.trans (hf.symm.trans (Category.comp_id _).symm)))
  have hw := functionsTestHom_comp_eq _ _ _ _ (congrArg PuncturedDiscData.Hom.map e)
  obtain ⟨s₀, hs₀, s₁, hs₁, hm⟩ := exists_isMove_of_isTorsorMove ht hw hw
  let F := functionsFunctor.map f
  let F' := functionsFunctor.map f'
  have e' : functionsFunctor.map (ChainNode.discHom C.disjoint (start_le_off h)) ≫ F' =
      F ≫ functionsFunctor.map (puncture (pointDisc x)) :=
    (functionsFunctor.map_comp _ _).symm.trans
      ((congrArg functionsFunctor.map e).trans (functionsFunctor.map_comp _ _))
  have hF : inv F ≫ functionsFunctor.map (ChainNode.discHom C.disjoint (start_le_off h)) =
      functionsFunctor.map (puncture (pointDisc x)) ≫ inv F' := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← e', Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have hone : (((startNode h).around Set.univ).disc C.points).points.card = 1 := by
    obtain ⟨p, hp, -⟩ := f.exists_eq x (Finset.mem_singleton_self x)
    have key : ∀ q ∈ (((startNode h).around Set.univ).disc C.points).points,
        testHom (inv f).map ≫ x = q := fun q hq => by
      obtain ⟨y, hy, rfl⟩ := (inv f).exists_eq q hq
      rw [Finset.mem_singleton.1 hy]
    exact Finset.card_eq_one.2 ⟨p, Finset.eq_singleton_iff_unique_mem.2 ⟨hp, fun q hq =>
      (key q hq).symm.trans (key p hp)⟩⟩
  have hg' : graphsFunctionsIdeal (((startNode h).around Set.univ).disc C.points) =
      Ideal.span {(inv F).hom g} := by
    have h₁ := LanglandsTheory.map_graphsFunctionsIdeal (inv f) (Finset.card_singleton x) hone
    rw [hg, Ideal.map_span, Set.image_singleton, Functor.map_inv] at h₁
    exact h₁.symm
  let G : (functionsFunctor.obj (((endNode h).offPoints Set.univ).disc C.points) : Type u) →*
    functionsFunctor.obj (allPunctured (pointDisc x)) := F'.hom
  let G' : (functionsFunctor.obj (allPunctured (pointDisc x)) : Type u) →*
    functionsFunctor.obj (((endNode h).offPoints Set.univ).disc C.points) := (inv F').hom
  have hG : Units.map G (Units.map G' v) = v := Units.ext congr($(IsIso.inv_hom_id F').hom v)
  obtain ⟨a, ha⟩ := hC _ _ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ hm (u := Units.map G' v) hg'
    ((congr($(hF).hom g)).trans (congrArg (inv F').hom hv)) ‹_› hW η w
  refine ⟨F.hom a, ?_⟩
  have h₂ := (congrArg F'.hom ha).trans congr($(e').hom a)
  rw [map_mul] at h₂
  refine Eq.trans (congrArg₂ (· * ·) ?_ ?_) h₂
  · exact congrArg Units.val ((congrArg (· ^ κ χ) hG.symm).trans (map_zpow (Units.map G) _ _).symm)
  · have h₃ := pointMap_comp_testHom (H := H) F' (AlgHom.id k _) (inv (functionsTestHom X f') ≫ t)
    exact congrArg (fun p => pointHom p (FDComod.coeffMap W η w))
      ((congrArg _ (IsIso.hom_inv_id_assoc _ t).symm).trans h₃)

end MainEquivalence

end
