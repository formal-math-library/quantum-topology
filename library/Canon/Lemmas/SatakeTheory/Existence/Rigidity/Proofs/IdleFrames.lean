import Canon.Lemmas.LanglandsTheory.ChartDetect.SmoothSectionCover
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepCuts
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.FreeRoots
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.SmoothRoots
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.TrivialChains

/-!
# Chains whose bundles agree are trivial smooth locally

A section of the first bundle exists on a smooth covering and, when the bundles agree at all cuts,
gives sections of all of them that are compatible with restriction: the chain becomes one of trivial
bundles.  After adjoining square roots its roots become those of square one.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Lemma 1.3.7 and Section 3.1.

## Main results

* `SatakeTheory.exists_hom_trivialChain`: the chain.
* `SatakeTheory.exists_hom_trivialRoots`: **the chain with roots.**
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  LanglandsStatement InfinityCat HopfAlgebra LanglandsTheory LanglandsStatement.FactorisationOperation
open scoped MonObj TensorProduct
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsSpectral.ChainPoint (pushPoints pushPoints_disjoint)
open LanglandsStatement.ChainPoint.Sanity (functionsTestHom_square)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **A chain whose bundles agree at all cuts is, smooth locally, that of trivial bundles.** -/
theorem exists_hom_trivialChain (A : ChainPoint.{u, w} X (hopfGroup k H))
    (hA : ∀ n n' : ChainNode A.operation, UnitLocus.CutsExtend A n n')
    (h : (colour A.operation).isHecke = true) :
    ∃ (W : CommAlgCat.{u} k) (x : Label A.operation → (testScheme W ⟶ X))
      (hx : IsClusterDisjoint X (colour A.operation) x)
      (F : ChainPoint.Hom A (UnitSection.trivialChain H A.operation x hx)),
      F.operation = 𝟙 _ ∧ F.map.hom.toRingHom.Smooth ∧
      Function.Surjective (PrimeSpectrum.comap F.map.hom.toRingHom) := by
  let N : ChainNode A.operation := aroundAll (topNode h) ∅
  have hN (W : CommAlgCat.{u} k) (x : Label A.operation → (testScheme W ⟶ X)) :
      (N.disc x).punctured = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
    obtain ⟨_, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hp
    exact hi.elim
  obtain ⟨W, θ, hθ, hW, hsec⟩ := exists_section_after_smooth_cover (N.disc A.points)
    (hN _ _) (A.torsor N)
  let x := pushPoints A (𝟙 A.operation) θ
  have hx : IsClusterDisjoint X (colour A.operation) x := pushPoints_disjoint A (𝟙 A.operation) θ
  let B := UnitSection.trivialChain H A.operation x hx
  have hp (i) : B.points i = testHom θ ≫ A.points (labelMap (𝟙 A.operation) i) := rfl
  let φ : N.disc A.points ⟶ N.disc x := ChainNode.discHom A.disjoint (ChainNode.lift_id N).ge ≫
    ChainPoint.liftDiscHom (B := B) (𝟙 A.operation) θ hp N
  obtain ⟨s, hs⟩ := hsec (N.disc x) φ (hN _ _) (𝟙 W)
    ((Category.comp_id θ).trans (Category.id_comp θ).symm)
  obtain ⟨m₀, -⟩ := exists_mapOver_of_section (Q := B.torsor N) (P := A.torsor N)
    (f := functionsTestHom X φ) (lift (𝟙 _) (toUnit _ ≫ η)) (lift_fst _ _) s hs
  choose d hd t ht using fun c => hA (topNode h) c
  let e (c : ChainNode A.operation) := le_topNode h c ∅
  let δ : (topNode h).disc A.points ⟶ (topNode h).disc x :=
    ChainNode.discHom A.disjoint (ChainNode.lift_id (topNode h)).ge ≫
      ChainPoint.liftDiscHom (B := B) (𝟙 A.operation) θ hp (topNode h)
  let T : SchemeTorsor.MapOver (functionsTestHom X δ) (B.torsor (topNode h))
      (A.torsor (topNode h)) :=
    (A.restrict (e (topNode h))).lift ((B.restrict (e (topNode h))).compOver m₀ rfl) _
      (functionsTestHom_square (ChainNode.discHom A.disjoint (e (topNode h))) δ φ
        (ChainNode.discHom hx (e (topNode h))) (by
          exact (Category.id_comp _).trans (Category.comp_id _).symm))
  have hT : T.hom ≫ (A.restrict (e (topNode h))).hom = (B.restrict (e (topNode h))).hom ≫ m₀.hom :=
    SchemeTorsor.MapOver.lift_hom_fst _ _ _ _
  have key {P Q R S U V : Over (Spec (CommRingCat.of k))} (b : P ⟶ Q) (m : Q ⟶ R) (t : R ⟶ S)
      (r : S ⟶ U) (T : P ⟶ V) (a : V ⟶ R) (a' : V ⟶ S) (h : T ≫ a = b ≫ m) (h' : a ≫ t = a') :
      b ≫ (m ≫ t) ≫ r = (T ≫ a') ≫ r := by
    rw [← h', ← Category.assoc T a t, h, Category.assoc, Category.assoc, Category.assoc]
  obtain ⟨F, ho, hm, -⟩ := Hecke.exists_chainHom_of_cuts (A := A) (B := B) h (𝟙 A.operation) θ hp
    (T.compOver (A.restrict (ChainNode.lift_id (topNode h)).le)
      (ChainPoint.functionsTestHom_comp _ _ _ (by
        exact (Category.id_comp _).trans (Category.id_comp θ))))
    (fun c => (m₀.compOver (t c) (ChainPoint.functionsTestHom_comp _ _ (d c ≫ φ) rfl)).compOver
      (A.restrict (ChainNode.lift_id (aroundAll c ∅)).le)
      (ChainPoint.functionsTestHom_comp _ _ _ (by
        show 𝟙 _ ≫ (d c).map ≫ 𝟙 _ ≫ θ = θ
        rw [hd]
        simp)))
    fun c => (key _ _ _ _ _ _ _ hT (ht c)).trans
      ((ChainPoint.comp_restrict T.hom _ _).trans (ChainPoint.comp_restrict T.hom _ _).symm)
  refine ⟨W, x, hx, F, ho, ?_, ?_⟩
  · rw [hm]
    exact hθ
  · rw [hm]
    exact hW

variable [ConnectedSpace (PrimeSpectrum H)]

/-- **A chain with roots over one of trivial bundles has, smooth locally, roots of square one.** -/
theorem exists_hom_trivialRoots_of_chain (hH : IsReductive k H)
    (A : RootedChainPoint.{u, u + 1} k H X)
    {W : CommAlgCat.{u} k} {x : Label A.chain.operation → (testScheme W ⟶ X)}
    {hx : IsClusterDisjoint X (colour A.chain.operation) x}
    (F : ChainPoint.Hom A.chain (UnitSection.trivialChain H A.chain.operation x hx))
    (ho : F.operation = 𝟙 _) (p : PrimeSpectrum W) :
    ∃ (S : CommAlgCat.{u} k) (y : Label A.chain.operation → (testScheme S ⟶ X))
      (hy : IsClusterDisjoint X (colour A.chain.operation) y)
      (m : A ⟶ tupleRoots A.chain.operation y hy hH) (f : W ⟶ S),
      (RootedChainPoint.Hom.chain m).operation = 𝟙 _ ∧
      (RootedChainPoint.Hom.chain m).map = F.map ≫ f ∧ f.hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap f.hom.toRingHom) := by
  have hpush {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
      {D : RootSet A.operation} {E : RootSet B.operation} (h : RootSet.IsComap f.operation D E) :=
    exists_runPushMap hH f h
  have hD (D : RootSet A.chain.operation) : RootSet.IsComap F.operation D D := by
    rw [ho]
    exact RootSet.isComap_id_iff.2 rfl
  let B := UnitSection.trivialChain H A.chain.operation x hx
  let q (D : RootSet A.chain.operation) :
      A.root D ⊗[A.chain.algebra] A.root D →ₛₗ[F.map.hom.toRingHom] B.algebra :=
    (UnitSection.runScalar H A.chain.operation x hx D).comp
      ((Hecke.runPush hpush F (hD D)).comp (A.square D))
  have := A.invertible
  have : Finite (RootSet A.chain.operation) :=
    Finite.of_injective RootSet.carrier fun _ _ => RootSet.ext
  obtain ⟨S, f, hf, hp, hr⟩ := exists_smooth_roots (W := B.algebra) q (fun D => by
    have e : Set.range (q D) = UnitSection.runScalar H A.chain.operation x hx D ''
        Set.range (Hecke.runPush hpush F (hD D)) := by
      rw [← Set.range_comp, ← (A.square_bijective D).surjective.range_comp]
      rfl
    rw [e]
    exact (Submodule.span_image _).trans (by
      rw [Hecke.span_runPush, Submodule.map_top, LinearMap.range_eq_top]
      exact (UnitSection.runScalar_bijective hH _ x hx D).surjective)) p
  choose r hr using hr
  let y := pushPoints B (𝟙 A.chain.operation) f
  have hy : IsClusterDisjoint X (colour A.chain.operation) y :=
    pushPoints_disjoint B (𝟙 A.chain.operation) f
  let t := UnitSection.trivialChainMap H A.chain.operation x hx (𝟙 A.chain.operation) f y hy
    fun _ => rfl
  have hc : (ChainPoint.Hom.comp F t).operation = 𝟙 _ := (Category.comp_id _).trans ho
  obtain ⟨m, hm⟩ := exists_hom_multiplicativeRoots hH (UnitSection.trivialChain H _ y hy)
    (fun D => UnitSection.runScalar H A.chain.operation y hy D)
    (fun D => UnitSection.runScalar_bijective hH A.chain.operation y hy D)
    (fun h _ _ _ e => UnitSection.isRunComposite_of_runScalar_eq_mul A.chain.operation y hy hH h e)
    (ChainPoint.Hom.comp F t) fun {D E} h => by
      obtain rfl : D = E := RootSet.isComap_id_iff.1 (hc ▸ h)
      have h₁ : RootSet.IsComap t.operation D D := RootSet.isComap_id_iff.2 rfl
      refine ⟨r D, fun a b w hw => ?_⟩
      have h₂ := (Hecke.isRunPushed_iff hpush t h₁).2
        (rfl : _ = Hecke.runPush hpush t h₁ (Hecke.runPush hpush F (hD D) (A.square D (a ⊗ₜ b))))
      have e := ((Hecke.isRunPushed_iff hpush _ h).1 hw).trans ((Hecke.isRunPushed_iff hpush _ h).1
        (LanglandsSpectral.isRunPushed_comp F t (hD D) h₁ h
          ((Hecke.isRunPushed_iff hpush F _).2 rfl) h₂)).symm
      rw [e]
      exact (UnitSection.runScalar_of_isRunPushed hH A.chain.operation x hx A.chain.operation y hy
        t h₁ h₂).trans (hr D a b).symm
  refine ⟨S, y, hy, m, f, ?_, ?_, hf, hp⟩
  · rw [hm]
    exact hc
  · rw [hm]
    rfl

/-- **A chain with roots whose bundles agree at all cuts is, smooth locally, the chain of trivial
bundles with the roots of square one.** -/
theorem exists_hom_trivialRoots (hH : IsReductive k H) (A : RootedChainPoint.{u, u + 1} k H X)
    (hA : ∀ n n' : ChainNode A.chain.operation, UnitLocus.CutsExtend A.chain n n')
    (p : PrimeSpectrum A.chain.algebra) :
    ∃ (S : CommAlgCat.{u} k) (x : Label A.chain.operation → (testScheme S ⟶ X))
      (hx : IsClusterDisjoint X (colour A.chain.operation) x)
      (m : A ⟶ tupleRoots A.chain.operation x hx hH),
      (RootedChainPoint.Hom.chain m).operation = 𝟙 _ ∧
      (RootedChainPoint.Hom.chain m).map.hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (RootedChainPoint.Hom.chain m).map.hom.toRingHom) := by
  by_cases h : (colour A.chain.operation).isHecke = true
  · obtain ⟨W, x, hx, F, ho, hF, hW⟩ := exists_hom_trivialChain A.chain hA h
    obtain ⟨p, rfl⟩ := hW p
    obtain ⟨S, y, hy, m, f, hm, hf, hfs, ⟨p, rfl⟩⟩ :=
      exists_hom_trivialRoots_of_chain hH A F ho p
    refine ⟨S, y, hy, m, hm, ?_, p, ?_⟩
    · rw [hf]
      exact hF.comp hfs
    · rw [hf]
      rfl
  · have hp (i) : A.chain.points i = testHom (𝟙 A.chain.algebra) ≫
        A.chain.points (labelMap (𝟙 A.chain.operation) i) := by
      rw [PuncturedDiscData.testHom_id, Category.id_comp, labelMap_id]
    exact ⟨A.chain.algebra, A.chain.points, A.chain.disjoint,
      { chain :=
          { operation := 𝟙 _
            map := 𝟙 _
            points_eq := hp
            torsor := fun n => absurd n.isHecke h
            naturality := fun {n _} _ => absurd n.isHecke h }
        root := fun {D _} _ => absurd D.isHecke h
        span_root := fun {D _} _ => absurd D.isHecke h
        root_square := fun {D _} _ => absurd D.isHecke h
        root_mul := fun {D _ _ _ _ _} _ _ _ _ _ _ _ => absurd D.isHecke h }, rfl,
      RingHom.Smooth.id _, p, rfl⟩

end SatakeTheory
