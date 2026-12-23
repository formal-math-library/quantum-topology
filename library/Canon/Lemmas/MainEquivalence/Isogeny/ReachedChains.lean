import Canon.Lemmas.LanglandsTheory.LoopFamilies.ChainCuts
import Canon.Lemmas.LanglandsTheory.Translations.LoopMoves
import Canon.Lemmas.MainEquivalence.Isogeny.ReachedNodes

/-!
# Chains all of whose cuts are reached

A chain of modifications at one point all of whose bundles are reached from a section by moves that
come from the first group of an isogeny is induced by a chain of the first group: glue trivial
bundles by these moves.

## Main results

* `MainEquivalence.exists_hom_loopsChain`: the map to the chain induced by the glued one.
* `MainEquivalence.exists_chain_of_isReached`: the chain of the first group.
-/

noncomputable section

universe u w

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement FactorisationOperation
open SatakeTheory.MainEquivalence (isogenyHom)
open LanglandsTheory (aroundAll)
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsTheory.ChainMoves LanglandsTheory.LoopFamilies LanglandsTheory.Translations
open scoped MonObj

namespace MainEquivalence

/-- The moves of the unit sections of a chain glued by loops, where the point is removed. -/
theorem isMove_loopsChain_top {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] {ρ : FactorisationOperation.{w}}
    {hρ : (colour ρ).isHecke = true} [Subsingleton (Label ρ)] {R : CommAlgCat.{u} k}
    {x : testScheme R ⟶ X} {g : Set (Fin ρ.src.index.card) → Loop (G := G) hρ x} {n m : ChainNode ρ}
    (hn : n ≤ topNode hρ) (hm : m ≤ topNode hρ)
    (hs : unitSectionAt (G := G) (x := x) n ≫ ((loopsChain hρ x g).torsor n).proj = 𝟙 _)
    (ht : unitSectionAt (G := G) (x := x) m ≫ ((loopsChain hρ x g).torsor m).proj = 𝟙 _) :
    IsMove (C := loopsChain hρ x g) (N := topNode hρ) hn hm hs ht
      ((g n.inputs)⁻¹ * g m.inputs) := by
  have hg (U) : frameAt g U (topNode hρ) = g U :=
    (dif_pos subset_rfl).trans ((congrArg (· ≫ g U)
      (ChainPoint.Sanity.functionsTestHom_eq_id (D := (topNode hρ).disc fun _ => x) _ rfl)).trans
        (Category.id_comp _))
  have h := isMove_loopsChain (N := topNode hρ) hn hm hs ht
  rwa [hg, hg] at h

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁}

variable (φ) in
/-- Quotients of points along a homomorphism. -/
theorem comp_inv_mul {Y Z : Over (Spec (CommRingCat.of k))} (t : Y ⟶ Z)
    (a b : Z ⟶ hopfGroup k H₁) : ((t ≫ a)⁻¹ * (t ≫ b)) ≫ isogenyHom φ =
      t ≫ ((a ≫ isogenyHom φ)⁻¹ * (b ≫ isogenyHom φ)) := by
  have := BorelTorus.isMonHom_algHomEquivSpec φ
  simp [MonObj.mul_comp, MonObj.comp_mul, GrpObj.inv_comp, GrpObj.comp_inv]

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A : ChainPoint.{u, w} X (hopfGroup k H₂)} [Subsingleton (Label A.operation)]
  {hA : (colour A.operation).isHecke = true} {l : ChainNode A.operation}
  {hl : l ≤ (topNode hA).lift (𝟙 _)} {r : Disc A l ⟶ (A.torsor l).tot}
  {hr : r ≫ (A.torsor l).proj = 𝟙 _}

/-- **The map to the chain induced by a chain glued by loops** given by the moves. -/
theorem exists_hom_loopsChain [Flat (hopfGroup k H₁).hom]
    [LocallyOfFinitePresentation (hopfGroup k H₁).hom] {x : testScheme A.algebra ⟶ X}
    {g : Set (Fin A.operation.src.index.card) → Loop (G := hopfGroup k H₁) hA x}
    (T : InducedBundles φ (loopsChain hA x g))
    (hp : ∀ i, x = testHom (𝟙 A.algebra) ≫ A.points (labelMap (𝟙 A.operation) i))
    {d : ((topNode hA).lift (𝟙 _)).disc A.points ⟶ (topNode hA).disc fun _ => x}
    (hd : d.map = 𝟙 _) (h : ∀ c : ChainNode A.operation,
      ∃ (s : Disc A ((aroundAll c ∅).lift (𝟙 _)) ⟶ (A.torsor ((aroundAll c ∅).lift (𝟙 _))).tot)
        (hs : s ≫ (A.torsor ((aroundAll c ∅).lift (𝟙 _))).proj = 𝟙 _)
        (b : Disc A ((topNode hA).lift (𝟙 _)) ⟶ hopfGroup k H₁),
        IsMove hl (ChainNode.lift_monotone (𝟙 _) (le_topNode hA c ∅)) hr hs (b ≫ isogenyHom φ) ∧
          g c.inputs = functionsTestHom X d ≫ b) :
    ∃ f : ChainPoint.Hom A T.chain, f.operation = 𝟙 _ ∧ f.map = 𝟙 _ := by
  choose s hs b hb hg using h
  have hu (n : ChainNode A.operation) : unitSectionAt (G := hopfGroup k H₁) (x := x) n ≫
    ((loopsChain hA x g).torsor n).proj = 𝟙 _ := lift_fst _ _
  let c₀ := topNode hA
  have ed : functionsTestHom X d = topMap (A := A) (B := T.chain) hA hp :=
    ChainPoint.functionsTestHom_congr hd
  obtain ⟨f, h₁, h₂, -⟩ := exists_chainHom_of_cutMoves (A := A) (B := T.chain) (h' := hA)
    (o := 𝟙 A.operation) (g := 𝟙 A.algebra) (hp := hp) (c₀ := c₀) (hsA₀ := hs c₀)
    (hsB₀ := T.section_proj (hu (aroundAll c₀ ∅))) fun c =>
      ⟨s c, hs c, _, T.section_proj (hu (aroundAll c ∅)), _, (hb c₀).symm.trans (hb c), by
        have e : ((g c₀.inputs)⁻¹ * g c.inputs) ≫ isogenyHom φ = topMap (A := A) (B := T.chain)
            hA hp ≫ ((b c₀ ≫ isogenyHom φ)⁻¹ * (b c ≫ isogenyHom φ)) := by
          rw [hg c₀, hg c]
          exact (comp_inv_mul φ (functionsTestHom X d) (b c₀) (b c)).trans
            (congrArg (fun z => z ≫ ((b c₀ ≫ isogenyHom φ)⁻¹ * (b c ≫ isogenyHom φ))) ed)
        exact Eq.mp (congrArg _ e) (T.isMove (isMove_loopsChain_top (g := g) (le_topNode hA c₀ ∅)
          (le_topNode hA c ∅) (hu _) (hu _)))⟩
  exact ⟨f, h₂, h₁⟩

/-- **A chain all of whose cuts are reached is induced** by a chain of the first group. -/
theorem exists_chain_of_isReached [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
    (h : ∀ c : ChainNode A.operation, IsReached φ hl hr ((aroundAll c ∅).lift (𝟙 _))) :
    ∃ (P : ChainPoint.{u, w} X (hopfGroup k H₁)) (eo : P.operation = A.operation)
      (ea : P.algebra = A.algebra) (f : A ⟶ (chainFunctor φ X).obj P),
      ChainPoint.Hom.operation f = eqToHom eo.symm ∧ ChainPoint.Hom.map f = eqToHom ea.symm := by
  have : Flat (hopfGroup k H₁).hom := (HasRingHomProperty.Spec_iff (P := @Flat)).2
    (RingHom.flat_algebraMap_iff.2 (inferInstanceAs (Module.Flat k H₁)))
  have : LocallyOfFinitePresentation (hopfGroup k H₁).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
      (RingHom.finitePresentation_algebraMap.2
        (Algebra.FinitePresentation.of_finiteType.1 inferInstance))
  let x := A.points (0 : Fin ((colour A.operation).size + 1))
  have hx (i : Label A.operation) : x = testHom (𝟙 A.algebra) ≫ A.points i := by
    rw [PuncturedDiscData.testHom_id, Category.id_comp]
    exact congrArg A.points (Subsingleton.elim _ _)
  let d : ((topNode hA).lift (𝟙 _)).disc A.points ⟶ (topNode hA).disc fun _ => x :=
    { map := 𝟙 _
      exists_eq := fun q hq => by
        obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
        exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨_, ⟨i, hi, rfl⟩, rfl⟩, (hx _).symm⟩
      mem_punctured := fun q hq => by
        obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
        exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨i, hi, hx _⟩) }
  have : Nonempty (ChainNode A.operation) := ⟨topNode hA⟩
  choose hn s hs b hb using h
  let cut : Set (Fin A.operation.src.index.card) → ChainNode A.operation :=
    Function.invFun ChainNode.inputs
  let g (U : Set (Fin A.operation.src.index.card)) : Loop (G := hopfGroup k H₁) hA x :=
    functionsTestHom X d ≫ b (cut U)
  have key (n : ChainNode A.operation) (hn' : n ≤ topNode hA) (U) (hc : aroundAll (cut U) ∅ = n) :
      ∃ (s : Disc A (n.lift (𝟙 _)) ⟶ (A.torsor (n.lift (𝟙 _))).tot)
        (hs : s ≫ (A.torsor (n.lift (𝟙 _))).proj = 𝟙 _)
        (b : Disc A ((topNode hA).lift (𝟙 _)) ⟶ hopfGroup k H₁),
        IsMove hl (ChainNode.lift_monotone (𝟙 _) hn') hr hs (b ≫ isogenyHom φ) ∧
          g U = functionsTestHom X d ≫ b := by
    subst hc
    exact ⟨s _, hs _, b _, hb _, rfl⟩
  obtain ⟨f, h₁, h₂⟩ := exists_hom_loopsChain (induced φ (loopsChain hA x g)) (fun i => hx _)
    (d := d) rfl fun c => key (aroundAll c ∅) (le_topNode hA c ∅) c.inputs
      (ChainNode.ext rfl rfl (Function.invFun_eq (f := ChainNode.inputs) ⟨c, rfl⟩))
  exact ⟨loopsChain hA x g, rfl, rfl, f, h₁, h₂⟩

end MainEquivalence
