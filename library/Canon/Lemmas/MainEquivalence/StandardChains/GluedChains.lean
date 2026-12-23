import Canon.Lemmas.MainEquivalence.Hecke.DiscChains
import Canon.Lemmas.MainEquivalence.StandardChains.EquationFunctions
import Canon.Lemmas.MainEquivalence.StandardChains.GluedMoves

/-!
# Chains on discs of modifications that are glued by a cocharacter

Let a bundle on a curve be modified along a tuple of points, and let the modification be glued by
the value of a cocharacter at the product of equations of the points.  A chain on the disc around
the points whose two bundles and whose modification come from the curve is an image of the standard
chain of the equations.

## Main results

* `MainEquivalence.isGluedBy_mk`: modifications that are glued by a cocharacter, by their parts.
* `MainEquivalence.restrict_discToCut`: bundles on discs and on the curve.
* `MainEquivalence.exists_chainHom_of_isGluedBy`: the map from the standard chain.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open ClassicalLanglands LanglandsStatement LanglandsSpectral FactorisationOperation
open LanglandsTheory (aroundAll cocharacterPoint_comp)
open LanglandsTheory.ChainMoves
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsStatement.ChainPoint (startNode endNode)
open LanglandsStatement.GrassmannianPoint (cocharacterPoint)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence
open SatakeTheory.CoarseFunctor (discToCut discToCut_hom)
open SatakeTheory.Tori (restrict_nodeToCut)

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {κ : Λ →+ ℤ}

/-- A modification that is glued by a cocharacter, by its parts. -/
theorem isGluedBy_mk {ι : Type} [Fintype ι] {R : CommAlgCat.{u} k}
    {x : ULift.{u} ι → (testScheme R ⟶ X)}
    {P Q : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)}
    {β : P.pullback (graphsComplementι x) ≅ Q.pullback (graphsComplementι x)}
    (h : IsGluedBy T κ (⟨R, x, P, Q, β⟩ : HeckePoint X (hopfGroup k H) (ULift.{u} ι))) :
    ∃ (f : ι → functionsFunctor.obj (tupleDisc (x ∘ ULift.up) ∅))
      (v : (functionsFunctor.obj (tupleDisc (x ∘ ULift.up) Set.univ) : Type u)ˣ)
      (s : tupleDiscScheme (x ∘ ULift.up) ∅ ⟶ P.tot)
      (t : tupleDiscScheme (x ∘ ULift.up) ∅ ⟶ Q.tot)
      (w : tupleDiscScheme (x ∘ ULift.up) Set.univ ⟶ (P.pullback (graphsComplementι x)).tot),
      IsDiscEquation x f ∧ (offPoints (x ∘ ULift.up)).hom (∏ i, f i) = v ∧
        s ≫ P.proj = tupleDiscToCurve x ∧ t ≫ Q.proj = tupleDiscToCurve x ∧
        w ≫ P.pullbackFst _ = tuplePuncture (x ∘ ULift.up) ≫ s ∧
        (lift w (cocharacterPoint T κ v) ≫ (P.pullback _).act) ≫ β.hom.hom ≫ Q.pullbackFst _ =
          tuplePuncture (x ∘ ULift.up) ≫ t :=
  h

variable {A : GlobalChain.{u, u + 1} X (hopfGroup k H)}
  {B : ColourChain.{u, u + 1} X (hopfGroup k H)} (φ : CrossChain A B)

omit [IsAlgClosed k] in
/-- The maps from bundles on discs to bundles on the curve commute with restriction. -/
theorem restrict_discToCut {n n' : ChainNode B.chain.operation} (h : n ≤ n')
    (hn : n'.support.Nonempty) {c : GlobalCut A.operation} (h₀ : c.1 ≤ φ.operation.lift (B.node n))
    (h₁ : c.1 ≤ φ.operation.lift (B.node n')) :
    (B.chain.restrict h).hom ≫ (discToCut φ n h₀).hom = (discToCut φ n' h₁).hom := by
  rw [discToCut_hom, discToCut_hom, ← Category.assoc, φ.naturality h hn, Category.assoc,
    restrict_nodeToCut]

variable [LocallyOfFinitePresentation (hopfGroup k H).hom] {ρ : FactorisationOperation.{u + 1}}
  {d c : GlobalCut A.operation} {l : ULift.{u} (Label ρ) → Fin A.operation.tgt.size}
  {β : (cutWhole A d).pullback (graphsComplementι fun i => A.points (l i)) ≅
    (cutWhole A c).pullback (graphsComplementι fun i => A.points (l i))}
  (hC : IsGluedBy T κ (⟨A.algebra, fun i => A.points (l i), cutWhole A d, cutWhole A c, β⟩ :
    HeckePoint X (hopfGroup k H) (ULift.{u} (Label ρ))))
  (hx : IsClusterDisjoint X (colour ρ) fun i => A.points (l ⟨i⟩))
  {e : Fin ρ.src.index.card → Label ρ → ℤ} (he : ∀ a j, e a j ≠ 0 → Reaches ρ a j)
  (he' : ∀ i, setMultiplicity e (heckeInputs ρ) i = 1)
  (hB : (colour B.chain.operation).isHecke = true)
  (h₀₁ : ∀ c : ChainNode B.chain.operation, aroundAll c ∅ = aroundAll (startNode hB) ∅ ∨
    aroundAll c ∅ = aroundAll (endNode hB) ∅)
  {o : ρ ⟶ B.chain.operation} (ho : inputsBelow o = heckeInputs ρ)
  (ho' : Function.Surjective (labelMap o))
  (hp : ∀ i, B.chain.points i = testHom φ.map ≫ A.points (l ⟨labelMap o i⟩))
  (h₀ : d.1 ≤ φ.operation.lift (B.node (aroundAll (startNode hB) ∅)))
  (h₁ : c.1 ≤ φ.operation.lift (B.node (aroundAll (endNode hB) ∅)))
  (h₂ : d.1 ≤ φ.operation.lift (B.node (topNode hB)))
  (h₃ : c.1 ≤ φ.operation.lift (B.node (topNode hB)))
  (hβ : ∀ {z : Disc B.chain (topNode hB) ⟶ graphsComplement fun i => A.points (l i)}
    (hz : z ≫ graphsComplementι (fun i => A.points (l i)) =
      (φ.restriction (topNode hB)).base ≫ nodeι A.points _),
    Matches β (discToCut φ (topNode hB) h₂) (discToCut φ (topNode hB) h₃) z hz)

include hC he' h₀₁ ho ho' hp h₀ h₁ hβ in
/-- **The chain on discs of a modification that is glued by a cocharacter** is an image of the
standard chain of equations of the points. -/
theorem exists_chainHom_of_isGluedBy :
    ∃ (z : LabelFunctions hx) (m : ChainPoint.Hom ((z.units e he).chain T κ) B.chain),
      m.operation = o ∧ ∀ i (n : ChainNode ρ), n.support = {i} →
        graphsFunctionsIdeal (n.disc fun i => A.points (l ⟨i⟩)) = Ideal.span {z.fn i n} := by
  obtain ⟨E, v, s, t, w, hE, hv, hs, ht, hw, ha⟩ := isGluedBy_mk hC
  let x : Label ρ → (testScheme A.algebra ⟶ X) := fun i => A.points (l ⟨i⟩)
  let δ₀ : tupleDisc x ∅ ⟶ (aroundAll (startNode hB) ∅).disc B.chain.points :=
    toNodeDisc (s := ∅) hx (fun _ h => h.elim) ≫ nodeLift o φ.map hp _
  let δ₁ : tupleDisc x ∅ ⟶ (aroundAll (endNode hB) ∅).disc B.chain.points :=
    toNodeDisc (s := ∅) hx (fun _ h => h.elim) ≫ nodeLift o φ.map hp _
  let δ : tupleDisc x Set.univ ⟶ (topNode hB).disc B.chain.points :=
    toNodeDisc hx (fun i _ _ => by
      obtain ⟨j, rfl⟩ := ho' i
      exact ⟨j, Set.mem_univ j, rfl⟩) ≫ nodeLift o φ.map hp _
  have e₀ : δ₀.map = φ.map := Category.id_comp _
  have e₁ : δ₁.map = φ.map := Category.id_comp _
  have e₂ : δ.map = φ.map := Category.id_comp _
  let r : tupleDisc x ∅ ⟶ tupleDisc x Set.univ := tupleDiscHom (𝟙 _)
    (fun i => by rw [PuncturedDiscData.testHom_id, Category.id_comp]) (Set.subset_univ ∅)
  have e₃ : (r ≫ δ).map = φ.map := (Category.id_comp _).trans e₂
  have hz := tuplePuncturedToCurve_eq (l := l) φ e₃ e₂
  have hw' : w ≫ ((cutWhole A d).pullback (graphsComplementι fun i => A.points (l i))).proj =
      tuplePuncturedToCurve fun i => A.points (l i) := by
    refine graphsComplement.hom_ext ?_
    rw [Category.assoc, ← SchemeTorsor.pullbackFst_proj, ← Category.assoc, hw, Category.assoc, hs,
      tuplePuncturedToCurve_ι]
  have hr {n : ChainNode B.chain.operation} (hn : n ≤ topNode hB)
      {δ' : tupleDisc x ∅ ⟶ n.disc B.chain.points} (e' : δ'.map = φ.map) :
      discMap hn ≫ functionsTestHom X δ' = functionsTestHom X δ ≫ tuplePuncture x :=
    (ChainPoint.functionsTestHom_comp _ _ (r ≫ δ) ((Category.comp_id _).trans
      (e'.trans e₃.symm))).trans (ChainPoint.functionsTestHom_comp _ _ _ rfl).symm
  obtain ⟨s₀, hs₀, s₁, hs₁, hM⟩ := exists_isMove_of_matches (B := B.chain)
    (le_topNode hB (startNode hB) ∅) (le_topNode hB (endNode hB) ∅)
    (discToCut φ _ h₀) (discToCut φ _ h₁)
    (restrict_discToCut φ _ ⟨⟨0, Nat.succ_pos _⟩, Set.mem_univ _⟩ _ h₂)
    (restrict_discToCut φ _ ⟨⟨0, Nat.succ_pos _⟩, Set.mem_univ _⟩ _ h₃)
    (hβ hz) hs ht hw ha
    (p₀ := functionsTestHom X δ₀) (tupleDiscToCurve_eq (l := l) φ e₀)
    (p₁ := functionsTestHom X δ₁) (tupleDiscToCurve_eq (l := l) φ e₁)
    (p := functionsTestHom X δ) (congrArg (functionsTestHom X δ ≫ ·) hw') (hr _ e₀) (hr _ e₁)
  have hu : (functionsFunctor.map (nodeLift o φ.map hp (topNode hB))).hom
      (∏ i, (equationFunctions hx hE).fn i ((topNode hB).lift o)) = mapUnit δ v := by
    refine (congrArg (functionsFunctor.map (nodeLift o φ.map hp (topNode hB))).hom
      (map_prod (functionsFunctor.map (toNodeDisc (s := ∅) (n := (topNode hB).lift o) hx
        fun _ h => h.elim)).hom E Finset.univ).symm).trans ?_
    exact (map_map_functions (f₂ := r) (g₂ := δ) ((Category.id_comp _).trans e₃.symm) _).trans
      (congrArg (functionsFunctor.map δ).hom hv)
  obtain ⟨m, hm, -⟩ := exists_chainHom_of_isMove (T := T) (κ := κ) (equationFunctions hx hE) he
    he' hB h₀₁ ho ho' hp hu (hs₀ := hs₀) (hs₁ := hs₁)
    ((cocharacterPoint_comp (P := T) κ v (functionsFunctor.map δ)) ▸ hM)
  exact ⟨_, m, hm, fun i n hn => graphsFunctionsIdeal_equationFunctions hx hE hn⟩

end MainEquivalence

end
