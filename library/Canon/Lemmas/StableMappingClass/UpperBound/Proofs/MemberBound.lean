import Canon.Lemmas.StableMappingClass.Classifying.Proofs.Component
import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.EdgeHomology
import Canon.Lemmas.StableMappingClass.RationalLoop.Rank
import Canon.Lemmas.StableMappingClass.SpectrumSpheres.Proofs.Main
import Canon.Lemmas.StableMappingClass.UpperBound.Proofs.ComplexTower
import Canon.Lemmas.StableMappingClass.UpperBound.Proofs.Transport
import Canon.Lemmas.StableMappingClass.UpperBound.Proofs.Vertices

/-!
# The bound from members over the empty manifold

Over the empty manifold the members of genus in the range are seen in the first stage of a tower
of circles, and stay seen in the later ones.  So the bound of the tower bounds the rational
cohomology of the mapping class groups of surfaces with one boundary circle.

## Main results

* `StableMappingClass.UpperBound.rank_groupCohomology_mod_le_of_circles`
-/

open Bundle CategoryTheory Simplicial Opposite Set Function Topology
open HigherCat HigherBord CobordismProgram CobordismProgram.Descent CobordismProgram.Bisimplicial
open CobordismProgram.LongManifold
open AlgebraicTopology (eulerCharacteristic)
open StableMappingClass.GroupCompletion StableMappingClass.TimeBounded StableMappingClass.Trace
open StableMappingClass.PositiveBoundary (slice mem_slice_iff IsPositiveBordism)
open StableMappingClass.Classifying (Marking homSSet barSSet)
open StableMappingClass.HomSpaces
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.UpperBound

variable {A B : CobObj ComplexModel ComplexFibre 2 0} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S]

/-- Over an empty incoming end a connected outgoing end is all the boundary. -/
theorem card_endSet_eq_one (hA : A.cylinder = ∅)
    (hB : IsConnected (slice B.cylinder (ExtSimplex.vertex 0) ∩
      {p | p.2 = B.time (ExtSimplex.vertex 0)})) :
    Nat.card (_root_.ConnectedComponents ↥(endSet A B)) = 1 := by
  have e : endSet A B = slice B.cylinder (ExtSimplex.vertex 0) ∩
      {p | p.2 = B.time (ExtSimplex.vertex 0)} := by
    refine (union_eq_right (s := _ ∩ _)).2 fun p hp => ?_
    obtain ⟨z, hz, -⟩ := mem_slice_iff.1 hp.1
    exact absurd hz (by rw [hA]; exact notMem_empty z)
  rw [e]
  have := isConnected_iff_connectedSpace.1 hB
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩

/-- **A member over the empty manifold stays seen along the tower.** -/
theorem exists_component_injective {T : Tower complexNerve}
    (hinc : IsIncreasing T)
    (hconn : ∀ i s, IsConnected (slice (pointObj (T.vertex i)).cylinder s ∩
      {p | p.2 = (pointObj (T.vertex i)).time s}))
    (hedgeW : ∀ (i : ℕ) (W : Bordism (pointObj (T.vertex i)) (pointObj (T.vertex (i + 1)))),
      chainGraph ((T.edge i).app _ (point (op ⦋0⦌)) :
          BoundedChain ComplexModel ComplexFibre 2 1 0) = some W.graph → IsPositiveBordism W)
    {a : Δ[0] ⟶ complexNerve.obj (op ⦋0⦌)} (ha : (pointObj a).cylinder = ∅)
    (ht : ∀ j, (pointObj a).time (ExtSimplex.vertex 0) <
      (pointObj (T.vertex j)).time (ExtSimplex.vertex 0))
    [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] {o : Manifold.Orientation (𝓡∂ 2) S}
    (K : Marking (pointObj a) (pointObj (T.vertex 0)) S) (hK : IsPositiveBordism K.base)
    (ho : IsStructureOriented K.base.graph K.emb o) {g d : ℕ} (hS : Surface.IsOfType S g 1 0)
    (hd : 3 * d + 3 ≤ g) :
    ∃ ι : (K.component : SSet.{0}) ⟶
        (T.fibreSequence hasExtensions_complexNerve (op ⦋0⦌) a).obj 0,
      ∀ j (hj : 0 ≤ j), IsHomologyInjectiveIn ℚ d
        (ι ≫ (T.fibreSequence hasExtensions_complexNerve (op ⦋0⦌) a).map (homOfLE hj)) := by
  have := hS.connectedSpace
  let st := fun j => stageToHom (T := T) hasExtensions_complexNerve a (ht j)
  have hiso : IsIso (st 0) := by
    have : ∀ L, IsIso ((st 0).app L) := fun L =>
      (isIso_iff_bijective _).2 (bijective_stageToHom hasExtensions_complexNerve a (ht 0) L)
    exact NatIso.isIso_of_isIso_app _
  let ι : (K.component : SSet.{0}) ⟶
      (T.fibreSequence hasExtensions_complexNerve (op ⦋0⦌) a).obj 0 :=
    SSet.Subcomplex.homOfLE (fun D y hy =>
      ((component_le_eulerPart K (hconn 0 _).nonempty) D hy).1) ≫ inv (st 0)
  refine ⟨ι, ?_⟩
  have main : ∀ j, ∃ (S' : Type) (_ : TopologicalSpace S')
      (_ : ChartedSpace (EuclideanHalfSpace 2) S')
      (_ : IsManifold (𝓡∂ 2) ∞ S') (_ : T2Space S') (_ : CompactSpace S')
      (K' : Marking (pointObj a) (pointObj (T.vertex j)) S')
      (o' : Manifold.Orientation (𝓡∂ 2) S') (g' : ℕ),
      IsPositiveBordism K'.base ∧ IsStructureOriented K'.base.graph K'.emb o' ∧
      Surface.IsOfType S' g' 1 0 ∧ g ≤ g' ∧
      ∃ u : (K.component : SSet.{0}) ⟶ K'.component, IsHomologyInjectiveIn ℚ d u ∧
        u ≫ K'.component.ι = (ι ≫ (T.fibreSequence hasExtensions_complexNerve (op ⦋0⦌) a).map
          (homOfLE (Nat.zero_le j))) ≫ st j ≫ (positiveHom _ _).ι := by
    intro j
    induction j with
    | zero =>
      refine ⟨S, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, K, o, g, hK, ho, hS, le_rfl, 𝟙 _, ?_, ?_⟩
      · intro z _ e he
        exact ⟨e, by rwa [chainMap_id] at he⟩
      · rw [show homOfLE (Nat.zero_le 0) = 𝟙 0 from rfl, CategoryTheory.Functor.map_id,
          Category.comp_id, Category.id_comp]
        simp only [ι, Category.assoc, IsIso.inv_hom_id_assoc]
        rfl
    | succ j ih =>
      obtain ⟨S', i₁, i₂, i₃, i₄, i₅, K', o', g', hK', ho', hS', hg', u, hu, hcomm⟩ := ih
      obtain ⟨W, hW⟩ := exists_edgeBordism hinc j
      obtain ⟨Sw, j₁, j₂, j₃, j₄, j₅, Kw, -, gw, rw', hKw, -, hSw, hrw⟩ :=
        exists_marking_connected W (hedgeW j W hW) (hconn (j + 1))
      obtain ⟨S₂, k₁, k₂, k₃, k₄, k₅, K₂, o₂, g₂, r₂, hK₂, ho₂, hS₂, -, hχ, hvc⟩ :=
        exists_step_right K' hK' ho' hS' le_rfl W (hedgeW j W hW) (hconn (j + 1))
      obtain rfl : 1 = r₂ :=
        (card_endSet_eq_one ha (hconn (j + 1) _)).symm.trans (card_circles_eq K₂ hS₂)
      obtain ⟨vc, hvc, hiso'⟩ := hvc d (hd.trans hg')
      refine ⟨S₂, k₁, k₂, k₃, k₄, k₅, K₂, o₂, g₂, hK₂ ▸ hK'.comp (hedgeW j W hW),
        hK₂.symm ▸ ho₂, hS₂, ?_, u ≫ vc, hu.comp hiso'.2, ?_⟩
      · rw [← hKw, ← bordismEuler, ← eulerCharacteristic_eq_bordismEuler Kw,
          eulerCharacteristic_eq_of_isOfType hS₂,
          eulerCharacteristic_eq_of_isOfType hS', eulerCharacteristic_eq_of_isOfType hSw] at hχ
        push_cast at hχ
        omega
      · rw [← homOfLE_comp (Nat.zero_le j) (Nat.le_add_right j 1), Functor.map_comp,
          Category.assoc, hvc, reassoc_of% hcomm]
        simp only [Category.assoc]
        congr 2
        exact (stageToHom_link hasExtensions_complexNerve a (ht j) (ht (j + 1)) hW).symm
  intro j hj
  obtain ⟨S', _, _, _, _, _, K', o', g', -, -, -, -, u, hu, hcomm⟩ := main j
  refine IsHomologyInjectiveIn.of_comp (g := st j ≫ (positiveHom _ _).ι) ?_
  rw [show homOfLE hj = homOfLE (Nat.zero_le j) from rfl, ← hcomm]
  refine hu.comp (isHomologyInjectiveIn_ι_of_faces fun i x hx => ?_)
  refine Marking.mem_component_of_map_mem (SimplexCategory.const ⦋0⦌ _ (i.succAbove 0)).op x ?_
  have h := K'.component.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op hx
  rw [mem_preimage, SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp,
    SimplexCategory.const_comp] at h
  exact h

/-- **The bound for mapping class groups** from a tower of circles, its isomorphisms in homology
along edges, and the existence of members of every genus. -/
theorem rank_groupCohomology_mod_le_of_circles {T : Tower complexNerve} (hT : IsIncreasing T)
    (hT' : IsDiverging T)
    (hconn : ∀ i s, IsConnected (slice (pointObj (T.vertex i)).cylinder s ∩
      {p | p.2 = (pointObj (T.vertex i)).time s}))
    (hedgeW : ∀ (i : ℕ) (W : Bordism (pointObj (T.vertex i)) (pointObj (T.vertex (i + 1)))),
      chainGraph ((T.edge i).app _ (point (op ⦋0⦌)) :
          BoundedChain ComplexModel ComplexFibre 2 1 0) = some W.graph → IsPositiveBordism W)
    (hedge : ∀ f : Δ[0] ⟶ complexNerve.obj (op ⦋1⦌), IsHomologyIso ℚ
      (pairMap (q := (T.forget hasExtensions_complexNerve).app _)
        (q' := (T.forget hasExtensions_complexNerve).app _)
        ((T.total hasExtensions_complexNerve).map (SimplexCategory.δ 1).op)
        (complexNerve.map (SimplexCategory.δ 1).op)
        ((T.forget hasExtensions_complexNerve).naturality _) f))
    (hbord : ∀ (A B : CobObj ComplexModel ComplexFibre 2 0) (g : ℕ),
      A.time (ExtSimplex.vertex 0) < B.time (ExtSimplex.vertex 0) →
      (∀ s, IsConnected (slice B.cylinder s ∩ {p | p.2 = B.time s})) →
      ∃ W : Bordism A B, IsPositiveBordism W ∧
        ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
          (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S) (K : Marking A B S)
          (n : ℕ), K.base = W ∧ Surface.IsOfType S g n 0)
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {g d : ℕ}
    (hS : Surface.IsOfType S g 1 0) (hd : 3 * d + 3 ≤ g) :
    Module.rank ℚ (groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) d) ≤
      (RationalLoop.monomialCount d : Cardinal) := by
  have hsurj : Surjective
      (((T.forget hasExtensions_complexNerve).app (op ⦋0⦌)).app (op ⦋0⦌)) := by
    refine surjective_forget_zero hasExtensions_complexNerve hT' fun A i h => ?_
    obtain ⟨W, hW, -⟩ := hbord A _ 0 h (hconn i)
    exact ⟨W, hW⟩
  set t := (pointObj (T.vertex 0)).time (ExtSimplex.vertex 0) - 1
  obtain ⟨e, he⟩ := exists_emptyPoint hasExtensions_complexNerve t hsurj
  set a := e ≫ (T.forget hasExtensions_complexNerve).app (op ⦋0⦌)
  have ht : ∀ j, (pointObj a).time (ExtSimplex.vertex 0) <
      (pointObj (T.vertex j)).time (ExtSimplex.vertex 0) := by
    intro j
    rw [he]
    show (pointObj (T.vertex 0)).time (ExtSimplex.vertex 0) - 1 < _
    induction j with
    | zero => exact sub_one_lt _
    | succ j ih => exact ih.trans (hT j _ _)
  have ha : (pointObj a).cylinder = ∅ := by rw [he]; rfl
  obtain ⟨W, hW, S₁, _, _, _, _, _, K₁, n, hK₁, hS₁⟩ := hbord (pointObj a) _ g (ht 0) (hconn 0)
  obtain ⟨S₂, _, _, _, _, _, K, o₂, g₂, r₂, hK, ho₂, hS₂, -⟩ :=
    exists_marking_connected W hW (hconn 0)
  obtain rfl : 1 = n := (card_endSet_eq_one ha (hconn 0 _)).symm.trans (card_circles_eq K₁ hS₁)
  obtain rfl : 1 = r₂ := (card_endSet_eq_one ha (hconn 0 _)).symm.trans (card_circles_eq K hS₂)
  obtain rfl : g = g₂ := by
    have h : eulerCharacteristic S₁ = eulerCharacteristic S₂ := by
      rw [eulerCharacteristic_eq_bordismEuler K₁, eulerCharacteristic_eq_bordismEuler K, hK₁, hK]
    rw [eulerCharacteristic_eq_of_isOfType hS₁, eulerCharacteristic_eq_of_isOfType hS₂] at h
    omega
  obtain ⟨ι, hι⟩ := exists_component_injective hT hconn hedgeW ha ht K (hK ▸ hW)
    (hK.symm ▸ ho₂) hS₂ hd
  have := hS₂.connectedSpace
  obtain ⟨f, -, hf⟩ := K.exists_isHomologyIso ℚ (nonempty_boundary hS₂ le_rfl)
    (EarleEells.fillsDiffeoFamilies_of_isOfType o₂ le_rfl hS₂)
  rw [rank_groupCohomology_mod_eq o o₂ hS hS₂ hd le_rfl]
  exact rank_groupCohomology_le_of_tower T hT hT' hedge hsurj
    hasSmallSpheres_componentMonoid_madsenTillmann e ι hι
    ((K.isHomologyIso_componentInclusion ℚ).2.comp hf)

end StableMappingClass.UpperBound
