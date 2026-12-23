/-
Null combinations of piecewise-linear graphs are relations of the topological string nets.
-/
import Canon.BordismPresentation.StringNet.Space
import Canon.Lemmas.Links5.Proofs.StringNet.Occurs
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.Invariant
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.SliceValue
import Canon.Other.Proofs.QuantumInvariant.StringNet.Space

/-!
# Null combinations are relations

A function of piecewise-linear coloured graphs respects pictures if its values at graphs that differ
in a piece of a disc, where they are pictured with values that add up to zero, add up to zero. Then
it respects the values of graphs in the disc in the same way. The class in the space of topological
string nets is such a function. So the null combinations of piecewise-linear graphs are relations of
the topological string nets.

## Main definitions

* `Links5.StringNet.IsPictureLocal`: functions of graphs that respect pictures.

## Main results

* `Links5.StringNet.IsPictureLocal.sum_eq_zero`: they respect values.
* `Links5.StringNet.nullSubspace_le`: null combinations are relations.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (Leg legsObj ColouredGraph SurfaceOrientation IsEmbeddedDisc
  HasValue nullSubspace)
open BordismPresentation.StringNets
open Canon.StringNet (SlicedNet unitSquare openUnitSquare toSpace relationSubspace)

universe w s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] {k : Type w} [Field k] [Linear k C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

attribute [local instance] PivotalCategoryB.toOther

/-! ### Functions that respect pictures -/

section Pictures

variable {X : Type*} [AddCommGroup X] [Module k X] {f : ColouredGraph C σ U → X}

variable (k h) in
/-- The function `f` of graphs respects pictures in the disc `h`: its values at graphs that agree
outside a piece of the disc add up to zero when the graphs are pictured there, with the same
boundary values, and the values of the pictures add up to zero. -/
def IsPictureLocal (f : ColouredGraph C σ U → X) : Prop :=
  ∀ ⦃Q : Set ℂ⦄ ⦃L : List (C × Bool)⦄ ⦃n : ℕ⦄ ⦃x : Fin n → k⦄ ⦃Γ : Fin n → ColouredGraph C σ U⦄
    ⦃F : Fin n → ℂ → ℂ⦄ ⦃N : Fin n → SlicedNet C L⦄, IsPiece Q →
    (∀ i, IsPlateMap (F i) unitSquare Q) →
    (∀ i j, EqOn (F i) (F j) (unitSquare \ openUnitSquare)) →
    (∀ i, (topData (Γ i).toGraphData).Presents (h ∘ F i) (N i)) →
    (∀ i j, (Γ i).AgreeOutside (Γ j).toGraphData (h '' Q)) → ∑ i, x i • (N i).value = 0 →
    ∑ i, x i • f (Γ i) = 0

/-- It has one value at a graph that is pictured in a piece and at the graph with one vertex
there. -/
theorem IsPictureLocal.isPictureInvariant (hf : IsPictureLocal k h f) : IsPictureInvariant h f := by
  intro Q L c Γ Γ' v z e hQ ⟨F₀, N₀, h₀, hF₀, hN₀, hv₀⟩ hs hc ha
  obtain ⟨F, hF, hFF, hN⟩ := exists_presents_eqOn_of_isStar hQ hs h₀ hF₀
  obtain ⟨N, hN, hv⟩ := exists_presents_value hN e
  have hv' : N.value = c ≫ toEnds _ := hc ▸ hv
  have := hf hQ (x := ![1, -1]) (Γ := ![Γ, Γ']) (F := ![F₀, F]) (N := ![N₀, N])
    (Fin.forall_fin_two.2 ⟨h₀, hF⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨eqOn_refl _ _, hFF.symm⟩,
      Fin.forall_fin_two.2 ⟨hFF, eqOn_refl _ _⟩⟩)
    (Fin.forall_fin_two.2 ⟨hN₀, hN⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨agreeOutside_self _ _, ha⟩,
      Fin.forall_fin_two.2 ⟨⟨ha.2, ha.1⟩, agreeOutside_self _ _⟩⟩) (by simp [hv₀, hv'])
  simpa [sub_eq_zero, ← sub_eq_add_neg] using this

/-- **A function that respects pictures respects values**: its values at graphs that agree outside
the disc add up to zero when the values of the graphs in the disc do. -/
theorem IsPictureLocal.sum_eq_zero [T2Space S] (hd : IsEmbeddedDisc σ U h)
    (hf : IsPictureLocal k h f) {n : ℕ} {x : Fin n → k} {G : Fin n → ColouredGraph C σ U}
    {L : List (Leg C)} {y : Fin n → (𝟙_ C ⟶ legsObj L)}
    (hy : ∀ i, HasValue (G i).toGraphData h BordismPresentation.StringNet.unitSquare L (y i))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData
      (h '' BordismPresentation.StringNet.unitSquare))
    (h0 : ∑ i, x i • y i = 0) : ∑ i, x i • f (G i) = 0 := by
  have hz : squareCentre ∈ interior BordismPresentation.StringNet.unitSquare :=
    interior_unitSquare.symm ▸ squareCentre_mem
  -- each part in the disc is replaced by one vertex
  choose G' v E hR ha' hs' using fun i => exists_replacement (G i) hd isPiece_unitSquare
    (hasLegs_of_hasValue (G i) hd (hy i) isPiece_unitSquare) hz (y i)
  choose e hc' using fun i => (hR i).colour_new
  rw [Finset.sum_congr rfl fun i _ => congrArg (x i • ·) (hf.isPictureInvariant.eq_of_hasValue hd
    (hy i) (e i) (hs' i) (hc' i) (ha' i))]
  -- these vertices are pictured with the same boundary values
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · exact Finset.sum_of_isEmpty _
  have H := hasLegs_of_hasValue (G i₀) hd (hy i₀) isPiece_unitSquare
  obtain ⟨F₀, -, h₀, hF₀, -⟩ := isPictured_of_isStar isPiece_unitSquare (e i₀) (hs' i₀) H.nodup
    (List.triplewise_map.2 (H.isCcw _ hz))
  choose F hF hFF hN using fun i =>
    exists_presents_eqOn_of_isStar isPiece_unitSquare (hs' i) h₀ hF₀
  choose N hN hv using fun i => exists_presents_value (hN i) (e i)
  have hv' : ∀ i, (N i).value = y i ≫ toEnds _ := fun i => hc' i ▸ hv i
  refine hf isPiece_unitSquare hF (fun i j => (hFF i).trans (hFF j).symm) hN (fun i j =>
    AgreeOutside.trans ⟨(ha' i).2, (ha' i).1⟩ (AgreeOutside.trans (ha i j) (ha' j))) ?_
  calc
    ∑ i, x i • (N i).value = (∑ i, x i • y i) ≫ toEnds _ := by
      rw [Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun i _ => by rw [hv', Linear.smul_comp]
    _ = 0 := by rw [h0, Limits.zero_comp]

end Pictures

/-! ### Null combinations -/

omit [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The class of a combination of graphs. -/
theorem sum_toSpace {o : Canon.SurfaceOrientation S} {B : Canon.StringNet.BoundaryValue S C}
    {n : ℕ} (x : Fin n → k) (Γ : Fin n → Canon.StringNet.ColouredGraph o U B) :
    ∑ i, x i • toSpace k o U B (Γ i) =
      Submodule.Quotient.mk (∑ i, Finsupp.single (Γ i) (x i)) := by
  rw [← Submodule.mkQ_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [toSpace, ← Submodule.mkQ_apply, ← map_smul, Finsupp.smul_single_one]

omit [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The classes of graphs with pictures in a disc that agree outside it add up to zero when the
values of the pictures do. -/
theorem sum_toSpace_eq_zero {o : Canon.SurfaceOrientation S} {B : Canon.StringNet.BoundaryValue S C}
    {n : ℕ} {x : Fin n → k} {Γ : Fin n → Canon.StringNet.ColouredGraph o U B} {L : List (C × Bool)}
    {g : Fin n → ℂ → S} {N : Fin n → SlicedNet C L}
    (hN : ∀ i, Canon.StringNet.IsEmbeddedSquare o (U \ range B.point) (g i) ∧
      (Γ i).Presents (g i) (N i))
    (ha : ∀ i j, EqOn (g i) (g j) (unitSquare \ openUnitSquare) ∧
      g i '' unitSquare = g j '' unitSquare ∧
        (Γ i).AgreeOutside (Γ j).toGraphData (g i '' unitSquare))
    (h0 : ∑ i, x i • (N i).value = 0) : ∑ i, x i • toSpace k o U B (Γ i) = 0 :=
  (sum_toSpace x Γ).trans ((Submodule.Quotient.mk_eq_zero _).2
    (Submodule.subset_span (.inl ⟨n, x, Γ, L, g, N, hN, ha, h0, rfl⟩)))

/-- The class of the topological graph respects pictures. -/
theorem isPictureLocal_toSpace (hd : IsEmbeddedDisc σ U h) :
    IsPictureLocal k h fun Γ : ColouredGraph C σ U =>
      toSpace k (topOrientation σ) U ∅ (topGraph Γ) := by
  intro Q L n x Γ F N hQ hF hFF hN ha h0
  have hU : U \ range (∅ : Canon.StringNet.BoundaryValue S C).point = U :=
    sdiff_eq_left.2 (disjoint_right.2 fun _ ⟨b, _⟩ => b.elim0)
  have himg : ∀ i, (h ∘ F i) '' unitSquare = h '' Q := fun i => by
    rw [image_comp, (hF i).image_eq]
  refine sum_toSpace_eq_zero (fun i =>
    ⟨hU.symm ▸ (hF i).isEmbeddedSquare (isEmbeddedSquare hd) hQ.subset, hN i⟩)
    (fun i j => ⟨(hFF i j).comp_left, (himg i).trans (himg j).symm, ?_⟩) h0
  rw [himg]
  exact ⟨occursOutside_topData (ha i j).1, occursOutside_topData (ha i j).2⟩

variable (k σ U) in
/-- **Null combinations are relations.** -/
theorem nullSubspace_le : nullSubspace k C σ U ≤
    (relationSubspace k (topOrientation σ) U ∅).comap (Finsupp.lmapDomain k k topGraph) := by
  have := σ.t2Space
  refine Submodule.span_le.2 fun _ ⟨n, x, G, L, h, y, hd, hy, ha, hs, hc⟩ => ?_
  rw [SetLike.mem_coe, Submodule.mem_comap, ← Submodule.Quotient.mk_eq_zero, hc, map_sum,
    ← (isPictureLocal_toSpace (k := k) hd).sum_eq_zero hd hy ha hs, sum_toSpace]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

end Links5.StringNet

end
