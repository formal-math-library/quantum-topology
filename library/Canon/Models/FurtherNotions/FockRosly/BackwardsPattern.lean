/-
The graph algebra of the graph of a gluing pattern with its feet in decreasing order.
-/
import Canon.Models.FurtherTheory.FockRosly.PatternAlgebra
import Canon.Models.FurtherNotions.FockRosly.TurnedEntries

/-!
# The graph algebra of a gluing pattern with its feet in decreasing order

For the ciliated graph with one vertex of a gluing pattern, with the feet of the handles in
decreasing order, the graph algebra over the h-adic quantum group is the algebra of the pattern for
the braiding of the R-matrix itself.

## Main results

* `FurtherNotions.FockRosly.exists_algEquiv_backwards`
-/

open PowerSeries CategoryTheory MonoidalCategory BraidedCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics Combinatorics.CiliatedGraph DefectTQFT.FockRosly
  FurtherTheory FurtherTheory.FockRosly FurtherTheory.HadicRep

noncomputable section

namespace FurtherNotions.FockRosly

section Graph

variable {n : ℕ} (P : GluingPattern n)

/-- The graph with one vertex of a gluing pattern, with its feet in decreasing order. -/
def backwardsGraph : CiliatedGraph Unit (Fin (2 * n)) where
  vert _ := ()
  flip := (patternGraph P).flip
  flip_flip := (patternGraph P).flip_flip
  flip_ne := (patternGraph P).flip_ne
  order _ := inferInstanceAs (LinearOrder {_h : Fin (2 * n) // () = ()}ᵒᵈ)

theorem backwardsGraph_before (h h' : Fin (2 * n)) : (backwardsGraph P).Before h h' ↔ h' < h :=
  ⟨fun ⟨_, k⟩ => k, fun k => ⟨rfl, k⟩⟩

theorem isOrientation_backwards : (backwardsGraph P).IsOrientation (secondFeet P) :=
  isOrientation_secondFeet

end Graph

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)]
  {θ : 𝟭 (HadicWeightRep Λ B α) ≅ 𝟭 (HadicWeightRep Λ B α)} (hθ : TensorCat.IsTwist θ)
  {n : ℕ} (P : GluingPattern n) (F : CoendAlgebra (HadicRep Λ B α))

include hθ in
/-- The map of algebras to the algebra of the pattern. -/
theorem exists_algHom_backwards :
    ∃ Φ : RelationAlgebra (Λ := Λ) (B := B) (α := α) (backwardsGraph P) (secondFeet P) →ₐ[ℂ⟦X⟧]
        HadicRepAlgebra.ofMon (P.algebra F),
      ∀ (i : Fin n) (W : HadicWeightRep Λ B α) (z : EntrySpace W),
        Φ (RelationAlgebra.mk _ _ (freeEntry _ (handleEdge P i) W z)) =
          turnedEntry θ P F i W (TensorProduct.comm ℂ⟦X⟧ (dual W).M W.M z) := by
  let m (e : secondFeet P) (W : HadicWeightRep Λ B α) :
      W.M ⊗[ℂ⟦X⟧] (dual W).M →ₗ[ℂ⟦X⟧] HadicRepAlgebra.ofMon (P.algebra F) :=
    turnedEntry θ P F ((handleEdge P).symm e) W
  have hm (i W) : m (handleEdge P i) W = turnedEntry θ P F i W :=
    congrArg (fun i => turnedEntry θ P F i W) ((handleEdge P).symm_apply_apply i)
  have hflip (i : Fin n) : (backwardsGraph P).flip (handleEdge P i) = P.foot (.inl i) :=
    patternGraph_flip (.inr i)
  have hm' (i j W W') : legMul m (handleEdge P i) (handleEdge P j) W W' =
      loopMul P F i j W W' ∘ₗ ((turn θ W).hom ⊗ₘ (turn θ W').hom).hom := by
    rw [legMul, hm, hm]
    exact mul_turnedEntry
  refine (exists_algHom_of_leaving (l := OrderDual.toDual) m (isOrientation_backwards P)
    OrderDual.toDual.injective (backwardsGraph_before P) ?_ ?_ ?_ ?_ ?_).imp fun Φ hΦ i W z =>
      (hΦ (handleEdge P i) W z).trans (LinearMap.congr_fun (hm i W) _)
  · intro e
    obtain ⟨i, rfl⟩ := (handleEdge P).surjective e
    rw [hflip]
    exact P.lt i
  · exact fun e W W' g φ v => turnedEntry_natural g φ v
  · exact fun e φ r => turnedEntry_trivial hθ φ r
  · intro e W W'
    obtain ⟨i, rfl⟩ := (handleEdge P).surjective e
    rw [hm', hm]
    exact loopMul_turn hθ
  · intro e f W W' h
    obtain ⟨i, rfl⟩ := (handleEdge P).surjective e
    obtain ⟨j, rfl⟩ := (handleEdge P).surjective f
    have hij : i ≠ j := fun k => h (congrArg _ k)
    rw [hm', hm', hflip, hflip, loopMul_turn_exchange hij]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := P.isApart_feet hij
    have k := inversePairCrossing_toDual (p := (P.feet i).swap) (q := (P.feet j).swap)
      ⟨h₄, h₃, h₂, h₁⟩ W (dual W) W' (dual W')
    exact congrArg ((loopMul P F j i W' W ∘ₗ ((turn θ W').hom ⊗ₘ (turn θ W).hom).hom) ∘ₗ ·)
      (congrArg (fun c => c.hom.hom) k).symm

variable (θ) in
/-- The crossing of the legs, with a twist, is an automorphism of the coend of entries. -/
theorem exists_turnEquiv : ∃ N : EntryCoend Λ B α ≃ₗ[ℂ⟦X⟧] EntryCoend Λ B α,
    ∀ (W : HadicWeightRep Λ B α) (z : EntrySpace W), N (EntryCoend.incl W z) =
      EntryCoend.incl W ((turn θ W).hom.hom (TensorProduct.comm ℂ⟦X⟧ (dual W).M W.M z)) := by
  classical
  let t (W : HadicWeightRep Λ B α) : EntryPair W ≃ₗ[ℂ⟦X⟧] EntryPair W :=
    TensorProduct.comm ℂ⟦X⟧ (dual W).M W.M ≪≫ₗ .ofLinearMap (turn θ W).hom.hom (turn θ W).inv.hom
      (congrArg HadicWeightRep.Hom.hom (turn θ W).inv_hom_id)
      (congrArg HadicWeightRep.Hom.hom (turn θ W).hom_inv_id)
  let Φ (W : HadicWeightRep Λ B α) : EntryPair W →ₗ[ℂ⟦X⟧] EntryCoend Λ B α :=
    EntryCoend.incl W ∘ₗ (t W).toLinearMap
  have hΦ : IsEntryNatural Φ := fun W W' g φ v =>
    map_turn_natural EntryCoend.isEntryNatural_incl g φ v
  let N : EntryCoend Λ B α ≃ₗ[ℂ⟦X⟧] EntryCoend Λ B α :=
    DFinsupp.mapRange.linearEquiv fun μ => t (highestRep μ)
  have hN : EntryCoend.desc Φ = N.toLinearMap := by
    refine DirectSum.linearMap_ext _ fun μ => LinearMap.ext fun z => ?_
    have h := LinearMap.congr_fun (EntryCoend.incl_highestRep μ) (t (highestRep μ) z)
    refine (DirectSum.toModule_lof _ _ _).trans (h.trans ?_)
    exact (DFinsupp.mapRange_single (f := fun μ => t (highestRep μ))
      (hf := fun μ => map_zero (t (highestRep μ)))).symm
  exact ⟨N, fun W z => (LinearMap.congr_fun hN.symm _).trans (EntryCoend.desc_incl hΦ z)⟩

omit [BraidedCategory (HadicWeightRep Λ B α)] in
/-- On the entries of a handle that leaves first the quantum group acts as on `W ⊗ W*`. -/
theorem intertwines_backwards (i : Fin n) (W : HadicWeightRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) :
    Intertwines (TensorProduct.comm ℂ⟦X⟧ (dual W).M W.M).toLinearMap
      (entryMatrix (backwardsGraph P) () (handleEdge P i) W g) (generatorMatrix (W ⊗ dual W) g) := by
  have h : (backwardsGraph P).Before ((backwardsGraph P).edgeEnd (handleEdge P i) false)
      ((backwardsGraph P).edgeEnd (handleEdge P i) true) :=
    (backwardsGraph_before P _ _).2 ((patternGraph_flip (P := P) (.inr i)).trans_lt (P.lt i))
  have he : endsAt (backwardsGraph P) () (handleEdge P i) = [false, true] := by
    rw [endsAt, endOrder, if_pos h]
    exact List.filter_eq_self.2 fun _ _ => @decide_eq_true _ (_) rfl
  rw [entryMatrix, he, List.map_cons, List.map_singleton, List.prod_pair]
  exact intertwines_comm W (dual W) g

/-- **The graph algebra of the graph of a gluing pattern with its feet in decreasing order is the
algebra of the pattern for the braiding of the R-matrix**, with the entries of the handles, their
legs in the other order, and the action of the quantum group. -/
theorem exists_algEquiv_backwards (hθ : TensorCat.IsTwist θ)
    (hβ : ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (β_ M N).hom) :
    ∃ Φ : (backwardsGraph P).GraphAlgebra (isOrientation_backwards P) hβ ≃ₐ[ℂ⟦X⟧]
        HadicRepAlgebra.ofMon (P.algebra F),
      (∀ (i : Fin n) (W : HadicWeightRep Λ B α) (z : EntrySpace W),
        Φ (RelationAlgebra.mk _ _ (freeEntry _ (handleEdge P i) W z)) =
          turnedEntry θ P F i W (TensorProduct.comm ℂ⟦X⟧ (dual W).M W.M z)) ∧
      ∀ (g : 𝔥 ⊕ ι ⊕ ι) a, Φ (gaugeOp (isOrientation_backwards P) (atFactor () g) a) =
        (HadicRepAlgebra.ofMon (P.algebra F)).op g (Φ a) := by
  obtain ⟨Φ, hΦ⟩ := exists_algHom_backwards hθ P F
  obtain ⟨κ, hκ⟩ := exists_equiv_coend F
  obtain ⟨N, hN⟩ := exists_turnEquiv (Λ := Λ) (B := B) (α := α) θ
  have h (i : Fin n) (c : EntryCoend Λ B α) :
      Φ (coendEntry (backwardsGraph P) (secondFeet P) (handleEdge P i) c) =
        (AGS.factorIncl F.one n i).hom ((N.trans κ) c) :=
    LinearMap.congr_fun (f := Φ.toLinearMap ∘ₗ coendEntry (backwardsGraph P) (secondFeet P)
      (handleEdge P i)) (g := (AGS.factorIncl F.one n i).hom ∘ₗ (N.trans κ).toLinearMap)
      (EntryCoend.hom_ext fun W φ v => (congrArg Φ (coendEntry_incl _ _ _ _)).trans
        ((hΦ i W _).trans (congrArg (AGS.factorIncl F.one n i).hom
          ((congrArg κ (hN W _)).trans (hκ W _)).symm))) c
  refine ⟨AlgEquiv.ofBijective Φ (bijective_of_coendEntry (isOrientation_backwards P) hβ
    (handleEdge P) (N.trans κ) h), hΦ, map_gaugeOp _ fun e W => ?_⟩
  obtain ⟨i, rfl⟩ := (handleEdge P).surjective e
  exact ⟨W ⊗ dual W, (TensorProduct.comm ℂ⟦X⟧ (dual W).M W.M).toLinearMap, turnedEntry θ P F i W,
    (ofEquivariant (M := (P.algebra F).X) (isEquivariant_loopEntry P F i W)).isEquivariant_comp
      (ofHom (turn θ W).hom).comm, hΦ i W, intertwines_backwards P i W⟩

end FurtherNotions.FockRosly
