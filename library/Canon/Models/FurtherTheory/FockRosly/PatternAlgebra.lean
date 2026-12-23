/-
The graph algebra of the graph of a gluing pattern.
-/
import Canon.Lemmas.FurtherTheory.FockRosly.HandleLift
import Canon.Models.FurtherNotions.FockRosly.PatternMap

/-!
# The graph algebra of a graph with one vertex

A gluing pattern is a ciliated graph with one vertex, whose edges are the handles. Over the h-adic
quantum group its graph algebra is the algebra of the gluing pattern, for every coend algebra in
the category of representations with the inverse of the braiding of the R-matrix.

## Main results

* `FurtherTheory.FockRosly.exists_algEquiv_pattern`
-/

open PowerSeries CategoryTheory MonoidalCategory BraidedCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics Combinatorics.CiliatedGraph DefectTQFT.FockRosly
  FurtherTheory.HadicRep FurtherNotions.FockRosly

noncomputable section

namespace FurtherTheory.FockRosly

section Graph

variable {n : ℕ} (P : GluingPattern n)

/-- The ciliated graph with one vertex of a gluing pattern: its half-edges are the feet of the
handles. -/
def patternGraph : CiliatedGraph Unit (Fin (2 * n)) where
  vert _ := ()
  flip := P.toCiliatedGraph.pair
  flip_flip := P.toCiliatedGraph.involutive
  flip_ne := P.toCiliatedGraph.ne_self
  order _ := inferInstance

/-- The edges of the graph of a gluing pattern leave at the second feet of the handles. -/
def secondFeet : Set (Fin (2 * n)) :=
  Set.range fun i => P.foot (.inr i)

variable {P}

theorem patternGraph_before (h h' : Fin (2 * n)) : (patternGraph P).Before h h' ↔ h < h' :=
  ⟨fun ⟨_, k⟩ => k, fun k => ⟨rfl, k⟩⟩

theorem patternGraph_flip (x : Fin n ⊕ Fin n) : (patternGraph P).flip (P.foot x) = P.foot x.swap :=
  congrArg (fun y => P.foot (Sum.swap y)) (P.foot.symm_apply_apply x)

theorem isOrientation_secondFeet : (patternGraph P).IsOrientation (secondFeet P) := by
  intro h
  obtain ⟨x, rfl⟩ := P.foot.surjective h
  rw [patternGraph_flip]
  cases x <;> simp [secondFeet]

variable (P) in
/-- The edge of a handle. -/
def handleEdge : Fin n ≃ secondFeet P :=
  Equiv.ofInjective _ (P.foot.injective.comp Sum.inr_injective)

end Graph

section Algebra

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)] {n : ℕ} (P : GluingPattern n)

/-- The representations as a braided category by the inverse of the braiding of the weight
representations. -/
abbrev inverseBraided : BraidedCategory (HadicRep Λ B α) :=
  @HadicRep.braidedCategory _ _ _ _ _ Λ B α _ _ (reverseBraiding (HadicWeightRep Λ B α))

attribute [local instance 2000] inverseBraided

variable (F : CoendAlgebra (HadicRep Λ B α))

/-- The algebra of a gluing pattern for the inverse braiding. -/
abbrev patternAlgebra : HadicRepAlgebra Λ B α :=
  HadicRepAlgebra.ofMon (P.algebra F)

/-- The map of algebras to the algebra of the pattern. -/
theorem exists_algHom_pattern :
    ∃ Φ : RelationAlgebra (Λ := Λ) (B := B) (α := α) (patternGraph P) (secondFeet P) →ₐ[ℂ⟦X⟧]
        patternAlgebra P F,
      ∀ (i : Fin n) (W : HadicWeightRep Λ B α) (z : EntrySpace W),
        Φ (RelationAlgebra.mk _ _ (freeEntry _ (handleEdge P i) W z)) = loopEntry P F i W z := by
  let m (e : secondFeet P) (W : HadicWeightRep Λ B α) : EntrySpace W →ₗ[ℂ⟦X⟧] patternAlgebra P F :=
    loopEntry P F ((handleEdge P).symm e) W
  have hm (i W) : m (handleEdge P i) W = loopEntry P F i W :=
    congrArg (fun i => loopEntry P F i W) ((handleEdge P).symm_apply_apply i)
  have hflip (i : Fin n) : (patternGraph P).flip (handleEdge P i) = P.foot (.inl i) :=
    patternGraph_flip (.inr i)
  have hm' (i j W W') : valueMul m (handleEdge P i) (handleEdge P j) W W' =
      loopMul P F i j W W' := by
    rw [valueMul, hm, hm]
    rfl
  refine (exists_algHom_of_handles (l := id) m isOrientation_secondFeet Function.injective_id
    patternGraph_before ?_ ?_ ?_ ?_ ?_).imp fun Φ hΦ i W z =>
      (hΦ (handleEdge P i) W z).trans (LinearMap.congr_fun (hm i W) z)
  · intro e
    obtain ⟨i, rfl⟩ := (handleEdge P).surjective e
    rw [hflip]
    exact P.lt i
  · exact fun e W W' g φ v => loopEntry_natural g φ v
  · exact fun e φ r => loopEntry_trivial φ r
  · intro e W W'
    obtain ⟨i, rfl⟩ := (handleEdge P).surjective e
    rw [hm', hm]
    exact loopMul_self
  · intro e f W W' h
    obtain ⟨i, rfl⟩ := (handleEdge P).surjective e
    obtain ⟨j, rfl⟩ := (handleEdge P).surjective f
    rw [hm', hm', hflip, hflip]
    exact loopMul_exchange fun k => h (congrArg _ k)

omit [BraidedCategory (HadicWeightRep Λ B α)] in
/-- On the entries of a handle the quantum group acts as on `W* ⊗ W`. -/
theorem entryMatrix_handleEdge (i : Fin n) (W : HadicWeightRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) :
    entryMatrix (patternGraph P) () (handleEdge P i) W g = generatorMatrix (dual W ⊗ W) g := by
  have h : ¬ (patternGraph P).Before ((patternGraph P).edgeEnd (handleEdge P i) false)
      ((patternGraph P).edgeEnd (handleEdge P i) true) := by
    rw [patternGraph_before]
    have h := patternGraph_flip (P := P) (.inr i)
    exact (h.trans_lt (P.lt i)).not_gt
  have h' : endsAt (patternGraph P) () (handleEdge P i) = [true, false] := by
    rw [endsAt, endOrder, if_neg h]
    exact List.filter_eq_self.2 fun _ _ => @decide_eq_true _ (_) rfl
  refine (congrArg (fun L => (L.map (legMatrix (dual W) W g)).prod) h').trans ?_
  rw [List.map_cons, List.map_singleton, List.prod_pair]
  exact legMatrix_true_mul_false (dual W) W g

/-- **The graph algebra of the graph of a gluing pattern is the algebra of the pattern**, with the
entries of the handles and the action of the quantum group. -/
theorem exists_algEquiv_pattern
    (hβ : ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (β_ M N).hom) :
    ∃ Φ : (patternGraph P).GraphAlgebra isOrientation_secondFeet hβ ≃ₐ[ℂ⟦X⟧] patternAlgebra P F,
      (∀ (i : Fin n) (W : HadicWeightRep Λ B α) (z : EntrySpace W),
        Φ (RelationAlgebra.mk _ _ (freeEntry _ (handleEdge P i) W z)) =
          (F.ι (ofRep W) ≫ AGS.factorIncl F.one n i).hom z) ∧
      ∀ (g : 𝔥 ⊕ ι ⊕ ι) a, Φ (gaugeOp isOrientation_secondFeet (atFactor () g) a) =
        (patternAlgebra P F).op g (Φ a) := by
  obtain ⟨Φ, hΦ⟩ := exists_algHom_pattern P F
  obtain ⟨κ, hκ⟩ := exists_equiv_coend F
  have h (i : Fin n) (c : EntryCoend Λ B α) :
      Φ (coendEntry (patternGraph P) (secondFeet P) (handleEdge P i) c) =
        (AGS.factorIncl F.one n i).hom (κ c) :=
    LinearMap.congr_fun (f := Φ.toLinearMap ∘ₗ coendEntry (patternGraph P) (secondFeet P)
      (handleEdge P i)) (g := (AGS.factorIncl F.one n i).hom ∘ₗ κ.toLinearMap)
      (EntryCoend.hom_ext fun W φ v => (congrArg Φ (coendEntry_incl _ _ _ _)).trans
        ((hΦ i W _).trans (congrArg (AGS.factorIncl F.one n i).hom (hκ W _).symm))) c
  refine ⟨AlgEquiv.ofBijective Φ (bijective_of_coendEntry isOrientation_secondFeet hβ (handleEdge P)
    κ h), hΦ, map_gaugeOp _ fun e W => ?_⟩
  obtain ⟨i, rfl⟩ := (handleEdge P).surjective e
  exact ⟨dual W ⊗ W, LinearMap.id, loopEntry P F i W, isEquivariant_loopEntry P F i W, hΦ i W,
    fun g => by rw [entryMatrix_handleEdge]; exact fun _ _ => rfl⟩

end Algebra

end FurtherTheory.FockRosly
