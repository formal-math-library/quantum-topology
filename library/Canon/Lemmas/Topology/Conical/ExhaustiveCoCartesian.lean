/-
Exhaustive morphisms of families of singular manifolds are coCartesian.
-/
import Canon.Lemmas.InfinityCat.CoherentIso
import Canon.Lemmas.Topology.Conical.Exhaustive
import Canon.Lemmas.Topology.Conical.FamilyFactor
import Canon.Lemmas.Topology.Conical.FamilyLift

/-!
# Exhaustive morphisms of families are coCartesian

A morphism of families that meets every point of its target identifies each member of the target
with the disjoint union of the members sent to it, so it has the universal property of disjoint
unions.

## Main results

* `Topology.SnglrFam.IsExhaustive.exists_iso_push`
* `Topology.SnglrFam.IsExhaustive.isStrictlyCoCartesian`
* `Topology.SnglrFam.IsExhaustive.isCoCartesianEdge`
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Set InfinityCat

noncomputable section

namespace Topology.SnglrFam

open ConicallySmoothStratifiedSpace

/-- Families of embeddings of the summands with disjoint images assemble. -/
theorem hasCopairs : HasCopairs := fun _ _ _ _ hf hd => isOpenEmbeddingFamily_copair hf hd

/-- A constant simplex of dimension zero is the morphism. -/
theorem constSimplex_zero {X Y : SnglrFam} (g : X ⟶ Y) :
    CoherentNerve.constSimplex g (op ⦋0⦌) = g := by
  rw [constSimplex_eq, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌), op_id]
  exact ConcreteCategory.congr_hom ((homSpace X Y).map_id _) g

/-- A morphism of families that keeps the indices, with each member onto, is an isomorphism. -/
theorem isIso_of_index_eq_some {P : SnglrFam} {m : Fin P.card → _} {a : P ⟶ ⟨P.card, m⟩}
    (ha : ∀ i, HomSimplex.index a i = some i)
    (hsurj : ∀ i y, ∃ x, (HomSimplex.map a i i (ha i)).1 (0, x) = y) : IsIso a := by
  let e : ∀ i, ((Fin 0 → ℝ) × (P.mem i).space.carrier) →
      (Fin 0 → ℝ) × (SnglrFam.mem ⟨P.card, m⟩ i).space.carrier :=
    fun i z => (z.1, (HomSimplex.map a i i (ha i)).1 z)
  have he : ∀ i, Function.Bijective (e i) := fun i =>
    ⟨(HomSimplex.map a i i (ha i)).2.1.injective, fun w => by
      obtain ⟨x, hx⟩ := hsurj i w.2
      have h0 : w.1 = 0 := Subsingleton.elim _ _
      exact ⟨(0, x), Prod.ext h0.symm hx⟩⟩
  let k : ∀ i, (Fin 0 → ℝ) × (SnglrFam.mem ⟨P.card, m⟩ i).space.carrier →
      (P.mem i).space.carrier := fun i w => ((Equiv.ofBijective _ (he i)).symm w).2
  have hk : ∀ i z, k i (e i z) = z.2 := fun i z =>
    congrArg Prod.snd ((Equiv.ofBijective _ (he i)).symm_apply_apply z)
  have hk' : ∀ i z, (HomSimplex.map a i i (ha i)).1 (z.1, k i z) = z.2 := fun i z => by
    have h := (Equiv.ofBijective _ (he i)).apply_symm_apply z
    refine Eq.trans ?_ (congrArg Prod.snd h)
    exact congrArg (HomSimplex.map a i i (ha i)).1 (Prod.ext (Subsingleton.elim _ _) rfl)
  let b : HomSimplex ⟨P.card, m⟩ P (op ⦋0⦌) :=
    ⟨⟨some, fun i j h => Option.some_injective _ h ▸
        ⟨k i, (HomSimplex.map a i i (ha i)).2.of_comp isOpenEmbeddingFamily_id (hk' i)⟩⟩,
      fun i i' j h h' hne => absurd (Option.some_injective _ (h.trans h'.symm)) hne⟩
  refine ⟨⟨b, HomSimplex.ext' (funext fun i => ?_) fun i j h h' => ?_,
    HomSimplex.ext' (funext fun i => ?_) fun i j h h' => ?_⟩⟩
  · exact congrArg (fun o => Option.bind o some) (ha i)
  · obtain rfl : i = j := Option.some_injective _ h'
    refine (compMap_eq a b h (ha i) rfl).trans (Subtype.ext (funext fun z => ?_))
    exact hk i z
  · exact ha i
  · obtain rfl : i = j := Option.some_injective _ h'
    refine (compMap_eq b a h rfl (ha i)).trans (Subtype.ext (funext fun z => ?_))
    exact hk' i z

variable {X Y : SnglrFam} {g : X ⟶ Y}

/-- An exhaustive morphism is, up to an isomorphism, the inclusions in the disjoint unions. -/
theorem IsExhaustive.exists_iso_push (hg : IsExhaustive g) :
    ∃ a : push X (HomSimplex.index g) ≅ Y, pushHom X (HomSimplex.index g) ≫ a.hom = g := by
  obtain ⟨a, ⟨ha, hag⟩, -⟩ := isStrictlyCoCartesian_pushHom X (HomSimplex.index g) hasCopairs Y
    (𝟙 (indexFunctor.obj Y)) (op ⦋0⦌) g ((over_iff _ _).2 (funext fun i => by
      exact (Option.bind_fun_some _).symm))
  have hidx : ∀ i, HomSimplex.index a i = some i := congrFun ((over_iff _ _).1 ha)
  replace hag : pushHom X (HomSimplex.index g) ≫ (show push X (HomSimplex.index g) ⟶ Y from a) =
      g := Eq.trans (congrArg (fun e => compSimplex e a) (constSimplex_zero _).symm) hag
  have : IsIso (show push X (HomSimplex.index g) ⟶ Y from a) := by
    obtain ⟨n, m⟩ := Y
    refine isIso_of_index_eq_some (P := push X (HomSimplex.index g)) hidx fun i y => ?_
    obtain ⟨p, hp⟩ := hg ⟨i, y⟩
    rw [← hag] at hp
    obtain ⟨⟨l, z⟩, -, hl, hz⟩ := (sendsPoint_comp_iff _ _ _ _).1 hp
    obtain rfl : l = i := Option.some_injective _ ((hidx l).symm.trans hl)
    exact ⟨z, hz⟩
  exact ⟨asIso (show push X (HomSimplex.index g) ⟶ Y from a), hag⟩

/-- An exhaustive morphism has the universal property of disjoint unions. -/
theorem IsExhaustive.isStrictlyCoCartesian (hg : IsExhaustive g) :
    CoherentNerve.IsStrictlyCoCartesian indexFunctor g := by
  obtain ⟨a, ha⟩ := hg.exists_iso_push
  exact ha ▸ (isStrictlyCoCartesian_pushHom X _ hasCopairs).comp_iso a

/-- An edge with an exhaustive morphism is coCartesian over pointed finite sets. -/
theorem IsExhaustive.isCoCartesianEdge [∀ X Y : SnglrFam, KanComplex (sHom X Y)]
    {e : snglrTensorNerve _⦋1⦌}
    (he : IsExhaustive ((CoherentNerve.underlying e).map
      (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _)))) :
    IsCoCartesianEdge snglrTensorNerve.proj e := by
  rw [show e = (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁
      ((CoherentNerve.underlying e).map (CoherentNerve.edgePath (ULift.up (0 : Fin 2))
        (ULift.up 1) (Fin.zero_le _)))) from CoherentNerve.eq_ofOrderFunctor_mk₁ e]
  exact CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ indexFunctor
    isConstantOnEdges_indexFunctor snglrTensorNerve.proj (fun _ _ => rfl) _
    he.isStrictlyCoCartesian

end Topology.SnglrFam
