import Canon.Other.Proofs.KnotPolynomial.TaitGraph
import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Planar diagrams are checkerboard colourable

The cellular surface of a code has the crossings as vertices. Over `ZMod 2` the sum of all edges
is a cycle, as every vertex has degree four. Euler's formula says that the boundaries of faces
have the same dimension as the cycles, so this sum is the boundary of a set of faces: shade them.
-/

namespace Canon.UnorientedDiagram

open Module

variable (D : UnorientedDiagram)

theorem turn_injective : Function.Injective D.turn := by
  rintro ⟨c, s⟩ ⟨c', s'⟩ h
  simp only [turn, Prod.mk.injEq, add_left_inj] at h
  rw [h.1, h.2]

/-- The partition of the slots by the faces they lie on. -/
abbrev faceSetoid : Setoid (Fin D.numCrossings × Fin 4) :=
  generatedSetoid (fun y => D.turn (D.edge y)) id

/-- The partition of the slots by the connected pieces they lie on. -/
abbrev pieceSetoid : Setoid (Fin D.numCrossings × Fin 4) :=
  generatedSetoid D.edge D.turn

/-- The boundary of a set of faces over `ZMod 2`: a slot gets the sum of the two faces at the
sides of its edge. -/
def faceBoundary :
    (Quotient D.faceSetoid → ZMod 2) →ₗ[ZMod 2] (Fin D.numCrossings × Fin 4 → ZMod 2) where
  toFun f x := f (Quotient.mk'' x) + f (Quotient.mk'' (D.turn x))
  map_add' f g := by ext x; simp; ring
  map_smul' c f := by ext x; simp [mul_add]

/-- The chains of edges over `ZMod 2`, as functions of the slots that agree on the two ends of
each edge. -/
def edgeChains : Submodule (ZMod 2) (Fin D.numCrossings × Fin 4 → ZMod 2) where
  carrier := {g | ∀ x, g (D.edge x) = g x}
  zero_mem' _ := rfl
  add_mem' hg hg' x := by simp [hg x, hg' x]
  smul_mem' c g hg x := by simp [hg x]

/-- The boundary of a chain of edges: at each crossing the sum over its four slots. -/
def edgeBoundary : D.edgeChains →ₗ[ZMod 2] (Fin D.numCrossings → ZMod 2) where
  toFun g c := ∑ s, g.1 (c, s)
  map_add' g g' := by ext c; simp [Finset.sum_add_distrib]
  map_smul' a g := by ext c; simp [Finset.mul_sum]

theorem finrank_edgeChains : finrank (ZMod 2) D.edgeChains = 2 * D.numCrossings := by
  classical
  let L : (Fin D.numCrossings × Fin 4 → ZMod 2) →ₗ[ZMod 2] Fin D.numCrossings × Fin 4 → ZMod 2 :=
    { toFun := fun g x => g x + g (D.edge x)
      map_add' := fun g g' => by ext x; simp; ring
      map_smul' := fun c g => by ext x; simp [mul_add] }
  have hker : LinearMap.ker L = D.edgeChains := by
    ext g
    rw [LinearMap.mem_ker]
    exact ⟨fun hg x => (CharTwo.add_eq_zero.1 (congrFun hg x)).symm,
      fun hg => funext fun x => CharTwo.add_eq_zero.2 (hg x).symm⟩
  let num := Fintype.equivFin (Fin D.numCrossings × Fin 4)
  have hrange : LinearMap.range L = D.edgeChains := by
    ext g
    constructor
    · rintro ⟨u, rfl⟩ x
      simp [L, D.edge_edge, add_comm]
    · intro hg
      refine ⟨fun x => if num x < num (D.edge x) then g x else 0, funext fun x => ?_⟩
      have hne : num x ≠ num (D.edge x) := fun h => D.edge_ne x (num.injective h).symm
      rcases lt_or_gt_of_ne hne with h | h
      · simp [L, D.edge_edge, h, h.not_gt]
      · simp [L, D.edge_edge, h, h.not_gt, hg x]
  have h := LinearMap.finrank_range_add_finrank_ker L
  rw [hker, hrange, finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h
  omega

/-- The crossings modulo boundaries have at most one generator for each piece. -/
theorem numCrossings_le_add_finrank_range :
    D.numCrossings ≤
      numClassesUnder D.edge D.turn + finrank (ZMod 2) (LinearMap.range D.edgeBoundary) := by
  classical
  set W := LinearMap.range D.edgeBoundary
  let e : Fin D.numCrossings → (Fin D.numCrossings → ZMod 2) ⧸ W := fun c =>
    Submodule.Quotient.mk (Pi.single c 1)
  have hstep : ∀ x, e x.1 = e (D.edge x).1 := by
    intro x
    let u : Fin D.numCrossings × Fin 4 → ZMod 2 := Pi.single x 1 + Pi.single (D.edge x) 1
    have hu : u ∈ D.edgeChains := fun y => by
      have h1 : D.edge y = x ↔ y = D.edge x :=
        ⟨fun h => by rw [← h, D.edge_edge], fun h => by rw [h, D.edge_edge]⟩
      simp [u, Pi.single_apply, h1, add_comm]
    refine (Submodule.Quotient.eq W).2 ⟨⟨u, hu⟩, ?_⟩
    ext c
    have key : ∀ z : Fin D.numCrossings × Fin 4,
        ∑ s, (Pi.single z 1 : _ → ZMod 2) (c, s) = (Pi.single z.1 1 : _ → ZMod 2) c := by
      rintro ⟨a, b⟩
      simp [Pi.single_apply, ite_and]
    simp [edgeBoundary, u, Finset.sum_add_distrib, key, CharTwo.sub_eq_add]
  have hconst : D.pieceSetoid ≤ Setoid.ker fun x => e x.1 := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · exact hstep x
    · rfl
  let F : (Quotient D.pieceSetoid → ZMod 2) →ₗ[ZMod 2] (Fin D.numCrossings → ZMod 2) ⧸ W :=
    Fintype.linearCombination (ZMod 2) (Quotient.lift (fun x => e x.1) fun _ _ h => hconst h)
  have hsurj : Function.Surjective F := by
    intro v
    induction v using Submodule.Quotient.induction_on with | _ f => ?_
    rw [← LinearMap.mem_range, pi_eq_sum_univ f]
    change W.mkQ (∑ c, f c • fun j => if c = j then (1 : ZMod 2) else 0) ∈ LinearMap.range F
    rw [map_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ⟨Pi.single (Quotient.mk _ (c, 0)) 1, ?_⟩
    simp only [F, Fintype.linearCombination_apply_single, one_smul, Quotient.lift_mk, e]
    congr 1
    ext j
    simp [Pi.single_apply, eq_comm]
  have h := LinearMap.finrank_le_finrank_of_injective (f := LinearMap.dualMap F)
    (LinearMap.dualMap_injective_of_surjective hsurj)
  rw [Subspace.dual_finrank_eq, Subspace.dual_finrank_eq, finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card] at h
  have h' := W.finrank_quotient_add_finrank
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at h'
  have hk : numClassesUnder D.edge D.turn = Nat.card (Quotient D.pieceSetoid) :=
    numClassesUnder_eq_card_quotient D.edge_injective
      (Function.LeftInverse.injective (g := fun x => (x.1, x.2 - 1)) fun x => by simp [turn])
  omega

/-- The boundary of a set of faces is a cycle of edges. -/
theorem faceBoundary_mem_cycles (f : Quotient D.faceSetoid → ZMod 2) :
    D.faceBoundary f ∈ (LinearMap.ker D.edgeBoundary).map D.edgeChains.subtype := by
  have hface : ∀ y, (Quotient.mk'' (D.turn y) : Quotient D.faceSetoid) = Quotient.mk'' (D.edge y) :=
    fun y => Quotient.sound (Relation.EqvGen.symm _ _
      (Relation.EqvGen.rel _ _ (Or.inl (show D.turn (D.edge (D.edge y)) = D.turn y by
        rw [D.edge_edge]))))
  have hmem : D.faceBoundary f ∈ D.edgeChains := fun x => by
    simp [faceBoundary, hface, D.edge_edge, add_comm]
  refine ⟨⟨_, hmem⟩, funext fun c => ?_, rfl⟩
  simp only [edgeBoundary, LinearMap.coe_mk, AddHom.coe_mk, faceBoundary, turn,
    Fin.sum_univ_four, Pi.zero_apply]
  have h3 : (3 : Fin 4) + 1 = 0 := rfl
  have h2 : (2 : Fin 4) + 1 = 3 := rfl
  have h1 : (1 : Fin 4) + 1 = 2 := rfl
  rw [zero_add, h1, h2, h3]
  ring_nf
  simp [CharTwo.two_eq_zero]

/-- On a planar code every cycle of edges over `ZMod 2` is the boundary of a set of faces. -/
theorem IsPlanar.exists_faceBoundary_eq {D : UnorientedDiagram} (hD : D.IsPlanar)
    {g : Fin D.numCrossings × Fin 4 → ZMod 2} (hedge : ∀ x, g (D.edge x) = g x)
    (hsum : ∀ c, ∑ s, g (c, s) = 0) :
    ∃ f, D.faceBoundary f = g := by
  classical
  set Z := (LinearMap.ker D.edgeBoundary).map D.edgeChains.subtype
  have hle : LinearMap.range D.faceBoundary ≤ Z := by
    rintro _ ⟨f, rfl⟩
    exact D.faceBoundary_mem_cycles f
  -- the cycles
  have hZ : finrank (ZMod 2) Z ≤ D.numCrossings + numClassesUnder D.edge D.turn := by
    have h := LinearMap.finrank_range_add_finrank_ker D.edgeBoundary
    rw [finrank_edgeChains] at h
    have h' := D.numCrossings_le_add_finrank_range
    have hmap : finrank (ZMod 2) Z ≤ finrank (ZMod 2) (LinearMap.ker D.edgeBoundary) :=
      Submodule.finrank_map_le _ _
    omega
  -- the boundaries
  have hB : numClassesUnder (fun x => D.turn (D.edge x)) id ≤
      numClassesUnder D.edge D.turn + finrank (ZMod 2) (LinearMap.range D.faceBoundary) := by
    have hturn : Function.Injective D.turn :=
      Function.LeftInverse.injective (g := fun x => (x.1, x.2 - 1)) fun x => by simp [turn]
    have hφ : Function.Injective fun x => D.turn (D.edge x) := hturn.comp D.edge_injective
    have hF : numClassesUnder (fun x => D.turn (D.edge x)) id =
        Nat.card (Quotient D.faceSetoid) :=
      numClassesUnder_eq_card_quotient hφ Function.injective_id
    have hk : numClassesUnder D.edge D.turn = Nat.card (Quotient D.pieceSetoid) :=
      numClassesUnder_eq_card_quotient D.edge_injective hturn
    rw [hF, hk]
    have hfp : D.faceSetoid ≤ D.pieceSetoid := by
      refine Setoid.eqvGen_le ?_
      rintro x y (rfl | rfl)
      · exact .trans _ _ _ (.rel _ _ (Or.inl rfl)) (.rel _ _ (Or.inr rfl))
      · exact .refl _
    let P : (Quotient D.pieceSetoid → ZMod 2) →ₗ[ZMod 2] (Quotient D.faceSetoid → ZMod 2) :=
      LinearMap.funLeft (ZMod 2) (ZMod 2) (Quotient.map' id hfp)
    have hker : LinearMap.ker D.faceBoundary ≤ LinearMap.range P := by
      intro f hf
      have hturn : ∀ x, f (Quotient.mk'' x) = f (Quotient.mk'' (D.turn x)) := fun x =>
        CharTwo.add_eq_zero.1 (congrFun hf x)
      have hpiece : D.pieceSetoid ≤ Setoid.ker fun x => f (Quotient.mk'' x) := by
        refine Setoid.eqvGen_le ?_
        rintro x y (rfl | rfl)
        · show f _ = f _
          rw [hturn (D.edge x)]
          exact congrArg f (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl rfl)))
        · exact hturn x
      exact ⟨Quotient.lift (fun x => f (Quotient.mk'' x)) fun _ _ h => hpiece h,
        funext fun q => Quotient.inductionOn' q fun x => rfl⟩
    have h := LinearMap.finrank_range_add_finrank_ker D.faceBoundary
    rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h
    have h' := (Submodule.finrank_mono hker).trans P.finrank_range_le
    rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h'
    omega
  have heq : LinearMap.range D.faceBoundary = Z :=
    Submodule.eq_of_le_of_finrank_le hle (by simp only [IsPlanar, numFaces] at hD; omega)
  have hg : g ∈ Z := ⟨⟨g, hedge⟩, funext hsum, rfl⟩
  rwa [← heq] at hg

/-- A planar code has a checkerboard shading. -/
theorem IsPlanar.nonempty_shading {D : UnorientedDiagram} (hD : D.IsPlanar) :
    Nonempty D.Shading := by
  classical
  obtain ⟨f, hf⟩ := hD.exists_faceBoundary_eq (g := fun _ => 1) (fun _ => rfl) fun c => by
    simp only [Fin.sum_univ_four, CharTwo.add_self_eq_zero, zero_add]
  have hflip : ∀ x, f (Quotient.mk'' x) + f (Quotient.mk'' (D.turn x)) = 1 := fun x => congrFun hf x
  have hbit : ∀ a b : ZMod 2, a + b = 1 → decide (b = 1) = !decide (a = 1) := by decide
  refine ⟨⟨fun x => decide (f (Quotient.mk'' x) = 1), fun x => ?_,
    fun x => hbit _ _ (hflip x)⟩⟩
  refine hbit _ _ ?_
  have h := hflip (D.edge x)
  have hsame : (Quotient.mk'' (D.turn (D.edge x)) : Quotient D.faceSetoid) = Quotient.mk'' x :=
    Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))
  rwa [hsame, add_comm] at h

end Canon.UnorientedDiagram
