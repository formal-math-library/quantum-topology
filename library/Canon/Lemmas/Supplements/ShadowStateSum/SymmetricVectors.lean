/-
The state sum of a shadow in a category without multiplicities.
-/
import Canon.Lemmas.FurtherTheory.ShadowFrames.Relist
import Canon.Lemmas.StatementNotions.ShadowCircles.Weight
import Canon.Lemmas.StatementNotions.ShadowLinks.WithoutMultiplicities

/-!
# The state sum of a shadow in a category without multiplicities

Let all multiplicity spaces have dimension at most one, and let a vector be chosen in each of them,
the same for all orders of the three legs, such that the vectors of opposite germs pair to one.  Then
each six colours have a 6j-symbol in `k`, and nothing is left to contract: the factor of a colouring
is the product of the 6j-symbols at the true vertices, and it vanishes if some edge is not
admissible.

## Main definitions

* `Supplements.ShadowStateSum.IsSymmetricSystem`: systems of such vectors.
* `Supplements.ShadowStateSum.symmetricSixJ`: the 6j-symbol of six colours.
* `Supplements.ShadowStateSum.IsAdmissible`: colourings admissible at every edge.

## Main results

* `Supplements.ShadowStateSum.contraction_eq_finprod`: the factor of an admissible colouring.
* `Supplements.ShadowStateSum.contraction_eq_zero`: that of any other colouring.
* `Supplements.ShadowStateSum.shadowStateSum_eq_finsum`: the state sum.
-/

noncomputable section

namespace Supplements.ShadowStateSum

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow TensorNetwork Geometry
  Geometry.SimplicialComplex FurtherTheory FurtherTheory.ShadowFrames

universe w v u

section Vectors

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {ι : Type*} {V : ι → C} [Preadditive C] {k : Type w} [Field k]
  [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : ι → k}

variable (θ r) in
/-- The vectors `f` make the 6j-symbols numbers: no space has dimension more than one, the
normalised transpositions of the legs keep the vectors, and those of opposite germs pair to `1`. -/
structure IsSymmetricSystem (f : ∀ x y z : ι × Bool, multiplicitySpace V x y z) : Prop where
  finrank_le_one : ∀ x y z, Module.finrank k (multiplicitySpace V x y z) ≤ 1
  swapFirst_apply : ∀ x y z, swapFirst k V r (f x y z) = f y x z
  swapLast_apply : ∀ x y z, swapLast k V r (f x y z) = f x z y
  pairing_eq_one : ∀ x y z, Module.finrank k (multiplicitySpace V x y z) = 1 →
    multiplicityPairing k θ V (f x y z) (f (negLeg z) (negLeg y) (negLeg x)) = 1

variable (k θ) in
/-- The normalised 6j-symbol of the colours `a, b, c, d, e, e'` for a system of vectors: the value
of the tetrahedral graph with its vectors at the nodes. -/
def symmetricSixJ (f : ∀ x y z : ι × Bool, multiplicitySpace V x y z)
    (a b c d e e' : ι × Bool) : k :=
  normalisedSixJ k θ V (f a b c) (f (negLeg c) d e) (f (negLeg e) e' (negLeg a))
    (f (negLeg e') (negLeg d) (negLeg b))

omit [BraidedCategory C] in
/-- The vectors of equal legs are the same. -/
theorem recast_family (f : ∀ x y z : ι × Bool, multiplicitySpace V x y z)
    {x y z x' y' z' : ι × Bool} (hx : x = x') (hy : y = y') (hz : z = z') :
    recast V (f x y z) = f x' y' z' := by
  subst hx hy hz
  exact recast_self V _

/-- A symmetric system has the same vector for every order of three legs. -/
theorem IsSymmetricSystem.relist {f : ∀ x y z : ι × Bool, multiplicitySpace V x y z}
    (hf : IsSymmetricSystem θ r f) {E : Type*} [DecidableEq E] (leg : E → ι × Bool)
    {p q : Fin 3 → E} (hq : Function.Injective q) (hpq : ∀ i, q i ∈ Set.range p) :
    relist k V r leg p q (f (leg (p 0)) (leg (p 1)) (leg (p 2))) =
      f (leg (q 0)) (leg (q 1)) (leg (q 2)) := by
  have h := listing_cases hq hpq
  simp only [SimplicialComplex.relist, hf.swapFirst_apply, hf.swapLast_apply]
  split_ifs with a b c d e
  · exact recast_family f (by rw [a]) (by rw [a]) (by rw [a])
  · exact recast_family f (by rw [b]; rfl) (by rw [b]; rfl) (by rw [b]; rfl)
  · exact recast_family f (by rw [c]; rfl) (by rw [c]; rfl) (by rw [c]; rfl)
  · exact recast_family f (by rw [d]; rfl) (by rw [d]; rfl) (by rw [d]; rfl)
  · exact recast_family f (by rw [e]; rfl) (by rw [e]; rfl) (by rw [e]; rfl)
  · have g : q = ![p 2, p 1, p 0] := by tauto
    exact recast_family f (by rw [g]; rfl) (by rw [g]; rfl) (by rw [g]; rfl)

end Vectors

section Contraction

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  {ι : Type*} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {V : ι → C} {r : ι → k} (ε : T.RegionOrientation) (F : T.GermFrame) (col : Finset E → ι)
  {f : ∀ x y z : ι × Bool, multiplicitySpace V x y z}

variable (V) in
/-- The colouring is admissible: at every singular edge there are nonzero vectors. -/
def IsAdmissible : Prop :=
  ∀ w x, T.IsSingularEdge w x → Nontrivial (germSpace V ε F col w x)

/-- The colour of the corner `i` at the germ `p` of a true vertex `w`. -/
def cornerLeg (w : E) (p : Fin 4) (i : Fin 3) : ι × Bool :=
  germLeg ε col w (F.quadNumbering w p) (F.side w (F.quadNumbering w p) i)

variable (k θ f) in
/-- The 6j-symbol at a true vertex `w`, of the colours of the six corners there. -/
def cornerSixJ (w : E) : k :=
  symmetricSixJ k θ f (cornerLeg ε F col w 0 0) (cornerLeg ε F col w 0 1) (cornerLeg ε F col w 0 2)
    (cornerLeg ε F col w 1 1) (cornerLeg ε F col w 1 2) (cornerLeg ε F col w 2 1)

variable (f) in
/-- The vector of a system at the germ `w x`. -/
def familyVector (w x : E) : germSpace V ε F col w x :=
  f (germLeg ε col w x (F.side w x 0)) (germLeg ε col w x (F.side w x 1))
    (germLeg ε col w x (F.side w x 2))

variable {ε col}

/-- At a singular edge a symmetric system gives the vectors at both ends. -/
theorem germVectorOf_family (hf : IsSymmetricSystem θ r f) {w x : E} (h : T.IsSingularEdge w x) :
    germVectorOf k V r ε F col (fun e => familyVector ε F col f e.1.1 e.1.2)
      (fun _ => f _ _ _) w x = familyVector ε F col f w x := by
  have h' := isSingularEdge_symm h
  unfold germVectorOf
  split_ifs with hw hx
  · rfl
  · have hs : ∀ i, germLeg ε col w x (F.side x w i) = negLeg (germLeg ε col x w (F.side x w i)) :=
      fun i => germLeg_swap ε col (isOrderedFace_side F h' i)
    have hrange : ∀ i, F.side w x i ∈ Set.range ![F.side x w 2, F.side x w 1, F.side x w 0] := by
      rw [range_revListing]
      exact side_mem_swap F F h
    exact (congrArg _ (recast_family f (hs 2).symm (hs 1).symm (hs 0).symm)).trans
      (hf.relist _ (F.side_spec w x h).1 hrange)
  · exact absurd ⟨h', (F.isFirst_spec x w h').2 fun hf => hw ⟨h, hf⟩⟩ hx

/-- The value of a symmetric system at a true vertex is the 6j-symbol of the six corners. -/
theorem quadValueOf_family (hcol : ∀ u s t, T.SameCorner u s t → col s = col t) {w : E}
    (hw : (T.branches w).ncard = 4) :
    quadValueOf k θ V ε F col (familyVector ε F col f) w = cornerSixJ k θ ε F col f w := by
  have e := fun {p q : Fin 4} {i j : Fin 3} (hp : planarTarget p i = q)
    (hq : planarTarget q j = p) => germLeg_quadNumbering ε F hcol hw hp hq
  simp only [quadValueOf, familyVector, cornerSixJ, symmetricSixJ, cornerLeg]
  rw [recast_family f (e (p := 0) (q := 1) (i := 2) (j := 0) rfl rfl) rfl rfl,
    recast_family f (e (p := 1) (q := 2) (i := 2) (j := 0) rfl rfl) rfl
      (e (p := 0) (q := 2) (i := 0) (j := 2) rfl rfl),
    recast_family f (e (p := 2) (q := 3) (i := 1) (j := 0) rfl rfl)
      (e (p := 1) (q := 3) (i := 1) (j := 1) rfl rfl)
      (e (p := 0) (q := 3) (i := 1) (j := 2) rfl rfl)]

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]

/-- **The factor of an admissible colouring without multiplicities** is the product over the true
vertices of the symmetric 6j-symbols of the six colours meeting there. -/
theorem contraction_eq_finprod (hθ : IsRibbon θ) (hT : T.faces.Finite)
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    (hcol : ∀ u s t, T.SameCorner u s t → col s = col t) (hf : IsSymmetricSystem θ r f)
    (h : IsAdmissible V ε F col) :
    contraction k hθ V r ε F col =
      ∏ᶠ w : {w : E // (T.branches w).ncard = 4}, cornerSixJ k θ ε F col f w := by
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have h1 : ∀ w x, T.IsSingularEdge w x → Module.finrank k (germSpace V ε F col w x) = 1 :=
    fun w x hx => (hf.finrank_le_one _ _ _).antisymm (Module.finrank_pos_iff.2 (h w x hx))
  have hs2 : ∀ w, (T.branches w).ncard = 2 → ∀ i, T.IsSingularEdge w (F.pairNumbering w i) :=
    fun w hw i => (F.pair_spec w hw).1.subset ⟨i, rfl⟩
  have hs4 : ∀ w, (T.branches w).ncard = 4 → ∀ i, T.IsSingularEdge w (F.quadNumbering w i) :=
    fun w hw i => (F.quad_spec w hw).1.subset ⟨i, rfl⟩
  rw [contraction_eq, StatementNotions.ShadowLinks.vertexEdgeFactor_eq_finprod θ hT hval F
    (fun e => familyVector ε F col f e.1.1 e.1.2) (fun _ => f _ _ _)
    (fun e => ⟨hf.finrank_le_one _ _ _, hf.pairing_eq_one _ _ _ (h1 _ _ e.2.1)⟩) fun w hw => ?_]
  · refine finprod_congr fun w => (Eq.trans ?_ (quadValueOf_family F hcol w.2))
    simp only [quadValueOf, germVectorOf_family F hf (hs4 w w.2 _)]
  · have e := fun j => germLeg_pairNumbering ε F hcol hw j
    simp only [pairValueOf, germVectorOf_family F hf (hs2 w hw _)]
    exact (congrArg (multiplicityPairing k θ V _) (recast_family f (e 2) (e 1) (e 0))).trans
      (hf.pairing_eq_one _ _ _ (h1 _ _ (hs2 w hw 0)))

/-- **The factor of a colouring that is not admissible vanishes.** -/
theorem contraction_eq_zero (hθ : IsRibbon θ) (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i))
    (hr : ∀ i, r i ≠ 0) (hadm : ¬IsAdmissible V ε F col) : contraction k hθ V r ε F col = 0 := by
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  simp only [IsAdmissible, not_forall, not_nontrivial_iff_subsingleton] at hadm
  obtain ⟨w, x, hx, h0⟩ := hadm
  have hx' := isSingularEdge_symm hx
  have key : ∀ e : FirstEnds F, Subsingleton (germSpace V ε F col e.1.1 e.1.2) →
      contraction k hθ V r ε F col = 0 := fun e he => by
    have : IsEmpty (EdgeStates k V ε F col) := ⟨fun s =>
      (Module.Free.chooseBasis k (germSpace V ε F col e.1.1 e.1.2)).ne_zero (s e)
        (Subsingleton.elim _ _)⟩
    exact finsum_of_isEmpty _
  by_cases hw : F.isFirst w x
  · exact key ⟨(w, x), hx, hw⟩ h0
  · refine key ⟨(x, w), hx', (F.isFirst_spec x w hx').2 hw⟩ ?_
    have hs : ∀ i, germLeg ε col x w (F.side w x i) = negLeg (germLeg ε col w x (F.side w x i)) :=
      fun i => germLeg_swap ε col (isOrderedFace_side F hx i)
    rw [← Module.finrank_zero_iff (R := k)] at h0 ⊢
    rw [← h0, ← StatementNotions.ShadowCircles.finrank_opposite k V (germLeg ε col w x _), ← hs, ← hs,
      ← hs]
    refine StatementNotions.ShadowCircles.finrank_listing hθ h hr (germLeg ε col x w)
      (q := ![F.side w x 2, F.side w x 1, F.side w x 0]) (F.side_spec _ _ hx').1
      (injective_revListing (F.side_spec _ _ hx).1) ?_
    rw [range_revListing]
    exact Set.Subset.antisymm
      (by rintro _ ⟨j, rfl⟩; exact side_mem_swap F F hx' j)
      (by rintro _ ⟨j, rfl⟩; exact side_mem_swap F F hx j)

end Contraction

section StateSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {r : TensorCat.SimpleClass C → k}

open Classical in
/-- **The state sum of a closed polyhedron in a category without multiplicities**: the sum over the
admissible colourings of the factors of the regions times the symmetric 6j-symbols at the true
vertices. -/
theorem shadowStateSum_eq_finsum (hT : T.faces.Finite) (hX : IsClosedPLSimplePolyhedron T.space)
    (hC : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hr : ∀ a, r a ^ 2 = twistScalar k θ a.out)
    (hr' : haveI := hC.1.1; ∀ a, r (TensorCat.SimpleClass.dual k a) = r a)
    {f : ∀ x y z : TensorCat.SimpleClass C × Bool,
      multiplicitySpace TensorCat.SimpleClass.out x y z}
    (hf : IsSymmetricSystem θ r f) (ε : T.RegionOrientation) (F : T.GermFrame)
    (g : Regions T.space → ℤ) :
    haveI := hC.1.1
    FurtherTheory.shadowStateSum hC r ε F g =
      ∑ᶠ φ : Regions T.space → TensorCat.SimpleClass C,
        let col := faceColour φ (TensorCat.SimpleClass.unit k C)
        if IsAdmissible TensorCat.SimpleClass.out ε F col then
          (∏ᶠ Y, ribbonScalarDim k θ (φ Y).out ^ regionEuler T Y.1 * r (φ Y) ^ g Y) *
            ∏ᶠ w : {w : E // (T.branches w).ncard = 4}, cornerSixJ k θ ε F col f w
        else 0 := by
  have := hC.1.1
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  have h := StatementNotions.ShadowCircles.twist_eq_and_root_ne_zero (θ := θ) hS hr
  rw [shadowStateSum_of_closed hC hr hr' ε F g _ hT hX]
  refine finsum_congr fun φ => ?_
  simp only
  split_ifs with hadm
  · rw [contraction_eq_finprod F hC.1.2 hT (fun w x => SimpleComplex.ncard_branches hT hX)
      (fun u s t => (StatementNotions.ShadowCircles.colours_faceColour φ _).eq_of_sameCorner hT hX) hf
      hadm]
  · rw [contraction_eq_zero F hC.1.2 (fun a => (h a).1) (fun a => (h a).2) hadm, mul_zero]

end StateSum

end Supplements.ShadowStateSum
