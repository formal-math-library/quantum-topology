/-
A loop in one plaquette as the operator of a colouring.
-/
import Canon.Lemmas.StringNet.GappedBoundary.Colour
import Canon.Lemmas.StringNet.GappedBoundary.ColourVertex
import Canon.Lemmas.StringNet.GappedBoundary.Local
import Canon.Lemmas.StringNet.GappedBoundary.PulledCorner

/-!
# A loop in one plaquette as the operator of a colouring

A loop `X` in the plaquette `p` is the operator of the colouring with `X` at `p` and the unit
object elsewhere, inserted at the vertices of `p`.

* `StringNet.sum_resolution`: the lists of `StringNet.resolution` resolve the identity.
* `StringNet.bulkLoopMap_eq`, `StringNet.boundaryLoopMap_eq`: a resolved loop at a corner is a
  resolved insertion of colours.
* `StringNet.SurfaceLattice.plaquetteLoop_eq_colourOperator`: the comparison.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat TensorCat.GappedBoundary

variable (k : Type w) [Field k]

section Resolution

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [IsLocallyFinite k D]
  [IsSemisimple D] [IsAlgClosed k]

/-- The basis vectors of a resolution and their partners are dual. -/
theorem resolution_spec (T : D) (y : SimpleClass D) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) k (y.out ⟶ T)) (P : Fin n → (T ⟶ y.out)),
      resolution k T y.out = List.ofFn (fun i => (b i, P i)) ∧
        ∀ i j, b j ≫ P i = if j = i then 𝟙 y.out else 0 := by
  have : Module.Finite k (y.out ⟶ T) := IsLocallyFinite.finite_hom y.out T
  refine ⟨_, Module.finBasis k (y.out ⟶ T), _, rfl, fun i j => ?_⟩
  rw [comp_homToSimpleEquiv_symm, LinearMap.smulRight_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

/-- The lists of resolutions resolve the identity. -/
theorem sum_resolution [Fintype (SimpleClass D)] (T : D) :
    ∑ y : SimpleClass D, ∑ r : Fin (resolution k T y.out).length,
      ((resolution k T y.out).get r).2 ≫ ((resolution k T y.out).get r).1 = 𝟙 T := by
  classical
  have : Limits.HasKernels D := IsLocallyFinite.hasKernels k D
  choose n b P hL hP using resolution_spec k T
  have key : ∀ y, ∑ r : Fin (resolution k T y.out).length,
      ((resolution k T y.out).get r).2 ≫ ((resolution k T y.out).get r).1 =
        ∑ i, P y i ≫ b y i := fun y => by
    have hlen : (resolution k T y.out).length = n y := by rw [hL y, List.length_ofFn]
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun r => ?_
    simp [List.getElem_of_eq (hL y)]
    rfl
  simp only [key]
  have hf : ∀ (z : SimpleClass D) (f : z.out ⟶ T), f ≫ ∑ y, ∑ i, P y i ≫ b y i = f := fun z f => by
    rw [Preadditive.comp_sum, Finset.sum_eq_single z]
    · rw [Preadditive.comp_sum]
      conv_rhs => rw [← (b z).sum_repr f]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : f ≫ P z i = (b z).repr f i • 𝟙 z.out := by
        conv_lhs => rw [← (b z).sum_repr f]
        rw [Preadditive.sum_comp]
        simp [hP z]
      rw [← Category.assoc, this, Linear.smul_comp, Category.id_comp]
    · intro y _ hy
      simp only [Preadditive.comp_sum, ← Category.assoc]
      exact Finset.sum_eq_zero fun i _ => by
        rw [SimpleClass.homOrthogonal_out.eq_zero (Ne.symm hy) (f ≫ P y i),
          Limits.zero_comp]
    · simp
  obtain ⟨d⟩ := nonempty_decomposition_out k T
  rw [← Category.id_comp (∑ y, ∑ i, P y i ≫ b y i), ← d.total, Preadditive.sum_comp]
  simp only [Category.assoc, hf]

end Resolution

variable {k} {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {X : C}

section Pulled

variable {q : EdgeSides} {β : Bool} {a b : C}

/-- An edge with a loop pulled onto it between plaquettes of given colours. -/
def pulledAt (hl : sideColour q.1 X = a) (hr : sideColour q.2 X = b) (y : C) :
    pulled q X y ≅ bulkEdge a b y :=
  pulledIso q X y ≪≫ eqToIso (by rw [hl, hr])

/-- A boundary edge with a loop pulled onto it beside a plaquette of a given colour. -/
def boundaryPulledAt (hl : sideColour β X = a) (m : M) : boundaryPulled β X m ≅ a ⊙ₗ m :=
  boundaryPulledIso β X m ≪≫ eqToIso (by rw [hl])

/-- A resolution of a pulled edge as one of the edge between coloured plaquettes. -/
def pulledPair (hl : sideColour q.1 X = a) (hr : sideColour q.2 X = b) {x y : C}
    (r : (x ⟶ pulled q X y) × (pulled q X y ⟶ x)) :
    (x ⟶ bulkEdge a b y) × (bulkEdge a b y ⟶ x) :=
  (r.1 ≫ (pulledAt hl hr y).hom, (pulledAt hl hr y).inv ≫ r.2)

/-- A resolution of a pulled boundary edge as one of the edge beside a coloured plaquette. -/
def boundaryPulledPair (hl : sideColour β X = a) {m n : M}
    (r : (n ⟶ boundaryPulled β X m) × (boundaryPulled β X m ⟶ n)) :
    (n ⟶ a ⊙ₗ m) × (a ⊙ₗ m ⟶ n) :=
  (r.1 ≫ (boundaryPulledAt hl m).hom, (boundaryPulledAt hl m).inv ≫ r.2)

end Pulled

/-- **A resolved loop at the corners of a bulk vertex is a resolved insertion of colours.** -/
theorem bulkLoopMap_eq (split : Bool) {q₀ q₁ q₂ : EdgeSides} (hq : IsBulkCorner q₀ q₁ q₂)
    {a b sM q r sR A B D A' B' D' : C} (e₁ : a = b) (e₂ : q = sM) (e₃ : r = sR)
    (hl₀ : sideColour q₀.1 X = a) (hr₀ : sideColour q₀.2 X = sR) (hl₁ : sideColour q₁.1 X = b)
    (hr₁ : sideColour q₁.2 X = q) (hl₂ : sideColour q₂.1 X = sM) (hr₂ : sideColour q₂.2 X = r)
    (r₀ : (A' ⟶ pulled q₀ X A) × (pulled q₀ X A ⟶ A'))
    (r₁ : (B' ⟶ pulled q₁ X B) × (pulled q₁ X B ⟶ B'))
    (r₂ : (D' ⟶ pulled q₂ X D) × (pulled q₂ X D ⟶ D')) :
    bulkLoopMap k split X q₀ q₁ q₂ r₀ r₁ r₂ =
      bulkSandwich k split (pulledPair hl₀ hr₀ r₀) (pulledPair hl₁ hr₁ r₁)
          (pulledPair hl₂ hr₂ r₂) ∘ₗ
        bulkInsert k split e₁ e₂ e₃ A B D := by
  obtain ⟨l, r'⟩ := q₀
  obtain ⟨l', m⟩ := q₁
  obtain ⟨m', r''⟩ := q₂
  obtain ⟨rfl, rfl, rfl⟩ : l = l' ∧ m = m' ∧ r'' = r' := hq
  subst hl₀ hr₀ hl₁ hr₁ hl₂ hr₂
  cases split
  · refine LinearMap.ext fun (φ : B ⊗ D ⟶ A) => ?_
    change (r₁.1 ⊗ₘ r₂.1) ≫ (mergeCorner k X A B D (l, r'') (l, m) (m, r'') φ) ≫ r₀.2 =
      ((r₁.1 ≫ (pulledAt rfl rfl B).hom) ⊗ₘ (r₂.1 ≫ (pulledAt rfl rfl D).hom)) ≫
        ((bulkMap (𝟙 _) (𝟙 _) (𝟙 B) ⊗ₘ bulkMap (𝟙 _) (𝟙 _) (𝟙 D)) ≫
          mergeInsert (sideColour l X) (sideColour m X) (sideColour r'' X) φ) ≫
          (pulledAt (q := (l, r'')) rfl rfl A).inv ≫ r₀.2
    rw [mergeCorner_eq_mergeInsert k l m r'' φ, bulkMap_id, bulkMap_id, id_tensorHom_id]
    simp only [pulledAt, eqToIso_refl, Iso.trans_refl, Category.assoc, Category.id_comp,
      tensorHom_comp_tensorHom_assoc]
  · refine LinearMap.ext fun (φ : A ⟶ B ⊗ D) => ?_
    change r₀.1 ≫ (splitCorner k X A B D (l, r'') (l, m) (m, r'') φ) ≫ (r₁.2 ⊗ₘ r₂.2) =
      (r₀.1 ≫ (pulledAt rfl rfl A).hom) ≫
        (splitInsert (sideColour l X) (sideColour m X) (sideColour r'' X) φ ≫
          (bulkMap (𝟙 _) (𝟙 _) (𝟙 B) ⊗ₘ bulkMap (𝟙 _) (𝟙 _) (𝟙 D))) ≫
          (((pulledAt (q := (l, m)) rfl rfl B).inv ≫ r₁.2) ⊗ₘ
            ((pulledAt (q := (m, r'')) rfl rfl D).inv ≫ r₂.2))
    rw [splitCorner_eq_splitInsert k l m r'' φ, bulkMap_id, bulkMap_id, id_tensorHom_id]
    simp only [pulledAt, eqToIso_refl, Iso.trans_refl, Category.assoc, Category.id_comp,
      tensorHom_comp_tensorHom]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **A resolved loop at the corners of a boundary vertex is a resolved insertion of colours.** -/
theorem boundaryLoopMap_eq [ActionLinear k C M] (split : Bool) {q : EdgeSides} {b₁ b₂ : Bool}
    (hq : IsBoundaryCorner split q b₁ b₂) {pl pr pB pA x x' : C} {m n m' n' : M}
    (e₁ : pl = bif split then pB else pA) (e₂ : pr = bif split then pA else pB)
    (hl : sideColour q.1 X = pl) (hr : sideColour q.2 X = pr) (hB : sideColour b₁ X = pB)
    (hA : sideColour b₂ X = pA) (r : (x' ⟶ pulled q X x) × (pulled q X x ⟶ x'))
    (r₁ : (m' ⟶ boundaryPulled b₁ X m) × (boundaryPulled b₁ X m ⟶ m'))
    (r₂ : (n' ⟶ boundaryPulled b₂ X n) × (boundaryPulled b₂ X n ⟶ n')) :
    boundaryLoopMap k split X q b₁ b₂ r r₁ r₂ =
      boundarySandwich k split (pulledPair hl hr r) (boundaryPulledPair hB r₁)
          (boundaryPulledPair hA r₂) ∘ₗ
        boundaryInsert k split e₁ e₂ x m n := by
  obtain ⟨l, r'⟩ := q
  cases split
  · obtain ⟨rfl, rfl⟩ : l = b₂ ∧ r' = b₁ := hq
    subst hl hr hB hA
    refine LinearMap.ext fun (φ : x ⊙ₗ m ⟶ n) => ?_
    change (r.1 ⊙ₗₘ r₁.1) ≫ (boundaryMergeCorner k X x m n (l, r') r' l φ) ≫ r₂.2 =
      ((r.1 ≫ (pulledAt rfl rfl x).hom) ⊙ₗₘ (r₁.1 ≫ (boundaryPulledAt rfl m).hom)) ≫
        ((bulkMap (𝟙 _) (𝟙 _) (𝟙 x) ⊙ₗₘ 𝟙 (sideColour r' X ⊙ₗ m)) ≫
          inInsert (sideColour l X) (sideColour r' X) φ) ≫
          (boundaryPulledAt rfl n).inv ≫ r₂.2
    rw [boundaryMergeCorner_eq_inInsert k l r' φ, bulkMap_id]
    simp [pulledAt, boundaryPulledAt, actionHom_comp]
  · obtain ⟨rfl, rfl⟩ : l = b₁ ∧ r' = b₂ := hq
    subst hl hr hB hA
    refine LinearMap.ext fun (φ : m ⟶ x ⊙ₗ n) => ?_
    change r₁.1 ≫ (boundarySplitCorner k X x m n (l, r') l r' φ) ≫ (r.2 ⊙ₗₘ r₂.2) =
      (r₁.1 ≫ (boundaryPulledAt rfl m).hom) ≫
        (outInsert (sideColour l X) (sideColour r' X) φ ≫
          (bulkMap (𝟙 _) (𝟙 _) (𝟙 x) ⊙ₗₘ 𝟙 (sideColour r' X ⊙ₗ n))) ≫
          (((pulledAt (q := (l, r')) rfl rfl x).inv ≫ r.2) ⊙ₗₘ
            ((boundaryPulledAt rfl n).inv ≫ r₂.2))
    rw [boundarySplitCorner_eq_outInsert k l r' φ, bulkMap_id]
    simp [pulledAt, boundaryPulledAt, actionHom_comp]

section Weights

variable [IsFusion k C] [IsAlgClosed k]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- Away from a loop the resolution of an edge is the identity. -/
theorem edgeResolution_away {y y' : SimpleClass C}
    (r : Fin (edgeResolution k X y y' .away).length) :
    ∃ h : y' = y, ((edgeResolution k X y y' .away).get r).1 = eqToHom (congrArg SimpleClass.out h) ∧
      ((edgeResolution k X y y' .away).get r).2 = eqToHom (congrArg SimpleClass.out h.symm) := by
  by_cases h : y' = y
  · refine ⟨h, ?_⟩
    have hm := List.get_mem (edgeResolution k X y y' .away) r
    simp only [edgeResolution, dif_pos h, List.mem_singleton] at hm
    exact ⟨congrArg Prod.fst hm, congrArg Prod.snd hm⟩
  · exact absurd (Fin.pos r) (by simp [edgeResolution, h])

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsFusion k C] in
/-- Away from a loop the resolution of a boundary edge is the identity. -/
theorem boundaryEdgeResolution_away [IsModuleCategory k C M] [IsSemisimple M] {y y' : SimpleClass M}
    (r : Fin (boundaryEdgeResolution k X y y' false).length) :
    ∃ h : y' = y,
      ((boundaryEdgeResolution k X y y' false).get r).1 = eqToHom (congrArg SimpleClass.out h) ∧
      ((boundaryEdgeResolution k X y y' false).get r).2 =
        eqToHom (congrArg SimpleClass.out h.symm) := by
  by_cases h : y' = y
  · refine ⟨h, ?_⟩
    have hm := List.get_mem (boundaryEdgeResolution k X y y' false) r
    simp only [boundaryEdgeResolution, dif_pos h, List.mem_singleton] at hm
    exact ⟨congrArg Prod.fst hm, congrArg Prod.snd hm⟩
  · exact absurd (Fin.pos r) (by simp [boundaryEdgeResolution, h])

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- An end away from the loop has weight one. -/
theorem homScalar_pulledPair_away {q : EdgeSides} (hq : q = .away) {a b : C}
    (hl : sideColour q.1 X = a) (hr : sideColour q.2 X = b) (ha : a = 𝟙_ C) (hb : b = 𝟙_ C)
    {y y' : SimpleClass C} (r : Fin (edgeResolution k X y y' q).length) :
    homScalar k y' y ((pulledPair hl hr ((edgeResolution k X y y' q).get r)).1 ≫
        (bulkUnitAt ha hb y.out).hom) = 1 ∧
      homScalar k y y' ((bulkUnitAt ha hb y.out).inv ≫
        (pulledPair hl hr ((edgeResolution k X y y' q).get r)).2) = 1 := by
  subst hq hl hr
  obtain ⟨rfl, h₁, h₂⟩ := edgeResolution_away r
  simp only [pulledPair, h₁, h₂]
  change homScalar k y' y' ((𝟙 _ ≫ (bulkUnit y'.out).inv ≫ 𝟙 _) ≫ 𝟙 _ ≫ (bulkUnit y'.out).hom) = 1 ∧
    homScalar k y' y' (((bulkUnit y'.out).inv ≫ 𝟙 _) ≫ (𝟙 _ ≫ (bulkUnit y'.out).hom) ≫ 𝟙 _) = 1
  simp

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsFusion k C] in
/-- An end of a boundary edge away from the loop has weight one. -/
theorem homScalar_boundaryPulledPair_away [IsModuleCategory k C M] [IsSemisimple M] {b : Bool}
    (hb : b = false) {a : C} (hl : sideColour b X = a) (ha : a = 𝟙_ C) {y y' : SimpleClass M}
    (r : Fin (boundaryEdgeResolution k X y y' b).length) :
    homScalar k y' y ((boundaryPulledPair hl ((boundaryEdgeResolution k X y y' b).get r)).1 ≫
        (bdryUnitAt ha y.out).hom) = 1 ∧
      homScalar k y y' ((bdryUnitAt ha y.out).inv ≫
        (boundaryPulledPair hl ((boundaryEdgeResolution k X y y' b).get r)).2) = 1 := by
  subst hb hl
  obtain ⟨rfl, h₁, h₂⟩ := boundaryEdgeResolution_away r
  simp only [boundaryPulledPair, h₁, h₂]
  change homScalar k y' y' ((𝟙 _ ≫ (λₗ[C] y'.out).inv ≫ 𝟙 _) ≫ 𝟙 _ ≫ (λₗ[C] y'.out).hom) = 1 ∧
    homScalar k y' y' (((λₗ[C] y'.out).inv ≫ 𝟙 _) ≫ (𝟙 _ ≫ (λₗ[C] y'.out).hom) ≫ 𝟙 _) = 1
  simp

end Weights

namespace SurfaceLattice

open BoundaryLattice (endEdgeOf leavesOf)

variable {V W E : Type*} {L : SurfaceLattice V W E} (p : L.Plaquette) (X)

section Colour

attribute [local instance] Classical.propDecidable

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] in
/-- The colour of a plaquette of a colouring with one loop. -/
theorem sideColour_decide (q : L.Plaquette) :
    sideColour (decide (q = p)) X = Function.update (fun _ => 𝟙_ C) p X q := by
  by_cases h : q = p
  · subst h
    simp [sideColour]
  · simp [sideColour, h]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] in
/-- The colours beside a bulk edge of a colouring with one loop. -/
theorem colour_edgePos (e : E) :
    sideColour (L.edgePos p e).1 X = Function.update (fun _ => 𝟙_ C) p X (L.leftPlaquette e) ∧
      sideColour (L.edgePos p e).2 X = Function.update (fun _ => 𝟙_ C) p X (L.rightPlaquette e) :=
  ⟨sideColour_decide X p _, sideColour_decide X p _⟩

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] in
/-- The colour beside a boundary edge of a colouring with one loop. -/
theorem colour_boundaryEdgePos (w : W) :
    sideColour (L.boundaryEdgePos p w) X =
      Function.update (fun _ => 𝟙_ C) p X (L.sidePlaquette w) :=
  sideColour_decide X p _

end Colour

/-- Two edges at a vertex have a plaquette between them or not. -/
theorem isBulkCorner_edgePos (v : V) :
    IsBulkCorner (L.edgePos p (L.leg v 0)) (L.edgePos p (L.leg v 1)) (L.edgePos p (L.leg v 2)) := by
  classical
  exact ⟨congrArg (fun q => decide (q = p)) (L.leftPlaquette_leg_one v).symm,
    congrArg (fun q => decide (q = p)) (L.rightPlaquette_leg_one v),
    congrArg (fun q => decide (q = p)) (L.rightPlaquette_leg_two v)⟩

/-- The bulk edge at a boundary vertex and a boundary edge have a plaquette between them or not. -/
theorem isBoundaryCorner_edgePos (w : W) :
    IsBoundaryCorner (L.boundarySplit w) (L.edgePos p (L.boundaryLeg w))
      (L.boundaryEdgePos p (L.next.symm w)) (L.boundaryEdgePos p w) := by
  classical
  have h₁ := congrArg (fun q => decide (q = p)) (L.leftPlaquette_boundaryLeg w)
  have h₂ := congrArg (fun q => decide (q = p)) (L.rightPlaquette_boundaryLeg w)
  cases h : L.boundarySplit w <;> rw [h] at h₁ h₂ <;> exact ⟨h₁, h₂⟩

section Loop

variable [IsAlgClosed k] [IsFusion k C] [IsModuleCategory k C M] [IsSemisimple M]

attribute [local instance] Classical.propDecidable

/-- The morphisms of a choice at a bulk edge, for the colouring with one loop. -/
def choicePair {e : E} {y : SimpleClass C}
    (t : Σ y', Fin (edgeResolution k X y y' (L.edgePos p e)).length) :=
  pulledPair (colour_edgePos X p e).1 (colour_edgePos X p e).2
    ((edgeResolution k X y t.1 (L.edgePos p e)).get t.2)

/-- The morphisms of a choice at a boundary edge, for the colouring with one loop. -/
def boundaryChoicePair {w : W} {y : SimpleClass M}
    (t : Σ y', Fin (boundaryEdgeResolution k X y y' (L.boundaryEdgePos p w)).length) :=
  boundaryPulledPair (colour_boundaryEdgePos X p w)
    ((boundaryEdgeResolution k X y t.1 (L.boundaryEdgePos p w)).get t.2)

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass M)]

/-- Reindexing of the choices at an edge by an initial segment of the natural numbers. -/
abbrev edgeIndex (e : E) (y : SimpleClass C) :=
  Fintype.equivFin (Σ y', Fin (edgeResolution k X y y' (L.edgePos p e)).length)

/-- Reindexing of the choices at a boundary edge. -/
abbrev boundaryEdgeIndex (w : W) (y : SimpleClass M) :=
  Fintype.equivFin (Σ y', Fin (boundaryEdgeResolution k X y y' (L.boundaryEdgePos p w)).length)

/-- The resolution of a bulk edge used by a loop. -/
def edgeResolutionFamily (e : E) (y : SimpleClass C) :
    Resolution (pulled (L.edgePos p e) X y.out) where
  index := Fin (Fintype.card (Σ y', Fin (edgeResolution k X y y' (L.edgePos p e)).length))
  idx t := ((edgeIndex X p e y).symm t).1
  ι t := ((edgeResolution k X y _ (L.edgePos p e)).get ((edgeIndex X p e y).symm t).2).1
  π t := ((edgeResolution k X y _ (L.edgePos p e)).get ((edgeIndex X p e y).symm t).2).2
  total := by
    rw [(edgeIndex X p e y).symm.sum_comp fun t =>
      ((edgeResolution k X y _ (L.edgePos p e)).get t.2).2 ≫
        ((edgeResolution k X y _ (L.edgePos p e)).get t.2).1, Fintype.sum_sigma]
    generalize L.edgePos p e = q
    rcases q with ⟨_ | _, _ | _⟩
    · rw [Finset.sum_eq_single y]
      · refine (Finset.sum_congr rfl fun r _ => ?_).trans
          (show ∑ _ : Fin (edgeResolution k X y y .away).length, 𝟙 y.out = 𝟙 y.out by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            simp [edgeResolution])
        obtain ⟨_, h₁, h₂⟩ := edgeResolution_away r
        rw [h₁, h₂]
        exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
      · exact fun y' _ hy => Finset.sum_eq_zero fun r _ => absurd (edgeResolution_away r).1 hy
      · simp
    all_goals exact sum_resolution k _

/-- The resolution of a boundary edge used by a loop. -/
def boundaryEdgeResolutionFamily (w : W) (y : SimpleClass M) :
    Resolution (boundaryPulled (L.boundaryEdgePos p w) X y.out) where
  index := Fin (Fintype.card
    (Σ y', Fin (boundaryEdgeResolution k X y y' (L.boundaryEdgePos p w)).length))
  idx t := ((boundaryEdgeIndex X p w y).symm t).1
  ι t := ((boundaryEdgeResolution k X y _ (L.boundaryEdgePos p w)).get
    ((boundaryEdgeIndex X p w y).symm t).2).1
  π t := ((boundaryEdgeResolution k X y _ (L.boundaryEdgePos p w)).get
    ((boundaryEdgeIndex X p w y).symm t).2).2
  total := by
    rw [(boundaryEdgeIndex X p w y).symm.sum_comp fun t =>
      ((boundaryEdgeResolution k X y _ (L.boundaryEdgePos p w)).get t.2).2 ≫
        ((boundaryEdgeResolution k X y _ (L.boundaryEdgePos p w)).get t.2).1, Fintype.sum_sigma]
    generalize L.boundaryEdgePos p w = b
    rcases b with _ | _
    · rw [Finset.sum_eq_single y]
      · refine (Finset.sum_congr rfl fun r _ => ?_).trans
          (show ∑ _ : Fin (boundaryEdgeResolution k X y y false).length, 𝟙 y.out = 𝟙 y.out by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            simp [boundaryEdgeResolution])
        obtain ⟨_, h₁, h₂⟩ := boundaryEdgeResolution_away r
        rw [h₁, h₂]
        exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
      · exact fun y' _ hy =>
          Finset.sum_eq_zero fun r _ => absurd (boundaryEdgeResolution_away r).1 hy
      · simp
    · exact sum_resolution k _

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass M)] in
/-- **A summand of a loop is a resolved insertion of the colouring with one loop.** -/
theorem siteMap_loopSite_eq_insertionTerm (l : Labels C M (W := W) (E := E))
    (c : ∀ e, Σ y', Fin (edgeResolution k X (l.1 e) y' (L.edgePos p e)).length)
    (d : ∀ w, Σ y', Fin (boundaryEdgeResolution k X (l.2 w) y' (L.boundaryEdgePos p w)).length) :
    L.siteMap k C M (fun e => relabel k (l.1 e) (c e).1) (fun w => relabel k (l.2 w) (d w).1)
        (loopSite p X fun e => ⟨(l.1 e, (c e).1), (c e).2⟩)
        (loopBoundarySite p X (fun e => ⟨(l.1 e, (c e).1), (c e).2⟩)
          fun w => ⟨(l.2 w, (d w).1), (d w).2⟩) =
      insertionTerm (L.OnPlaquette p) (L.BoundaryOnPlaquette p)
        ((L.colourFamily k C M (Function.update (fun _ => 𝟙_ C) p X)).at l)
        (fun e => (c e).1, fun w => (d w).1)
        (fun e => (choicePair X p (c e)).1) (fun e => (choicePair X p (c e)).2)
        (fun w => (boundaryChoicePair X p (d w)).1)
        (fun w => (boundaryChoicePair X p (d w)).2) := by
  have hwt : ∀ e, L.edgePos p e = .away → ∀ x, endEdgeOf L.leg L.boundaryLeg x = e →
      Insertion.endWeight ((L.colourFamily k C M (Function.update (fun _ => 𝟙_ C) p X)).at l)
        (fun e => (c e).1, fun w => (d w).1)
        (fun e => (choicePair X p (c e)).1) (fun e => (choicePair X p (c e)).2) x = 1 := by
    rintro _ he x rfl
    have ha : Function.update (fun _ => 𝟙_ C) p X
        (L.leftPlaquette (endEdgeOf L.leg L.boundaryLeg x)) = 𝟙_ C :=
      (colour_edgePos X p _).1.symm.trans (by rw [he]; rfl)
    have hb : Function.update (fun _ => 𝟙_ C) p X
        (L.rightPlaquette (endEdgeOf L.leg L.boundaryLeg x)) = 𝟙_ C :=
      (colour_edgePos X p _).2.symm.trans (by rw [he]; rfl)
    have h := homScalar_pulledPair_away he (colour_edgePos X p _).1 (colour_edgePos X p _).2
      ha hb (c (endEdgeOf L.leg L.boundaryLeg x)).2
    unfold Insertion.endWeight
    simp only [colourFamily]
    cases leavesOf L.split L.boundarySplit x <;> simp only [cond_false, cond_true] <;>
      rw [dif_pos ⟨ha, hb⟩]
    · exact h.1
    · exact h.2
  have hwB : ∀ u, L.boundaryEdgePos p u = false →
      ((L.colourFamily k C M (Function.update (fun _ => 𝟙_ C) p X)).at l).bdryEndIn u (d u).1
          (boundaryChoicePair X p (d u)).1 = 1 ∧
        ((L.colourFamily k C M (Function.update (fun _ => 𝟙_ C) p X)).at l).bdryEndOut u (d u).1
          (boundaryChoicePair X p (d u)).2 = 1 := by
    intro u hu
    have ha : Function.update (fun _ => 𝟙_ C) p X (L.sidePlaquette u) = 𝟙_ C :=
      (colour_boundaryEdgePos X p u).symm.trans (by rw [hu]; rfl)
    have h := homScalar_boundaryPulledPair_away hu (colour_boundaryEdgePos X p u) ha (d u).2
    simp only [colourFamily]
    rw [dif_pos ha, dif_pos ha]
    exact h
  unfold insertionTerm
  congr 1
  · funext v
    unfold loopSite bulkFactor
    split_ifs with hv
    · unfold loopSiteMap
      rw [bulkLoopMap_eq (L.split v) (isBulkCorner_edgePos p v)
        (congrArg (Function.update (fun _ => 𝟙_ C) p X) (L.leftPlaquette_leg_one v).symm)
        (congrArg (Function.update (fun _ => 𝟙_ C) p X) (L.rightPlaquette_leg_one v))
        (congrArg (Function.update (fun _ => 𝟙_ C) p X) (L.rightPlaquette_leg_two v))
        (colour_edgePos X p _).1 (colour_edgePos X p _).2 (colour_edgePos X p _).1
        (colour_edgePos X p _).2 (colour_edgePos X p _).1 (colour_edgePos X p _).2]
      rfl
    · rw [hwt _ (L.edgePos_leg_eq_away hv 0) _ rfl, hwt _ (L.edgePos_leg_eq_away hv 1) _ rfl,
        hwt _ (L.edgePos_leg_eq_away hv 2) _ rfl]
      simp
  · funext w
    unfold loopBoundarySite bdryFactor
    split_ifs with hw
    · rw [boundaryLoopMap_eq (L.boundarySplit w) (isBoundaryCorner_edgePos p w)
        (by cases h : L.boundarySplit w <;> simp [L.leftPlaquette_boundaryLeg w, h])
        (by cases h : L.boundarySplit w <;> simp [L.rightPlaquette_boundaryLeg w, h])
        (colour_edgePos X p _).1 (colour_edgePos X p _).2 (colour_boundaryEdgePos X p _)
        (colour_boundaryEdgePos X p _)]
      rfl
    · rw [hwt _ (L.edgePos_boundaryLeg_eq_away hw) _ rfl,
        (hwB _ (L.boundaryEdgePos_symm_eq_away hw)).1, (hwB _ (L.boundaryEdgePos_eq_away hw)).2]
      simp

variable [Fintype E] [Fintype W]

/-- **A loop in a plaquette is the operator of the colouring with one loop.** -/
theorem plaquetteLoop_eq_colourOperator [iE : DecidableEq E] [iW : DecidableEq W] :
    L.plaquetteLoop k C M p X =
      L.colourOperator k C M (Function.update (fun _ => 𝟙_ C) p X) (L.OnPlaquette p)
        (L.BoundaryOnPlaquette p) := by
  obtain rfl : iE = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain rfl : iW = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := fun l : Labels C M (W := W) (E := E) =>
    (sumTerm_eq_resolved (L.OnPlaquette p) (L.BoundaryOnPlaquette p)
      ((L.colourFamily k C M (Function.update (fun _ => 𝟙_ C) p X)).at l)
      (fun e => edgeResolutionFamily (k := k) X p e (l.1 e))
      (fun w => boundaryEdgeResolutionFamily (k := k) X p w (l.2 w))
      (fun e => (pulledAt (colour_edgePos X p e).1 (colour_edgePos X p e).2 (l.1 e).out).hom)
      (fun e => (pulledAt (colour_edgePos X p e).1 (colour_edgePos X p e).2 (l.1 e).out).inv)
      (fun w => (boundaryPulledAt (colour_boundaryEdgePos X p w) (l.2 w).out).hom)
      (fun w => (boundaryPulledAt (colour_boundaryEdgePos X p w) (l.2 w).out).inv)).trans
      (congrArg₂ (resolved (L.OnPlaquette p) (L.BoundaryOnPlaquette p)
        ((L.colourFamily k C M (Function.update (fun _ => 𝟙_ C) p X)).at l))
        (funext fun e => Iso.inv_hom_id _) (funext fun w => Iso.inv_hom_id _))
  let φ : (∀ e, EdgeChoice k p X e) ≃ Σ l₁ : E → SimpleClass C,
      ∀ e, Σ y', Fin (edgeResolution k X (l₁ e) y' (L.edgePos p e)).length :=
    { toFun := fun c => ⟨fun e => (c e).1.1, fun e => ⟨(c e).1.2, (c e).2⟩⟩
      invFun := fun x e => ⟨(x.1 e, (x.2 e).1), (x.2 e).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let ψ : (∀ w, BoundaryEdgeChoice k M p X w) ≃ Σ l₂ : W → SimpleClass M,
      ∀ w, Σ y', Fin (boundaryEdgeResolution k X (l₂ w) y' (L.boundaryEdgePos p w)).length :=
    { toFun := fun c => ⟨fun w => (c w).1.1, fun w => ⟨(c w).1.2, (c w).2⟩⟩
      invFun := fun x w => ⟨(x.1 w, (x.2 w).1), (x.2 w).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [colourOperator, plaquetteLoop_eq_sum]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun l _ => h l)
  rw [← φ.symm.sum_comp, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  simp only [sumTerm]
  rw [Finset.sum_comm, ← ψ.symm.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun l₂ _ => ?_
  rw [Finset.sum_comm, ← (Equiv.piCongrRight fun e => edgeIndex X p e (l₁ e)).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (Equiv.piCongrRight fun w => boundaryEdgeIndex X p w (l₂ w)).symm.sum_comp]
  exact Finset.sum_congr rfl fun j _ =>
    siteMap_loopSite_eq_insertionTerm X p (l₁, l₂) _ _

end Loop

end SurfaceLattice

end StringNet
