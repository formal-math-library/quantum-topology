import Canon.SatakeTheory.DisjointLocus

/-!
# The disjoint locus is closed under parts and changes of the algebra

A map of chains takes the points of a part that come from a colour to points of the whole that come
from it.  So the disjoint locus is closed under maps of chains.  If the map changes neither the
output nor, up to an isomorphism, the algebra, the converse holds too: whether a chain lies over the
disjoint locus is decided by its output.

## Main definitions and results

* `SatakeTheory.AreColoursDisjoint.map`, `SatakeTheory.AreColoursDisjoint.of_map`: the condition along a
  map of chains.
* `SatakeTheory.IsOverDisjointLocus c ρ`: the condition on a chain over an operation under `P`.
* `SatakeTheory.IsOverDisjointLocus.of_edge`, `SatakeTheory.IsOverDisjointLocus.of_edge_tgt`: the
  condition along an edge of any space of chains and operations.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {P : HeckeActionOperad.{u + 1}}

/-- The points of a part that come from a colour are restrictions of such points of the whole. -/
theorem pointsFrom_subset_image (a : Fin P.points.index.card) {c c' : HeckeChain χ hχ} (f : c ⟶ c')
    (g : P ⟶ ((HeckeChain.toBase χ hχ).obj c').1.tgt) :
    pointsFrom a c' g ⊆ (testHom ((HeckeChain.toBase χ hχ).map f).2 ≫ ·) ''
      pointsFrom a c (g ≫ ((HeckeChain.toBase χ hχ).map f).1.post) := by
  rcases c with A | B | s <;> rcases c' with A' | B' | s'
  · rintro _ ⟨l, i, h, rfl⟩
    let φ : GlobalChain.Hom A.chain A'.chain := RootedGlobalChain.Hom.chain f
    refine ⟨_, ⟨fun i => ModuleOperation.labelMap φ.operation (l i), i, ?_, rfl⟩,
      (φ.points_eq _).symm⟩
    exact (compAct_of_none g φ.operation.post (Hom.index_of_act g a (by rw [h]; rfl))).trans
      (congrArg (Option.map fun l i => φ.operation.post.label (l i)) h)
  · rintro _ ⟨h, i, rfl⟩
    let φ : CrossChain A.chain B'.colourChain := RootedCrossChain.chain f
    refine ⟨_, ⟨fun i => φ.operation.labelMap ((Hom.points g).label a _ h i), i, ?_, rfl⟩,
      (φ.points_eq _).symm⟩
    exact (compAct_of_index g φ.operation.post h).trans
      (congrArg (Option.map fun l i => l ((Hom.points g).label a _ h i)) φ.operation.act_post)
  · exact Set.empty_subset _
  · exact nomatch f
  · change (Sum.inl B : PartChain k H X) ⟶ Sum.inl B' at f
    cases f using CategoryTheory.Sum.homInduction with
    | inl _ _ f =>
    rintro _ ⟨h, i, rfl⟩
    let φ : B.colourChain ⟶ B'.colourChain := RootedColourChain.Hom.colourChain f
    have hr : (RootedColourChain.Hom.operation f).post.points.index B'.operation.root =
        some B.operation.root := ((ColourOperation.toFactorisation).map φ.operation).map_root
    refine ⟨_, ⟨FactorisationOperad.comp_eq_some h hr, i, rfl⟩, ?_⟩
    refine Eq.trans ?_ (ChainPoint.Hom.points_eq φ.chain _).symm
    refine congrArg (fun j => testHom φ.chain.map ≫ B.point.chain.points j)
      (Eq.trans ?_ (ColourChain.label_map φ _))
    exact congrArg B.colourChain.label (FactorisationOperad.compLabel_eq (Hom.points g) _ h hr i)
  · exact nomatch f
  · exact nomatch f
  · exact nomatch f
  · exact Set.empty_subset _

/-- **The disjoint locus is closed under parts and changes of the algebra.** -/
theorem AreColoursDisjoint.map {c c' : HeckeChain χ hχ} (f : c ⟶ c')
    {g : P ⟶ ((HeckeChain.toBase χ hχ).obj c').1.tgt}
    (h : AreColoursDisjoint c (g ≫ ((HeckeChain.toBase χ hχ).map f).1.post)) :
    AreColoursDisjoint c' g := by
  intro a b hab x hx y hy
  obtain ⟨x, hx', rfl⟩ := pointsFrom_subset_image a f g hx
  obtain ⟨y, hy', rfl⟩ := pointsFrom_subset_image b f g hy
  exact (h a b hab x hx' y hy').restrict (testHom ((HeckeChain.toBase χ hχ).map f).2).left

/-- No colour acts in an isomorphism. -/
theorem act_eq_none_of_isIso {Y Z : HeckeActionOperad.{u}} {f : Y ⟶ Z} (hf : IsIso f)
    (a : Fin Y.points.index.card) : f.act a = none := by
  by_contra hn
  have := (isSome_compAct f (inv f) a).2 (Or.inl (Option.ne_none_iff_isSome.1 hn))
  rw [show compAct f (inv f) a = none from
    congrArg (fun t : Y ⟶ Y => t.act a) (IsIso.hom_inv_id f)] at this
  exact Bool.false_ne_true this

/-- An isomorphism is injective on positions. -/
theorem positionsMap_injective_of_isIso {Y Z : HeckeActionOperad.{u}} {f : Y ⟶ Z} (hf : IsIso f)
    {p q : Fin Y.positions} {r : Fin Z.positions} (hp : positionsMap f p = some r)
    (hq : positionsMap f q = some r) : p = q := by
  have h : ∀ {x}, positionsMap f x = some r → positionsMap (inv f) r = some x := fun {x} hx => by
    have := positionsMap_comp f (inv f) x
    rw [IsIso.hom_inv_id, positionsMap_id, hx] at this
    exact this.symm
  exact Option.some_injective _ ((h hp).symm.trans (h hq))

/-- If a part has the output of the whole, the points of the whole that come from a colour restrict
to such points of the part. -/
theorem image_pointsFrom_subset (a : Fin P.points.index.card) {c c' : HeckeChain χ hχ} (f : c ⟶ c')
    (hf : IsIso ((HeckeChain.toBase χ hχ).map f).1.post)
    (g : P ⟶ ((HeckeChain.toBase χ hχ).obj c').1.tgt) :
    (testHom ((HeckeChain.toBase χ hχ).map f).2 ≫ ·) ''
      pointsFrom a c (g ≫ ((HeckeChain.toBase χ hχ).map f).1.post) ⊆ pointsFrom a c' g := by
  rcases c with A | B | s <;> rcases c' with A' | B' | s'
  · rintro _ ⟨_, ⟨l, i, h, rfl⟩, rfl⟩
    let φ : GlobalChain.Hom A.chain A'.chain := RootedGlobalChain.Hom.chain f
    rcases hb : g.points.index a with _ | b
    · obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1
        ((compAct_of_none g φ.operation.post hb).symm.trans h)
      exact ⟨l, i, hl, φ.points_eq _⟩
    · have := (compAct_of_index g φ.operation.post hb).symm.trans h
      rw [show φ.operation.post.act b = none from act_eq_none_of_isIso hf b] at this
      exact nomatch this
  · let φ : CrossChain A.chain B'.colourChain := RootedCrossChain.chain f
    have := φ.operation.isSome_act
    rw [show φ.operation.post.act B'.operation.root = none from act_eq_none_of_isIso hf _] at this
    exact absurd this Bool.false_ne_true
  · have := positionsMap_injective_of_isIso hf ((HeckeChain.toBase χ hχ).map f).1.map_root
      (ModuleOperation.positionsMap_modulePosition ((HeckeChain.toBase χ hχ).map f).1.post)
    exact absurd (Fin.natAdd_injective _ _ this) (Fin.castSucc_lt_last _).ne
  · exact nomatch f
  · change (Sum.inl B : PartChain k H X) ⟶ Sum.inl B' at f
    cases f using CategoryTheory.Sum.homInduction with
    | inl _ _ f =>
    rintro _ ⟨_, ⟨h, i, rfl⟩, rfl⟩
    let φ : B.colourChain ⟶ B'.colourChain := RootedColourChain.Hom.colourChain f
    have hr : (RootedColourChain.Hom.operation f).post.points.index B'.operation.root =
        some B.operation.root := ((ColourOperation.toFactorisation).map φ.operation).map_root
    obtain ⟨b, hb, hb'⟩ := FactorisationOperad.exists_of_comp_eq_some h
    obtain rfl : b = B'.operation.root := Fin.castAdd_injective _ _
      (positionsMap_injective_of_isIso hf ((positionsMap_eq_castAdd _ _ _).2 ⟨b, rfl, hb'⟩)
        ((positionsMap_eq_castAdd _ _ _).2 ⟨_, rfl, hr⟩))
    refine ⟨hb, i, Eq.trans (ChainPoint.Hom.points_eq φ.chain _) ?_⟩
    refine congrArg (fun j => testHom φ.chain.map ≫ B.point.chain.points j)
      (Eq.trans (ColourChain.label_map φ _).symm ?_)
    exact congrArg B.colourChain.label
      (FactorisationOperad.compLabel_eq (Hom.points g) _ hb hr i).symm
  · exact nomatch f
  · exact nomatch f
  · exact nomatch f
  · rintro _ ⟨_, h, -⟩
    exact h.elim

/-- Whether a point lies over the disjoint locus is decided by its output. -/
theorem AreColoursDisjoint.of_map {c c' : HeckeChain χ hχ} (f : c ⟶ c')
    (hf : IsIso ((HeckeChain.toBase χ hχ).map f).1.post)
    (hR : IsIso ((HeckeChain.toBase χ hχ).map f).2)
    {g : P ⟶ ((HeckeChain.toBase χ hχ).obj c').1.tgt} (h : AreColoursDisjoint c' g) :
    AreColoursDisjoint c (g ≫ ((HeckeChain.toBase χ hχ).map f).1.post) := by
  intro a b hab x hx y hy
  have e : ∀ z : testScheme ((HeckeChain.toBase χ hχ).obj c).2 ⟶ X,
      (testHom (inv ((HeckeChain.toBase χ hχ).map f).2)).left ≫
        (testHom ((HeckeChain.toBase χ hχ).map f).2 ≫ z).left = z.left := fun z => by
    rw [← Over.comp_left, ← Category.assoc, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id,
      PuncturedDiscData.testHom_id, Category.id_comp]
  have := (h a b hab _ (image_pointsFrom_subset a f hf g ⟨x, hx, rfl⟩) _
    (image_pointsFrom_subset b f hf g ⟨y, hy, rfl⟩)).restrict
      (testHom (inv ((HeckeChain.toBase χ hχ).map f).2)).left
  simpa only [e] using this

/-- The colours of a map of operations under `P` and of a map of chains above it are the same. -/
theorem colours_comp_post {A B : HeckeOperation.{u}} {A' B' : UnderOperation P}
    (p : A = (operationImage _ _).obj A') (q : B = (operationImage _ _).obj B') (M : A ⟶ B)
    (N : A' ⟶ B') (h : M = eqToHom p ≫ (operationImage _ _).map N ≫ eqToHom q.symm) :
    (B'.tgt.hom ≫ eqToHom (congrArg Operation.tgt q.symm)) ≫ M.post =
      A'.tgt.hom ≫ eqToHom (congrArg Operation.tgt p.symm) := by
  subst p q
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
  subst h
  change (B'.tgt.hom ≫ 𝟙 _) ≫ N.post.right = A'.tgt.hom ≫ 𝟙 _
  rw [Category.comp_id, Category.comp_id]
  exact Under.w N.post

/-- A map of operations does not change the output if one under `P` below it does not. -/
theorem isIso_post {A B : HeckeOperation.{u}} {A' B' : UnderOperation P}
    (p : A = (operationImage _ _).obj A') (q : B = (operationImage _ _).obj B') (M : A ⟶ B)
    (N : A' ⟶ B') (h : M = eqToHom p ≫ (operationImage _ _).map N ≫ eqToHom q.symm)
    (hN : IsIso N.post) : IsIso M.post := by
  subst p q
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
  subst h
  exact inferInstanceAs (IsIso ((Under.forget P).map N.post))

/-- The chain `c` lies over the operation `ρ` under `P` and over the disjoint locus. -/
def IsOverDisjointLocus (c : HeckeChain χ hχ) (ρ : UnderOperation P) : Prop :=
  ∃ h : ((HeckeChain.toBase χ hχ).obj c).1 = (operationImage _ _).obj ρ,
    AreColoursDisjoint c (ρ.tgt.hom ≫ eqToHom (congrArg Operation.tgt h.symm))

namespace IsOverDisjointLocus

variable {Y : SSet.{u + 1}} {c : Y ⟶ nerve (HeckeChain χ hχ)} {q : Y ⟶ nerve (UnderOperation P)}
  {v w : Y _⦋0⦌} (e : SSet.Edge v w)
  (he : (c.app _ e.edge : ComposableArrows (HeckeChain χ hχ) 1) ⋙ HeckeChain.toBase χ hχ ⋙
      CategoryTheory.Prod.fst _ _ =
    (q.app _ e.edge : ComposableArrows (UnderOperation P) 1) ⋙ operationImage _ _)

/-- The condition at the ends of an edge, on its map of chains. -/
theorem ends :
    (IsOverDisjointLocus (c.app _ v : ComposableArrows (HeckeChain χ hχ) 0).left
        (q.app _ v : ComposableArrows (UnderOperation P) 0).left ↔
      IsOverDisjointLocus (c.app _ e.edge : ComposableArrows (HeckeChain χ hχ) 1).left
        (q.app _ e.edge : ComposableArrows (UnderOperation P) 1).left) ∧
    (IsOverDisjointLocus (c.app _ w : ComposableArrows (HeckeChain χ hχ) 0).left
        (q.app _ w : ComposableArrows (UnderOperation P) 0).left ↔
      IsOverDisjointLocus (c.app _ e.edge : ComposableArrows (HeckeChain χ hχ) 1).right
        (q.app _ e.edge : ComposableArrows (UnderOperation P) 1).right) :=
  ⟨iff_of_eq (congrArg₂ IsOverDisjointLocus
      (congrArg (fun t : ComposableArrows (HeckeChain χ hχ) 0 => t.left) (e.map c).src_eq.symm)
      (congrArg (fun t : ComposableArrows (UnderOperation P) 0 => t.left) (e.map q).src_eq.symm)),
    iff_of_eq (congrArg₂ IsOverDisjointLocus
      (congrArg (fun t : ComposableArrows (HeckeChain χ hχ) 0 => t.left) (e.map c).tgt_eq.symm)
      (congrArg (fun t : ComposableArrows (UnderOperation P) 0 => t.left) (e.map q).tgt_eq.symm))⟩

include he in
/-- **The disjoint locus is closed under targets of edges.** -/
theorem of_edge (h : IsOverDisjointLocus (c.app _ v : ComposableArrows (HeckeChain χ hχ) 0).left
      (q.app _ v : ComposableArrows (UnderOperation P) 0).left) :
    IsOverDisjointLocus (c.app _ w : ComposableArrows (HeckeChain χ hχ) 0).left
      (q.app _ w : ComposableArrows (UnderOperation P) 0).left := by
  obtain ⟨h₀, h⟩ := (ends e).1.1 h
  have h₁ := Functor.congr_obj he 1
  exact (ends e).2.2 ⟨h₁, AreColoursDisjoint.map _ ((congrArg (AreColoursDisjoint _)
    (colours_comp_post h₀ h₁ _ _
      (Functor.congr_hom he (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)))).mpr h)⟩

include he in
/-- Along an edge that changes neither the output nor the algebra a point lies over the disjoint
locus if its part does. -/
theorem of_edge_tgt
    (hpost : IsIso (q.app _ e.edge : ComposableArrows (UnderOperation P) 1).hom.post)
    (hR : IsIso ((HeckeChain.toBase χ hχ).map
      (c.app _ e.edge : ComposableArrows (HeckeChain χ hχ) 1).hom).2)
    (h : IsOverDisjointLocus (c.app _ w : ComposableArrows (HeckeChain χ hχ) 0).left
      (q.app _ w : ComposableArrows (UnderOperation P) 0).left) :
    IsOverDisjointLocus (c.app _ v : ComposableArrows (HeckeChain χ hχ) 0).left
      (q.app _ v : ComposableArrows (UnderOperation P) 0).left := by
  obtain ⟨h₁, h⟩ := (ends e).2.1 h
  have h₀ := Functor.congr_obj he 0
  have hM := Functor.congr_hom he (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)
  exact (ends e).1.2 ⟨h₀, (congrArg (AreColoursDisjoint _) (colours_comp_post h₀ h₁ _ _ hM)).mp
    (AreColoursDisjoint.of_map _ (isIso_post h₀ h₁ _ _ hM hpost) hR h)⟩

end IsOverDisjointLocus

end SatakeTheory
