import Canon.Other.Proofs.Lemmas.HigherCategory.Diagram.Cofree
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointPairMap

/-!
# Invariance of adjoints

In an injectively fibrant multi-simplicial space a 1-morphism in the component of the image of one
with both adjoints has both adjoints, and a levelwise weak equivalence into such a space carries
adjoints over.

The contractible diagram of two points joined by inverse 1-morphisms makes the ends of a morphism
distinct, so that its image can be moved along a path by lifting against the restriction of
mapping spaces along a monomorphism.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)

universe u

namespace Canon

section Diagrams

variable {J : Type} [SmallCategory J]

/-- A levelwise weak equivalence out of an injectively fibrant diagram has a levelwise weak
equivalence back, a left inverse up to homotopy at each index. -/
theorem exists_levelwise_inverse {X Y : J ⥤ SSet.{u}} {f : X ⟶ Y}
    (hf : IsLevelwiseWeakEquivalence f) (hX : IsInjectivelyFibrant X) :
    ∃ g : Y ⟶ X, IsLevelwiseWeakEquivalence g ∧
      ∀ j, IsHomotopic (f.app j ≫ g.app j) (𝟙 (X.obj j)) := by
  obtain ⟨c, hc⟩ :=
    (mapSpace.isWeakEquivalence_precomp_of_levelwise hf hX).bijective_mapπ₀.2
      (SSet.π₀.mk (mapSpace.ofHom (𝟙 X)))
  obtain ⟨x, rfl⟩ := c.mk_surjective
  obtain ⟨g, rfl⟩ := mapSpace.ofHom_surjective x
  rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at hc
  have h := mapSpace.isHomotopic_app_of_π₀_eq hX hc
  refine ⟨g, fun j ↦ (IsWeakEquivalence.comp_iff_right (hf j)).1 ?_, h⟩
  have := hX.kanComplex_obj j
  exact (IsWeakEquivalence.id (X.obj j)).congr_isHomotopic (h j).symm

/-- Products of injectively fibrant diagrams are injectively fibrant. -/
theorem isInjectivelyFibrant_tensor {X Y : J ⥤ SSet.{0}} (hX : IsInjectivelyFibrant X)
    (hY : IsInjectivelyFibrant Y) : IsInjectivelyFibrant (X ⊗ Y) := fun A B i hi hw u ↦ by
  obtain ⟨v, hv⟩ := hX i hi hw (u ≫ fst _ _)
  obtain ⟨w, hw'⟩ := hY i hi hw (u ≫ snd _ _)
  exact ⟨CartesianMonoidalCategory.lift v w, CartesianMonoidalCategory.hom_ext _ _
    (by simpa using hv) (by simpa using hw')⟩

/-- The projection from a product with a cofree diagram is a levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_fst_cofree (X : J ⥤ SSet.{0}) (T : Type) [Nonempty T] (j₀ : J) :
    IsLevelwiseWeakEquivalence (fst X (cofreeDiagram.obj T j₀)) := fun j ↦ by
  let B : SSet.{0} := nerve (Codiscrete ((j ⟶ j₀) → T))
  let r : X.obj j ⊗ B ⟶ B := codiscreteSpace.lift fun _ _ ↦ Classical.arbitrary T
  let s : X.obj j ⟶ X.obj j ⊗ B :=
    CartesianMonoidalCategory.lift (𝟙 _) (codiscreteSpace.lift fun _ _ ↦ Classical.arbitrary T)
  have hr : fst (X.obj j) B ≫ s ≫ snd _ _ = r := codiscreteSpace.hom_ext (funext fun p ↦ by
    rw [show s ≫ snd _ _ = codiscreteSpace.lift fun _ _ ↦ Classical.arbitrary T from
      CartesianMonoidalCategory.lift_snd _ _, codiscreteSpace.vertices_comp,
      codiscreteSpace.vertices_lift, codiscreteSpace.vertices_lift])
  let H := codiscreteSpace.homotopy r (snd (X.obj j) B)
  refine IsWeakEquivalence.of_isHomotopic (f := fst (X.obj j) B) (g := s) ?_
    (.of_eq (CartesianMonoidalCategory.lift_fst _ _))
  refine .of_homotopy (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) H.h)
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp [s]
  · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, H.h₀, Category.assoc, hr]
  · simp
  · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, H.h₁, Category.id_comp]

namespace mapSpace

/-- The maps out of an index, one copy for each element of a type, as a diagram of sets. -/
abbrev pointsSet (T : Type) (j : J) : J ⥤ Type where
  obj k := (j ⟶ k) × T
  map {k k'} a := ↾fun p : (j ⟶ k) × T ↦ ((p.1 ≫ a, p.2) : (j ⟶ k') × T)
  map_id _ := by
    ext p
    exacts [Category.comp_id p.1, rfl]
  map_comp a a' := by
    ext p
    exacts [(Category.assoc p.1 a a').symm, rfl]

/-- The maps out of an index, one copy for each element of a type. -/
abbrev points (T : Type) (j : J) : J ⥤ SSet.{0} :=
  pointsSet T j ⋙ Functor.const SimplexCategoryᵒᵖ

variable {T : Type} {j : J} {W Z : J ⥤ SSet.{0}}

/-- The map out of copies of an index given by vertices at that index. -/
def pointsMap (σ : T → (W.obj j) _⦋0⦌) : points T j ⟶ W where
  app k :=
    { app := fun l ↦ ↾fun (p : (j ⟶ k) × T) ↦ (W.map p.1).app l
        ((W.obj j).map (SimplexCategory.const l.unop ⦋0⦌ 0).op (σ p.2))
      naturality := fun l l' b ↦ by
        ext (p : (j ⟶ k) × T)
        refine Eq.trans ?_ (NatTrans.naturality_apply (W.map p.1) b _)
        refine congrArg ((W.map p.1).app l') (Eq.trans ?_ ((W.obj j).map_comp_apply _ b _))
        exact congrArg (fun q ↦ (W.obj j).map q (σ p.2)) (Subsingleton.elim _ _) }
  naturality k k' a := by
    refine SSet.hom_ext fun l ↦ ?_
    ext (p : (j ⟶ k) × T)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (W.map_comp p.1 a) l) _

/-- The value of such a map at the identity is the given vertex. -/
theorem pointsMap_apply (σ : T → (W.obj j) _⦋0⦌) (t : T) :
    ((pointsMap σ).app j).app (op ⦋0⦌) (show ((points T j).obj j) _⦋0⦌ from (𝟙 j, t)) = σ t := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (W.map_id j) _) _).trans ?_
  change (W.obj j).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (σ t) = σ t
  rw [SimplexCategory.const_eq_id]
  simp

/-- Composites of these maps are given by the images of the vertices. -/
theorem pointsMap_comp (σ : T → (W.obj j) _⦋0⦌) (u : W ⟶ Z) :
    pointsMap σ ≫ u = pointsMap fun t ↦ (u.app j).app _ (σ t) := by
  refine NatTrans.ext (funext fun k ↦ SSet.hom_ext fun l ↦ ?_)
  ext (p : (j ⟶ k) × T)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality p.1) l) _).trans ?_
  exact congrArg ((Z.map p.1).app l) (NatTrans.naturality_apply (u.app j) _ _)

/-- Vertices in one component give maps in one component of the mapping space. -/
theorem π₀_mk_pointsMap {P : SSet.{0}} (π : T → (P ⟶ Z.obj j)) {a b : P _⦋0⦌}
    (h : SSet.π₀.mk a = SSet.π₀.mk b) :
    SSet.π₀.mk (ofHom (pointsMap fun t ↦ (π t).app _ a)) =
      SSet.π₀.mk (ofHom (pointsMap fun t ↦ (π t).app _ b)) := by
  let φ : points T j ⋙ tensorRight P ⟶ Z :=
    { app := fun k ↦
        { app := fun l ↦ ↾fun (p : ((j ⟶ k) × T) × P.obj l) ↦
            (Z.map p.1.1).app l ((π p.1.2).app l p.2)
          naturality := fun l l' b ↦ by
            ext (p : ((j ⟶ k) × T) × P.obj l)
            exact (congrArg ((Z.map p.1.1).app l')
              (NatTrans.naturality_apply (π p.1.2) b p.2)).trans
              (NatTrans.naturality_apply (Z.map p.1.1) b _) }
      naturality := fun k k' a ↦ by
        refine SSet.hom_ext fun l ↦ ?_
        ext (p : ((j ⟶ k) × T) × P.obj l)
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_comp p.1.1 a) l) _ }
  have hv : ∀ c : P _⦋0⦌,
      (homEquiv.symm φ).app _ c = ofHom (pointsMap fun t ↦ (π t).app _ c) := fun c ↦ by
    refine NatTrans.ext (funext fun k ↦ SSet.hom_ext fun l ↦ ?_)
    ext (x : ((j ⟶ k) × T) × (Δ[0] : SSet.{0}).obj l)
    obtain ⟨p, s⟩ := x
    refine congrArg ((Z.map p.1).app l) (Eq.trans ?_ (NatTrans.naturality_apply (π p.2) _ c))
    exact congrArg (fun q ↦ (π p.2).app l (P.map (Quiver.Hom.op q) c)) (Subsingleton.elim _ _)
  have := congrArg (SSet.mapπ₀ (homEquiv.symm φ)) h
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hv, hv] at this

/-- A map into an injectively fibrant diagram can be moved in its component so as to restrict
along a monomorphism to a map in the component of its restriction. -/
theorem exists_extension_of_π₀_eq {R : J ⥤ SSet.{0}} (hZ : IsInjectivelyFibrant Z) (q : R ⟶ W)
    [Mono q] (w : W ⟶ Z) (r : R ⟶ Z)
    (h : SSet.π₀.mk (ofHom (q ≫ w)) = SSet.π₀.mk (ofHom r)) :
    ∃ w', q ≫ w' = r ∧ SSet.π₀.mk (ofHom w) = SSet.π₀.mk (ofHom w') := by
  have := kanComplex (X := R) hZ
  have := kanComplex (X := W) hZ
  have := fibration_precomp q hZ
  obtain ⟨y, hy, hy'⟩ := exists_lift_of_isHomotopic (precomp q Z)
    (SSet.yonedaEquiv.symm (ofHom w)) (b := SSet.yonedaEquiv.symm (ofHom r))
    (isHomotopic_iff_π₀.2 (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, precomp_ofHom]
      exact h))
  obtain ⟨w', hw'⟩ := ofHom_surjective (SSet.yonedaEquiv y)
  refine ⟨w', ofHom_injective ?_, ?_⟩
  · rw [← precomp_ofHom, hw', ← SSet.yonedaEquiv_comp, hy, Equiv.apply_symm_apply]
  · rw [hw', ← isHomotopic_iff_π₀.1 hy', Equiv.apply_symm_apply]

end mapSpace

end Diagrams

namespace MultiSimplicialSpace

variable {n : ℕ}

section TwoPoints

/-- Two points joined by inverse 1-morphisms, as a contractible diagram. -/
abbrev twoPoints (n : ℕ) : MultiSimplicialSpace.{0} (n + 2) :=
  cofreeDiagram.obj Bool (op (MultiSimplex.zero (n + 2)))

namespace twoPoints

/-- One of the two points. -/
def point (c : Bool) : (twoPoints n).Object :=
  Codiscrete.equivFun.symm fun _ _ ↦ c

/-- A sequence of points as a simplex in the first direction. -/
def sequence {a : ℕ} (c : Fin (a + 1) → Bool) : (twoPoints n).Simplices a :=
  Codiscrete.equivFun.symm fun _ b ↦ c ((b.unop 0).toOrderHom 0)

/-- Faces of sequences leave out an entry. -/
theorem face_sequence {a : ℕ} (i : Fin (a + 2)) (c : Fin (a + 2) → Bool) :
    face i (sequence (n := n) c) = sequence (c ∘ i.succAbove) :=
  Codiscrete.equivFun.injective (funext fun _ ↦ funext fun _ ↦ rfl)

/-- Degeneracies of sequences repeat an entry. -/
theorem degeneracy_sequence {a : ℕ} (i : Fin (a + 1)) (c : Fin (a + 1) → Bool) :
    degeneracy i (sequence (n := n) c) = sequence (c ∘ i.predAbove) :=
  Codiscrete.equivFun.injective (funext fun _ ↦ funext fun _ ↦ rfl)

/-- Degeneracies of points are constant sequences. -/
theorem degenerate_point (c : Bool) (a : ℕ) :
    degenerate (point (n := n) c)
        ((MultiSimplex.cons (n + 1)).obj (⦋a⦌, MultiSimplex.zero (n + 1))) =
      sequence fun _ ↦ c :=
  Codiscrete.equivFun.injective (funext fun _ ↦ funext fun _ ↦ rfl)

/-- The 1-morphism between two points. -/
def edge (c d : Bool) : (Hom (point (n := n) c) (point d)).Object :=
  Hom.mkObject (sequence ![c, d])
    ((face_sequence 1 _).trans (Eq.trans (congrArg sequence (by revert c d; decide))
      (degenerate_point c 0).symm))
    ((face_sequence 0 _).trans (Eq.trans (congrArg sequence (by revert c d; decide))
      (degenerate_point d 0).symm))

/-- The 1-morphisms between the two points are adjoint to each other. -/
theorem isAdjointPair_edge (c d : Bool) :
    IsAdjointPair (edge (n := n) c d) (edge d c) := by
  have hf : ∀ c d : Bool, (edge (n := n) c d).1 = sequence ![c, d] := fun _ _ ↦ rfl
  have hid : ∀ c : Bool, (identity (point (n := n) c)).1 = sequence fun _ ↦ c :=
    fun c ↦ degenerate_point c 1
  refine isAdjointPair_of_inverse _ _ (sequence ![c, d, c]) (sequence ![d, c, d])
    (sequence ![c, d, c, d]) (sequence ![d, c, d, c]) ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_, ?_⟩ ?_ ?_ ⟨?_, ?_, ?_, ?_⟩ ?_
  all_goals
    simp only [hf, hid, face_sequence, degeneracy_sequence]
    refine congrArg sequence ?_
    revert c d
    decide

end twoPoints

end TwoPoints

variable {X Z : MultiSimplicialSpace.{0} (n + 2)}

/-- A 1-morphism in the component of the image of another is, exactly, an image of its pair with
the 1-morphism between two points: a property of all these images holds of it. -/
theorem induction_of_π₀_eq (hZ : IsInjectivelyFibrant Z) (F : X ⟶ Z) {x₀ y₀ : X.Object}
    (f₀ : (Hom x₀ y₀).Object) {x y : Z.Object} (f : (Hom x y).Object)
    (he : SSet.π₀.mk (Object.map (sliceMap F _) f₀.1) = SSet.π₀.mk f.1)
    {motive : ∀ x y : Z.Object, (Hom x y).Object → Prop}
    (h : ∀ L : X ⊗ twoPoints n ⟶ Z, motive _ _
      (Object.map (mapHom L _ _) (pairMorphism f₀ (twoPoints.edge false true)))) :
    motive x y f := by
  let v : (MultiSimplex (n + 2))ᵒᵖ :=
    op ((MultiSimplex.cons (n + 1)).obj (⦋1⦌, MultiSimplex.zero (n + 1)))
  let q : mapSpace.points Unit v ⟶ X ⊗ twoPoints n :=
    mapSpace.pointsMap fun _ ↦ (pairMorphism f₀ (twoPoints.edge false true)).1
  have hq : ∀ w l, Function.Injective ((q.app w).app l) := by
    intro w l (a : (v ⟶ w) × Unit) (b : (v ⟶ w) × Unit) e
    obtain ⟨φ, ⟨⟩⟩ := a
    obtain ⟨ψ, ⟨⟩⟩ := b
    refine Prod.ext (Quiver.Hom.unop_inj (funext fun i ↦ ?_)) rfl
    cases i using Fin.cases with
    | zero =>
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun p ↦ ?_))
      have hp : ![false, true] ((φ.unop 0).toOrderHom p) =
          ![false, true] ((ψ.unop 0).toOrderHom p) :=
        congrFun (congrFun (congrArg Codiscrete.equivFun (congrArg Prod.snd e)) 0)
          (Quiver.Hom.op fun i ↦ SimplexCategory.const ⦋0⦌ (w.unop i)
            (if h : i = 0 then h ▸ p else 0))
      exact (show Function.Injective (![false, true] : Fin 2 → Bool) by decide) hp
    | succ i =>
      exact Subsingleton.elim (α := w.unop i.succ ⟶ ⦋0⦌) _ _
  have : Mono q := by
    have : ∀ w, Mono (q.app w) := fun w ↦
      have : ∀ l, Mono ((q.app w).app l) := fun l ↦ (mono_iff_injective _).2 (hq w l)
      NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  obtain ⟨L, hL, -⟩ := mapSpace.exists_extension_of_π₀_eq hZ q (fst _ _ ≫ F)
    (mapSpace.pointsMap fun _ ↦ f.1) (by
      exact (congrArg (fun u ↦ SSet.π₀.mk (mapSpace.ofHom u)) (mapSpace.pointsMap_comp _ _)).trans
        (mapSpace.π₀_mk_pointsMap (fun _ : Unit ↦ 𝟙 _) he))
  have hLf : Object.map (sliceMap L _) (pairMorphism f₀ (twoPoints.edge false true)).1 = f.1 := by
    replace hL := (mapSpace.pointsMap_comp _ L).symm.trans hL
    exact (mapSpace.pointsMap_apply _ ()).symm.trans
      ((congrArg (fun u ↦ (u.app v).app (op ⦋0⦌)
        (show ((mapSpace.points Unit v).obj v) _⦋0⦌ from (𝟙 v, ()))) hL).trans
        (mapSpace.pointsMap_apply _ ()))
  have hend : ∀ (i : Fin 2) (p : (X ⊗ twoPoints n).Object) (z : Z.Object),
      face i (pairMorphism f₀ (twoPoints.edge false true)).1 = objectSimplex p _ →
      face i f.1 = objectSimplex z _ → z = p.map L := fun i p z hp hz ↦ by
    refine degenerate_injective _ (hz.symm.trans ?_)
    exact (congrArg (face i) hLf.symm).trans ((face_map L i _).trans
      ((congrArg _ hp).trans (map_degenerate L p _)))
  obtain rfl := hend 1 _ _ (Hom.source_eq _) (Hom.source_eq f)
  obtain rfl := hend 0 _ _ (Hom.target_eq _) (Hom.target_eq f)
  obtain rfl : f = Object.map (mapHom L _ _) (pairMorphism f₀ (twoPoints.edge false true)) :=
    Subtype.ext hLf.symm
  exact h L

/-- A 1-morphism in the component of the image of one with both adjoints has both adjoints. -/
theorem exists_adjoints_of_π₀_eq (hZ : IsInjectivelyFibrant Z) (F : X ⟶ Z) {x₀ y₀ : X.Object}
    (f₀ : (Hom x₀ y₀).Object) {x y : Z.Object} (f : (Hom x y).Object)
    (he : SSet.π₀.mk (Object.map (sliceMap F _) f₀.1) = SSet.π₀.mk f.1)
    (h : (∃ g, IsAdjointPair f₀ g) ∧ ∃ g, IsAdjointPair g f₀) :
    (∃ g, IsAdjointPair f g) ∧ ∃ g, IsAdjointPair g f := by
  obtain ⟨⟨g, hg⟩, ⟨g', hg'⟩⟩ := h
  exact induction_of_π₀_eq (motive := fun _ _ f ↦ (∃ g, IsAdjointPair f g) ∧ ∃ g, IsAdjointPair g f)
    hZ F f₀ f he fun L ↦ ⟨⟨_, (hg.pair (twoPoints.isAdjointPair_edge false true)).map L⟩,
      ⟨_, (hg'.pair (twoPoints.isAdjointPair_edge true false)).map L⟩⟩

/-- A vertex of `X_{0, …, 0}` pushed to the first slice is that of an object. -/
theorem objectSimplex_surjective {m : ℕ} {Y : MultiSimplicialSpace.{0} (m + 1)}
    (σ : Y.Simplices 0) : ∃ z : Y.Object, objectSimplex z (MultiSimplex.zero m) = σ := by
  let g : MultiSimplex.zero (m + 1) ⟶ (MultiSimplex.cons m).obj (⦋0⦌, MultiSimplex.zero m) :=
    fun i ↦ SimplexCategory.const _ _ 0
  have hg : MultiSimplex.toZero _ ≫ g = 𝟙 _ := funext fun i ↦ by
    cases i using Fin.cases <;> exact Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _
  refine ⟨(Y.map g.op).app _ σ, ?_⟩
  change (Y.map g.op ≫ Y.map (MultiSimplex.toZero _).op).app _ σ = σ
  rw [← Functor.map_comp, ← op_comp]
  exact (congrArg (fun u ↦ (Y.map (Quiver.Hom.op u)).app _ σ) hg).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_id _) _) σ)

/-- A levelwise weak equivalence into an injectively fibrant space carries adjoints for
1-morphisms over. -/
theorem HasAdjointsForOneMorphisms.of_levelwise (h : X.HasAdjointsForOneMorphisms) {F : X ⟶ Z}
    (hF : IsLevelwiseWeakEquivalence F) (hZ : IsInjectivelyFibrant Z) :
    Z.HasAdjointsForOneMorphisms := fun x y f ↦ by
  obtain ⟨σ, hσ⟩ := exists_π₀_mk_map (F := sliceMap F (op ⦋1⦌)) (fun k ↦ hF _) f.1
  obtain ⟨x₀, hx₀⟩ := objectSimplex_surjective (face 1 σ)
  obtain ⟨y₀, hy₀⟩ := objectSimplex_surjective (face 0 σ)
  exact exists_adjoints_of_π₀_eq hZ F (Hom.mkObject σ hx₀.symm hy₀.symm) f hσ (h _ _ _)

/-- A levelwise weak equivalence of injectively fibrant spaces carries adjoints over. -/
theorem HasAdjoints.of_levelwise : ∀ {n : ℕ} {X Z : MultiSimplicialSpace.{0} n}, X.HasAdjoints →
    ∀ {F : X ⟶ Z}, IsLevelwiseWeakEquivalence F → IsInjectivelyFibrant X →
      IsInjectivelyFibrant Z → Z.HasAdjoints
  | 0, _, _, _, _, _, _, _ => trivial
  | 1, _, _, _, _, _, _, _ => trivial
  | m + 2, X, Z, h, F, hF, hX, hZ => by
    refine ⟨h.1.of_levelwise hF hZ, fun x y ↦ ?_⟩
    obtain ⟨x₀, hx⟩ := exists_π₀_mk_map hF x
    obtain ⟨y₀, hy⟩ := exists_π₀_mk_map hF y
    let j : (MultiSimplex (m + 2))ᵒᵖ := op (MultiSimplex.zero (m + 2))
    let ends : Bool → (X ⊗ twoPoints m).Object :=
      fun b ↦ pairObject (cond b y₀ x₀) (twoPoints.point b)
    let q : mapSpace.points Bool j ⟶ X ⊗ twoPoints m := mapSpace.pointsMap ends
    have hq : ∀ w l, Function.Injective ((q.app w).app l) := by
      intro w l (a : (j ⟶ w) × Bool) (a' : (j ⟶ w) × Bool) e
      obtain ⟨φ, b⟩ := a
      obtain ⟨ψ, b'⟩ := a'
      have hb : b = b' :=
        congrFun (congrFun (congrArg Codiscrete.equivFun (congrArg Prod.snd e)) 0)
          (Quiver.Hom.op fun i ↦ SimplexCategory.const ⦋0⦌ (w.unop i) 0)
      exact Prod.ext (Quiver.Hom.unop_inj
        (funext fun i ↦ Subsingleton.elim (α := w.unop i ⟶ ⦋0⦌) _ _)) hb
    have : Mono q := by
      have : ∀ w, Mono (q.app w) := fun w ↦
        have : ∀ l, Mono ((q.app w).app l) := fun l ↦ (mono_iff_injective _).2 (hq w l)
        NatTrans.mono_of_mono_app _
      exact NatTrans.mono_of_mono_app _
    obtain ⟨L, hL, hLc⟩ := mapSpace.exists_extension_of_π₀_eq hZ q (fst _ _ ≫ F)
      (mapSpace.pointsMap fun b ↦ cond b y x) (by
        have hr : (fun b : Bool ↦ cond b y x) = fun b ↦
            (cond b (snd _ _) (fst (Z.obj j) (Z.obj j))).app _ (x, y) :=
          funext fun b ↦ by cases b <;> rfl
        refine Eq.trans ?_
          (congrArg (fun σ ↦ SSet.π₀.mk (mapSpace.ofHom (mapSpace.pointsMap σ))) hr.symm)
        refine Eq.trans ((congrArg (fun u ↦ SSet.π₀.mk (mapSpace.ofHom u))
          (mapSpace.pointsMap_comp _ _)).trans
            (congrArg (fun σ ↦ SSet.π₀.mk (mapSpace.ofHom (mapSpace.pointsMap σ))) ?_))
          (mapSpace.π₀_mk_pointsMap (fun b : Bool ↦ cond b (snd _ _) (fst _ _))
            (a := ((x₀.map F, y₀.map F) : (Z.obj j ⊗ Z.obj j : SSet.{0}) _⦋0⦌))
            (π₀_mk_pair hx hy))
        funext b
        cases b <;> rfl)
    have hLe : ∀ b, (ends b).map L = cond b y x := fun b ↦ by
      replace hL := (mapSpace.pointsMap_comp _ L).symm.trans hL
      exact (mapSpace.pointsMap_apply (fun b ↦ (L.app j).app _ (ends b)) b).symm.trans
        ((congrArg (fun u ↦ (u.app j).app (op ⦋0⦌)
          (show ((mapSpace.points Bool j).obj j) _⦋0⦌ from (𝟙 j, b))) hL).trans
          (mapSpace.pointsMap_apply _ b))
    obtain rfl : (ends false).map L = x := hLe false
    obtain rfl : (ends true).map L = y := hLe true
    have hfst := isLevelwiseWeakEquivalence_fst_cofree X Bool j
    have hLw : IsLevelwiseWeakEquivalence L := fun k ↦
      have := hZ.kanComplex_obj k
      ((hfst k).comp (hF k)).congr_isHomotopic (mapSpace.isHomotopic_app_of_π₀_eq hZ hLc k)
    have hW := isInjectivelyFibrant_tensor hX
      (cofreeDiagram.isInjectivelyFibrant Bool j)
    have hends : ∀ {U : MultiSimplicialSpace.{0} (m + 2)}, IsInjectivelyFibrant U →
        HasFibrantEnds U := fun hU k ↦ fibration_source_target hU k.unop
    obtain ⟨g, hg, -⟩ := exists_levelwise_inverse
      (isLevelwiseWeakEquivalence_mapHom hfst hW.kanComplex_obj hX.kanComplex_obj (hends hW)
        (hends hX) (ends false) (ends true))
      (isInjectivelyFibrant_hom (x := ends false) (y := ends true) hW)
    exact HasAdjoints.of_levelwise (F := g ≫ mapHom L (ends false) (ends true)) (h.2 x₀ y₀)
      (fun k ↦ (hg k).comp (isLevelwiseWeakEquivalence_mapHom hLw hW.kanComplex_obj
        hZ.kanComplex_obj (hends hW) (hends hZ) _ _ k))
      (isInjectivelyFibrant_hom (x := x₀) (y := y₀) hX)
      (isInjectivelyFibrant_hom (x := (ends false).map L) (y := (ends true).map L) hZ)

end MultiSimplicialSpace

end Canon
