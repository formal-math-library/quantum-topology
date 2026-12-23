import Canon.Other.Proofs.HigherCategory.SegalSpace.IteratedCells
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointPair
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomFibrant
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Power
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.StrictSegal

/-!
# Invariance of spaces of morphisms

When source and target are Kan fibrations, the strict spaces of morphisms are homotopy fibres, so
a levelwise weak equivalence of multi-simplicial spaces induces one on spaces of morphisms. Maps
of multi-simplicial spaces commute with identities, faces and cells.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra Limits
open SSet.modelCategoryQuillen

universe u

namespace Canon.MultiSimplicialSpace

variable {n : ℕ} {X Y : MultiSimplicialSpace.{u} (n + 1)}

/-- Source and target of a multi-simplicial space are a Kan fibration at every multi-index. -/
abbrev HasFibrantEnds (X : MultiSimplicialSpace.{u} (n + 1)) : Prop :=
  ∀ k, Fibration (lift (X.sourceMap.app k) (X.targetMap.app k))

/-- The ends of a morphism as a point. -/
private def endsPoint (x y : X.Object) (k : (MultiSimplex n)ᵒᵖ) :
    ((X.slice.obj (op ⦋0⦌)).obj k ⊗ (X.slice.obj (op ⦋0⦌)).obj k) _⦋0⦌ :=
  (objectSimplex x k.unop, objectSimplex y k.unop)

private lemma mem_ofSimplex_vertex_iff {S : SSet.{u}} (a : S _⦋0⦌) {l : SimplexCategoryᵒᵖ}
    (σ : S.obj l) :
    σ ∈ (SSet.Subcomplex.ofSimplex a).obj l ↔
      σ = S.map (SimplexCategory.const l.unop ⦋0⦌ 0).op a := by
  rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
  constructor
  · rintro ⟨f, rfl⟩
    exact congrArg (fun g : l.unop ⟶ ⦋0⦌ ↦ S.map g.op a) (Subsingleton.elim _ _)
  · exact fun h ↦ ⟨SimplexCategory.const _ _ 0, h.symm⟩

/-- The space of morphisms is the fibre of source and target. -/
private lemma isPullback_hom (x y : X.Object) (k : (MultiSimplex n)ᵒᵖ) :
    IsPullback ((homι x y).app k) (SSet.stdSimplex.isTerminalObj₀.from ((Hom x y).obj k))
      (lift (X.sourceMap.app k) (X.targetMap.app k)) (SSet.const (endsPoint x y k)) := by
  refine IsPullback.of_forall_isPullback_app fun l ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext σ
    exact Prod.ext ((mem_ofSimplex_vertex_iff _ _).1 σ.2.1) ((mem_ofSimplex_vertex_iff _ _).1 σ.2.2)
  · exact fun σ τ h ↦ Subtype.ext h.1
  · intro σ t h
    exact ⟨⟨σ, (mem_ofSimplex_vertex_iff _ _).2 (congrArg Prod.fst h),
      (mem_ofSimplex_vertex_iff _ _).2 (congrArg Prod.snd h)⟩, rfl,
      SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩

/-- A space of morphisms is a Kan complex where source and target are a Kan fibration. -/
theorem kanComplex_hom_of_fibration (x y : X.Object) (k : (MultiSimplex n)ᵒᵖ)
    [Fibration (lift (X.sourceMap.app k) (X.targetMap.app k))] :
    SSet.KanComplex ((Hom x y).obj k) := by
  have := kanComplex_point
  have : Fibration (SSet.stdSimplex.isTerminalObj₀.from ((Hom x y).obj k)) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (MorphismProperty.of_isPullback
      (isPullback_hom x y k) ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))
  exact isFibrant_of_fibration (SSet.stdSimplex.isTerminalObj₀.from ((Hom x y).obj k))

/-- Spaces of morphisms are Kan complexes when source and target are Kan fibrations. -/
theorem kanComplex_hom (hX : HasFibrantEnds X) (x y : X.Object) (k : (MultiSimplex n)ᵒᵖ) :
    SSet.KanComplex ((Hom x y).obj k) :=
  have := hX k
  kanComplex_hom_of_fibration x y k

/-- A map which is a weak equivalence at the first indices zero and one induces one on spaces of
morphisms, when source and target are Kan fibrations on both sides. -/
theorem isWeakEquivalence_mapHom_app {F : X ⟶ Y} (hXK : ∀ k, SSet.KanComplex (X.obj k))
    (hYK : ∀ k, SSet.KanComplex (Y.obj k)) (hX : HasFibrantEnds X) (hY : HasFibrantEnds Y)
    (x y : X.Object) {k : (MultiSimplex n)ᵒᵖ}
    (h₀ : IsWeakEquivalence ((sliceMap F (op ⦋0⦌)).app k))
    (h₁ : IsWeakEquivalence ((sliceMap F (op ⦋1⦌)).app k)) :
    IsWeakEquivalence ((mapHom F x y).app k) := by
  have := hX k
  have := hY k
  have := kanComplex_point
  have : SSet.KanComplex ((X.slice.obj (op ⦋0⦌)).obj k) := hXK _
  have : SSet.KanComplex ((Y.slice.obj (op ⦋0⦌)).obj k) := hYK _
  have : SSet.KanComplex ((X.slice.obj (op ⦋0⦌)).obj k ⊗ (X.slice.obj (op ⦋0⦌)).obj k) :=
    kanComplex_tensor
  have : SSet.KanComplex ((Y.slice.obj (op ⦋0⦌)).obj k ⊗ (Y.slice.obj (op ⦋0⦌)).obj k) :=
    kanComplex_tensor
  have w₁ : lift (X.sourceMap.app k) (X.targetMap.app k) ≫
      ((sliceMap F (op ⦋0⦌)).app k ⊗ₘ (sliceMap F (op ⦋0⦌)).app k) =
      (sliceMap F (op ⦋1⦌)).app k ≫ lift (Y.sourceMap.app k) (Y.targetMap.app k) := by
    rw [lift_map, comp_lift]
    congr 1 <;> exact F.naturality _
  have w₂ : SSet.const (endsPoint x y k) ≫
      ((sliceMap F (op ⦋0⦌)).app k ⊗ₘ (sliceMap F (op ⦋0⦌)).app k) =
      𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (endsPoint (x.map F) (y.map F) k) := by
    rw [Category.id_comp, SSet.const_comp]
    exact congrArg SSet.const (Prod.ext (map_degenerate F x _) (map_degenerate F y _))
  have h := IsWeakEquivalence.pullback_map w₁ w₂ h₁ (IsWeakEquivalence.id _)
    (h₀.tensorHom h₀)
  have e : (mapHom F x y).app k ≫ (isPullback_hom (x.map F) (y.map F) k).isoPullback.hom =
      (isPullback_hom x y k).isoPullback.hom ≫ pullback.map _ _ _ _ _ _ _ w₁ w₂ := by
    apply pullback.hom_ext <;> simp only [pullback.map, Category.assoc,
      IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd,
      IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc,
      pullback.lift_fst, pullback.lift_snd]
    · rfl
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso
    (isPullback_hom (x.map F) (y.map F) k).isoPullback.hom)).1 ?_
  rw [e]
  exact (IsWeakEquivalence.of_isIso _).comp h

/-- A levelwise weak equivalence induces one on spaces of morphisms when source and target are Kan
fibrations on both sides. -/
theorem isLevelwiseWeakEquivalence_mapHom {F : X ⟶ Y} (hF : IsLevelwiseWeakEquivalence F)
    (hXK : ∀ k, SSet.KanComplex (X.obj k)) (hYK : ∀ k, SSet.KanComplex (Y.obj k))
    (hX : HasFibrantEnds X) (hY : HasFibrantEnds Y) (x y : X.Object) :
    IsLevelwiseWeakEquivalence (mapHom F x y) := fun _ ↦
  isWeakEquivalence_mapHom_app hXK hYK hX hY x y (hF _) (hF _)

/-- Over ends which are contractible Kan complexes the inclusion of a space of morphisms is a weak
equivalence. -/
theorem isWeakEquivalence_homι_of_contractible_ends (hXK : ∀ k, SSet.KanComplex (X.obj k))
    (x y : X.Object)
    (k : (MultiSimplex n)ᵒᵖ) [Fibration (lift (X.sourceMap.app k) (X.targetMap.app k))]
    (h : IsWeakEquivalence
      (SSet.stdSimplex.isTerminalObj₀.from ((X.slice.obj (op ⦋0⦌)).obj k))) :
    IsWeakEquivalence ((homι x y).app k) := by
  let B := (X.slice.obj (op ⦋0⦌)).obj k
  have : SSet.KanComplex B := hXK _
  have : SSet.KanComplex (B ⊗ B) := kanComplex_tensor
  have := kanComplex_point
  have hB : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (B ⊗ B)) := by
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from (B ⊗ B))
      ((SSet.stdSimplex.isTerminalObj₀.from B ⊗ₘ SSet.stdSimplex.isTerminalObj₀.from B) ≫ fst _ _)]
    have : IsIso (fst (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) := ⟨lift (𝟙 _) (𝟙 _),
      CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _),
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact (h.tensorHom h).comp (IsWeakEquivalence.of_isIso _)
  refine IsWeakEquivalence.of_isPullback ((IsWeakEquivalence.comp_iff_left hB).1 ?_)
    (isPullback_hom x y k)
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.const (endsPoint x y k) ≫ _) (𝟙 Δ[0])]
  exact IsWeakEquivalence.id _

/-- A map of indices inducing weak equivalences at the first indices zero and one induces one on
spaces of morphisms, when source and target are Kan fibrations. -/
theorem isWeakEquivalence_hom_map (hXK : ∀ k, SSet.KanComplex (X.obj k)) (hX : HasFibrantEnds X)
    (x y : X.Object) {k k' : (MultiSimplex n)ᵒᵖ} (g : k ⟶ k')
    (h₀ : IsWeakEquivalence ((X.slice.obj (op ⦋0⦌)).map g))
    (h₁ : IsWeakEquivalence ((X.slice.obj (op ⦋1⦌)).map g)) :
    IsWeakEquivalence ((Hom x y).map g) := by
  have := hX k
  have := hX k'
  have := kanComplex_point
  have : SSet.KanComplex ((X.slice.obj (op ⦋0⦌)).obj k) := hXK _
  have : SSet.KanComplex ((X.slice.obj (op ⦋0⦌)).obj k') := hXK _
  have : SSet.KanComplex ((X.slice.obj (op ⦋0⦌)).obj k ⊗ (X.slice.obj (op ⦋0⦌)).obj k) :=
    kanComplex_tensor
  have : SSet.KanComplex ((X.slice.obj (op ⦋0⦌)).obj k' ⊗ (X.slice.obj (op ⦋0⦌)).obj k') :=
    kanComplex_tensor
  have w₁ : lift (X.sourceMap.app k) (X.targetMap.app k) ≫
      ((X.slice.obj (op ⦋0⦌)).map g ⊗ₘ (X.slice.obj (op ⦋0⦌)).map g) =
      (X.slice.obj (op ⦋1⦌)).map g ≫ lift (X.sourceMap.app k') (X.targetMap.app k') := by
    rw [lift_map, comp_lift, X.sourceMap.naturality, X.targetMap.naturality]
  have w₂ : SSet.const (endsPoint x y k) ≫
      ((X.slice.obj (op ⦋0⦌)).map g ⊗ₘ (X.slice.obj (op ⦋0⦌)).map g) =
      𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (endsPoint x y k') := by
    rw [Category.id_comp, SSet.const_comp]
    exact congrArg SSet.const
      (Prod.ext (objectSimplex_map x g.unop) (objectSimplex_map y g.unop))
  have h := IsWeakEquivalence.pullback_map w₁ w₂ h₁ (IsWeakEquivalence.id _) (h₀.tensorHom h₀)
  have e : (Hom x y).map g ≫ (isPullback_hom x y k').isoPullback.hom =
      (isPullback_hom x y k).isoPullback.hom ≫ pullback.map _ _ _ _ _ _ _ w₁ w₂ := by
    apply pullback.hom_ext <;> simp only [pullback.map, Category.assoc,
      IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd,
      IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc,
      pullback.lift_fst, pullback.lift_snd]
    · rfl
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso
    (isPullback_hom x y k').isoPullback.hom)).1 ?_
  rw [e]
  exact (IsWeakEquivalence.of_isIso _).comp h

/-- A map sends identities to identities. -/
theorem map_identity (F : X ⟶ Y) (x : X.Object) :
    Object.map (mapHom F x x) (identity x) = identity (x.map F) :=
  Subtype.ext (map_degenerate F x _)

/-- A map commutes with the faces in the first direction. -/
theorem faceMap_comp_sliceMap (F : X ⟶ Y) {a : ℕ} (i : Fin (a + 2)) :
    faceMap X i ≫ sliceMap F _ = sliceMap F _ ≫ faceMap Y i :=
  NatTrans.ext (funext fun _ ↦ F.naturality _)

/-- A map preserves composites of morphisms. -/
theorem IsComposite.map {x y z : X.Object} {f : (Hom x y).Object} {g : (Hom y z).Object}
    {h : (Hom x z).Object} {σ : X.Simplices 2} (H : IsComposite f g h σ) (F : X ⟶ Y) :
    IsComposite (Object.map (mapHom F x y) f) (Object.map (mapHom F y z) g)
      (Object.map (mapHom F x z) h) (Object.map (sliceMap F _) σ) :=
  ⟨(face_map F 2 σ).trans (congrArg _ H.1), (face_map F 0 σ).trans (congrArg _ H.2.1),
    (face_map F 1 σ).trans (congrArg _ H.2.2)⟩

/-- The images of objects in one path component lie in one path component. -/
theorem π₀_mk_map {m : ℕ} {S T : MultiSimplicialSpace.{u} m} (F : S ⟶ T) {x y : S.Object}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    SSet.π₀.mk (x.map F) = SSet.π₀.mk (y.map F) :=
  (SSet.mapπ₀_mk (F.app _) x).symm.trans
    ((congrArg (SSet.mapπ₀ (F.app _)) h).trans (SSet.mapπ₀_mk (F.app _) y))

/-- A levelwise weak equivalence is bijective on path components of objects. -/
theorem π₀_mk_map_iff {m : ℕ} {S T : MultiSimplicialSpace.{u} m} {F : S ⟶ T}
    (hF : IsLevelwiseWeakEquivalence F) {x y : S.Object} :
    SSet.π₀.mk (x.map F) = SSet.π₀.mk (y.map F) ↔ SSet.π₀.mk x = SSet.π₀.mk y :=
  ⟨fun h ↦ (hF _).bijective_mapπ₀.1 ((SSet.mapπ₀_mk (F.app _) x).trans
    (h.trans (SSet.mapπ₀_mk (F.app _) y).symm)), π₀_mk_map F⟩

/-- Every object of the target of a levelwise weak equivalence is in the component of an
image. -/
theorem exists_π₀_mk_map {m : ℕ} {S T : MultiSimplicialSpace.{u} m} {F : S ⟶ T}
    (hF : IsLevelwiseWeakEquivalence F) (z : T.Object) :
    ∃ x : S.Object, SSet.π₀.mk (x.map F) = SSet.π₀.mk z := by
  obtain ⟨c, hc⟩ := (hF _).bijective_mapπ₀.2 (SSet.π₀.mk z)
  obtain ⟨x, rfl⟩ := c.mk_surjective
  exact ⟨x, (SSet.mapπ₀_mk (F.app _) x).symm.trans hc⟩

end Canon.MultiSimplicialSpace
