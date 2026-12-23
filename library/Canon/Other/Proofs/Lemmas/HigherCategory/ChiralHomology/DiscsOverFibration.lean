import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsOverFibre
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.LittleDiscsKan
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SliceQuasicategory

/-!
# The discs over a framed manifold form a right fibration over little discs

The cone category of little discs with a framed manifold adjoined is enriched in Kan complexes, so
its coherent nerve is a quasicategory, in which the active little discs are the full part on the
families of discs. The discs over the manifold are the part of the slice over it lying over this
part, so they form a right fibration over active little discs.

## Main definitions

* `Canon.DiscCone.ofLittleDiscs`

## Main results

* `Canon.LittleDiscs.quasicategory_activePart`
* `Canon.isRightFibration_discsOverForget`
* `Canon.quasicategory_discsOver`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace Canon

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E}

namespace DiscCone

/-- The maps between families of discs are the active families of rectilinear embeddings. -/
noncomputable def discsIso (X Y : SegalGamma) :
    homSpace M (some X) (some Y) ≅
      (LittleDiscs.mapPart n X Y fun φ ↦ ∀ i, φ.toFun i ≠ none : SSet.{0}) where
  hom :=
    { app := fun _ ↦ ↾fun f ↦ match f with | .discs f hf => ⟨f, hf⟩
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun f ↦ by cases f; rfl }
  inv :=
    { app := fun _ ↦ ↾fun f ↦ .discs f.1 f.2
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun f ↦ by cases f; rfl
  inv_hom_id := rfl

variable (M) in
/-- The mapping spaces of the cone category are Kan complexes. -/
instance kanComplex_homSpace (X Y : Option SegalGamma) : SSet.KanComplex (homSpace M X Y) := by
  cases X with
  | none =>
    refine SSet.KanComplex.iff.2 fun l i f _ ↦ ?_
    obtain ⟨j₀, hj₀⟩ := exists_ne i
    cases Y with
    | none =>
      refine ⟨SSet.yonedaEquiv.symm .apex, fun j hj ↦ SSet.yonedaEquiv.injective ?_⟩
      have : Subsingleton (DiscConeHom M none none l) := ⟨fun a b ↦ by cases a; cases b; rfl⟩
      exact @Subsingleton.elim (DiscConeHom M none none l) this _ _
    | some Y => exact nomatch (SSet.yonedaEquiv (f j₀ hj₀) : DiscConeHom M none (some Y) l)
  | some X =>
    cases Y with
    | none => exact isFibrant_of_fibration (embeddingIso (M := M) X).hom
    | some Y => exact isFibrant_of_fibration (discsIso (M := M) X Y).hom

variable (M) in
instance quasicategory_nerve : SSet.Quasicategory (nerve M) := by
  have : ∀ X Y : ForgetEnrichment SSet.{0} (DiscCone M), SSet.KanComplex (X ⟶[SSet.{0}] Y) :=
    fun X Y ↦ kanComplex_homSpace M (ForgetEnrichment.to _ X).obj (ForgetEnrichment.to _ Y).obj
  exact SimplicialNerve.quasicategory

variable (M) in
/-- A simplex of active little discs as one of the cone category. -/
noncomputable def coneSimplexOf {m : SimplexCategoryᵒᵖ}
    (τ : (LittleDiscs.activePart n : SSet.{0}).obj m) : (nerve M).obj m where
  obj x := ForgetEnrichment.of SSet.{0}
    (DiscCone.of (some (ForgetEnrichment.to SSet.{0} (τ.1.obj x)).index) : DiscCone M)
  map x y :=
    { app := fun L ↦ ↾fun p ↦ .discs ((τ.1.map x y).app L p) (τ.2 x y L p)
      naturality := fun L L' u ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
        have h := NatTrans.naturality_apply (τ.1.map x y) u p
        show DiscConeHom.discs _ _ = DiscConeHom.discs _ _
        congr 1 }
  map_id x := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun u ↦ by
    show DiscConeHom.discs _ _ = DiscConeHom.discs _ _
    congr 1
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (τ.1.map_id x) L) u
  map_comp x y z := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    show DiscConeHom.discs _ _ = DiscConeHom.discs _ _
    congr 1
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (τ.1.map_comp x y z) L) p

theorem isSome_coneSimplexOf {m : SimplexCategoryᵒᵖ}
    (τ : (LittleDiscs.activePart n : SSet.{0}).obj m) (i : Fin (m.unop.len + 1)) :
    (vertexObj (m := m.unop.len) (coneSimplexOf M τ) i).isSome :=
  rfl

theorem toLittleDiscs_coneSimplexOf {m : SimplexCategoryᵒᵖ}
    (τ : (LittleDiscs.activePart n : SSet.{0}).obj m) :
    toLittleDiscs (coneSimplexOf M τ) (isSome_coneSimplexOf τ) = τ.1 :=
  rfl

variable (M) in
/-- Active little discs inside the cone category. -/
noncomputable def ofLittleDiscs : (LittleDiscs.activePart n : SSet.{0}) ⟶ nerve M where
  app _ := ↾coneSimplexOf M
  naturality _ _ _ := rfl

theorem coneSimplexOf_toLittleDiscs {m : SimplexCategoryᵒᵖ} (σ : (nerve M).obj m)
    (h : ∀ i, (vertexObj (m := m.unop.len) σ i).isSome) :
    coneSimplexOf M ⟨toLittleDiscs σ h, fun _ _ _ _ ↦ discsPart_active _ _ _ _ _ _⟩ = σ :=
  toLittleDiscs_injective (h := fun _ ↦ rfl) (h' := h) rfl

/-- Forgetting the manifold from discs over it leaves the simplex without its last vertex. -/
theorem coneSimplexOf_forget {m : SimplexCategoryᵒᵖ} (σ : (discsOver M).obj m) :
    coneSimplexOf M ((discsOverForget M).app m σ) =
      (nerve M).map (lastFace m.unop).op σ.1 :=
  coneSimplexOf_toLittleDiscs _ (isSome_vertexObj_lastFace σ.2)

variable (M) in
/-- The discs over `M` inside the slice over it. -/
noncomputable def toOverVertex : discsOver M ⟶ SSet.overVertex (vertex M none) where
  app _ := ↾fun σ ↦ ⟨σ.1, coherentNerve.vertex_ext (congrArg
    (fun o ↦ ForgetEnrichment.of SSet.{0} (DiscCone.of (M := M) o)) σ.2.1)⟩
  naturality _ _ _ := rfl

instance : Mono (toOverVertex M) := by
  have : ∀ m, Mono ((toOverVertex M).app m) := fun m ↦ (mono_iff_injective _).2
    fun σ τ h ↦ Subtype.ext (congrArg Subtype.val h :)
  exact NatTrans.mono_of_mono_app _

theorem toOverVertex_forget :
    toOverVertex M ≫ SSet.overVertex.forget (vertex M none) =
      discsOverForget M ≫ ofLittleDiscs M :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ (coneSimplexOf_forget σ).symm

/-- The part of the cone category on the families of discs. -/
noncomputable def discsVertices (M : FramedSubmanifold n E) : (nerve M).Subcomplex :=
  (nerve M).fullSubcomplex_o fun v ↦ (vertexObj (m := 0) v 0).isSome

variable (M) in
/-- Active little discs are the families of discs in the cone category. -/
noncomputable def activeIso :
    (LittleDiscs.activePart n : SSet.{0}) ≅ (discsVertices M : SSet.{0}) where
  hom :=
    { app := fun _ ↦ ↾fun τ ↦ ⟨coneSimplexOf M τ, fun _ ↦ rfl⟩
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ ↾fun σ ↦ ⟨toLittleDiscs σ.1 σ.2, fun _ _ _ _ ↦ discsPart_active _ _ _ _ _ _⟩
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
    Subtype.ext (coneSimplexOf_toLittleDiscs σ.1 σ.2)

end DiscCone

open DiscCone

variable (n) in
/-- Active little discs form a quasicategory. -/
instance LittleDiscs.quasicategory_activePart :
    SSet.Quasicategory (LittleDiscs.activePart n : SSet.{0}) := by
  let M : FramedSubmanifold n (EuclideanSpace ℝ (Fin n)) :=
    { carrier := ∅
      isSubmanifold := fun x hx ↦ hx.1.elim
      vec := fun p ↦ p.2.elim
      continuous_vec := continuous_of_const fun p _ ↦ p.2.elim
      linearIndependent := fun p ↦ p.2.elim
      span_eq := fun p ↦ p.2.elim }
  have : SSet.Quasicategory (discsVertices M : SSet.{0}) := SSet.quasicategory_fullSubcomplex _
  refine ⟨fun k i σ₀ h₀ h₁ ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling h₀ h₁ (σ₀ ≫ (activeIso M).hom)
  exact ⟨σ ≫ (activeIso M).inv, by rw [← reassoc_of% hσ, Iso.hom_inv_id, Category.comp_id]⟩

/-- The discs over a framed manifold form a right fibration over active little discs. -/
theorem isRightFibration_discsOverForget (M : FramedSubmanifold n E) :
    SSet.IsRightFibration_o (discsOverForget M) := by
  intro l i hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  have := SSet.isRightFibration_overVertex_forget (vertex M none) l i hi
  have sq' : CommSq (f ≫ toOverVertex M) Λ[l + 1, i].ι
      (SSet.overVertex.forget (vertex M none)) (g ≫ ofLittleDiscs M) :=
    ⟨by rw [Category.assoc, toOverVertex_forget, sq.w_assoc]⟩
  have h : ∀ m (z : (Δ[l + 1] : SSet.{0}).obj m), IsOverApex (sq'.lift.app m z).1 ∧
      (nerve M).map (lastFace m.unop).op (sq'.lift.app m z).1 = coneSimplexOf M (g.app m z) := by
    intro m z
    have e : (nerve M).map (lastFace m.unop).op (sq'.lift.app m z).1 =
        coneSimplexOf M (g.app m z) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app sq'.fac_right m) z
    refine ⟨⟨congrArg DiscCone.obj (congrArg (fun v : (nerve M) _⦋0⦌ ↦
      ForgetEnrichment.to SSet.{0} (v.obj ⟨⟨0⟩⟩)) (sq'.lift.app m z).2), fun a ↦ ?_⟩, e⟩
    exact (congrArg (fun τ : (nerve M).obj m ↦ (vertexObj (m := m.unop.len) τ a).isSome) e).trans
      (isSome_coneSimplexOf (g.app m z) a)
  let L : (Δ[l + 1] : SSet.{0}) ⟶ discsOver M :=
    { app := fun m ↦ ↾fun z ↦ ⟨(sq'.lift.app m z).1, (h m z).1⟩
      naturality := fun m m' u ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        refine Subtype.ext ?_
        exact (congrArg Subtype.val (NatTrans.naturality_apply sq'.lift u z) :) }
  have hL : L ≫ toOverVertex M = sq'.lift := rfl
  refine CommSq.HasLift.mk' ⟨L, (cancel_mono (toOverVertex M)).1 ?_, ?_⟩
  · rw [Category.assoc, hL, sq'.fac_left]
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
    exact (toLittleDiscs_congr (h m z).2 (isSome_vertexObj_lastFace (h m z).1)
      (isSome_coneSimplexOf _)).trans
      (toLittleDiscs_coneSimplexOf _)

instance quasicategory_discsOver (M : FramedSubmanifold n E) : SSet.Quasicategory (discsOver M) :=
  have := (isRightFibration_discsOverForget M).innerFibration
  SSet.quasicategory_of_innerFibration (discsOverForget M)

end Canon
