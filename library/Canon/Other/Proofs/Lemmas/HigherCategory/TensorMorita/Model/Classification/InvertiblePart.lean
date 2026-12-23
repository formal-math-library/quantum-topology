import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Power
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.InvertibleVertices

/-!
# The invertible part of a simplicial space

The components of the levels all whose edges are invertible form a simplicial space, discretely
fibrant with the ambient one. For a discretely fibrant Segal space its vertices are the core of
the quasicategory of vertices.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon.SimplicialSpace

variable (Z : SimplicialSpace.{u})

private theorem π₀_mk_map_mem {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b)
    (x : (componentsSubcomplex (Z.obj a) (Z.invertibleSimplices a.unop) : SSet) _⦋0⦌) :
    SSet.π₀.mk (((componentsSubcomplex (Z.obj a) (Z.invertibleSimplices a.unop)).ι ≫
      Z.map f).app (op ⦋0⦌) x) ∈ Z.invertibleSimplices b.unop := by
  have := Z.mapπ₀_mem_invertibleSimplices f.unop
    (π₀_mk_mem_of_componentsSubcomplex (Z.invertibleSimplices a.unop) x)
  rw [SSet.mapπ₀_mk] at this
  exact this

/-- The components of the levels all whose edges are invertible, as a simplicial space. -/
def invertiblePart : SimplicialSpace.{u} where
  obj a := (componentsSubcomplex (Z.obj a) (Z.invertibleSimplices a.unop) : SSet)
  map {a b} f := componentsLift _
    ((componentsSubcomplex (Z.obj a) (Z.invertibleSimplices a.unop)).ι ≫ Z.map f)
    (Z.π₀_mk_map_mem f)
  map_id a := by
    rw [← cancel_mono (componentsSubcomplex (Z.obj a) (Z.invertibleSimplices a.unop)).ι]
    simp
  map_comp {a b c} f g := by
    rw [← cancel_mono (componentsSubcomplex (Z.obj c) (Z.invertibleSimplices c.unop)).ι,
      Category.assoc, componentsLift_ι, componentsLift_ι, ← Category.assoc, componentsLift_ι,
      Category.assoc, Z.map_comp]

/-- The inclusion of the invertible part. -/
def invertiblePartι : Z.invertiblePart ⟶ Z where
  app a := (componentsSubcomplex (Z.obj a) (Z.invertibleSimplices a.unop)).ι
  naturality _ b f := componentsLift_ι (Z.invertibleSimplices b.unop) _ (Z.π₀_mk_map_mem f)

instance : Mono Z.invertiblePartι :=
  have : ∀ a, Mono (Z.invertiblePartι.app a) := fun a ↦ by
    change Mono (componentsSubcomplex (Z.obj a) (Z.invertibleSimplices a.unop)).ι
    infer_instance
  NatTrans.mono_of_mono_app _

variable {Z} {W : SimplicialSpace.{u}}

/-- Maps of simplicial spaces keep all edges invertible. -/
theorem mapπ₀_app_mem_invertibleSimplices (F : Z ⟶ W) {a : SimplexCategoryᵒᵖ}
    {c : SSet.π₀ (Z.obj a)} (hc : c ∈ Z.invertibleSimplices a.unop) :
    SSet.mapπ₀ (F.app a) c ∈ W.invertibleSimplices a.unop := fun e ↦ by
  obtain ⟨f, hf, hf'⟩ := hc e
  refine ⟨(F.app _).app _ f, ?_, hf'.map F⟩
  change SSet.π₀.mk ((F.app _).app _ f) =
    SSet.mapπ₀ (W.map e.op) (SSet.mapπ₀ (F.app (op a.unop)) c)
  rw [← SSet.mapπ₀_comp_apply, ← F.naturality, SSet.mapπ₀_comp_apply, ← hf, SSet.mapπ₀_mk]

private theorem π₀_mk_app_mem (F : Z ⟶ W) {a : SimplexCategoryᵒᵖ}
    (x : (componentsSubcomplex (Z.obj a) (Z.invertibleSimplices a.unop) : SSet) _⦋0⦌) :
    SSet.π₀.mk (((componentsSubcomplex (Z.obj a) (Z.invertibleSimplices a.unop)).ι ≫
      F.app a).app (op ⦋0⦌) x) ∈ W.invertibleSimplices a.unop := by
  have := mapπ₀_app_mem_invertibleSimplices F
    (π₀_mk_mem_of_componentsSubcomplex (Z.invertibleSimplices a.unop) x)
  rw [SSet.mapπ₀_mk] at this
  exact this

/-- A map whose values have all their edges invertible, into the invertible part. -/
def invertiblePartLift (F : W ⟶ Z)
    (hF : ∀ a x, SSet.π₀.mk ((F.app a).app (op ⦋0⦌) x) ∈ Z.invertibleSimplices a.unop) :
    W ⟶ Z.invertiblePart where
  app a := componentsLift _ (F.app a) (hF a)
  naturality a b f := by
    refine (cancel_mono (componentsSubcomplex (Z.obj b) (Z.invertibleSimplices b.unop)).ι).1 ?_
    simp only [invertiblePart]
    rw [Category.assoc, Category.assoc, componentsLift_ι, componentsLift_ι, componentsLift_ι_assoc]
    exact F.naturality f

@[reassoc]
theorem invertiblePartLift_ι (F : W ⟶ Z)
    (hF : ∀ a x, SSet.π₀.mk ((F.app a).app (op ⦋0⦌) x) ∈ Z.invertibleSimplices a.unop) :
    invertiblePartLift F hF ≫ Z.invertiblePartι = F :=
  NatTrans.ext (funext fun a ↦ componentsLift_ι (Z.invertibleSimplices a.unop) _ (hF a))

/-- The map of invertible parts given by a map of simplicial spaces. -/
def invertiblePartMap (F : Z ⟶ W) : Z.invertiblePart ⟶ W.invertiblePart :=
  invertiblePartLift (Z.invertiblePartι ≫ F) fun _ x ↦ π₀_mk_app_mem F x

@[reassoc]
theorem invertiblePartMap_ι (F : Z ⟶ W) :
    invertiblePartMap F ≫ W.invertiblePartι = Z.invertiblePartι ≫ F :=
  invertiblePartLift_ι _ _

/-- The value of a family of simplices at a vertex only depends on the family up to components. -/
private theorem π₀_mk_app_eq {T : Type u} {K : SSet.{u}} {m : ℕ}
    (φ : discreteSSet T ⊗ (Δ[m] : SSet.{u}) ⟶ K) (l : T) (t t' : (Δ[m] : SSet.{u}) _⦋0⦌) :
    SSet.π₀.mk (φ.app (op ⦋0⦌) (show T × (Δ[m] : SSet.{u}) _⦋0⦌ from (l, t))) =
      SSet.π₀.mk (φ.app (op ⦋0⦌) (show T × (Δ[m] : SSet.{u}) _⦋0⦌ from (l, t'))) := by
  let y : T × (Δ[m] : SSet.{u}) _⦋m⦌ := (l, SSet.stdSimplex.objEquiv.symm (𝟙 _))
  have e : ∀ t, φ.app (op ⦋0⦌) (show T × (Δ[m] : SSet.{u}) _⦋0⦌ from (l, t)) =
      K.map (SSet.stdSimplex.objEquiv t).op (φ.app (op ⦋m⦌) y) := fun t ↦ by
    refine Eq.trans (congrArg (fun z ↦ φ.app (op ⦋0⦌) z)
        (a₂ := (discreteSSet T ⊗ (Δ[m] : SSet.{u})).map
      (SSet.stdSimplex.objEquiv t).op y) (Prod.ext rfl ?_))
      (NatTrans.naturality_apply φ (SSet.stdSimplex.objEquiv t).op y)
    exact SSet.stdSimplex.objEquiv.injective (Category.comp_id (SSet.stdSimplex.objEquiv t)).symm
  rw [e, e, π₀_mk_vertex, π₀_mk_vertex]

/-- Restriction relative to the inclusion of the invertible part is a Kan fibration. -/
theorem fibration_discretePostcomp_invertiblePartι (L : SSet.{u}) :
    Fibration (discretePostcomp Z.invertiblePartι L) := by
  rw [fibration_iff]
  intro A B i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨m, ⟨j⟩⟩ := hi
  refine ⟨fun {u v} sq ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_ne j
  let c : (Λ[m + 1, j] : SSet.{u}) _⦋0⦌ :=
    (SSet.horn.ι j k hk).app _ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (m + 1)))
  let V := mapSpace.homEquiv v
  let U := mapSpace.homEquiv u
  have hUV : U ≫ Z.invertiblePartι =
      Functor.whiskerLeft (discreteSpace L) ((tensoringRight SSet.{u}).map Λ[m + 1, j].ι) ≫ V := by
    rw [← mapSpace.homEquiv_comp, ← sq.w]
    rfl
  have hV : ∀ a x, SSet.π₀.mk ((V.app a).app (op ⦋0⦌) x) ∈ Z.invertibleSimplices a.unop := by
    rintro a ⟨l, t⟩
    refine (π₀_mk_app_eq (T := L.obj a) (V.app a) l t
      ((Λ[m + 1, j].ι).app _ c)) ▸ ?_
    let d : ((discreteSpace L ⋙ tensorRight (Λ[m + 1, j] : SSet.{u})).obj a) _⦋0⦌ := (l, c)
    have := π₀_mk_mem_of_componentsSubcomplex (Z.invertibleSimplices a.unop)
      ((U.app a).app (op ⦋0⦌) d)
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app hUV a) (op ⦋0⦌)) d
    exact (congrArg (fun z ↦ SSet.π₀.mk z ∈ Z.invertibleSimplices a.unop) h).mp this
  let G : discreteSpace L ⋙ tensorRight (Δ[m + 1] : SSet.{u}) ⟶ Z.invertiblePart :=
    { app := fun a ↦ componentsLift (Z.invertibleSimplices a.unop) (V.app a) (hV a)
      naturality := fun a b f ↦ by
        refine (cancel_mono (componentsSubcomplex (Z.obj b) (Z.invertibleSimplices b.unop)).ι).1 ?_
        simp only [invertiblePart]
        rw [Category.assoc, Category.assoc, componentsLift_ι, componentsLift_ι,
          componentsLift_ι_assoc]
        exact V.naturality f }
  have hW : G ≫ Z.invertiblePartι = V :=
    NatTrans.ext (funext fun a ↦ componentsLift_ι (Z.invertibleSimplices a.unop) (V.app a) (hV a))
  refine CommSq.HasLift.mk' ⟨mapSpace.homEquiv.symm G, ?_, ?_⟩
  · apply mapSpace.homEquiv.injective
    rw [mapSpace.homEquiv_comp, Equiv.apply_symm_apply, ← cancel_mono Z.invertiblePartι,
      Category.assoc, hW, ← hUV]
  · apply mapSpace.homEquiv.injective
    exact (congrArg (· ≫ Z.invertiblePartι) (Equiv.apply_symm_apply mapSpace.homEquiv G)).trans hW

/-- The invertible part of a discretely fibrant simplicial space is discretely fibrant. -/
theorem IsDiscretelyFibrant.invertiblePart (hX : Z.IsDiscretelyFibrant) :
    Z.invertiblePart.IsDiscretelyFibrant := fun K L c hc ↦ by
  have := fibration_discretePostcomp_invertiblePartι (Z := Z) L
  have := hX c hc
  let p := discretePostcomp Z.invertiblePartι L ≫ mapSpace.precomp (discreteSpaceMap c) Z
  have hp : Fibration p := inferInstance
  have : Mono (discretePostcomp Z.invertiblePartι K) := by
    have : ∀ l, Mono ((discretePostcomp Z.invertiblePartι K).app l) := fun l ↦
      (mono_iff_injective _).2 fun φ ψ h ↦ (cancel_mono Z.invertiblePartι).1 h
    exact NatTrans.mono_of_mono_app _
  rw [fibration_iff] at hp ⊢
  intro A B i hi
  refine ⟨fun {u v} sq ↦ ?_⟩
  have := hp i hi
  have sq' : CommSq u i p (v ≫ discretePostcomp Z.invertiblePartι K) := ⟨by
    rw [← reassoc_of% sq.w, ← discretePostcomp_precomp]⟩
  refine CommSq.HasLift.mk' ⟨sq'.lift, sq'.fac_left,
    (cancel_mono (discretePostcomp Z.invertiblePartι K)).1 ?_⟩
  rw [Category.assoc, ← discretePostcomp_precomp]
  exact sq'.fac_right

/-- The vertices of the invertible part of a discretely fibrant Segal space are the simplices of
the core of its vertices. -/
theorem mem_core_levelVertices_iff (hF : Z.IsDiscretelyFibrant) (hS : Z.IsSegalSpace)
    {a : SimplexCategoryᵒᵖ} (x : Z.levelVertices.obj a) :
    x ∈ Z.levelVertices.core.obj a ↔
      SSet.π₀.mk (X := Z.obj a) x ∈ Z.invertibleSimplices a.unop := by
  have := hS.isKan (op ⦋1⦌)
  refine ⟨fun h e ↦ ?_, fun h e ↦ ?_⟩
  · rw [SSet.mapπ₀_mk]
    refine ⟨_, rfl, ?_⟩
    obtain ⟨hl, hr⟩ := hasInverses_of_isEquivalenceEdge _ (h e)
    exact Equiv.apply_symm_apply SSet.yonedaEquiv ((Z.map e.op).app (op ⦋0⦌) x) ▸
      (hF.isStrictSegal hS).isInvertibleEdge_iff _ |>.2 ⟨hl, hr⟩
  · obtain ⟨f, hf, hf'⟩ := h e
    rw [SSet.mapπ₀_mk] at hf
    refine hF.isEquivalenceEdge_of_isInvertibleEdge hS ?_
    obtain ⟨⟨s, z, hs, hz⟩, t, y, ht, hy⟩ := hf'
    exact ⟨⟨s, z, hs.trans hf, hz⟩, t, y, ht.trans hf, hy⟩

end Canon.SimplicialSpace
