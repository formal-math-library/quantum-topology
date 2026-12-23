import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.Lemmas.ChainFactorization.TruthValueTheories
import Canon.Lemmas.FurtherTheory.ClassifyingNerve
import Canon.Lemmas.FurtherTheory.SegalUniversalArrow
import Canon.Lemmas.InfinityCat.CoCartesianTransfer
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.NerveValuedHomotopy
import Canon.Lemmas.InfinityCat.RelativeLocalization.Large
import Canon.Lemmas.Quasicategory.EvalAtRestriction

/-!
# Edges between symmetric monoidal functors with values in sets

The nerve of the finite families of types with the cartesian product is the nerve of a category.
So an edge between symmetric monoidal functors with values there is a natural family of morphisms
over the identity of the index sets, and two edges are composed by composing these.

## Main definitions and results

* `FurtherTheory.SetHomology.toMap`: the map of a symmetric monoidal functor.
* `FurtherTheory.SetHomology.HasComponents`: the components of an edge.
* `FurtherTheory.SetHomology.exists_hasComponents`, `FurtherTheory.SetHomology.exists_edge`: edges
  are natural families.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat ChainFactorization.TruthValueTheories

noncomputable section

namespace FurtherTheory.SetHomology

variable {X : SSet.{1}} {p : X ⟶ NFin.{1}}

/-- The map of a symmetric monoidal functor. -/
def toMap (F : (FunTensor p TypeProd.proj : SSet.{1}) _⦋0⦌) : X ⟶ nerve TypeProd :=
  (homVertexEquiv X (nerve TypeProd)).symm F.1

theorem isSymMonFunctor_toMap (F : (FunTensor p TypeProd.proj : SSet.{1}) _⦋0⦌) :
    IsSymMonFunctor p TypeProd.proj (toMap F) :=
  isSymMonFunctor_of_vertex F

theorem exists_toMap_eq {f : X ⟶ nerve TypeProd} (hf : IsSymMonFunctor p TypeProd.proj f) :
    ∃ F : (FunTensor p TypeProd.proj : SSet.{1}) _⦋0⦌, toMap F = f :=
  ⟨⟨homVertexEquiv _ _ f, vertex_mem_funTensor _ _ hf⟩, Equiv.symm_apply_apply _ _⟩

/-- The family of types at a vertex. -/
abbrev value (f : X ⟶ nerve TypeProd) (x : X _⦋0⦌) : TypeProd :=
  nerveEquiv (f.app _ x)

/-- The morphism at an edge. -/
abbrev along (f : X ⟶ nerve TypeProd) {x y : X _⦋0⦌} (u : Edge x y) : value f x ⟶ value f y :=
  nerve.homEquiv (u.map f)

/-- A morphism of families of types keeps the indices. -/
def KeepsIndex {A B : TypeProd} (f : A ⟶ B) : Prop := ∀ i, ∃ j, f.index i = some j ∧ (j : ℕ) = i

/-- A family of morphisms is natural and lies over the identity of the index sets. -/
structure IsTransformation (f g : X ⟶ nerve TypeProd) (θ : ∀ x, value f x ⟶ value g x) :
    Prop where
  /-- The family is natural. -/
  naturality : ∀ {x y : X _⦋0⦌} (u : Edge x y), along f u ≫ θ y = θ x ≫ along g u
  /-- The indices are kept. -/
  index : ∀ x, KeepsIndex (θ x)

/-- The components of an edge between symmetric monoidal functors. -/
structure HasComponents {F G : (FunTensor p TypeProd.proj : SSet.{1}) _⦋0⦌} (e : Edge F G)
    {f g : X ⟶ nerve TypeProd} (θ : ∀ x, value f x ⟶ value g x) : Prop where
  /-- The source. -/
  src : toMap F = f
  /-- The target. -/
  tgt : toMap G = g
  /-- The edge at a vertex. -/
  edge : ∀ x, (SSet.evalAt (nerve TypeProd) x).app _ e.edge.1 = ComposableArrows.mk₁ (θ x)

theorem mk₁_eq_id_iff {a b c : FinPtd.{1}} (ha : a = c) (hb : b = c) (α : a ⟶ b) :
    ComposableArrows.mk₁ α = ComposableArrows.mk₁ (𝟙 c) ↔
      ∀ i, ∃ j, α i = some j ∧ (j : ℕ) = i := by
  subst ha hb
  constructor
  · intro h i
    obtain rfl := mk₁_injective h
    exact ⟨i, rfl, rfl⟩
  · intro h
    refine congrArg ComposableArrows.mk₁ (funext fun i => ?_)
    obtain ⟨j, hj, hji⟩ := h i
    rw [hj]
    exact congrArg some (Fin.ext hji)

/-- The cylinder of an edge. -/
theorem exists_cylinder {F G : (FunTensor p TypeProd.proj : SSet.{1}) _⦋0⦌} (e : Edge F G) :
    ∃ H : X ⊗ Δ[1] ⟶ nerve TypeProd, ι₀ ≫ H = toMap F ∧ ι₁ ≫ H = toMap G ∧
      H ≫ TypeProd.proj = fst _ _ ≫ p ∧ SSet.yonedaEquiv (MonoidalClosed.curry H) = e.edge.1 := by
  let E : (Δ[1] : SSet.{1}) ⟶ (FunTensor p TypeProd.proj : SSet.{1}) := SSet.yonedaEquiv.symm e.edge
  have key : ∀ (i : Fin 2) {v : (FunTensor p TypeProd.proj : SSet.{1}) _⦋0⦌},
      E.app _ (stdSimplex.obj₀Equiv.symm i) = v →
      lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
        X ◁ E ≫ MonoidalClosed.uncurry (FunTensor p TypeProd.proj).ι = toMap v := by
    rintro i v rfl
    rw [lift_whiskerLeft_assoc, SSet.const_comp]
    exact (InfinityCat.homVertexEquiv_symm_app (FunTensor p TypeProd.proj).ι _).symm
  refine ⟨X ◁ E ≫ MonoidalClosed.uncurry (FunTensor p TypeProd.proj).ι,
    key 0 (Edge.yonedaEquiv_symm_app_zero e), key 1 (Edge.yonedaEquiv_symm_app_one e), ?_, ?_⟩
  · rw [Category.assoc, uncurry_ι_comp, whiskerLeft_fst_assoc]
  · rw [MonoidalClosed.curry_natural_left, MonoidalClosed.curry_uncurry, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    rfl

theorem mk₁_homEquiv {E : Type 1} [Category.{0} E] {x y : (nerve E) _⦋0⦌} (e : Edge x y) :
    ComposableArrows.mk₁ (nerve.homEquiv e) = e.edge :=
  (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)

theorem curry_comp_evalAt (H : X ⊗ Δ[1] ⟶ nerve TypeProd) (x : X _⦋0⦌) :
    MonoidalClosed.curry H ≫ SSet.evalAt (nerve TypeProd) x = lift (SSet.const x) (𝟙 Δ[1]) ≫ H := by
  rw [SSet.evalAt, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id,
    show lift (SSet.const x) (MonoidalClosed.curry H) =
      lift (SSet.const x) (𝟙 Δ[1]) ≫ X ◁ MonoidalClosed.curry H by
        rw [lift_whiskerLeft, Category.id_comp], Category.assoc, ← MonoidalClosed.uncurry_eq,
    MonoidalClosed.uncurry_curry]

/-- The arrow of a cylinder at a vertex. -/
theorem mk₁_component {f g : X ⟶ nerve TypeProd} (H : X ⊗ Δ[1] ⟶ nerve TypeProd)
    (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g) (x : X _⦋0⦌) :
    (SSet.evalAt (nerve TypeProd) x).app _ (SSet.yonedaEquiv (MonoidalClosed.curry H)) =
      ComposableArrows.mk₁ (nerve.homEquiv (componentEdge H h₀ h₁ x)) := by
  rw [← SSet.yonedaEquiv_comp, curry_comp_evalAt, component_eq_app_σ]
  exact (mk₁_homEquiv (componentEdge H h₀ h₁ x)).symm

/-- The components of a cylinder over the base keep the indices. -/
theorem index_component_iff {f g : X ⟶ nerve TypeProd} (hf : f ≫ TypeProd.proj = p)
    (hg : g ≫ TypeProd.proj = p) {x : X _⦋0⦌} (θ : value f x ⟶ value g x) :
    TypeProd.proj.app (op ⦋1⦌) (ComposableArrows.mk₁ θ) = p.app _ (X.σ 0 x) ↔ KeepsIndex θ := by
  rw [σ_naturality_apply]
  have h : ∀ {k : X ⟶ nerve TypeProd}, k ≫ TypeProd.proj = p →
      TypeProd.index.obj (value k x) = nerveEquiv (p.app _ x) := by
    rintro k rfl
    rfl
  refine Iff.trans (Eq.congr (nerveMap_app_mk₁ _ _) ?_) (mk₁_eq_id_iff (h hf) (h hg) θ.index)
  exact (mk₁_homEquiv (Edge.id (p.app _ x))).symm.trans
    (congrArg ComposableArrows.mk₁ (nerve.homEquiv_id (p.app _ x)))

/-- **Every edge has natural components over the identity of the index sets.** -/
theorem exists_hasComponents {F G : (FunTensor p TypeProd.proj : SSet.{1}) _⦋0⦌} (e : Edge F G)
    {f g : X ⟶ nerve TypeProd} (hf : toMap F = f) (hg : toMap G = g) :
    ∃ θ : ∀ x, value f x ⟶ value g x, IsTransformation f g θ ∧ HasComponents e θ := by
  obtain ⟨H, h₀, h₁, hp, he⟩ := exists_cylinder e
  have h₀' := h₀.trans hf
  have h₁' := h₁.trans hg
  have hf' : f ≫ TypeProd.proj = p := hf ▸ (isSymMonFunctor_toMap F).1
  have hg' : g ≫ TypeProd.proj = p := hg ▸ (isSymMonFunctor_toMap G).1
  refine ⟨fun x => nerve.homEquiv (componentEdge H h₀' h₁' x),
    ⟨fun u => homEquiv_map_comp_componentEdge H h₀' h₁' u, fun x => ?_⟩, hf, hg, fun x => ?_⟩
  · refine (index_component_iff hf' hg' _).1 ?_
    rw [← mk₁_component H h₀' h₁', ← SSet.yonedaEquiv_comp, curry_comp_evalAt, component_eq_app_σ]
    exact congrArg (fun k => k.app (op ⦋1⦌) (X.σ 0 x, SSet.yonedaEquiv (𝟙 Δ[1]))) hp
  · rw [← he]
    exact mk₁_component H h₀' h₁' x

/-- **Every natural family over the identity of the index sets is given by an edge.** -/
theorem exists_edge (F G : (FunTensor p TypeProd.proj : SSet.{1}) _⦋0⦌) {f g : X ⟶ nerve TypeProd}
    (hf : toMap F = f) (hg : toMap G = g) {θ : ∀ x, value f x ⟶ value g x}
    (hθ : IsTransformation f g θ) : ∃ e : Edge F G, HasComponents e θ := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_cylinder_of_natural f g θ fun u => hθ.naturality u
  have hf' : f ≫ TypeProd.proj = p := hf ▸ (isSymMonFunctor_toMap F).1
  have hg' : g ≫ TypeProd.proj = p := hg ▸ (isSymMonFunctor_toMap G).1
  have : NFin.{1}.IsStrictSegal := inferInstanceAs (nerve FinPtd.{1}).IsStrictSegal
  have hp : H ≫ TypeProd.proj = fst _ _ ≫ p := by
    refine cylinder_hom_ext ?_ ?_ fun x => ?_
    · rw [reassoc_of% h₀, ι₀_fst_assoc, hf']
    · rw [reassoc_of% h₁, ι₁_fst_assoc, hg']
    · refine Eq.trans ?_ ((index_component_iff hf' hg' (θ x)).2 (hθ.index x))
      rw [← hH x, ← mk₁_component H h₀ h₁, ← SSet.yonedaEquiv_comp, curry_comp_evalAt,
        component_eq_app_σ]
      rfl
  have hv : ∀ v : (Δ[1] : SSet.{1}) _⦋0⦌, IsSymMonFunctor p TypeProd.proj
      (lift (𝟙 X) (SSet.const v) ≫ H) := fun v => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · exact (h₀.trans hf.symm) ▸ isSymMonFunctor_toMap F
    · exact (h₁.trans hg.symm) ▸ isSymMonFunctor_toMap G
  have hE : ∀ (v : (Δ[1] : SSet.{1}) _⦋0⦌) (P : (FunTensor p TypeProd.proj : SSet.{1}) _⦋0⦌),
      lift (𝟙 X) (SSet.const v) ≫ H = toMap P → (toFunTensor H hp hv).app _ v = P := by
    intro v P h
    refine Subtype.ext ((homVertexEquiv X (nerve TypeProd)).symm.injective ?_)
    refine Eq.trans ?_ h
    exact (InfinityCat.homVertexEquiv_symm_app (MonoidalClosed.curry H) v).trans
      (by rw [MonoidalClosed.uncurry_curry])
  let u : Edge _ _ := Edge.mk (SSet.yonedaEquiv (toFunTensor H hp hv)) rfl rfl
  have hu : SSet.yonedaEquiv.symm u.edge = toFunTensor H hp hv := Equiv.symm_apply_apply _ _
  refine ⟨Edge.mk u.edge ?_ ?_, hf, hg, fun x =>
    (mk₁_component H h₀ h₁ x).trans (congrArg ComposableArrows.mk₁ (hH x))⟩
  · refine (Edge.yonedaEquiv_symm_app_zero u).symm.trans ?_
    rw [hu]
    exact hE _ F (h₀.trans hf.symm)
  · refine (Edge.yonedaEquiv_symm_app_one u).symm.trans ?_
    rw [hu]
    exact hE _ G (h₁.trans hg.symm)

/-- An edge is determined by its components. -/
theorem edge_ext {F G : (FunTensor p TypeProd.proj : SSet.{1}) _⦋0⦌} {e e' : Edge F G}
    {f g : X ⟶ nerve TypeProd} {θ : ∀ x, value f x ⟶ value g x} (h : HasComponents e θ)
    (h' : HasComponents e' θ) : e = e' := by
  obtain ⟨H, h₀, h₁, -, he⟩ := exists_cylinder e
  obtain ⟨H', h₀', h₁', -, he'⟩ := exists_cylinder e'
  refine Edge.ext (Subtype.ext ?_)
  rw [← he, ← he', show H = H' from cylinder_hom_ext (h₀.trans h₀'.symm) (h₁.trans h₁'.symm)
    fun x => ?_]
  have k := (h.edge x).trans (h'.edge x).symm
  rwa [← he, ← he', ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, curry_comp_evalAt,
    curry_comp_evalAt, component_eq_app_σ, component_eq_app_σ] at k

/-- Composites of edges are composites of components. -/
theorem nonempty_compStruct_iff {F G K : (FunTensor p TypeProd.proj : SSet.{1}) _⦋0⦌}
    {e : Edge F G} {e' : Edge G K} {e'' : Edge F K} {f g k : X ⟶ nerve TypeProd}
    {θ : ∀ x, value f x ⟶ value g x} {θ' : ∀ x, value g x ⟶ value k x}
    {θ'' : ∀ x, value f x ⟶ value k x} (h : HasComponents e θ) (h' : HasComponents e' θ')
    (h'' : HasComponents e'' θ'') :
    Nonempty (Edge.CompStruct e e' e'') ↔ ∀ x, θ x ≫ θ' x = θ'' x := by
  have key : ∀ {d : Edge F K} {κ : ∀ x, value f x ⟶ value k x}, HasComponents d κ →
      Edge.CompStruct e e' d → ∀ x, θ x ≫ θ' x = κ x := fun {d κ} hd s x => by
    let t := s.map ((FunTensor p TypeProd.proj).ι ≫ SSet.evalAt (nerve TypeProd) x)
    have := nerve.homEquiv_comp (Edge.CompStruct.mk (e₀₁ := nerve.edgeMk (θ x))
      (e₁₂ := nerve.edgeMk (θ' x)) (e₀₂ := nerve.edgeMk (κ x)) t.simplex
      (t.d₂.trans (h.edge x)) (t.d₀.trans (h'.edge x)) (t.d₁.trans (hd.edge x)))
    rw [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk] at this
    exact this
  refine ⟨fun ⟨s⟩ => key h'' s, fun hc => ?_⟩
  obtain ⟨d, ⟨s⟩⟩ := exists_compStruct e e'
  obtain ⟨κ, -, hκ⟩ := exists_hasComponents d h.src h''.tgt
  obtain rfl : κ = θ'' := funext fun x => (key hκ s x).symm.trans (hc x)
  obtain rfl := edge_ext hκ h''
  exact ⟨s⟩

variable {Y : SSet.{1}} {p' : Y ⟶ NFin.{1}} {j : X ⟶ Y}
  {R : (FunTensor p' TypeProd.proj : SSet.{1}) ⟶ (FunTensor p TypeProd.proj : SSet.{1})}

/-- A restriction of a functor has the composite as its map. -/
theorem toMap_restriction (hR : R ≫ (FunTensor p TypeProd.proj).ι =
      (FunTensor p' TypeProd.proj).ι ≫ (MonoidalClosed.pre j).app (nerve TypeProd))
    (F : (FunTensor p' TypeProd.proj : SSet.{1}) _⦋0⦌) : toMap (R.app _ F) = j ≫ toMap F :=
  restriction_vertex hR F

/-- A restriction of an edge has the components at the images of the vertices. -/
theorem HasComponents.restriction (hR : R ≫ (FunTensor p TypeProd.proj).ι =
      (FunTensor p' TypeProd.proj).ι ≫ (MonoidalClosed.pre j).app (nerve TypeProd))
    {F G : (FunTensor p' TypeProd.proj : SSet.{1}) _⦋0⦌} {e : Edge F G} {f g : Y ⟶ nerve TypeProd}
    {θ : ∀ y, value f y ⟶ value g y} (h : HasComponents e θ) :
    HasComponents (f := j ≫ f) (g := j ≫ g) (e.map R) fun x => θ (j.app _ x) where
  src := (toMap_restriction hR F).trans (congrArg (j ≫ ·) h.src)
  tgt := (toMap_restriction hR G).trans (congrArg (j ≫ ·) h.tgt)
  edge x := by
    refine Eq.trans ?_ (h.edge (j.app _ x))
    refine (congrArg (fun φ => (SSet.evalAt (nerve TypeProd) x).app (op ⦋1⦌)
      (φ.app (op ⦋1⦌) e.edge)) hR).trans ?_
    exact congrArg (fun φ => φ.app (op ⦋1⦌) e.edge.1)
      (SSet.pre_app_comp_evalAt j (nerve TypeProd) x)

/-- The simplicial set of symmetric monoidal functors embeds in a strict Segal one. -/
theorem exists_mono (p : X ⟶ NFin.{1}) : ∃ (S : SSet.{1}) (_ : S.IsStrictSegal)
    (i : (FunTensor p TypeProd.proj : SSet.{1}) ⟶ S), Mono i :=
  ⟨(ihom X).obj (nerve (ULiftHom.{1} TypeProd)), isStrictSegal_ihom_nerve X,
    (FunTensor p TypeProd.proj).ι ≫ (ihom X).map (RelativeLocalization.nerveDownIso TypeProd).inv,
    inferInstance⟩

/-- **Free functors give a left adjoint of restriction.**  A restriction of symmetric monoidal
functors with values in sets has a left adjoint when every functor has a universal natural
transformation to the restriction of a functor. -/
theorem exists_adjunction (hR : R ≫ (FunTensor p TypeProd.proj).ι =
      (FunTensor p' TypeProd.proj).ι ≫ (MonoidalClosed.pre j).app (nerve TypeProd))
    (hC : Quasicategory (FunTensor p TypeProd.proj : SSet.{1}))
    (hD : Quasicategory (FunTensor p' TypeProd.proj : SSet.{1}))
    (h : ∀ a : X ⟶ nerve TypeProd, IsSymMonFunctor p TypeProd.proj a →
      ∃ l : Y ⟶ nerve TypeProd, IsSymMonFunctor p' TypeProd.proj l ∧
        ∃ η : ∀ x, value a x ⟶ value (j ≫ l) x, IsTransformation a (j ≫ l) η ∧
          ∀ t : Y ⟶ nerve TypeProd, IsSymMonFunctor p' TypeProd.proj t →
            ∀ φ : ∀ x, value a x ⟶ value (j ≫ t) x, IsTransformation a (j ≫ t) φ →
              ∃! ψ : ∀ y, value l y ⟶ value t y,
                IsTransformation l t ψ ∧ ∀ x, η x ≫ ψ (j.app _ x) = φ x) :
    ∃ G : (FunTensor p TypeProd.proj : SSet.{1}) ⟶ (FunTensor p' TypeProd.proj : SSet.{1}),
      Nonempty (InfinityCat.Adjunction (C := ⟨_, hC⟩) (D := ⟨_, hD⟩) (ObjectProperty.homMk G)
        (ObjectProperty.homMk R)) := by
  obtain ⟨S, _, i, _⟩ := exists_mono p
  obtain ⟨S', _, i', _⟩ := exists_mono p'
  obtain ⟨G, hG⟩ := SegalPart.exists_adjunction_of_existsUnique (C := ⟨_, hC⟩) (D := ⟨_, hD⟩) i i'
    (ObjectProperty.homMk R) fun A => by
    obtain ⟨l, hl, η, hη, huniv⟩ := h (toMap A) (isSymMonFunctor_toMap A)
    obtain ⟨L, rfl⟩ := exists_toMap_eq hl
    obtain ⟨e, he⟩ := exists_edge A (R.app _ L) rfl (toMap_restriction hR L) hη
    refine ⟨L, e, fun W u => ?_⟩
    obtain ⟨φ, hφ, hu⟩ := exists_hasComponents u rfl (toMap_restriction hR W)
    obtain ⟨ψ, ⟨hψ, hψφ⟩, huniq⟩ := huniv (toMap W) (isSymMonFunctor_toMap W) φ hφ
    obtain ⟨g, hg⟩ := exists_edge L W rfl rfl hψ
    refine ⟨g, (nonempty_compStruct_iff he (hg.restriction hR) hu).2 hψφ, fun g' hg' => ?_⟩
    obtain ⟨ψ', hψ', hgψ'⟩ := exists_hasComponents g' rfl rfl
    obtain rfl := huniq ψ' ⟨hψ', (nonempty_compStruct_iff he (hgψ'.restriction hR) hu).1 hg'⟩
    exact edge_ext hgψ' hg
  exact ⟨G.hom, hG⟩

end FurtherTheory.SetHomology
