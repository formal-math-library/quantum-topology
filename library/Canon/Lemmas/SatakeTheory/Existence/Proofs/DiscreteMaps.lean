import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.LanglandsTheory.Rigidity.Proofs.DiscreteHeart

/-!
# Maps with discrete mapping spaces between their values

Let `P` be a quasicategory in whose mapping spaces spheres of dimension at least one fill.  Then
every functor from the homotopy category of a simplicial set `C` to that of `P` comes from a map
`C ⟶ P`, which can be prescribed on a part of `C`, and which lies over the nerve of a category as
soon as the functor does.  So coherent data with values in `P` are data in an ordinary category:
a section of a family over the nerve of a category is an object over each object, an edge over each
morphism, and an equation of classes for each composite.

## Main results

* `SatakeTheory.exists_map_of_functor`, `SatakeTheory.exists_map_of_functor_over`.
* `SatakeTheory.exists_map_of_classes`: maps with values in a class of objects.
* `SatakeTheory.exists_section_of_classes`: sections.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite MorphismProperty InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open LanglandsTheory (exists_filler_mapSpace_fullSubcomplex)

namespace SatakeTheory

/-- A map to the nerve of the homotopy category that sends every edge to its class does so for the
simplex of the edge. -/
theorem app_edge_of_toNerve {A : SSet.{u}}
    {θ : A ⟶ nerve ((truncation 2).obj A).HomotopyCategory}
    (hθ : ∀ {x y : A _⦋0⦌} (a : Edge x y), Arrow.mk (nerve.homEquiv (a.map θ)) =
      Arrow.mk (HomotopyCategory.homMk a.toTruncated)) {x y : A _⦋0⦌} (a : Edge x y) :
    θ.app _ a.edge = ComposableArrows.mk₁ (HomotopyCategory.homMk a.toTruncated) :=
  ((nerve.mk₁_homEquiv_apply (a.map θ)).trans (ComposableArrows.mk₁_hom _)).symm.trans
    (congrArg (fun t : Arrow _ => ComposableArrows.mk₁ t.hom) (hθ a))

/-- Functors out of a homotopy category agree if they agree on the classes of edges. -/
theorem functor_ext_of_edges {C : SSet.{u}} {E : Type*} [Category E]
    {F G : ((truncation 2).obj C).HomotopyCategory ⥤ E}
    (h : ∀ {x y : C _⦋0⦌} (a : Edge x y), Arrow.mk (F.map (HomotopyCategory.homMk a.toTruncated)) =
      Arrow.mk (G.map (HomotopyCategory.homMk a.toTruncated))) : F = G :=
  HomotopyCategory.functor_ext (fun x => congrArg Arrow.leftFunc.obj (h (Edge.id x)))
    fun _ _ a => ((Arrow.mk_eq_mk_iff _ _).1 (h (Edge.ofTruncated a))).choose_spec.choose_spec

section Functor

variable {A C P : SSet.{u}} [Quasicategory P]

/-- **Into a quasicategory with discrete mapping spaces every functor of homotopy categories comes
from a map**, with any given values on a part of the source. -/
theorem exists_map_of_functor
    (hfill : ∀ (x y : P _⦋0⦌) (n : ℕ) (β : (∂Δ[n + 2] : SSet.{u}) ⟶ P.mapSpace x y),
      ∃ σ : Δ[n + 2] ⟶ P.mapSpace x y, ∂Δ[n + 2].ι ≫ σ = β)
    (T : ((truncation 2).obj C).HomotopyCategory ⥤ ((truncation 2).obj P).HomotopyCategory)
    (i : A ⟶ C) [Mono i] (f : A ⟶ P)
    (hf : mapHomotopyCategory ((truncation 2).map i) ⋙ T =
      mapHomotopyCategory ((truncation 2).map f)) :
    ∃ F : C ⟶ P, i ≫ F = f ∧ mapHomotopyCategory ((truncation 2).map F) = T := by
  obtain ⟨η, hη, hlift⟩ := LanglandsTheory.exists_trivialFibration_toNerve hfill
  obtain ⟨ηC, hηC⟩ := exists_toNerve_homotopyCategory C
  have hT : ∀ {x y : C _⦋0⦌} (a : Edge x y), (ηC ≫ nerveMap T).app _ a.edge =
      ComposableArrows.mk₁ (T.map (HomotopyCategory.homMk a.toTruncated)) := fun a => by
    change (nerveMap T).app _ (ηC.app _ a.edge) = _
    rw [app_edge_of_toNerve hηC a]
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have sq : CommSq f i η (ηC ≫ nerveMap T) := ⟨hom_ext_of_app_one fun s => by
    let a : Edge (A.δ 1 s) (A.δ 0 s) := Edge.mk' s
    change η.app _ (a.map f).edge = (ηC ≫ nerveMap T).app _ (a.map i).edge
    rw [hT (a.map i), app_edge_of_toNerve hη (a.map f)]
    exact (congrArg (fun G : _ ⥤ _ => ComposableArrows.mk₁
      (G.map (HomotopyCategory.homMk a.toTruncated))) hf).symm⟩
  have := hlift i (monomorphisms.infer_property i)
  exact ⟨sq.lift, sq.fac_left, functor_ext_of_edges fun e =>
    ComposableArrows.arrowEquiv.symm.injective
      ((app_edge_of_toNerve hη (e.map sq.lift)).symm.trans
        ((congrArg (fun φ : C ⟶ _ => φ.app _ e.edge) sq.fac_right).trans (hT e)))⟩

end Functor

variable {B : Type u} [Category.{v} B]

/-- Over the nerve of a category: if the functor lies over the base, so does the map. -/
theorem exists_map_of_functor_over {A C P : SSet.{max u v}} [Quasicategory P]
    (hfill : ∀ (x y : P _⦋0⦌) (n : ℕ) (β : (∂Δ[n + 2] : SSet.{max u v}) ⟶ P.mapSpace x y),
      ∃ σ : Δ[n + 2] ⟶ P.mapSpace x y, ∂Δ[n + 2].ι ≫ σ = β)
    (p : C ⟶ nerve B) (q : P ⟶ nerve B)
    (T : ((truncation 2).obj C).HomotopyCategory ⥤ ((truncation 2).obj P).HomotopyCategory)
    (hT : T ⋙ indexFunctor q = indexFunctor p) (i : A ⟶ C) [Mono i] (f : A ⟶ P)
    (hf : mapHomotopyCategory ((truncation 2).map i) ⋙ T =
      mapHomotopyCategory ((truncation 2).map f)) :
    ∃ F : C ⟶ P, i ≫ F = f ∧ F ≫ q = p ∧ mapHomotopyCategory ((truncation 2).map F) = T := by
  obtain ⟨F, h₀, h₁⟩ := exists_map_of_functor hfill T i f hf
  refine ⟨F, h₀, hom_ext_of_app_one fun s => ?_, h₁⟩
  let a : Edge (C.δ 1 s) (C.δ 0 s) := Edge.mk' s
  have e : indexFunctor (F ≫ q) = indexFunctor p := by
    rw [← mapHomotopyCategory_comp_indexFunctor, h₁, hT]
  refine (mk₁_arrowBelow (F ≫ q) a).symm.trans (Eq.trans ?_ (mk₁_arrowBelow p a))
  rw [← indexFunctor_map (F ≫ q) a, ← indexFunctor_map p a]
  exact congrArg (fun G : _ ⥤ _ => ComposableArrows.mk₁
    (G.map (HomotopyCategory.homMk a.toTruncated))) e

section Classes

variable {A C D : SSet.{max u v}} [Quasicategory D]

/-- **Maps from classes of edges.**  Let `Q` be a class of objects of `D` with discrete mapping
spaces, and let values in `Q` on the vertices of `C` and edges between them for the edges of `C`
be given, over the nerve of a category, whose classes respect identities and triangles.  Then a map
`C ⟶ D` over the base has these values and classes, and it extends any given map with these
values and classes on a part of `C`. -/
theorem exists_map_of_classes (q : D ⟶ nerve B) (Q : Set (D _⦋0⦌))
    (hfill : ∀ x ∈ Q, ∀ y ∈ Q, ∀ (n : ℕ) (β : (∂Δ[n + 2] : SSet.{max u v}) ⟶ D.mapSpace x y),
      ∃ σ : Δ[n + 2] ⟶ D.mapSpace x y, ∂Δ[n + 2].ι ≫ σ = β)
    (p : C ⟶ nerve B) (F₀ : C _⦋0⦌ → D _⦋0⦌) (hF₀ : ∀ x, F₀ x ∈ Q)
    (t : ∀ {x y : C _⦋0⦌}, Edge x y → Edge (F₀ x) (F₀ y))
    (ht : ∀ {x y : C _⦋0⦌} (a : Edge x y), q.app _ (t a).edge = p.app _ a.edge)
    (hid : ∀ x : C _⦋0⦌, HomotopyCategory.homMk (t (Edge.id x)).toTruncated = 𝟙 _)
    (hcomp : ∀ {x y z : C _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z},
      Edge.CompStruct a b c → HomotopyCategory.homMk (t a).toTruncated ≫
        HomotopyCategory.homMk (t b).toTruncated = HomotopyCategory.homMk (t c).toTruncated)
    (i : A ⟶ C) [Mono i] (f : A ⟶ D) (hf₀ : ∀ x, f.app _ x = F₀ (i.app _ x))
    (hf₁ : ∀ {x y : A _⦋0⦌} (a : Edge x y),
      Arrow.mk (HomotopyCategory.homMk (a.map f).toTruncated) =
        Arrow.mk (HomotopyCategory.homMk (t (a.map i)).toTruncated)) :
    ∃ F : C ⟶ D, i ≫ F = f ∧ F ≫ q = p ∧ (∀ x, F.app _ x = F₀ x) ∧
      ∀ {x y : C _⦋0⦌} (a : Edge x y),
        Arrow.mk (HomotopyCategory.homMk (a.map F).toTruncated) =
          Arrow.mk (HomotopyCategory.homMk (t a).toTruncated) := by
  let P := InfinityCat.fullSubcomplex D Q
  have hP : ∀ x, F₀ x ∈ P.obj (op ⦋0⦌) := fun x => (vertex_mem_fullSubcomplex_iff _).2 (hF₀ x)
  have hι : InfinityCat.IsFullyFaithful P.ι := isFullyFaithful_fullSubcomplex_ι Q
  let j := mapHomotopyCategory ((truncation 2).map P.ι)
  let G₀ : C _⦋0⦌ → (P : SSet.{max u v}) _⦋0⦌ := fun x => ⟨F₀ x, hP x⟩
  let r : ∀ {x y : C _⦋0⦌}, Edge x y → Edge (G₀ x) (G₀ y) := fun {x y} a =>
    Edge.mk ⟨(t a).edge, edge_mem_fullSubcomplex_of_mem (t a) (hF₀ x) (hF₀ y)⟩
      (Subtype.ext (t a).src_eq) (Subtype.ext (t a).tgt_eq)
  have hinj : ∀ {x y : (P : SSet.{max u v}) _⦋0⦌} {g g' : HomotopyCategory.mk
      (V := (truncation 2).obj (P : SSet.{max u v})) x ⟶ HomotopyCategory.mk y},
      j.map g = j.map g' → g = g' :=
    fun h =>
      (MappingClass.bijective_map_of_isHomotopyEquivalence _ (isFullyFaithful_iff.1 hι _ _)).1 h
  have hinj' : ∀ {x y x' y' : (P : SSet.{max u v}) _⦋0⦌} {g : HomotopyCategory.mk
      (V := (truncation 2).obj (P : SSet.{max u v})) x ⟶ HomotopyCategory.mk y}
      {g' : HomotopyCategory.mk (V := (truncation 2).obj (P : SSet.{max u v})) x' ⟶
        HomotopyCategory.mk y'},
      Arrow.mk (j.map g) = Arrow.mk (j.map g') → Arrow.mk g = Arrow.mk g' := by
    intro x y x' y' g g' h
    obtain rfl : x = x' := Subtype.ext (congrArg (fun t : Arrow _ => t.left.as.as) h)
    obtain rfl : y = y' := Subtype.ext (congrArg (fun t : Arrow _ => t.right.as.as) h)
    exact congrArg Arrow.mk (hinj ((Arrow.mk_inj _ _).1 h))
  let T : ((truncation 2).obj C).HomotopyCategory ⥤
      ((truncation 2).obj (P : SSet.{max u v})).HomotopyCategory :=
    HomotopyCategory.lift (fun x => HomotopyCategory.mk (G₀ x))
      (fun a => HomotopyCategory.homMk (r (Edge.ofTruncated a)).toTruncated)
      (fun x => hinj ((hid x).trans (j.map_id (HomotopyCategory.mk (G₀ x))).symm))
      (fun h => hinj ((j.map_comp _ _).trans (hcomp (Edge.CompStruct.ofTruncated h))))
  have hTr : ∀ {x y : C _⦋0⦌} (a : Edge x y), T.map (HomotopyCategory.homMk a.toTruncated) =
      HomotopyCategory.homMk (r a).toTruncated := fun a => HomotopyCategory.lift_map_homMk _ _ _ _ _
  have hf : Subcomplex.range f ≤ P := range_le_fullSubcomplex f fun x => (hf₀ x).symm ▸ hF₀ _
  have hTq : T ⋙ indexFunctor (P.ι ≫ q) = indexFunctor p := functor_ext_of_edges fun a =>
    ComposableArrows.arrowEquiv.symm.injective <|
      (congrArg (fun g => ComposableArrows.mk₁ ((indexFunctor (P.ι ≫ q)).map g)) (hTr a)).trans <|
      (congrArg ComposableArrows.mk₁ (indexFunctor_map (P.ι ≫ q) (r a))).trans <|
      (mk₁_arrowBelow (P.ι ≫ q) (r a)).trans <| (ht a).trans
        ((congrArg ComposableArrows.mk₁ (indexFunctor_map p a)).trans (mk₁_arrowBelow p a)).symm
  have hTf : mapHomotopyCategory ((truncation 2).map i) ⋙ T =
      mapHomotopyCategory ((truncation 2).map (Subcomplex.lift f hf)) :=
    functor_ext_of_edges fun a => by
      change Arrow.mk (T.map (HomotopyCategory.homMk (a.map i).toTruncated)) = _
      rw [hTr (a.map i)]
      exact hinj' (hf₁ a).symm
  obtain ⟨F, h₀, h₁, h₂⟩ := exists_map_of_functor_over
    (exists_filler_mapSpace_fullSubcomplex Q hfill) p (P.ι ≫ q) T hTq i (Subcomplex.lift f hf) hTf
  refine ⟨F ≫ P.ι, ?_, ?_, fun x => ?_, fun {x y} a => ?_⟩
  · rw [reassoc_of% h₀, Subcomplex.lift_ι]
  · rw [Category.assoc, h₁]
  · exact congrArg (fun G : _ ⥤ _ => (G.obj (HomotopyCategory.mk x)).as.as.1) h₂
  · exact (congrArg (fun G : _ ⥤ _ => Arrow.mk (j.map (G.map (HomotopyCategory.homMk
      a.toTruncated)))) h₂).trans (congrArg (fun g => Arrow.mk (j.map g)) (hTr a))

/-- **Sections from classes of edges.**  Over the nerve of a category, an object over each object,
in a class `Q` of objects with discrete mapping spaces, and an edge over each morphism, whose
classes respect identities and composites, are the values of a section. -/
theorem exists_section_of_classes (q : D ⟶ nerve B) (Q : Set (D _⦋0⦌))
    (hfill : ∀ x ∈ Q, ∀ y ∈ Q, ∀ (n : ℕ) (β : (∂Δ[n + 2] : SSet.{max u v}) ⟶ D.mapSpace x y),
      ∃ σ : Δ[n + 2] ⟶ D.mapSpace x y, ∂Δ[n + 2].ι ≫ σ = β)
    (K : B → D _⦋0⦌) (hK : ∀ b, K b ∈ Q) (t : ∀ {b b' : B}, (b ⟶ b') → Edge (K b) (K b'))
    (ht : ∀ {b b' : B} (m : b ⟶ b'), q.app _ (t m).edge = ComposableArrows.mk₁ m)
    (hid : ∀ b : B, HomotopyCategory.homMk (t (𝟙 b)).toTruncated = 𝟙 _)
    (hcomp : ∀ {b b' b'' : B} (m : b ⟶ b') (m' : b' ⟶ b''),
      HomotopyCategory.homMk (t m).toTruncated ≫ HomotopyCategory.homMk (t m').toTruncated =
        HomotopyCategory.homMk (t (m ≫ m')).toTruncated) :
    ∃ F : nerve B ⟶ D, F ≫ q = 𝟙 _ ∧ (∀ x : (nerve B) _⦋0⦌, F.app _ x = K (nerveEquiv x)) ∧
      ∀ {x y : (nerve B) _⦋0⦌} (a : Edge x y),
        Arrow.mk (HomotopyCategory.homMk (a.map F).toTruncated) =
          Arrow.mk (HomotopyCategory.homMk (t (nerve.homEquiv a)).toTruncated) := by
  obtain ⟨F, -, h⟩ := exists_map_of_classes q Q hfill (𝟙 (nerve B)) (fun x => K (nerveEquiv x))
    (fun x => hK _) (fun a => t (nerve.homEquiv a))
    (fun a => (ht _).trans ((nerve.mk₁_homEquiv_apply a).trans (ComposableArrows.mk₁_hom _)))
    (fun x => (congrArg (fun m => HomotopyCategory.homMk (t m).toTruncated)
      (nerve.homEquiv_id x)).trans (hid _))
    (fun h => (hcomp _ _).trans (congrArg (fun m => HomotopyCategory.homMk (t m).toTruncated)
      (nerve.homEquiv_comp h)))
    (⊥ : (nerve B).Subcomplex).ι (Subcomplex.isInitialBot.to D) (fun x => x.2.elim)
    fun {x} _ _ => x.2.elim
  exact ⟨F, h⟩

end Classes

end SatakeTheory
