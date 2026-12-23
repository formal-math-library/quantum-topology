import Canon.Lemmas.InfinityCat.HomotopyIndexFibre
import Canon.Lemmas.SatakeTheory.Existence.Scalars.ScaledSets

/-!
# Multiplication by scalars in a family over pointed finite sets

Let the simplices of a family over pointed finite sets have multiples by scalars at the positions of
the ends of their arrows.  Then in the homotopy category an object has multiples by scalars at its
positions, which commute with all maps when scalars are multiplied along the maps of positions.

## Main definitions and results

* `SatakeTheory.Scaling K P`: such multiples of simplices.
* `SatakeTheory.Scaling.scalarMap`: multiplication by scalars at the positions of an object.
* `SatakeTheory.Scaling.scalarMap_comp`: it commutes with maps.
-/

universe v w

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {K : Type v} [CommMonoid K]

/-- An arrow of pointed finite sets with scalars at its end. -/
def edgeScalars (F : ComposableArrows FinPtd.{w} 1) (c : ℕ → K) :
    ComposableArrows (ScaledSet.{w} K) 1 :=
  ComposableArrows.mk₁ (X₀ := ⟨F.left⟩) (X₁ := ⟨F.right⟩) ⟨F.hom, fun b => c b⟩

theorem edgeScalars_forget (F : ComposableArrows FinPtd.{w} 1) (c : ℕ → K) :
    edgeScalars F c ⋙ ScaledSet.forget K = F :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Two arrows of pointed finite sets with scalars at their ends. -/
def triangleScalars (F : ComposableArrows FinPtd.{w} 2) (c d : ℕ → K) :
    ComposableArrows (ScaledSet.{w} K) 2 :=
  ComposableArrows.mk₂ (X₀ := ⟨F.obj' 0⟩) (X₁ := ⟨F.obj' 1⟩) (X₂ := ⟨F.obj' 2⟩)
    ⟨F.map' 0 1, fun b => c b⟩ ⟨F.map' 1 2, fun b => d b⟩

theorem triangleScalars_forget (F : ComposableArrows FinPtd.{w} 2) (c d : ℕ → K) :
    triangleScalars F c d ⋙ ScaledSet.forget K = F :=
  ComposableArrows.ext₂ rfl rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The scalars at a single vertex are one. -/
theorem scalar_eq_one (G : ComposableArrows (ScaledSet.{w} K) 0) {i j : Fin 1} (h : i ≤ j) :
    (G.map (homOfLE h)).scalar = 1 := by
  obtain rfl : i = j := Subsingleton.elim _ _
  exact congrArg ScaledSet.Hom.scalar (G.map_id i)

/-- Scalars for a simplex of a family restrict to its faces. -/
theorem map_forget {F : SSet.{w}} {P : F ⟶ nerve FinPtd.{w}} {d d' : SimplexCategoryᵒᵖ}
    (θ : d ⟶ d') {x : F.obj d} {G : ComposableArrows (ScaledSet.{w} K) d.unop.len}
    (hG : G ⋙ ScaledSet.forget K = P.app d x) :
    (show ComposableArrows (ScaledSet.{w} K) d'.unop.len from (nerve (ScaledSet.{w} K)).map θ G) ⋙
      ScaledSet.forget K = P.app d' (F.map θ x) := by
  rw [NatTrans.naturality_apply, ← hG]
  rfl

/-- **Multiples of the simplices** of a family over pointed finite sets by scalars at the positions
of the ends of their arrows. -/
structure Scaling (K : Type v) [CommMonoid K] {F : SSet.{w}} (P : F ⟶ nerve FinPtd.{w}) where
  /-- The multiple of a simplex. -/
  scale {d : SimplexCategoryᵒᵖ} (x : F.obj d) (G : ComposableArrows (ScaledSet.{w} K) d.unop.len)
    (hG : G ⋙ ScaledSet.forget K = P.app d x) : F.obj d
  app_scale {d : SimplexCategoryᵒᵖ} (x : F.obj d)
    (G : ComposableArrows (ScaledSet.{w} K) d.unop.len) (hG) : P.app d (scale x G hG) = P.app d x
  map_scale {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : F.obj d)
    (G : ComposableArrows (ScaledSet.{w} K) d.unop.len) (hG) :
      F.map θ (scale x G hG) =
        scale (F.map θ x) ((nerve (ScaledSet.{w} K)).map θ G) (map_forget θ hG)
  scale_eq_self {d : SimplexCategoryᵒᵖ} (x : F.obj d)
    (G : ComposableArrows (ScaledSet.{w} K) d.unop.len) (hG)
      (h : ∀ {i j : Fin (d.unop.len + 1)} (hij : i ≤ j), (G.map (homOfLE hij)).scalar = 1) :
        scale x G hG = x

namespace Scaling

variable {F : SSet.{w}} {P : F ⟶ nerve FinPtd.{w}} (S : Scaling K P)

/-- Equal scalars give equal multiples. -/
theorem scale_congr {d : SimplexCategoryᵒᵖ} {x x' : F.obj d}
    {G G' : ComposableArrows (ScaledSet.{w} K) d.unop.len} {hG : G ⋙ ScaledSet.forget K = P.app d x}
    (hG' : G' ⋙ ScaledSet.forget K = P.app d x') (hx : x = x') (h : G = G') :
    S.scale x G hG = S.scale x' G' hG' := by
  subst hx h
  rfl

/-- An edge followed by multiplication by scalars at its end. -/
def scaledEdge (e : F _⦋1⦌) (c : ℕ → K) : F _⦋1⦌ :=
  S.scale e (edgeScalars (P.app _ e) c) (edgeScalars_forget _ c)

theorem δ_scaledEdge (e : F _⦋1⦌) (c : ℕ → K) (i : Fin 2) : F.δ i (S.scaledEdge e c) = F.δ i e :=
  (S.map_scale (SimplexCategory.δ i).op e _ _).trans
    (S.scale_eq_self _ _ _ fun h => scalar_eq_one _ h)

/-- **Multiples of composites.** -/
theorem exists_scaledTriangle (x : F _⦋2⦌) (c d : ℕ → K) : ∃ T : F _⦋2⦌,
    F.δ 2 T = S.scaledEdge (F.δ 2 x) c ∧ F.δ 0 T = S.scaledEdge (F.δ 0 x) d ∧
      F.δ 1 T = S.scaledEdge (F.δ 1 x) (extendScalars (pushScalars
        ((show ComposableArrows FinPtd.{w} 2 from P.app _ x).map' 1 2) fun i => c i) * d) := by
  let X : ComposableArrows FinPtd.{w} 2 := P.app _ x
  have hδ (i : Fin 3) : P.app _ (F.δ i x) = (nerve FinPtd.{w}).δ i X :=
    δ_naturality_apply P i x
  refine ⟨S.scale x (triangleScalars X c d) (triangleScalars_forget X c d), ?_, ?_, ?_⟩
  · refine (S.map_scale (SimplexCategory.δ 2).op x _ _).trans (S.scale_congr _ rfl ?_)
    exact (nerve.δ₂_mk₂_eq _ _).trans (congrArg (edgeScalars · c) (hδ 2)).symm
  · refine (S.map_scale (SimplexCategory.δ 0).op x _ _).trans (S.scale_congr _ rfl ?_)
    exact (nerve.δ₀_mk₂_eq _ _).trans (congrArg (edgeScalars · d) (hδ 0)).symm
  · refine (S.map_scale (SimplexCategory.δ 1).op x _ _).trans (S.scale_congr _ rfl ?_)
    refine Eq.trans ?_ (congrArg (edgeScalars · _) (hδ 1)).symm
    refine (nerve.δ₁_mk₂_eq _ _).trans (ComposableArrows.ext₁ rfl rfl ?_)
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine ScaledSet.Hom.ext ?_ (funext fun b => ?_)
    · exact (X.map_comp _ _).symm
    · exact congrArg (· * d b) (extendScalars_val _ b).symm

section Edges

variable {x y z : F _⦋0⦌}

/-- An edge between two vertices followed by multiplication by scalars. -/
def scaleEdge (e : Edge x y) (c : ℕ → K) : Edge x y :=
  Edge.mk (S.scaledEdge e.edge c) ((S.δ_scaledEdge e.edge c 1).trans e.src_eq)
    ((S.δ_scaledEdge e.edge c 0).trans e.tgt_eq)

/-- Multiples by one. -/
theorem scaleEdge_one (e : Edge x y) : S.scaleEdge e 1 = e := by
  refine Edge.ext (S.scale_eq_self _ _ _ fun {i j} h => ?_)
  fin_cases i <;> fin_cases j
  exacts [rfl, rfl, absurd h (by decide), rfl]

/-- **Multiples of composites**, in the homotopy category. -/
theorem homMk_scaleEdge_comp {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (h : Edge.CompStruct e f g) (c d : ℕ → K) :
    HomotopyCategory.homMk (S.scaleEdge e c).toTruncated ≫
        HomotopyCategory.homMk (S.scaleEdge f d).toTruncated =
      HomotopyCategory.homMk (S.scaleEdge g (extendScalars (pushScalars
        (arrowBelow P f) fun i => c i) * d)).toTruncated := by
  obtain ⟨T, h₂, h₀, h₁⟩ := S.exists_scaledTriangle h.simplex c d
  refine HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk T ?_ ?_ ?_).toTruncated
  · exact h₂.trans (congrArg (S.scaledEdge · c) h.d₂)
  · exact h₀.trans (congrArg (S.scaledEdge · d) h.d₀)
  · refine h₁.trans (congrArg₂ S.scaledEdge h.d₁ (congrArg (· * d) ?_))
    have hf : ComposableArrows.mk₁ ((show ComposableArrows FinPtd.{w} 2 from
        P.app _ h.simplex).map' 1 2) = ComposableArrows.mk₁ (arrowBelow P f) := by
      refine Eq.trans ?_ (mk₁_arrowBelow P f).symm
      rw [← h.d₀, δ_naturality_apply]
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact congrArg (fun F : ComposableArrows FinPtd.{w} 1 =>
      extendScalars (pushScalars F.hom fun i => c i)) hf

end Edges

variable {x y : ((truncation 2).obj F).HomotopyCategory}

/-- **Multiplication by scalars** at the positions of an object. -/
def scalarMap (x : ((truncation 2).obj F).HomotopyCategory)
    (c : Fin ((indexFunctor P).obj x).card → K) : x ⟶ x :=
  HomotopyCategory.homMk (S.scaleEdge (Edge.id x.as.as) (extendScalars c)).toTruncated

/-- Multiplication by scalars commutes with the class of an edge. -/
theorem scalarMap_homMk {v w : F _⦋0⦌} (f : Edge v w) (c) :
    S.scalarMap (HomotopyCategory.mk v) c ≫ HomotopyCategory.homMk f.toTruncated =
      HomotopyCategory.homMk f.toTruncated ≫ S.scalarMap (HomotopyCategory.mk w)
        (pushScalars ((indexFunctor P).map (HomotopyCategory.homMk f.toTruncated)) c) := by
  have h₁ := S.homMk_scaleEdge_comp (Edge.CompStruct.idComp f) (extendScalars c) 1
  have h₂ := S.homMk_scaleEdge_comp (Edge.CompStruct.compId f) 1
    (extendScalars (pushScalars (arrowBelow P f) c))
  rw [scaleEdge_one] at h₁ h₂
  rw [indexFunctor_map]
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  refine congrArg (fun e => HomotopyCategory.homMk (S.scaleEdge f e).toTruncated) ?_
  have e : ∀ {p q : ℕ} (f : Fin p → Option (Fin q)),
      extendScalars (pushScalars f fun i => (1 : ℕ → K) i) = 1 := fun f =>
    (congrArg extendScalars (pushScalars_one f)).trans (funext extendScalars_one)
  rw [mul_one, e, one_mul]
  exact congrArg (fun e => extendScalars (pushScalars _ e)) (funext (extendScalars_val c))

/-- **Multiplication by scalars commutes with all maps.** -/
theorem scalarMap_comp (f : x ⟶ y) (c) : S.scalarMap x c ≫ f =
    f ≫ S.scalarMap y (pushScalars ((indexFunctor P).map f) c) := by
  let M : MorphismProperty ((truncation 2).obj F).HomotopyCategory := fun x y f =>
    ∀ c, S.scalarMap x c ≫ f = f ≫ S.scalarMap y (pushScalars ((indexFunctor P).map f) c)
  have : M.IsMultiplicative :=
    { id_mem := fun x c => by
        rw [Category.comp_id, Category.id_comp, (indexFunctor P).map_id]
        exact congrArg (S.scalarMap x) (pushScalars_some c).symm
      comp_mem := fun f g hf hg c => by
        rw [← Category.assoc, hf, Category.assoc, hg, Category.assoc, (indexFunctor P).map_comp]
        exact congrArg (fun c => f ≫ g ≫ S.scalarMap _ c) (pushScalars_bind _ _ c).symm }
  have h : M = ⊤ := HomotopyCategory.morphismProperty_eq_top fun e =>
    S.scalarMap_homMk (Edge.ofTruncated e)
  exact (h.symm.le f trivial : M f) c

/-- Multiplication by one. -/
theorem scalarMap_one (x : ((truncation 2).obj F).HomotopyCategory) : S.scalarMap x 1 = 𝟙 x := by
  refine Eq.trans ?_ (HomotopyCategory.homMk_id x.as.as)
  refine congrArg (fun e : Edge x.as.as x.as.as => HomotopyCategory.homMk e.toTruncated) ?_
  rw [show extendScalars (1 : Fin ((indexFunctor P).obj x).card → K) = 1 from
    funext extendScalars_one]
  exact S.scaleEdge_one _

/-- Degenerate edges keep scalars. -/
theorem pushScalars_arrowBelow_id (v : F _⦋0⦌)
    (c : Fin (FinPtd.card.{w} (nerveEquiv (P.app _ v))) → K) :
    pushScalars (arrowBelow P (Edge.id v)) (fun i => extendScalars c i) = c := by
  rw [arrowBelow_id]
  exact (congrArg (pushScalars _) (funext (extendScalars_val c))).trans (pushScalars_some c)

/-- Multiples of multiples. -/
theorem scalarMap_mul (x : ((truncation 2).obj F).HomotopyCategory) (c d) :
    S.scalarMap x c ≫ S.scalarMap x d = S.scalarMap x (c * d) := by
  refine (S.homMk_scaleEdge_comp (Edge.CompStruct.idComp (Edge.id x.as.as)) _ _).trans ?_
  refine congrArg (fun e => HomotopyCategory.homMk (S.scaleEdge (Edge.id x.as.as) e).toTruncated) ?_
  exact (congrArg (fun e => extendScalars e * extendScalars d)
    (pushScalars_arrowBelow_id x.as.as c)).trans (funext (extendScalars_mul c d)).symm

/-- Multiplication by scalars lies over the identity of any base that keeps multiples. -/
theorem indexFunctor_map_scalarMap {O : Type w} [Category.{0} O] (Q : F ⟶ nerve O)
    (hQ : ∀ (e : F _⦋1⦌) (G : ComposableArrows (ScaledSet.{w} K) 1) (hG),
      Q.app _ (S.scale e G hG) = Q.app _ e)
    (x : ((truncation 2).obj F).HomotopyCategory) (c) :
    (indexFunctor Q).map (S.scalarMap x c) = 𝟙 _ := by
  refine (indexFunctor_map Q _).trans (Eq.trans ?_ (arrowBelow_id (p := Q) x.as.as))
  exact congrArg nerve.homEquiv (Edge.ext (hQ _ _ _))

/-- **Multiples in a fibre.** -/
def onFibre (s : (nerve FinPtd.{w}) _⦋0⦌) : Scaling K ((fibre P s).ι ≫ P) where
  scale {d} x G hG := ⟨S.scale x.1 G hG, (congrArg (· ∈ (Subcomplex.ofSimplex s).obj d)
    (S.app_scale x.1 G hG)).mpr x.2⟩
  app_scale x G hG := S.app_scale x.1 G hG
  map_scale θ x G hG := Subtype.ext (S.map_scale θ x.1 G hG)
  scale_eq_self x G hG h := Subtype.ext (S.scale_eq_self x.1 G hG h)

/-- **Multiplication by a scalar commutes with all maps of a fibre.** -/
theorem onFibre_scalarMap_comp {s : (nerve FinPtd.{w}) _⦋0⦌}
    {x y : ((truncation 2).obj (fibre P s : SSet.{w})).HomotopyCategory} (f : x ⟶ y) (c : K) :
    (S.onFibre s).scalarMap x (fun _ => c) ≫ f = f ≫ (S.onFibre s).scalarMap y fun _ => c := by
  have key : ∀ {G : ((truncation 2).obj (fibre P s : SSet.{w})).HomotopyCategory ⥤ FinPtd.{w}},
      G = (Functor.const _).obj (nerveEquiv s) →
        pushScalars (G.map f) (fun _ => c) = fun _ => c := by
    rintro _ rfl
    exact pushScalars_some _
  exact ((S.onFibre s).scalarMap_comp f _).trans (congrArg (f ≫ (S.onFibre s).scalarMap y ·)
    (key ((mapHomotopyCategory_comp_indexFunctor P _).symm.trans (indexFunctor_fibre P s))))

/-! ### Maps of families -/

variable {F' : SSet.{w}} {P' : F' ⟶ nerve FinPtd.{w}} (S' : Scaling K P')

/-- **Maps of families that keep multiples** keep multiplication by scalars. -/
theorem map_scalarMap {φ : F ⟶ F'} (hφ : φ ≫ P' = P)
    (h : ∀ (e : F _⦋1⦌) (G : ComposableArrows (ScaledSet.{w} K) 1) (hG) (hG'),
      φ.app _ (S.scale e G hG) = S'.scale (φ.app _ e) G hG')
    (x : ((truncation 2).obj F).HomotopyCategory) {c : Fin ((indexFunctor P).obj x).card → K}
    {c' : Fin ((indexFunctor P').obj ((mapHomotopyCategory ((truncation 2).map φ)).obj x)).card → K}
    (hc : extendScalars c = extendScalars c') :
    (mapHomotopyCategory ((truncation 2).map φ)).map (S.scalarMap x c) = S'.scalarMap _ c' := by
  refine congrArg (fun e : Edge (φ.app _ x.as.as) (φ.app _ x.as.as) =>
    HomotopyCategory.homMk e.toTruncated)
      (a₁ := (S.scaleEdge (Edge.id x.as.as) (extendScalars c)).map φ) (Edge.ext ?_)
  have e : φ.app _ (Edge.id x.as.as).edge = (Edge.id (φ.app _ x.as.as)).edge :=
    (σ_naturality_apply φ 0 x.as.as)
  refine (h _ _ (edgeScalars_forget _ _) ?_).trans (S'.scale_congr (edgeScalars_forget _ _) e ?_)
  · subst hφ
    exact edgeScalars_forget _ _
  · subst hφ
    exact congrArg₂ edgeScalars (congrArg (P'.app _) e) hc

/-- Multiplication by scalars in a fibre is that of the family. -/
theorem map_fibre_scalarMap {s : (nerve FinPtd.{w}) _⦋0⦌}
    (x : ((truncation 2).obj (fibre P s : SSet.{w})).HomotopyCategory) (c) :
    (mapHomotopyCategory ((truncation 2).map (fibre P s).ι)).map ((S.onFibre s).scalarMap x c) =
      S.scalarMap ((mapHomotopyCategory ((truncation 2).map (fibre P s).ι)).obj x) c :=
  (S.onFibre s).map_scalarMap S rfl (fun _ _ _ _ => rfl) x rfl

end Scaling

end SatakeTheory

end
