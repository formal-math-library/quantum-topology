import Canon.Lemmas.CobordismProgram.HalfDualizable.OneObject
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.ClosedCellsStrict
import Canon.StandardForms.AnySize.RightAdjointArrow

/-!
# The identity arrow of an object is right adjoint to itself, in any universe

An object of a 2-uple simplicial space gives a map from its degenerate cells, once for each
labelling of the vertices by the two ends.  Such a family of maps takes adjoint pairs to adjoint
pairs, and among degenerate cells the degenerate arrow is adjoint to itself.

## Main results

* `StandardForms.AnySize.isAdjointPair_of_labelFamily`
* `StandardForms.AnySize.isRightAdjointArrow_idHom`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismProgram (levelRelabel hom_truncIndex_ext)

noncomputable section

namespace StandardForms.AnySize

section Family

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{w})}
  (φ : ∀ k : SimplexCategory, (Fin (k.len + 1) → Fin 2) → (Y.obj (op k) ⟶ Y'.obj (op k)))

/-- **A family of maps indexed by labellings takes adjoint pairs to adjoint pairs.** -/
theorem isAdjointPair_of_labelFamily
    (hφ : ∀ {k k' : SimplexCategory} (θ : k' ⟶ k) (t : Fin (k.len + 1) → Fin 2),
      φ k t ≫ Y'.map θ.op = Y.map θ.op ≫ φ k' (t ∘ θ.toOrderHom))
    {l r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌} (h : AdmitsAdjoints.IsAdjointPair Y l r) :
    AdmitsAdjoints.IsAdjointPair Y' (((φ ⦋1⦌ ![0, 1]).app (op ⦋0⦌)).app (op ⦋0⦌) l)
      (((φ ⦋1⦌ ![1, 0]).app (op ⦋0⦌)).app (op ⦋0⦌) r) := by
  obtain ⟨ω, hω, ⟨e, he, hes, het⟩, e', he', hes', het'⟩ := h
  let v : Fin 5 → Fin 2 := ![1, 0, 1, 0, 1]
  let ω' : ((Y' _⦋4⦌) _⦋0⦌) _⦋0⦌ := ((φ ⦋4⦌ v).app (op ⦋0⦌)).app (op ⦋0⦌) ω
  have hedge : ∀ i j : Fin 5, i ≤ j → edgeOf Y' ω' i j =
      ((φ ⦋1⦌ ![v i, v j]).app (op ⦋0⦌)).app (op ⦋0⦌) (edgeOf Y ω i j) := by
    intro i j hij
    refine (congrArg (fun f : Y.obj (op ⦋4⦌) ⟶ _ => (f.app (op ⦋0⦌)).app (op ⦋0⦌) ω)
      (hφ _ v)).trans ?_
    refine congrArg (fun t => ((φ ⦋1⦌ t).app (op ⦋0⦌)).app (op ⦋0⦌) (edgeOf Y ω i j)) ?_
    refine funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩)
    show v (i ⊔ j) = v j
    rw [sup_eq_right.2 hij]
  have htri : ∀ a b c : Fin 5, a ≤ b → b ≤ c → triangleOf Y' ω' a b c =
      ((φ ⦋2⦌ ![v a, v b, v c]).app (op ⦋0⦌)).app (op ⦋0⦌) (triangleOf Y ω a b c) := by
    intro a b c hab hbc
    refine (congrArg (fun f : Y.obj (op ⦋4⦌) ⟶ _ => (f.app (op ⦋0⦌)).app (op ⦋0⦌) ω)
      (hφ _ v)).trans ?_
    refine congrArg (fun t => ((φ ⦋2⦌ t).app (op ⦋0⦌)).app (op ⦋0⦌) (triangleOf Y ω a b c)) ?_
    refine funext fun i => ?_
    fin_cases i
    · rfl
    · show v (a ⊔ b) = v b
      rw [sup_eq_right.2 hab]
    · show v (a ⊔ b ⊔ c) = v c
      rw [sup_eq_right.2 hab, sup_eq_right.2 hbc]
  -- a face of the image of an arrow between triangles
  have hδ : ∀ (u : HoArrow (Y _⦋2⦌)) (t : Fin 3 → Fin 2) (i : Fin 3) (s : Fin 2 → Fin 2),
      (∀ j, t (i.succAbove j) = s j) →
      (u.map (φ ⦋2⦌ t)).map (Y'.δ i) = (u.map (Y.δ i)).map (φ ⦋1⦌ s) := by
    intro u t i s hs
    obtain rfl : s = t ∘ (SimplexCategory.δ i).toOrderHom := funext fun j => (hs j).symm
    rw [HoArrow.map_map, HoArrow.map_map]
    exact congrArg (fun f => u.map f) (hφ (SimplexCategory.δ i) t)
  refine ⟨ω', (unitCounitCell_iff_adjunctionArrows _).2 ?_,
    ⟨e.map (φ ⦋1⦌ ![0, 1]), he.map _, (HoArrow.src_map _ _).trans (congrArg _ hes),
      (HoArrow.tgt_map _ _).trans ((congrArg _ het).trans (hedge 1 2 (by decide)).symm)⟩,
    ⟨e'.map (φ ⦋1⦌ ![1, 0]), he'.map _, (HoArrow.src_map _ _).trans (congrArg _ hes'),
      (HoArrow.tgt_map _ _).trans ((congrArg _ het').trans (hedge 2 3 (by decide)).symm)⟩⟩
  obtain ⟨A, B, C, D, T, T', hAs, hAt, hBs, hBt, hCs, hCt, hDs, hDt, hTs, hTt, hT, hT', hA, hB,
    hC, hD, hu, hc, ⟨z, hz, hz'⟩, ⟨w, hw, hw'⟩⟩ := (unitCounitCell_iff_adjunctionArrows ω).1 hω
  rw [htri 3 3 4 le_rfl (by decide), htri 1 3 4 (by decide) (by decide),
    htri 1 2 4 (by decide) (by decide), htri 1 2 2 (by decide) le_rfl,
    htri 0 1 1 (by decide) le_rfl, htri 0 1 3 (by decide) (by decide),
    htri 0 2 3 (by decide) (by decide), htri 2 2 3 le_rfl (by decide),
    htri 0 1 2 (by decide) (by decide), htri 2 3 4 (by decide) (by decide),
    hedge 3 4 (by decide), hedge 1 2 (by decide), hedge 0 1 (by decide), hedge 2 3 (by decide)]
  refine ⟨A.map (φ ⦋2⦌ ![0, 0, 1]), B.map (φ ⦋2⦌ ![0, 1, 1]), C.map (φ ⦋2⦌ ![1, 0, 0]),
    D.map (φ ⦋2⦌ ![1, 1, 0]), T.map (φ ⦋2⦌ ![1, 0, 1]), T'.map (φ ⦋2⦌ ![1, 0, 1]),
    congrArg _ hAs, congrArg _ hAt, congrArg _ hBs, congrArg _ hBt, congrArg _ hCs,
    congrArg _ hCt, congrArg _ hDs, congrArg _ hDt, congrArg _ hTs, congrArg _ hTt,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨z.map (φ ⦋1⦌ ![0, 1]), ?_, ?_⟩,
    ⟨w.map (φ ⦋1⦌ ![1, 0]), ?_, ?_⟩⟩
  · have := hT.map (φ ⦋2⦌ ![1, 0, 1])
    rwa [HoArrow.map_id_arrow] at this
  · have := hT'.map (φ ⦋2⦌ ![1, 0, 1])
    rwa [HoArrow.map_id_arrow] at this
  · rw [hδ A _ 0 ![0, 1] (by decide), hA, HoArrow.map_id_arrow]; rfl
  · rw [hδ B _ 2 ![0, 1] (by decide), hB, HoArrow.map_id_arrow]; rfl
  · rw [hδ C _ 2 ![1, 0] (by decide), hC, HoArrow.map_id_arrow]; rfl
  · rw [hδ D _ 0 ![1, 0] (by decide), hD, HoArrow.map_id_arrow]; rfl
  · rw [hδ T' _ 0 ![0, 1] (by decide), hδ C _ 0 ![0, 0] (by decide),
      hδ A _ 2 ![0, 0] (by decide)]
    have e1 : ((T'.map (Y.δ 0)).map (φ ⦋1⦌ ![0, 1])).map (Y'.δ 1) =
        ((T'.map (Y.δ 0)).map (Y.δ 1)).map (φ ⦋0⦌ ![0]) := by
      rw [HoArrow.map_map (φ ⦋1⦌ ![0, 1]), HoArrow.map_map (Y.δ 1)]
      refine congrArg (fun f => (T'.map (Y.δ 0)).map f)
        ((hφ (SimplexCategory.δ 1) ![0, 1]).trans (congrArg (fun t => Y.δ 1 ≫ φ ⦋0⦌ t) ?_))
      exact funext fun j => by fin_cases j; rfl
    have e2 : (((T'.map (Y.δ 0)).map (Y.δ 1)).map (φ ⦋0⦌ ![0])).map (Y'.σ 0) =
        (((T'.map (Y.δ 0)).map (Y.δ 1)).map (Y.σ 0)).map (φ ⦋1⦌ ![0, 0]) := by
      rw [HoArrow.map_map (φ ⦋0⦌ ![0]), HoArrow.map_map (Y.σ 0)]
      refine congrArg (fun f => ((T'.map (Y.δ 0)).map (Y.δ 1)).map f)
        ((hφ (SimplexCategory.σ 0) ![0]).trans (congrArg (fun t => Y.σ 0 ≫ φ ⦋1⦌ t) ?_))
      exact funext fun j => by fin_cases j <;> rfl
    rw [e1, e2]
    exact hu.map _
  · rw [hδ T' _ 1 ![1, 1] (by decide), hδ D _ 2 ![1, 1] (by decide),
      hδ B _ 0 ![1, 1] (by decide)]
    exact hc.map _
  · rw [hδ A _ 1 ![0, 1] (by decide), hδ B _ 1 ![0, 1] (by decide)]
    exact hz.map _
  · rw [hδ T _ 0 ![0, 1] (by decide)]
    have := hz'.map (φ ⦋1⦌ ![0, 1])
    rwa [HoArrow.map_id_arrow] at this
  · rw [hδ C _ 1 ![1, 0] (by decide), hδ D _ 1 ![1, 0] (by decide)]
    exact hw.map _
  · rw [hδ T' _ 2 ![1, 0] (by decide)]
    have := hw'.map (φ ⦋1⦌ ![1, 0])
    rwa [HoArrow.map_id_arrow] at this

end Family

section Relabel

variable (X : NUpleSimplicialSpace.{w} 2) {ι : Type w} (x : ι → X.Obj) (h : ∀ p q, x p = x q)

/-- A constant labelling by `t`. -/
def constLabels {k : SimplexCategory} (t : Fin (k.len + 1) → ι) :
    (vertexPower.obj (op k)).obj ((SimplicialObject.const (Type w)).obj ι) ⟶
      (vertexPower.obj (op k)).obj ((SimplicialObject.const (Type w)).obj ι) where
  app _ := ↾fun _ => t
  naturality _ _ _ := rfl

include h in
/-- Replacing the labels keeps the labelled points, when all objects of the family coincide. -/
theorem constLabels_condition {k : SimplexCategory} (t : Fin (k.len + 1) → ι)
    (b : (Fin 1 → SimplexCategory)ᵒᵖ) :
    (((vertexPowers 1).map (labelPoints X x)).app (op k)).app b ≫ 𝟙 _ =
      constLabels t ≫ (((vertexPowers 1).map (labelPoints X x)).app (op k)).app b := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => funext fun v => ?_)
  change (X.obj _).map _ ((X.map _).app _ (x (s v))) = (X.obj _).map _ ((X.map _).app _ (x (t v)))
  rw [h (s v) (t v)]

/-- When all objects of the family coincide, the labels of the vertices can be replaced by any
others, keeping the point and the paths. -/
def relabelObjects (k : SimplexCategory) (t : Fin (k.len + 1) → ι) :
    (onObjects X x).obj (op k) ⟶ (onObjects X x).obj (op k) where
  app b := hoPullback.map (𝟙 _) (constLabels t) (𝟙 _) (by simp) (constLabels_condition X x h t _)
  naturality b b' θ := by
    dsimp only [onObjects, hoPullbackFunctor, Functor.curry_obj_obj_map, Functor.comp_obj,
      Functor.comp_map, Functor.whiskeringLeft_obj_obj]
    erw [hoPullback.map_comp, hoPullback.map_comp]
    congr 1

/-- Relabelling commutes with the simplicial operators. -/
theorem relabelObjects_comp_map {k k' : SimplexCategory} (θ : k' ⟶ k)
    (t : Fin (k.len + 1) → ι) :
    relabelObjects X x h k t ≫ (onObjects X x).map θ.op =
      (onObjects X x).map θ.op ≫ relabelObjects X x h k' (t ∘ θ.toOrderHom) := by
  refine NatTrans.ext (funext fun b => ?_)
  dsimp only [relabelObjects, onObjects, hoPullbackFunctor, Functor.curry_obj_map_app,
    Functor.comp_obj, Functor.comp_map, Functor.whiskeringLeft_obj_obj,
    Functor.whiskeringLeft_obj_map,
    Functor.whiskerLeft_app, NatTrans.comp_app]
  erw [hoPullback.map_comp, hoPullback.map_comp]
  congr 1

end Relabel

/-! ### The identity arrow -/

/-- An arrow with constant paths, with labelled ends, is the point on the arrow with the labels
and constant paths. -/
theorem labelledArrow_of_vertex (X : NUpleSimplicialSpace.{w} 2) {ι : Type w}
    (x : ι → ((truncation 1 1).obj X).Obj) (i j : ι)
    (f : (((truncation 1 1).obj X).homSpace (x i) (x j)).Obj) {c} {y} {h}
    (hf : f = hoPullback.vertex c y h) (h') :
    labelledArrow X x i j f = hoPullback.vertex ((X.map (levelRelabel ⦋1⦌).op).app (op ⦋0⦌) c)
      (fun v => ![i, j] v) h' := by
  subst hf
  unfold labelledArrow
  exact hoPullback.map_app_vertex _ _ _ _ _ c y h rfl rfl h'

/-- The comparison map of a commuting square takes a vertex to the vertex of its two images. -/
theorem hoPullback_lift_app {W X Y Z : SSet.{w}} {f : X ⟶ Z} {g : Y ⟶ Z} {a : W ⟶ X}
    {b : W ⟶ Y} (h : a ≫ f = b ≫ g) (v : W _⦋0⦌) :
    (hoPullback.lift h).app (op ⦋0⦌) v = hoPullback.vertex (a.app (op ⦋0⦌) v) (b.app (op ⦋0⦌) v)
      (congrArg (fun φ : W ⟶ Z => φ.app (op ⦋0⦌) v) h) :=
  hoPullback.lift_app_eq_vertex h v rfl rfl _

section Identity

variable (X : NUpleSimplicialSpace.{w} 2)

/-- The point of the level `(k, 0)` degenerate on an object. -/
abbrev degenerateLevelPoint (o : X.Obj) (k : SimplexCategory) :
    ((((splitFirst 1).obj X).obj (op k)).obj (op fun _ : Fin 1 => ⦋0⦌)) _⦋0⦌ :=
  (X.map (toZero ((consFunctor 1).obj (k, zeroIndex 1))).op).app (op ⦋0⦌) o

/-- A point degenerate on an object restricts to one. -/
theorem map_toZero_point {K K' : Fin 2 → SimplexCategory} (φ : K' ⟶ K) (o : X.Obj) :
    (X.map φ.op).app (op ⦋0⦌) ((X.map (toZero K).op).app (op ⦋0⦌) o) =
      (X.map (toZero K').op).app (op ⦋0⦌) o := by
  rw [← hom_zeroIndex_ext (φ ≫ toZero K) (toZero K'), mapOp_comp]
  rfl

variable {ι : Type w} {x : ι → X.Obj} {o : X.Obj} (hx : ∀ p, x p = o)

include hx in
/-- The degenerate points satisfy the condition of a point with constant paths, for every
labelling. -/
theorem degenerateLevelPoint_condition (k : SimplexCategory) (t : Fin (k.len + 1) → ι) :
    ((((vertexMaps 1).app ((splitFirst 1).obj X)).app (op k)).app
        (op fun _ : Fin 1 => ⦋0⦌)).app (op ⦋0⦌) (degenerateLevelPoint X o k) =
      ((((vertexPowers 1).map (labelPoints X x)).app (op k)).app
        (op fun _ : Fin 1 => ⦋0⦌)).app (op ⦋0⦌) t := by
  refine funext fun v => ?_
  have hx' := hx (t v)
  change (X.map ((consFunctor 1).map _).op).app (op ⦋0⦌) _ =
    (X.obj _).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op ((X.map _).app (op ⦋0⦌) (x (t v)))
  rw [hx', show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _, op_id,
    CategoryTheory.Functor.map_id]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (mapOp_comp X _ _).symm (op ⦋0⦌))
    o).trans ?_
  exact congrArg (fun f => (X.map (Quiver.Hom.op f)).app (op ⦋0⦌) o) (hom_zeroIndex_ext _ _)

/-- A labelled copy of the object: the point with constant path. -/
def labelledPoint (i : ι) : (((onObjects X x) _⦋0⦌) _⦋0⦌) _⦋0⦌ :=
  hoPullback.vertex (degenerateLevelPoint X o ⦋0⦌) ((fun _ => i : Fin 1 → ι) :)
    (degenerateLevelPoint_condition X hx ⦋0⦌ (fun _ => i))

/-- The relabelled degenerate arrow on one of the copies. -/
theorem relabelObjects_degenerateSimplex (i : ι) (t : Fin 2 → ι) :
    ((relabelObjects X x (fun p q => (hx p).trans (hx q).symm) ⦋1⦌ t).app (op ⦋0⦌)).app (op ⦋0⦌)
        (degenerateSimplex (onObjects X x) 1 (labelledPoint X hx i)) =
      hoPullback.vertex (degenerateLevelPoint X o ⦋1⦌) t
        (degenerateLevelPoint_condition X hx ⦋1⦌ t) := by
  have e : degenerateSimplex (onObjects X x) 1 (labelledPoint X hx i) =
      hoPullback.vertex (degenerateLevelPoint X o ⦋1⦌) ((fun _ => i : Fin 2 → ι) :)
        (degenerateLevelPoint_condition X hx ⦋1⦌ (fun _ => i)) := by
    refine hoPullbackFunctor.map_app_vertex _ _ _ _ ?_ rfl _
    show (((((splitFirst 1).obj X).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app
      (op fun _ : Fin 1 => ⦋0⦌)) ≫ (((splitFirst 1).obj X).obj (op ⦋1⦌)).map
        (𝟙 (op fun _ : Fin 1 => ⦋0⦌))).app (op ⦋0⦌) (degenerateLevelPoint X o ⦋0⦌) = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact map_toZero_point X ((consFunctor 1).map
      ((SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, 𝟙 _) :
        ((⦋1⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋0⦌, zeroIndex 1))) o
  rw [e]
  refine hoPullback.map_app_vertex (𝟙 _) (constLabels t) (𝟙 _) (by simp)
    (constLabels_condition X x (fun p q => (hx p).trans (hx q).symm) t _) _ _ _ rfl rfl _

variable (a : ((truncation 1 1).obj X).Obj)

/-- The identity arrow with labelled ends is the degenerate point with the two labels. -/
theorem labelledArrow_idHom (i j : ULift.{w} (Fin 2))
    (hz : ∀ p, ofTruncObj X (pairFamily a a p) = ofTruncObj X a)
    (f : (((truncation 1 1).obj X).homSpace (pairFamily a a i) (pairFamily a a j)).Obj)
    (hf : HEq f (((truncation 1 1).obj X).idHom a)) :
    labelledArrow X (pairFamily a a) i j f =
      hoPullback.vertex (degenerateLevelPoint X (ofTruncObj X a) ⦋1⦌)
        ((![i, j] : Fin 2 → ULift.{w} (Fin 2)) :)
        (degenerateLevelPoint_condition X hz ⦋1⦌ ![i, j]) := by
  -- the arrow under the identity is the degenerate one on the object
  have hc : (X.map (levelRelabel ⦋1⦌).op).app (op ⦋0⦌)
      ((((truncation 1 1).obj X).curry.σ 0).app (op (zeroIndex 0)) |>.app (op ⦋0⦌)
        ((((truncation 1 1).obj X).objPoint a).app (op (zeroIndex 0)) |>.app (op ⦋0⦌)
          (SSet.yonedaEquiv (𝟙 Δ[0])))) = degenerateLevelPoint X (ofTruncObj X a) ⦋1⦌ := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    erw [SSet.yonedaEquiv_const]
    show ((X.map ((appendZeroFunctor 1 1).map
        (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).op ≫
        X.map ((appendZeroFunctor 1 1).map ((consFunctor 0).map ((SimplexCategory.σ 0, 𝟙 _) :
          ((⦋1⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
            (⦋0⦌, zeroIndex 0)))).op) ≫ X.map (levelRelabel ⦋1⦌).op).app (op ⦋0⦌) a = _
    rw [← mapOp_comp, ← mapOp_comp]
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (mapOp_comp X _ _)
      (op ⦋0⦌)) a)
    exact congrArg (fun t => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌) a) (hom_truncIndex_ext _ _)
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  fin_cases i <;> fin_cases j <;> cases eq_of_heq hf <;>
    refine (labelledArrow_of_vertex X _ _ _ _
      (hoPullback_lift_app _ (SSet.yonedaEquiv (𝟙 Δ[0]))) ?_).trans
      (hoPullback.vertex_congr _ hc rfl) <;>
    exact hc.symm ▸ degenerateLevelPoint_condition X hz ⦋1⦌ ![_, _]

/-- **The identity arrow of an object is right adjoint to itself**, between two copies of the
object. -/
theorem isRightAdjointArrow_idHom :
    IsRightAdjointArrow X (((truncation 1 1).obj X).idHom a)
      (((truncation 1 1).obj X).idHom a) := by
  have hz : ∀ p, ofTruncObj X (pairFamily a a p) = ofTruncObj X a := fun ⟨p⟩ =>
    congrArg _ (by fin_cases p <;> rfl)
  have hz' : ∀ p q, ofTruncObj X (pairFamily a a p) = ofTruncObj X (pairFamily a a q) :=
    fun p q => (hz p).trans (hz q).symm
  let φ : ∀ k : SimplexCategory, (Fin (k.len + 1) → Fin 2) →
      ((onObjects X fun p => ofTruncObj X (pairFamily a a p)).obj (op k) ⟶
        (onObjects X fun p => ofTruncObj X (pairFamily a a p)).obj (op k)) :=
    fun k t => relabelObjects X _ hz' k (ULift.up ∘ t)
  have e : ∀ i j : Fin 2, ULift.up ∘ ![i, j] = (![⟨i⟩, ⟨j⟩] : Fin 2 → ULift.{w} (Fin 2)) :=
    fun i j => funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  unfold IsRightAdjointArrow
  rw [labelledArrow_idHom X a ⟨0⟩ ⟨1⟩ hz _ HEq.rfl, labelledArrow_idHom X a ⟨1⟩ ⟨0⟩ hz _ HEq.rfl,
    ← relabelObjects_degenerateSimplex X hz ⟨0⟩ ![⟨0⟩, ⟨1⟩],
    ← relabelObjects_degenerateSimplex X hz ⟨0⟩ ![⟨1⟩, ⟨0⟩], ← e, ← e]
  exact isAdjointPair_of_labelFamily φ (fun θ t => relabelObjects_comp_map X _ hz' θ (ULift.up ∘ t))
    (exists_simplex_edges_degenerateSimplex _ _ (unitCounitCell_degenerateSimplex _) 1 2 2 3)

end Identity

end StandardForms.AnySize
