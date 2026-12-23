import Canon.Other.Proofs.Lemmas.Category.SliceCocartesian
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.CellularColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.TensoringMaps
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.Trimming
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.PathFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.PathLift
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceTriangle

/-!
# Tensoring an algebra over a multi-simplex on the left

In a monoidal quasicategory an algebra on the cellular maps into a multi-simplex gives, with an
object `x`, one whose bar construction is the tensor product of `x` with the trimmed bar
construction of the first: its value at a map is pulled back from the trimmed map, with a cell for
`x` put first if the map has a vertex over the first vertex.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd lift_fst_assoc lift_snd_assoc
  whiskerRight_fst whiskerRight_fst_assoc whiskerRight_snd)

universe u

namespace SSet

variable {A X Y : SSet.{u}}

/-- An edge of a product of two is an equivalence if both its components are. -/
theorem isEquivalenceEdge_prod {e : (X ⊗ Y) _⦋1⦌}
    (h₁ : IsEquivalenceEdge_o (Edge.mk' ((fst X Y).app _ e)))
    (h₂ : IsEquivalenceEdge_o (Edge.mk' ((snd X Y).app _ e))) :
    IsEquivalenceEdge_o (Edge.mk' e) := by
  refine (isEquivalenceEdge_iff_of_bijective bijective_boolProj e).2 fun i ↦ ?_
  cases i
  exacts [h₂, h₁]

/-- Maps into a product of two are equivalent if both their components are. -/
theorem AreEquivalentMaps.prod {p q : A ⟶ X ⊗ Y}
    (h₁ : AreEquivalentMaps (p ≫ fst X Y) (q ≫ fst X Y))
    (h₂ : AreEquivalentMaps (p ≫ snd X Y) (q ≫ snd X Y)) : AreEquivalentMaps p q := by
  let r : X ⊗ Y ⟶ ∏ᶜ fun i : Bool ↦ Bool.rec Y X i :=
    Pi.lift fun i ↦ (Bool.rec (snd X Y) (fst X Y) i : X ⊗ Y ⟶ Bool.rec Y X i)
  have : IsIso r := ⟨lift (Pi.π _ true) (Pi.π _ false),
    CartesianMonoidalCategory.hom_ext _ _ (by simp [r]) (by simp [r]),
    Pi.hom_ext _ _ fun i ↦ by cases i <;> simp [r]⟩
  refine .of_postcomp (isCategoricalEquivalence_of_isIso r) (.pi fun i ↦ ?_)
  cases i
  · simpa [r] using h₂
  · simpa [r] using h₁

end SSet

namespace Canon

open MultiSimplex EnMonoidalQuasicategory

noncomputable section

variable {C : EnMonoidalQuasicategory.{u} 1} {k : MultiSimplex 1}

namespace MultiSimplex

variable (k) in
/-- Trimming, on the cellular maps into `k`. -/
def trimCell : CellularOver k ⥤ CellularOver k :=
  ObjectProperty.lift _ ((cellularOver k).ι ⋙ trim k) fun β ↦ isCellular_trimHom β.obj β.property

/-- The collapse, on the cellular maps into `k`. -/
def trimCellUnit (β : CellularOver k) : β ⟶ (trimCell k).obj β :=
  ObjectProperty.homMk ((trimUnit k).app β.obj)

variable (k) in
/-- The bar index among the cellular maps into `k`. -/
abbrev barCellular : (BarIndex (endsMap k))ᵒᵖ ⥤ (CellularOver k)ᵒᵖ :=
  (barInclusion (endsMap k)).op

/-- The first cell of the trimmed map with the cells put first and the interval of all others. -/
def consEnds : (Functor.const _).obj (box (twoIn (0 : Fin 1))) ⟶
    barInclusion (endsMap k) ⋙ (cellularOver k).ι ⋙ consTrim k where
  app β := fun j ↦ SimplexCategory.Hom.mk
    ⟨fun v ↦ ⟨if (v : ℕ) = 0 then 0 else if (v : ℕ) = 1 then headCount β.obj.obj else
        (β.obj.obj.left 0).len - (zeroCount β.obj.obj - 1) + headCount β.obj.obj, by
      show _ < (β.obj.obj.left 0).len - (zeroCount β.obj.obj - 1) + headCount β.obj.obj + 1
      split_ifs <;> omega⟩,
    fun v w h ↦ Fin.mk_le_mk.2 (by
      have := Fin.le_def.1 h
      split_ifs <;> omega)⟩
  naturality β β' f := by
    refine (Category.id_comp _).trans (funext fun j ↦ SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun v ↦ Fin.ext ?_)))
    obtain rfl := Subsingleton.elim j 0
    let g : β.obj.obj ⟶ β'.obj.obj := f.hom.1
    have hact := isActive_trimLeft (g := g) f.hom.2 0
    have hz := zeroCount_pos (isActive_hom_barIndex β)
    have hz' := zeroCount_pos (isActive_hom_barIndex β')
    have h3 : (v : ℕ) < 3 := v.2.trans_eq (by simp [twoIn])
    obtain ⟨v, hv⟩ := v
    match v with
    | 0 => exact (consLeft_apply_lt g (show 0 < headCount β.obj.obj by
        simp only [headCount]; omega)).symm
    | 1 =>
      refine Eq.trans ?_
        (consLeft_apply g (v := 0) (show _ = 0 + _ from (Nat.zero_add _).symm)).symm
      rw [hact.1]
      exact (Nat.zero_add _).symm
    | 2 =>
      refine Eq.trans ?_ (consLeft_apply g (v := Fin.last _) rfl).symm
      rw [hact.2]
      rfl
    | v + 3 => exact absurd h3 (by simp)

theorem consEnds_apply (β : BarIndex (endsMap k))
    (v : Fin ((box (twoIn (0 : Fin 1)) 0).len + 1)) :
    ((consEnds.app β 0).toOrderHom v : ℕ) = if (v : ℕ) = 0 then 0 else if (v : ℕ) = 1 then
      headCount β.obj.obj else
        (β.obj.obj.left 0).len - (zeroCount β.obj.obj - 1) + headCount β.obj.obj :=
  rfl

end MultiSimplex

variable (C) in
/-- One factor of the underlying quasicategory for each cell put before a trimmed map. -/
abbrev headValues (β : Over k) : SSet.{u} :=
  ∏ᶜ fun _ : Fin (headCount β) ↦ C.underlying

variable (C) in
/-- The value at the trimmed map with the cells put first, mapped to that at the trimmed map. -/
abbrev consFst (β : Over k) : C.diagram.obj (op ((consTrim k).obj β)) ⟶
    C.diagram.obj (op ((trim k).obj β).left) :=
  C.diagram.map ((consIncl k).app β).op

variable (C) in
/-- The value at the trimmed map with the cells put first, mapped to those cells. -/
abbrev consSnd (β : Over k) : C.diagram.obj (op ((consTrim k).obj β)) ⟶ headValues C β :=
  Pi.lift fun q ↦ C.diagram.map (consCell q).op

instance (β : Over k) : SSet.Quasicategory (headValues C β) :=
  haveI : SSet.Quasicategory C.underlying := C.isQuasicategory _
  SSet.quasicategory_pi

instance (β : Over k) :
    SSet.Quasicategory (C.diagram.obj (op ((trim k).obj β).left) ⊗ headValues C β) :=
  SSet.quasicategory_of_bijective SSet.bijective_boolProj fun i ↦ by
    cases i
    exacts [inferInstance, C.isQuasicategory _]

/-- At the trimmed map with the cells put first the value is the product of that at the trimmed
map and a factor for each of these cells. -/
theorem isCategoricalEquivalence_consTrim (β : Over k) :
    SSet.IsCategoricalEquivalence_o (lift (consFst C β) (consSnd C β)) := by
  have : ∀ a, SSet.Quasicategory (C.diagram.obj a) := C.isQuasicategory
  let K : MultiSimplex 1 := (consTrim k).obj β
  let T : MultiSimplex 1 := ((trim k).obj β).left
  have hlen : (K 0).len = (T 0).len + headCount β := rfl
  let target : Cell K → (C.diagram.obj (op T) ⊗ headValues C β ⟶ C.underlying) := fun c ↦
    if h : (c 0 : ℕ) < headCount β then snd _ _ ≫ Pi.π _ ⟨c 0, h⟩
    else fst _ _ ≫ C.diagram.map (cellMap (k := T) fun i ↦ ⟨(c 0 : ℕ) - headCount β, by
      obtain rfl := Subsingleton.elim i 0
      have : (c 0 : ℕ) < (T 0).len + headCount β := (c 0).2
      omega⟩).op
  obtain ⟨g, hg⟩ := exists_lift_cells (C := C) (k := K) target
  have hhead : ∀ (c : Cell K) (h : (c 0 : ℕ) < headCount β),
      consCell (⟨c 0, h⟩ : Fin (headCount β)) = cellMap c := fun c h ↦
    funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v ↦ Fin.ext (by
      obtain rfl := Subsingleton.elim i 0
      refine Eq.trans ?_ (cellMap_apply c 0 v).symm
      show (v : ℕ) = (c 0 : ℕ) + v
      have : headCount β ≤ 1 := Nat.min_le_right _ _
      omega)))
  have hincl : ∀ (c : Cell K) (c' : Cell T), (c 0 : ℕ) = (c' 0 : ℕ) + headCount β →
      cellMap c' ≫ (consIncl k).app β = cellMap c := fun c c' e ↦
    funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v ↦ Fin.ext (by
      obtain rfl := Subsingleton.elim i 0
      refine Eq.trans ?_ (cellMap_apply c 0 v).symm
      show ((cellMap c' 0).toOrderHom v : ℕ) + headCount β = (c 0 : ℕ) + v
      rw [cellMap_apply]
      omega)))
  refine SSet.isCategoricalEquivalence_of_areEquivalentMaps g
    (areEquivalentMaps_of_cells fun c ↦ ?_) (.prod ?_ (.pi fun q ↦ ?_))
  · rw [Category.assoc, Category.id_comp]
    refine ((hg c).precomp _).trans ?_
    by_cases h : (c 0 : ℕ) < headCount β
    · simp only [target, dif_pos h]
      refine .of_eq ((lift_snd_assoc _ _ _).trans ((Pi.lift_π _ _).trans ?_))
      exact congrArg (fun d ↦ C.diagram.map d.op) (hhead c h)
    · simp only [target, dif_neg h]
      refine .of_eq ((lift_fst_assoc _ _ _).trans ((C.diagram.map_comp _ _).symm.trans ?_))
      refine congrArg (fun d ↦ C.diagram.map d.op) (hincl c _ ?_)
      exact (Nat.sub_add_cancel (Nat.not_lt.1 h)).symm
  · rw [Category.assoc, Category.id_comp, lift_fst]
    refine areEquivalentMaps_of_cells fun c ↦ ?_
    let c' : Cell K := fun i ↦ ⟨(c 0 : ℕ) + headCount β, by
      obtain rfl := Subsingleton.elim i 0
      have : (c 0 : ℕ) < (T 0).len := (c 0).2
      show _ < (T 0).len + headCount β
      omega⟩
    refine (SSet.AreEquivalentMaps.of_eq ?_).trans ((hg c').trans (.of_eq ?_))
    · exact (Category.assoc _ _ _).trans (congrArg (g ≫ ·) ((C.diagram.map_comp _ _).symm.trans
        (congrArg (fun d ↦ C.diagram.map d.op) (hincl c' c rfl))))
    · simp only [target, c', dif_neg (Nat.not_lt.2 (Nat.le_add_left _ _))]
      exact congrArg (fun d ↦ fst _ _ ≫ C.diagram.map (cellMap (k := T) d).op)
        (funext fun i ↦ by
          obtain rfl := Subsingleton.elim i 0
          exact Fin.ext (Nat.add_sub_cancel _ _))
  · rw [Category.assoc, Category.id_comp, Category.assoc, lift_snd_assoc, Pi.lift_π]
    let c : Cell K := fun i ↦ ⟨q, by
      obtain rfl := Subsingleton.elim i 0
      have := q.2
      show _ < (T 0).len + headCount β
      omega⟩
    refine (SSet.AreEquivalentMaps.of_eq ?_).trans ((hg c).trans (.of_eq ?_))
    · exact congrArg (fun d ↦ g ≫ C.diagram.map d.op) (hhead c q.2)
    · exact dif_pos q.2

variable (C k) in
/-- The values at the trimmed maps with the cells put first. -/
abbrev consValues : (CellularOver k)ᵒᵖ ⥤ SSet.{u} :=
  ((cellularOver k).ι ⋙ consTrim k).op ⋙ C.diagram

/-- Forgetting the factors which a map does not hit. -/
abbrev headRestrict {β β' : Over k} (g : β ⟶ β') : headValues C β' ⟶ headValues C β :=
  Pi.lift fun q ↦ Pi.π _ (Fin.castLE (headCount_le g) q)

variable (C k) in
/-- The values at the trimmed maps, with the factors for the cells put first. -/
def trimPairs : (CellularOver k)ᵒᵖ ⥤ SSet.{u} where
  obj j := C.diagram.obj (op ((trim k).obj j.unop.obj).left) ⊗ headValues C j.unop.obj
  map f := lift (fst _ _ ≫ C.diagram.map ((trim k).map f.unop.hom).left.op)
    (snd _ _ ≫ headRestrict f.unop.hom)
  map_id j := CartesianMonoidalCategory.hom_ext _ _
    ((lift_fst _ _).trans ((congrArg (fst _ _ ≫ ·) ((((cellularOver k).ι ⋙ trim k ⋙
      Over.forget k).op ⋙ C.diagram).map_id j)).trans ((Category.comp_id _).trans
        (Category.id_comp _).symm)))
    ((lift_snd _ _).trans (by
      rw [Category.id_comp]
      refine (congrArg (snd _ _ ≫ ·) (Pi.hom_ext _ _ fun q ↦ ?_)).trans (Category.comp_id _)
      exact (Pi.lift_π _ _).trans (Category.id_comp _).symm))
  map_comp f g := CartesianMonoidalCategory.hom_ext _ _
    (by
      rw [Category.assoc, lift_fst, lift_fst, lift_fst_assoc, Category.assoc]
      exact congrArg (fst _ _ ≫ ·)
        ((((cellularOver k).ι ⋙ trim k ⋙ Over.forget k).op ⋙ C.diagram).map_comp f g))
    (by
      rw [Category.assoc, lift_snd, lift_snd, lift_snd_assoc, Category.assoc]
      refine congrArg (snd _ _ ≫ ·) (Pi.hom_ext _ _ fun q ↦ ?_)
      rw [Pi.lift_π, Category.assoc, Pi.lift_π, Pi.lift_π]
      rfl)

variable (C k) in
/-- The value at a trimmed map with the cells put first, as a tuple. -/
def consPair : consValues C k ⟶ trimPairs C k where
  app j := lift (consFst C j.unop.obj) (consSnd C j.unop.obj)
  naturality j j' f := CartesianMonoidalCategory.hom_ext _ _ (by
    show (C.diagram.map ((consTrim k).map f.unop.hom).op ≫ lift (consFst C j'.unop.obj)
        (consSnd C j'.unop.obj)) ≫ fst _ _ =
      (lift (consFst C j.unop.obj) (consSnd C j.unop.obj) ≫ lift (fst _ _ ≫ C.diagram.map
        ((trim k).map f.unop.hom).left.op) (snd _ _ ≫ headRestrict f.unop.hom)) ≫ fst _ _
    rw [Category.assoc, lift_fst, Category.assoc, lift_fst, lift_fst_assoc]
    exact (C.diagram.map_comp _ _).symm.trans ((congrArg C.diagram.map (congrArg Quiver.Hom.op
      ((consIncl k).naturality f.unop.hom).symm)).trans (C.diagram.map_comp _ _))) (by
    show (C.diagram.map ((consTrim k).map f.unop.hom).op ≫ lift (consFst C j'.unop.obj)
        (consSnd C j'.unop.obj)) ≫ snd _ _ =
      (lift (consFst C j.unop.obj) (consSnd C j.unop.obj) ≫ lift (fst _ _ ≫ C.diagram.map
        ((trim k).map f.unop.hom).left.op) (snd _ _ ≫ headRestrict f.unop.hom)) ≫ snd _ _
    rw [Category.assoc, lift_snd, Category.assoc, lift_snd, lift_snd_assoc]
    refine Pi.hom_ext _ _ fun q ↦ ?_
    rw [Category.assoc, Category.assoc, Pi.lift_π, Pi.lift_π, Pi.lift_π]
    exact (C.diagram.map_comp _ _).symm.trans
      (congrArg (fun d ↦ C.diagram.map d.op) (consCell_comp f.unop.hom q)))

variable (C k) in
/-- The value at a trimmed map with the cells put first, pulled back to the map itself. -/
def consPull : consValues C k ⟶ cellularForget k ⋙ C.diagram where
  app j := C.diagram.map (((trimUnit k).app j.unop.obj).left ≫ (consSkip k).app j.unop.obj).op
  naturality j j' f := by
    refine (C.diagram.map_comp _ _).symm.trans
      ((congrArg C.diagram.map (congrArg Quiver.Hom.op ?_)).trans (C.diagram.map_comp _ _))
    show (((trimUnit k).app j'.unop.obj).left ≫ (consSkip k).app j'.unop.obj) ≫
        (consTrim k).map f.unop.hom =
      f.unop.hom.left ≫ ((trimUnit k).app j.unop.obj).left ≫ (consSkip k).app j.unop.obj
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((consSkip k).naturality f.unop.hom).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))))
    exact congrArg Over.Hom.left ((trimUnit k).naturality f.unop.hom).symm

open NerveSection

variable (C) in
/-- The object in each factor for a cell put first. -/
abbrev headPoint (β : Over k) (x : C.underlying _⦋0⦌) : (headValues C β) _⦋0⦌ :=
  (Pi.lift fun _ ↦ SSet.const x : Δ[0] ⟶ headValues C β).app _ (SSet.stdSimplex.obj₀Equiv.symm 0)

theorem headRestrict_headPoint {β β' : Over k} (g : β ⟶ β') (x : C.underlying _⦋0⦌) :
    (headRestrict g).app _ (headPoint C β' x) = headPoint C β x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (show (Pi.lift fun _ ↦ SSet.const x : Δ[0] ⟶ headValues C β') ≫ headRestrict g =
        Pi.lift fun _ ↦ SSet.const x from
      Pi.hom_ext _ _ fun q ↦ by rw [Category.assoc, Pi.lift_π, Pi.lift_π, Pi.lift_π]) _) _

/-- The section over the tuples given by an algebra and an object. -/
def pairSection (t : NerveSection (nerveMap (cellularForget k)) C.diagram)
    (x : C.underlying _⦋0⦌) :
    NerveSection (nerveMap (𝟭 (CellularOver k)ᵒᵖ)) (trimPairs C k) where
  app {m} y := ((toComp (q := nerveMap (𝟭 (CellularOver k)ᵒᵖ))
      (G₀ := (trimCell k).op ⋙ cellularForget k) (t.pullback (nerveMap (trimCell k).op))).app y,
    (headValues C y.right.unop.obj).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
      (headPoint C _ x))
  compat {m m'} g y := Prod.ext ((toComp (q := nerveMap (𝟭 (CellularOver k)ᵒᵖ))
    (G₀ := (trimCell k).op ⋙ cellularForget k) (t.pullback (nerveMap (trimCell k).op))).compat g y)
    (by
      refine Eq.trans (b := (headValues C _).map g ((headValues C _).map
        (SimplexCategory.const m.unop ⦋0⦌ 0).op (headPoint C y.right.unop.obj x))) ?_ rfl
      rw [← (headValues C _).map_comp_apply]
      refine Eq.trans ?_ (congrArg ((headValues C _).map _) (headRestrict_headPoint
        (lastHom (nerveMap (𝟭 (CellularOver k)ᵒᵖ)) g y).unop.hom x))
      exact NatTrans.naturality_apply (headRestrict _) _ _)

variable {t : NerveSection (nerveMap (cellularForget k)) C.diagram} {x : C.underlying _⦋0⦌}

/-- A lift of the tuples of an algebra and an object gives an algebra. -/
theorem isAlgebra_consPull (ht : t.PreservesCocartesian (MultiSimplex.inert 1))
    (hφ : ∀ j, SSet.HasHomotopyLifts ((consPair C k).app j))
    {c : NerveSection (nerveMap (𝟭 (CellularOver k)ᵒᵖ)) (SSet.pathDiagram (consPair C k))}
    (hc : c.push (SSet.pathDiagramEnd (consPair C k)) = pairSection t x) :
    (ofComp ((c.push (SSet.pathDiagramStart (consPair C k))).push (consPull C k)) :
      NerveSection (nerveMap (cellularForget k)) C.diagram).PreservesCocartesian
        (MultiSimplex.inert 1) := by
  intro e _ he
  let β : CellularOver k := e.right.unop
  let g : β ⟶ e.left.unop := e.hom.unop
  have hg : IsInert g.hom.left := he
  by_cases hz : zeroCount β.obj = 0
  · have hq : IsInert ((trimUnit k).app β.obj).left := fun i v ↦ by
      obtain rfl := Subsingleton.elim i 0
      show (v.succ : ℕ) - (zeroCount β.obj - 1) = (v.castSucc : ℕ) - (zeroCount β.obj - 1) + 1
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    have hδ : ((trimUnit k).app β.obj).left ≫ (consSkip k).app β.obj =
        ((trimUnit k).app β.obj).left ≫ (consIncl k).app β.obj := by
      refine funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v ↦ ?_))
      obtain rfl := Subsingleton.elim i 0
      refine Fin.ext ?_
      show (if (v : ℕ) - (zeroCount β.obj - 1) = 0 then 0 else
        (v : ℕ) - (zeroCount β.obj - 1) + headCount β.obj) =
          (v : ℕ) - (zeroCount β.obj - 1) + headCount β.obj
      simp only [headCount]
      split_ifs <;> omega
    have : SSet.Quasicategory (C.diagram.obj (op β.obj.left)) := C.isQuasicategory _
    refine (isEquivalenceEdge_start_iff (W := C.diagram.obj (op β.obj.left)) c e (C.diagram.map
      (((trimUnit k).app β.obj).left ≫ (consSkip k).app β.obj).op)
      (fst _ _ ≫ C.diagram.map ((trimUnit k).app β.obj).left.op) ?_).2 ?_
    · exact (lift_fst_assoc _ _ _).trans ((C.diagram.map_comp _ _).symm.trans
        (congrArg (fun d ↦ C.diagram.map d.op) hδ.symm))
    rw [hc]
    let τ : ComposableArrows (CellularOver k)ᵒᵖ 2 :=
      ComposableArrows.mk₂ ((trimCell k).map g).op (trimCellUnit β).op
    let y : (C.diagram.obj (op β.obj.left)).obj (op ⦋2⦌) := t.app (m := op ⦋2⦌) τ
    have h₀ : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((C.diagram.obj (op β.obj.left)).δ 0 y)) :=
      SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
        (t.compat (SimplexCategory.δ (0 : Fin 3)).op τ)
        (SSet.isEquivalenceEdge_mk'_app (ht ((nerve (CellularOver k)ᵒᵖ).map
          (SimplexCategory.δ (0 : Fin 3)).op τ) (isStronglyCocartesian_ι_forget_op _ _ _) hq) _)
    have h₁ : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((C.diagram.obj (op β.obj.left)).δ 1 y)) :=
      SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
        (t.compat (SimplexCategory.δ (1 : Fin 3)).op τ)
        (SSet.isEquivalenceEdge_mk'_app (ht ((nerve (CellularOver k)ᵒᵖ).map
          (SimplexCategory.δ (1 : Fin 3)).op τ) (isStronglyCocartesian_ι_forget_op _ _ _) (by
            show IsInert ((((trimUnit k).app β.obj).left ≫ ((trim k).map g.hom).left))
            rw [← Over.comp_left, ← (trimUnit k).naturality]
            exact isInert_comp_trimUnit hg hz)) _)
    have h₂ := (isEquivalenceEdge_triangle (Z := C.diagram.obj (op β.obj.left)) y h₀).2 h₁
    refine SSet.isEquivalenceEdge_of_edge_eq ?_ h₂
    refine (t.compat (SimplexCategory.δ (2 : Fin 3)).op τ).symm.trans
      (map_app_congr t (x := (nerve (CellularOver k)ᵒᵖ).map (SimplexCategory.δ (2 : Fin 3)).op τ)
        (y := (nerveMap (trimCell k).op).app _ e) (ComposableArrows.ext₁ rfl rfl ?_) _ _ ?_)
    · erw [Category.id_comp, Category.comp_id]
      rfl
    · rfl
  · have hc₁ : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (c.app (m := op ⦋1⦌) e)) := by
      refine SSet.isEquivalenceEdge_of_rlp (SSet.rlp_pathEnd (hφ _))
        (SSet.isEquivalenceEdge_of_edge_eq
          (e := SSet.Edge.mk' ((pairSection t x).app (m := op ⦋1⦌) e))
          (congrArg (fun s ↦ s.app (m := op ⦋1⦌) e) hc).symm ?_)
      refine SSet.isEquivalenceEdge_prod ?_ ?_
      · refine SSet.isEquivalenceEdge_of_edge_eq rfl
          (ht (e ⋙ (trimCell k).op) (isStronglyCocartesian_ι_forget_op _ _ _) ?_)
        exact isInert_trimLeft hg
      · exact SSet.isEquivalenceEdge_of_edge_eq
          (e := SSet.Edge.mk' ((headValues C β.obj).σ 0 (headPoint C β.obj x)))
          (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ (headValues C β.obj).map f.op (headPoint C β.obj x))
            (Subsingleton.elim _ _))
          (SSet.isEquivalenceEdge_σ _)
    exact SSet.isEquivalenceEdge_mk'_app
      (SSet.isEquivalenceEdge_mk'_app hc₁ (SSet.pathStart _)) ((consPull C k).app _)

variable (C k) in
/-- The value at a trimmed map with the cells put first, pushed to two cells. -/
def toTwo : barCellular k ⋙ consValues C k ⟶
    (Functor.const _).obj (C.diagram.obj (op (box (twoIn (0 : Fin 1))))) where
  app d := C.diagram.map (consEnds.app d.unop).op
  naturality d d' f := by
    refine Eq.trans ?_ (Category.comp_id _).symm
    refine (C.diagram.map_comp _ _).symm.trans (congrArg C.diagram.map
      (congrArg Quiver.Hom.op ?_))
    exact (consEnds.naturality f.unop).symm.trans (Category.id_comp _)

/-- The factor of the first cell, at an active map. -/
abbrev firstHead (d : (BarIndex (endsMap k))ᵒᵖ) : Fin (headCount d.unop.obj.obj) :=
  ⟨0, lt_min (zeroCount_pos (isActive_hom_barIndex d.unop)) Nat.one_pos⟩

variable (C k) in
/-- The second entry of the tuples, at active maps. -/
def pairSnd : barCellular k ⋙ trimPairs C k ⟶ (Functor.const _).obj C.underlying where
  app d := snd _ _ ≫ Pi.π _ (firstHead d)
  naturality _ _ _ := ((lift_snd_assoc _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (snd _ _ ≫ ·) (Pi.lift_π _ _)))).trans (Category.comp_id _).symm

variable (C k) in
/-- The first entry of the tuples, pushed onto end points. -/
def pairEnds : barCellular k ⋙ trimPairs C k ⟶ (Functor.const _).obj C.underlying where
  app d := fst _ _ ≫
    C.diagram.map (endsMap ((trim k).obj d.unop.obj.obj).left).op
  naturality d d' f := by
    refine (lift_fst_assoc _ _ _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    refine (Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·)
      ((C.diagram.map_comp _ _).symm.trans ?_))
    exact congrArg (fun g ↦ C.diagram.map g.op)
      (endsMap_comp (g := ((trim k).map f.unop.hom.1).left) (isActive_trimLeft f.unop.hom.2))

/-- The values at two cells of a lift of the tuples are `x` and the trimmed bar construction. -/
theorem areEquivalentMaps_toTwo
    {c : NerveSection (nerveMap (barCellular k)) (SSet.pathDiagram (consPair C k))}
    (hc : c.push (SSet.pathDiagramEnd (consPair C k)) =
      (pairSection t x).pullback (nerveMap (barCellular k))) (q : Cell (box (twoIn (0 : Fin 1)))) :
    SSet.AreEquivalentMaps
      (toHom (c.push (SSet.pathDiagramStart (consPair C k))) (toTwo C k) ≫
        C.diagram.map (cellMap q).op)
      (if (q 0 : ℕ) = 0 then SSet.const x else
        SSet.uliftFunctor.{u, 0}.map (nerveMap (trimBar k).op) ≫ t.cellularBar (endsMap k)) := by
  have := C.isQuasicategory (op (one 1))
  have hq : (q 0 : ℕ) < 2 := (q 0).2.trans_eq (by simp [twoIn])
  by_cases hq0 : (q 0 : ℕ) = 0
  · rw [if_pos hq0]
    refine (SSet.AreEquivalentMaps.of_eq ?_).trans ((areEquivalentMaps_toHom c
      (toTwo C k ≫ (Functor.const _).map (C.diagram.map (cellMap q).op)) (pairSnd C k)
        fun d ↦ ?_).trans (.of_eq ?_))
    · exact SSet.hom_ext fun m' ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
    · refine (lift_snd_assoc _ _ _).trans ((Pi.lift_π _ _).trans ((congrArg C.diagram.map
        (congrArg Quiver.Hom.op ?_)).trans (C.diagram.map_comp _ _)))
      refine funext fun j ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v ↦ ?_))
      obtain rfl := Subsingleton.elim j 0
      refine Fin.ext (Eq.trans ?_ (consEnds_apply d.unop _).symm)
      have key : ∀ a : ℕ, a = (v : ℕ) → (v : ℕ) = if a = 0 then 0 else if a = 1 then
          headCount d.unop.obj.obj else
          (d.unop.obj.obj.left 0).len - (zeroCount d.unop.obj.obj - 1) +
            headCount d.unop.obj.obj := by
        intro a ha
        have := zeroCount_pos (isActive_hom_barIndex d.unop)
        have : (v : ℕ) < 2 := v.2
        simp only [headCount]
        split_ifs <;> omega
      exact key _ ((cellMap_apply q 0 v).trans (by omega))
    · rw [hc]
      refine SSet.hom_ext fun m' ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
      let d : (BarIndex (endsMap k))ᵒᵖ := op z.down.right.unop
      let π₀ : headValues C d.unop.obj.obj ⟶ C.underlying := Pi.π _ (firstHead d)
      refine (NatTrans.naturality_apply π₀ (SimplexCategory.const m'.unop ⦋0⦌ 0).op
        (headPoint C _ x)).trans (congrArg (fun y ↦ C.underlying.map _ y) ?_)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (show (Pi.lift fun _ ↦ SSet.const x : Δ[0] ⟶ headValues C d.unop.obj.obj) ≫ π₀ =
          SSet.const x from Pi.lift_π _ _) (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm 0)).trans
          (congr_arg (fun f ↦ C.underlying.map f x) (Subsingleton.elim _ (𝟙 _)) |>.trans
            (C.underlying.map_id_apply (op ⦋0⦌) x))
  · rw [if_neg hq0]
    refine (SSet.AreEquivalentMaps.of_eq ?_).trans ((areEquivalentMaps_toHom c
      (toTwo C k ≫ (Functor.const _).map (C.diagram.map (cellMap q).op)) (pairEnds C k)
        fun d ↦ ?_).trans (.of_eq ?_))
    · exact SSet.hom_ext fun m' ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
    · refine (lift_fst_assoc _ _ _).trans (((C.diagram.map_comp _ _).symm.trans
        (congrArg C.diagram.map (congrArg Quiver.Hom.op ?_))).trans (C.diagram.map_comp _ _))
      refine funext fun j ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v ↦ ?_))
      obtain rfl := Subsingleton.elim j 0
      refine Fin.ext (Eq.trans ?_ (consEnds_apply d.unop _).symm)
      let T := ((trim k).obj d.unop.obj.obj).left
      have key : ∀ a : ℕ, a = (v : ℕ) + 1 → ((endsMap T 0).toOrderHom v : ℕ) +
          headCount d.unop.obj.obj = if a = 0 then 0 else if a = 1 then headCount d.unop.obj.obj
            else (d.unop.obj.obj.left 0).len - (zeroCount d.unop.obj.obj - 1) +
              headCount d.unop.obj.obj := by
        intro a ha
        have hlen : (T 0).len = (d.unop.obj.obj.left 0).len - (zeroCount d.unop.obj.obj - 1) := rfl
        have : (v : ℕ) < 2 := v.2
        rw [endsMap_apply]
        rcases (show (v : ℕ) = 0 ∨ (v : ℕ) = 1 by omega) with h | h <;> rw [h] <;>
          split_ifs <;> omega
      exact key _ ((cellMap_apply q 0 v).trans (by omega))
    · rw [hc]
      exact SSet.hom_ext fun m' ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- An algebra and an object give an algebra whose bar construction is their tensor product,
trimmed. -/
theorem exists_leftTensored (hk : 0 < (k 0).len)
    (ht : t.PreservesCocartesian (MultiSimplex.inert 1))
    {m : C.underlying ⟶ C.underlying}
    (hm : C.IsBinaryTensor 0 (SSet.const x) (𝟙 _) m) :
    ∃ s : NerveSection (nerveMap (cellularForget k)) C.diagram,
      s.PreservesCocartesian (MultiSimplex.inert 1) ∧
      SSet.AreEquivalentMaps (s.cellularBar (endsMap k))
        (SSet.uliftFunctor.{u, 0}.map (nerveMap (trimBar k).op) ≫ t.cellularBar (endsMap k) ≫
          m) := by
  have hφ : ∀ j, SSet.HasHomotopyLifts ((consPair C k).app j) := fun j ↦
    have : ∀ a, SSet.Quasicategory (C.diagram.obj a) := C.isQuasicategory
    (isCategoricalEquivalence_consTrim j.unop.obj).hasHomotopyLifts
  obtain ⟨c, hc⟩ := exists_pathLift (consPair C k) hφ (pairSection t x)
  refine ⟨_, isAlgebra_consPull ht hφ hc, ?_⟩
  let c' : NerveSection (nerveMap (barCellular k)) (SSet.pathDiagram (consPair C k)) :=
    c.pullback (nerveMap (barCellular k))
  have hc' : c'.push (SSet.pathDiagramEnd (consPair C k)) =
      (pairSection t x).pullback (nerveMap (barCellular k)) := hc ▸ rfl
  have htensor : C.IsBinaryTensor 0 (SSet.const x)
      (SSet.uliftFunctor.{u, 0}.map (nerveMap (trimBar k).op) ≫ t.cellularBar (endsMap k))
      ((ofComp ((c.push (SSet.pathDiagramStart (consPair C k))).push (consPull C k)) :
        NerveSection (nerveMap (cellularForget k)) C.diagram).cellularBar (endsMap k)) := by
    refine ⟨toHom (c'.push (SSet.pathDiagramStart (consPair C k))) (toTwo C k),
      fun q ↦ areEquivalentMaps_toTwo hc' q, .of_eq ?_⟩
    refine SSet.hom_ext fun m' ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (C.diagram.map_comp _ _).symm m')
      _).trans (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
        (C.diagram.map_comp _ _) m') _))
    refine congrArg (fun g ↦ (C.diagram.map g).app m' _) (congrArg Quiver.Hom.op ?_)
    refine funext fun j ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v ↦ ?_))
    obtain rfl := Subsingleton.elim j 0
    let β : BarIndex (endsMap k) := z.down.right.unop
    have hβ := isActive_hom_barIndex β
    have hz := zeroCount_le_len hβ hk
    have := zeroCount_pos hβ
    refine Fin.ext ((consEnds_apply β _).trans ?_)
    let b := β.obj.obj
    let w : Fin ((b.left 0).len + 1) := (endsMap b.left 0).toOrderHom v
    show (if ((endsMap (box (twoIn (0 : Fin 1))) 0).toOrderHom v : ℕ) = 0 then 0 else
      if ((endsMap (box (twoIn (0 : Fin 1))) 0).toOrderHom v : ℕ) = 1 then headCount b else
        (b.left 0).len - (zeroCount b - 1) + headCount b) =
      if (w : ℕ) - (zeroCount b - 1) = 0 then 0 else (w : ℕ) - (zeroCount b - 1) + headCount b
    have hw : (w : ℕ) = (v : ℕ) * (b.left 0).len := endsMap_apply _ _ _
    have h2 : ((endsMap (box (twoIn (0 : Fin 1))) 0).toOrderHom v : ℕ) = (v : ℕ) * 2 :=
      (endsMap_apply _ _ _).trans (by simp [twoIn])
    have : (v : ℕ) < 2 := v.2
    change zeroCount b ≤ (b.left 0).len at hz
    rw [hw, h2]
    simp only [headCount]
    rcases (show (v : ℕ) = 0 ∨ (v : ℕ) = 1 by omega) with h | h <;> rw [h] <;>
      split_ifs <;> first | omega | contradiction
  exact htensor.unique ((hm.precomp _).congr (.of_eq (SSet.comp_const _ _))
    (.of_eq (Category.comp_id _)) (.of_eq (by simp only [Category.assoc])))

end

end Canon
