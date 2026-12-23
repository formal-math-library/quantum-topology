import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InvertibleSimplices
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSet.SubobjectSpace

/-!
# Maps out of a category with only invertible edges

For a simplicial set with an extra degeneracy all whose edges are invertible, such as the nerve of
a chaotic category, the maps into an injectively fibrant complete Segal space are, up to
homotopy, the constant ones. This is the universal property of the point as its completion.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace Canon

/-- The functor adjoining a new first vertex. -/
def simplexShift : SimplexCategory ⥤ SimplexCategory where
  obj a := ⦋a.len + 1⦌
  map {a b} f := SimplexCategory.Hom.mk
    ⟨fun i ↦ (Fin.cases 0 (fun j ↦ (f.toOrderHom j).succ) i : Fin (b.len + 1 + 1)),
      fun i j h ↦ by
        induction i using Fin.cases with
        | zero => exact Fin.zero_le _
        | succ i =>
          induction j using Fin.cases with
          | zero => exact absurd h (not_le.2 (Fin.succ_pos i))
          | succ j => exact Fin.succ_le_succ_iff.2 (f.toOrderHom.monotone
              (Fin.succ_le_succ_iff.1 h))⟩
  map_id a := by
    ext i : 3
    induction i using Fin.cases <;> rfl
  map_comp f g := by
    ext i : 3
    induction i using Fin.cases <;> rfl

/-- The old vertices among those of the shifted simplex. -/
def simplexShiftSucc : 𝟭 SimplexCategory ⟶ simplexShift where
  app a := SimplexCategory.δ (n := a.len) 0
  naturality a b f := by
    ext i : 3
    rfl

namespace SimplicialSpace

variable (X : SimplicialSpace.{u})

theorem π₀_mk_degeneracy_mem (a : SimplexCategory) (z : (X _⦋0⦌) _⦋0⦌) :
    SSet.π₀.mk ((X.degeneracy a).app _ z) ∈ X.invertibleSimplices a := fun e ↦ by
  refine ⟨(X.σ 0).app _ z, ?_, X.isInvertibleEdge_σ z⟩
  rw [SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← X.map_comp, ← op_comp]
  exact congrArg (fun e : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ SSet.π₀.mk ((X.map e.op).app _ z))
    (Subsingleton.elim _ _)

/-- The simplices with invertible edges, indexed by the vertices other than the first. -/
def invertibleShift : SimplicialSpace.{u} where
  obj a := (componentsSubcomplex (X.obj (op (simplexShift.obj a.unop)))
    (X.invertibleSimplices _) : SSet)
  map {a b} f := componentsLift _
    ((componentsSubcomplex (X.obj (op (simplexShift.obj a.unop))) (X.invertibleSimplices _)).ι ≫
      X.map (simplexShift.map f.unop).op)
    fun x ↦ by
      have := X.mapπ₀_mem_invertibleSimplices (simplexShift.map f.unop)
        (π₀_mk_mem_of_componentsSubcomplex _ x)
      rw [SSet.mapπ₀_mk] at this
      exact this
  map_id a := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((congrArg (fun e ↦ X.map (Quiver.Hom.op e)) (simplexShift.map_id a.unop)).trans
        (X.map_id _)) l) x.1
  map_comp f g := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((congrArg (fun e ↦ X.map (Quiver.Hom.op e))
        (simplexShift.map_comp g.unop f.unop)).trans (X.map_comp _ _)) l) x.1

/-- Forgetting the first vertex. -/
def invertibleShiftSucc : X.invertibleShift ⟶ X where
  app a := (componentsSubcomplex _ _).ι ≫ X.map (simplexShiftSucc.app a.unop).op
  naturality a b f := by
    have e : X.map (simplexShift.map f.unop).op ≫ X.map (simplexShiftSucc.app b.unop).op =
        X.map (simplexShiftSucc.app a.unop).op ≫ X.map f :=
      (X.map_comp _ _).symm.trans ((congrArg (fun e ↦ X.map (Quiver.Hom.op e))
        (simplexShiftSucc.naturality f.unop)).symm.trans (X.map_comp _ _))
    exact congrArg ((componentsSubcomplex _ (X.invertibleSimplices _)).ι ≫ ·) e

/-- The first vertex. -/
def invertibleShiftVertex :
    X.invertibleShift ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (X _⦋0⦌) where
  app a := (componentsSubcomplex _ _).ι ≫ X.vertex (simplexShift.obj a.unop) 0
  naturality a b f := by
    have e : X.map (simplexShift.map f.unop).op ≫ X.vertex (simplexShift.obj b.unop) 0 =
        X.vertex (simplexShift.obj a.unop) 0 :=
      (X.map_comp _ _).symm
    exact congrArg ((componentsSubcomplex _ (X.invertibleSimplices _)).ι ≫ ·) e

/-- The degenerate simplices on a point. -/
def invertibleShiftDegeneracy :
    (Functor.const SimplexCategoryᵒᵖ).obj (X _⦋0⦌) ⟶ X.invertibleShift where
  app a := componentsLift _ (X.degeneracy _) (X.π₀_mk_degeneracy_mem _)
  naturality a b f := by
    have e : X.degeneracy (simplexShift.obj b.unop) =
        X.degeneracy (simplexShift.obj a.unop) ≫ X.map (simplexShift.map f.unop).op :=
      (congrArg (fun e ↦ X.map (Quiver.Hom.op e)) (Subsingleton.elim _ _)).trans (X.map_comp _ _)
    exact (cancel_mono (componentsSubcomplex _ (X.invertibleSimplices _)).ι).1 e

/-- The degeneracies from the space of objects. -/
def degeneracies : (Functor.const SimplexCategoryᵒᵖ).obj (X _⦋0⦌) ⟶ X where
  app a := X.degeneracy a.unop
  naturality a b f := by
    exact (Category.id_comp _).trans ((congrArg (fun e ↦ X.map (Quiver.Hom.op e))
      (Subsingleton.elim _ _)).trans (X.map_comp _ _))

theorem invertibleShiftDegeneracy_vertex :
    X.invertibleShiftDegeneracy ≫ X.invertibleShiftVertex = 𝟙 _ :=
  NatTrans.ext (funext fun a ↦ X.degeneracy_vertex (simplexShift.obj a.unop) 0)

theorem invertibleShiftDegeneracy_succ :
    X.invertibleShiftDegeneracy ≫ X.invertibleShiftSucc = X.degeneracies :=
  NatTrans.ext (funext fun _ ↦ (X.map_comp _ _).symm.trans
    (congrArg (fun e ↦ X.map (Quiver.Hom.op e)) (Subsingleton.elim _ _)))

variable {X}

/-- In a complete Segal space the simplices with invertible edges are equivalent to objects. -/
theorem IsCompleteSegalSpace.isWeakEquivalence_invertibleShiftVertex
    (h : X.IsCompleteSegalSpace) (a : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (X.invertibleShiftVertex.app a) := by
  have : SSet.KanComplex (X _⦋a.unop.len + 1⦌) := h.isKan _
  let S := X.invertibleSimplices (simplexShift.obj a.unop)
  let ι := (componentsSubcomplex (X.obj (op (simplexShift.obj a.unop))) S).ι
  have hι : ∀ x, SSet.π₀.mk (ι.app (op ⦋0⦌) x) ∈ S := π₀_mk_mem_of_componentsSubcomplex _
  obtain ⟨H, h₀, h₁⟩ := (h.isHomotopic_degenerate a.unop.len ι hι 0).exists_homotopy
  refine IsWeakEquivalence.of_isHomotopic (g := X.invertibleShiftDegeneracy.app a)
    (IsHomotopic.of_homotopy (componentsLift S H fun x ↦ ?_) ?_ ?_).symm
    (IsHomotopic.of_eq (NatTrans.congr_app X.invertibleShiftDegeneracy_vertex a))
  · exact Eq.mpr (congrArg (· ∈ S) ((π₀_mk_homotopy H x).trans
      (congrArg (fun u ↦ SSet.π₀.mk (u.app _ x.1)) h₀))) (hι _)
  · exact SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ l) x)
  · exact SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ l) x)

end SimplicialSpace

namespace SimplicialSpace

variable {X : SimplicialSpace.{u}}

/-- In an injectively fibrant complete Segal space, dropping the first vertex of a simplex with
invertible edges gives the same maps, up to homotopy, as keeping only that vertex. -/
theorem IsCompleteSegalSpace.isHomotopic_postcomp_succ (h : X.IsCompleteSegalSpace)
    (hX : IsInjectivelyFibrant X) (P : SimplicialSpace.{u}) :
    IsHomotopic (mapSpace.postcomp P X.invertibleShiftSucc)
      (mapSpace.postcomp P (X.invertibleShiftVertex ≫ X.degeneracies)) := by
  let D := X.invertibleShift
  let N : SimplicialSpace.{u} :=
    { obj := fun a ↦ X _⦋0⦌ ⊗ subobjectSpace (D.obj a)
      map := fun f ↦ X _⦋0⦌ ◁ subobjectSpace.map (D.map f)
      map_id := fun a ↦ by rw [D.map_id, subobjectSpace.map_id, whiskerLeft_id]
      map_comp := fun f g ↦ by rw [D.map_comp, subobjectSpace.map_comp, whiskerLeft_comp] }
  let i : D ⟶ N :=
    { app := fun a ↦ lift (X.invertibleShiftVertex.app a) (subobjectSpace.graph _)
      naturality := fun a b f ↦ by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp [N]
        · simp [N, subobjectSpace.graph_naturality] }
  have : ∀ a, Mono (i.app a) := fun a ↦ by
    have : ∀ l, Mono ((i.app a).app l) := fun l ↦ (mono_iff_injective _).2 fun x y e ↦
      subobjectSpace.graph_injective l (congrArg Prod.snd e)
    exact NatTrans.mono_of_mono_app _
  have hi : IsLevelwiseWeakEquivalence i := fun a ↦ by
    have hfst : IsWeakEquivalence (fst (X _⦋0⦌) (subobjectSpace (D.obj a))) := by
      refine IsWeakEquivalence.of_isHomotopic
        (g := lift (𝟙 _) (SSet.const (subobjectSpace.empty _)))
        (IsHomotopic.of_homotopy (lift (fst _ _ ≫ fst _ _)
          (snd (X _⦋0⦌) _ ▷ Δ[1] ≫ subobjectSpace.contraction _)) ?_ ?_) (IsHomotopic.of_eq ?_)
      · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp
        · rw [Category.assoc, lift_snd, SSet.ι₀_comp_assoc, subobjectSpace.ι₀_contraction]
          simp
      · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp
        · rw [Category.assoc, lift_snd, SSet.ι₁_comp_assoc, subobjectSpace.ι₁_contraction]
          simp
      · simp
    refine (IsWeakEquivalence.comp_iff_left hfst).1 ?_
    rw [show i.app a ≫ fst _ _ = X.invertibleShiftVertex.app a from lift_fst _ _]
    exact h.isWeakEquivalence_invertibleShiftVertex a
  obtain ⟨w, hw⟩ := hX i (NatTrans.mono_of_mono_app _) hi X.invertibleShiftSucc
  let c : (Functor.const SimplexCategoryᵒᵖ).obj (X _⦋0⦌) ⟶ X :=
    { app := fun a ↦ lift (𝟙 _) (SSet.const (subobjectSpace.empty _)) ≫ w.app a
      naturality := fun a b f ↦ by
        have e : lift (𝟙 (X _⦋0⦌)) (SSet.const (subobjectSpace.empty (D.obj b))) =
            lift (𝟙 (X _⦋0⦌)) (SSet.const (subobjectSpace.empty (D.obj a))) ≫
              X _⦋0⦌ ◁ subobjectSpace.map (D.map f) := by
          rw [lift_whiskerLeft]
          congr 1
          refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
          refine Eq.trans ?_ (NatTrans.naturality_apply (subobjectSpace.map (D.map f))
            (SimplexCategory.const l.unop ⦋0⦌ 0).op (subobjectSpace.empty (D.obj a))).symm
          exact congrArg ((subobjectSpace (D.obj b)).map (SimplexCategory.const l.unop ⦋0⦌ 0).op)
            (subobjectSpace.map_empty (D.map f)).symm
        exact (Category.id_comp _).trans ((congrArg (· ≫ w.app b) e).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (w.naturality f)).trans
            (Category.assoc _ _ _).symm))) }
  let G : D ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ X :=
    { app := fun a ↦ lift (fst _ _ ≫ X.invertibleShiftVertex.app a)
        (subobjectSpace.graph _ ▷ Δ[1] ≫ subobjectSpace.contraction _) ≫ w.app a
      naturality := fun a b f ↦ by
        have e : D.map f ▷ Δ[1] ≫ lift (fst _ _ ≫ X.invertibleShiftVertex.app b)
              (subobjectSpace.graph _ ▷ Δ[1] ≫ subobjectSpace.contraction _) =
            lift (fst _ _ ≫ X.invertibleShiftVertex.app a)
              (subobjectSpace.graph _ ▷ Δ[1] ≫ subobjectSpace.contraction _) ≫
                X _⦋0⦌ ◁ subobjectSpace.map (D.map f) := by
          refine subobjectSpace.comp_lift_eq _ ?_ (subobjectSpace.graph_contraction_naturality _)
          exact (whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·)
            ((X.invertibleShiftVertex.naturality f).trans (Category.comp_id _)))
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ w.app b) e)).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (w.naturality f)).trans
            (Category.assoc _ _ _).symm)) }
  have key : IsHomotopic (mapSpace.postcomp P (X.invertibleShiftVertex ≫ c))
      (mapSpace.postcomp P X.invertibleShiftSucc) := by
    refine mapSpace.isHomotopic_postcomp G (fun a ↦ ?_) fun a ↦ ?_
    · change SSet.ι₀ ≫ lift _ _ ≫ w.app a = X.invertibleShiftVertex.app a ≫ lift _ _ ≫ w.app a
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      refine CartesianMonoidalCategory.hom_ext _ _ (SSet.hom_ext fun _ ↦ rfl) ?_
      rw [Category.assoc, lift_snd, SSet.ι₀_comp_assoc, subobjectSpace.ι₀_contraction]
      simp
    · change SSet.ι₁ ≫ lift _ _ ≫ w.app a = X.invertibleShiftSucc.app a
      rw [← hw, ← Category.assoc]
      refine congrArg (· ≫ w.app a) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · exact SSet.hom_ext fun _ ↦ rfl
      · rw [Category.assoc, lift_snd, SSet.ι₁_comp_assoc, subobjectSpace.ι₁_contraction]
        simp [i]
  have hc : IsHomotopic (mapSpace.postcomp P c) (mapSpace.postcomp P X.degeneracies) := by
    have := key.precomp (mapSpace.postcomp P X.invertibleShiftDegeneracy)
    rw [← X.invertibleShiftDegeneracy_succ]
    rw [show c = X.invertibleShiftDegeneracy ≫ X.invertibleShiftVertex ≫ c by
      rw [reassoc_of% X.invertibleShiftDegeneracy_vertex]]
    exact this
  exact key.symm.trans (hc.precomp (mapSpace.postcomp P X.invertibleShiftVertex))

/-- The point as a constant diagram. -/
abbrev point : SimplicialSpace.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (discreteSSet PUnit)

/-- Maps from a category with an extra degeneracy and only invertible edges into an injectively
fibrant complete Segal space are those from the point. -/
theorem IsCompleteSegalSpace.isWeakEquivalence_precomp_point (h : X.IsCompleteSegalSpace)
    (hX : IsInjectivelyFibrant X) {V : SSet.{u}} (s : V _⦋0⦌)
    (cons : ∀ a, V.obj a → V.obj (op (simplexShift.obj a.unop)))
    (cons_map : ∀ a b (f : a ⟶ b) x,
      cons b (V.map f x) = V.map (simplexShift.map f.unop).op (cons a x))
    (cons_succ : ∀ a x, V.map (simplexShiftSucc.app a.unop).op (cons a x) = x)
    (cons_zero : ∀ a x,
      V.map (SimplexCategory.const ⦋0⦌ (simplexShift.obj a.unop) 0).op (cons a x) = s)
    (invertible : ∀ e : V _⦋1⦌,
      (∃ (t : V _⦋2⦌) (z : V _⦋0⦌), V.δ 2 t = e ∧ V.δ 1 t = V.σ 0 z) ∧
        ∃ (t : V _⦋2⦌) (z : V _⦋0⦌), V.δ 0 t = e ∧ V.δ 1 t = V.σ 0 z)
    (ε : discreteSpace V ⟶ point) : IsWeakEquivalence (mapSpace.precomp ε X) := by
  let E : SimplicialSpace.{u} := discreteSpace V
  let η : point ⟶ E :=
    { app := fun a ↦ discreteMap fun _ ↦
        V.map (SimplexCategory.const a.unop ⦋0⦌ 0).op s
      naturality := fun a b f ↦ by
        refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ ?_
        change V.map (SimplexCategory.const b.unop ⦋0⦌ 0).op s = V.map f (V.map _ s)
        rw [← Functor.map_comp_apply]
        rfl }
  let consMap : ∀ a : SimplexCategoryᵒᵖ, E.obj a ⟶ E.obj (op (simplexShift.obj a.unop)) :=
    fun a ↦ discreteMap (cons a)
  have mem : ∀ (l : SimplexCategoryᵒᵖ) (φ : (mapSpace E X).obj l) (a : SimplexCategoryᵒᵖ)
      (x : (E.obj a ⊗ SSet.stdSimplex.obj l.unop : SSet) _⦋0⦌),
      SSet.π₀.mk ((consMap a ▷ _ ≫ φ.app (op (simplexShift.obj a.unop))).app _ x) ∈
        X.invertibleSimplices (simplexShift.obj a.unop) := by
    intro l φ a ⟨v, t⟩ e
    let e₀ : V _⦋1⦌ := V.map e.op (cons a v)
    refine ⟨(φ.app (op ⦋1⦌)).app _ (e₀, t), ?_, ?_⟩
    · rw [SSet.mapπ₀_mk]
      exact congrArg SSet.π₀.mk (ConcreteCategory.congr_hom
        (NatTrans.congr_app (φ.naturality e.op) (op ⦋0⦌)) ((cons a v, t) : _ × _))
    · have hn : ∀ {b c : SimplexCategoryᵒᵖ} (g : b ⟶ c) (y : V.obj b),
          (X.map g).app (op ⦋0⦌) ((φ.app b).app _ (y, t)) = (φ.app c).app _ (V.map g y, t) :=
        fun g y ↦ (ConcreteCategory.congr_hom
          (NatTrans.congr_app (φ.naturality g) (op ⦋0⦌)) ((y, t) : _ × _)).symm
      obtain ⟨⟨t₁, z₁, a₁, b₁⟩, t₂, z₂, a₂, b₂⟩ := invertible e₀
      exact ⟨⟨(φ.app (op ⦋2⦌)).app _ (t₁, t), (φ.app (op ⦋0⦌)).app _ (z₁, t),
          congrArg SSet.π₀.mk ((hn _ t₁).trans (congrArg (fun y ↦ (φ.app _).app _ (y, t)) a₁)),
          congrArg SSet.π₀.mk ((hn _ t₁).trans
            ((congrArg (fun y ↦ (φ.app _).app _ (y, t)) b₁).trans (hn _ z₁).symm))⟩,
        (φ.app (op ⦋2⦌)).app _ (t₂, t), (φ.app (op ⦋0⦌)).app _ (z₂, t),
          congrArg SSet.π₀.mk ((hn _ t₂).trans (congrArg (fun y ↦ (φ.app _).app _ (y, t)) a₂)),
          congrArg SSet.π₀.mk ((hn _ t₂).trans
            ((congrArg (fun y ↦ (φ.app _).app _ (y, t)) b₂).trans (hn _ z₂).symm))⟩
  let L : mapSpace E X ⟶ mapSpace E X.invertibleShift :=
    { app := fun l ↦ ↾fun φ ↦
        { app := fun a ↦ componentsLift _
            (consMap a ▷ _ ≫ φ.app (op (simplexShift.obj a.unop))) (mem l φ a)
          naturality := fun a b f ↦ by
            refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨v, t⟩ ↦ Subtype.ext ?_
            refine Eq.trans (congrArg (fun y ↦ (φ.app _).app m (y, t)) (cons_map a b f v)) ?_
            exact ConcreteCategory.congr_hom
              (NatTrans.congr_app (φ.naturality (simplexShift.map f.unop).op) m)
              ((cons a v, t) : _ × _) }
      naturality := fun l l' g ↦ rfl }
  have hL : L ≫ mapSpace.postcomp E X.invertibleShiftSucc = 𝟙 _ := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ NatTrans.ext
      (funext fun a ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
    obtain ⟨v, t⟩ := z
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (φ.naturality (simplexShiftSucc.app a.unop).op) m) ((cons a v, t) : _ × _)).symm.trans ?_
    exact congrArg (fun y ↦ (φ.app a).app m (y, t)) (cons_succ a v)
  have hL' : L ≫ mapSpace.postcomp E (X.invertibleShiftVertex ≫ X.degeneracies) =
      mapSpace.precomp η X ≫ mapSpace.precomp ε X := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ NatTrans.ext
      (funext fun a ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
    obtain ⟨v, t⟩ := z
    refine Eq.trans (congrArg ((X.degeneracy a.unop).app m) ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (φ.naturality
        (SimplexCategory.const ⦋0⦌ (simplexShift.obj a.unop) 0).op) m)
      ((cons a v, t) : _ × _)).symm.trans
        (congrArg (fun y ↦ (φ.app _).app m (y, t)) (cons_zero a v)))) ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (φ.naturality (SimplexCategory.const a.unop ⦋0⦌ 0).op) m) ((s, t) : _ × _)).symm
  have hη : η ≫ ε = 𝟙 _ := NatTrans.ext (funext fun a ↦ SSet.hom_ext fun _ ↦
    ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  refine IsWeakEquivalence.of_isHomotopic (g := mapSpace.precomp η X)
    (IsHomotopic.of_eq (by rw [← mapSpace.precomp_comp, hη, mapSpace.precomp_id])) ?_
  rw [← hL', ← hL]
  exact ((h.isHomotopic_postcomp_succ hX E).symm).precomp L

end SimplicialSpace

end Canon
