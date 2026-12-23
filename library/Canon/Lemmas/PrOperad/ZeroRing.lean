/-
Families of locally presentable linear categories over the zero ring.
-/
import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.PrOperad.CellMap.Cells

/-!
# Locally presentable linear categories over the zero ring

Over the zero ring every hom-module is zero, so every such category is equivalent to the point.
A morphism of families then is its index map up to a unique isomorphism, and the map that forgets
the categories fills every horn: all edges of `PrTensor.PrOp k` are coCartesian.

* `PrTensor.PrOp.Fam.exists_hom`: a morphism over every map of indices;
* `PrTensor.PrOp.Fam.hom₂_subsingleton`, `PrTensor.PrOp.Fam.nonempty_hom₂`: the isomorphisms
  between two morphisms;
* `PrTensor.PrOp.simplex_ext`: a simplex is determined by its edges;
* `PrTensor.PrOp.isCoCartesianEdge_proj`: every edge is coCartesian.
-/

universe w v

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat
open FactorizationHomology.Bridge

noncomputable section

namespace PrTensor.PrOp

variable {k : Type w} [CommRing k] [Subsingleton k]

namespace Fam

/-- A morphism of a `k`-linear category is zero when `k` is the zero ring. -/
theorem subsingleton_carrier_hom (C : Pr.{w, w, w+1} k) (x y : C.carrier) :
    Subsingleton (x ⟶ y) :=
  ⟨fun f g => by
    rw [← one_smul k f, ← one_smul k g, Subsingleton.elim (1 : k) 0, zero_smul, zero_smul]⟩

omit [Subsingleton k] in
/-- A locally presentable category has an object. -/
theorem nonempty_carrier (C : Pr.{w, w, w+1} k) : Nonempty C.carrier := by
  obtain ⟨κ, _, h⟩ := C.isLocallyPresentable.exists_cardinal
  exact ⟨colimit (Functor.empty.{w} C.carrier)⟩

theorem subsingleton_total_hom (X : PrOp.Fam.{w} k) (x y : X.total) : Subsingleton (x ⟶ y) :=
  have := fun i => subsingleton_carrier_hom (X.2 i) (x i) (y i)
  Pi.instSubsingleton

/-- A functor into a category over the zero ring preserves colimits. -/
theorem preservesColimits_of_codiscrete {A : Type*} [Category A] (C : Pr.{w, w, w+1} k)
    (F : A ⥤ C.carrier) : PreservesColimitsOfSize.{w, w} F :=
  have := subsingleton_carrier_hom C
  ⟨⟨⟨fun _ => ⟨{ desc := fun _ => 0
                 fac := fun _ _ => Subsingleton.elim _ _
                 uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩⟩⟩⟩

/-- There is a morphism of families over every map of indices. -/
theorem exists_hom (X Y : PrOp.Fam.{w} k) (α : Fin X.1 → Option (Fin Y.1)) :
    ∃ f : X ⟶ Y, Hom.index f = α := by
  let y : Y.total := fun j => (nonempty_carrier (Y.2 j)).some
  refine ⟨⟨(fun o => o.bind α, (Functor.const X.total).obj y), rfl, fun j =>
    ⟨(Functor.const _).obj (y j), fun i x => ?_, rfl⟩⟩, rfl⟩
  have := subsingleton_carrier_hom (Y.2 j)
  exact ⟨⟨fun {_ _ _ _} => Subsingleton.elim _ _⟩, ⟨fun _ _ => Subsingleton.elim _ _⟩,
    preservesColimits_of_codiscrete (Y.2 j) _⟩

/-- Morphisms of families with the same index map are isomorphic. -/
theorem nonempty_hom₂ {X Y : PrOp.Fam.{w} k} (f g : X ⟶ Y) (h : Hom.index f = Hom.index g) :
    Nonempty (f ⟶ g) := by
  have := subsingleton_total_hom Y
  exact ⟨⟨NatIso.ofComponents (fun _ => ⟨fun _ => 0, fun _ => 0, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩) fun _ => Subsingleton.elim _ _, funext fun o => match o with
      | none => f.2.1.trans g.2.1.symm
      | some i => congrFun h i⟩⟩

/-- Two morphisms of families are isomorphic in at most one way. -/
theorem hom₂_subsingleton {X Y : PrOp.Fam.{w} k} (f g : X ⟶ Y) : Subsingleton (f ⟶ g) :=
  have := subsingleton_total_hom Y
  ⟨fun _ _ => hom₂_ext (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))⟩

theorem subsingleton_cellApp {X Y : PrOp.Fam.{w} k} {f : X ⟶ Y} {x : X.total} {y : Y.total}
    (a b : (Hom.functor f).obj x ⟶ y) : a = b :=
  (subsingleton_total_hom Y _ _).elim a b

/-- The index map of a morphism, as an arrow of pointed finite sets. -/
def indexArrow (A : Arr k) : Arrow FinPtd.{w+2} :=
  Arrow.mk ((indexFunctor k).map A.hom)

end Fam

/-- Triangles of families with the same sides are equal. -/
theorem tri_eq_of_arr {T T' : Tri k}
    (h₀ : (⟨T.pt₀, T.pt₁, T.hom₀₁⟩ : Arr k) = ⟨T'.pt₀, T'.pt₁, T'.hom₀₁⟩)
    (h₁ : (⟨T.pt₁, T.pt₂, T.hom₁₂⟩ : Arr k) = ⟨T'.pt₁, T'.pt₂, T'.hom₁₂⟩)
    (h₂ : (⟨T.pt₀, T.pt₂, T.hom₀₂⟩ : Arr k) = ⟨T'.pt₀, T'.pt₂, T'.hom₀₂⟩) : T = T' := by
  obtain ⟨X, Y, Z, f, g, e, c⟩ := T
  obtain ⟨X', Y', Z', f', g', e', c'⟩ := T'
  simp only [Arr.mk.injEq] at h₀ h₁ h₂
  obtain ⟨rfl, rfl, h₀⟩ := h₀
  obtain ⟨-, rfl, h₁⟩ := h₁
  obtain ⟨-, -, h₂⟩ := h₂
  obtain rfl := eq_of_heq h₀
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := (Fam.hom₂_subsingleton e (f ≫ g)).elim c c'
  rfl

/-- The diagram of families of a simplex. -/
abbrev orderData {m : ℕ} (S : (PrOp.{w} k) _⦋m⦌) : OrderData k (ULift.{w + 1} (Fin (m + 1))) :=
  OrderData.ofFunctor (show EnrichedFunctor SSet.{w + 1}
    (SimplicialThickening (ULift.{w + 1} (Fin (m + 1)))) (PrOp.Fam.{w} k) from S)

omit [Subsingleton k] in
/-- The diagram of a face or degeneracy is the restricted diagram. -/
theorem orderData_map {m l : ℕ} (g : ⦋l⦌ ⟶ ⦋m⦌) (S : (PrOp.{w} k) _⦋m⦌) :
    orderData ((PrOp.{w} k).map g.op S) = (orderData S).comap g.toOrderHom.uliftMap := by
  unfold orderData
  rw [← OrderData.ofFunctor_comp]
  rfl

/-- A simplex is determined by its edges. -/
theorem simplex_ext {m : ℕ} {S S' : (PrOp.{w} k) _⦋m⦌}
    (h : ∀ (i j : ULift.{w + 1} (Fin (m + 1))) (hij : i ≤ j),
      (orderData S).arr hij = (orderData S').arr hij) : S = S' := by
  have e : orderData S = orderData S' := OrderData.ext_of_tri fun i j l hij hjl =>
    tri_eq_of_arr (h i j hij) (h j l hjl) (h i l (hij.trans hjl))
  exact (OrderData.toFunctor_ofFunctor _).symm.trans
    ((congrArg OrderData.toFunctor e).trans (OrderData.toFunctor_ofFunctor _))

omit [Subsingleton k] in
/-- The map that forgets the categories sends an edge of a simplex to the index map of its
morphism. -/
theorem mk_map_proj_app {m : ℕ} (S : (PrOp.{w} k) _⦋m⦌) {i j : Fin (m + 1)} (hij : i ≤ j) :
    Arrow.mk (((proj k).app (op ⦋m⦌) S : ComposableArrows FinPtd.{w+2} m).map (homOfLE hij)) =
      Fam.indexArrow ((orderData S).arr (i := ⟨i⟩) (j := ⟨j⟩) hij) :=
  congrArg (fun f => Arrow.mk ((Fam.indexFunctor k).map f))
    (OrderData.homFunctor_obj_eq_underlying _ _).symm

section Fill

variable {m : ℕ}

variable (obj : Fin (m + 1) → PrOp.Fam.{w} k)
  (hom : ∀ i j : Fin (m + 1), i ≤ j → (obj i ⟶ obj j))

/-- Morphisms between the vertices of a simplex whose index maps compose are its edges. -/
def fill (hid : ∀ i, hom i i le_rfl = 𝟙 (obj i))
    (hcomp : ∀ {i j l} (h : i ≤ j) (h' : j ≤ l),
      Fam.Hom.index (hom i l (h.trans h')) = Fam.Hom.index (hom i j h ≫ hom j l h')) :
    OrderData k (ULift.{w + 1} (Fin (m + 1))) where
  obj i := obj i.down
  map {i j} h := hom i.down j.down h
  cell h h' := (Fam.nonempty_hom₂ _ _ (hcomp h h')).some
  map_refl i := hid i.down
  cell_refl_left _ := (Fam.hom₂_subsingleton _ _).elim _ _
  cell_refl_right _ := (Fam.hom₂_subsingleton _ _).elim _ _
  cocycle _ _ _ _ := Fam.subsingleton_cellApp _ _

end Fill

omit [CommRing k] [Subsingleton k] in
private theorem eqToHom_conj_comp {C : Type*} [Category C] {a a' b b' c c' : C} (p : a = a') (q : b = b')
    (r : c = c') (f : a' ⟶ b') (g : b' ⟶ c') :
    eqToHom p ≫ (f ≫ g) ≫ eqToHom r.symm =
      (eqToHom p ≫ f ≫ eqToHom q.symm) ≫ eqToHom q ≫ g ≫ eqToHom r.symm := by
  subst p q r
  simp

/-- Over the zero ring every edge is coCartesian for the map that forgets the categories. -/
theorem isCoCartesianEdge_proj (e : (PrOp.{w} k) _⦋1⦌) : IsCoCartesianEdge (proj k) e := by
  classical
  intro n σ₀ τ hσ₀ _
  let T : ComposableArrows FinPtd.{w+2} (n + 2) := SSet.yonedaEquiv τ
  -- the simplices of the horn
  let P : ∀ {l : ℕ}, (⦋l⦌ ⟶ ⦋n + 2⦌) → Prop := fun g =>
    SSet.stdSimplex.objEquiv.{w+2}.symm g ∈ (SSet.horn (n + 2) 0).obj _
  let s : ∀ {l : ℕ} (g : ⦋l⦌ ⟶ ⦋n + 2⦌), P g → (PrOp.{w} k) _⦋l⦌ := fun g hg =>
    σ₀.app _ ⟨_, hg⟩
  have hs : ∀ {l l' : ℕ} (f : ⦋l'⦌ ⟶ ⦋l⦌) (g : ⦋l⦌ ⟶ ⦋n + 2⦌) (hg : P g) (hfg : P (f ≫ g)),
      orderData (s (f ≫ g) hfg) = (orderData (s g hg)).comap f.toOrderHom.uliftMap :=
    fun f g hg hfg => Eq.trans (congrArg orderData (Eq.symm
      ((NatTrans.naturality_apply σ₀ f.op ⟨_, hg⟩).symm.trans rfl))) (orderData_map f _)
  have hsT : ∀ {l : ℕ} (g : ⦋l⦌ ⟶ ⦋n + 2⦌) (hg : P g),
      (proj k).app (op ⦋l⦌) (s g hg) = T.whiskerLeft (SimplexCategory.toCat.map g).toFunctor :=
    fun g hg => (congrArg (fun φ : (SSet.horn.{w+2} (n + 2) 0 : SSet) ⟶ NFin.{w+2} =>
      φ.app _ ⟨_, hg⟩) hσ₀).trans
        ((congrArg (τ.app _) (SSet.stdSimplex.objEquiv.{w+2}.injective
          (Category.comp_id g).symm)).trans
          (NatTrans.naturality_apply τ g.op (SSet.stdSimplex.objEquiv.{w+2}.symm (𝟙 _))))
  have mem : ∀ {l : ℕ} (g : ⦋l⦌ ⟶ ⦋n + 2⦌) (i j : Fin (l + 1)) (h : i ≤ j), P g →
      P (SimplexCategory.mkOfLe i j h ≫ g) := fun g i j h hg =>
    (SSet.horn (n + 2) 0).map (SimplexCategory.mkOfLe i j h).op hg
  have memPoint : ∀ i : Fin (n + 3), P (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ i) := fun i => by
    refine (SSet.mem_horn_iff _ _).2 fun h => ?_
    obtain ⟨a, ha0, hai⟩ : ∃ a : Fin (n + 3), a ≠ 0 ∧ a ≠ i := by
      by_cases h1 : i = 1
      · exact ⟨⟨2, by omega⟩, by simp [Fin.ext_iff], by simp [h1, Fin.ext_iff]⟩
      · exact ⟨1, by simp, fun h => h1 h.symm⟩
    rcases h.symm ▸ Set.mem_univ a with ⟨l, hl⟩ | ha
    · exact hai hl.symm
    · exact ha0 ha
  let obj : Fin (n + 3) → PrOp.Fam.{w} k := fun i =>
    (orderData (s _ (memPoint i))).obj ⟨0⟩
  have hobjT : ∀ i, FinPtd.of.{w+2} (obj i).1 = T.obj i := fun i =>
    congrArg (fun F : ComposableArrows FinPtd.{w+2} 0 => F.obj 0) (hsT _ (memPoint i))
  -- an edge of the horn between two vertices
  let edge : ∀ {i j : Fin (n + 3)} (h : i ≤ j), P (SimplexCategory.mkOfLe i j h) → Arr k :=
    fun h hh => (orderData (s _ hh)).arr (i := ⟨0⟩) (j := ⟨1⟩) (Fin.zero_le (1 : Fin 2))
  have hsrc : ∀ {i j} (h : i ≤ j) (hh : P (SimplexCategory.mkOfLe i j h)),
      (edge h hh).src = obj i ∧ (edge h hh).tgt = obj j := by
    intro i j h hh
    have e₀ : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.mkOfLe i j h =
        SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ i := SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun l => by fin_cases l; rfl))
    have e₁ : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.mkOfLe i j h =
        SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ j := SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun l => by fin_cases l; rfl))
    have key : ∀ {g g' : ⦋0⦌ ⟶ ⦋n + 2⦌}, g = g' → ∀ (hg : P g) (hg' : P g'),
        (orderData (s g hg)).obj ⟨0⟩ = (orderData (s g' hg')).obj ⟨0⟩ := by
      rintro g _ rfl hg hg'; rfl
    exact ⟨(congrArg (fun D : OrderData k (ULift.{w + 1} (Fin 1)) => D.obj ⟨0⟩)
        (hs (SimplexCategory.δ (1 : Fin 2)) _ hh (e₀ ▸ memPoint i))).symm.trans (key e₀ _ _),
      (congrArg (fun D : OrderData k (ULift.{w + 1} (Fin 1)) => D.obj ⟨0⟩)
        (hs (SimplexCategory.δ (0 : Fin 2)) _ hh (e₁ ▸ memPoint j))).symm.trans (key e₁ _ _)⟩
  have hedge : ∀ {i j} (h : i ≤ j) (hh : P (SimplexCategory.mkOfLe i j h)),
      Fam.indexArrow (edge h hh) = Arrow.mk (T.map (homOfLE h)) := fun h hh =>
    (mk_map_proj_app (s _ hh) (Fin.zero_le (1 : Fin 2))).symm.trans
      (congrArg (fun F : ComposableArrows FinPtd.{w+2} 1 =>
        Arrow.mk (F.map (homOfLE (Fin.zero_le (1 : Fin 2))))) (hsT _ hh))
  -- the morphism between two vertices
  have hex : ∀ i j (h : i ≤ j), ∃ f : obj i ⟶ obj j,
      Fam.indexArrow ⟨obj i, obj j, f⟩ = Arrow.mk (T.map (homOfLE h)) ∧
        ∀ hh, edge h hh = ⟨obj i, obj j, f⟩ := by
    intro i j h
    by_cases hh : P (SimplexCategory.mkOfLe i j h)
    · have e₂ : (⟨obj i, obj j, eqToHom (hsrc h hh).1.symm ≫ (edge h hh).hom ≫
          eqToHom (hsrc h hh).2⟩ : Arr k) = edge h hh := Arr.mk_eqToHom_comp _ _ _
      exact ⟨_, (congrArg Fam.indexArrow e₂).trans (hedge h hh), fun _ => e₂.symm⟩
    · obtain ⟨f, hf⟩ := Fam.exists_hom (obj i) (obj j)
        (eqToHom (hobjT i) ≫ T.map (homOfLE h) ≫ eqToHom (hobjT j).symm)
      refine ⟨f, ?_, fun h' => absurd h' hh⟩
      refine Arrow.ext (hobjT i) (hobjT j) ?_
      exact hf
  choose hom hhom hhorn using hex
  have hindex : ∀ i j (h : i ≤ j), (Fam.indexFunctor k).map (hom i j h) =
      eqToHom (hobjT i) ≫ T.map (homOfLE h) ≫ eqToHom (hobjT j).symm := fun i j h =>
    ((Arrow.mk_eq_mk_iff _ _).1 (hhom i j h)).2.2
  have hid : ∀ i, hom i i le_rfl = 𝟙 (obj i) := fun i => by
    have e₀ : SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ i =
        SimplexCategory.mkOfLe i i le_rfl := SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun l => by fin_cases l <;> rfl))
    have hh : P (SimplexCategory.mkOfLe i i le_rfl) :=
      e₀ ▸ (SSet.horn (n + 2) 0).map (SimplexCategory.σ (0 : Fin 1)).op (memPoint i)
    have key : ∀ {g : ⦋1⦌ ⟶ ⦋n + 2⦌}, g = SimplexCategory.mkOfLe i i le_rfl → ∀ hg : P g,
        edge le_rfl hh = (orderData (s g hg)).arr (i := ⟨0⟩) (j := ⟨1⟩)
          (Fin.zero_le (1 : Fin 2)) := by
      rintro _ rfl _; rfl
    refine Arr.hom_eq_of_eq ((hhorn i i le_rfl hh).symm.trans ((key e₀
      (e₀.symm ▸ hh)).trans ((congrArg (fun D : OrderData k _ => D.arr (i := ⟨0⟩) (j := ⟨1⟩)
        (Fin.zero_le (1 : Fin 2))) (hs _ _ (memPoint i) (e₀.symm ▸ hh))).trans ?_)))
    exact congrArg (Arr.mk _ _) ((orderData (s _ (memPoint i))).map_refl ⟨0⟩)
  have hcomp : ∀ {i j l} (h : i ≤ j) (h' : j ≤ l),
      Fam.Hom.index (hom i l (h.trans h')) = Fam.Hom.index (hom i j h ≫ hom j l h') := by
    intro i j l h h'
    have e₀ : T.map (homOfLE (h.trans h')) = T.map (homOfLE h) ≫ T.map (homOfLE h') := by
      rw [← T.map_comp]; rfl
    have key : (Fam.indexFunctor k).map (hom i l (h.trans h')) =
        (Fam.indexFunctor k).map (hom i j h ≫ hom j l h') := by
      rw [Functor.map_comp, hindex, hindex, hindex, e₀]
      exact eqToHom_conj_comp (hobjT i) (hobjT j) (hobjT l) _ _
    exact key
  let S : (PrOp.{w} k) _⦋n + 2⦌ := OrderData.toFunctor (fill obj hom hid hcomp)
  have hS : orderData S = fill obj hom hid hcomp := OrderData.ofFunctor_toFunctor _
  refine ⟨SSet.yonedaEquiv.symm S, NatTrans.ext (funext fun d =>
    ConcreteCategory.hom_ext _ _ fun x => ?_), SSet.yonedaEquiv.injective ?_⟩
  · obtain ⟨⟨l⟩⟩ := d
    obtain ⟨x, hx⟩ := x
    obtain ⟨g, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective x
    refine simplex_ext fun i j hij => ?_
    change (orderData ((PrOp.{w} k).map g.op S)).arr hij = (orderData (s g hx)).arr hij
    rw [orderData_map, hS]
    have e₀ : SimplexCategory.mkOfLe i.down j.down hij ≫ g = SimplexCategory.mkOfLe
        (g.toOrderHom i.down) (g.toOrderHom j.down) (g.toOrderHom.monotone hij) :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l <;> rfl))
    have key : ∀ {g' : ⦋1⦌ ⟶ ⦋n + 2⦌}, g' = SimplexCategory.mkOfLe (g.toOrderHom i.down)
        (g.toOrderHom j.down) (g.toOrderHom.monotone hij) → ∀ hg' : P g',
        (orderData (s g' hg')).arr (i := ⟨0⟩) (j := ⟨1⟩) (Fin.zero_le (1 : Fin 2)) =
          ⟨_, _, hom _ _ (g.toOrderHom.monotone hij)⟩ := by
      rintro _ rfl hg'; exact hhorn _ _ _ hg'
    refine (key e₀ (mem g i.down j.down hij hx)).symm.trans ?_
    exact congrArg (fun D : OrderData k (ULift.{w + 1} (Fin 2)) => D.arr (i := ⟨0⟩) (j := ⟨1⟩)
      (Fin.zero_le (1 : Fin 2))) (hs _ g hx (mem g i.down j.down hij hx))
  · refine (congrArg ((proj k).app _) (SSet.yonedaEquiv.apply_symm_apply S)).trans ?_
    refine CategoryTheory.Functor.ext (fun i => hobjT i) fun i j f => ?_
    have h₁ := (mk_map_proj_app S (leOfHom f)).trans
      (congrArg (fun D : OrderData k _ => Fam.indexArrow (D.arr (i := ⟨i⟩) (j := ⟨j⟩)
        (leOfHom f : i ≤ j))) hS)
    rw [show f = homOfLE (leOfHom f) from Subsingleton.elim _ _]
    exact ((Arrow.mk_eq_mk_iff _ _).1 (h₁.trans (hhom i j (leOfHom f)))).2.2

end PrTensor.PrOp

end
