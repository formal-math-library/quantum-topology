import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.Extensions
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# The chains that end in a tower of vertices

Let `b₀ → b₁ → …` be a tower of vertices and edges in degree zero of a bisimplicial set with unique
extensions by edges. The chains that end at `b_i` form a bisimplicial set over the given one by
forgetting the last vertex, and the edges of the tower send it to the next. Their colimit is the
nerve of the categories of elements of the presheaves `A ↦ colim_i Hom(A, b_i)`; it lifts uniquely
from the last vertex.

## Main definitions

* `StableMappingClass.GroupCompletion.Tower`: towers of vertices and edges.
* `StableMappingClass.GroupCompletion.Tower.stage`, `Tower.link`: chains ending at one vertex.
* `StableMappingClass.GroupCompletion.Tower.total`, `Tower.forget`: the colimit and its map.

## Main results

* `StableMappingClass.GroupCompletion.Tower.liftsUniquely_forget`
-/

universe u

open CategoryTheory Simplicial Opposite Limits
open CobordismProgram.Bisimplicial

noncomputable section

namespace StableMappingClass.GroupCompletion

variable (Z : SimplexCategoryᵒᵖ ⥤ SSet.{u})

/-- Vertices of degree zero joined successively by edges. -/
structure Tower where
  /-- The vertices. -/
  vertex : ℕ → (Δ[0] ⟶ Z.obj (op ⦋0⦌))
  /-- The edges. -/
  edge : ℕ → (Δ[0] ⟶ Z.obj (op ⦋1⦌))
  /-- An edge begins at its vertex. -/
  edge_src : ∀ i, edge i ≫ Z.map (SimplexCategory.δ 1).op = vertex i
  /-- An edge ends at the next vertex. -/
  edge_tgt : ∀ i, edge i ≫ Z.map (SimplexCategory.δ 0).op = vertex (i + 1)

variable {Z}

/-- The simplex of the point. -/
def point (l : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{u}).obj l :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _)

/-- The point is natural. -/
theorem map_point {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l') :
    (Δ[0] : SSet.{u}).map f (point l) = point l' :=
  SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- A map out of the point takes natural values. -/
theorem map_app_point {K : SSet.{u}} (c : Δ[0] ⟶ K) {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l') :
    K.map f (c.app l (point l)) = c.app l' (point l') := by
  rw [← NatTrans.naturality_apply, map_point]

variable (T : Tower Z)

namespace Tower

/-- The chains of degree `p` with one more vertex, the last being the `i`th of the tower. -/
def stageObj (i p : ℕ) : (Z.obj (op ⦋p + 1⦌)).Subcomplex where
  obj l := {x | act Z (lastVertex (p + 1)) x = (T.vertex i).app l (point l)}
  map {l l'} f x hx := by
    change act Z (lastVertex (p + 1)) _ = _
    rw [← map_act, show act Z (lastVertex (p + 1)) x = (T.vertex i).app l (point l) from hx,
      map_app_point]

/-- An operator on the chains ending at a vertex of the tower. -/
def stageMap (i : ℕ) {p q : ℕ} (θ : (⦋q⦌ : SimplexCategory) ⟶ ⦋p⦌) :
    (T.stageObj i p : SSet.{u}) ⟶ T.stageObj i q :=
  SSet.Subcomplex.lift ((T.stageObj i p).ι ≫ Z.map (extendLast θ).op) (by
    rintro l - ⟨x, rfl⟩
    change act Z (lastVertex (q + 1)) (act Z (extendLast θ) x.1) = _
    rw [← act_comp, lastVertex_extendLast]
    exact x.2)

/-- The bisimplicial set of the chains ending at the `i`th vertex of the tower. -/
def stage (i : ℕ) : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj a := T.stageObj i a.unop.len
  map {a a'} f := T.stageMap i (p := a.unop.len) (q := a'.unop.len) f.unop
  map_id a := by
    ext l x
    refine Subtype.ext ?_
    change act Z (extendLast (𝟙 (⦋a.unop.len⦌ : SimplexCategory))) x.1 = x.1
    rw [extendLast_id, act_id]
  map_comp {a a' a''} f g := by
    ext l x
    refine Subtype.ext ?_
    exact (congrArg (fun θ => act Z θ x.1) (extendLast_comp (l := a''.unop.len) (m := a'.unop.len)
      (n := a.unop.len) g.unop f.unop)).trans (act_comp Z _ _ x.1)

/-- Forgetting the last vertex. -/
def stageForget (i : ℕ) : T.stage i ⟶ Z where
  app a := (T.stageObj i a.unop.len).ι ≫ Z.map (front a.unop.len).op
  naturality a a' f := by
    ext l x
    change act Z (front a'.unop.len) (act Z (extendLast f.unop) x.1) =
      act Z f.unop (act Z (front a.unop.len) x.1)
    rw [← act_comp, front_extendLast, act_comp]

variable {T} (hZ : HasExtensions Z) {i p : ℕ} {l : SimplexCategoryᵒᵖ}

include hZ in
/-- A chain ending in the tower extends by the edge of the tower. -/
theorem exists_extension (x : (T.stageObj i p : SSet.{u}).obj l) :
    ∃! w, act Z (front (p + 1)) w = x.1 ∧
      act Z (lastEdge (p + 1)) w = (T.edge i).app l (point l) :=
  hZ (p + 1) l x.1 _ ((ConcreteCategory.congr_hom (NatTrans.congr_app (T.edge_src i) l) _).trans
    x.2.symm)

/-- A chain prolonged by the edge of the tower to the next vertex. -/
def linkFun (x : (T.stageObj i p : SSet.{u}).obj l) : (T.stageObj (i + 1) p : SSet.{u}).obj l :=
  ⟨act Z (extendLast (front p)) (exists_extension hZ x).choose, by
    change act Z (lastVertex (p + 1)) _ = _
    rw [← act_comp, lastVertex_extendLast, ← δ_lastEdge, act_comp,
      (exists_extension hZ x).choose_spec.1.2]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (T.edge_tgt i) l) _⟩

/-- The prolonged chain is the face of any extension. -/
theorem linkFun_eq (x : (T.stageObj i p : SSet.{u}).obj l)
    {w : (Z.obj (op ⦋p + 1 + 1⦌)).obj l} (h₁ : act Z (front (p + 1)) w = x.1)
    (h₂ : act Z (lastEdge (p + 1)) w = (T.edge i).app l (point l)) :
    (linkFun hZ x).1 = act Z (extendLast (front p)) w :=
  congrArg _ ((exists_extension hZ x).unique (exists_extension hZ x).choose_spec.1 ⟨h₁, h₂⟩)

variable (T) in
/-- The prolongation by the edges of the tower. -/
def link (i : ℕ) : T.stage i ⟶ T.stage (i + 1) where
  app a :=
    { app := fun l => ↾(linkFun hZ (p := a.unop.len))
      naturality := fun l l' f => by
        ext x
        refine Subtype.ext ?_
        obtain ⟨h₁, h₂⟩ := (exists_extension hZ x).choose_spec.1
        refine (linkFun_eq hZ _
          (w := (Z.obj (op ⦋a.unop.len + 1 + 1⦌)).map f (exists_extension hZ x).choose)
          ?_ ?_).trans (map_act Z _ f _).symm
        · rw [← map_act, h₁]
          rfl
        · rw [← map_act, h₂, map_app_point] }
  naturality a a' f := by
    ext l x
    refine Subtype.ext ?_
    obtain ⟨h₁, h₂⟩ := (exists_extension hZ x).choose_spec.1
    refine (linkFun_eq hZ _ (w := act Z (extendLast (extendLast (m := a'.unop.len)
      (n := a.unop.len) f.unop)) (exists_extension hZ x).choose) ?_ ?_).trans ?_
    · rw [← act_comp, front_extendLast, act_comp, h₁]
      rfl
    · rw [← act_comp, lastEdge_extendLast]
      exact h₂
    · change _ = act Z (extendLast f.unop) (linkFun hZ x).1
      rw [linkFun_eq hZ x h₁ h₂, ← act_comp, ← act_comp, ← extendLast_comp, ← extendLast_comp,
        front_extendLast]

include hZ in
/-- Prolonging does not change what is left after forgetting the last vertex. -/
theorem link_stageForget (i : ℕ) : T.link hZ i ≫ T.stageForget (i + 1) = T.stageForget i := by
  ext a l x
  obtain ⟨h₁, h₂⟩ := (exists_extension hZ x).choose_spec.1
  change act Z (front _) (linkFun hZ x).1 = act Z (front _) x.1
  rw [linkFun_eq hZ x h₁ h₂, ← act_comp, front_extendLast, act_comp, h₁]

variable (T)

/-- The sequence of the chains ending in the tower. -/
def sequence : ℕ ⥤ (SimplexCategoryᵒᵖ ⥤ SSet.{u}) :=
  Functor.ofSequence (X := T.stage) (T.link hZ)

/-- The chains ending in the tower, modulo prolongation. -/
def total : SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  colimit (T.sequence hZ)

/-- A chain ending at one vertex of the tower gives one of the colimit. -/
def toTotal (i : ℕ) : T.stage i ⟶ T.total hZ :=
  colimit.ι (T.sequence hZ) i

/-- Forgetting the last vertex, on the colimit. -/
def forget : T.total hZ ⟶ Z :=
  colimit.desc (T.sequence hZ)
    { pt := Z
      ι := NatTrans.ofSequence (G := (Functor.const ℕ).obj Z) T.stageForget fun i =>
        (congrArg (· ≫ T.stageForget (i + 1))
          (Functor.ofSequence_map_homOfLE_succ (X := T.stage) (T.link hZ) i)).trans
          ((link_stageForget hZ i).trans (Category.comp_id _).symm) }

/-- On each stage the map forgets the last vertex. -/
theorem toTotal_forget (i : ℕ) : T.toTotal hZ i ≫ T.forget hZ = T.stageForget i :=
  colimit.ι_desc _ i

/-- The values of the colimit are the colimits of the values. -/
def isColimitTotal (a : SimplexCategoryᵒᵖ) (l : SimplexCategoryᵒᵖ) :
    IsColimit (((evaluation _ SSet.{u}).obj a ⋙ (evaluation _ (Type u)).obj l).mapCocone
      (colimit.cocone (T.sequence hZ))) :=
  isColimitOfPreserves ((evaluation _ SSet.{u}).obj a ⋙ (evaluation _ (Type u)).obj l)
    (colimit.isColimit _)

/-- Every chain of the colimit comes from one stage. -/
theorem exists_toTotal_eq (a l : SimplexCategoryᵒᵖ) (y : ((T.total hZ).obj a).obj l) :
    ∃ i x, ((T.toTotal hZ i).app a).app l x = y :=
  Types.jointly_surjective_of_isColimit (T.isColimitTotal hZ a l) y

/-- The edge given by the last vertex of a chain ending in the tower. -/
theorem act_lastVertex_val (i m : ℕ) {l : SimplexCategoryᵒᵖ}
    (x : ((T.stage i).obj (op ⦋m⦌)).obj l) :
    (act (T.stage i) (lastVertex m) x).1 = act Z (lastEdge m) x.1 := by
  change act Z (extendLast (lastVertex m)) x.1 = _
  congr 1
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_))
  fin_cases k
  · exact extendLast_castSucc _ 0
  · exact extendLast_last _

include hZ in
/-- The chains ending at one vertex of the tower lift uniquely from the last vertex. -/
theorem liftsUniquely_stageForget (i : ℕ) : LiftsUniquely (T.stageForget i) := by
  intro n l z e he
  obtain ⟨y, ⟨hy₁, hy₂⟩, huniq⟩ := hZ n l z e.1 he
  have hym : y ∈ (T.stageObj i n).obj l := by
    change act Z (lastVertex (n + 1)) y = _
    rw [← δ_lastEdge, act_comp, hy₂]
    refine (congrArg (fun g => act Z g e.1)
      (?_ : SimplexCategory.δ 0 = lastVertex (0 + 1))).trans e.2
    ext k
    fin_cases k
    rfl
  exact ⟨⟨y, hym⟩, ⟨hy₁, Subtype.ext ((T.act_lastVertex_val i n _).trans hy₂)⟩,
    fun x ⟨hx₁, hx₂⟩ => Subtype.ext (huniq x.1
      ⟨hx₁, (T.act_lastVertex_val i n x).symm.trans (congrArg Subtype.val hx₂)⟩)⟩

/-- **The colimit lifts uniquely from the last vertex.** -/
theorem liftsUniquely_forget : LiftsUniquely (T.forget hZ) := by
  intro n l z w hw
  obtain ⟨i, e, rfl⟩ := T.exists_toTotal_eq hZ _ l w
  have he : act Z (front 0) e.1 = act Z (lastVertex n) z :=
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (T.toTotal_forget hZ i) (op ⦋0⦌)) l) e).symm.trans hw)
  have happ : ∀ (j : ℕ) (x : ((T.stage j).obj (op ⦋n⦌)).obj l),
      ((T.forget hZ).app _).app l (((T.toTotal hZ j).app _).app l x) = act Z (front n) x.1 :=
    fun j x => ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (T.toTotal_forget hZ j) (op ⦋n⦌)) l) x
  have hlast : ∀ (j : ℕ) (x : ((T.stage j).obj (op ⦋n⦌)).obj l),
      act (T.total hZ) (lastVertex n) (((T.toTotal hZ j).app _).app l x) =
        ((T.toTotal hZ j).app _).app l (act (T.stage j) (lastVertex n) x) := fun j x =>
    (app_act (T.toTotal hZ j) (lastVertex n) x).symm
  obtain ⟨y₀, ⟨hy₁, hy₂⟩, -⟩ := T.liftsUniquely_stageForget hZ i n l z e he
  refine ⟨((T.toTotal hZ i).app _).app l y₀, ⟨(happ i y₀).trans hy₁, (hlast i y₀).trans
    (congrArg (((T.toTotal hZ i).app _).app l) hy₂)⟩, ?_⟩
  rintro Y ⟨hY₁, hY₂⟩
  obtain ⟨j, x, rfl⟩ := T.exists_toTotal_eq hZ _ l Y
  obtain ⟨r, f, g, hr⟩ := (Types.FilteredColimit.isColimit_eq_iff _
    (T.isColimitTotal hZ (op ⦋0⦌) l)).1 ((hlast j x).symm.trans hY₂)
  let M : T.stage j ⟶ T.stage r := (T.sequence hZ).map f
  let N : T.stage i ⟶ T.stage r := (T.sequence hZ).map g
  have hM : M ≫ T.toTotal hZ r = T.toTotal hZ j := colimit.w (T.sequence hZ) f
  have hN : N ≫ T.toTotal hZ r = T.toTotal hZ i := colimit.w (T.sequence hZ) g
  have hMx : ((T.toTotal hZ r).app _).app l ((M.app _).app l x) =
      ((T.toTotal hZ j).app (op ⦋n⦌)).app l x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hM (op ⦋n⦌)) l) x
  have hNy : ((T.toTotal hZ r).app _).app l ((N.app _).app l y₀) =
      ((T.toTotal hZ i).app (op ⦋n⦌)).app l y₀ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hN (op ⦋n⦌)) l) y₀
  refine hMx.symm.trans (Eq.trans (congrArg _ (Subtype.ext (hZ.ext ?_ ?_))) hNy)
  · refine ((happ r _).symm.trans ((congrArg _ hMx).trans hY₁)).trans ?_
    exact ((happ r _).symm.trans ((congrArg _ hNy).trans ((happ i y₀).trans hy₁))).symm
  · refine (T.act_lastVertex_val r n _).symm.trans
      (Eq.trans (congrArg Subtype.val ?_) (T.act_lastVertex_val r n _))
    rw [← app_act M, ← app_act N, hy₂]
    exact hr

end Tower

end StableMappingClass.GroupCompletion
