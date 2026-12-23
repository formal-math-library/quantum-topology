import Canon.CobordismLurie.SegalDiagram
import Canon.Lemmas.HigherFusion.Pants.HomotopyFunctors
import Canon.Lemmas.Supplements.PresentableMorita.Duals.SpineLift

/-!
# The simplices with given vertices

The simplices with given vertices of a simplicial infinity-category with the Segal condition form an
infinity-category, and their homotopy categories a diagram over labelled simplices whose spine
functors are equivalences.

## Main definitions and results

* `Supplements.simplicesWith Φ n v`: the simplices with vertices `v`.
* `Supplements.familyDiagram Φ`: the diagram of their homotopy categories.
* `Supplements.IsSegalFamily.isSegalDiagram`: its spine functors are equivalences.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat CobordismLurie

noncomputable section

namespace Supplements

variable (Φ : SimplicialObject SSet.{u})

/-- The simplices with the vertices `v`. -/
def simplicesWith (n : ℕ) (v : Fin (n + 1) → Φ _⦋0⦌ _⦋0⦌) : (Φ _⦋n⦌).Subcomplex :=
  match n, v with
  | 1, v => arrowsBetween Φ (v 0) (v 1)
  | n, v => ⨅ j, fibre (vertexOf Φ n j) (v j)

variable {Φ}

/-- A map takes values in a fibre exactly when its image is constant. -/
theorem range_le_fibre_iff {K X S : SSet.{u}} {p : X ⟶ S} {s : S _⦋0⦌} {f : K ⟶ X} :
    SSet.Subcomplex.range f ≤ fibre p s ↔ f ≫ p = SSet.const s := by
  refine ⟨fun h => ?_, range_le_fibre p s f⟩
  rw [← SSet.Subcomplex.lift_ι f h, Category.assoc, fibre_ι_comp]
  rfl

/-- A map takes values in the simplices with the vertices `v` exactly when its vertices are
constant. -/
theorem range_le_simplicesWith_iff {K : SSet.{u}} {n : ℕ} {v : Fin (n + 1) → Φ _⦋0⦌ _⦋0⦌}
    {f : K ⟶ Φ _⦋n⦌} : SSet.Subcomplex.range f ≤ simplicesWith Φ n v ↔
      ∀ j, f ≫ vertexOf Φ n j = SSet.const (v j) := by
  unfold simplicesWith
  split
  · rename_i v
    refine range_le_fibre_iff.trans (Iff.trans ?_ Fin.forall_fin_two.symm)
    rw [vertexOf_one_zero, vertexOf_one_one, comp_lift]
    exact ⟨fun h => ⟨(lift_fst _ _).symm.trans (congrArg (· ≫ fst _ _) h),
      (lift_snd _ _).symm.trans (congrArg (· ≫ snd _ _) h)⟩, fun h => congrArg₂ lift h.1 h.2⟩
  · rw [le_iInf_iff]
    exact forall_congr' fun j => range_le_fibre_iff

/-- A simplex has the vertices `v` exactly when its vertices are those. -/
theorem mem_simplicesWith_iff {n : ℕ} {v : Fin (n + 1) → Φ _⦋0⦌ _⦋0⦌} {x : Φ _⦋n⦌ _⦋0⦌} :
    x ∈ (simplicesWith Φ n v).obj (op ⦋0⦌) ↔ ∀ j, (vertexOf Φ n j).app _ x = v j := by
  unfold simplicesWith
  split
  · rename_i v
    refine (vertex_mem_fibre_iff _ _ _).trans (Iff.trans ?_ Fin.forall_fin_two.symm)
    rw [vertexOf_one_zero, vertexOf_one_one]
    exact Prod.ext_iff
  · exact (by simp : _ ↔ ∀ j, x ∈ (fibre (vertexOf Φ _ j) _).obj (op ⦋0⦌)).trans
      (forall_congr' fun j => vertex_mem_fibre_iff _ _ _)

/-- The vertices of the simplices with the vertices `v`. -/
theorem simplicesWith_ι_vertexOf (n : ℕ) (v : Fin (n + 1) → Φ _⦋0⦌ _⦋0⦌) (j : Fin (n + 1)) :
    (simplicesWith Φ n v).ι ≫ vertexOf Φ n j = SSet.const (v j) :=
  range_le_simplicesWith_iff.1 (by rintro k _ ⟨x, rfl⟩; exact x.2) j

open LabelledSimplex

/-- The map of simplices with given vertices under a map of labelled simplices. -/
def simplicesWithMap {s t : LabelledSimplex (Φ _⦋0⦌ _⦋0⦌)} (f : s ⟶ t) :
    (simplicesWith Φ t.len t.vert : SSet.{u}) ⟶ simplicesWith Φ s.len s.vert :=
  SSet.Subcomplex.lift ((simplicesWith Φ t.len t.vert).ι ≫ Φ.map f.1.op)
    (range_le_simplicesWith_iff.2 fun j => by
      rw [Category.assoc, vertexOf, ← Φ.map_comp, ← op_comp, SimplexCategory.const_comp]
      exact (simplicesWith_ι_vertexOf _ _ _).trans (congrArg SSet.const (f.2 j)))

/-- The map of simplices with given vertices is the operator. -/
@[reassoc]
theorem simplicesWithMap_ι {s t : LabelledSimplex (Φ _⦋0⦌ _⦋0⦌)} (f : s ⟶ t) :
    simplicesWithMap f ≫ (simplicesWith Φ s.len s.vert).ι =
      (simplicesWith Φ t.len t.vert).ι ≫ Φ.map f.1.op :=
  rfl

variable (Φ)

/-- The simplices with given vertices, as a functor of labelled simplices. -/
def simplicesFunctor : (LabelledSimplex (Φ _⦋0⦌ _⦋0⦌))ᵒᵖ ⥤ SSet.{u} where
  obj s := simplicesWith Φ s.unop.len s.unop.vert
  map f := simplicesWithMap f.unop
  map_id s := by
    rw [← cancel_mono (simplicesWith Φ s.unop.len s.unop.vert).ι]
    exact (congrArg (_ ≫ ·) (Φ.map_id _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  map_comp {s t r} f g := by
    rw [← cancel_mono (simplicesWith Φ r.unop.len r.unop.vert).ι, Category.assoc,
      simplicesWithMap_ι, simplicesWithMap_ι, simplicesWithMap_ι_assoc, ← Φ.map_comp]
    rfl

/-- The diagram of the homotopy categories of the simplices with given vertices. -/
def familyDiagram : (LabelledSimplex (Φ _⦋0⦌ _⦋0⦌))ᵒᵖ ⥤ Cat.{u, u} :=
  simplicesFunctor Φ ⋙ SSet.hoFunctor

variable {Φ}

/-- Simplices with given vertices extend along their spines. -/
theorem IsSegalFamily.exists_lift_over (hΦ : IsSegalFamily Φ)
    (s : LabelledSimplex (Φ _⦋0⦌ _⦋0⦌)) {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
    (u : K ⟶ (simplicesWith Φ s.len s.vert : SSet.{u}))
    (v : ∀ j : Fin s.len, L ⟶ (simplicesWith Φ 1 ![s.vert j.castSucc, s.vert j.succ] : SSet.{u}))
    (h : ∀ j, i ≫ v j = u ≫ simplicesWithMap (s.spineEdge j)) :
    ∃ w : L ⟶ (simplicesWith Φ s.len s.vert : SSet.{u}), i ≫ w = u ∧
      ∀ j, w ≫ simplicesWithMap (s.spineEdge j) = v j := by
  let e (j : Fin s.len) := simplicesWith Φ 1 ![s.vert j.castSucc, s.vert j.succ]
  obtain ⟨w, hw, hw₀, hw₁⟩ := hΦ.exists_lift i s.len (u ≫ (simplicesWith Φ s.len s.vert).ι)
    (fun j => SSet.const (s.vert j)) (fun j => v j ≫ (e j).ι)
    (fun j => by rw [Category.assoc, simplicesWith_ι_vertexOf]; rfl)
    (fun j => (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (e j).ι) (h j)).trans rfl))
    (fun j => by
      have := simplicesWith_ι_vertexOf (Φ := Φ) 1 ![s.vert j.castSucc, s.vert j.succ] 0
      rw [vertexOf_one_zero] at this
      exact (Category.assoc _ _ _).trans (congrArg (v j ≫ ·) this))
    (fun j => by
      have := simplicesWith_ι_vertexOf (Φ := Φ) 1 ![s.vert j.castSucc, s.vert j.succ] 1
      rw [vertexOf_one_one] at this
      exact (Category.assoc _ _ _).trans (congrArg (v j ≫ ·) this))
  exact ⟨SSet.Subcomplex.lift w (range_le_simplicesWith_iff.2 hw₀),
    (cancel_mono (simplicesWith Φ s.len s.vert).ι).1 hw, fun j => (cancel_mono (e j).ι).1 (hw₁ j)⟩

/-- A map into a product lifts against monomorphisms if families of maps lift. -/
theorem rlp_pi_lift {X : SSet.{u}} {m : ℕ} {Y : Fin m → SSet.{u}} (q : ∀ j, X ⟶ Y j)
    (h : ∀ {K L : SSet.{u}} (i : K ⟶ L) [Mono i] (u : K ⟶ X) (v : ∀ j, L ⟶ Y j),
      (∀ j, i ≫ v j = u ≫ q j) → ∃ w : L ⟶ X, i ≫ w = u ∧ ∀ j, w ≫ q j = v j) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (Pi.lift q) := by
  intro K L i hi
  have : Mono i := hi
  refine ⟨fun {u v} sq => ?_⟩
  obtain ⟨w, hw, hw'⟩ := h i u (fun j => v ≫ Pi.π Y j) fun j => by
    rw [← Category.assoc, ← sq.w, Category.assoc, Pi.lift_π]
  exact ⟨⟨w, hw, Pi.hom_ext _ _ fun j => by rw [Category.assoc, Pi.lift_π, hw']⟩⟩

/-- The spine functors of the diagram of homotopy categories are equivalences. -/
theorem IsSegalFamily.isSegalDiagram (hΦ : IsSegalFamily Φ) : IsSegalDiagram (familyDiagram Φ) := by
  intro s
  let Y (j : Fin s.len) : SSet.{u} := simplicesWith Φ 1 ![s.vert j.castSucc, s.vert j.succ]
  let q (j : Fin s.len) : (simplicesWith Φ s.len s.vert : SSet.{u}) ⟶ Y j :=
    simplicesWithMap (s.spineEdge j)
  have h₁ := HigherFusion.Pants.isEquivalence_hoFunctor_map
    (rlp_pi_lift q fun i _ u v h => hΦ.exists_lift_over s i u v h)
  have h₂ := HigherFusion.Pants.isEquivalence_pi'_hoFunctor Y
  have h : (SSet.hoFunctor.map (Pi.lift q)).toFunctor ⋙
      Functor.pi' (fun i => (SSet.hoFunctor.map (Pi.π Y i)).toFunctor) =
        spine (familyDiagram Φ) s := Functor.pi_ext _ _ fun i =>
    (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp (Pi.lift q) (Pi.π Y i))).symm.trans
      (congrArg (fun f => (SSet.hoFunctor.map f).toFunctor) (Pi.lift_π q i))
  exact h ▸ @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₁ h₂

/-- The simplices with given vertices form an infinity-category. -/
theorem IsSegalFamily.quasicategory_simplicesWith (hΦ : IsSegalFamily Φ)
    (s : LabelledSimplex (Φ _⦋0⦌ _⦋0⦌)) :
    SSet.Quasicategory (simplicesWith Φ s.len s.vert : SSet.{u}) where
  hornFilling' n i σ h₀ hn := by
    have := hΦ.isIsofibration_ends.2.2.1
    have h (j : Fin s.len) : SSet.Quasicategory
        (simplicesWith Φ 1 ![s.vert j.castSucc, s.vert j.succ] : SSet.{u}) :=
      quasicategory_fibre (segalFamilyEnds Φ) _
    choose v hv using fun j => SSet.Quasicategory.hornFilling h₀ hn
      (σ ≫ simplicesWithMap (s.spineEdge j))
    obtain ⟨w, hw, -⟩ := hΦ.exists_lift_over s _ σ v fun j => (hv j).symm
    exact ⟨w, hw.symm⟩

/-- A simplex with given vertices, as an object of the diagram. -/
abbrev simplexObj {s : LabelledSimplex (Φ _⦋0⦌ _⦋0⦌)}
    (x : (simplicesWith Φ s.len s.vert : SSet.{u}) _⦋0⦌) : level (familyDiagram Φ) s :=
  SSet.Truncated.HomotopyCategory.mk
    (V := (SSet.truncation 2).obj (simplicesWith Φ s.len s.vert : SSet.{u})) x

/-- The class of an edge of simplices with given vertices. -/
abbrev simplexHom {s : LabelledSimplex (Φ _⦋0⦌ _⦋0⦌)}
    {x y : (simplicesWith Φ s.len s.vert : SSet.{u}) _⦋0⦌} (e : SSet.Edge x y) :
    simplexObj x ⟶ simplexObj y :=
  SSet.Truncated.HomotopyCategory.homMk e.toTruncated

/-- Maps of labelled simplices act by the operators. -/
theorem pr_simplexObj {s t : LabelledSimplex (Φ _⦋0⦌ _⦋0⦌)} (f : s ⟶ t)
    (x : (simplicesWith Φ t.len t.vert : SSet.{u}) _⦋0⦌) :
    (pr (familyDiagram Φ) f).obj (simplexObj x) = simplexObj ((simplicesWithMap f).app _ x) :=
  rfl

/-- Maps of labelled simplices act by the operators on edges. -/
theorem pr_simplexHom {s t : LabelledSimplex (Φ _⦋0⦌ _⦋0⦌)} (f : s ⟶ t)
    {x y : (simplicesWith Φ t.len t.vert : SSet.{u}) _⦋0⦌} (e : SSet.Edge x y) :
    (pr (familyDiagram Φ) f).map (simplexHom e) = simplexHom (e.map (simplicesWithMap f)) :=
  rfl

end Supplements

end
