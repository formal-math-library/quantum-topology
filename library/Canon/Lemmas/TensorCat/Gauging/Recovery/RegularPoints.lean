/-
The points of the algebra of functions on the group in an equivariantization.
-/
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationFiber
import Canon.TensorCat.Gauging.RepEmbedding
import Canon.Lemmas.Bimod.PointAction
import Canon.Lemmas.TensorCat.Equivariantization

/-!
# The points of the regular algebra in an equivariantization

For an action of a finite group `G` on a linear monoidal category `C` and a central functor from
the representations of `G` to the equivariantization whose underlying functor is `V ↦ V ⊗ 𝟙`, the
algebra `A` of functions on `G` is spanned in `C` by orthogonal idempotent points indexed by `G`,
which the structure morphisms move by left and the translations by right multiplication.

## Main definitions

* `TensorCat.Gauging.RegularPoints T`: such points, with their coordinates.

`TensorCat.Gauging.exists_regularPoints` gives those at the delta functions.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u w

namespace TensorCat.Gauging

variable {k : Type w} [Field k] {G : Type w} [Group G] [Fintype G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] {a : GroupAction G C}

/-- Orthogonal idempotent points of the regular algebra that span it in `C`, moved by the
structure morphisms and by the translations. -/
structure RegularPoints (T : CentralFunctor (Rep.FinDim k G) (Equivariant a)) where
  /-- The point of an element of the group. -/
  point : G → (𝟙_ C ⟶ T.regularAlgebra.X.obj)
  /-- The coordinate at an element of the group. -/
  copoint : G → (T.regularAlgebra.X.obj ⟶ 𝟙_ C)
  /-- The points span the algebra. -/
  sum_copoint_point : ∑ x, copoint x ≫ point x = 𝟙 T.regularAlgebra.X.obj
  /-- The coordinates of the points. -/
  point_copoint (x y : G) : point x ≫ copoint y = if x = y then 𝟙 (𝟙_ C) else 0
  /-- The points are orthogonal idempotents. -/
  point_mul (x y : G) : (point x ⊗ₘ point y) ≫ (MonObj.mul (X := T.regularAlgebra.X)).1 =
    if x = y then (λ_ (𝟙_ C)).hom ≫ point x else 0
  /-- The points sum to the unit. -/
  sum_point : ∑ x, point x = (MonObj.one (X := T.regularAlgebra.X)).1
  /-- The structure morphisms move the points by left multiplication. -/
  map_point (h x : G) :
    ε (a.F h) ≫ (a.F h).map (point x) ≫ (T.regularAlgebra.X.u h).hom = point (h * x)
  /-- The translations move the points by right multiplication. -/
  point_translation (x g : G) :
    point x ≫ (T.regularTranslation g).hom.1 = point (x * g⁻¹)

namespace RegularPoints

variable {T : CentralFunctor (Rep.FinDim k G) (Equivariant a)} (P : RegularPoints T)

/-- The translate of a point followed by the structure morphism. -/
theorem map_point' (h x : G) :
    (a.F h).map (P.point x) ≫ (T.regularAlgebra.X.u h).hom = η (a.F h) ≫ P.point (h * x) := by
  rw [← P.map_point h x, Functor.Monoidal.η_ε_assoc]

/-- The structure morphisms move the coordinates by left multiplication. -/
theorem u_comp_copoint [∀ g, (a.F g).Additive] (h x : G) :
    (T.regularAlgebra.X.u h).hom ≫ P.copoint (h * x) =
      (a.F h).map (P.copoint x) ≫ η (a.F h) := by
  calc (T.regularAlgebra.X.u h).hom ≫ P.copoint (h * x)
      = (a.F h).map (∑ y, P.copoint y ≫ P.point y) ≫
          (T.regularAlgebra.X.u h).hom ≫ P.copoint (h * x) := by
        rw [P.sum_copoint_point, CategoryTheory.Functor.map_id, Category.id_comp]
    _ = ∑ y, (a.F h).map (P.copoint y) ≫ η (a.F h) ≫
          (if h * y = h * x then 𝟙 (𝟙_ C) else 0) := by
        rw [Functor.map_sum, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun y _ => by
          rw [Functor.map_comp, Category.assoc, reassoc_of% P.map_point' h y, P.point_copoint]
    _ = _ := by
        rw [Finset.sum_eq_single x]
        · rw [if_pos rfl, Category.comp_id]
        · intro y _ hy
          rw [if_neg (fun e => hy (mul_left_cancel e)), comp_zero, comp_zero]
        · intro hx
          exact absurd (Finset.mem_univ x) hx

end RegularPoints

section RepEmbedding

variable [Linear k C]
  (T : CentralFunctor (Rep.FinDim k G) (Equivariant a))

/-- The regular algebra has points at the delta functions when the functor under the central
functor is `V ↦ V ⊗ 𝟙` through maps `e`. -/
theorem exists_regularPoints
    {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
      (𝟙_ C ⟶ ((T.toFunctor ⋙ Center.forget (Equivariant a)).obj V).obj)}
    (he : Equivariant.IsRepEmbeddingVia (T.toFunctor ⋙ Center.forget (Equivariant a)) e) :
    ∃ P : RegularPoints T, ∀ x, P.point x =
      e (Rep.FinDim.regularAlgebraMon k G).X (Pi.single x (1 : k) : G → k) := by
  obtain ⟨hnat, hbij, hequiv, hunit, hmul⟩ := he
  let F := T.toFunctor ⋙ Center.forget (Equivariant a)
  let A₀ := (Rep.FinDim.regularAlgebraMon k G).X
  let d : G → A₀.obj.V := fun x => (Pi.single x (1 : k) : G → k)
  let p : G → (𝟙_ C ⟶ (F.obj A₀).obj) := fun x => e A₀ (d x)
  -- every element is a combination of the delta functions
  have hd : ∀ f : G → k, e A₀ f = ∑ x, f x • p x := fun f => by
    conv_lhs => rw [show f = ∑ x, f x • (Pi.single x (1 : k) : G → k) from by
      rw [← Finset.univ_sum_single f]
      refine Finset.sum_congr rfl fun x _ => ?_
      funext z
      simp [Pi.single_apply]]
    exact (map_sum (e A₀) _ _).trans (Finset.sum_congr rfl fun x _ => map_smul (e A₀) _ _)
  -- the coordinates
  let ev : G → (A₀.obj.V →ₗ[k] (𝟙_ C ⟶ 𝟙_ C)) := fun y =>
    (LinearMap.toSpanSingleton k (𝟙_ C ⟶ 𝟙_ C) (𝟙 (𝟙_ C))).comp
      (LinearMap.proj y : (G → k) →ₗ[k] k)
  choose q hq using fun y => (hbij A₀ (𝟙_ C)).2 (ev y)
  have hq' : ∀ (f : A₀.obj.V) y, e A₀ f ≫ q y = (f : G → k) y • 𝟙 (𝟙_ C) := fun f y =>
    LinearMap.congr_fun (hq y) f
  have hsum : ∑ x, q x ≫ p x = 𝟙 (F.obj A₀).obj := by
    refine (hbij A₀ _).1 (LinearMap.ext fun f => ?_)
    change e A₀ f ≫ (∑ x, q x ≫ p x) = e A₀ f ≫ 𝟙 _
    rw [Preadditive.comp_sum, Category.comp_id]
    refine Eq.trans ?_ (hd f).symm
    exact Finset.sum_congr rfl fun x _ => by
      rw [← Category.assoc, hq', Linear.smul_comp, Category.id_comp]
  refine ⟨{ point := p, copoint := q, sum_copoint_point := hsum, point_copoint := ?_,
            point_mul := ?_, sum_point := ?_, map_point := ?_, point_translation := ?_ },
          fun x => rfl⟩
  · intro x y
    refine (hq' (d x) y).trans ?_
    change (Pi.single x (1 : k) : G → k) y • _ = _
    by_cases h : x = y
    · subst h
      rw [Pi.single_eq_same, one_smul, if_pos rfl]
    · rw [Pi.single_eq_of_ne' h, zero_smul, if_neg h]
  · intro x y
    have h1 : (e A₀ (d x) ⊗ₘ e A₀ (d y)) ≫ (μ F A₀ A₀).1 =
        (λ_ (𝟙_ C)).hom ≫ e (A₀ ⊗ A₀) (d x ⊗ₜ[k] d y) := by
      rw [hmul, Iso.hom_inv_id_assoc]
    have h2 := hnat (A₀ ⊗ A₀) A₀ (MonObj.mul (X := A₀)) (d x ⊗ₜ[k] d y)
    change (e A₀ (d x) ⊗ₘ e A₀ (d y)) ≫ (μ F A₀ A₀).1 ≫ (F.map (MonObj.mul (X := A₀))).1 = _
    rw [reassoc_of% h1]
    refine (congrArg ((λ_ (𝟙_ C)).hom ≫ ·) h2.symm).trans ?_
    have h0 : (Pi.single x (1 : k) : G → k) * Pi.single y 1 =
        if x = y then (Pi.single x (1 : k) : G → k) else 0 := by
      funext z
      by_cases h : x = y
      · subst h; simp [Pi.single_apply]
      · rw [if_neg h]
        by_cases hz : z = x
        · subst hz; simp [h]
        · simp [hz]
    refine (congrArg (fun v => (λ_ (𝟙_ C)).hom ≫ e A₀ v) h0).trans ?_
    by_cases h : x = y
    · simp only [if_pos h]; rfl
    · simp only [if_neg h]
      exact (congrArg ((λ_ (𝟙_ C)).hom ≫ ·) (map_zero (e A₀))).trans comp_zero
  · change ∑ x, p x = (ε F).1 ≫ (F.map (MonObj.one (X := A₀))).1
    rw [← hunit]
    refine Eq.trans ?_ (hnat _ A₀ (MonObj.one (X := A₀)) (1 : k))
    refine Eq.trans ?_ (hd (fun _ => (1 : k))).symm
    exact Finset.sum_congr rfl fun x _ => (one_smul k (p x)).symm
  · intro h x
    refine (hequiv A₀ h (d x)).trans ?_
    change e A₀ _ = e A₀ _
    congr 1
    funext z
    change (Pi.single x (1 : k) : G → k) (h⁻¹ * z) = (Pi.single (h * x) (1 : k) : G → k) z
    simp [Pi.single_apply, inv_mul_eq_iff_eq_mul]
  · intro x g
    refine ((hnat A₀ A₀ (Rep.FinDim.regularAlgebraTranslation k G g).hom (d x))).symm.trans ?_
    change e A₀ _ = e A₀ _
    congr 1
    funext z
    change (Pi.single x (1 : k) : G → k) (z * g) = (Pi.single (x * g⁻¹) (1 : k) : G → k) z
    simp [Pi.single_apply, eq_mul_inv_iff_mul_eq]

end RepEmbedding

end TensorCat.Gauging
