import Canon.Lemmas.Quasicategory.LeftExactCone
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Extension.Linear

/-!
# Limit diagrams over a set of a preorder under a map of simplicial sets

A diagram `q : N(P) ⟶ X` on the nerve of a preorder exhibits its value at `b` as a limit of its
restriction to a set `A` above `b` (`SSet.IsLimitOver`) when the cone cut out by `q` is a limit
cone.  A map `F : X ⟶ Y` that sends this limit cone to a limit cone sends the diagram to one
with the same property, and dually for colimits.  The nerve of a finite partial order is a
finite simplicial set, so this applies to left exact maps and cubes: a left exact map sends
cartesian cubes to cartesian cubes.

## Main results

* `SSet.ExactCube.finite_nerve`: the nerve of a finite partial order is a finite simplicial set.
* `SSet.ExactCube.legsMap_map`: the legs of the image of a cone or cocone.
* `SSet.ExactCube.isLimitOver_comp`, `SSet.ExactCube.isColimitOver_comp`: limits and colimits
  over a set under a map that sends the cone or cocone to a limit or colimit.
* `SSet.ExactCube.isCartesianCube_comp`: a left exact map sends cartesian cubes to cartesian
  cubes.
-/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial Opposite

namespace SSet

namespace ExactCube

/-- The nerve of a finite partial order is a finite simplicial set: a linear extension of the
order numbers its elements by `0, …, N` increasingly, and embeds the nerve in the standard
simplex of dimension `N`. -/
theorem finite_nerve (J : Type u) [PartialOrder J] [Finite J] : (nerve J).Finite := by
  have : Fintype (LinearExtension J) := Fintype.ofFinite J
  let e : Fin (Fintype.card (LinearExtension J)) ≃o LinearExtension J :=
    Fintype.orderIsoFinOfCardEq (LinearExtension J) rfl
  let r : J → Fin (Fintype.card (LinearExtension J) + 1) := fun x =>
    (e.symm (toLinearExtension x)).castSucc
  have hr : Function.Injective r := fun x y h =>
    e.symm.injective (Fin.castSucc_injective _ h)
  have hmono : ∀ {x y : J}, x ≤ y → r x ≤ r y := fun h =>
    Fin.castSucc_le_castSucc_iff.2 (e.symm.monotone (toLinearExtension.monotone h))
  let φ : nerve J ⟶ (Δ[Fintype.card (LinearExtension J)] : SSet.{u}) :=
    { app := fun n => ↾fun s : ComposableArrows J n.unop.len => stdSimplex.objMk
        ⟨fun i => r (s.obj i), fun i j hij => hmono (leOfHom (s.map (homOfLE hij)))⟩
      naturality := fun m n f => rfl }
  have : Mono φ := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro s s' h
    refine nerve.ext_of_isThin (funext fun i => hr ?_)
    exact congrArg (fun x : (Δ[Fintype.card (LinearExtension J)] : SSet.{u}).obj n =>
      stdSimplex.asOrderHom x i) h
  exact finite_of_mono φ

/-- The legs of the image of a cone or cocone under a map `F` are the legs followed by `F`. -/
theorem legsMap_map {K X Y : SSet.{u}} (F : X ⟶ Y) (v : ((ihom K).obj (sHom Δ[1] X)) _⦋0⦌) :
    legsMap (((ihom K).map ((ihom Δ[1]).map F)).app _ v) = legsMap v ≫ F := by
  have h : yonedaEquiv.symm (((ihom K).map ((ihom Δ[1]).map F)).app _ v) =
      yonedaEquiv.symm v ≫ (ihom K).map ((ihom Δ[1]).map F) :=
    (yonedaEquiv_symm_comp v _).symm
  have h' : uncurry (yonedaEquiv.symm v ≫ (ihom K).map ((ihom Δ[1]).map F)) =
      uncurry (yonedaEquiv.symm v) ≫ (ihom Δ[1]).map F :=
    uncurry_natural_right _ _
  unfold legsMap
  rw [h, h']
  exact (congrArg (· ≫ (ihom.ev Δ[1]).app Y)
    ((congrArg (Δ[1] ◁ ·) (Category.assoc _ _ _).symm).trans
      (MonoidalCategory.whiskerLeft_comp _ _ _))).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ihom.ev_naturality Δ[1] F)).trans
      (Category.assoc _ _ _).symm))

variable {P : Type u} [Preorder P] {X Y : SSet.{u}}

/-- If `q` exhibits its value at `b` as a limit over `A`, and `F` sends the limit cone of `q` to
a limit cone, then `q ≫ F` exhibits its value at `b` as a limit over `A`. -/
theorem isLimitOver_comp {F : X ⟶ Y} {q : nerve P ⟶ X} {A : Set P} {b : P}
    {hb : ∀ a ∈ A, b ≤ a}
    (hF : ∀ c : (coneSpace (nerveIncl A ≫ q)) _⦋0⦌, IsLimitCone c → MapsToLimit F c)
    (h : IsLimitOver q A b hb) : IsLimitOver (q ≫ F) A b hb := by
  obtain ⟨c, ha, hl, hc⟩ := h
  obtain ⟨c', ha', hl', hc'⟩ := hF c hc
  exact ⟨c', ha'.trans (congrArg (F.app _) ha), (congrArg legsMap hl').trans
    ((legsMap_map F _).trans ((congrArg (· ≫ F) hl).trans (Category.assoc _ _ _))), hc'⟩

/-- If `q` exhibits its value at `t` as a colimit over `A`, and `F` sends the colimit cocone of
`q` to a colimit cocone, then `q ≫ F` exhibits its value at `t` as a colimit over `A`. -/
theorem isColimitOver_comp {F : X ⟶ Y} {q : nerve P ⟶ X} {A : Set P} {t : P}
    {ht : ∀ a ∈ A, a ≤ t}
    (hF : ∀ c : (coconeSpace (nerveIncl A ≫ q)) _⦋0⦌, IsColimitCocone c → MapsToColimit F c)
    (h : IsColimitOver q A t ht) : IsColimitOver (q ≫ F) A t ht := by
  obtain ⟨c, ha, hl, hc⟩ := h
  obtain ⟨c', ha', hl', hc'⟩ := hF c hc
  exact ⟨c', ha'.trans (congrArg (F.app _) ha), (congrArg legsMap hl').trans
    ((legsMap_map F _).trans ((congrArg (· ≫ F) hl).trans (Category.assoc _ _ _))), hc'⟩

/-- A left exact map sends cartesian cubes to cartesian cubes: the nonempty subsets of a finite
set form a finite partial order, so the limit cone of a cartesian cube is a cone over a diagram
indexed by a finite simplicial set. -/
theorem isCartesianCube_comp {F : X ⟶ Y} (hF : IsLeftExact F) {k : ℕ} {q : cube k ⟶ X}
    (hq : IsCartesianCube q) : IsCartesianCube (q ≫ F) := by
  have : (nerve ({U | U.down.Nonempty} : Set (ULift.{u} (Finset (Fin k))))).Finite :=
    finite_nerve _
  exact isLimitOver_comp (fun c hc => (isLeftExact_iff_forall_mapsToLimit F).1 hF _ _ c hc) hq

end ExactCube

end SSet
