import Canon.Lemmas.Tangle.Higher.Colimit.Sequence
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.Data.Real.Basic

/-!
# A criterion for a comparison out of the colimit of a sequence of diagrams

At one level, a comparison out of the colimit of a sequence of diagrams of simplicial sets is a
weak equivalence as soon as it has a right inverse up to homotopy which is a left inverse up to
homotopies on the members of the sequence that commute with its maps.  Natural families of
simplices, one for every simplex and every simplex of the interval, are such homotopies.

## Main results

* `HigherTangle.Bridge.cylinderMap`: the map out of a cylinder given by a natural family.
* `HigherTangle.Bridge.isWeakEquivalence_desc_app_of_inverse`: the criterion.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory Opposite

namespace HigherTangle.Bridge

open HigherCat

/-- The values at the vertices of a simplex of the interval, as real numbers. -/
def intervalValues {L : SimplexCategoryᵒᵖ} (θ : (Δ[1] : SSet.{u}).obj L)
    (j : Fin (L.unop.len + 1)) : ℝ :=
  (((SSet.stdSimplex.objEquiv θ).toOrderHom j : ℕ) : ℝ)

/-- The map out of a cylinder given by a natural family of simplices indexed by the simplices
and by values at their vertices. -/
def cylinderMap {X Y : SSet.{u}}
    (H : ∀ L, X.obj L → (Fin (L.unop.len + 1) → ℝ) → Y.obj L)
    (hH : ∀ {L L'} (f : L ⟶ L') (σ : X.obj L) (c : Fin (L.unop.len + 1) → ℝ),
      Y.map f (H L σ c) = H L' (X.map f σ) (c ∘ f.unop.toOrderHom)) :
    X ⊗ Δ[1] ⟶ Y where
  app L := TypeCat.ofHom fun p => H L p.1 (intervalValues p.2)
  naturality L L' f := by
    ext p : 3
    exact (hH f p.1 (intervalValues p.2)).symm

/-- The cylinder map at the beginning. -/
theorem ι₀_cylinderMap {X Y : SSet.{u}}
    (H : ∀ L, X.obj L → (Fin (L.unop.len + 1) → ℝ) → Y.obj L)
    (hH : ∀ {L L'} (f : L ⟶ L') (σ : X.obj L) (c : Fin (L.unop.len + 1) → ℝ),
      Y.map f (H L σ c) = H L' (X.map f σ) (c ∘ f.unop.toOrderHom))
    {g : X ⟶ Y} (h : ∀ L σ, H L σ (fun _ => 0) = g.app L σ) :
    SSet.ι₀ ≫ cylinderMap H hH = g := by
  ext L σ
  refine Eq.trans ?_ (h L σ)
  exact congrArg (H L σ) (funext fun j => Nat.cast_zero)

/-- The cylinder map at the end. -/
theorem ι₁_cylinderMap {X Y : SSet.{u}}
    (H : ∀ L, X.obj L → (Fin (L.unop.len + 1) → ℝ) → Y.obj L)
    (hH : ∀ {L L'} (f : L ⟶ L') (σ : X.obj L) (c : Fin (L.unop.len + 1) → ℝ),
      Y.map f (H L σ c) = H L' (X.map f σ) (c ∘ f.unop.toOrderHom))
    {g : X ⟶ Y} (h : ∀ L σ, H L σ (fun _ => 1) = g.app L σ) :
    SSet.ι₁ ≫ cylinderMap H hH = g := by
  ext L σ
  refine Eq.trans ?_ (h L σ)
  exact congrArg (H L σ) (funext fun j => Nat.cast_one)

/-- Natural families from one map to another on the members of a sequence, commuting with its
maps, show that the maps out of the colimit have the same homotopy class. -/
theorem mk_eq_of_cylinders {F : ℕ ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c) {W : SSet.{u}}
    {u v : c.pt ⟶ W}
    (H : ∀ n L, (F.obj n).obj L → (Fin (L.unop.len + 1) → ℝ) → W.obj L)
    (hH : ∀ n {L L'} (f : L ⟶ L') (σ : (F.obj n).obj L) (c : Fin (L.unop.len + 1) → ℝ),
      W.map f (H n L σ c) = H n L' ((F.obj n).map f σ) (c ∘ f.unop.toOrderHom))
    (hF : ∀ n L σ c, H (n + 1) L ((F.map (homOfLE n.le_succ)).app L σ) c = H n L σ c)
    (h₀ : ∀ n L σ, H n L σ (fun _ => 0) = u.app L ((c.ι.app n).app L σ))
    (h₁ : ∀ n L σ, H n L σ (fun _ => 1) = v.app L ((c.ι.app n).app L σ)) :
    HomotopyClass.mk u = HomotopyClass.mk v :=
  mk_eq_of_sequence hc
    (fun n =>
      { h := cylinderMap (H n) (hH n)
        h₀ := ι₀_cylinderMap _ _ (g := c.ι.app n ≫ u) (h₀ n)
        h₁ := ι₁_cylinderMap _ _ (g := c.ι.app n ≫ v) (h₁ n)
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx })
    fun n => by
      ext L p
      exact hF n L p.1 _

variable {D : Type*} [Category D] {F : ℕ ⥤ (D ⥤ SSet.{u})} {c : Cocone F}

/-- **The criterion**: a comparison with a right inverse up to homotopy, which is a left inverse
up to commuting homotopies on the members, is a weak equivalence. -/
theorem isWeakEquivalence_desc_app_of_inverse (hc : IsColimit c) (s : Cocone F) (X : D)
    (g : s.pt.obj X ⟶ c.pt.obj X)
    (hg : HomotopyClass.mk (g ≫ (hc.desc s).app X) = HomotopyClass.mk (𝟙 _))
    (H : ∀ n L, ((F.obj n).obj X).obj L → (Fin (L.unop.len + 1) → ℝ) → (c.pt.obj X).obj L)
    (hH : ∀ n {L L'} (f : L ⟶ L') (σ : ((F.obj n).obj X).obj L)
      (c' : Fin (L.unop.len + 1) → ℝ),
      (c.pt.obj X).map f (H n L σ c') =
        H n L' (((F.obj n).obj X).map f σ) (c' ∘ f.unop.toOrderHom))
    (hF : ∀ n L σ c', H (n + 1) L (((F.map (homOfLE n.le_succ)).app X).app L σ) c' =
      H n L σ c')
    (h₀ : ∀ n L σ, H n L σ (fun _ => 0) = ((c.ι.app n).app X).app L σ)
    (h₁ : ∀ n L σ, H n L σ (fun _ => 1) = g.app L (((s.ι.app n).app X).app L σ)) :
    IsWeakEquivalence ((hc.desc s).app X) := by
  refine isWeakEquivalence_of_homotopyInverse _ g (Eq.symm ?_) hg
  refine mk_eq_of_cylinders (isColimitOfPreserves ((evaluation D SSet.{u}).obj X) hc)
    H hH hF (fun n L σ => h₀ n L σ) fun n L σ => (h₁ n L σ).trans ?_
  exact congrArg (fun φ => g.app L (φ.app L σ)) (congr_app (hc.fac s n) X).symm

end HigherTangle.Bridge
