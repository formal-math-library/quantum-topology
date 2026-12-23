import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.Cylinder

/-!
# Extension along a transformation to the identity

Let a functor `R` of a category `C` to itself have a transformation to the identity, and let a
simplicial subset `P` of the nerve of `C` contain the values of `R` and be preserved by the
transformation.  A map from `P` to the total space of a coCartesian fibration that sends the
components at objects of `P` to coCartesian edges extends to the nerve of `C`, by transport along
the transformation.

## Main results

* `SatakeTheory.exists_extension_of_transformation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace SatakeTheory

variable {C : Type u} [Category.{0} C] {X S : SSet.{u}} {p : X ⟶ S}

/-- **Extension by transport along a transformation to the identity.** -/
theorem exists_extension_of_transformation [Quasicategory S]
    (hp : IsCoCartesianFibration p) {R : C ⥤ C} (ε : R ⟶ 𝟭 C) (P : (nerve C).Subcomplex)
    (hR : ∀ (n) (x : (nerve C).obj n), (nerveMap R).app n x ∈ P.obj n)
    (hε : ∀ (n) (x : (nerve C ⊗ Δ[1] : SSet.{u}).obj n), x.1 ∈ P.obj n →
      (nerveHomotopy ε).app n x ∈ P.obj n)
    (v : nerve C ⟶ S) (w : (P : SSet.{u}) ⟶ X) (hw : w ≫ p = P.ι ≫ v)
    (hc : ∀ (x : C) (h : (ComposableArrows.mk₁ (ε.app x) : (nerve C) _⦋1⦌) ∈ P.obj (op ⦋1⦌)),
      IsCoCartesianEdge p (w.app _ ⟨_, h⟩)) :
    ∃ G : nerve C ⟶ X, P.ι ≫ G = w ∧ G ≫ p = v ∧ ∀ e : (nerve C) _⦋1⦌,
      IsCoCartesianEdge p (w.app _ ⟨_, hR _ e⟩) → IsCoCartesianEdge p (G.app _ e) := by
  let toP : nerve C ⟶ (P : SSet.{u}) := Subcomplex.lift (nerveMap R) (by
    rintro n _ ⟨x, rfl⟩
    exact hR n x)
  let H : (P : SSet.{u}) ⊗ Δ[1] ⟶ (P : SSet.{u}) :=
    Subcomplex.lift (P.ι ▷ Δ[1] ≫ nerveHomotopy ε) (by
      rintro n _ ⟨x, rfl⟩
      exact hε n _ x.1.2)
  have hH : H ≫ P.ι = P.ι ▷ Δ[1] ≫ nerveHomotopy ε := Subcomplex.lift_ι _ _
  have htoP : toP ≫ P.ι = nerveMap R := Subcomplex.lift_ι _ _
  have h₀ : ι₀ ≫ H = P.ι ≫ toP := by
    rw [← cancel_mono P.ι, Category.assoc, hH, Category.assoc, htoP, ι₀_comp_assoc,
      ι₀_nerveHomotopy]
  have h₁ : ι₁ ≫ H = 𝟙 _ := by
    rw [← cancel_mono P.ι, Category.assoc, hH, ι₁_comp_assoc, ι₁_nerveHomotopy]
    rfl
  obtain ⟨G, hG, hGP, hG₀, hGc⟩ := hp.exists_coCartesian_homotopy_of_mono P.ι (toP ≫ w)
    (nerveHomotopy ε ≫ v) (H ≫ w)
    (by rw [ι₀_nerveHomotopy_assoc, Category.assoc, hw, ← Category.assoc, htoP])
    (by rw [Category.assoc, hw, ← Category.assoc, hH, Category.assoc])
    (by rw [← Category.assoc, h₀, Category.assoc])
    (fun k => by
      obtain ⟨x, hx⟩ := nerveEquiv.symm.surjective k.1
      have e : (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)).1 =
          ComposableArrows.mk₁ (ε.app x) :=
        (congrArg (fun z => SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ nerveHomotopy ε))
          hx.symm).trans (component_nerveHomotopy ε x)
      rw [component_comp]
      have h := (congrArg (· ∈ P.obj (op ⦋1⦌)) e).mp (Subtype.prop _)
      exact (congrArg (fun z => IsCoCartesianEdge p (w.app _ z))
        (Subtype.ext e : _ = (⟨_, h⟩ : (P : SSet.{u}) _⦋1⦌))).mpr (hc x h))
  refine ⟨ι₁ ≫ G, ?_, ?_, fun e he => ?_⟩
  · rw [← ι₁_comp_assoc, hGP, ← Category.assoc, h₁, Category.id_comp]
  · rw [Category.assoc, hG, ι₁_nerveHomotopy_assoc]
    rfl
  · refine isCoCartesianEdge_app_end hp.1 G e ?_ hGc
    rw [hG₀]
    exact he

end SatakeTheory
