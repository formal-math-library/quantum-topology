import Canon.Lemmas.ClassicalLanglands.BunUnipotent.TwoChartTorsor
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.GluedAtlas
import Canon.Lemmas.MainEquivalence.Push.Bundles
import Canon.MainEquivalence.MovedFrame

/-!
# Torus bundles with equal transitions

Torus bundles with frames that have the same transition are isomorphic, and the coefficients on the
glued bundles are the same.

## Main results

* `LanglandsStatement.TorusFrame.exists_mapOver`
* `LanglandsStatement.TorusFrame.GluedAtlas.exists_coefficient_eq`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus LanglandsStatement TensorProduct
open AlgebraicGeometry.SchemeTorsor (MapOver)
open Multiplicative (ofAdd)

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))}
  {F F' : SchemeTorsor P.torusGroup X}

/-- The induced torus bundle may be replaced by an isomorphic one. -/
theorem InducesTorusTorsor.comp {Y' : Over (Spec (CommRingCat.of k))} {q : Y' ⟶ X}
    {E : SchemeTorsor P.borelGroup Y'} {t : E.tot ⟶ F.tot} (h : InducesTorusTorsor q E F t)
    (θ : MapOver (𝟙 X) F F') : InducesTorusTorsor q E F' (t ≫ θ.hom) where
  comp_proj := by
    rw [Category.assoc, θ.isPullback.w, Category.comp_id, h.comp_proj]
  torus_equivariant := by
    rw [reassoc_of% h.torus_equivariant, θ.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd,
      Category.assoc]
  radical_invariant := by
    rw [reassoc_of% h.radical_invariant]

/-- A bundle with a given torus bundle, for an isomorphic torus bundle. -/
def BunUnipotentPoint.mapFixed (a : BunUnipotentPoint P X F) (θ : MapOver (𝟙 X) F F') :
    BunUnipotentPoint P X F' :=
  { a with
    toFixed := a.toFixed ≫ θ.hom
    fixed := InducesTorusTorsor.comp a.fixed θ }

namespace TorusFrame

variable [IsSmoothProjectiveCurve X.hom]

/-- **Torus bundles with frames that have the same transition** are isomorphic. -/
theorem exists_mapOver (w : TorusFrame F) {s₀ s₁} (h₀ : s₀ ≫ F'.proj = w.cover.ι₀)
    (h₁ : s₁ ≫ F'.proj = w.cover.ι₁) (h : algHomEquivSpec w.curve.i₁ ≫ s₁ =
      lift (algHomEquivSpec w.curve.i₀ ≫ s₀)
        (algHomEquivSpec (AddMonoidAlgebra.lift k _ Λ w.point)) ≫ F'.act) :
    ∃ θ : MapOver (𝟙 X) F F', w.sect₀ ≫ θ.hom = s₀ ∧ w.sect₁ ≫ θ.hom = s₁ := by
  have hp := BunUnipotent.isOpenPair_chartι w.cover.isAffineOpen₀ w.cover.isAffineOpen₁
    w.cover.sup_eq_top
  obtain ⟨θ, ⟨hθ, h₂, h₃⟩, -⟩ := F.existsUnique_desc_sections w.cover.isPullback_ι hp w.sect₀_proj
    w.sect₁_proj w.transition F'.action s₀ s₁ h
  refine ⟨⟨θ, SchemeTorsor.isPullback_of_equivariant θ ?_ hθ, hθ⟩, h₂, h₃⟩
  refine (F.hom_ext_sections w.cover.isPullback_ι hp w.sect₀_proj w.sect₁_proj w.transition
    ?_ F.act_proj ?_ ?_).trans (Category.comp_id _).symm
  · rw [reassoc_of% hθ, F'.act_proj, lift_fst_assoc, Category.assoc]
  · rw [reassoc_of% h₂, h₀, w.sect₀_proj]
  · rw [reassoc_of% h₃, h₁, w.sect₁_proj]

/-- A glued bundle for an isomorphic torus bundle. -/
theorem IsGluedBy.mapFixed {w : TorusFrame F} {s₀ s₁ h₀ h₁ h} {a : BunUnipotentPoint P X F}
    {g : Points k H (a.borel.algebra ⊗[k] w.curve.A)} (ha : w.IsGluedBy a g)
    {θ : MapOver (𝟙 X) F F'} (e₀ : w.sect₀ ≫ θ.hom = s₀) (e₁ : w.sect₁ ≫ θ.hom = s₁) :
    (⟨w.cover, s₀, s₁, w.point, h₀, h₁, h⟩ : TorusFrame F').IsGluedBy (a.mapFixed θ) g := by
  obtain ⟨γ, x₀, x₁, h₁, h₂, h₃, h₄, h₅, h₆⟩ := ha
  refine ⟨γ, x₀, x₁, h₁, h₂, h₃, ?_, ?_, h₆⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ θ.hom) h₄).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e₀)))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ θ.hom) h₅).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e₁)))

open DerivedGeometry in
/-- Coefficients on glued bundles do not depend on the torus bundle with the given frame. -/
theorem GluedAtlas.exists_coefficient_eq [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {ι Y : Type u} [AddCommGroup Y] {D : CellDatum k H ι Λ Y}
    {L : StackLine (bunStack X P.ambientGroup)} {w : TorusFrame F} {s₀ s₁ h₀ h₁ h} {n : ℕ}
    {i : Fin n → ι} {f : Fin n → w.curve.A} (A : w.GluedAtlas D i f L) :
    ∃ A' : (⟨w.cover, s₀, s₁, w.point, h₀, h₁, h⟩ : TorusFrame F').GluedAtlas D i f L,
      ∀ l, A'.coefficient l = A.coefficient l := by
  obtain ⟨θ, e₀, e₁⟩ := w.exists_mapOver h₀ h₁ h
  exact ⟨{ A with
    point := A.point.mapFixed θ
    isGluedBy := A.isGluedBy.mapFixed e₀ e₁ }, fun l => rfl⟩

end TorusFrame

end LanglandsStatement

end
