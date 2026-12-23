import Canon.Lemmas.MainEquivalence.Higgs.Frames
import Canon.Lemmas.MainEquivalence.Higgs.LoopClasses

/-!
# The value of a form on the class of a loop

Let a bundle be changed at a point by the loop `1 + ε u`.  In a frame on the disc the class of the
new bundle is `u`, up to tangent vectors without poles.  So a form that has no poles on the sections
of the adjoint bundle has the same residue on both.

## Main results

* `HopfAlgebra.AffineTorsor.span_range_adjointValue`: sections of the adjoint bundle span.
* `ClassicalLanglands.exists_chartFrame_eq`: frames on the disc and on the punctured disc.
* `ClassicalLanglands.Glueing.IsLoopClass.coeff_eq`: the residues.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian HopfAlgebra LaurentSeries TensorProduct
open IsUniformizerAt (expansionWith)
open LanglandsStatement (hopfGroup)
open scoped PowerSeries LaurentSeries

namespace HopfAlgebra.AffineTorsor

variable {k H B L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing L] [Algebra k L] [Algebra.FiniteType k H] {d : ℕ}
  (e : Module.Basis (Fin d) k (adjointComodule k H)) {P : AffineTorsor k H B}

/-- The value in a frame is the row of values. -/
theorem adjointValue_eq_rowTangent (s : P →ₐ[k] L) (v : P.rows (adjointCoeff e)) :
    adjointValue e s v = rowTangent e (s ∘ (v : Fin d → P)) := by
  refine Subtype.ext (LinearMap.ext fun f ↦ (adjointValue_apply e s v f).trans ?_)
  refine ((congrArg s (RightComodule.formOfRow_apply e _ f)).trans ?_).trans
    (RightComodule.formOfRow_apply e _ f).symm
  simp

/-- **The values of the sections span the Lie algebra.** -/
theorem span_range_adjointValue (s : P →ₐ[k] L) :
    Submodule.span L (Set.range (adjointValue e s)) = ⊤ := by
  have hc : FDComod.IsComatrix (k := k) (adjointCoeff e) :=
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  have h := congrArg (Submodule.map (rowTangent e)) (P.span_range_comp hc s.toRingHom)
  rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.2 (bijective_rowTangent e).2,
    ← Set.range_comp] at h
  rw [← h]
  exact congrArg (Submodule.span L <| Set.range ·) (funext (adjointValue_eq_rowTangent e s))

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t) {A : Type u} [CommRing A]
  [Algebra k A] {j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} {ε : A →ₐ[k] k⟦X⟧}

/-- **The frame on the disc in a chart** is the power series of the frame on the punctured disc. -/
theorem exists_chartFrame_eq (hε : discMap ht = algHomEquivSpec ε ≫ j) {R : Type u} [CommRing R]
    [Algebra k R] {N : AffineTorsor k H (R ⊗[k] A)}
    {T : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {i} (h : IsBaseChange N.torsor T (prodChart j R) i) {s : discOver k R ⟶ T.tot}
    (hs : s ≫ T.proj = discMapOver ht R) {ρ : N →ₐ[k] R⸨X⸩}
    (hρ : N.pointEquiv ρ ≫ i = puncturedDiscInclusion k R ≫ s)
    (hρ' : ∀ b, ρ (algebraMap _ N b) = (expansionWith ε R b : R⟦X⟧)) :
    ∃ σ : N →ₐ[k] R⟦X⟧, N.pointEquiv σ ≫ i = s ∧
      σ.comp (IsScalarTower.toAlgHom k (R ⊗[k] A) N) = expansionWith ε R ∧
      ∀ y, ρ y = ofPowerSeriesAlgHom k R (σ y) := by
  obtain ⟨σ, hσ, hσ'⟩ := exists_chartFrame ht hε h hs
  refine ⟨σ, hσ, AlgHom.ext hσ', DFunLike.congr_fun (g := (ofPowerSeriesAlgHom k R).comp σ)
    (N.pointEquiv.injective (h.isPullback.hom_ext ?_ ?_))⟩
  · rw [hρ, AffineTorsor.pointEquiv_comp, Category.assoc, hσ]
    rfl
  · rw [AffineTorsor.pointEquiv_proj, AffineTorsor.pointEquiv_proj]
    exact congrArg _ (AlgHom.ext fun b ↦
      (hρ' b).trans (congrArg (ofPowerSeriesAlgHom k R) (hσ' b).symm))

namespace Glueing

variable {ht} [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {P : OffPoint (hopfGroup k H) (pointCover ht)} {E : Glueing P}
  {N : AffineTorsor k H (P.algebra ⊗[k] A)} {i : N.torsor.tot ⟶ E.torsor.tot}
  {K : Type u} [Field K] [Algebra k K] {Q : AffineTorsor k H K}
  {χ : P.algebra ⊗[k] A →ₐ[k] K} {a : AffineTorsor.Hom χ N Q} {d : ℕ}
  {e : Module.Basis (Fin d) k (adjointComodule k H)} {u : tangentSpace k H P.algebra⸨X⸩}
  {v : Q.rows (adjointCoeff e)}

/-- **Residues on the class of a loop** are residues on the loop. -/
theorem IsLoopClass.coeff_eq (h : IsLoopClass j i a e u v) (hε : discMap ht = algHomEquivSpec ε ≫ j)
    (h₁ : IsBaseChange N.torsor E.torsor (prodChart j P.algebra) i) {ρ : Q →ₐ[k] P.algebra⸨X⸩}
    (hρ : N.pointEquiv (ρ.comp a.toAlgHom) ≫ i = puncturedDiscInclusion k P.algebra ≫ E.frame)
    (hρ' : ∀ b, ρ (algebraMap K Q (χ b)) = (expansionWith ε P.algebra b : P.algebra⟦X⟧))
    {Φ : tangentSpace k H P.algebra⸨X⸩ →ₗ[P.algebra⸨X⸩] P.algebra⸨X⸩}
    (hΦ : ∀ q : N.rows (adjointCoeff e), ∃ g : P.algebra⟦X⟧,
      (g : P.algebra⸨X⸩) = Φ (AffineTorsor.adjointValue e ρ (a.mapRows q))) :
    (Φ u).coeff (-1) = (Φ (AffineTorsor.adjointValue e ρ v)).coeff (-1) := by
  obtain ⟨σ, hσ, hσ', hρσ⟩ := exists_chartFrame_eq ht hε h₁ E.frame_proj hρ fun b ↦
    (congrArg ρ (a.map_algebraMap b)).trans (hρ' b)
  obtain ⟨v', hv'⟩ := h.exists_adjointValue_add_eq hε hσ hσ' (f := AlgHom.id k _) hρσ
  have h₀ (w : tangentSpace k H P.algebra⟦X⟧) : ∃ g : P.algebra⟦X⟧,
      (g : P.algebra⸨X⸩) = Φ (tangentBaseChange (ofPowerSeriesAlgHom k P.algebra) w) := by
    have hw := AffineTorsor.span_range_adjointValue e σ ▸ Submodule.mem_top (x := w)
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨q, rfl⟩ := hw
      obtain ⟨g, hg⟩ := hΦ q
      refine ⟨g, hg.trans (congrArg Φ ?_)⟩
      rw [AffineTorsor.adjointValue_mapRows, ← AffineTorsor.adjointValue_comp]
      exact congrArg (AffineTorsor.adjointValue e · q) (AlgHom.ext hρσ)
    | zero =>
      have h := tangentBaseChange_add (ofPowerSeriesAlgHom k P.algebra)
        (0 : tangentSpace k H P.algebra⟦X⟧) 0
      rw [add_zero, left_eq_add] at h
      exact ⟨0, by rw [h, Φ.map_zero, PowerSeries.coe_zero]⟩
    | add w w' _ _ hw hw' =>
      obtain ⟨g, hg⟩ := hw
      obtain ⟨g', hg'⟩ := hw'
      exact ⟨g + g', by rw [tangentBaseChange_add, Φ.map_add, ← hg, ← hg', PowerSeries.coe_add]⟩
    | smul c w _ hw =>
      obtain ⟨g, hg⟩ := hw
      exact ⟨c * g, by
        rw [tangentBaseChange_smul, map_smul, ← hg, PowerSeries.coe_mul, smul_eq_mul]
        rfl⟩
  obtain ⟨g, hg⟩ := h₀ v'
  have hu : tangentBaseChange (AlgHom.id k _) u = u := rfl
  rw [← hu, ← hv', map_add, HahnSeries.coeff_add]
  refine (congrArg (_ + ·) ?_).trans (add_zero _)
  refine (congrArg (HahnSeries.coeff · (-1)) hg.symm).trans ?_
  rw [PowerSeries.coeff_coe, if_pos (by decide)]

end Glueing

end ClassicalLanglands
