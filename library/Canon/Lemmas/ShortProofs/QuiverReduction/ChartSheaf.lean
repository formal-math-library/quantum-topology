/-
The sheaf of reduced algebras under an equivariant localisation.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.CentralSheaf
import Canon.Lemmas.ShortProofs.QuiverReduction.DirectImage
import Canon.Lemmas.ShortProofs.QuiverReduction.InvariantChart

/-!
# The sheaf of reduced algebras under an equivariant localisation

Let `χ : Z → Z'` be an equivariant map that inverts an invariant `δ` and nothing else.  The direct
image of the sheaf of algebras attached to `R` for a central map `φ` of `Z'` is the one for `φ ∘ χ`.

* `ShortProofs.QuiverReduction.IsInvariantChart.isReductionSheaf_directImage`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory QuantumGroup Opposite

namespace ShortProofs.QuiverReduction.IsInvariantChart

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁]
  {d : Q.I₀ → ℕ} {Z Z' : Type} [CommRing Z] [Algebra ℂ Z]
  [CommRing Z'] [Algebra ℂ Z'] {σ : GlModuleAlgebra d Z} {σ' : GlModuleAlgebra d Z'}
  {I : Ideal Z} {I' : Ideal Z'} {θ : Q.I₀ → ℤ} {χ : Z →ₐ[ℂ] Z'} {δ : Z} [Finite Q.I₀]
  (h : IsInvariantChart σ σ' I I' θ χ δ)

/-- Sections over equal open sets. -/
def sectionsCongr {X : Scheme.{0}} (A : TopCat.Sheaf RingCat.{0} X) {U V : X.Opens} (e : U = V) :
    A.presheaf.obj (op U) ≃+* A.presheaf.obj (op V) :=
  (A.presheaf.mapIso (eqToIso e.symm).op).ringCatIsoToRingEquiv

/-- They are identified by restriction. -/
theorem sectionsCongr_apply {X : Scheme.{0}} (A : TopCat.Sheaf RingCat.{0} X) {U V : X.Opens}
    (e : U = V) (s : A.presheaf.obj (op U)) :
    sectionsCongr A e s = A.presheaf.map (eqToHom e.symm).op s :=
  rfl

/-- The structure map commutes with this identification. -/
theorem sectionsCongr_app {X : Scheme.{0}} {A : TopCat.Sheaf RingCat.{0} X}
    (ι : X.ringCatSheaf ⟶ A) {U V : X.Opens} (e : U = V) (y : Γ(X, U)) :
    sectionsCongr A e (ι.hom.app (op U) y) =
      ι.hom.app (op V) (X.presheaf.map (eqToHom e.symm).op y) :=
  (ConcreteCategory.congr_hom (ι.hom.naturality (eqToHom e.symm).op) y).symm

/-- Restriction commutes with this identification. -/
theorem sectionsCongr_res {X : Scheme.{0}} (A : TopCat.Sheaf RingCat.{0} X) {U V U' V' : X.Opens}
    (e : U = V) (e' : U' = V') (hU : U' ≤ U) (hV : V' ≤ V) (s : A.presheaf.obj (op U)) :
    sectionsCongr A e' (A.presheaf.map (homOfLE hU).op s) =
      A.presheaf.map (homOfLE hV).op (sectionsCongr A e s) := by
  subst e e'
  simp only [sectionsCongr_apply, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
  rfl

variable {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
  (ξ : Q.I₀ → ℂˣ) {φ : Z' →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d}
  (hφ : ∀ z b, φ z * b = b * φ z)
  {A : TopCat.Sheaf RingCat.{0} (Proj (σ'.semiInvariantGrading I' θ))}
  {ι : (Proj (σ'.semiInvariantGrading I' θ)).ringCatSheaf ⟶ A}

/-- **The direct image of the sheaf of algebras attached to `R` is attached to `R`.** -/
theorem isReductionSheaf_directImage (hA : IsCentralReductionSheaf hℓ hℓ1 hq ξ σ' I' θ hφ A ι)
    (hFr : ∀ z b, φ.comp χ z * b = b * φ.comp χ z) :
    IsCentralReductionSheaf hℓ hℓ1 hq ξ σ I θ hFr
      (directImage h.morphism A) (directImageMap h.morphism A ι) := by
  obtain ⟨hc, e, h1, h2⟩ := hA
  let E : ∀ (m : ℕ) (f : σ.semiInvariants I θ m), 0 < m →
      ((directImage h.morphism A).presheaf.obj (op (basicLocus f)) ≃+*
        CentralSections hℓ hℓ1 hq ξ hFr f) := fun m f hm =>
    (sectionsCongr A (h.preimage_basicLocus f)).trans (e m (h.map f) hm)
  refine ⟨isCentral_directImage _ hc, E, fun m hm f k r => ?_,
    fun m n hm f g w hw hle s k r hr hs => ?_⟩
  · have h3 := h1 m hm (h.map f) k (h.map r)
    rw [← h.app_fractionFunction, ← sectionsCongr_app ι (h.preimage_basicLocus f)] at h3
    exact h3
  · have hw' : (h.map w).1 = (h.map f).1 * (h.map g).1 :=
      (congrArg χ hw).trans (map_mul χ _ _)
    have hle' : basicLocus (h.map w) ≤ basicLocus (h.map f) := by
      rw [← h.preimage_basicLocus, ← h.preimage_basicLocus]
      exact fun _ hx => hle hx
    have h3 := h2 m n hm (h.map f) (h.map g) (h.map w) hw' hle'
      (sectionsCongr A (h.preimage_basicLocus f) s) k r hr hs
    have e3 := sectionsCongr_res A (h.preimage_basicLocus f) (h.preimage_basicLocus w)
      (fun _ hx => hle hx) hle' s
    exact (congrArg (fun t => CentralSections.IsFraction
      (e (m + n) (h.map w) (hm.trans_le (Nat.le_add_right m n)) t) (r * φ (h.map g).1 ^ k) k)
        e3).mpr h3

end ShortProofs.QuiverReduction.IsInvariantChart

end
