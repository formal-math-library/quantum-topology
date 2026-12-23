import Canon.Lemmas.Supergeometry.Fock.TopForms
import Canon.Lemmas.Supergeometry.Line.CliffordTwist
import Canon.Lemmas.Supergeometry.Line.VanishingSpinors
import Canon.Lemmas.Supergeometry.PointSystem

/-!
# The vacua of bordisms over a point

## Main definitions

* `Supermanifold.LineBordism.vacuum`: the vacuum of a top form on the harmonic spinors on the closed
  components of a bordism, in the twist of one free fermion of degree `-1`.
-/

open TopologicalSpace Set Module FurtherTheory
open scoped Manifold

noncomputable section

namespace Supermanifold.LineBordism

open LineFamily

variable {S S' : Supermanifold.{0}} {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁} (hS : S.IsPoint)
  (s : S.space) {k l : ℕ}

variable (B) in
/-- The vacua of a bordism over a point. -/
def vacuum (hk : Module.rank ℝ B.closedSpinors = k) :
    (B.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ) →ₗ[ℝ] (B.fockSystem (-1)).sheaf.sections ⊤ :=
  ((B.fockSystem (-1)).global hS s).toLinearMap ∘ₗ Fock.Pieces.ofForm (B.vanishingEquiv hS s) hk

theorem hasDegree_vacuum (hk : Module.rank ℝ B.closedSpinors = k) (d) :
    (B.fockSystem (-1)).sheaf.HasDegree (B.vacuum hS s hk d) k :=
  (LocalSystem.parity_global hS _).trans
    ((congrArg ((B.fockSystem (-1)).global hS s) (Fock.Pieces.parity_ofForm d)).trans
      (map_zsmul _ _ _))

theorem bijective_vacuum (h₀ : IsEmpty Y₀.core.space) (h₁ : IsEmpty Y₁.core.space)
    (hk : Module.rank ℝ B.closedSpinors = k) : Function.Bijective (B.vacuum hS s hk) := by
  have : IsEmpty ((B.pieces s).copies (-1)).pieces.End := by
    refine ⟨?_⟩
    rintro (⟨-, x⟩ | ⟨-, x⟩)
    · obtain ⟨a, -, -⟩ := exists_fibreComponent_eq (x : Y₀.SpinComponents (range Y₀.incl) s)
      exact a.point.2.elim fun y _ => h₀.elim y
    · obtain ⟨a, -, -⟩ := exists_fibreComponent_eq (x : Y₁.SpinComponents (range Y₁.incl) s)
      exact a.point.2.elim fun y _ => h₁.elim y
  exact ((B.fockSystem (-1)).global hS s).bijective.comp Fock.Pieces.bijective_ofForm

variable {Y₀' Y₁' : LineObject S'} {B' : LineBordism Y₀' Y₁'} (hS' : S'.IsPoint) {f : Hom S' S}

theorem map_vacuum {φ : Map f B' B} (h : φ.IsFibrewise) (t : S'.space)
    (hk' : Module.rank ℝ B'.closedSpinors = k) (hk : Module.rank ℝ B.closedSpinors = k)
    {p : B.closedSpinors →ₗ[ℝ] B'.closedSpinors} (hp : ∀ a, φ.onFamily.IsPullback a.1 (p a).1)
    (d : B'.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ) :
    (((flatCliffordTwist (-1)).map φ h).onSections).app ⊤
      (B.vacuum hS (f t) hk (d.compLinearMap p)) = B'.vacuum hS' t hk' d := by
  refine (LocalSystem.Map.pullback_global hS _ hS' _ _).trans
    (congrArg ((B'.fockSystem (-1)).global hS' t) (Fock.Iso.symm_map_eq ?_))
  exact Fock.Iso.map_ofForm _ (fun a x => vanishingEquiv_spinMap hS hS' φ.isIsometric (hp a) x) d

theorem union_vacuum {Z₀ Z₁ W₀ W₁ : LineObject S} {C : LineBordism Z₀ Z₁} {D : LineBordism W₀ W₁}
    {φ : Map (.id S) B D} {ψ : Map (.id S) C D} (w : φ.IsUnion ψ)
    (hB : Module.rank ℝ B.closedSpinors = k) (hC : Module.rank ℝ C.closedSpinors = l)
    (hD : Module.rank ℝ D.closedSpinors = (k + l : ℕ)) {p : D.closedSpinors →ₗ[ℝ] B.closedSpinors}
    {q : D.closedSpinors →ₗ[ℝ] C.closedSpinors}
    (hp : ∀ a, φ.onFamily.IsPullback a.1 (p a).1) (hq : ∀ a, ψ.onFamily.IsPullback a.1 (q a).1)
    {d₁ d₂ d} (hd : ∀ a b, (∀ i, q (a i) = 0) → (∀ i, p (b i) = 0) →
      d (Fin.append a b) = d₁ (p ∘ a) * d₂ (q ∘ b)) :
    (((flatCliffordTwist (-1)).union w).onSections).app ⊤ (B.vacuum hS s hB d₁)
      (C.vacuum hS s hC d₂) = D.vacuum hS s hD d := by
  refine (LocalSystem.Product.mul_global hS _ _ _).trans (congrArg ((D.fockSystem (-1)).global hS s) ?_)
  exact Fock.Iso.union_ofForm _ (fun a x => vanishingEquiv_spinMap hS hS φ.isIsometric (hp a) x)
    (fun a x => vanishingEquiv_spinMap hS hS ψ.isIsometric (hq a) x) hd

end Supermanifold.LineBordism

end
