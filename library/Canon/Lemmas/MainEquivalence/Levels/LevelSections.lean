import Canon.ClassicalLanglands.AffineGrassmannian
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra
import Canon.Lemmas.MainEquivalence.Levels.LevelPoints
import Canon.Lemmas.MainEquivalence.Uniformisation.TorsorPoints

/-!
# Versal sections of torsors on the disc

A torsor of a smooth affine group on the disc has, smooth locally on the parameters, a section to
which every other section is equal up to a change of the parameters and an arc of the group that is
the unit to a given order.

## Main definitions and results

* `ClassicalLanglands.levelArcs`: the arcs that are the unit to a given order.
* `ClassicalLanglands.exists_levelSection`: the versal section.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory SatakeTheory.OneLabel
open scoped MonObj PowerSeries

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalLanglands

variable {k : Type u} [Field k]

/-- The part of the disc where a power of the coordinate vanishes. -/
def truncatedι (A : CommAlgCat.{u} k) (m : ℕ) :
    (Spec (.of (TruncatedDisc A m))).asOver (Spec (.of k)) ⟶ discOver k A :=
  algHomEquivSpec ((TruncatedDisc.ofSeries : A⟦X⟧ →ₐ[A] _).restrictScalars k)

/-- **The arcs of a group that are the unit to order `m`.** -/
def levelArcs (G : Over (Spec (CommRingCat.of k))) [GrpObj G] (m : ℕ) (A : CommAlgCat.{u} k) :
    Set (discOver k A ⟶ G) :=
  {h | truncatedι A m ≫ h = 1}

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]

/-- **Versal sections on the disc.** -/
theorem exists_levelSection {R : CommAlgCat.{u} k}
    (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (discOver k R)) {m : ℕ} (hm : m ≠ 0) :
    ∃ (W : CommAlgCat.{u} k) (v : R ⟶ W) (s : discOver k W ⟶ P.tot),
      v.hom.toRingHom.Smooth ∧ Function.Surjective (PrimeSpectrum.comap v.hom.toRingHom) ∧
      s ≫ P.proj = discOverMap v ∧ ∀ ⦃A A₀ : CommAlgCat.{u} k⦄ (p : A ⟶ A₀),
        Function.Surjective p.hom → ∀ (r : R ⟶ A) (w₀ : W ⟶ A₀), r ≫ p = v ≫ w₀ →
          ∀ τ : discOver k A ⟶ P.tot, τ ≫ P.proj = discOverMap r →
            discOverMap p ≫ τ = discOverMap w₀ ≫ s → ∃ w : W ⟶ A, v ≫ w = r ∧ w ≫ p = w₀ ∧
              ∃ h ∈ levelArcs ((Spec (.of H)).asOver (Spec (.of k))) m A,
                lift τ h ≫ P.act = discOverMap w ≫ s := by
  obtain ⟨T, _, _, _, _, ρ, hρ, e, he⟩ := P.exists_isModel
  have := he.isTorsor.smooth
  have := he.isTorsor.faithfullyFlat
  obtain ⟨W, _, _, σ, hW, hW', hσ⟩ := LanglandsTheory.exists_levelPoint (R := R) (T := T) hm
  let _ : Algebra k W := ((algebraMap R W).comp (algebraMap k R)).toAlgebra
  let v : R ⟶ CommAlgCat.of k W := CommAlgCat.ofHom ⟨algebraMap R W, fun _ => rfl⟩
  have hT (c : k) : algebraMap k T c = algebraMap R⟦X⟧ T (algebraMap k R⟦X⟧ c) :=
    IsScalarTower.algebraMap_apply k R⟦X⟧ T c
  let σk : T →ₐ[k] W⟦X⟧ := { σ with
    commutes' := fun c => by
      show σ (algebraMap k T c) = _
      rw [hT, σ.commutes]
      exact (PowerSeries.mapAlgHom v.hom).commutes c }
  have hσk : σk.comp (IsScalarTower.toAlgHom k R⟦X⟧ T) = PowerSeries.mapAlgHom v.hom :=
    AlgHom.ext σ.commutes
  have hs : (algHomEquivSpec σk ≫ e.inv) ≫ P.proj = discOverMap v := by
    rw [Category.assoc, he.inv_proj, ← algHomEquivSpec_comp, hσk]
    rfl
  refine ⟨.of k W, v, algHomEquivSpec σk ≫ e.inv, RingHom.smooth_algebraMap.2 hW, hW', hs,
    fun A A₀ p hp r w₀ hr τ hτ hτ₀ => ?_⟩
  obtain ⟨a, ha⟩ := algHomEquivSpec.surjective (τ ≫ e.hom)
  have ha' : algHomEquivSpec a ≫ e.inv = τ := by
    rw [ha, Category.assoc, e.hom_inv_id, Category.comp_id]
  have har : a.comp (IsScalarTower.toAlgHom k R⟦X⟧ T) = PowerSeries.mapAlgHom r.hom :=
    algHomEquivSpec.injective (by
      rw [algHomEquivSpec_comp, ← he.inv_proj, reassoc_of% ha', hτ]
      rfl)
  let _ : Algebra R A := r.hom.toRingHom.toAlgebra
  let _ : Algebra R A₀ := (r ≫ p).hom.toRingHom.toAlgebra
  let pR : A →ₐ[R] A₀ := { p.hom with commutes' := fun _ => rfl }
  let wR : W →ₐ[R] A₀ := { w₀.hom with
    commutes' := fun c => (congrArg (fun z : R ⟶ A₀ => z.hom c) hr).symm }
  let aR : T →ₐ[R⟦X⟧] A⟦X⟧ := { a with commutes' := AlgHom.congr_fun har }
  have h₀ : (PowerSeries.mapAlgHom p.hom).comp a = (PowerSeries.mapAlgHom w₀.hom).comp σk :=
    SchemeTorsor.algHomEquivSpec_inv_injective (e := e) (by
      rw [algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc, ha']
      exact hτ₀)
  obtain ⟨φ, hφ, hφ'⟩ := hσ pR hp wR aR (AlgHom.congr_fun h₀)
  let w : CommAlgCat.of k W ⟶ A := CommAlgCat.ofHom { φ with
    commutes' := fun c => (φ.commutes (algebraMap k R c)).trans (r.hom.commutes c) }
  have hw : v ≫ w = r := CommAlgCat.hom_ext (AlgHom.ext φ.commutes)
  obtain ⟨h, hh⟩ := P.exists_lift_comp_act_eq (r := τ)
    (s := discOverMap w ≫ algHomEquivSpec σk ≫ e.inv)
    (by rw [Category.assoc, hs, hτ, ← discOverMap_comp, hw])
  refine ⟨w, hw, CommAlgCat.hom_ext (AlgHom.ext fun x => AlgHom.congr_fun hφ x), h, ?_, hh⟩
  refine P.eq_of_lift_comp_act_eq (r := truncatedι A m ≫ τ) ?_
  rw [← comp_lift_assoc, hh, P.action.act_one_point, ← ha']
  have h₁ : ((TruncatedDisc.ofSeries : A⟦X⟧ →ₐ[A] TruncatedDisc A m).restrictScalars k).comp a =
      ((TruncatedDisc.ofSeries : A⟦X⟧ →ₐ[A] TruncatedDisc A m).restrictScalars k).comp
        ((PowerSeries.mapAlgHom w.hom).comp σk) := AlgHom.ext hφ'
  have h₂ := congrArg (algHomEquivSpec · ≫ e.inv) h₁
  simp only [algHomEquivSpec_comp, Category.assoc] at h₂
  exact h₂.symm

end ClassicalLanglands

end
