/-
The table of fusion data of a fusion category and its fusion rules.
-/
import Canon.Lemmas.Ocneanu.FusionTables
import Canon.Lemmas.TensorCat.HasFusionRules

/-!
# Fusion tables and fusion rules

A fusion table lists the fusion multiplicities of a category together with the multiplicities of
its simple objects in the unit object. In a fusion category the unit object is simple, so the
second list singles out one label, that of the unit object, and the first list is then a family
of fusion rules with this distinguished label.

* `SharedLemmasB.hasFusionTable_iff`: a fusion category has a given fusion table exactly when it has
  the fusion rules listed there, for the distinguished label singled out by the table.
-/

namespace SharedLemmasB

open CategoryTheory MonoidalCategory TensorCat

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- A fusion category has the fusion table `τ` exactly when the second list of `τ` is one at a
single label `z` and zero elsewhere, and the category has the fusion rules in the first list of `τ`
with `z` the label of the unit object. -/
theorem hasFusionTable_iff {N L : ℕ} (τ : Ocneanu.FusionTable N L) :
    Ocneanu.HasFusionTable k C τ ↔
      ∃ z : Fin N, (∀ i, (τ.2 i : ℕ) = if i = z then 1 else 0) ∧
        letI : Zero (Fin N) := ⟨z⟩
        ∃ X : Fin N → C, HasFusionRules k (fun i j l => (τ.1 i j l : ℕ)) X := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  constructor
  · rintro ⟨f, hf, hu⟩
    obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
    let _ : Zero (Fin N) := ⟨f.symm (SimpleClass.unit k C)⟩
    have h : HasFusionRules k (fun i j l => (τ.1 i j l : ℕ)) fun i => (f i).out :=
      ⟨⟨eqToIso (congrArg SimpleClass.out (f.apply_symm_apply _)) ≪≫ e⟩, fun i => inferInstance,
        fun i j hij => f.injective (SimpleClass.eq_of_nonempty_out_iso hij), fun X hX => by
          obtain ⟨c, hc⟩ := SimpleClass.exists_nonempty_iso_out X hX
          exact ⟨f.symm c, by simpa only [f.apply_symm_apply] using hc⟩, hf⟩
    obtain ⟨e₀⟩ := RealisesFusionRules.unit_iso h
    refine ⟨0, fun i => ?_, _, h⟩
    rw [← hu, (Linear.homCongr k (Iso.refl _) e₀.symm).finrank_eq,
      RealisesFusionRules.finrank_hom h]
    congr
  · rintro ⟨z, hz, X, hX⟩
    let _ : Zero (Fin N) := ⟨z⟩
    have e (i : Fin N) : Nonempty ((RealisesFusionRules.simpleClassEquiv hX i).out ≅ X i) :=
      have := RealisesFusionRules.simple hX i
      SimpleClass.nonempty_out_mk_iso (X i)
    obtain ⟨e₀⟩ := RealisesFusionRules.unit_iso hX
    refine ⟨RealisesFusionRules.simpleClassEquiv hX, fun i j l => ?_, fun i => ?_⟩
    · rw [fusionCoeff_congr k (e i).some (e j).some (e l).some]
      exact RealisesFusionRules.fusionCoeff_eq hX i j l
    · rw [(Linear.homCongr k (e i).some e₀.symm).finrank_eq, RealisesFusionRules.finrank_hom hX,
        hz i]
      congr

end SharedLemmasB
