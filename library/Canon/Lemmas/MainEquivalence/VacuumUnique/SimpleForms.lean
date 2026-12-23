import Canon.Lemmas.MainEquivalence.Chart.CharacterValue

/-!
# Linear forms of the simple roots

If there is a character of `Bun_N`, then the line of each simple root has a first cohomology of
dimension one.  So two linear forms on it are proportional.

## Main results

* `Module.Dual.exists_eq_smul_of_ker_le`: proportional linear forms.
* `LanglandsStatement.IsRootCharacter.exists_ker_eq_coboundaries`: the simple roots.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open Multiplicative (ofAdd)

/-- Two linear forms that are not zero and vanish on the kernel of a third one are proportional. -/
theorem Module.Dual.exists_eq_smul_of_ker_le {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {m l l' : Module.Dual k V} (h : LinearMap.ker m ≤ LinearMap.ker l)
    (h' : LinearMap.ker m ≤ LinearMap.ker l') (hl : l ≠ 0) (hl' : l' ≠ 0) :
    ∃ c : kˣ, l' = (c : k) • l := by
  have key {l} (h : LinearMap.ker m ≤ LinearMap.ker l) : ∃ c : k, c • m = l := by
    have := mem_span_of_iInf_ker_le_ker (L := fun _ : Unit ↦ m) (K := l) (by simpa using h)
    rwa [Set.range_const, Submodule.mem_span_singleton] at this
  obtain ⟨c, rfl⟩ := key h
  obtain ⟨c', rfl⟩ := key h'
  have hc : c ≠ 0 := fun h ↦ hl (by rw [h, zero_smul])
  have hc' : c' ≠ 0 := fun h ↦ hl' (by rw [h, zero_smul])
  refine ⟨Units.mk0 c' hc' / Units.mk0 c hc, ?_⟩
  rw [smul_smul, Units.val_div_eq_div_val, Units.val_mk0, Units.val_mk0, div_mul_cancel₀ _ hc]

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {P : Pinning k H Λ} {F : SchemeTorsor P.toBorelTorus.torusGroup X}
  {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}

/-- If `Bun_N` has a character, then the trivial cocycles of the line of a simple root are the
kernel of a linear form. -/
theorem IsRootCharacter.exists_ker_eq_coboundaries (hχ : IsRootCharacter P F χ)
    (hG : IsReductive k H) (w : TorusFrame F) {α : Λ} (hα : α ∈ P.simpleRoots) :
    ∃ l : Module.Dual k w.curve.A, LinearMap.ker l = w.coboundaries α := by
  classical
  obtain ⟨deg, hA, -⟩ := P.toBorelTorus.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hA
  obtain ⟨_, _, l, hl, -⟩ := hχ.exists_linearForm w.twoCharts hG hr
  have h (z) : l ⟨α, hα⟩ z = 0 ↔ ∃ o₀ o₁, z = w.curve.i₀ o₀ - w.point (ofAdd α) *
    w.curve.i₁ o₁ := (hl ⟨α, hα⟩).2.2 z
  refine ⟨l ⟨α, hα⟩, le_antisymm (fun z hz ↦ ?_) (sup_le ?_ ?_)⟩
  · obtain ⟨o₀, o₁, rfl⟩ := (h z).1 hz
    exact sub_mem (Submodule.mem_sup_left ⟨o₀, rfl⟩) (Submodule.mem_sup_right ⟨o₁, rfl⟩)
  · rintro _ ⟨z, rfl⟩
    exact (h _).2 ⟨z, 0, by simp⟩
  · rintro _ ⟨z, rfl⟩
    exact (h _).2 ⟨0, -z, by simp⟩

end LanglandsStatement

end
