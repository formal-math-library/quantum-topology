import Canon.Lemmas.LanglandsStatement.Semipurity.FrameExt
import Canon.Lemmas.MainEquivalence.Coefficients.DimensionBound

/-!
# Injective modules over operators with a frame

The lifts of a frame are divisible on an injective module, also on the elements that other lifts
kill. The elements that all lifts kill are the maps from the trivial connection.

## Main results

* `DifferentialFrame.exists_op_smul_eq`: the lifts are divisible.
* `DifferentialFrame.exists_hom_of_op_smul_eq_zero`: maps from the trivial connection.
-/

noncomputable section

universe u

open CategoryTheory MvPolynomial Semipurity

namespace DifferentialFrame

variable {R D : Type u} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)

/-- **The lifts of a frame are divisible on injective modules**, also on the elements that others
kill. -/
theorem exists_op_smul_eq {J : ModuleCat.{u} D} [Injective J] {U : Set (Fin n)} {m : Fin n}
    (hm : m ∉ U) {w : J} (hw : ∀ j ∈ U, Φ.op j • w = 0) :
    ∃ w' : J, (∀ j ∈ U, Φ.op j • w' = 0) ∧ Φ.op m • w' = w := by
  let L : Submodule D D := ⨆ i : U, LinearMap.range (rightMul Φ i).hom
  have hL (j : U) : Φ.op j ∈ L :=
    Submodule.mem_iSup_of_mem j ⟨1, one_mul (Φ.op j)⟩
  have hmem (s : MvPolynomial (Fin n) R) : Φ.nf s ∈ L ↔ ∀ α ∈ s.support, ∃ i ∈ U, α i ≠ 0 := by
    refine (mem_iSup_range_rightMul Φ (fun i : U => i.1)).trans ?_
    rw [Subtype.range_coe, mem_ideal_span_X_image]
  have hr : L ≤ L.comap (rightMul Φ m).hom := fun P hP => by
    obtain ⟨s, rfl⟩ := Φ.nf.surjective P
    change Φ.nf s * Φ.op m ∈ L
    rw [← Φ.nf_mul_X, hmem]
    intro α hα
    rw [mem_support_iff, coeff_mul_X'] at hα
    split_ifs at hα with h
    · obtain ⟨i, hi, h'⟩ := (hmem s).1 hP _ (mem_support_iff.2 hα)
      exact ⟨i, hi, fun h₀ => h' (by rw [Finsupp.tsub_apply, h₀, zero_tsub])⟩
    · exact absurd rfl hα
  let r : (D ⧸ L) →ₗ[D] (D ⧸ L) := Submodule.mapQ L L (rightMul Φ m).hom hr
  have hinj : Function.Injective r := by
    refine (injective_iff_map_eq_zero r).2 fun P hP => ?_
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective L P
    obtain ⟨s, rfl⟩ := Φ.nf.surjective P
    refine (Submodule.Quotient.mk_eq_zero L).2 ((hmem s).2 fun α hα => ?_)
    have hP : Φ.nf s * Φ.op m ∈ L := (Submodule.Quotient.mk_eq_zero L).1 hP
    rw [← Φ.nf_mul_X, hmem] at hP
    obtain ⟨i, hi, h⟩ := hP (α + Finsupp.single m 1) (by
      rw [mem_support_iff, coeff_mul_X]
      exact mem_support_iff.1 hα)
    refine ⟨i, hi, ?_⟩
    rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hi hm), add_zero] at h
  let f : (D ⧸ L) →ₗ[D] J := L.liftQ (LinearMap.toSpanSingleton D J w) (iSup_le fun j => by
    rintro _ ⟨P, rfl⟩
    change (P * Φ.op j) • w = 0
    rw [mul_smul, hw j j.2, smul_zero])
  have : Mono (ModuleCat.ofHom r) := (ModuleCat.mono_iff_injective _).2 hinj
  let g := (Injective.factorThru (ModuleCat.ofHom f) (ModuleCat.ofHom r)).hom
  have hg (P : D ⧸ L) : g (r P) = f P := congrArg (fun φ => φ.hom P)
    (Injective.comp_factorThru (ModuleCat.ofHom f) (ModuleCat.ofHom r))
  refine ⟨g (Submodule.Quotient.mk 1), fun j hj => ?_, ?_⟩
  · refine (g.map_smul _ _).symm.trans ((congrArg g ?_).trans g.map_zero)
    refine (congrArg (Submodule.Quotient.mk (p := L)) (mul_one (Φ.op j))).trans ?_
    exact (Submodule.Quotient.mk_eq_zero L).2 (hL ⟨j, hj⟩)
  · refine (g.map_smul _ _).symm.trans ((congrArg g ?_).trans ((hg (Submodule.Quotient.mk 1)).trans
      (one_smul D w)))
    refine congrArg (Submodule.Quotient.mk (p := L)) ?_
    exact (mul_one (Φ.op m)).trans (one_mul (Φ.op m)).symm

/-- **Maps from the trivial connection** are the elements that the lifts of the frame kill. -/
theorem exists_hom_of_op_smul_eq_zero {N J : ModuleCat.{u} D} {ν : N}
    (hgen : Function.Bijective fun r : R => Φ.coeff r • ν) (hop : ∀ i, Φ.op i • ν = 0) {u : J}
    (hu : ∀ i, Φ.op i • u = 0) : ∃ g : N ⟶ J, g.hom ν = u := by
  have hs : Function.Surjective (LinearMap.toSpanSingleton D N ν) := fun y => by
    obtain ⟨r, hr⟩ := hgen.2 y
    exact ⟨Φ.coeff r, hr⟩
  have hk : LinearMap.ker (LinearMap.toSpanSingleton D N ν) ≤
      LinearMap.ker (LinearMap.toSpanSingleton D J u) := fun P hP => by
    obtain ⟨s, rfl⟩ := Φ.nf.surjective P
    have hP : Φ.nf s • ν = 0 := hP
    rw [nf_smul_trivial Φ hop] at hP
    have : MvPolynomial.coeff 0 s = 0 :=
      hgen.1 (hP.trans ((congrArg (· • ν) Φ.coeff.map_zero).trans (zero_smul D ν)).symm)
    change Φ.nf s • u = 0
    rw [nf_smul_trivial Φ hu, this, map_zero, zero_smul]
  let e := (LinearMap.toSpanSingleton D N ν).quotKerEquivOfSurjective hs
  refine ⟨ModuleCat.ofHom ((Submodule.liftQ _ _ hk).comp e.symm.toLinearMap), ?_⟩
  have he : e.symm ν = Submodule.Quotient.mk 1 := by
    rw [LinearEquiv.symm_apply_eq]
    exact (one_smul D ν).symm
  exact (congrArg (Submodule.liftQ _ _ hk) he).trans (one_smul D u)

end DifferentialFrame

end
