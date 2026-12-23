/-
Diffeomorphisms smoothly isotopic to the identity.
-/
import Canon.Manifold.MappingClassGroupRel
import Canon.Lemmas.Topology.Isotopy

/-!
# Diffeomorphisms smoothly isotopic to the identity

`Manifold.IsSmoothlyIsotopicRefl φ` says that the identity and the diffeomorphism `φ` are
smoothly isotopic through the group of all diffeomorphisms
(`Surface.SmoothIsotopicThrough`).  Such diffeomorphisms are closed under composition and
inverse, are isotopic to the identity through homeomorphisms, and are ends of smooth families of
diffeomorphisms starting at the identity.

## Main results

* `Manifold.IsSmoothlyIsotopicRefl.of_family`: ends of smooth families.
* `Manifold.IsSmoothlyIsotopicRefl.exists_family`: a family with the given end.
* `Manifold.IsSmoothlyIsotopicRefl.isotopicB`: isotopy through homeomorphisms.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The diffeomorphism `φ` is smoothly isotopic to the identity through diffeomorphisms. -/
def IsSmoothlyIsotopicRefl (φ : M ≃ₘ⟮I, I⟯ M) : Prop :=
  Surface.SmoothIsotopicThrough I (diffeoGroupRel I (fun x : PEmpty.{1} => (x.elim : M))) 1
    φ.toHomeomorph

namespace IsSmoothlyIsotopicRefl

variable {φ ψ : M ≃ₘ⟮I, I⟯ M}

/-- The homeomorphism of a diffeomorphism is a member of the group of all diffeomorphisms. -/
private theorem toHomeomorph_mem (φ : M ≃ₘ⟮I, I⟯ M) :
    φ.toHomeomorph ∈ diffeoGroupRel I (fun x : PEmpty.{1} => (x.elim : M)) :=
  ⟨φ.contMDiff, φ.symm.contMDiff, funext fun x => x.elim⟩

/-- The end of a smooth family of diffeomorphisms which starts at the identity. -/
theorem of_family {Ψ : ℝ → M ≃ₘ⟮I, I⟯ M}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => Ψ p.1 p.2) (h0 : ∀ x, Ψ 0 x = x)
    (h1 : ∀ x, Ψ 1 x = φ x) : IsSmoothlyIsotopicRefl φ :=
  ⟨fun t => (Ψ t).toHomeomorph, fun t => toHomeomorph_mem (Ψ t), hΨ, Homeomorph.ext h0,
    Homeomorph.ext h1⟩

/-- The identity. -/
theorem refl : IsSmoothlyIsotopicRefl (Diffeomorph.refl I M ∞) :=
  of_family (Ψ := fun _ => Diffeomorph.refl I M ∞) contMDiff_snd (fun _ => rfl) fun _ => rfl

/-- A smooth family of diffeomorphisms which starts at the identity and ends at `φ`. -/
theorem exists_family (h : IsSmoothlyIsotopicRefl φ) :
    ∃ Ψ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Ψ p.1 p.2) ∧
      (∀ x, Ψ 0 x = x) ∧ ∀ x, Ψ 1 x = φ x := by
  obtain ⟨F, hF, hs, h0, h1⟩ := h
  exact ⟨fun t =>
    { toEquiv := (F t).toEquiv
      contMDiff_toFun := (hF t).1
      contMDiff_invFun := (hF t).2.1 },
    hs, fun x => congrArg (fun f : M ≃ₜ M => f x) h0,
    fun x => congrArg (fun f : M ≃ₜ M => f x) h1⟩

/-- Composites. -/
theorem trans (hφ : IsSmoothlyIsotopicRefl φ) (hψ : IsSmoothlyIsotopicRefl ψ) :
    IsSmoothlyIsotopicRefl (φ.trans ψ) := by
  have h := hψ.mul hφ
  rw [one_mul] at h
  exact h

/-- Inverses. -/
theorem symm (hφ : IsSmoothlyIsotopicRefl φ) : IsSmoothlyIsotopicRefl φ.symm := by
  have h := (Surface.SmoothIsotopicThrough.symm hφ).mul
    (Surface.SmoothIsotopicThrough.refl (I := I) (inv_mem (toHomeomorph_mem φ)) φ.symm.contMDiff)
  rw [mul_inv_cancel, one_mul] at h
  exact h

/-- A diffeomorphism smoothly isotopic to the identity is isotopic to it through
homeomorphisms. -/
theorem isotopicB (hφ : IsSmoothlyIsotopicRefl φ) :
    (Homeomorph.refl M).IsotopicB φ.toHomeomorph := by
  obtain ⟨F, -, hs, h0, h1⟩ := hφ
  refine Homeomorph.isotopic_iff.2 ⟨⟨fun p => F p.1 p.2, ?_⟩, fun x => ?_, fun x => ?_,
    fun t => (F t).isHomeomorph⟩
  · exact hs.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · show F ((0 : unitInterval) : ℝ) x = x
    rw [Set.Icc.coe_zero, h0]
    rfl
  · show F ((1 : unitInterval) : ℝ) x = φ x
    rw [Set.Icc.coe_one, h1]
    rfl

end IsSmoothlyIsotopicRefl

end Manifold
