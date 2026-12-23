/-
The corrected intersection number of a pair of families of words.
-/
import Canon.Lemmas.Walker.Assembly.CountTransport
import Canon.Lemmas.Walker.Assembly.IsotopyTransport
import Canon.Lemmas.Walker.Assembly.Words

/-!
# The corrected intersection number of a pair of families of words

A pair of families of words, one for each handlebody, gives homomorphisms from the group of a closed
surface to two free groups, and with an isotopy of the representations of the surface group a
corrected intersection number.  Every group with a free basis whose images are standard generators,
with two homomorphisms to free groups, has the corrected intersection numbers of its words.

## Main definition

* `ComparisonTheorems.Walker.WordPair.IsValue W w`: some isotopy gives the words `W` the corrected
  intersection number `w`.

## Main result

* `ComparisonTheorems.Walker.WordPair.isValue_iff`: groups and words have the same corrected intersection
  numbers.
-/

open Matrix Function
open Casson.IsCassonOrientation
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ}

/-- The number `w` is a corrected intersection number of the pair of families of words `W`, for some
isotopy of the representations of the surface group. -/
def WordPair.IsValue (W : WordPair g) (w : ℝ) : Prop :=
  ∃ Φ : ℝ → Equiv.Perm (SurfaceGroup g →* specialUnitaryGroup (Fin 2) ℂ), IsStratifiedIsotopy Φ ∧
    IsCorrectedIntersection (FreeGroupBasis.ofFreeGroup (Fin (2 * g)))
      (PresentedGroup.mk {boundaryWord g}) (wordHom W.u W.hu) (wordHom W.v W.hv)
      (FreeGroupBasis.ofFreeGroup (Fin g)) (FreeGroupBasis.ofFreeGroup (Fin g)) Φ w

variable {F Γ G₁ G₂ : Type*} [Group F] [Group Γ] [Group G₁] [Group G₂]
  [SU2Rep.HasTraceCharts G₁ (3 * g - 3)] [SU2Rep.HasTraceCharts G₂ (3 * g - 3)]
  [SU2Rep.HasTraceCharts Γ (6 * g - 6)]

omit [SU2Rep.HasTraceCharts G₁ (3 * g - 3)] [SU2Rep.HasTraceCharts Γ (6 * g - 6)] in
/-- The words of a homomorphism of a surface group to a free group determine it. -/
theorem repr_apply_eq_wordHom {c : FreeGroupBasis (Fin (2 * g)) F} {p : F →* Γ} {j : Γ →* G₁}
    {x : FreeGroupBasis (Fin g) G₁} {u : Fin (2 * g) → FreeGroup (Fin g)}
    (hu : ∀ k, x.repr (j (p (c k))) = u k) (hu' : FreeGroup.lift u (boundaryWord g) = 1)
    {e : Γ ≃* SurfaceGroup g} (he : ∀ x, e (p x) = PresentedGroup.mk _ (c.repr x)) (y : Γ) :
    x.repr (j y) = wordHom u hu' (e y) := by
  obtain ⟨z, hz⟩ := PresentedGroup.mk_surjective _ (e y)
  have hy : p (c.repr.symm z) = y := e.injective (by rw [he, c.repr.apply_symm_apply, hz])
  have h : ((x.repr : G₁ →* FreeGroup (Fin g)).comp j).comp p =
      (FreeGroup.lift u).comp (c.repr : F →* FreeGroup (Fin (2 * g))) :=
    c.ext_hom _ _ fun k => by simp [hu, c.repr_apply_coe]
  have h' := DFunLike.congr_fun h (c.repr.symm z)
  rw [← hz, ← hy, wordHom_mk]
  simpa using h'

/-- **Groups and words have the same corrected intersection numbers.** -/
theorem WordPair.isValue_iff {c : FreeGroupBasis (Fin (2 * g)) F} {p : F →* Γ} {j₁ : Γ →* G₁}
    {j₂ : Γ →* G₂} {x₁ : FreeGroupBasis (Fin g) G₁} {x₂ : FreeGroupBasis (Fin g) G₂}
    (hp : SU2Rep.IsStandardGenerators (fun i => p (evenTerms c i)) fun i => p (oddTerms c i))
    {W : WordPair g} (hu : ∀ k, x₁.repr (j₁ (p (c k))) = W.u k)
    (hv : ∀ k, x₂.repr (j₂ (p (c k))) = W.v k) {w : ℝ} :
    W.IsValue w ↔
      ∃ Φ, IsStratifiedIsotopy Φ ∧ IsCorrectedIntersection c p j₁ j₂ x₁ x₂ Φ w := by
  obtain ⟨e, he⟩ := exists_mulEquiv_surfaceGroup c p hp
  have he' : ∀ x, p (c.repr.symm x) = e.symm (PresentedGroup.mk _ x) := fun x => by
    rw [← e.symm_apply_apply (p _), he, c.repr.apply_symm_apply]
  have h₁ := repr_apply_eq_wordHom hu W.hu he
  have h₂ := repr_apply_eq_wordHom hv W.hv he
  constructor
  · rintro ⟨Φ, hΦ, h⟩
    refine ⟨_, hΦ.permCongr e.symm, h.of_mulEquiv c.repr.symm e.symm x₁.repr.symm x₂.repr.symm
      (fun i => c.repr.eq_symm_apply.2 (c.repr_apply_coe i)) he'
      (fun y => x₁.repr.eq_symm_apply.2 ?_) (fun y => x₂.repr.eq_symm_apply.2 ?_)
      (fun i => x₁.repr.eq_symm_apply.2 (x₁.repr_apply_coe i))
      fun i => x₂.repr.eq_symm_apply.2 (x₂.repr_apply_coe i)⟩
    · rw [h₁, e.apply_symm_apply]
    · rw [h₂, e.apply_symm_apply]
  · rintro ⟨Φ, hΦ, h⟩
    exact ⟨_, hΦ.permCongr e, h.of_mulEquiv c.repr e x₁.repr x₂.repr
      (fun i => (c.repr_apply_coe i).symm) (fun x => (he x).symm) (fun y => (h₁ y).symm)
      (fun y => (h₂ y).symm) (fun i => (x₁.repr_apply_coe i).symm)
      fun i => (x₂.repr_apply_coe i).symm⟩

end ComparisonTheorems.Walker
