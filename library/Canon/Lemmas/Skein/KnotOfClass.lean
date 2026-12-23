/-
Framed knots in one free homotopy class of unoriented loops have one class in the skein module
at `A = -1`.
-/
import Canon.Lemmas.Skein.WordMap

/-!
# The skein class of the knots of a class of loops

Let `M` be a connected oriented 3-manifold with base point `x`.  The classes of the elements of
`π₁(M, x)` under inversion and conjugation are the free homotopy classes of unoriented closed
curves of `M`.  All framed knots whose core curve lies in one such class have the same class in
the Kauffman bracket skein module at `A = -1`
(`Skein.SkeinModule.exists_forall_mk_eq_of_class`): the isomorphism of the skein module onto the
skein algebra of the group sends each of them to minus the class of the class of loops.
-/

open scoped Manifold ContDiff

namespace Skein

open CharacterVariety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [ConnectedSpace M]

/-- **One class of loops, one skein class.**  Let `M` be a connected oriented 3-manifold and `w`
a class of elements of `π₁(M, x)` under inversion and conjugation.  There is an element of the
skein module of `M` over `ℂ` at `A = -1` which is the class of every framed knot whose core
curve is represented by an element of `w`. -/
theorem SkeinModule.exists_forall_mk_eq_of_class (hE : Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I M) (x : M)
    (w : Quot fun a b : FundamentalGroup M x => b = a⁻¹ ∨ IsConj a b) :
    ∃ v : SkeinModule o ℂ (-1),
      ∀ (K : FramedLink I M) (c : C(Circle, M)) (g : FundamentalGroup M x),
        (K.HasCores fun _ : Fin 1 => c) → FundamentalGroup.RepresentsLoop g c →
          Quot.mk _ g = w → SkeinModule.mk o ℂ (-1) K = v := by
  obtain ⟨e₀, he₀⟩ := exists_linearEquiv_groupSkeinAlgebra o hE x
  refine ⟨e₀.symm (-GroupSkeinAlgebra.ofClass ℂ w), fun K c g hK hg hw => ?_⟩
  have h := he₀ 1 K (fun _ => c) hK (fun _ => g) fun _ => hg
  rw [Fin.prod_univ_one] at h
  rw [← hw, GroupSkeinAlgebra.ofClass_mk, ← h, e₀.symm_apply_apply]

end Skein
