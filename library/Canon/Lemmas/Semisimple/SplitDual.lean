import Canon.Lemmas.Semisimple.Split
import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.Pivotal.DualFamily

/-!
# Duals in a family with scalar endomorphisms

Let `C` be a monoidal linear category over a field `k` (not assumed algebraically closed) and
`X : I → C` a finite Hom-orthogonal family of nonzero objects with scalar endomorphisms such
that every object is a finite direct sum of members of the family. Let `X' i` be a dual of
`X i`. Then:

* `Decomposition.nonempty_dual`: every object is a finite direct sum of members of `X'`;
* `exists_dualIndex`: there is `σ : I → I` with `X' i ≅ X (σ i)`;
* `dualIndex_involutive`: if the `X' i` are two-sided duals, any such `σ` is an involution;
* `finrank_unit_hom_tensor_family`: the unit object occurs in `X i ⊗ X j` once if `j = σ i` and not
  at all otherwise.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Semisimple

universe v u w

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
variable {I : Type w} {X X' : I → C} [∀ i, ExactPairing (X i) (X' i)]

/-- If the `X' i` are two-sided duals, a function `σ` with `X' i ≅ X (σ i)` is an involution. -/
theorem dualIndex_involutive [∀ i, ExactPairing (X' i) (X i)] (o : HomOrthogonal X)
    (h0 : ∀ i, 𝟙 (X i) ≠ 0) (σ : I → I) (hσ : ∀ i, Nonempty (X' i ≅ X (σ i))) :
    Function.Involutive σ := by
  intro i
  obtain ⟨e⟩ := hσ i
  obtain ⟨e'⟩ := hσ (σ i)
  -- `X i` is a right dual of `X' i ≅ X (σ i)`, and so is `X' (σ i) ≅ X (σ (σ i))`
  let p : ExactPairing (X (σ i)) (X i) := exactPairingCongrLeft e.symm
  exact eq_of_iso o h0 ⟨e'.symm ≪≫ rightDualIso inferInstance p⟩

end

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {I : Type w} {X X' : I → C} [∀ i, ExactPairing (X i) (X' i)]

/-- If every dual `X' i` is a finite direct sum of members of the family `X`, then every finite
direct sum of members of `X` is a finite direct sum of members of the dual family. -/
theorem Decomposition.nonempty_dual [Finite I] {Z : C} (D : Decomposition X Z)
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (h0 : ∀ i, 𝟙 (X i) ≠ 0) (hdec : ∀ i, Nonempty (Decomposition X (X' i))) :
    Nonempty (Decomposition X' Z) :=
  D.nonempty_of_family hdec (Pivotal.homOrthogonal_dual o)
    (fun i => Pivotal.scalarEnd_dual (X i) (X' i) (hs i))
    (fun i => Pivotal.id_ne_zero_dual (X i) (X' i) (h0 i)) h0

/-- Each dual `X' i` is isomorphic to a member `X (σ i)` of the family. -/
theorem exists_dualIndex (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (h0 : ∀ i, 𝟙 (X i) ≠ 0) (hdec : ∀ i, Nonempty (Decomposition X (X' i))) :
    ∃ σ : I → I, ∀ i, Nonempty (X' i ≅ X (σ i)) := by
  choose σ hσ using fun i => (hdec i).some.exists_iso_of_scalarEnd
    (Pivotal.scalarEnd_dual (X i) (X' i) (hs i)) (Pivotal.id_ne_zero_dual (X i) (X' i) (h0 i)) h0
  exact ⟨σ, hσ⟩

/-- The unit object occurs in `X i ⊗ X j` exactly once if `X j` is the dual of `X i`, and not
at all otherwise: `dim (𝟙 ⟶ X i ⊗ X j)` is `1` for `j = σ i` and `0` otherwise. -/
theorem finrank_unit_hom_tensor_family [DecidableEq I] (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (σ : I → I) (hσ : ∀ i, Nonempty (X' i ≅ X (σ i))) (i j : I) :
    Module.finrank k (𝟙_ C ⟶ X i ⊗ X j) = if j = σ i then 1 else 0 := by
  obtain ⟨e⟩ := hσ i
  rw [← (tensorLeftHomLinearEquiv (k := k) (𝟙_ C) (X i) (X' i) (X j)).finrank_eq,
    (Linear.homCongr k (ρ_ (X' i)).symm (Iso.refl (X j))).finrank_eq.symm,
    (Linear.homCongr k e.symm (Iso.refl (X j))).finrank_eq.symm, finrank_hom_family o hs h0]
  exact if_congr eq_comm rfl rfl

end CategoryTheory.Semisimple
