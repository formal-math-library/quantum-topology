import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartDegree
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CurveTwoCharts

/-!
# Lines of negative degree have no sections

The divisor of a global section of a line bundle has no poles.  All non-zero rational sections of
the line of a character of a torus torsor on a curve have the same degree, so if it is negative,
there is no global section but zero.

## Main results

* `AlgebraicGeometry.Scheme.Modules.orderAt_nonneg`: no poles where a section is defined.
* `AlgebraicGeometry.Scheme.Modules.sectionDegree_nonneg`: the degree of a global section.
* `AlgebraicGeometry.SplitTorus.eq_zero_of_sectionDegree_neg`: lines of negative degree.
-/

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (L : X.Modules)

/-- A section has no pole where it is defined. -/
theorem orderAt_nonneg {U : X.Opens} (s : Γ(L, U)) {x : X} (hx : x ∈ U) : 0 ≤ L.orderAt s x := by
  by_cases h : ∃ n, L.HasOrderAt s x n
  · obtain ⟨n, h⟩ := h
    rw [L.orderAt_eq h]
    obtain ⟨V, t, hxV, ht, W, hU, hV, _, a, ha, hs, -⟩ := id h
    have : Nonempty ↑(U ⊓ V) := ⟨⟨x, hx, hxV⟩⟩
    obtain ⟨b, hb⟩ := (ht (U ⊓ V) inf_le_right).2 (L.presheaf.map (homOfLE inf_le_left).op s)
    simp only at hb
    have hb0 : b ≠ 0 := by
      rintro rfl
      refine ha ((ht W hV).1 ?_)
      have h₀ := congrArg (L.presheaf.map (homOfLE (le_inf hU hV)).op) hb
      rw [zero_smul, map_zero, map_map_apply, hs] at h₀
      exact h₀.symm.trans (zero_smul _ _).symm
    have h' : L.HasOrderAt s x (ord (X.germToFunctionField (U ⊓ V) b) x) :=
      ⟨V, t, hxV, ht, U ⊓ V, inf_le_left, inf_le_right, this, b, hb0, hb.symm, rfl⟩
    rw [h.unique h']
    have h₁ := ord_le_smul (x := x) (U := U ⊓ V) ⟨hx, hxV⟩ hb0 (1 : X.functionField)
    have h₂ := ord_of_isUnit (U := U ⊓ V) (isUnit_one (M := Γ(X, U ⊓ V))) (x := x) ⟨hx, hxV⟩
    rw [map_one] at h₂
    rw [h₂, Algebra.smul_def, mul_one] at h₁
    exact h₁
  · rw [orderAt, dif_neg h]

/-- The degree of a global section is not negative. -/
theorem sectionDegree_nonneg {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) (s : Γ(L, ⊤)) :
    0 ≤ L.sectionDegree f s :=
  finsum_nonneg fun _ ↦ mul_nonneg (L.orderAt_nonneg s trivial) (by positivity)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.SplitTorus

open ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  [IsIntegral C.left] [IsLocallyNoetherian C.left]

/-- **The line of a character has no global sections if its degree is negative.** -/
theorem eq_zero_of_sectionDegree_neg (F : SchemeTorsor (scheme k M) C) (χ : M)
    {U : C.left.Opens} {r : Γ(F.associatedBundle (FDComod.character k χ), U)} (hr : r ≠ 0)
    (h : (F.associatedBundle (FDComod.character k χ)).sectionDegree C.hom r < 0)
    (s : Γ(F.associatedBundle (FDComod.character k χ), ⊤)) : s = 0 := by
  let _ := HasDerivedCategory.standard C.left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  obtain ⟨U₀, U₁, h₀, h₁, hcov, h₀₁, _, c, hc₀, hc₁⟩ :=
    BunUnipotent.exists_curveTwoCharts (k := k) (C := C) F
  obtain ⟨d, hd⟩ := BunUnipotent.TwoCharts.exists_characterDegree h₀ h₁ h₀₁ hcov c hc₀ hc₁
  by_contra hs
  have h' := Scheme.Modules.sectionDegree_nonneg _ C.hom s
  rw [(hd χ).2.1 _ s hs, ← (hd χ).2.1 U r hr] at h'
  exact h.not_ge h'

end AlgebraicGeometry.SplitTorus

end
