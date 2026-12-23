import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPullback
import Canon.Lemmas.StatementNotions.AmpleLineBundle.NonvanishingLocus
import Canon.StatementNotions.AmpleLineBundle

/-!
# Inverse images of ample line bundles

## Main results

* `StatementNotions.nonvanishingLocus_pullback`: the zeros of a section pulled back.
* `StatementNotions.IsAmple.pullback`: inverse images along affine morphisms are ample.
-/

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry Scheme.Modules

namespace StatementNotions

variable {X Y : Scheme.{u}} (g : X ⟶ Y) {M N : Y.Modules}

/-- The zeros of a section pulled back are the inverse image of its zeros. -/
theorem nonvanishingLocus_pullback (hM : M.IsInvertible) (s : Γ(M, ⊤)) :
    nonvanishingLocus ((Scheme.Modules.pullback g).obj M)
      (pullbackSectionHom g M (V := ⊤) le_rfl s) = g ⁻¹ᵁ nonvanishingLocus M s := by
  ext x
  obtain ⟨U, hx, e, he⟩ := hM.exists_isGenerator (g x)
  obtain ⟨f, hf⟩ := (he U le_rfl).2 (M.res le_top s)
  rw [res_self] at hf
  have h := mem_nonvanishingLocus_iff (he.pullbackSection g hM.isQuasicoherent)
    (s := pullbackSectionHom g M (V := ⊤) le_rfl s) (f := g.app U f) (x := x) ?_ hx
  · refine h.trans ?_
    rw [← Scheme.preimage_basicOpen]
    exact (mem_nonvanishingLocus_iff he hf.symm hx).symm
  · refine (res_pullbackSection M _ _ s).trans
      ((pullbackSection_res M le_rfl le_top s).symm.trans ?_)
    rw [← hf, pullbackSection_smul, Scheme.Hom.appLE_eq_app]

/-- The inverse image of an ample line bundle along an affine morphism is ample. -/
theorem IsAmple.pullback [IsAffineHom g] (hM : IsAmple M) :
    IsAmple ((Scheme.Modules.pullback g).obj M) := by
  obtain ⟨hM, hY, h⟩ := hM
  refine ⟨hM.pullback g, QuasiCompact.compactSpace_of_compactSpace g, fun x => ?_⟩
  obtain ⟨n, s, hn, hx, hs⟩ := h (g x)
  obtain ⟨h₁, e₁⟩ := exists_mk_tensorPower_eq hM n
  obtain ⟨h₂, e₂⟩ := exists_mk_tensorPower_eq (hM.pullback g) n
  obtain ⟨φ⟩ : Nonempty ((Scheme.Modules.pullback g).obj (tensorPower M n) ≅
      tensorPower ((Scheme.Modules.pullback g).obj M) n) := Scheme.LineClass.mk_eq_mk_iff.1 <|
    ((congrArg (Scheme.LineClass.pullback g) e₁).trans (map_pow _ _ n)).trans e₂.symm
  refine ⟨n, φ.hom.app ⊤ (pullbackSectionHom g _ (V := ⊤) le_rfl s), hn, ?_⟩
  rw [nonvanishingLocus_map_iso, nonvanishingLocus_pullback g h₁]
  exact ⟨hx, hs.preimage g⟩

end StatementNotions
