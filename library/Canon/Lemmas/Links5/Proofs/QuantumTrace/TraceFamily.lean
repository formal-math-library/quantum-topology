/-
Quantum trace families of connected marked surfaces from those of smooth surfaces.
-/
import Canon.Lemmas.Links5.Proofs.QuantumTrace.ElementaryValues
import Canon.Lemmas.Links5.Proofs.QuantumTrace.PuncturedSkein
import Canon.Lemmas.Links5.Proofs.QuantumTrace.SameEdges
import Canon.Lemmas.Links5.Proofs.StatedTrace.ChekhovFock
import Canon.Lemmas.QuantumTrace.Reindex.Main

/-!
# Quantum trace families of connected marked surfaces

A quantum trace of smooth surfaces gives one of connected marked surfaces, with the same values on
the stated tangles and their thickenings.  For each triangulation of a marked surface one takes a
smooth triangulation of the surface without its marked points with the same edges; the values do not
depend on the choice.

The two notions differ in the surfaces for which they ask the State Sum Property.  That of
`Skein.HasStateSumAndElementaryCases` speaks of all smooth surfaces with a smooth triangulation,
that of `Canon.IsQuantumTraceFamily` only of the connected ones, glued from one or two connected
pieces.

## Main results

* `Links5.exists_isQuantumTraceFamily`: a quantum trace of smooth surfaces gives a quantum trace
  family of connected marked surfaces with the same values.
-/

open Set Canon Skein MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace Links5

variable {w : ℂˣ} {S : MarkedSurface}

/-- The State Sum Property and the Elementary Cases are the two properties of a quantum trace. -/
theorem isQuantumTrace_of_hasStateSumAndElementaryCases {Tr : SurfaceTraces w}
    (h : HasStateSumAndElementaryCases w Tr) : IsQuantumTrace w Tr := by
  refine ⟨h.1.1, h.1.2, fun S _ _ _ o F E _ _ lam hl f hs K x hx => h.2 S o F E lam hl f hs K x ?_⟩
  obtain ⟨p₁, p₂, ε₁, ε₂, k, hK, hx⟩ := hx
  refine ⟨p₁, p₂, ε₁, ε₂, k, hK, hx.imp (fun h => ?_) fun h => ?_⟩
  · rwa [cornerArcValue_eq_cornerValue hs]
  · convert h
    simp [HasStateSumAndElementaryCases.returnArcValue, IsQuantumTrace.returnValue]

/-- Relabelling the faces keeps the coordinates in the bases of monomials. -/
theorem relabel_torusEquiv {F F' E : Type*} [Fintype F] [Fintype F'] [Fintype E] (L : Matrix E E ℤ)
    {side : F → Fin 3 → E} {side' : F' → Fin 3 → E} (τ : F ≃ F') (r : F → Fin 3)
    (h : ∀ f k, side' (τ f) (k + r f) = Equiv.refl E (side f k)) (x : BasedQuantumTorus w L) :
    ChekhovFock.relabel w side side' (Equiv.refl E) τ r h (torusEquiv w L side x) =
      torusEquiv w L side' x := by
  refine LinearMap.congr_fun (f := (ChekhovFock.relabel w side side' _ τ r h).toLinearMap ∘ₗ
    (torusEquiv w L side).toLinearMap) (g := (torusEquiv w L side').toLinearMap)
    ((BasedQuantumTorus.basis w L).ext fun a => ?_) x
  rw [BasedQuantumTorus.basis_apply]
  change ChekhovFock.relabel w side side' _ τ r h (torusEquiv w L side _) = torusEquiv w L side' _
  rw [torusEquiv_monomial, torusEquiv_monomial, ChekhovFock.relabel_monomial]
  rfl

/-- A quantum trace of smooth surfaces gives a homomorphism for every triangulation of a marked
surface, with the values of the quantum trace for all smooth triangulations with the same edges. -/
theorem exists_traceHom {Tr : SurfaceTraces w} (hTr : IsQuantumTrace w Tr)
    (T : Canon.IdealTriangulation S) :
    ∃ f : S.BWSkein (w ^ (-2 : ℤ)) →ₐ[ℂ] T.gluing.balancedAlgebra w,
      ∀ (lam : Surface.IdealTriangulation S.punctured (Fin T.numFaces) (Fin T.numEdges))
        (h : lam.IsSmooth (𝓡∂ 2) (puncturedOrientation S)),
        (∀ e, Subtype.val '' lam.edgeSet e = (T.edge e).inner) →
        ∀ (α : Canon.Skein.StatedTangle S.punctured) (K : StatedSurfaceTangle (𝓡∂ 2) S.punctured),
          Thickens α K → torusEquiv w T.gluing.skewAdjacency lam.side
              (f (S.bwClass _ (Canon.Skein.freeClass ℂ α)) : T.gluing.ChekhovFockAlgebra w) =
            Tr S.punctured _ _ _ lam h (op (CoarseStatedSkein.mk _ ℂ _ K)) := by
  obtain ⟨lam₀, h₀, hside, hedge⟩ := exists_isSmooth_idealTriangulation (T := T)
  have hs : ∀ f k, Equiv.refl _ (T.side f k) = lam₀.side (Equiv.refl _ f) k := fun f k =>
    (congrFun₂ hside f k).symm
  obtain ⟨Ψ, hΨ, hbal⟩ := exists_chekhovFockAlgEquiv (R := ℂ) T.gluing (.refl _) (.refl _) hs w
  have hΨ' : ∀ x, torusEquiv w T.gluing.skewAdjacency lam₀.side x = Ψ x := fun x =>
    LinearMap.congr_fun (f := (torusEquiv w T.gluing.skewAdjacency lam₀.side).toLinearMap)
      (g := Ψ.toLinearMap) ((BasedQuantumTorus.basis w _).ext fun a => by
        rw [BasedQuantumTorus.basis_apply]
        exact (torusEquiv_monomial _ _ _ _).trans (hΨ a).symm) x
  have hA : (w⁻¹ ^ 2 : ℂˣ) = w ^ (-2 : ℤ) := by
    rw [zpow_neg, inv_pow]
    rfl
  rw [← hA]
  let e := bwStatedSkeinEquiv (puncturedOrientation S) ℂ (w⁻¹ ^ 2)
  let g := (Tr S.punctured _ _ _ lam₀ h₀).comp e.toAlgHom
  refine ⟨((Ψ.symm.toAlgHom.comp (ChekhovFock.balanced w lam₀.side).val).codRestrict _ fun x =>
    (hbal _).2 ((Ψ.apply_symm_apply x.1).symm ▸ x.2)).comp g, fun lam h he α K hK => ?_⟩
  obtain ⟨τ, r, hr, hhom⟩ := exists_isFaceHomotopic h₀ h fun e =>
    Subtype.val_injective.image_injective ((hedge e).trans (he e).symm)
  have h1 : e (S.bwClass _ (Canon.Skein.freeClass ℂ α)) = op (CoarseStatedSkein.mk _ ℂ _ K) :=
    bwStatedSkeinEquiv_mk (o := puncturedOrientation S) hK
  rw [hTr.coe_apply_mk_eq_relabel_of_isFaceHomotopic h₀ h (Equiv.refl _) τ r hr hhom K,
    ← relabel_torusEquiv _ τ r hr, hΨ', ← h1]
  exact congrArg _ (Ψ.apply_symm_apply _)

/-- **Quantum trace families.**  A family of homomorphisms for smooth surfaces with the State Sum
Property and the Elementary Cases gives a family with these properties for connected marked
surfaces, with the same values. -/
theorem exists_isQuantumTraceFamily {Tr : SurfaceTraces w}
    (hTr : HasStateSumAndElementaryCases w Tr) :
    ∃ Tr' : TraceFamily w, IsQuantumTraceFamily Tr' ∧ TakesValuesOf Tr'.value Tr := by
  choose f hf using fun (S : MarkedSurface) (T : Canon.IdealTriangulation S) =>
    exists_traceHom (isQuantumTrace_of_hasStateSumAndElementaryCases hTr) T
  have h : TakesValuesOf (TraceFamily.value fun S T _ => f S T) Tr := fun S T _ => hf S T
  exact ⟨fun S T _ => f S T, ⟨h.hasStateSumProperty hTr.1, h.hasElementaryValues hTr.2⟩, h⟩

end Links5
