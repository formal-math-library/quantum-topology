import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.PulledEdges

/-!
# Universal edges pull back along constant sections

Let `M` be a left fibration over a space `W` over the operations, with a section that is constant
over the pushes of an operator.  If the points of `W` move along these pushes by universally left
adjointable maps, then edges of sheaves on `M` with universal values pull back to such edges on `W`.

## Main results

* `SatakeTheory.isUniversalEdge_section`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}}
  {W M : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {ω' : M ⟶ nerve (Operation π)} {a' : M ⟶ animatedAlgebras k} {g : M ⟶ W}
  (hω : g ≫ ω = ω') (ha : g ≫ a = a') (hW : SSet.leftFibrations (lift ω a))
  (hM : SSet.leftFibrations (lift ω' a')) (hg : SSet.leftFibrations g)
  {e : W ⟶ M} (he : e ≫ g = 𝟙 W) (heω : e ≫ ω' = ω) (hea : e ≫ a' = a)

include hω ha hW hM hg he heω hea in
/-- **Edges with universal values pull back along constant sections** to such edges. -/
theorem isUniversalEdge_section {G : pullback a (toAnimated k) ⟶ pullback a' (toAnimated k)}
    (hG : G ≫ pullback.fst a' (toAnimated k) = pullback.fst a (toAnimated k) ≫ e)
    (hGω : G ≫ pullback.fst a' (toAnimated k) ≫ ω' = pullback.fst a (toAnimated k) ≫ ω)
    (hGa : G ≫ pullback.snd a' (toAnimated k) = pullback.snd a (toAnimated k))
    {z : (correspondenceFamily (pullback.fst a' (toAnimated k) ≫ ω')
      (pullback.snd a' (toAnimated k)) (moduleFamilyProj k)) _⦋1⦌}
    (hU : ∀ c : Fin (π.obj (z.1.obj 1)).card,
      HasAdjointablePush hW ((SubOperation.toOperation z.1).map (pushHom c)))
    (hc : ∀ c : Fin (π.obj (z.1.obj 1)).card,
      IsConstantSectionOver ω a g e ((SubOperation.toOperation z.1).map (pushHom c)))
    (hz : IsUniversalEdge _ _ _ z) : IsUniversalEdge _ _ _
      ((correspondenceFamily.pullback (moduleFamilyProj k) G hGω hGa).app _ z) := by
  intro c
  obtain ⟨h, L, hLω, hLa, h₀, h₁, hadj⟩ := hU c
  let T : PartTransport ω a (pushHom c) :=
    ⟨Prestack.Hom.points h, L, hLω.trans (congrArg (snd _ _ ≫ ·) (partEdge_toOperation _).symm),
      hLa, h₀, h₁⟩
  obtain ⟨T', hT', hTT', sq⟩ := IsConstantSectionAlong.exists_transportOver hω ha he heω (T := T)
    (hc c L _ hLω hLa)
  have hs : ∀ ρ, operationPrestackMap heω hea hM hW ρ ≫ operationPrestackMap hω ha hW hM ρ = 𝟙 _ :=
    fun ρ => ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (operationPointsMap_section hω he heω ρ))
  have w : operationPrestackMap heω hea hM hW _ ≫ targetMap hM T' =
      targetMap hW T ≫ operationPrestackMap heω hea hM hW _ :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hTT'.target.symm)
  have hl := leftFibrations_operationPrestackMap hω ha hW hM hg
  exact isUniversalValue_comp_map_of_lift heω hea hM hW hG hGω hGa (toFinPtd_endPart c) hTT'
    (isUniversallyLeftAdjointable_of_isPullback (φ' := targetMap hM T') (φ := targetMap hW T)
      (u := operationPrestackMap hω ha hW hM _) (hl _) sq hadj) z.2.2 w
    (isPointwiseEquivalence_lift_of_section (p' := targetMap hM T') (p := targetMap hW T)
      (b := operationPrestackMap hω ha hW hM _) (hl _) sq (hs _) (hs _) w) (hz c)

end SatakeTheory

end
