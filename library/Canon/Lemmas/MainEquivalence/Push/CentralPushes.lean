import Canon.Lemmas.MainEquivalence.Push.PairAtlas
import Canon.Lemmas.MainEquivalence.Push.PushedMaps

/-!
# Pushes by central cocharacters

A bundle `V₀` for `M` is the push of `V` along a section of a line, for a cocharacter that is
central in `P` and in its quotient `M`. Then each bundle for `P` of type `V₀` is the push of one of
type `V` over the same algebra, and this one is universal. It is a free atlas if the given one is.

## Main results

* `MainEquivalence.TypePush.exists_push_of_central`: bundles with a given push.
* `MainEquivalence.TypePush.Push.existsUnique_hom_of_central`: they are universal.
* `MainEquivalence.TypePush.Push.isFreeAtlas_of_central`: free atlases.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence.TypePush

variable {k : Type u} [CommRing k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom P.hom] [Flat P.hom] [LocallyOfFinitePresentation P.hom]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {c : Contraction P}
  {c' : Contraction M} {V V₀ : BunPoint X M} {t : TypePush c' V V₀} [IsIso t.base]
  (hc₀ : c.act = snd _ _) (hc' : c'.act = snd _ _) (hc : c.IsCompatible c' π)

include hc₀ hc hc'

variable (t) in
/-- **Bundles with a given push** by a central cocharacter exist over the same algebra. -/
theorem exists_push_of_central (b : BundlesOfType X π V₀) :
    ∃ (E : BundlesOfType X π V) (p : t.Push c E b), IsIso p.base := by
  let f : V.algebra ⟶ b.right.algebra := inv t.base ≫ b.hom.map
  obtain ⟨T, h, hh⟩ := exists_typePush hc₀ (V₀ := b.right) (𝟙 b.right.algebra)
    (t.line.pullback (X ◁ (algSpec (.of k)).map f.op))
  obtain ⟨m, -⟩ := hh (t.sec.pullback (X ◁ (algSpec (.of k)).map f.op))
  have hf : b.hom.map ≫ 𝟙 b.right.algebra = t.base ≫ f :=
    (Category.comp_id _).trans (IsIso.hom_inv_id_assoc t.base _).symm
  obtain ⟨τ, hτ, -⟩ := t.existsUnique_type hc' hc b hf m
  exact ⟨.mk (Y := (⟨b.right.algebra, T⟩ : BunPoint X P))
    (⟨f, τ⟩ : V ⟶ (inducedFunctor X π).obj ⟨b.right.algebra, T⟩), ⟨𝟙 _, hf, m, hτ⟩,
    inferInstanceAs (IsIso (𝟙 b.right.algebra))⟩

omit [IsAffineHom P.hom] [Flat P.hom] [LocallyOfFinitePresentation P.hom] in
/-- **A bundle over the algebra of its push** by a central cocharacter is universal among those with
this push. -/
theorem Push.existsUnique_hom_of_central {E E' : BundlesOfType X π V} {b : BundlesOfType X π V₀}
    (p : t.Push c E b) [IsIso p.base] (p' : t.Push c E' b) :
    ∃! n : E ⟶ E', p.baseChange n = p' := by
  have := c.isMonHom
  let f : E.right.algebra ⟶ E'.right.algebra := inv p.base ≫ p'.base
  have hb : p.base ≫ f = p'.base := IsIso.hom_inv_id_assoc p.base _
  have hf : E.hom.map ≫ f = E'.hom.map := (cancel_epi t.base).1 ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ f) p.map_comp_base.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (b.hom.map ≫ ·) hb).trans p'.map_comp_base))))
  have w := (whiskerLeft_algSpec_comp X E.hom.map f).trans
    (congrArg (fun g => X ◁ (algSpec (.of k)).map (Quiver.Hom.op g)) hf)
  have hw := (whiskerLeft_algSpec_comp X p.base f).trans
    (congrArg (fun g => X ◁ (algSpec (.of k)).map (Quiver.Hom.op g)) hb)
  obtain ⟨l, hl⟩ := SchemeTorsor.exists_pullback_mapOver t.line w
  obtain ⟨m, hm⟩ := exists_mapOver_of_pushMap hc₀ p.map p'.map hw l
  obtain ⟨n, hn, e⟩ := exists_hom_of_pairs_comp hc' hc hf hb hl hm
  refine ⟨n, e, fun n' h ↦ StructuredArrow.hom_ext _ _ (Eq.trans ?_ hn.symm)⟩
  have hn' : n'.right.map = f := by
    rw [← cancel_epi p.base]
    exact (congrArg Push.base h).trans hb.symm
  exact BunPoint.Hom.ext hn' (p.map.hom_ext_of_pairs hc₀
    (congrArg (fun g => X ◁ (algSpec (.of k)).map (Quiver.Hom.op g)) hn') (lineMap_hom_fst n') hl
    ((congrArg (fun p => p.map.hom) h).trans hm.symm))

/-- **Free atlases** come from their pushes by central cocharacters. -/
theorem Push.isFreeAtlas_of_central {E : BundlesOfType X π V} {b : BundlesOfType X π V₀}
    (p : t.Push c E b) [IsIso p.base] (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π V₀) b) :
    IsFreeAtlas (BundlesOfType.toAlgebra X π V) E := by
  refine isFreeAtlas_iff.2 fun a ↦ ?_
  obtain ⟨F, m, q, n, x, hx, hF⟩ := exists_initial_push hc hb a
  obtain ⟨j, hj, -⟩ := p.existsUnique_hom_of_central hc₀ hc' hc q
  refine ⟨F, m, j, n, x, hx, fun {d} f g ↦ ?_⟩
  obtain ⟨h, ⟨h₁, h₂⟩, hu⟩ := hF f (p.baseChange g)
  refine ⟨h, ⟨h₁, (p.existsUnique_hom_of_central hc₀ hc' hc (p.baseChange g)).unique ?_ rfl⟩,
    fun h' hh ↦ hu h' ⟨hh.1, ?_⟩⟩
  · exact (p.baseChange_comp j h).trans ((congrArg (·.baseChange h) hj).trans h₂)
  · rw [← hh.2, p.baseChange_comp]
    exact congrArg (·.baseChange h') hj.symm

end MainEquivalence.TypePush
