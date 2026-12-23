import Canon.Lemmas.MainEquivalence.Push.CompositeClasses
import Canon.Lemmas.MainEquivalence.Push.UniversalPush

/-!
# Classes of bundles whose pushes have one push

Let the bundle `Y` be the push of a bundle `Z` along a section of a line, for one contraction, and
let `E` be the push of `Y` and of `Z₀` along the same section, for another one. At the zeros of the
section, the classes of `Z` and of `Z₀` relative to `E` are those of arcs times powers of
cocharacters. The class of `Y` is seen on the arc of `Z`. So these arcs tell whether `Y` and `Z₀`
are isomorphic as bundles with the push `E`.

## Main result

* `MainEquivalence.TypePush.Push.exists_hasClass_pair`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral HopfAlgebra
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.MainEquivalence SatakeTheory.OpenWindow

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X M : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [GrpObj M] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {π : hopfGroup k H ⟶ M} [IsMonHom π]
  {c₁ c c₀ : Contraction (hopfGroup k H)} {c₁' c' c₀' : Contraction M} {V V₀ V₁ : BunPoint X M}
  {t : TypePush c' V V₀} {t₀ : TypePush c₀' V₀ V₁} {h' : c₁'.IsComposite c' c₀'}
  {l : MapOver (X ◁ (algSpec (.of k)).map t.base.op) t.line t₀.line}
  {hl : l.hom ≫ t₀.sec.toFun = t.sec.toFun}

/-- **The classes of two bundles** with the push `E` of a push, and the maps from the push of the
first one to the second one. -/
theorem TypePush.Push.exists_hasClass_pair [IsIso t.base] [IsIso t₀.base]
    (hc₀' : c₀'.act = snd _ _) (hc₀ : c₀.IsCompatible c₀' π)
    {Z : BundlesOfType X π V} {Y Z₀ : BundlesOfType X π V₀}
    {E : BundlesOfType X π V₁} (p : t.Push c Z Y) (q : t₀.Push c₀ Y E) (h : c₁.IsComposite c c₀)
    {p₁ : (t.trans h' t₀ l hl).Push c₁ Z E} (hp : p.trans h q = p₁) (p₀ : t₀.Push c₀ Z₀ E)
    {I : Type u} [Fintype I]
    (F : I → FramedPoint E.right) (hF : AreApart fun i => (F i).point) {n : I → ℕ}
    (hz₁ : (t.sec.pullback (X ◁ (algSpec (.of k)).map
      (inv (t₀.base ≫ t.base) ≫ E.hom.map).op)).HasZeros fun i : Σ i, Fin (n i) => (F i.1).point)
    (hs₁ : ∀ i, (F i).HasOrder (AlgHom.id k _)
      (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv (t₀.base ≫ t.base) ≫ E.hom.map).op)) (n i))
    (hz : (t₀.sec.pullback (X ◁ (algSpec (.of k)).map (inv t₀.base ≫ E.hom.map).op)).HasZeros
      fun i : Σ i, Fin (n i) => (F i.1).point)
    (hs : ∀ i, (F i).HasOrder (AlgHom.id k _)
      (t₀.sec.pullback (X ◁ (algSpec (.of k)).map (inv t₀.base ≫ E.hom.map).op)) (n i))
    {ν₁ ν₀ : H →ₐc[k] AddMonoidAlgebra k ℤ}
    (hν₁ : c₁.cocharacter = groupMap ν₁) (hν₀ : c₀.cocharacter = groupMap ν₀)
    (σ : ∀ i, PointSection Z.right (movedPoint (F i).point p₁.base.hom))
    (σ₀ : ∀ i, PointSection Z₀.right (movedPoint (F i).point p₀.base.hom)) :
    ∃ (a : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) p₁.base.hom))
        (E.right.torsor.pullback (offToBase _ p₁.base.hom)) Z.right.torsor)
      (a₀ : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) p₀.base.hom))
        (E.right.torsor.pullback (offToBase _ p₀.base.hom)) Z₀.right.torsor)
      (g : I → ArcGroup k H Z.right.algebra) (g₀ : I → ArcGroup k H Z₀.right.algebra),
      p₁.map.IsOffMap _ a ∧ p₀.map.IsOffMap _ a₀ ∧
      (∀ i, (F i).HasClass (⟨_, _, a⟩ : Modification _ _ E.right.torsor) (loopTorsorClass k H _
        (ArcGroup.toLoopGroup k H _ (g i) *
          constantLoop k H _ (AffineGrassmannian.tPow k H ν₁ ^ n i)))) ∧
      (∀ i, (F i).HasClass (⟨_, _, a₀⟩ : Modification _ _ E.right.torsor) (loopTorsorClass k H _
        (ArcGroup.toLoopGroup k H _ (g₀ i) *
          constantLoop k H _ (AffineGrassmannian.tPow k H ν₀ ^ n i)))) ∧
      ∀ ρ : Z.right.algebra ⟶ Z₀.right.algebra, p₁.base ≫ ρ = p₀.base →
        (∀ i, (torsorGrassmannian (hopfGroup k H)).map ρ (loopTorsorClass k H _
          (ArcGroup.toLoopGroup k H _ (g i) *
            constantLoop k H _ (AffineGrassmannian.tPow k H ν₀ ^ n i))) = loopTorsorClass k H _
          (ArcGroup.toLoopGroup k H _ (g₀ i) *
            constantLoop k H _ (AffineGrassmannian.tPow k H ν₀ ^ n i))) →
        ∃ m : Y ⟶ Z₀, m.right.map = p.base ≫ ρ ∧ q.baseChange m = p₀ := by
  have : IsIso (t.trans h' t₀ l hl).base := inferInstanceAs (IsIso (t₀.base ≫ t.base))
  obtain ⟨a, ha, -⟩ := existsUnique_isOffMap_push (t := t.trans h' t₀ l hl) hz₁ p₁
  obtain ⟨b, hb, -⟩ := existsUnique_isOffMap_push hz q
  obtain ⟨a₀, ha₀, -⟩ := existsUnique_isOffMap_push hz p₀
  choose g hg hg' using fun i => p.exists_hasClass_trans q h hp F hF
    (fun i => (hs₁ i).push (t := t.trans h' t₀ l hl) p₁.map_comp_base) ha hb hν₁ hν₀ i (σ i)
  choose g₀ hg₀ using fun i => exists_hasClass_of_isOffMap F hF hν₀
    (M := (⟨_, _, a₀⟩ : Modification _ _ E.right.torsor))
    (fun i => (hs i).push p₀.map_comp_base) (@ha₀) i (σ₀ i)
  refine ⟨a, a₀, g, g₀, @ha, @ha₀, hg, hg₀, fun ρ hρ hc => ?_⟩
  choose x hx using fun i => (existsUnique_hasClass F hF
    (⟨_, _, b⟩ : Modification _ _ E.right.torsor) i).exists
  have key := (isPush_iff_class_eq hF hx hg₀ (p.base ≫ ρ)).2 ⟨?_, fun i => ?_⟩
  · obtain ⟨m, hm, hm'⟩ := exists_hom_of_isPush hz hb ha₀ hc₀' hc₀ key
    exact ⟨m, CommAlgCat.hom_ext hm, hm'⟩
  · exact congrArg (fun f => f.hom) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ρ) (congrArg TypePush.Push.base hp)).trans hρ))
  · exact (Functor.map_comp_apply (torsorGrassmannian (hopfGroup k H)) p.base ρ (x i)).trans
      ((congrArg _ (hg' i (x i) (hx i))).trans (hc i))

end MainEquivalence

end
