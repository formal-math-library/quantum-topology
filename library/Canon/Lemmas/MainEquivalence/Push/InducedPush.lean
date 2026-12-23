import Canon.Lemmas.MainEquivalence.Push.TypeMaps

/-!
# Pushes of induced bundles

Let `s : B' → B` respect contractions, and let the cocharacter be central in `B'`. The push of a
bundle induced from `B'` along a section of a line depends on the line only, not on the section. So
the functions on the bundles for `B` that are inverse images along pushes have the same values at
all sections of the line, at the bundles that come from `B'`.

## Main results

* `MainEquivalence.PushMap.exists_of_central`: pushes of induced bundles.
* `MainEquivalence.TypePush.IsPullbackFunction.apply_eq_of_iso`: functions at induced bundles.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard

namespace MainEquivalence

variable {k : Type u} [CommRing k] {B B' : Over (Spec (CommRingCat.of k))} [GrpObj B]
  [GrpObj B'] {s : B' ⟶ B} [IsAffineHom B.hom] [Flat B.hom] [LocallyOfFinitePresentation B.hom]
  {c : Contraction B} {c₀ : Contraction B'}

section Torsors

variable {Y Y₀ : Over (Spec (CommRingCat.of k))} {L : SchemeTorsor (lineUnits k) Y}
  {x x' : SectionOfLine L} {E : SchemeTorsor B Y} {q : Y ⟶ Y₀} {W : SchemeTorsor B' Y}
  {m : W.tot ⟶ E.tot} (hm : m ≫ E.proj = W.proj ≫ 𝟙 Y)
  (hact : W.act ≫ m = lift (fst _ _ ≫ m) (snd _ _ ≫ s) ≫ E.act)

include hact

/-- Maps from the pairs for a torsor that are equivariant along the push are determined on the pairs
for a torsor that maps equivariantly. -/
theorem pushCocycle_hom_ext {T : Over (Spec (CommRingCat.of k))} [GrpObj T] {π : B ⟶ T} [IsMonHom π]
    [IsAffineHom T.hom] [Flat T.hom] [LocallyOfFinitePresentation T.hom] {F : SchemeTorsor T Y₀}
    (a b : (E.prod L).CocycleMap (pushCocycle c x E ≫ π) q F)
    (h : MainEquivalence.pairs hm (.idMap L rfl) ≫ a.hom =
      MainEquivalence.pairs hm (.idMap L rfl) ≫ b.hom) : a.hom = b.hom := by
  obtain ⟨R, ⟨τ⟩⟩ := SchemeTorsor.exists_cocycleMap (isCocycle_pushCocycle c x E)
  obtain ⟨y, hy, -⟩ := (τ.induced π).existsUnique_mapOver a
  obtain ⟨z, hz, -⟩ := (τ.induced π).existsUnique_mapOver b
  rw [← hy, ← hz]
  refine congrArg (_ ≫ ·) (((τ.induced π).precomp _ (pairs_proj hm _) (act_pairs hm (.idMap L rfl)
    hact) (Category.id_comp _)).hom_ext rfl ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hy).trans (h.trans
    ((congrArg (_ ≫ ·) hz).symm.trans (Category.assoc _ _ _).symm)))

/-- **The push of an induced bundle** does not depend on the section of the line if the cocharacter
is central in the smaller group. -/
theorem PushMap.exists_of_central [IsMonHom s] (hcs : c₀.IsCompatible c s)
    (hc₀ : c₀.act = snd _ _) {F : SchemeTorsor B Y₀} (h : PushMap c x E q F) :
    ∃ h' : PushMap c x' E q F, MainEquivalence.pairs hm (.idMap L rfl) ≫ h'.hom =
      MainEquivalence.pairs hm (.idMap L rfl) ≫ h.hom := by
  obtain ⟨T, ⟨τ⟩⟩ := SchemeTorsor.exists_cocycleMap (isCocycle_pushCocycle c x' E)
  have hκ (y : SectionOfLine L) := pushCocycle_comp hm (.idMap L rfl) hcs (s := y) (s' := y)
    (Category.id_comp _)
  let r {y : SectionOfLine L} {Z : Over (Spec (CommRingCat.of k))} {R : SchemeTorsor B Z}
      {f : Y ⟶ Z} (g : PushMap c y E f R) := g.precomp _ (pairs_proj hm _)
        (act_pairs hm (.idMap L rfl) hact) (Category.id_comp _)
  obtain ⟨n, hn, -⟩ := (r τ).existsUnique_mapOver { r h with
    act_hom := (r h).act_hom.trans (congrArg (fun κ => lift (fst _ _ ≫ (r h).hom) κ ≫ F.act)
      ((hκ x).symm.trans ((congrArg (· ≫ s) ((pushCocycle_eq_centralMul hc₀ x W).trans
        (pushCocycle_eq_centralMul hc₀ x' W).symm)).trans (hκ x')))) }
  exact ⟨{ τ.comp n with
    hom_proj := (τ.comp n).hom_proj.trans (congrArg (_ ≫ ·) (Category.id_comp q)) },
    (Category.assoc _ _ _).symm.trans hn⟩

end Torsors

variable {X T : Over (Spec (CommRingCat.of k))} [GrpObj T] {π : B ⟶ T} [IsMonHom π]
  [IsAffineHom T.hom] [Flat T.hom] [LocallyOfFinitePresentation T.hom] {V V₀ : BunPoint X T}
  {c' : Contraction T}

/-- **The functions of bundles from the centraliser** `B'` of the cocharacter do not depend on the
section of the line. -/
theorem TypePush.IsPullbackFunction.apply_eq_of_iso [IsMonHom s] (hcs : c₀.IsCompatible c s)
    (hc : c.IsCompatible c' π) (hc₀ : c₀.act = snd _ _) {t : TypePush c' V V₀}
    {x : SectionOfLine t.line}
    {m : PushMap c' x V.torsor (X ◁ (algSpec (.of k)).map t.base.op) V₀.torsor}
    (hm : m.hom = t.map.hom) {ψ₀ : ∀ E : BundlesOfType X π V₀, E.right.algebra}
    {ψ ψ' : ∀ E : BundlesOfType X π V, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
    (hψ' : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ' E) = ψ' E')
    (h : t.IsPullbackFunction c ψ ψ₀)
    (h' : (TypePush.mk t.line x t.base m).IsPullbackFunction c ψ' ψ₀)
    {E : BundlesOfType X π V} {W : BunPoint X B'} (e : E.right ≅ (inducedFunctor X s).obj W) :
    ψ E = ψ' E := by
  let E' : BundlesOfType X π V := StructuredArrow.mk (E.hom ≫ (inducedFunctor X π).map e.hom)
  let j : E' ⟶ E := StructuredArrow.homMk e.inv <| (Category.assoc _ _ _).trans <|
    (congrArg (E.hom ≫ ·) ((inducedFunctor X π).map_comp _ _).symm).trans <| by
      rw [e.hom_inv_id, (inducedFunctor X π).map_id, Category.comp_id]
  refine (hψ j).symm.trans (Eq.trans (congrArg _ ?_) (hψ' j))
  obtain ⟨E₀, ⟨p⟩⟩ := TypePush.exists_push hc t E'
  have hs : toInducedAlong s W.torsor ≫ (inducedAlong s W.torsor).proj = W.torsor.proj ≫ 𝟙 _ :=
    (toInducedAlong_proj s W.torsor).trans (Category.comp_id _).symm
  obtain ⟨r, hr⟩ := PushMap.exists_of_central
    (x' := x.pullback (X ◁ (algSpec (.of k)).map E'.hom.map.op)) hs
    (act_toInducedAlong s W.torsor) hcs hc₀ p.map
  let t' : TypePush c' V V₀ := ⟨t.line, x, t.base, m⟩
  let a := (r.induced π).comp E₀.hom.torsor
  have ha := (whiskerLeft_algSpec_comp X E₀.hom.map p.base).trans
    (congrArg (fun f => X ◁ (algSpec (.of k)).map (Quiver.Hom.op f)) p.map_comp_base)
  have key : r.hom ≫ E₀.toType = t'.pairMap E' ≫ t'.map.hom := by
    refine (Category.assoc _ _ _).symm.trans (pushCocycle_hom_ext hs
      (act_toInducedAlong s W.torsor) { a with
        hom_proj := a.hom_proj.trans (congrArg (_ ≫ ·) ha) } (t'.pairs E' hc) ?_)
    exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ E₀.toType) hr).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (p.hom_toType.trans (congrArg (_ ≫ ·) hm.symm))))))
  let p' : t'.Push c E' E₀ := ⟨p.base, p.map_comp_base, r, key⟩
  exact (h _ _ p).trans (h' _ _ p').symm

end MainEquivalence

end
