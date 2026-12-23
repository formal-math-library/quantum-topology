import Canon.Lemmas.MainEquivalence.Push.InducedPush
import Canon.Lemmas.MainEquivalence.Push.InducedTypes

/-!
# Functions of pushes and subgroups

Let a homomorphism `B' → B` respect contractions, for instance the inclusion of a Borel subgroup of
a Levi subgroup. The push of an induced bundle along a section of a line is induced from the push.
So if a function on the bundles for `B'` is that of the induced bundles for `B`, this stays true for
the inverse images along pushes.

## Main results

* `MainEquivalence.PushMap.exists_of_induced`: pushes of induced torsors.
* `MainEquivalence.TypePush.Push.exists_of_induced`: pushes of induced bundles of a given type.
* `MainEquivalence.TypePush.IsPullbackFunction.apply_tower`: functions at induced bundles.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {k : Type u} [CommRing k] {B B' : Over (Spec (CommRingCat.of k))} [GrpObj B]
  [GrpObj B'] {s : B' ⟶ B} [IsMonHom s] [IsAffineHom B.hom] [Flat B.hom]
  [LocallyOfFinitePresentation B.hom] {c : Contraction B} {c₀ : Contraction B'}

omit [IsAffineHom B.hom] [Flat B.hom] [LocallyOfFinitePresentation B.hom] in
/-- Maps of pairs, and maps to a torsor from a torsor and from an induced one. -/
theorem pairs_comp_comp_eq {Y Y' Z S S' S₀ T : Over (Spec (CommRingCat.of k))} [GrpObj T]
    {E : SchemeTorsor B' Y'} {F : SchemeTorsor B Y} {f : Y' ⟶ Y} {e : E.tot ⟶ F.tot}
    (he : e ≫ F.proj = E.proj ≫ f) {L : SchemeTorsor (lineUnits k) Y}
    {L' : SchemeTorsor (lineUnits k) Y'} (l : MapOver f L' L) {V : SchemeTorsor T Z}
    {K : SchemeTorsor (lineUnits k) Z} {z : (F.prod L).tot ⟶ (V.prod K).tot}
    {z' : (E.prod L').tot ⟶ (V.prod K).tot} {e₁ : F.tot ⟶ V.tot} {e₂ : E.tot ⟶ V.tot}
    {l₁ : L.tot ⟶ K.tot} {l₂ : L'.tot ⟶ K.tot} (hz₁ : z ≫ V.prodFst K = F.prodFst L ≫ e₁)
    (hz₂ : z ≫ V.prodSnd K = F.prodSnd L ≫ l₁) (hz₁' : z' ≫ V.prodFst K = E.prodFst L' ≫ e₂)
    (hz₂' : z' ≫ V.prodSnd K = E.prodSnd L' ≫ l₂) (h₁ : e ≫ e₁ = e₂) (h₂ : l.hom ≫ l₁ = l₂)
    {r : (F.prod L).tot ⟶ S} {h : (E.prod L').tot ⟶ S'} {i : S' ⟶ S}
    (hr : pairs he l ≫ r = h ≫ i) {e₀ : S ⟶ S₀} {e₀' : S' ⟶ S₀} (hi : i ≫ e₀ = e₀')
    {w : (V.prod K).tot ⟶ S₀} (hh : h ≫ e₀' = z' ≫ w) :
    pairs he l ≫ r ≫ e₀ = pairs he l ≫ z ≫ w := by
  rw [← Category.assoc, hr, Category.assoc, hi, hh,
    ← pairs_comp_eq he l hz₁ hz₂ hz₁' hz₂' h₁ h₂, Category.assoc]

/-- **The push of an induced torsor** is induced from the push of the torsor. -/
theorem PushMap.exists_of_induced (hcs : c₀.IsCompatible c s)
    {Y Y₀ : Over (Spec (CommRingCat.of k))} {L : SchemeTorsor (lineUnits k) Y}
    {x : SectionOfLine L} {W : SchemeTorsor B' Y} {q : Y ⟶ Y₀} {F : SchemeTorsor B' Y₀}
    (h : PushMap c₀ x W q F)
    (hs : toInducedAlong s W ≫ (inducedAlong s W).proj = W.proj ≫ 𝟙 Y) :
    ∃ h' : PushMap c x (inducedAlong s W) q (inducedAlong s F),
      MainEquivalence.pairs hs (.idMap L rfl) ≫ h'.hom = h.hom ≫ toInducedAlong s F := by
  obtain ⟨T, ⟨τ⟩⟩ := SchemeTorsor.exists_cocycleMap (isCocycle_pushCocycle c x (inducedAlong s W))
  obtain ⟨n, hn, -⟩ := (τ.precomp _ (pairs_proj hs _) (act_pairs hs (.idMap L rfl)
    (act_toInducedAlong s W)) (Category.id_comp _)).existsUnique_mapOver { h.induced s with
      act_hom := (h.induced s).act_hom.trans (congrArg (fun κ => lift (fst _ _ ≫
        (h.induced s).hom) κ ≫ (inducedAlong s F).act)
          (pushCocycle_comp hs (.idMap L rfl) hcs (Category.id_comp _))) }
  exact ⟨{ τ.comp n with
    hom_proj := (τ.comp n).hom_proj.trans (congrArg (_ ≫ ·) (Category.id_comp q)) },
    (Category.assoc _ _ _).symm.trans hn⟩

variable {X T : Over (Spec (CommRingCat.of k))} [GrpObj T] {π : B ⟶ T} {τ : B' ⟶ T} [IsMonHom π]
  [IsMonHom τ] [IsAffineHom T.hom] [Flat T.hom] [LocallyOfFinitePresentation T.hom]
  {c' : Contraction T} {V V₀ : BunPoint X T} {t : TypePush c' V V₀}

/-- **The push of an induced bundle of a given type** is induced from the push of the bundle. -/
theorem TypePush.Push.exists_of_induced (hc : c.IsCompatible c' π) (hcs : c₀.IsCompatible c s)
    {e : BundlesOfType X τ V} {e₀ : BundlesOfType X τ V₀} (p : t.Push c₀ e e₀)
    {m : V ⟶ (inducedFunctor X π).obj ((inducedFunctor X s).obj e.right)}
    (hm : m.map = e.hom.map)
    (hm' : toInducedAlong s e.right.torsor ≫ BundlesOfType.toType (.mk m) = e.toType)
    {m₀ : V₀ ⟶ (inducedFunctor X π).obj ((inducedFunctor X s).obj e₀.right)}
    (hm₀ : m₀.map = e₀.hom.map) (hm₀' : toInducedAlong s e₀.right.torsor ≫
      toInducedAlong π (inducedAlong s e₀.right.torsor) ≫ m₀.torsor.hom = e₀.toType) :
    ∃ p' : t.Push c (.mk m) (.mk m₀), p'.base = p.base := by
  obtain ⟨f, n⟩ := m
  obtain ⟨f₀, n₀⟩ := m₀
  obtain rfl : f = e.hom.map := hm
  obtain rfl : f₀ = e₀.hom.map := hm₀
  have hs : toInducedAlong s e.right.torsor ≫ (inducedAlong s e.right.torsor).proj =
      e.right.torsor.proj ≫ 𝟙 _ :=
    (toInducedAlong_proj s e.right.torsor).trans (Category.comp_id _).symm
  obtain ⟨r, hr⟩ := PushMap.exists_of_induced (c := c) hcs p.map hs
  let F : BundlesOfType X π V := StructuredArrow.mk (Y := (inducedFunctor X s).obj e.right)
    ⟨e.hom.map, n⟩
  let F₀ : BundlesOfType X π V₀ := StructuredArrow.mk (Y := (inducedFunctor X s).obj e₀.right)
    ⟨e₀.hom.map, n₀⟩
  have ha := (whiskerLeft_algSpec_comp X e₀.hom.map p.base).trans
    (congrArg (fun f => X ◁ (algSpec (.of k)).map (Quiver.Hom.op f)) p.map_comp_base)
  let a := (r.induced π).comp n₀
  have key : r.hom ≫ F₀.toType = t.pairMap F ≫ t.map.hom := by
    refine (Category.assoc _ _ _).symm.trans (pushCocycle_hom_ext hs
      (act_toInducedAlong s e.right.torsor) { a with
        hom_proj := a.hom_proj.trans (congrArg (_ ≫ ·) ha) } (t.pairs F hc) ?_)
    exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (pairs_comp_comp_eq hs (.idMap _ rfl)
      (pairMap_fst F) (pairMap_snd F) (pairMap_fst e) (pairMap_snd e) hm' (Category.id_comp _) hr
      hm₀' p.hom_toType)
  exact ⟨⟨p.base, p.map_comp_base, r, key⟩, rfl⟩

variable [IsAffineHom B'.hom] [Flat B'.hom] [LocallyOfFinitePresentation B'.hom]

/-- **Functions and subgroups**: the function of a bundle for `B'` that is the inverse image along a
push is that of the induced bundle for `B`. -/
theorem TypePush.IsPullbackFunction.apply_tower (h' : s ≫ π = τ) (hc : c.IsCompatible c' π)
    (hc₀ : c₀.IsCompatible c' τ) (hcs : c₀.IsCompatible c s)
    {ψ₀ : ∀ E : BundlesOfType X π V₀, E.right.algebra}
    {ψ₀' : ∀ E : BundlesOfType X τ V₀, E.right.algebra}
    (hψ₀ : ∀ (E : BundlesOfType X π V₀) (E' : BundlesOfType X s E.right),
      ψ₀' ((E.tower h').obj E') = E'.hom.map (ψ₀ E))
    {ψ : ∀ E : BundlesOfType X π V, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
    (h : t.IsPullbackFunction c ψ ψ₀) {ψ' : ∀ E : BundlesOfType X τ V, E.right.algebra}
    (h₀ : t.IsPullbackFunction c₀ ψ' ψ₀') (E : BundlesOfType X π V)
    (E' : BundlesOfType X s E.right) : ψ' ((E.tower h').obj E') = E'.hom.map (ψ E) := by
  let F : BundlesOfType X π V := StructuredArrow.mk (Y := (inducedFunctor X s).obj E'.right)
    (E.hom ≫ (inducedFunctor X π).map E'.hom)
  let j : E ⟶ F := StructuredArrow.homMk E'.hom rfl
  let e : BundlesOfType X τ V := (E.tower h').obj E'
  obtain ⟨e₀, ⟨p⟩⟩ := TypePush.exists_push hc₀ t e
  obtain ⟨m, hm, hm', hm''⟩ := e₀.exists_section h'
  let F₀ : BundlesOfType X π V₀ := StructuredArrow.mk (Y := (inducedFunctor X s).obj e₀.right) m
  let I : BundlesOfType X s F₀.right := StructuredArrow.mk (𝟙 _)
  have hI : ((F₀.tower h').obj I).hom = e₀.hom := by
    refine Eq.trans ?_ hm'
    exact congrArg (m ≫ ·) ((congrArg (· ≫ (inducedSteps X h').app e₀.right)
      ((inducedFunctor X π).map_id _)).trans (Category.id_comp _))
  obtain ⟨q₀, hq₀⟩ := p.exists_of_eq hI
  have h₁ : ψ' e = p.base (ψ₀ F₀) := by
    refine (h₀ e _ q₀).trans ((congrArg q₀.base (hψ₀ F₀ I)).trans ?_)
    exact congrArg (fun f => f.hom (ψ₀ F₀)) hq₀
  have htype : toInducedAlong s E'.right.torsor ≫ F.toType = e.toType :=
    (congrArg (toInducedAlong s E'.right.torsor ≫ ·) (BundlesOfType.hom_toType j).symm).trans
      ((Category.assoc _ _ _).symm.trans (BundlesOfType.toType_tower h' E E').symm)
  obtain ⟨p', hp'⟩ := p.exists_of_induced hc hcs (m := E.hom ≫ (inducedFunctor X π).map E'.hom)
    (E.map_hom_tower h' E').symm htype hm hm''
  refine h₁.trans (Eq.trans ?_ (hψ j).symm)
  exact (congrArg (fun f => f.hom (ψ₀ F₀)) hp').symm.trans (h F F₀ p').symm

end MainEquivalence

end
