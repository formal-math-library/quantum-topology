import Canon.Lemmas.MainEquivalence.Push.PushedTypes
import Canon.MainEquivalence.PushOff

/-!
# Maps of bundles that respect their pushes

A map of bundles that respects their pushes respects their types, so it is a base change of bundles
of this type with a push. Off the zeros of the section it is a map of modifications of the push.

## Main results

* `MainEquivalence.PushMap.IsOffMap.of_pairs`, `MainEquivalence.PushMap.choose_hom_comp`: base
  changes off the zeros of the section.
* `MainEquivalence.TypePush.exists_hom_of_pairs`: maps that respect the pushes.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

section Off

variable {k : Type u} [CommRing k] {P : Over (Spec (CommRingCat.of k))} [GrpObj P]
  {c : Contraction P} {Y Y' Y₀ V V' : Over (Spec (CommRingCat.of k))}
  {L : SchemeTorsor (lineUnits k) Y} {s : SectionOfLine L} {E : SchemeTorsor P Y}
  {L' : SchemeTorsor (lineUnits k) Y'} {s' : SectionOfLine L'} {E' : SchemeTorsor P Y'}
  {q : Y ⟶ Y₀} {q' : Y' ⟶ Y₀} {F : SchemeTorsor P Y₀} {m : PushMap c s E q F}
  {m' : PushMap c s' E' q' F} {f : Y' ⟶ Y} {e : MapOver f E' E} {l : MapOver f L' L}
  {v : V ⟶ Y} {v' : V' ⟶ Y'} {g : V' ⟶ V} {a : MapOver v (F.pullback (v ≫ q)) E}
  {a' : MapOver v' (F.pullback (v' ≫ q')) E'}

/-- **Base changes** of the isomorphism of the push with the bundle. -/
theorem PushMap.IsOffMap.of_pairs (ha : m.IsOffMap v a) (hs : l.hom ≫ s.toFun = s'.toFun)
    (hm : pairs e.isPullback.w l ≫ m.hom = m'.hom) (hg : g ≫ v = v' ≫ f)
    {o : MapOver g (F.pullback (v' ≫ q')) (F.pullback (v ≫ q))}
    (ho : o.hom ≫ F.pullbackFst (v ≫ q) = F.pullbackFst (v' ≫ q'))
    (ha' : a'.hom ≫ e.hom = o.hom ≫ a.hom) : m'.IsOffMap v' a' := fun {T} x u r h₁ h₂ h₃ => by
  have h₄ := ha (x ≫ pairs e.isPullback.w l) u (r ≫ o.hom)
    (by rw [Category.assoc, pairs_snd_assoc, hs, h₁])
    (by rw [Category.assoc, ho, h₂, Category.assoc, hm])
    (by rw [Category.assoc, o.isPullback.w_assoc, hg, reassoc_of% h₃, Category.assoc, pairs_proj])
  apply e.isPullback.hom_ext
  · rw [Category.assoc, ha', ← Category.assoc, h₄, Category.assoc, pairs_fst, Category.assoc]
  · rw [Category.assoc, a'.isPullback.w, h₃, Category.assoc, SchemeTorsor.prod_proj]

/-- The isomorphism of the push with the bundle has base changes. -/
theorem PushMap.IsOffMap.exists_of_pairs (ha : m.IsOffMap v a) (hs : l.hom ≫ s.toFun = s'.toFun)
    (hm : pairs e.isPullback.w l ≫ m.hom = m'.hom) (hg : g ≫ v = v' ≫ f)
    {o : MapOver g (F.pullback (v' ≫ q')) (F.pullback (v ≫ q))}
    (ho : o.hom ≫ F.pullbackFst (v ≫ q) = F.pullbackFst (v' ≫ q')) :
    ∃ a' : MapOver v' (F.pullback (v' ≫ q')) E',
      m'.IsOffMap v' a' ∧ a'.hom ≫ e.hom = o.hom ≫ a.hom :=
  have hb := MapOver.lift_hom_fst e (o.comp a) v' hg.symm
  ⟨_, ha.of_pairs hs hm hg ho hb, hb⟩

/-- The isomorphism of the push with the bundle is **natural**. -/
theorem PushMap.IsOffMap.hom_comp_eq (ha : m.IsOffMap v a) (ha' : m'.IsOffMap v' a')
    (h' : ∃! a', m'.IsOffMap v' a') (hs : l.hom ≫ s.toFun = s'.toFun)
    (hm : pairs e.isPullback.w l ≫ m.hom = m'.hom) (hg : g ≫ v = v' ≫ f)
    {o : MapOver g (F.pullback (v' ≫ q')) (F.pullback (v ≫ q))}
    (ho : o.hom ≫ F.pullbackFst (v ≫ q) = F.pullbackFst (v' ≫ q')) :
    a'.hom ≫ e.hom = o.hom ≫ a.hom := by
  obtain ⟨b, hb, hb'⟩ := ha.exists_of_pairs hs hm hg ho
  exact (congrArg (·.hom ≫ e.hom) (h'.unique hb ha')).symm.trans hb'

/-- The chosen isomorphism of the push with the bundle is natural. -/
theorem PushMap.choose_hom_comp (h : ∃! a, m.IsOffMap v a) (h' : ∃! a', m'.IsOffMap v' a')
    (hs : l.hom ≫ s.toFun = s'.toFun) (hm : pairs e.isPullback.w l ≫ m.hom = m'.hom)
    (hg : g ≫ v = v' ≫ f) {o : MapOver g (F.pullback (v' ≫ q')) (F.pullback (v ≫ q))}
    (ho : o.hom ≫ F.pullbackFst (v ≫ q) = F.pullbackFst (v' ≫ q')) :
    h'.choose.hom ≫ e.hom = o.hom ≫ h.choose.hom :=
  IsOffMap.hom_comp_eq h.choose_spec.1 h'.choose_spec.1 h' hs hm hg ho

end Off

namespace TypePush

variable {k : Type u} [CommRing k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {c : Contraction P} {c' : Contraction M} {V V₀ : BunPoint X M} {t : TypePush c' V V₀}
  {E E' : BundlesOfType X π V}

variable (t) in
/-- Base changes of the line respect the section. -/
theorem lineMap_hom_toFun (m : E ⟶ E') :
    (t.lineMap m).hom ≫ (t.sec.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op)).toFun =
      (t.sec.pullback (X ◁ (algSpec (.of k)).map E'.hom.map.op)).toFun :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ t.sec.toFun) (lineMap_hom_fst m))

variable (hc' : c'.act = snd _ _) (hc : c.IsCompatible c' π) {E₀ : BundlesOfType X π V₀}
  {p : t.Push c E E₀} {p' : t.Push c E' E₀} {f : E.right.algebra ⟶ E'.right.algebra}
  {m : MapOver (X ◁ (algSpec (.of k)).map f.op) E'.right.torsor E.right.torsor}

include hc hc'

/-- A map of bundles that respects the pushes respects the types. -/
theorem exists_hom_of_pairs_comp (hf : E.hom.map ≫ f = E'.hom.map) (hb : p.base ≫ f = p'.base)
    {l : MapOver (X ◁ (algSpec (.of k)).map f.op)
      (t.line.pullback (X ◁ (algSpec (.of k)).map E'.hom.map.op))
      (t.line.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op))}
    (hl : l.hom ≫ t.line.pullbackFst _ = t.line.pullbackFst _)
    (hm : MainEquivalence.pairs m.isPullback.w l ≫ p.map.hom = p'.map.hom) :
    ∃ n : E ⟶ E', n.right = ⟨f, m⟩ ∧ p.baseChange n = p' := by
  have w := (whiskerLeft_algSpec_comp X E.hom.map f).trans
    (congrArg (fun g => X ◁ (algSpec (.of k)).map (Quiver.Hom.op g)) hf)
  let τ : MapOver (X ◁ (algSpec (.of k)).map E'.hom.map.op) (inducedAlong π E'.right.torsor)
      V.torsor := (inducedMapOver π m).compOver E.hom.torsor w
  let E'' : BundlesOfType X π V := StructuredArrow.mk (Y := E'.right) ⟨E'.hom.map, τ⟩
  have hE : m.hom ≫ E.toType = E''.toType :=
    SchemeTorsor.comp_toInducedAlong_comp m E.hom.torsor w
  have h₁ : p'.map.hom ≫ E₀.toType = t.pairMap E'' ≫ t.map.hom :=
    comp_eq_of_pairs_comp m.isPullback.w l p.hom_toType hm (pairMap_fst E) (pairMap_snd E)
      (pairMap_fst E'') (pairMap_snd E'') hE hl
  have hτ : τ = E'.hom.torsor :=
    (t.existsUnique_type hc' hc E₀ (E := E'.right.torsor) p'.map_comp_base p'.map).unique
      h₁ p'.hom_toType
  have hτ' : (inducedMapOver π m).hom ≫ E.hom.torsor.hom = E'.hom.torsor.hom :=
    congrArg MapOver.hom hτ
  let n₀ : E.right ⟶ E'.right := ⟨f, m⟩
  have hn₀ : E.hom ≫ (LanglandsTheory.BunPicard.inducedFunctor X π).map n₀ = E'.hom :=
    BunPoint.Hom.ext hf hτ'
  let n : E ⟶ E' := StructuredArrow.homMk n₀ hn₀
  have hn : t.lineMap n = l := MapOver.ext <| (t.line.isPullback_pullbackFst _).hom_ext
    ((lineMap_hom_fst n).trans hl.symm) ((t.lineMap n).isPullback.w.trans l.isPullback.w.symm)
  have e : MainEquivalence.pairs m.isPullback.w (t.lineMap n) ≫ p.map.hom = p'.map.hom := by
    rw [hn, hm]
  exact ⟨n, rfl, Push.ext hb e⟩

/-- **Maps of bundles that respect the pushes** respect the types. -/
theorem exists_hom_of_pairs (hf : E.hom.map ≫ f = E'.hom.map) (hb : p.base ≫ f = p'.base)
    (hm : ∀ l : MapOver (X ◁ (algSpec (.of k)).map f.op)
      (t.line.pullback (X ◁ (algSpec (.of k)).map E'.hom.map.op))
      (t.line.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op)),
      l.hom ≫ (t.sec.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op)).toFun =
        (t.sec.pullback (X ◁ (algSpec (.of k)).map E'.hom.map.op)).toFun →
      MainEquivalence.pairs m.isPullback.w l ≫ p.map.hom = p'.map.hom) :
    ∃ n : E ⟶ E', n.right = ⟨f, m⟩ ∧ p.baseChange n = p' := by
  obtain ⟨l, hl⟩ := SchemeTorsor.exists_pullback_mapOver t.line
    ((whiskerLeft_algSpec_comp X E.hom.map f).trans
      (congrArg (fun g => X ◁ (algSpec (.of k)).map (Quiver.Hom.op g)) hf))
  exact exists_hom_of_pairs_comp hc' hc hf hb hl (hm l ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ t.sec.toFun) hl)))

end TypePush

end MainEquivalence

end
