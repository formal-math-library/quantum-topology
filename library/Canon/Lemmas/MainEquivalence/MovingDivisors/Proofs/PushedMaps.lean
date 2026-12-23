import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.DegreeBaseChange
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PushedImages
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.RegularSections
import Canon.Lemmas.MainEquivalence.Push.RestrictedMaps

/-!
# Maps of bundles with a push are maps of modifications

Let `s` be a section of a line over a family `S` with finitely many zeros, and `P` a closed subgroup
of `G`. A bundle for `P` whose push along `s` is a given bundle is a modification of the bundle for
`G` that the push induces. The maps between such modifications are the maps of the bundles for `P`
that respect the pushes: where `s` has no zeros this is clear, and this part is dense.

## Main result

* `MainEquivalence.TypePush.SectionMap.bijective_map_pushedPairs`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsSpectral DerivedGeometry
open LanglandsTheory.BunPicard
open DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {k : Type u} [Field k] {X P M G : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  [GrpObj G] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {c : Contraction P} {c' : Contraction M} {V V₀ : BunPoint X M}
  {t : TypePush c' V V₀} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  (r : t.SectionMap s) {E₀ : BundlesOfType X π V₀} (j : P ⟶ G) [IsMonHom j] [IsAffineHom G.hom]
  [Flat G.hom] [LocallyOfFinitePresentation G.hom]

namespace TypePush.SectionMap

variable {E E' : BundlesOfType X π V} {p : t.Push c E E₀} {p' : t.Push c E' E₀}
  {g : E₀.right.algebra ⟶ S}

/-- Frames at which the section is invertible lie over the part where it has no zeros. -/
theorem exists_partMap_eq {T : Over (Spec (CommRingCat.of k))}
    {l : T ⟶ (t.line.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op)).tot} {u : T ⟶ lineUnits k}
    (hl : l ≫ (t.sec.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op)).toFun =
      u ≫ lineUnitsInclusion k) : ∃ a, a ≫ s.partMap (r.base ≫ E.hom.map) = l ≫
        (t.line.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op)).proj :=
  SectionOfLine.exists_partMap_eq
    ((MapOver.ofPullback t.line _).compOver r.line (whiskerLeft_algSpec_comp X _ _))
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) r.comp_toFun)) hl

/-- Maps of bundles that respect the pushes where the section has no zeros. -/
theorem exists_hom_of_toPushed_comp [IsIso r.base] [IsAffineHom P.hom]
    (hc' : c'.act = snd _ _) (hc : c.IsCompatible c' π)
    (hs : HasRegularEquations ((lineZero k).comap
      (t.sec.pullback (X ◁ (algSpec (.of k)).map E'.hom.map.op)).toFun.left))
    {f : E.right.algebra ⟶ E'.right.algebra}
    {e : MapOver (X ◁ (algSpec (.of k)).map f.op) E'.right.torsor E.right.torsor}
    (hf : (r.base ≫ E.hom.map) ≫ f = r.base ≫ E'.hom.map) (hb : p.base ≫ f = p'.base)
    (h : (e.restrict (familyPullbackMap s.partToBase f hf)
      (familyPullbackMap_toCurve s.partToCurve f hf)).hom ≫ (p.toPushed r).hom =
        (p'.toPushed r).hom) :
    ∃ n : E ⟶ E', n.right = ⟨f, e⟩ ∧ p.baseChange n = p' := by
  have hf' : E.hom.map ≫ f = E'.hom.map :=
    (cancel_epi r.base).1 ((Category.assoc _ _ _).symm.trans hf)
  have hq : X ◁ (algSpec (.of k)).map f.op ≫ X ◁ (algSpec (.of k)).map p.base.op =
      X ◁ (algSpec (.of k)).map p'.base.op := by
    rw [← hb]
    exact whiskerLeft_algSpec_comp X _ _
  refine exists_hom_of_pairs (p := p) (p' := p') hc' hc hf' hb (m := e) fun l hl => ?_
  refine PushMap.IsOffMap.pairs_comp_hom (p.isOffMap_offMap r) (p'.isOffMap_offMap r) hl
    (familyPullbackMap_toCurve s.partToCurve f hf) hq ?_ ?_ hs ?_
  · exact SectionOfLine.exists_units_partMap
      ((MapOver.ofPullback t.line _).compOver r.line (whiskerLeft_algSpec_comp X _ _))
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) r.comp_toFun))
  · exact h
  · exact fun l u hl => exists_partMap_eq r hl

/-- Maps of induced bundles that respect the pushes where the section has no zeros. -/
theorem exists_hom_of_inducedRestriction_comp [IsIso r.base] [IsAffineHom P.hom]
    [IsClosedImmersion j.left] (hc' : c'.act = snd _ _) (hc : c.IsCompatible c' π)
    (hs : HasRegularEquations ((lineZero k).comap
      (t.sec.pullback (X ◁ (algSpec (.of k)).map E'.hom.map.op)).toFun.left))
    {f : E.right.algebra ⟶ E'.right.algebra}
    {τ : MapOver (X ◁ (algSpec (.of k)).map f.op) (inducedAlong j E'.right.torsor)
      (inducedAlong j E.right.torsor)}
    (hf : (r.base ≫ E.hom.map) ≫ f = r.base ≫ E'.hom.map) (hb : p.base ≫ f = p'.base)
    (h : (τ.restrict (familyPullbackMap s.partToBase f hf)
        (familyPullbackMap_toCurve s.partToCurve f hf)).hom ≫
          (inducedRestriction j (p.toPushed r)).hom = (inducedRestriction j (p'.toPushed r)).hom) :
    ∃ n : E ⟶ E', (inducedFunctor X j).map n.right = ⟨f, τ⟩ ∧ p.baseChange n = p' := by
  have hq : X ◁ (algSpec (.of k)).map f.op ≫ X ◁ (algSpec (.of k)).map p.base.op =
      X ◁ (algSpec (.of k)).map p'.base.op := by
    rw [← hb]
    exact whiskerLeft_algSpec_comp X _ _
  have hp : familyPullbackMap s.partToBase f hf ≫ s.partMap (r.base ≫ E.hom.map) ≫
      X ◁ (algSpec (.of k)).map p.base.op = s.partMap (r.base ≫ E'.hom.map) ≫
        X ◁ (algSpec (.of k)).map p'.base.op :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (familyPullbackMap_toCurve _ _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hq)))
  obtain ⟨ε, hε, hε'⟩ := exists_inducedMapOver_restrict j τ hp h hs
    fun l u hl => exists_partMap_eq r hl
  obtain ⟨n, hn, hn'⟩ := exists_hom_of_toPushed_comp r hc' hc hs hf hb hε'
  refine ⟨n, ?_, hn'⟩
  rw [hn]
  exact BunPoint.Hom.ext rfl (congrArg MapOver.hom hε)

variable (hg : ∀ {E : BundlesOfType X π V} (p : t.Push c E E₀), g ≫ r.base ≫ E.hom.map = p.base)

/-- Maps of bundles with a push are determined by the maps of the modifications. -/
theorem injective_map_pushedPairs [IsClosedImmersion j.left] (a b : (t.pushPrestack c E₀).obj) :
    Function.Injective ((r.pushedPairs j hg).map : (a ⟶ b) → _) := fun m n h => by
  have := faithful_inducedFunctor X j
  have h' : (inducedFunctor X j).map m.1.right = (inducedFunctor X j).map n.1.right :=
    congrArg (fun n => n.fst.fst) h
  exact CategoryOfElements.ext _ _ _
    (StructuredArrow.ext _ _ ((inducedFunctor X j).map_injective h'))

/-- Maps of the modifications come from maps of bundles with a push. -/
theorem surjective_map_pushedPairs [IsIso r.base] [IsAffineHom P.hom] [IsClosedImmersion j.left]
    (hc' : c'.act = snd _ _) (hc : c.IsCompatible c' π) (a b : (t.pushPrestack c E₀).obj)
    (hs : HasRegularEquations ((lineZero k).comap
      (t.sec.pullback (X ◁ (algSpec (.of k)).map b.1.hom.map.op)).toFun.left)) :
    Function.Surjective ((r.pushedPairs j hg).map : (a ⟶ b) → _) := fun n => by
  have h₁ := pairArrow_comp n
  rw [r.pairArrow_pushedPairs j hg a, r.pairArrow_pushedPairs j hg b] at h₁
  have hf : (r.base ≫ a.1.hom.map) ≫ n.fst.fst.map = r.base ≫ b.1.hom.map :=
    ((restrictBundles s.partToBase G s.partToCurve).map n.fst).base_map
  have ia := PartialBundle.restrictionMap_id_hom (p := s.partToBase) s.partToCurve
    ((inducedFunctor X j).obj a.1.right) (f := r.base ≫ a.1.hom.map) (Category.comp_id _)
  have ib := PartialBundle.restrictionMap_id_hom (p := s.partToBase) s.partToCurve
    ((inducedFunctor X j).obj b.1.right) (f := r.base ≫ b.1.hom.map) (Category.comp_id _)
  have fa := s.partBundleHom_fst (E := (inducedFunctor X j).obj E₀.right) (hg a.2)
    (inducedRestriction j (a.2.toPushed r))
  have fb := s.partBundleHom_fst (E := (inducedFunctor X j).obj E₀.right) (hg b.2)
    (inducedRestriction j (b.2.toPushed r))
  have h₂ := congrArg (fun m => m.torsor.hom ≫
    (s.partBundleFst ((inducedFunctor X j).obj E₀.right) g).hom) h₁
  let R := PartialBundle.restrictionMap (p := s.partToBase) s.partToCurve n.fst.fst hf
  have key : R.torsor.hom ≫ (inducedRestriction j (a.2.toPushed r)).hom =
      (inducedRestriction j (b.2.toPushed r)).hom := by
    refine Eq.trans ?_ (h₂.trans ?_)
    · refine (congrArg (R.torsor.hom ≫ ·) fa.symm).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (congrArg (R.torsor.hom ≫ ·) ?_)))
      exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) ia.symm)
    · exact (congrArg (· ≫ _) ((congrArg (· ≫ _) ib).trans (Category.id_comp _))).trans fb
  have hb : a.2.base ≫ n.fst.fst.map = b.2.base := by
    rw [← hg a.2, ← hg b.2, ← hf]
    exact Category.assoc _ _ _
  obtain ⟨m, hm, hm'⟩ := exists_hom_of_inducedRestriction_comp r j hc' hc hs hf hb key
  refine ⟨CategoryOfElements.homMk a b m hm', pairHom_ext (FiberProductPoint.Hom.ext hm ?_)⟩
  refine CategoryOfElements.ext _ _ _ ?_
  have h₃ : n.fst.snd.1 = n.fst.fst.map :=
    (Category.id_comp _).symm.trans (n.fst.w.symm.trans (Category.comp_id _))
  exact (congrArg BunPoint.Hom.map hm).trans h₃.symm

omit hg in
variable {j} in
/-- **The maps of bundles with a push are the maps of modifications.** -/
theorem bijective_map_pushedPairs [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [IsIso r.base]
    [IsClosedImmersion j.left] (hc' : c'.act = snd _ _) (hc : c.IsCompatible c' π)
    (hg : ∀ {E : BundlesOfType X π V} (p : t.Push c E E₀), g ≫ r.base ≫ E.hom.map = p.base) {m : ℕ}
    (hs : s.HasDegree m) (a b : (t.pushPrestack c E₀).obj) :
    Function.Bijective ((r.pushedPairs j hg).map : (a ⟶ b) → _) := by
  have : IsAffineHom P.hom := by
    rw [← Over.w j]
    infer_instance
  refine ⟨r.injective_map_pushedPairs j hg a b, r.surjective_map_pushedPairs j hg hc' hc a b
    (SectionOfLine.HasDegree.hasRegularEquations (m := m) (hs.of_mapOver
      ((MapOver.ofPullback t.line _).compOver r.line (whiskerLeft_algSpec_comp X _ _)) ?_))⟩
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) r.comp_toFun)

end TypePush.SectionMap

end MainEquivalence

end
