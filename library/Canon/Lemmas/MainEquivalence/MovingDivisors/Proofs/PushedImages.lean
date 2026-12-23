import Canon.Lemmas.MainEquivalence.Covectors.Isomorphisms
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.MapsOfPairs
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.Modifications
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PushedPairs
import Canon.Lemmas.MainEquivalence.Push.InducedPoints

/-!
# Modifications that come from a push

Let `s` be a section of a line over a family `S`, and consider the modifications of a bundle for `G`
at the zeros of `s`. If the modified bundle is induced from a bundle for `P` whose push along `s` is
the given one, then the modification is the pair of a bundle with a push.

## Main results

* `MainEquivalence.TypePush.SectionMap.pairArrow_pushedPairs`: the arrows of these pairs.
* `MainEquivalence.TypePush.SectionMap.exists_iso_pushedPairs`: modifications that come from a push.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry
open LanglandsTheory.BunPicard (inducedFunctor inducedAlong)
open AlgebraicGeometry.SchemeTorsor (MapOver)
open DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence

namespace MainEquivalence

/-- An isomorphism cancels in composites. -/
theorem comp_eq_comp_inv_comp {C : Type*} [Category* C] {x y z w v : C} {a : x ⟶ y} {g : y ⟶ z}
    {r : z ⟶ w} [IsIso r] {t : x ⟶ w} (h : a ≫ g ≫ r = t) (f : z ⟶ v) :
    a ≫ g ≫ f = t ≫ inv r ≫ f := by
  simp [← h]

/-- Maps of points that respect the maps to an affine scheme. -/
theorem exists_hom_affineBase {k : Type u} [CommRing k] {W : ClassicalPrestack k}
    {S : CommAlgCat.{u} k} {w w' : FiberProductPoint W.toFinal (affineBase S).toFinal}
    (m : w.fst ⟶ w'.fst)
    (h : (w.snd.2 ≫ w.iso.inv) ≫ W.p.map m = w'.snd.2 ≫ w'.iso.inv) :
    ∃ n : w ⟶ w', n.fst = m :=
  ⟨⟨m, CategoryOfElements.homMk w.snd w'.snd (w.iso.inv ≫ W.p.map m ≫ w'.iso.hom)
    (comp_conjugate h), (Iso.hom_inv_id_assoc _ _).symm⟩, rfl⟩

variable {k : Type u} [Field k] {X P M G : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  [GrpObj G] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {c : Contraction P} {c' : Contraction M} {V V₀ : BunPoint X M}
  {t : TypePush c' V V₀} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  (r : t.SectionMap s) [IsIso r.base] {E₀ : BundlesOfType X π V₀} {j : P ⟶ G} [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] {g : E₀.right.algebra ⟶ S}

omit [IsIso r.base] in
variable (j) in
/-- The arrows of the pairs of the bundles with a push. -/
theorem TypePush.SectionMap.pairArrow_pushedPairs
    (hg : ∀ {E : BundlesOfType X π V} (p : t.Push c E E₀), g ≫ r.base ≫ E.hom.map = p.base)
    (z : (t.pushPrestack c E₀).obj) : pairArrow ((r.pushedPairs j hg).obj z) =
      z.2.inducedArrow r j (hg z.2) ≫
        PartialBundle.restrictionMap (p := s.partToBase) s.partToCurve (𝟙 _) rfl := by
  delta TypePush.SectionMap.pushedPairs
  generalize_proofs _ _ h
  exact pairArrow_pairsOfArrows _ h _

/-- **A modification that comes from a push** is the pair of a bundle with a push. -/
theorem TypePush.SectionMap.exists_iso_pushedPairs (hc' : c'.act = snd _ _)
    (hc : c.IsCompatible c' π) (hg : ∀ {E : BundlesOfType X π V} (p : t.Push c E E₀),
      g ≫ r.base ≫ E.hom.map = p.base) (hg' : E₀.hom.map ≫ g ≫ r.base = t.base)
    (a : (s.modifications ((inducedFunctor X j).obj E₀.right) g).obj) {Q : SchemeTorsor P _}
    (m : MapOver (𝟙 _) (inducedAlong j Q) a.fst.fst.torsor)
    (p : PushMap c (t.sec.pullback
      (X ◁ (algSpec (.of k)).map (inv r.base ≫ modificationBase a).op)) Q
        (X ◁ (algSpec (.of k)).map (g ≫ modificationBase a).op) E₀.right.torsor)
    (h : p.IsInducedFrom j m (modificationMap a)) :
    ∃ z, Nonempty (a ≅ (r.pushedPairs j hg).obj z) := by
  let A := a.fst.fst.algebra
  let f₀ : S ⟶ A := modificationBase a
  let f : V.algebra ⟶ A := inv r.base ≫ f₀
  have hf : E₀.hom.map ≫ g ≫ f₀ = t.base ≫ f := comp_eq_comp_inv_comp hg' f₀
  obtain ⟨τ, hτ, -⟩ := t.existsUnique_type hc' hc E₀ hf p
  let b : BunPoint X P := ⟨A, Q⟩
  let E : BundlesOfType X π V := StructuredArrow.mk (Y := b)
    (⟨f, τ⟩ : V ⟶ (inducedFunctor X π).obj b)
  let p' : t.Push c E E₀ := ⟨g ≫ f₀, hf, p, hτ⟩
  let z : (t.pushPrestack c E₀).obj := ⟨E, p'⟩
  have hA : X ◁ (algSpec (.of k)).map (𝟙 A).op = 𝟙 _ := by simp
  let ν : a.fst.fst ⟶ (inducedFunctor X j).obj b :=
    ⟨𝟙 A, (SchemeTorsor.MapOver.idMap _ hA).compOver m (Category.comp_id _)⟩
  have hν : f₀ ≫ ν.map = r.base ≫ f := (Category.comp_id _).trans (IsIso.hom_inv_id_assoc _ _).symm
  obtain ⟨n, hn⟩ := exists_hom_affineBase (w := a.fst) (w' := (r.toBundlesOver j).obj z) ν
    (hν.trans (Category.comp_id _).symm)
  let e := (PartialBundle.restrictionMap (p := s.partToBase) s.partToCurve ν hν).torsor
  have key : e.hom ≫ (modificationMap a).hom = (inducedRestriction j (p'.toPushed r)).hom := by
    refine h.comp_hom (p'.isOffMap_offMap r) ?_ ?_ ?_
    · exact SectionOfLine.exists_units_partMap
        ((MapOver.ofPullback t.line _).compOver r.line (whiskerLeft_algSpec_comp X _ _))
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) r.comp_toFun))
    · exact (familyPullbackMap_toCurve _ ν.map hν).trans
        ((congrArg (_ ≫ ·) hA).trans (Category.comp_id _))
    · exact (PartialBundle.restrictionMap_hom_fst _ ν hν).trans
        (congrArg (_ ≫ ·) (Category.id_comp _))
  obtain ⟨N, hN⟩ := exists_pairHom (a := a) (a' := (r.pushedPairs j hg).obj z) n (by
    refine Eq.trans ?_ (r.pairArrow_pushedPairs j hg z).symm
    refine s.partBundle_hom_ext (E := (inducedFunctor X j).obj E₀.right) (g := g) ?_
    have h₁ : ∀ (w : a.fst.fst ⟶ (inducedFunctor X j).obj b) (hw : f₀ ≫ w.map = r.base ≫ f),
        w = ν → (PartialBundle.restrictionMap (p := s.partToBase) s.partToCurve w hw).torsor.hom =
          e.hom := by
      rintro _ _ rfl
      rfl
    have h₂ := s.partBundleHom_fst (E := (inducedFunctor X j).obj E₀.right) (hg p')
      (inducedRestriction j (p'.toPushed r))
    have h₃ := PartialBundle.restrictionMap_id_hom (p := s.partToBase) s.partToCurve
      ((inducedFunctor X j).obj b) (f := r.base ≫ f) (Category.comp_id _)
    refine (Category.assoc _ _ _).trans ((congrArg (· ≫ _) (h₁ n.fst _ hn)).trans ?_)
    refine (key.trans h₂.symm).trans (Eq.symm ?_)
    exact congrArg (· ≫ _) ((congrArg (· ≫ _) h₃).trans (Category.id_comp _)))
  have : IsIso ((s.modifications ((inducedFunctor X j).obj E₀.right) g).p.map N) := by
    have e₁ : N.fst.fst = ν := (congrArg FiberProductPoint.Hom.fst hN).trans hn
    have e₂ : N.fst.fst.map = 𝟙 A := congrArg BunPoint.Hom.map e₁
    show IsIso N.fst.fst.map
    rw [e₂]
    exact IsIso.id A
  have := isIso_of_isIso_map (X := s.modifications ((inducedFunctor X j).obj E₀.right) g) N
  exact ⟨z, ⟨asIso N⟩⟩

end MainEquivalence

end
