import Canon.Lemmas.MainEquivalence.MovingDivisors.LoopsOverExtensions
import Canon.Lemmas.MainEquivalence.MovingDivisors.ModificationPairs
import Canon.Lemmas.MainEquivalence.MovingDivisors.PartOffZeros
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PushedImages
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.RootedFamilies
import Canon.Lemmas.MainEquivalence.MovingDivisors.PushLoops
import Canon.Lemmas.MainEquivalence.Push.BundlesWithPush
import Canon.Lemmas.MainEquivalence.Push.PrecomposedPushes

/-!
# Modifications that are isomorphic to that of a push

Let a section of a line have its zeros at points of a curve whose graphs do not meet. A modification
of a bundle for `G` at these points that is isomorphic to the one that is induced from a bundle with
a push comes from this bundle with a push.

## Main results

* `MainEquivalence.PartialBundle.IsOffMap.unique`: maps off the points determine arrows.
* `MainEquivalence.SectionOfLine.HasZeros.exists_lift_partMap`: the part where a section has no
  zeros lies off the graphs of its zeros.
* `MainEquivalence.TypePush.SectionMap.nonempty_iso_pushedPairs_of_isPush`: **modifications that
  come from a push.**
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement DerivedGeometry.ClassicalPrestack
open SatakeTheory.MainEquivalence
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsTheory.BunPicard (inducedFunctor inducedAlong)

namespace MainEquivalence

/-- An isomorphism cancels in composites. -/
theorem eq_of_comp_eq_comp {C : Type*} [Category* C] {x y z w v : C} {a : x ⟶ y} {g : y ⟶ z}
    {r : z ⟶ w} [IsIso r] {t : x ⟶ w} [IsIso t] (h : a ≫ g ≫ r = t) {p q : z ⟶ v}
    (e : g ≫ p = g ≫ q) : p = q := by
  have h' : a ≫ g = t ≫ inv r := by simp [← h]
  have : IsIso (a ≫ g) := h' ▸ inferInstance
  exact (cancel_epi (a ≫ g)).1 (by simp only [Category.assoc, e])

/-- Repeated points have the same complement. -/
theorem exists_lift_of_surjective {B : Scheme.{u}} {X Y W : Over B} [IsSeparated X.hom]
    {I J : Type*} [Fintype I] [Fintype J] {φ : I → J} (hφ : Function.Surjective φ) (x : J → (Y ⟶ X))
    {v : W ⟶ X ⊗ Y} {d : W ⟶ graphsComplement (x ∘ φ)} (hd : d ≫ graphsComplementι (x ∘ φ) = v) :
    ∃ e : W ⟶ graphsComplement x, e ≫ graphsComplementι x = v :=
  ⟨d ≫ graphsComplementUnlabel φ hφ x, by rw [Category.assoc, graphsComplementUnlabel_ι, hd]⟩

namespace PartialBundle

variable {k : CommRingCat.{u}} {S : CommAlgCat.{u} k} {U X G : Over (Spec k)} [GrpObj G]
  {p : U ⟶ (algSpec k).obj (op S)} {v : U ⟶ X} {P Q : BunPoint X G} {f : S ⟶ P.algebra}
  {g : S ⟶ Q.algebra}

/-- **Maps off the points determine arrows** on a part of the curve that lies off the points. -/
theorem IsOffMap.unique {β β' : restriction (p := p) v P f ⟶ restriction v Q g}
    {W : Over (Spec k)} {w : W ⟶ X ⊗ (algSpec k).obj (op Q.algebra)}
    {w₀ : W ⟶ X ⊗ (algSpec k).obj (op P.algebra)} {o : MapOver w (P.torsor.pullback w₀) Q.torsor}
    (h : IsOffMap β o) (h' : IsOffMap β' o) {d : familyPullback p g ⟶ W}
    (hd : d ≫ w = familyPullbackToCurve v g) (hb : β.map = β'.map) : β = β' := by
  let x := o.isPullback.lift (Q.torsor.pullbackFst (familyPullbackToCurve v g))
    ((Q.torsor.pullback (familyPullbackToCurve v g)).proj ≫ d) (by
      rw [Category.assoc, hd, Q.torsor.pullbackFst_proj])
  have hx : 𝟙 _ ≫ Q.torsor.pullbackFst (familyPullbackToCurve v g) = x ≫ o.hom :=
    (Category.id_comp _).trans (o.isPullback.lift_fst _ _ _).symm
  have e := (h x (𝟙 _) hx).trans (h' x (𝟙 _) hx).symm
  rw [Category.id_comp, Category.id_comp] at e
  exact PartialBundle.Hom.ext hb ((P.torsor.isPullback_pullbackFst _).hom_ext e
    (partialBundle_hom_proj hb))

end PartialBundle

open PartialBundle

open scoped MonObj in
/-- **The part where a section has no zeros** lies off the graphs of its zeros, also after a base
change. -/
theorem SectionOfLine.HasZeros.exists_lift_partMap {k : Type u} [CommRing k]
    {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] {S A : CommAlgCat.{u} k} {f : S ⟶ A}
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op A))} {s' : SectionOfLine L}
    {J : Type*} [Fintype J] {x : J → ((algSpec (.of k)).obj (op A) ⟶ X)} (h : s'.HasZeros x)
    (m : MapOver (X ◁ (algSpec (.of k)).map f.op) L ℓ) (hm : m.hom ≫ s.toFun = s'.toFun) :
    ∃ d : familyPullback s.partToBase f ⟶ graphsComplement x,
      d ≫ graphsComplementι x = s.partMap f := by
  obtain ⟨e, he⟩ := h.exists_iso_part
  have h₀ := (s.partMap_whiskerLeft f).symm
  rw [← Category.assoc] at h₀
  let l := m.isPullback.lift _ _ h₀
  have hl : l ≫ L.proj = s.partMap f := m.isPullback.lift_snd _ _ h₀
  have hl' : l ≫ s'.toFun = toUnit _ ≫ η[lineMonoid k] := by
    rw [← hm, m.isPullback.lift_fst_assoc, Category.assoc, Limits.pullback.condition]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (toUnit_unique _ _))
  refine ⟨Limits.pullback.lift l (toUnit _) hl' ≫ e.inv, ?_⟩
  rw [Category.assoc, ← he, e.inv_hom_id_assoc, ← hl]
  ext1
  · rw [Category.assoc, lift_fst, Limits.pullback.lift_fst_assoc, Category.assoc]
  · rw [Category.assoc, lift_snd, Limits.pullback.lift_fst_assoc, Category.assoc]

section Pairs

variable {k : Type u} [Field k] {X P M G : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  [GrpObj G] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {c : Contraction P} {c' : Contraction M} {V V₀ : BunPoint X M}
  {t : TypePush c' V V₀} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  (r : t.SectionMap s) {E₀ E : BundlesOfType X π V₀} {j : P ⟶ G} [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] {g : E₀.right.algebra ⟶ S}

/-- The part where the section has no zeros lies off the zeros of the section of a type, also over
a bundle with a push. -/
theorem TypePush.SectionMap.exists_lift_part [IsSeparated X.hom] [IsIso t.base]
    {J : Type u} [Fintype J] {x : J → (testScheme E.right.algebra ⟶ X)}
    {n : J → ℕ} (hn : ∀ i, 0 < n i)
    (hz : (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E.hom.map).op)).HasZeros
      fun i : Σ i, Fin (n i) => x i.1) {Z : BundlesOfType X π V} (p : t.Push c Z E) :
    ∃ d : familyPullback s.partToBase (r.base ≫ Z.hom.map) ⟶
        graphsComplement (paramTuple x p.base.hom),
      d ≫ graphsComplementι _ = s.partMap (r.base ≫ Z.hom.map) := by
  have hz' : (t.sec.pullback (X ◁ (algSpec (.of k)).map Z.hom.map.op)).HasZeros
      (paramTuple x p.base.hom ∘ Sigma.fst (β := fun i => Fin (n i))) :=
    hasZeros_comp (inv_comp_comp_eq p.map_comp_base) hz
  obtain ⟨d, hd⟩ := hz'.exists_lift_partMap (s := s) (f := r.base ≫ Z.hom.map)
    ((MapOver.ofPullback t.line _).compOver r.line (whiskerLeft_algSpec_comp X _ _))
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) r.comp_toFun))
  exact exists_lift_of_surjective (fun i => ⟨⟨i, 0, hn i⟩, rfl⟩) _ hd

variable (j) in
/-- The map from the induced bundle of a push to that of the bundle, where the section has no
zeros. -/
theorem TypePush.Push.exists_arrow_induced {Z : BundlesOfType X π V} (p : t.Push c Z E)
    {f : S ⟶ E.right.algebra} (h : f ≫ p.base = r.base ≫ Z.hom.map) :
    ∃ β : restriction (p := s.partToBase) s.partToCurve ((inducedFunctor X j).obj E.right) f ⟶
      restriction s.partToCurve ((inducedFunctor X j).obj Z.right) (r.base ≫ Z.hom.map),
      β.map = p.base ∧ β.torsor.hom ≫
        ((inducedFunctor X j).obj E.right).torsor.pullbackFst _ =
          (inducedRestriction j (p.toPushed r)).hom := by
  have hw : familyPullbackMap s.partToBase p.base h ≫ familyPullbackToCurve s.partToCurve f =
      s.partMap (r.base ≫ Z.hom.map) ≫ X ◁ (algSpec (.of k)).map p.base.op :=
    familyPullbackMap_toCurve _ _ _
  exact ⟨⟨p.base, h, (MapOver.ofPullback _ _).lift (inducedRestriction j (p.toPushed r)) _ hw⟩, rfl,
    MapOver.lift_hom_fst _ _ _ hw⟩

/-- **The modification of a bundle with a push**: it is enough that a map of the bundles respects
the maps to the push. -/
theorem TypePush.SectionMap.nonempty_iso_pushedPairs
    (hg : ∀ {E : BundlesOfType X π V} (p : t.Push c E E₀), g ≫ r.base ≫ E.hom.map = p.base)
    (a : (s.modifications ((inducedFunctor X j).obj E₀.right) g).obj)
    (z : (t.pushPrestack c E₀).obj) (n : a.fst.fst ⟶ (inducedFunctor X j).obj z.1.right)
    [IsIso n.map] (hn : modificationBase a ≫ n.map = r.base ≫ z.1.hom.map)
    (h : (PartialBundle.restrictionMap (p := s.partToBase) s.partToCurve n hn).torsor.hom ≫
      (modificationMap a).hom = (inducedRestriction j (z.2.toPushed r)).hom) :
    Nonempty (a ≅ (r.pushedPairs j hg).obj z) := by
  obtain ⟨ν, hν⟩ := exists_hom_affineBase (w := a.fst) (w' := (r.toBundlesOver j).obj z) n
    (hn.trans (Category.comp_id _).symm)
  obtain ⟨N, hN⟩ := exists_pairHom (a := a) (a' := (r.pushedPairs j hg).obj z) ν (by
    refine Eq.trans ?_ (r.pairArrow_pushedPairs j hg z).symm
    refine s.partBundle_hom_ext (E := (inducedFunctor X j).obj E₀.right) (g := g) ?_
    have h₁ : ∀ (w : a.fst.fst ⟶ (inducedFunctor X j).obj z.1.right)
        (hw : modificationBase a ≫ w.map = r.base ≫ z.1.hom.map), w = n →
          (PartialBundle.restrictionMap (p := s.partToBase) s.partToCurve w hw).torsor.hom =
            (PartialBundle.restrictionMap (p := s.partToBase) s.partToCurve n hn).torsor.hom := by
      rintro _ _ rfl
      rfl
    have h₂ := s.partBundleHom_fst (E := (inducedFunctor X j).obj E₀.right) (hg z.2)
      (inducedRestriction j (z.2.toPushed r))
    have h₃ := PartialBundle.restrictionMap_id_hom (p := s.partToBase) s.partToCurve
      ((inducedFunctor X j).obj z.1.right) (f := r.base ≫ z.1.hom.map) (Category.comp_id _)
    refine (Category.assoc _ _ _).trans ((congrArg (· ≫ _) (h₁ ν.fst _ hν)).trans ?_)
    refine (h.trans h₂.symm).trans (Eq.symm ?_)
    exact congrArg (· ≫ _) ((congrArg (· ≫ _) h₃).trans (Category.id_comp _)))
  have : IsIso ((s.modifications ((inducedFunctor X j).obj E₀.right) g).p.map N) := by
    have e : N.fst.fst.map = n.map :=
      congrArg BunPoint.Hom.map ((congrArg FiberProductPoint.Hom.fst hN).trans hν)
    show IsIso N.fst.fst.map
    rwa [e]
  have := isIso_of_isIso_map (X := s.modifications ((inducedFunctor X j).obj E₀.right) g) N
  exact ⟨asIso N⟩

/-- **The modification of a bundle with a push**, off the points. -/
theorem TypePush.SectionMap.nonempty_iso_pushedPairs_of_isOffMap
    (hg : ∀ {E : BundlesOfType X π V} (p : t.Push c E E₀), g ≫ r.base ≫ E.hom.map = p.base)
    (m : E₀ ⟶ E) {f : S ⟶ E.right.algebra}
    {b : (s.modifications ((inducedFunctor X j).obj E₀.right) g).obj}
    {β : restriction (p := s.partToBase) s.partToCurve ((inducedFunctor X j).obj E.right) f ⟶
      restriction s.partToCurve b.fst.fst (modificationBase b)}
    (hβ : β.torsor.hom ≫ ((inducedFunctor X j).obj E.right).torsor.pullbackFst _ ≫
      ((inducedFunctor X j).map m.right).torsor.hom = (modificationMap b).hom)
    {W W' : Over (Spec (CommRingCat.of k))}
    {w : W ⟶ X ⊗ (algSpec (.of k)).obj (op b.fst.fst.algebra)} {w₀ w₀'}
    {o : MapOver w (((inducedFunctor X j).obj E.right).torsor.pullback w₀) b.fst.fst.torsor}
    (ho : IsOffMap β o) {Z : BundlesOfType X π V} (p : t.Push c Z E)
    {β' : restriction (p := s.partToBase) s.partToCurve ((inducedFunctor X j).obj E.right) f ⟶
      restriction s.partToCurve ((inducedFunctor X j).obj Z.right) (r.base ≫ Z.hom.map)}
    (hp : β'.torsor.hom ≫ ((inducedFunctor X j).obj E.right).torsor.pullbackFst _ =
        (inducedRestriction j (p.toPushed r)).hom)
    {w' : W' ⟶ X ⊗ (algSpec (.of k)).obj (op Z.right.algebra)}
    {o' : MapOver w' (((inducedFunctor X j).obj E.right).torsor.pullback w₀')
      ((inducedFunctor X j).obj Z.right).torsor} (ho' : IsOffMap β' o')
    {d : familyPullback s.partToBase (r.base ≫ Z.hom.map) ⟶ W'}
    (hd : d ≫ w' = s.partMap (r.base ≫ Z.hom.map))
    (n : b.fst.fst ⟶ (inducedFunctor X j).obj Z.right) [IsIso n.map] (hn : β.map ≫ n.map = β'.map)
    {l : (((inducedFunctor X j).obj E.right).torsor.pullback w₀').tot ⟶
      (((inducedFunctor X j).obj E.right).torsor.pullback w₀).tot}
    (hl : l ≫ ((inducedFunctor X j).obj E.right).torsor.pullbackFst w₀ =
      ((inducedFunctor X j).obj E.right).torsor.pullbackFst w₀')
    (hlo : o'.hom ≫ n.torsor.hom = l ≫ o.hom) :
    Nonempty (b ≅ (r.pushedPairs j hg).obj ⟨Z, p.precomp m⟩) := by
  have hn' : modificationBase b ≫ n.map = r.base ≫ Z.hom.map :=
    (congrArg (· ≫ n.map) β.base_map).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (f ≫ ·) hn).trans β'.base_map))
  have h := congrArg (fun β => β.torsor.hom) (IsOffMap.unique
    (β := β ≫ restrictionMap s.partToCurve n hn') (ho.comp_restrictionMap n hn' hl hlo) ho' hd hn)
  refine r.nonempty_iso_pushedPairs hg b ⟨Z, p.precomp m⟩ n hn' ?_
  refine (congrArg (_ ≫ ·) hβ).symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h).trans ?_))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp).trans
    (p.inducedRestriction_precomp r j m).symm)

end Pairs

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FinitePresentation k H] {X M : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [GrpObj M] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {π : hopfGroup k H' ⟶ M} [IsMonHom π]
  {c : Contraction (hopfGroup k H')} {c' : Contraction M} {V V₀ : BunPoint X M}
  {t : TypePush c' V V₀} [IsIso t.base] {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  (r : t.SectionMap s) [IsIso r.base] (j : hopfGroup k H' ⟶ hopfGroup k H) [IsMonHom j]
  {E₀ E : BundlesOfType X π V₀} {g : E₀.right.algebra ⟶ S}

/-- **Modifications of a bundle** that are isomorphic to that of a push come from this push. -/
theorem TypePush.SectionMap.nonempty_iso_pushedPairs_of_isPush
    (hg : ∀ {E : BundlesOfType X π V} (p : t.Push c E E₀), g ≫ r.base ≫ E.hom.map = p.base)
    (hg' : E₀.hom.map ≫ g ≫ r.base = t.base) {J : Type u} [Fintype J] (F : J → FramedPoint E.right)
    {n : J → ℕ} (hn : ∀ i, 0 < n i)
    (hz : (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E.hom.map).op)).HasZeros
      fun i : Σ i, Fin (n i) => (F i.1).point) (m : E₀ ⟶ E) {f : S ⟶ E.right.algebra}
    (hf : g ≫ f = m.right.map)
    {b : (s.modifications ((inducedFunctor X j).obj E₀.right) g).obj}
    {β : restriction (p := s.partToBase) s.partToCurve ((inducedFunctor X j).obj E.right) f ⟶
      restriction s.partToCurve b.fst.fst (modificationBase b)}
    (hβ : β.torsor.hom ≫ ((inducedFunctor X j).obj E.right).torsor.pullbackFst _ ≫
      ((inducedFunctor X j).map m.right).torsor.hom = (modificationMap b).hom)
    {o : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) β.map.hom))
      ((inducedAlong j E.right.torsor).pullback (offToBase _ β.map.hom)) b.fst.fst.torsor}
    (ho : IsOffMap β o) {Z : BundlesOfType X π V} (p : t.Push c Z E)
    {a : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) p.base.hom))
      (E.right.torsor.pullback (offToBase _ p.base.hom)) Z.right.torsor} (ha : p.map.IsOffMap _ a)
    (φ : b.fst.fst.algebra ≅ Z.right.algebra)
    (h : (⟨β.map.hom, b.fst.fst.torsor, o⟩ : Modification _ (fun i => (F i).point)
      (inducedAlong j E.right.torsor)).IsPush φ.hom.hom ((⟨p.base.hom, Z.right.torsor, a⟩ :
        Modification _ (fun i => (F i).point) E.right.torsor).induced j)) :
    Nonempty (b ≅ (r.pushedPairs j hg).obj ⟨Z, p.precomp m⟩) := by
  obtain ⟨hφ, μ, hμ⟩ := h
  have e : g ≫ r.base ≫ Z.hom.map = g ≫ f ≫ p.base :=
    (hg (p.precomp m)).trans ((congrArg (· ≫ p.base) hf).symm.trans (Category.assoc _ _ _))
  obtain ⟨β', h₁, h₂⟩ := p.exists_arrow_induced r j (eq_of_comp_eq_comp hg' e).symm
  obtain ⟨d, hd⟩ := r.exists_lift_part (x := fun i => (F i).point) hn hz p
  let n' : b.fst.fst ⟶ (inducedFunctor X j).obj Z.right := ⟨φ.hom, μ⟩
  have : IsIso n'.map := φ.isIso_hom
  have hb : β.map ≫ n'.map = β'.map := (CommAlgCat.hom_ext hφ).trans h₁.symm
  exact r.nonempty_iso_pushedPairs_of_isOffMap hg m hβ ho p h₂ (p.isOffMap_induced r j h₂ ha) hd n'
    hb (offMap_hom_fst hφ) hμ

end MainEquivalence

end
