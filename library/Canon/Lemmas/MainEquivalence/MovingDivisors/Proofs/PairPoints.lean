import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.FittedChains
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ModificationPositions
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PushPairs

/-!
# The pair of a bundle and its push at points

A bundle and its push along a section are a pair of bundles that agree where the section has no
zeros.  At points of the bundle and of the line the isomorphism is the push, moved by the value of
the section.

## Main results

* `MainEquivalence.TypePush.SectionMap.exists_pair`: points of a bundle and of the line of a family.
* `MainEquivalence.TypePush.SectionMap.IsPushPair.exists_points`: the isomorphism at points.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsSpectral DerivedGeometry LanglandsStatement
open LanglandsTheory.BunPicard (inducedFunctor inducedAlong toInducedAlong)
open DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence

namespace MainEquivalence

/-- Cancellation of an isomorphism. -/
private theorem comp_eq_of_comp_eq {𝒞 : Type*} [Category* 𝒞] {A B C D E : 𝒞} {a : A ⟶ B} {p : A ⟶ C}
    {b : C ⟶ D} {b' : D ⟶ E} {y : E ⟶ B} {m : B ⟶ E} (h : a = p ≫ b ≫ b' ≫ y) (h' : y ≫ m = 𝟙 _) :
    a ≫ m = p ≫ b ≫ b' := by
  simp [h, h']

section Restrictions

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))} {p : U ⟶ (algSpec (.of k)).obj (op S)}
  {v : U ⟶ X} {P Q P' Q' : BunPoint X G} {f : S ⟶ P.algebra} {g : S ⟶ Q.algebra}
  {f' : S ⟶ P'.algebra} {g' : S ⟶ Q'.algebra}

/-- The map to the second of two bundles that agree on a part, through a map of such pairs. -/
theorem toSecond_comp_hom {m : PartialBundle.restriction (p := p) v Q g ⟶ .restriction v P f}
    {m' : PartialBundle.restriction (p := p) v Q' g' ⟶ .restriction v P' f'} {a : P' ⟶ P}
    {ha : f' ≫ a.map = f} {b : Q' ⟶ Q} {hb : g' ≫ b.map = g}
    (h : PartialBundle.restrictionMap v b hb ≫ m = m' ≫ PartialBundle.restrictionMap v a ha) :
    (toSecond m).hom ≫ Q.torsor.pullbackFst _ ≫ b.torsor.hom =
      (PartialBundle.restrictionMap (p := p) v a ha).torsor.hom ≫ m'.torsor.hom ≫
        (ofRestriction Q' g').hom := by
  have h' := congrArg (fun n => n.torsor.hom ≫ (ofRestriction Q' g').hom) h
  rw [PartialBundle.comp_torsor_hom, PartialBundle.comp_torsor_hom, Category.assoc, Category.assoc,
    restrictionMap_ofRestriction] at h'
  exact (toSecond_fst_assoc m _).trans h'

end Restrictions

namespace TypePush

section Pairs

variable {k : Type u} [CommRing k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {c' : Contraction M} {V V₀ : BunPoint X M} {t : TypePush c' V V₀} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}

/-- Points of a bundle and of the line of the family give pairs on which a push is defined. -/
theorem SectionMap.exists_pair (r : t.SectionMap s) {E : BundlesOfType X π V} {A : CommAlgCat.{u} k}
    {b : E.right.algebra ⟶ A} {a : S ⟶ A} (h : (r.base ≫ E.hom.map) ≫ b = a)
    {D : Over (Spec (CommRingCat.of k))} {q : D ⟶ X ⊗ (algSpec (.of k)).obj (op A)}
    {e : D ⟶ E.right.torsor.tot} (he : e ≫ E.right.torsor.proj = q ≫ X ◁ (algSpec (.of k)).map b.op)
    {l : D ⟶ ℓ.tot} (hl : l ≫ ℓ.proj = q ≫ X ◁ (algSpec (.of k)).map a.op) :
    ∃ z : D ⟶ (E.right.torsor.prod
        (t.line.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op))).tot,
      z ≫ E.right.torsor.prodFst _ = e ∧
        z ≫ E.right.torsor.prodSnd _ ≫ (t.sec.pullback _).toFun = l ≫ s.toFun := by
  let m := (SchemeTorsor.MapOver.ofPullback t.line
    (X ◁ (algSpec (.of k)).map E.hom.map.op)).compOver r.line (whiskerLeft_algSpec_comp X _ _)
  obtain ⟨l', hl', hl''⟩ : ∃ l', l' ≫ m.hom = l ∧
      l' ≫ (t.line.pullback _).proj = e ≫ E.right.torsor.proj :=
    ⟨m.isPullback.lift l (e ≫ E.right.torsor.proj) (hl.trans
      ((congrArg (fun a => q ≫ X ◁ (algSpec (.of k)).map (Quiver.Hom.op a)) h.symm).trans
        ((congrArg (q ≫ ·) (whiskerLeft_algSpec_comp X _ _).symm).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) he.symm))))), IsPullback.lift_fst ..,
      IsPullback.lift_snd ..⟩
  obtain ⟨z, hz, hz'⟩ : ∃ z, z ≫ E.right.torsor.prodFst _ = e ∧
      z ≫ E.right.torsor.prodSnd (t.line.pullback _) = l' :=
    ⟨(E.right.torsor.isPullback_prodFst _).lift e l' hl''.symm, IsPullback.lift_fst ..,
      IsPullback.lift_snd ..⟩
  refine ⟨z, hz, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz').trans ?_)⟩
  refine (congrArg (l' ≫ _ ≫ ·) r.comp_toFun.symm).trans ?_
  exact (congrArg (l' ≫ ·) (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ s.toFun) hl'))

end Pairs

variable {k : Type u} [Field k] {X P M : Over (Spec (CommRingCat.of k))}
  [GrpObj P] [GrpObj M] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {c : Contraction P} {c' : Contraction M} {V V₀ : BunPoint X M}
  {t : TypePush c' V V₀} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  {j : P ⟶ hopfGroup k H} [IsMonHom j] {r : t.SectionMap s} {f : S ⟶ V₀.algebra}
  {hf : f ≫ t.base = r.base}

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

/-- The isomorphism with a push at points of the induced bundle. -/
theorem Push.comp_partArrow_hom {E : BundlesOfType X π V} {E₀ : BundlesOfType X π V₀}
    (p : t.Push c E E₀) {T : Over (Spec (CommRingCat.of k))} {x : T ⟶ (E.right.torsor.prod
        (t.line.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op))).tot} {u : T ⟶ lineUnits k}
    {z : T ⟶ (PartialBundle.restriction (p := s.partToBase) s.partToCurve
      ((inducedFunctor X j).obj E.right) (r.base ≫ E.hom.map)).torsor.tot}
    (hu : x ≫ E.right.torsor.prodSnd _ ≫ (t.sec.pullback _).toFun = u ≫ lineUnitsInclusion k)
    (hz : z ≫ (ofRestriction _ _).hom = (x ≫ E.right.torsor.prodFst _) ≫ toInducedAlong j _) :
    z ≫ (p.partArrow r j hf).torsor.hom ≫ (ofRestriction _ _).hom =
      (lift (x ≫ p.map.hom) (u ≫ c.cocharacter) ≫ E₀.right.torsor.act) ≫ toInducedAlong j _ := by
  obtain ⟨y, hy, hy'⟩ := exists_pullback_point hz
  have h₁ := comp_inducedRestriction_hom j (p.toPushed r) (y := y) (y' := z)
    (hz.trans ((congrArg (· ≫ _) hy.symm).trans (Category.assoc _ _ _))) hy'.symm
  have h₂ := PushMap.IsOffMap.comp_lift_hom (p.isOffMap_offMap r) hu hy
  have h₃ : (p.partArrow r j hf).torsor.hom ≫ (ofRestriction _ _).hom =
      (inducedRestriction j (p.toPushed r)).hom :=
    SchemeTorsor.MapOver.lift_hom_fst _ _ _ (familyPullbackMap_toCurve _ _ _)
  exact (congrArg (z ≫ ·) h₃).trans (h₁.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) h₂)))

variable {L : StackLine (bunStack X (hopfGroup k H))}
  {R : BunPoint X P ⥤ (squareRootGerbe L).obj}
  {i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j}
  {y : (rootedPairsOff L s.partToBase s.partToCurve).obj}

/-- A pair of a bundle and its push is isomorphic to the one of the induced bundles. -/
theorem SectionMap.IsPushPair.exists_comp_agreement (hy : r.IsPushPair π i c hf y) :
    ∃ (E : BundlesOfType X π V) (E₀ : BundlesOfType X π V₀) (p : t.Push c E E₀)
      (n : (inducedFunctor X j).obj E.right ⟶ y.fst.point.fst)
      (n₀ : (inducedFunctor X j).obj E₀.right ⟶ y.snd.point.fst)
      (h : (r.base ≫ E.hom.map) ≫ n.map = y.fst.point.snd.2 ≫ y.fst.point.iso.inv)
      (h₀ : (f ≫ E₀.hom.map) ≫ n₀.map = y.snd.point.snd.2 ≫ y.snd.point.iso.inv),
      PartialBundle.restrictionMap (p := s.partToBase) s.partToCurve n₀ h₀ ≫ agreement y =
        p.partArrow r j hf ≫ PartialBundle.restrictionMap s.partToCurve n h := by
  obtain ⟨E, E₀, p, u, v, h⟩ := hy
  have hb := (PartialBundle.restrictionMap (p := s.partToBase) s.partToCurve (i.inv.app E.right)
    (f := r.base ≫ E.hom.map) (f' := r.rootMap i E ≫ 𝟙 _)
    ((Category.assoc _ _ _).trans (Category.comp_id _).symm) ≫
      (restrictRoots L s.partToBase s.partToCurve).map u.hom).base_map
  have ha := (PartialBundle.restrictionMap (p := s.partToBase) s.partToCurve (i.inv.app E₀.right)
    (f := f ≫ E₀.hom.map) (f' := rootMapOfType i f E₀ ≫ 𝟙 _)
    ((Category.assoc _ _ _).trans (Category.comp_id _).symm) ≫
      (restrictRoots L s.partToBase s.partToCurve).map v).base_map
  refine ⟨E, E₀, p, i.inv.app E.right ≫ u.hom.point.fst, i.inv.app E₀.right ≫ v.point.fst, hb, ha,
    ?_⟩
  have hy : y.iso.hom ≫ agreement y = 𝟙 _ := ((forgetRoots L _ _).obj y).iso.hom_inv_id
  refine (congrArg (· ≫ agreement y) (PartialBundle.restrictionMap_comp (p := s.partToBase)
    s.partToCurve _ v.point.fst _ _ ha)).trans ((comp_eq_of_comp_eq h hy).trans ?_)
  exact congrArg (p.partArrow r j hf ≫ ·) (PartialBundle.restrictionMap_comp (p := s.partToBase)
    s.partToCurve _ u.hom.point.fst _ _ hb).symm

/-- **The isomorphism of a pair of a bundle and its push** at points of the bundle. -/
theorem SectionMap.IsPushPair.exists_points (hy : r.IsPushPair π i c hf y) :
    ∃ (E : BundlesOfType X π V) (E₀ : BundlesOfType X π V₀) (p : t.Push c E E₀)
      (n : (inducedFunctor X j).obj E.right ⟶ y.fst.point.fst)
      (n₀ : (inducedFunctor X j).obj E₀.right ⟶ y.snd.point.fst),
      (r.base ≫ E.hom.map) ≫ n.map = y.fst.point.snd.2 ≫ y.fst.point.iso.inv ∧
      p.base ≫ n.map = n₀.map ≫ (agreement y).map ∧
      ∀ {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ (E.right.torsor.prod
          (t.line.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op))).tot) (u : T ⟶ lineUnits k)
        (z : T ⟶ (PartialBundle.restriction (p := s.partToBase) s.partToCurve y.fst.point.fst
          (y.fst.point.snd.2 ≫ y.fst.point.iso.inv)).torsor.tot),
        x ≫ E.right.torsor.prodSnd _ ≫ (t.sec.pullback _).toFun = u ≫ lineUnitsInclusion k →
        z ≫ (ofRestriction _ _).hom ≫ n.torsor.hom =
          x ≫ E.right.torsor.prodFst _ ≫ toInducedAlong j _ →
        z ≫ (toSecond (agreement y)).hom ≫ y.snd.point.fst.torsor.pullbackFst _ ≫ n₀.torsor.hom =
          (lift (x ≫ p.map.hom) (u ≫ c.cocharacter) ≫ E₀.right.torsor.act) ≫
            toInducedAlong j _ := by
  obtain ⟨E, E₀, p, n, n₀, h, h₀, e⟩ := hy.exists_comp_agreement
  refine ⟨E, E₀, p, n, n₀, h, (congrArg (fun m => m.map) e).symm, fun {T} x u z hu hz => ?_⟩
  have h₁ := restrictionMap_ofRestriction (p := s.partToBase) (v := s.partToCurve) n h
  have h₂ := p.comp_partArrow_hom (r := r) (hf := hf) (z := z ≫ (PartialBundle.restrictionMap
    s.partToCurve n h).torsor.hom) hu ((Category.assoc _ _ _).trans ((congrArg (z ≫ ·) h₁).trans
      (hz.trans (Category.assoc _ _ _).symm)))
  exact (congrArg (z ≫ ·) (toSecond_comp_hom e)).trans ((Category.assoc _ _ _).symm.trans h₂)

end TypePush

end MainEquivalence

end
