import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairPoints

/-!
# The pair of a bundle and its push in frames

The bundles for `G` that are induced from a bundle for `P` and from its push agree where the section
has no zeros.  A point of the bundle for `P` and a frame of the line give a point of each of them.
The isomorphism takes the first point to the second one, moved by the value of the section in the
frame.

## Main result

* `MainEquivalence.TypePush.SectionMap.IsPushPair.exists_frames`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsSpectral DerivedGeometry LanglandsStatement
open LanglandsTheory.BunPicard
open DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence

namespace MainEquivalence

/-- A point of a torsor is a translate if its image is one. -/
private theorem eq_lift_act {B : Scheme.{u}} {G Y Y' T : Over B} [GrpObj G] {a : Y' ⟶ Y}
    {Q : SchemeTorsor G Y'} {P : SchemeTorsor G Y} (M : SchemeTorsor.MapOver a Q P)
    {x t : T ⟶ Q.tot} {c : T ⟶ G} {t' : T ⟶ P.tot} (ht : t ≫ M.hom = t')
    (h : x ≫ M.hom = lift t' c ≫ P.act) (hp : x ≫ Q.proj = t ≫ Q.proj) :
    x = lift t c ≫ Q.act := by
  refine M.isPullback.hom_ext ?_ ?_
  · rw [h, Category.assoc, M.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, ht]
  · rw [hp, Category.assoc, Q.act_proj, lift_fst_assoc]

/-- Associativity for four maps. -/
private theorem comp_assoc_assoc {𝒞 : Type*} [Category* 𝒞] {A B C D E : 𝒞} (a : A ⟶ B) (b : B ⟶ C)
    (c : C ⟶ D) (d : D ⟶ E) : ((a ≫ b) ≫ c) ≫ d = a ≫ (b ≫ c) ≫ d := by
  simp

/-- Translates of points of an induced torsor. -/
private theorem lift_act_toInducedAlong {B : Scheme.{u}} {P G Y T : Over B} [GrpObj P] [GrpObj G]
    [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] (j : P ⟶ G) [IsMonHom j]
    (E : SchemeTorsor P Y) (x : T ⟶ E.tot) (g : T ⟶ P) :
    (lift x g ≫ E.act) ≫ toInducedAlong j E =
      lift (x ≫ toInducedAlong j E) (g ≫ j) ≫ (inducedAlong j E).act := by
  rw [Category.assoc, act_toInducedAlong, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]

namespace TypePush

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

variable {L : StackLine (bunStack X (hopfGroup k H))}
  {R : BunPoint X P ⥤ (squareRootGerbe L).obj}
  {i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j}
  {y : (rootedPairsOff L s.partToBase s.partToCurve).obj}

/-- **The isomorphism of a bundle and its push in frames** is the value of the section in a frame of
the line. -/
theorem SectionMap.IsPushPair.exists_frames (hy : r.IsPushPair π i c hf y) :
    ∃ Q : SchemeTorsor P (X ⊗ testScheme y.fst.point.fst.algebra),
      ∀ {D : Over (Spec (CommRingCat.of k))} {b : D ⟶ X ⊗ testScheme y.fst.point.fst.algebra}
        {e : D ⟶ Q.tot} (_ : e ≫ Q.proj = b) {l : D ⟶ ℓ.tot}
        (_ : l ≫ ℓ.proj = b ≫ X ◁ testHom (y.fst.point.snd.2 ≫ y.fst.point.iso.inv)),
        ∃ (s₀ : D ⟶ y.fst.point.fst.torsor.tot) (t₀ : D ⟶ (offModified y).torsor.tot),
          s₀ ≫ y.fst.point.fst.torsor.proj = b ∧ t₀ ≫ (offModified y).torsor.proj = b ∧
          ∀ {T : Over (Spec (CommRingCat.of k))} (a : T ⟶ D) (u : T ⟶ lineUnits k)
            (z : T ⟶ (PartialBundle.restriction (p := s.partToBase) s.partToCurve y.fst.point.fst
              (y.fst.point.snd.2 ≫ y.fst.point.iso.inv)).torsor.tot),
            a ≫ l ≫ s.toFun = u ≫ lineUnitsInclusion k →
            z ≫ (ofRestriction _ _).hom = a ≫ s₀ →
            z ≫ (toSecond (agreement y)).hom =
              lift (a ≫ t₀) ((u ≫ c.cocharacter) ≫ j) ≫ (offModified y).torsor.act := by
  obtain ⟨E, E₀, q, n, n₀, hn, hq, hy⟩ := hy.exists_points
  refine ⟨E.right.torsor.pullback (X ◁ testHom n.map), fun {D b e} he {l} hl => ?_⟩
  have he' : (e ≫ E.right.torsor.pullbackFst _) ≫ E.right.torsor.proj = b ≫ X ◁ testHom n.map :=
    (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) (E.right.torsor.pullbackFst_proj _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) he)))
  obtain ⟨z, hz, hz'⟩ := r.exists_pair hn (q := b) he' hl
  -- its images in the two bundles of the modification
  obtain ⟨s₀, hs₀, hs₁⟩ : ∃ s₀ : D ⟶ y.fst.point.fst.torsor.tot,
      s₀ ≫ n.torsor.hom = (z ≫ E.right.torsor.prodFst _) ≫ toInducedAlong _ _ ∧
        s₀ ≫ y.fst.point.fst.torsor.proj = b :=
    ⟨n.torsor.isPullback.lift _ _ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (toInducedAlong_proj _ _)).trans ((congrArg (· ≫ _) hz).trans he'))), IsPullback.lift_fst ..,
      IsPullback.lift_snd ..⟩
  have hb : (b ≫ X ◁ testHom n.map) ≫ X ◁ (algSpec (.of k)).map q.base.op =
      b ≫ X ◁ testHom (agreement y).map ≫ X ◁ (algSpec (.of k)).map n₀.map.op :=
    (Category.assoc _ _ _).trans (congrArg (b ≫ ·) ((whiskerLeft_algSpec_comp X _ _).trans
      ((congrArg (fun m => X ◁ (algSpec (.of k)).map (Quiver.Hom.op m)) hq).trans
        (whiskerLeft_algSpec_comp X _ _).symm)))
  have hz₁ : z ≫ (E.right.torsor.prod _).proj = b ≫ X ◁ testHom n.map :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz).trans he')
  let M := (SchemeTorsor.MapOver.ofPullback y.snd.point.fst.torsor
    (X ◁ testHom (agreement y).map)).compOver n₀.torsor rfl
  obtain ⟨t₀, ht₀, ht₁⟩ : ∃ t₀ : D ⟶ (offModified y).torsor.tot,
      t₀ ≫ M.hom = (z ≫ q.map.hom) ≫ toInducedAlong _ _ ∧ t₀ ≫ (offModified y).torsor.proj = b :=
    ⟨M.isPullback.lift _ _ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (toInducedAlong_proj _ _)).trans ((Category.assoc _ _ _).trans ((congrArg (z ≫ ·)
        q.map.hom_proj).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz₁).trans
          hb)))))), IsPullback.lift_fst .., IsPullback.lift_snd ..⟩
  refine ⟨s₀, t₀, hs₁, ht₁, fun {T} a u x hu hx => ?_⟩
  have hu' : (a ≫ z) ≫ E.right.torsor.prodSnd _ ≫ (t.sec.pullback _).toFun =
      u ≫ lineUnitsInclusion k :=
    (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) hz').trans hu)
  have hx' : x ≫ (ofRestriction _ _).hom ≫ n.torsor.hom =
      (a ≫ z) ≫ E.right.torsor.prodFst _ ≫ toInducedAlong _ _ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ n.torsor.hom) hx).trans
      ((Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (hs₀.trans (Category.assoc _ _ _))).trans
        (Category.assoc _ _ _).symm)))
  have key := hy (a ≫ z) u x hu' hx'
  refine eq_lift_act M ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) ht₀)) ?_ ?_
  · refine (Category.assoc _ _ _).trans (key.trans ((lift_act_toInducedAlong j _ _ _).trans ?_))
    exact congrArg (fun m => lift m _ ≫ _) (comp_assoc_assoc _ _ _ _)
  · refine (Category.assoc _ _ _).trans ((congrArg (x ≫ ·)
      ((toSecond (agreement y)).isPullback.w.trans (ofRestriction _ _).isPullback.w.symm)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hx).trans
          ((Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (hs₁.trans ht₁.symm)).trans
            (Category.assoc _ _ _).symm)))))

end TypePush

end MainEquivalence

end
