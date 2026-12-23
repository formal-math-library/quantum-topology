import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourModifications
import Canon.Lemmas.MainEquivalence.MovingDivisors.MatchedPoints
import Canon.Lemmas.MainEquivalence.MovingDivisors.OffArrows
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LabelledRetracts

/-!
# Labelled chains of a pair over an extension

A pair of bundles that agree off a divisor gives a labelled chain over every extension of the
parameters over which the divisor has labels. The modification of this chain is the inverse of the
arrow of the pair, so it is the modification with the loops of the arrow.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.HeckeKernel LanglandsTheory.Hecke SatakeTheory.ModuleFibre
open MainEquivalence.PartialBundle
open LanglandsStatement.HeckeActionOperad HopfAlgebra SatakeTheory.MainEquivalence

namespace MainEquivalence.PartialBundle

variable {k : Type u} [Field k] {S : CommAlgCat.{u} k} {U X G : Over (Spec (CommRingCat.of k))}
  [GrpObj G] [IsProper X.hom] {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X}
  {P Q : BunPoint X G} {f : S ⟶ P.algebra} {g : S ⟶ Q.algebra} {I J : Type u} [Fintype I]
  [Fintype J]

/-- A modification with bundles that match an arrow comes from a map off points that is inverse to
the arrow. -/
theorem Matches.hasModification {β : restriction (p := p) v P f ⟶ restriction v Q g}
    {C : HeckePoint X G I} {a : P ⟶ (heckeSource X G I).obj C} {b : Q ⟶ (heckeModified X G I).obj C}
    (h : Matches β (C.source.pullbackFst _ ≫ a.torsor.hom)
      (C.modification.hom.hom ≫ C.target.pullbackFst _ ≫ b.torsor.hom))
    {y : J → (testScheme P.algebra ⟶ X)} {o : MapOver (graphsComplementι (paramTuple y β.map.hom))
      (P.torsor.pullback (offToBase y β.map.hom)) Q.torsor} (ho : IsOffMap β o)
    (hab : a.map = β.map ≫ b.map)
    {κ : graphsComplement C.points ⟶ graphsComplement (paramTuple y β.map.hom)}
    (hκ : κ ≫ graphsComplementι _ = graphsComplementι C.points ≫ X ◁ testHom b.map)
    {t : graphsComplement C.points ⟶ familyPullback p g}
    (ht : t ≫ familyPullbackToCurve v g = graphsComplementι C.points ≫ X ◁ testHom b.map) :
    HasModification C (⟨β.map.hom, Q.torsor, o⟩ : Modification Q.algebra y P.torsor) b.map := by
  have ha : X ◁ testHom a.map = (X ◁ testHom b.map) ≫ X ◁ testHom β.map := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← Functor.map_comp, ← op_comp, hab]
  let a' : MapOver (X ◁ testHom (β.map ≫ b.map)) C.source P.torsor :=
    ⟨a.torsor.hom, hab ▸ a.torsor.isPullback, a.torsor.act_hom⟩
  have hw : (C.source.pullbackFst (graphsComplementι C.points) ≫ a.torsor.hom) ≫ P.torsor.proj =
      ((C.source.pullback (graphsComplementι C.points)).proj ≫ κ) ≫ offToBase y β.map.hom := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) a.torsor.isPullback.w).trans
      ((SchemeTorsor.pullbackFst_proj_assoc _ _ _).trans ?_))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ X ◁ testHom β.map) hκ)))).symm
    exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ha).trans (Category.assoc _ _ _).symm)
  obtain ⟨w, hw₁, hw₂⟩ :=
    (P.torsor.isPullback_pullbackFst (offToBase y β.map.hom)).exists_lift _ _ hw
  refine ⟨a', b.torsor, w, hw₁, ?_⟩
  have ho' : Matches β (P.torsor.pullbackFst (offToBase y β.map.hom)) o.hom :=
    fun _ x y hxy => ho x y hxy
  have h' := ho'.comp w
  rw [hw₁] at h'
  refine Matches.eq_of_comp_toCurve h' h
    (t := (C.source.pullback (graphsComplementι C.points)).proj ≫ t) ?_ ?_
  · rw [Category.assoc, o.isPullback.w, reassoc_of% hw₂, hκ, Category.assoc, ht]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) b.torsor.isPullback.w))).trans ?_)
    refine (congrArg (_ ≫ ·) (SchemeTorsor.pullbackFst_proj_assoc _ _ _)).trans
      ((SchemeTorsor.Hom.hom_proj_assoc _ _).trans ?_)
    exact (congrArg (_ ≫ ·) ht.symm).trans (Category.assoc _ _ _).symm

end MainEquivalence.PartialBundle

namespace SatakeTheory.MainEquivalence

section Pairs

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] (L : StackLine (bunStack X (hopfGroup k H)))
  {S R : CommAlgCat.{u} k} {f : S ⟶ R} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map f.op)) {v : U ⟶ X}

omit [IsSmoothProjectiveCurve X.hom] in
/-- The structure of a bundle with a root as one over the base. -/
theorem comp_pairStructure (P : (squareRootGerbe (lineOver L R)).obj) :
    f ≫ P.point.snd.2 ≫ P.point.iso.inv = ((rootsForgetBase L f).obj P).point.snd.2 ≫
      ((rootsForgetBase L f).obj P).point.iso.inv := by
  exact (Category.assoc _ _ _).symm

omit [IsSmoothProjectiveCurve X.hom] in
/-- The arrow of a pair over an extension of the parameters. -/
theorem extendRestriction_comp_extendPairs (w : (rootedPairsOff L p' (q ≫ v)).obj) :
    extendRestriction hq v w.fst.point.fst (comp_pairStructure L w.fst) ≫
        ((extendPairs L hq v).obj w).iso.hom =
      extendMap hq w.iso.hom ≫
        extendRestriction hq v w.snd.point.fst (comp_pairStructure L w.snd) := by
  have h : (extendRoots L hq v).app w.fst ≫ (inv (extendRoots L hq v)).app w.fst = 𝟙 _ :=
    congrArg (fun t => t.toNatTrans.app w.fst) (IsIso.hom_inv_id (extendRoots L hq v))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.id_comp _))

variable {hq} {ι : Type u} [Fintype ι] {x : ι → ((algSpec (.of k)).obj (op R) ⟶ X)}
  (d : graphsComplement x ⟶ U') (hd : d ≫ lift (q ≫ v) p' = graphsComplementι x)

/-- The modification of a pair over an extension of the parameters matches the pair. -/
theorem matchesModification_extendPairs [IsIso d] (w : (rootedPairsOff L p' (q ≫ v)).obj) :
    MatchesModification (P := w.fst.point.fst) (Q := w.snd.point.fst)
      (C := heckePointOfPart d hd ((forgetRoots L p' (q ≫ v)).obj w).iso.inv)
      ((extendPairs L hq v).obj w).iso.hom (𝟙 w.fst.point.fst) (toModified d hd _) :=
  Matches.extend hq (matchesModification_heckePointOfPart d hd
    ((forgetRoots L p' (q ≫ v)).obj w).iso.hom_inv_id) (comp_pairStructure L w.fst)
      (comp_pairStructure L w.snd) (extendRestriction_comp_extendPairs L hq w)

omit [IsSmoothProjectiveCurve X.hom] in
/-- The arrows of two pairs. -/
theorem restrictionMap_comp_pair {w₁ w₂ : (rootedPairsOff L p v).obj} (ε : w₁ ⟶ w₂) :
    (restrictRoots L p v).map ε.fst ≫ w₂.iso.hom = w₁.iso.hom ≫ (restrictRoots L p v).map ε.snd :=
  ε.w

/-- The modification of a pair over an extension of the parameters matches every pair that is the
same over the base. -/
theorem exists_matchesModification [IsIso d] {w₁ : (rootedPairsOff L p' (q ≫ v)).obj}
    {w : (rootedPairsOff L p v).obj} (ε : (extendPairs L hq v).obj w₁ ⟶ w) [IsIso ε]
    {C : HeckePoint X (hopfGroup k H) ι}
    (η : heckePointOfPart d hd ((forgetRoots L p' (q ≫ v)).obj w₁).iso.inv ⟶ C) :
    ∃ (a : w.fst.point.fst ⟶ (heckeSource X (hopfGroup k H) ι).obj C)
      (b : w.snd.point.fst ⟶ (heckeModified X (hopfGroup k H) ι).obj C),
      MatchesModification (P := w.fst.point.fst) (Q := w.snd.point.fst) w.iso.hom a b ∧
        ε.fst.point.fst ≫ a = (heckeSource X (hopfGroup k H) ι).map η ∧
          a.map = w.iso.hom.map ≫ b.map := by
  have h₁ : IsIso ε.fst.point.fst := inferInstanceAs (IsIso ((fiberProductFst _ _).map
    ((squareRootGerbeProj _).map ((fiberProductFst _ _).map ε))))
  have h₂ : IsIso ε.snd.point.fst := inferInstanceAs (IsIso ((fiberProductFst _ _).map
    ((squareRootGerbeProj _).map ((fiberProductSnd _ _).map ε))))
  let m := ((forgetRoots L p' (q ≫ v)).obj w₁).iso.inv
  let b₁ := toModified d hd (P := w₁.fst.point.fst) (Q := w₁.snd.point.fst) m ≫
    (heckeModified X (hopfGroup k H) ι).map η
  let a := inv ε.fst.point.fst ≫ (heckeSource X (hopfGroup k H) ι).map η
  let b := inv ε.snd.point.fst ≫ b₁
  have ha : ε.fst.point.fst ≫ a = (heckeSource X (hopfGroup k H) ι).map η :=
    IsIso.hom_inv_id_assoc _ _
  have hb : ε.snd.point.fst ≫ b = b₁ := IsIso.hom_inv_id_assoc _ _
  have h₃ : ε.fst.point.fst.map ≫ w.iso.hom.map =
      ((extendPairs L hq v).obj w₁).iso.hom.map ≫ ε.snd.point.fst.map :=
    congrArg (fun n => n.map) (restrictionMap_comp_pair L ε)
  have h₄ : ((extendPairs L hq v).obj w₁).iso.hom.map = w₁.iso.hom.map :=
    (Category.id_comp _).symm.trans ((congrArg (fun n => n.map)
      (extendRestriction_comp_extendPairs L hq w₁)).trans (Category.comp_id _))
  have h₅ : w₁.iso.hom.map ≫ m.map = 𝟙 _ :=
    congrArg (fun n => n.map) ((forgetRoots L p' (q ≫ v)).obj w₁).iso.hom_inv_id
  have h₆ : ε.fst.point.fst.map ≫ a.map = HeckePoint.Hom.map η := congrArg BunPoint.Hom.map ha
  have h₇ : ε.snd.point.fst.map ≫ b.map = m.map ≫ HeckePoint.Hom.map η :=
    congrArg BunPoint.Hom.map hb
  have h₈ : IsIso ε.fst.point.fst.map :=
    inferInstanceAs (IsIso ((bunStack X _).p.map ε.fst.point.fst))
  have hab : a.map = w.iso.hom.map ≫ b.map := by
    rw [← cancel_epi ε.fst.point.fst.map, h₆, reassoc_of% h₃, h₇, h₄, reassoc_of% h₅]
  refine ⟨a, b, ?_, ha, hab⟩
  have h := (matchesModification_extendPairs L (hq := hq) d hd w₁).comp η
  rw [Category.id_comp] at h
  exact MatchesModification.of_comp_eq (μ := ε.fst.point.fst) (ν := ε.snd.point.fst)
    (by rw [ha, hb]; exact h) ((restrictRoots L p v).map ε.fst).base_map
      ((restrictRoots L p v).map ε.snd).base_map (restrictionMap_comp_pair L ε) hab

end Pairs

section Complements

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {S R A B : CommAlgCat.{u} k} {f : S ⟶ R} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  {v : U ⟶ X} {I J : Type u} [Fintype I] [Fintype J] {x : I → (testScheme R ⟶ X)}
  {z : I → (testScheme A ⟶ X)} {j : R ⟶ A} {b : B ⟶ A}

/-- The complement of points lies over the part. -/
theorem exists_off_comp_toCurve (hz : ∀ i, z i = testHom j ≫ x i) {d : graphsComplement x ⟶ U'}
    (hd : d ≫ lift (q ≫ v) p' = graphsComplementι x) (hq : q ≫ p = p' ≫ testHom f) {g : S ⟶ B}
    (h : f ≫ j = g ≫ b) : ∃ t : graphsComplement z ⟶ familyPullback p g,
      t ≫ familyPullbackToCurve v g = graphsComplementι z ≫ X ◁ testHom b := by
  have h₁ := graphsComplementMap_ι (testHom j) x z hz
  have h₂ : d ≫ q ≫ v = graphsComplementι x ≫ fst _ _ := by rw [← hd]; simp
  have h₃ : d ≫ p' = graphsComplementι x ≫ snd _ _ := by rw [← hd]; simp
  have h₄ : testHom j ≫ testHom f = testHom b ≫ testHom g := by
    rw [← Functor.map_comp, ← op_comp, h, op_comp, Functor.map_comp]
  refine ⟨Limits.pullback.lift (graphsComplementMap (testHom j) x z hz ≫ d ≫ q)
    (graphsComplementι z ≫ snd _ _ ≫ testHom b) ?_, ?_⟩
  · simp only [Category.assoc]
    rw [hq, reassoc_of% h₃, reassoc_of% h₁, whiskerLeft_snd_assoc, h₄]
  · ext1
    · simp only [familyPullbackToCurve, comp_lift, lift_fst, Category.assoc, whiskerLeft_fst,
        Limits.pullback.lift_fst_assoc]
      rw [h₂, reassoc_of% h₁, whiskerLeft_fst]
    · simp [familyPullbackToCurve]

/-- Complements of points with other labels. -/
theorem exists_complement_map {y : J → (testScheme R ⟶ X)} {σ : I → J} (hσ : Function.Surjective σ)
    {i : R ⟶ B} (hz : ∀ l, z l = testHom (i ≫ b) ≫ y (σ l)) :
    ∃ κ : graphsComplement z ⟶ graphsComplement (paramTuple y i.hom),
      κ ≫ graphsComplementι _ = graphsComplementι z ≫ X ◁ testHom b := by
  have h₀ : testHom (i ≫ b) = testHom b ≫ testHom i := by rw [← Functor.map_comp, ← op_comp]
  have h (l : I) : z l = testHom b ≫ (paramTuple y i.hom ∘ σ) l :=
    (hz l).trans ((congrArg (· ≫ y (σ l)) h₀).trans (Category.assoc _ _ _))
  exact ⟨graphsComplementMap (testHom b) _ z h ≫ graphsComplementUnlabel σ hσ _, by
    rw [Category.assoc, graphsComplementUnlabel_ι, graphsComplementMap_ι]⟩

end Complements

section Chains

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] (L : StackLine (bunStack X (hopfGroup k H)))
  {S : CommAlgCat.{u} k} {B : BunPoint X (hopfGroup k H)} {f : S ⟶ B.algebra}
  {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {p' : U' ⟶ testScheme B.algebra} {q : U' ⟶ U}
  (hq : IsPullback q p' p (testHom f)) {v : U ⟶ X}
  {n t : ℕ} {e : Fin (n + 1) → Fin t}
  {z : Fin (mapOperation (colourAction.{u + 1} n e)).tgt.size → (testScheme B.algebra ⟶ X)}
  {d : graphsComplement (fun i => z (actionLabels.{u} e i)) ≅ U'}
  {hd : d.hom ≫ lift (q ≫ v) p' = graphsComplementι _}

/-- **The modification of the labelled chain of a pair** comes from the map off the labels that is
inverse to the arrow of the pair. -/
theorem exists_hasModification {w₁ : (rootedPairsOff L p' (q ≫ v)).obj}
    {C : (labelsActionFibre L e).obj}
    (α : (labelledPairs L d.hom hd).obj w₁ ⟶ (chainRoots L (isStep_colourAction e)).obj C) [IsIso α]
    {w : (rootedPairsOff L p v).obj} (ε : (extendPairs L hq v).obj w₁ ⟶ w) [IsIso ε]
    (μ : B ⟶ w.fst.point.fst)
    (hμ : (w₁.fst.point.snd.2 ≫ w₁.fst.point.iso.inv) ≫ ε.fst.point.fst.map = μ.map)
    {J : Type u} [Fintype J] {y : J → (testScheme B.algebra ⟶ X)}
    {σ : ULift.{u} (Fin (n + 1)) → J} (hσ : Function.Surjective σ)
    (hy : ∀ i, z (actionLabels.{u} e i) = y (σ i))
    {β : restriction (p := p) v B f ⟶ (restrictRoots L p v).obj w.snd}
    (hf : f ≫ μ.map = w.fst.point.snd.2 ≫ w.fst.point.iso.inv)
    (hβ : β = restrictionMap v μ hf ≫ w.iso.hom)
    {o : MapOver (graphsComplementι (paramTuple y β.map.hom))
      (B.torsor.pullback (offToBase y β.map.hom)) w.snd.point.fst.torsor}
    (ho : IsOffMap (Q := w.snd.point.fst) β o) :
    ∃ φ : w.snd.point.fst.algebra ⟶ (labelsActionFibre L e).p.obj C, IsIso φ ∧
      ε.fst.point.fst.map ≫ w.iso.hom.map ≫ φ =
        (SatakeTheory.HeckeKernel.stepTarget (actionLabels.{u} e) L).p.map α ∧
      HasModification ((labelsModification L e).obj C)
        (⟨β.map.hom, _, o⟩ : Modification w.snd.point.fst.algebra y B.torsor) φ ∧
      ∀ i, ((labelsModification L e).obj C).points i = testHom (β.map ≫ φ) ≫ y (σ i) := by
  subst hβ
  let m := ((forgetRoots L p' (q ≫ v)).obj w₁).iso.inv
  let η : heckePointOfPart d.hom hd m ⟶ (labelsModification L e).obj C := α.fst.fst.fst
  obtain ⟨a, b, hab, ha, hm⟩ := exists_matchesModification L d.hom hd (hq := hq) ε η
  let j : B.algebra ⟶ ((labelsModification L e).obj C).algebra :=
    (w₁.fst.point.snd.2 ≫ w₁.fst.point.iso.inv) ≫ HeckePoint.Hom.map η
  have ha' : ε.fst.point.fst.map ≫ a.map = HeckePoint.Hom.map η := congrArg BunPoint.Hom.map ha
  have hj' : μ.map ≫ a.map = j := by
    rw [← hμ, Category.assoc, ha']
  have hj : (restrictionMap v μ hf ≫ w.iso.hom).map ≫ b.map = j :=
    (Category.assoc _ _ _).trans ((congrArg (μ.map ≫ ·) hm.symm).trans hj')
  have hp (i) :
      ((labelsModification L e).obj C).points i = testHom j ≫ z (actionLabels.{u} e i) := by
    have h₁ : testHom j = testHom (HeckePoint.Hom.map η) ≫
        testHom (w₁.fst.point.snd.2 ≫ w₁.fst.point.iso.inv) := by rw [← Functor.map_comp, ← op_comp]
    exact (HeckePoint.Hom.points_eq η i).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ z (actionLabels.{u} e i)) h₁.symm))
  have h := MatchesModification.comp_left hab μ hf
  obtain ⟨κ, hκ⟩ := exists_complement_map (b := b.map) hσ fun i =>
    (hp i).trans (congrArg₂ (fun g x => testHom g ≫ x) hj.symm (hy i))
  obtain ⟨t, ht⟩ := exists_off_comp_toCurve (b := b.map) (f := f) hp hd hq.w
    (g := w.snd.point.snd.2 ≫ w.snd.point.iso.inv)
    ((congrArg (f ≫ ·) hj.symm).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ b.map)
      (restrictionMap v μ hf ≫ w.iso.hom).base_map)))
  refine ⟨b.map, ?_, (congrArg (_ ≫ ·) hm.symm).trans ha',
    Matches.hasModification h ho ?_ hκ ht, fun i =>
    (hp i).trans (congrArg₂ (fun g x => testHom g ≫ x) hj.symm (hy i))⟩
  · have h₁ : IsIso ε.fst.point.fst.map := inferInstanceAs (IsIso ((fiberProduct _ _).p.map ε))
    have h₂ : IsIso (HeckePoint.Hom.map η) := inferInstanceAs
      (IsIso ((SatakeTheory.HeckeKernel.stepTarget (actionLabels.{u} e) L).p.map α))
    have h₃ : IsIso w.iso.hom.map := inferInstanceAs (IsIso ((partialBundles p _).p.map w.iso.hom))
    have h₄ : b.map = inv w.iso.hom.map ≫ inv ε.fst.point.fst.map ≫ HeckePoint.Hom.map η := by
      rw [← ha', IsIso.inv_hom_id_assoc, hm, IsIso.inv_hom_id_assoc]
    rw [h₄]
    infer_instance
  · exact hj'.trans hj.symm

end Chains

end SatakeTheory.MainEquivalence

end
