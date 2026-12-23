import Canon.Lemmas.MainEquivalence.Hecke.RelativeClasses
import Canon.Lemmas.MainEquivalence.MovingDivisors.BaseExtension
import Canon.Lemmas.MainEquivalence.MovingDivisors.OffArrows
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.ClassLoops

/-!
# The loops of an arrow relative to another

Let bundles `P`, `Q` and `W` agree on a part of a curve.  If `Q` comes from `P` by the loops `l` at
framed points of `P`, then `Q` has framed points there, and if `W` comes from `P` by the loops `l'`,
then it comes from `Q` by the loops `l⁻¹ l'`.  This is proved for modifications of a bundle over any
two algebras.

## Main results

* `LanglandsStatement.Modification.exists_mapOver`: a modification as one of another modification.
* `SatakeTheory.MainEquivalence.FramedPoint.exists_mapOver_hasClass`: its classes.
* `MainEquivalence.PartialBundle.HasLoops.exists_framedPoints`: the loops of arrows.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral SatakeTheory.OpenWindow HopfAlgebra
open SatakeTheory.OneLabel
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.PointFibre (puncture allPunctured)

namespace LanglandsStatement.Modification

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Fintype I] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {R : Type u} [CommRing R] [Algebra k R] {A : Type u} [CommRing A] [Algebra k A]
  {B : Type u} [CommRing B] [Algebra k B]
  {y : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} (M : Modification A y P)
  (M' : Modification B y P)

/-- **A modification over a larger algebra as one of a modification**: points of the common part
have the given images in both. -/
theorem exists_mapOver {f : A →ₐ[k] B} (h : f.comp M.map = M'.map) :
    ∃ o : MapOver (graphsComplementι (paramTuple (paramTuple y M.map) f))
        (M.source.pullback (offToBase (paramTuple y M.map) f)) M'.source,
      (∀ {Z : Over (Spec (CommRingCat.of k))} (t₀ : Z ⟶ (P.pullback (offToBase y M.map)).tot)
        (t : Z ⟶ (P.pullback (offToBase y M'.map)).tot) (c : Z ⟶ G),
        t ≫ P.pullbackFst _ = t₀ ≫ P.pullbackFst _ →
          ((t ≫ M'.off.hom) ≫ M'.source.proj) ≫ X ◁ algHomEquivSpec f =
            (t₀ ≫ M.off.hom) ≫ M.source.proj →
          ∃ u, u ≫ M.source.pullbackFst _ = lift (t₀ ≫ M.off.hom) c ≫ M.source.act ∧
            u ≫ o.hom = lift (t ≫ M'.off.hom) c ≫ M'.source.act) ∧
      ∀ {Z : Over (Spec (CommRingCat.of k))}
        (u : Z ⟶ (M.source.pullback (offToBase (paramTuple y M.map) f)).tot),
        ∃ (t₀ : Z ⟶ (P.pullback (offToBase y M.map)).tot)
          (t : Z ⟶ (P.pullback (offToBase y M'.map)).tot),
          t ≫ P.pullbackFst _ = t₀ ≫ P.pullbackFst _ ∧ t₀ ≫ M.off.hom = u ≫ M.source.pullbackFst _ ∧
            t ≫ M'.off.hom = u ≫ o.hom := by
  have key {S : Over (Spec (CommRingCat.of k))} {x x' : I → (S ⟶ X)} (hx : x = x') :
      ∃ e : graphsComplement x ≅ graphsComplement x',
        e.hom ≫ graphsComplementι x' = graphsComplementι x := by
    subst hx
    exact ⟨Iso.refl _, Category.id_comp _⟩
  obtain ⟨e, he⟩ : ∃ e : graphsComplement (paramTuple (paramTuple y M.map) f) ≅
      graphsComplement (paramTuple y M'.map), e.hom ≫ graphsComplementι (paramTuple y M'.map) =
        graphsComplementι (paramTuple (paramTuple y M.map) f) :=
    key (funext fun i => (paramTuple_comp h i).symm)
  obtain ⟨N, hN⟩ : ∃ N : MapOver (graphsComplementι _ ≫ X ◁ algHomEquivSpec f)
      (P.pullback (offToBase y M'.map)) M.source, N.hom = (offMap y P h).hom ≫ M.off.hom :=
    ⟨(offMap y P h).compOver M.off (complementMap_ι y h), rfl⟩
  have hw : e.hom ≫ graphsComplementι _ ≫ X ◁ algHomEquivSpec f =
      offToBase (paramTuple y M.map) f := by
    rw [← Category.assoc, he, offToBase]
  obtain ⟨l, hl⟩ : ∃ l : MapOver e.hom (M.source.pullback (offToBase (paramTuple y M.map) f))
      (P.pullback (offToBase y M'.map)), l.hom ≫ N.hom = M.source.pullbackFst _ :=
    ⟨N.lift (.ofPullback M.source _) e.hom hw, MapOver.lift_hom_fst _ _ _ hw⟩
  have : IsIso l.hom := l.isPullback.isIso_fst_of_isIso
  rw [hN] at hl
  obtain ⟨o, ho⟩ : ∃ o : MapOver (graphsComplementι (paramTuple (paramTuple y M.map) f))
      (M.source.pullback (offToBase (paramTuple y M.map) f)) M'.source,
        o.hom = l.hom ≫ M'.off.hom := ⟨l.compOver M'.off he, rfl⟩
  refine ⟨o, fun t₀ t c ht hp => ?_,
    fun u => ⟨(u ≫ l.hom) ≫ (offMap y P h).hom, u ≫ l.hom, ?_, ?_, ?_⟩⟩
  · have e : t ≫ (offMap y P h).hom = t₀ := by
      refine (P.isPullback_pullbackFst (offToBase y M.map)).hom_ext ?_ (graphsComplement.hom_ext ?_)
      · rw [Category.assoc, offMap_hom_fst, ht]
      · refine Eq.trans ?_ (hp.trans ((Category.assoc _ _ _).trans ((congrArg (t₀ ≫ ·)
          M.off.isPullback.w).trans (Category.assoc _ _ _).symm)))
        rw [Category.assoc t, (offMap y P h).isPullback.w, Category.assoc, Category.assoc,
          complementMap_ι, Category.assoc t, M'.off.isPullback.w]
        simp only [Category.assoc]
    refine ⟨(lift t c ≫ (P.pullback (offToBase y M'.map)).act) ≫ inv l.hom, ?_, ?_⟩
    · rw [← hl, Category.assoc, IsIso.inv_hom_id_assoc, ← Category.assoc,
        ← SatakeTheory.Tori.lift_act_mapOver, e, ← SatakeTheory.Tori.lift_act_mapOver]
    · rw [ho, Category.assoc, IsIso.inv_hom_id_assoc, ← SatakeTheory.Tori.lift_act_mapOver]
  · rw [Category.assoc (u ≫ l.hom), offMap_hom_fst]
  · rw [← hl]
    simp only [Category.assoc]
  · rw [ho, Category.assoc]

end LanglandsStatement.Modification

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Loops on punctured discs are natural. -/
theorem comp_discLoop {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
    (hs : IsCoordinate X.hom s) {D E : PuncturedDiscData X} (hD : IsDiscIn V D) (hE : IsDiscIn V E)
    (f : D ⟶ E) (f' : allPunctured D ⟶ allPunctured E) (hf : f'.map = f.map)
    (g : LoopGroup k H D.algebra) : functionsTestHom X f' ≫ discLoop hV hs hD g =
      discLoop hV hs hE ((DiscChange.ofUnit f.map 1).loops H g) := by
  rw [DiscChange.loops_ofUnit_one]
  refine (cancel_epi (seriesOff hV hs hE)).1 ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ discLoop hV hs hD g)
    (seriesOff_naturality hV hs hD hE f f' hf)).trans ((Category.assoc _ _ _).trans ?_))
  refine (congrArg (puncturedDiscOverMap f.map ≫ ·) (IsIso.hom_inv_id_assoc _ _)).trans ?_
  exact (puncturedDiscOverMap_loopSection k H f.map g).trans (IsIso.hom_inv_id_assoc _ _).symm

namespace FramedPoint

variable [Algebra.FinitePresentation k H] {P : BunPoint X (hopfGroup k H)} {I : Type u} [Fintype I]
  {y : I → (testScheme P.algebra ⟶ X)} {A B : CommAlgCat.{u} k} {M : Modification A y P.torsor}
  {M' : Modification B y P.torsor}

/-- **The class of a modification over a larger algebra** relative to another: if the loops are `g`
and `g'`, it is that of `g⁻¹ g'`. -/
theorem exists_mapOver_hasClass {f : A ⟶ B} (h : f.hom.comp M.map = M'.map) :
    ∃ o : MapOver (graphsComplementι (paramTuple (paramTuple y M.map) f.hom))
        (M.source.pullback (offToBase (paramTuple y M.map) f.hom)) M'.source,
      (∀ {F : FramedPoint P} {τ} {g : LoopGroup k H A} {g' : LoopGroup k H B}, F.IsMoved M g τ →
        F.HasClass M' (loopTorsorClass k H B g') → (F.atSource M τ).HasClass
          (⟨f.hom, M'.source, o⟩ : Modification B (paramTuple y M.map) M.source)
          (loopTorsorClass k H B (((DiscChange.ofUnit f 1).loops H g)⁻¹ * g'))) ∧
      ∀ {Z : Over (Spec (CommRingCat.of k))}
        (u : Z ⟶ (M.source.pullback (offToBase (paramTuple y M.map) f.hom)).tot),
        ∃ (t₀ : Z ⟶ (P.torsor.pullback (offToBase y M.map)).tot)
          (t : Z ⟶ (P.torsor.pullback (offToBase y M'.map)).tot),
          t ≫ P.torsor.pullbackFst _ = t₀ ≫ P.torsor.pullbackFst _ ∧
            t₀ ≫ M.off.hom = u ≫ M.source.pullbackFst _ ∧ t ≫ M'.off.hom = u ≫ o.hom := by
  obtain ⟨o, ho, ho'⟩ := Modification.exists_mapOver M M' h
  refine ⟨o, fun {F τ g g'} hτ hg' => ?_, ho'⟩
  have hz := PointSection.movedPoint_eq F.point h
  have hD : IsDiscIn F.chart (pointDisc (movedPoint F.point M.map)) := F.isDiscIn M.map
  have hD' : IsDiscIn F.chart (pointDisc (movedPoint F.point M'.map)) := F.isDiscIn M'.map
  rw [hasClass_loopTorsorClass_iff_isMoved] at hg' ⊢
  obtain ⟨τ', t', ht', h'⟩ := hg'
  obtain ⟨t₀, ht₀, h₀⟩ := hτ
  let v := functionsTestHom X (discMapOff f hz)
  have hv : v ≫ functionsTestHom X (puncture (pointDisc (movedPoint F.point M.map))) =
      functionsTestHom X (puncture (pointDisc (movedPoint F.point M'.map))) ≫
        functionsTestHom X (PointSection.discMap f hz) := discMapOff_comp f hz
  have hvl : v ≫ discLoop F.isAffineOpen F.isCoordinate hD g =
      discLoop F.isAffineOpen F.isCoordinate hD' ((DiscChange.ofUnit f 1).loops H g) :=
    comp_discLoop F.isAffineOpen F.isCoordinate hD hD' (PointSection.discMap f hz) _ rfl g
  have h₁ : t' ≫ P.torsor.pullbackFst (offToBase y M'.map) =
      (v ≫ t₀) ≫ P.torsor.pullbackFst (offToBase y M.map) :=
    ht'.trans ((F.discMapOff_band h).symm.trans ((congrArg (v ≫ ·) ht₀).symm.trans
      (Category.assoc _ _ _).symm))
  have h₂ : ((t' ≫ M'.off.hom) ≫ M'.source.proj) ≫ X ◁ algHomEquivSpec f.hom =
      ((v ≫ t₀) ≫ M.off.hom) ≫ M.source.proj := by
    have hp : (t₀ ≫ M.off.hom) ≫ M.source.proj = functionsTestHom X (puncture
        (pointDisc (movedPoint F.point M.map))) ≫ pointDiscι (movedPoint F.point M.map) := by
      have h₁ := congrArg (· ≫ M.source.proj) h₀
      simp only [Category.assoc, SchemeTorsor.act_proj, lift_fst_assoc] at h₁
      rw [Category.assoc, ← h₁, discToCurve_eq τ.isDiscToCurve (isDiscToCurve_pointDiscι _)]
    have hp' : (t' ≫ M'.off.hom) ≫ M'.source.proj = functionsTestHom X (puncture
        (pointDisc (movedPoint F.point M'.map))) ≫ pointDiscι (movedPoint F.point M'.map) := by
      have h₁ := congrArg (· ≫ M'.source.proj) h'
      simp only [Category.assoc, SchemeTorsor.act_proj, lift_fst_assoc] at h₁
      rw [Category.assoc, ← h₁, discToCurve_eq τ'.isDiscToCurve (isDiscToCurve_pointDiscι _)]
    refine (congrArg (· ≫ X ◁ testHom f) hp').trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (functionsTestHom X (puncture (pointDisc (movedPoint F.point M'.map))) ≫ ·)
      (PointSection.discMap_comp f hz (isDiscToCurve_pointDiscι _)
        (isDiscToCurve_pointDiscι _))).symm.trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hv).symm.trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (v ≫ ·) hp).symm.trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Category.assoc _ _ _).symm)
  obtain ⟨u, hu, hu'⟩ := ho (v ≫ t₀) t'
    (discLoop F.isAffineOpen F.isCoordinate hD' ((DiscChange.ofUnit f 1).loops H g)) h₁ h₂
  refine (exists_isMoved_iff (F := F.atSource M τ) (M := ⟨f.hom, M'.source, o⟩) hz hD').2
    ⟨τ', u, hu.trans ?_, ?_⟩
  · rw [← hvl]
    have h₃ : lift ((v ≫ t₀) ≫ M.off.hom) (v ≫ discLoop F.isAffineOpen F.isCoordinate hD g) ≫
        M.source.act = v ≫ lift (t₀ ≫ M.off.hom) (discLoop F.isAffineOpen F.isCoordinate hD g) ≫
          M.source.act := by
      rw [Category.assoc, ← comp_lift, Category.assoc]
    refine h₃.trans ((congrArg (v ≫ ·) h₀).symm.trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ τ.hom) hv).trans (Category.assoc _ _ _))
  · refine h'.trans (Eq.symm ?_)
    refine (congrArg (lift · _ ≫ M'.source.act) hu').trans ?_
    refine (lift_discLoop_mul F.isAffineOpen F.isCoordinate hD' _ _ _).trans ?_
    rw [mul_inv_cancel_left]

end FramedPoint

end SatakeTheory.MainEquivalence

namespace CategoryTheory.IsPullback

variable {C : Type*} [Category* C] {T E E' F F' B B' Z Z' : C} {n : E' ⟶ E} {e : E ⟶ Z}
  {e' : E' ⟶ Z'} {r : Z' ⟶ Z} {t : E ⟶ F} {q : F ⟶ B} {a : Z ⟶ B} {t' : E' ⟶ F'} {q' : F' ⟶ B'}
  {b : Z' ⟶ B'}

/-- A map of pullbacks lies over the bases. -/
theorem comp_comp_comp_eq (hn : IsPullback n e' e r) (ht : IsPullback t e q a)
    (ht' : IsPullback t' e' q' b) {c : B' ⟶ B} (h : r ≫ a = b ≫ c) (y : T ⟶ E') :
    ((y ≫ n) ≫ t) ≫ q = ((y ≫ t') ≫ q') ≫ c := by
  simp only [Category.assoc, ht.w, ht'.w_assoc, hn.w_assoc, h]

/-- Points of a pullback with equal images under a map that undoes another. -/
theorem comp_eq_comp_of_forall (hn : IsPullback n e' e r) (ht : IsPullback t e q a)
    (ht' : IsPullback t' e' q' b) {V : C} {o : V ⟶ F'} {t₀ : V ⟶ F} {x : T ⟶ V} {m : E' ⟶ E}
    (ho : ∀ y : T ⟶ E', y ≫ t' = x ≫ o → y ≫ m ≫ t = x ≫ t₀) {y : T ⟶ E'}
    (h : y ≫ n ≫ t = x ≫ t₀) (hp : (y ≫ t') ≫ q' = (x ≫ o) ≫ q') (hm : m = n) :
    y ≫ t' = x ≫ o := by
  subst hm
  obtain ⟨y', hy, hy'⟩ := ht'.exists_lift (x ≫ o) (y ≫ e')
    (by rw [← hp, Category.assoc, Category.assoc, ht'.w])
  have e : y' ≫ m = y ≫ m := by
    refine ht.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, ho y' hy, h]
    · rw [Category.assoc, Category.assoc, hn.w, reassoc_of% hy']
  rw [← hn.hom_ext e hy', hy]

variable {V V' V'' D E₁ E'' F'' B'' Z'' : C} {m : E' ⟶ E} {m' : E'' ⟶ E} {n' : E'' ⟶ E'}
  {n'' : E'' ⟶ E₁} {e'' : E'' ⟶ Z''} {r' : Z'' ⟶ Z'} {t'' : E'' ⟶ F''} {q'' : F'' ⟶ B''}
  {b' : Z'' ⟶ B''} {c : B'' ⟶ B'} {o : V ⟶ F'} {o' : V' ⟶ F''} {o'' : V'' ⟶ F''} {t₀ : V ⟶ F}
  {t₁ : V' ⟶ F} {t₂ : V'' ⟶ F'} {t₃ : E₁ ⟶ F'} {s : V'' ⟶ D} {w : D ⟶ B''} {w' : D ⟶ B'}
  {x : T ⟶ V''} {u : T ⟶ V} {u' : T ⟶ V'} {y : T ⟶ E''}

/-- A map that undoes another, if one undoes the composite. -/
theorem comp_eq_comp_of_commSq (hn : IsPullback n e' e r) (ht : IsPullback t e q a)
    (ht' : IsPullback t' e' q' b) (hn' : IsPullback n' e'' e' r') (ht'' : IsPullback t'' e'' q'' b')
    (hr : CommSq r' b' b c) (hc : CommSq n'' n' t₃ t')
    (ho : ∀ (x : T ⟶ V) (y : T ⟶ E'), y ≫ t' = x ≫ o → y ≫ m ≫ t = x ≫ t₀) (hm : m = n)
    (ho' : ∀ (x : T ⟶ V') (y : T ⟶ E''), y ≫ t'' = x ≫ o' → y ≫ m' ≫ t = x ≫ t₁)
    (hm' : CommSq n' m' n (𝟙 E)) (h₁ : CommSq o'' s q'' w) (h₂ : CommSq t₂ s q' w')
    (hw : w ≫ c = w') (h₀ : CommSq u' u t₁ t₀) (hu : CommSq u x o t₂) (hu' : CommSq u' x o' o'')
    (hy : y ≫ t'' = x ≫ o'') :
    y ≫ n'' ≫ t₃ = x ≫ t₂ := by
  subst hm
  rw [← hu.w, hc.w, ← Category.assoc]
  refine comp_eq_comp_of_forall hn ht ht' (ho u) ?_ ?_ rfl
  · rw [← h₀.w, ← ho' u' y (hy.trans hu'.w.symm), Category.assoc, hm'.w_assoc, Category.id_comp]
  · rw [hn'.comp_comp_comp_eq ht' ht'' hr.w, hy, hu.w]
    simp only [Category.assoc, h₁.w_assoc, h₂.w, hw]

end CategoryTheory.IsPullback

namespace MainEquivalence.PartialBundle

open SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} {P Q : BunPoint X (hopfGroup k H)}
  {f : S ⟶ P.algebra} {g : S ⟶ Q.algebra} {β : restriction (p := p) v P f ⟶ restriction v Q g}
  {J : Type u} [Fintype J] {F : J → FramedPoint P} {l : J → LoopGroup k H Q.algebra}

/-- **The loops of an arrow relative to another**: the second bundle has framed points, and at these
the loops of arrows from it are those of the composites, less the given ones. -/
theorem HasLoops.exists_framedPoints (hl : HasLoops β F l) :
    ∃ K : J → FramedPoint Q, (∀ j, (K j).point = testHom β.map ≫ (F j).point) ∧
      ∀ {W : BunPoint X (hopfGroup k H)} {h : S ⟶ W.algebra}
        (γ : restriction v Q g ⟶ restriction v W h) {l' : J → LoopGroup k H W.algebra},
        HasLoops (β ≫ γ) F l' → HasLoops γ K fun j =>
          ((DiscChange.ofUnit (S := W.algebra) γ.map 1).loops H (l j))⁻¹ * l' j := by
  obtain ⟨o, ho, hc⟩ := hl
  choose τ hτ using fun j => FramedPoint.hasClass_loopTorsorClass_iff_isMoved.1 (hc j)
  refine ⟨fun j => (F j).atSource _ (τ j), fun _ => rfl, fun {W h} γ {l'} hl' => ?_⟩
  obtain ⟨o', ho', hc'⟩ := hl'
  obtain ⟨a, ha, ha'⟩ := FramedPoint.exists_mapOver_hasClass
    (M := (⟨_, _, o⟩ : Modification _ _ P.torsor)) (M' := (⟨_, _, o'⟩ : Modification _ _ P.torsor))
    (f := γ.map) rfl
  refine ⟨a, fun {T} x y hxy => ?_, fun j => ha (hτ j) (hc' j)⟩
  obtain ⟨u, u', h₀, hu, hu'⟩ := ha' x
  have hc : CommSq γ.torsor.hom γ.torsor.hom (Q.torsor.pullbackFst _) (Q.torsor.pullbackFst _) :=
    ⟨rfl⟩
  have hm : CommSq γ.torsor.hom (β ≫ γ).torsor.hom β.torsor.hom (𝟙 _) :=
    ⟨(comp_torsor_hom β γ).symm.trans (Category.comp_id _).symm⟩
  have hr := CommSq.mk (familyPullbackMap_toCurve (p := p) v γ.map γ.base_map)
  have h₀ : CommSq u' u _ _ := ⟨h₀⟩
  have hu : CommSq u x _ _ := ⟨hu⟩
  have hu' : CommSq u' x _ _ := ⟨hu'⟩
  exact IsPullback.comp_eq_comp_of_commSq
    (E' := (Q.torsor.pullback (familyPullbackToCurve v g)).tot)
    β.torsor.isPullback (P.torsor.isPullback_pullbackFst _) (Q.torsor.isPullback_pullbackFst _)
    γ.torsor.isPullback (W.torsor.isPullback_pullbackFst _) hr hc (@ho T) rfl (@ho' T) hm
    ⟨a.isPullback.w⟩ ⟨(Q.torsor.isPullback_pullbackFst _).w⟩ rfl h₀ hu hu' hxy

end MainEquivalence.PartialBundle

end
