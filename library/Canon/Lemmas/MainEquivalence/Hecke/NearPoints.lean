import Canon.Lemmas.SatakeTheory.LocalHecke.DiscToComplement
import Canon.MainEquivalence.FramedPoint

/-!
# Torsors near several points of a curve

Consider points of a curve over an algebra whose graphs do not meet.  The disc at one of them lies
off the graphs of the others.  So the part of the curve off the others is covered by its part off
all points and this disc.  Hence torsors and their maps can be changed at one point after the other.

## Main results

* `SatakeTheory.MainEquivalence.exists_chartsOff`: the covering.
* `SatakeTheory.MainEquivalence.exists_mapOver_of_discs`: maps of torsors that extend to discs.
* `SatakeTheory.MainEquivalence.exists_changed_at`: a torsor with a given class at one point.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (MapOver)
open BeilinsonDrinfeldGrassmannian (HasGlueCharts isPullback_of_preimage)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.PointFibre (puncture allPunctured)

namespace SatakeTheory.MainEquivalence

section Glue

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {Y Y₀ U D E : Over (Spec (CommRingCat.of k))} {j : U ⟶ Y} {i : D ⟶ Y} {u : E ⟶ U} {w : E ⟶ D}
  {f : Y ⟶ Y₀} {fU : U ⟶ Y₀} {fD : D ⟶ Y₀} {Q : SchemeTorsor (hopfGroup k H) U}
  {N : SchemeTorsor (hopfGroup k H) Y} {N₀ : SchemeTorsor (hopfGroup k H) Y₀}
  {q : TrivialisedTorsor (hopfGroup k H) w}

/-- Maps of torsors on two charts glue when they agree at one point of the torsors over the common
part. -/
theorem exists_mapOver_of_point (h : HasGlueCharts j i) (hE : IsPullback u w j i) {t : E ⟶ Q.tot}
    (ht : t ≫ Q.proj = u) (a : MapOver j Q N) (d : MapOver i q.torsor N)
    (had : t ≫ a.hom = q.triv ≫ d.hom) (hU : j ≫ f = fU) (hD : i ≫ f = fD) (a₀ : MapOver fU Q N₀)
    (d₀ : MapOver fD q.torsor N₀) (h₀ : t ≫ a₀.hom = q.triv ≫ d₀.hom) :
    ∃ m : MapOver f N N₀, a.hom ≫ m.hom = a₀.hom := by
  have key {Z : Over (Spec (CommRingCat.of k))} {S : SchemeTorsor (hopfGroup k H) Z} {l : U ⟶ Z}
      {l' : D ⟶ Z} (b : MapOver l Q S) (b' : MapOver l' q.torsor S)
      (hb : t ≫ b.hom = q.triv ≫ b'.hom) : (Q.ofPoint t ht).hom ≫ b.hom =
        (q.torsor.ofPoint q.triv q.triv_proj).hom ≫ b'.hom :=
    S.eq_of_unit_comp_eq (m := (Q.ofPoint t ht).comp b)
      (m' := (q.torsor.ofPoint q.triv q.triv_proj).comp b')
      ((TrivialisedTorsor.unit_comp_ofPoint ht b).trans
        (hb.trans (TrivialisedTorsor.unit_comp_ofPoint q.triv_proj b').symm))
  obtain ⟨m, hm, -⟩ := h.exists_mapOver hE _ _ a d (key a d had) hU hD a₀ d₀ (key a₀ d₀ h₀)
  exact ⟨m, hm⟩

end Glue

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- The disc at a point lies off the graphs of points apart from it. -/
theorem exists_discOff {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X} {J : Type u} [Fintype J]
    {y : J → (testScheme R ⟶ X)}
    (h : ∀ l, LiesOffGraphs (fun _ : PUnit.{1} => x.left) (𝟙 _) (y l).left) :
    ∃ b : testScheme (functionsFunctor.obj (pointDisc x)) ⟶ graphsComplement y,
      b ≫ graphsComplementι y = pointDiscι x := by
  classical
  let D : PuncturedDiscData X := ⟨R, insert x (Finset.univ.image y), Finset.univ.image y,
    Finset.subset_insert _ _⟩
  have hid (z : testScheme R ⟶ X) : testHom (𝟙 R) ≫ z = z := by
    rw [PuncturedDiscData.testHom_id, Category.id_comp]
  obtain ⟨g, hg⟩ := exists_discToComplement y D (𝟙 R) fun j => by
    rw [hid]
    exact Finset.mem_image_of_mem y (Finset.mem_univ j)
  let f : D ⟶ pointDisc x :=
    { map := 𝟙 R
      exists_eq := fun q hq => ⟨x, Finset.mem_insert_self _ _,
        (hid x).trans (Finset.mem_singleton.1 hq).symm⟩
      mem_punctured := fun p hp => Or.inr (by
        obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hp
        rw [hid]
        exact fun t q e => h l t PUnit.unit (e.trans (congrArg (fun z : testScheme R ⟶ X =>
          (testScheme R).left.fromSpecResidueField t ≫ 𝟙 _ ≫ z.left)
            (Finset.mem_singleton.1 q.2)))) }
  refine ⟨functionsTestHom X f ≫ g, ?_⟩
  have e := hg.functionsTestHom_comp f
  rw [Category.comp_id] at e
  exact (Category.assoc _ _ _).trans (discToCurve_eq e (isDiscToCurve_pointDiscι x))

/-- **The curve off some points is covered by its part off one more point and the disc there.** -/
theorem exists_chartsOff {R : CommAlgCat.{u} k} {J : Type u} [Fintype J]
    (y : Option J → (testScheme R ⟶ X))
    (h : ∀ l, LiesOffGraphs (fun _ : PUnit.{1} => (y none).left) (𝟙 _) (y (some l)).left) :
    ∃ (b : testScheme (functionsFunctor.obj (pointDisc (y none))) ⟶ graphsComplement (y ∘ some))
      (w : testScheme (functionsFunctor.obj (allPunctured (pointDisc (y none)))) ⟶
        graphsComplement y),
      b ≫ graphsComplementι (y ∘ some) = pointDiscι (y none) ∧
        HasGlueCharts (graphsComplementRelabel some y) b ∧
        IsPullback w (functionsTestHom X (puncture (pointDisc (y none))))
          (graphsComplementRelabel some y) b := by
  obtain ⟨b, hb⟩ := exists_discOff (y := y ∘ some) h
  let n : PUnit.{u + 1} → Option J := fun _ => none
  have hy (i) : (y ∘ n) i = y none := rfl
  have hU : IsPullback (graphsComplementRelabel n y) (graphsComplementRelabel some y)
      (graphsComplementι (y ∘ n)) (graphsComplementι (y ∘ some)) := by
    have : IsOpenImmersion (graphsComplementRelabel some y).left := by
      have : IsOpenImmersion ((graphsComplementRelabel some y).left ≫
          (graphsComplementι (y ∘ some)).left) := by
        rw [← Over.comp_left, graphsComplementRelabel_ι]
        infer_instance
      exact IsOpenImmersion.of_comp _ (graphsComplementι (y ∘ some)).left
    refine (isPullback_of_preimage ?_ fun z p hp => ?_).flip
    · rw [graphsComplementRelabel_ι, graphsComplementRelabel_ι]
    · have e : p.1 = z.1 := hp
      have h₁ : z.1 ∈ graphsComplementOpens (y ∘ n) := e ▸ p.2
      have hz : z.1 ∈ graphsComplementOpens y := by
        rw [mem_graphsComplementOpens] at h₁ ⊢
        rintro (_ | l)
        · exact h₁ PUnit.unit
        · exact (mem_graphsComplementOpens _ _).1 z.2 l
      refine ⟨⟨z.1, hz⟩, (graphsComplementι (y ∘ some)).left.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, graphsComplementRelabel_ι]
      rfl
  have hD : IsPullback (𝟙 _) b (pointDiscι (y none)) (graphsComplementι (y ∘ some)) :=
    .of_horiz_isIso_mono ⟨by rw [Category.id_comp, hb]⟩
  have hw := isPullback_pointBand hy
  have e : functionsTestHom X (puncture (pointDisc (y none))) ≫ b ≫ graphsComplementι (y ∘ some) =
    functionsTestHom X (puncture (pointDisc (y none))) ≫ pointDiscι (y none) := congrArg (_ ≫ ·) hb
  refine ⟨b, hU.lift (pointBand hy) (functionsTestHom X (puncture (pointDisc (y none))) ≫ b)
    (hw.w.trans (e.symm.trans (Category.assoc _ _ _).symm)), hb,
    (exists_pointCharts hy (isDiscToCurve_pointDiscι _)).1.of_isPullback hU hD,
    IsPullback.of_right ?_ (hU.lift_snd _ _ _) hU⟩
  rw [hU.lift_fst, hb]
  exact hw

section Torsors

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {R : CommAlgCat.{u} k} {J : Type u} [Fintype J]
  {S S' : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)}

/-- A map of torsors off some points extends over one of them when it does so on the disc. -/
theorem exists_mapOver_some {y : Option J → (testScheme R ⟶ X)}
    (h : ∀ l, LiesOffGraphs (fun _ : PUnit.{1} => (y none).left) (𝟙 _) (y (some l)).left)
    (m : MapOver (graphsComplementι y) (S.pullback (graphsComplementι y)) S')
    {q : TrivialisedTorsor (hopfGroup k H) (functionsTestHom X (puncture (pointDisc (y none))))}
    (s : MapOver (pointDiscι (y none)) q.torsor S) (s' : MapOver (pointDiscι (y none)) q.torsor S')
    {t : testScheme (functionsFunctor.obj (allPunctured (pointDisc (y none)))) ⟶
      (S.pullback (graphsComplementι y)).tot}
    (ht : t ≫ S.pullbackFst (graphsComplementι y) = q.triv ≫ s.hom)
    (ht' : t ≫ m.hom = q.triv ≫ s'.hom) :
    ∃ m' : MapOver (graphsComplementι (y ∘ some)) (S.pullback (graphsComplementι (y ∘ some))) S',
      ∀ {T : Over (Spec (CommRingCat.of k))} (p : T ⟶ (S.pullback (graphsComplementι y)).tot)
        (p' : T ⟶ (S.pullback (graphsComplementι (y ∘ some))).tot),
        p' ≫ S.pullbackFst _ = p ≫ S.pullbackFst _ → p' ≫ m'.hom = p ≫ m.hom := by
  obtain ⟨b, w, hb, hc, hE⟩ := exists_chartsOff y h
  let N := S.pullback (graphsComplementι (y ∘ some))
  let r : MapOver (graphsComplementι (y ∘ some)) N S := .ofPullback _ _
  let a : MapOver (graphsComplementRelabel some y) (S.pullback (graphsComplementι y)) N :=
    r.lift (.ofPullback _ _) _ (graphsComplementRelabel_ι some y)
  let d : MapOver b q.torsor N := r.lift s b hb
  have ha : a.hom ≫ r.hom = S.pullbackFst (graphsComplementι y) := MapOver.lift_hom_fst _ _ _ _
  have hd : d.hom ≫ r.hom = s.hom := MapOver.lift_hom_fst _ _ _ _
  have := r.isPullback.mono_fst_of_mono
  have htd : t ≫ a.hom = q.triv ≫ d.hom := by
    rw [← cancel_mono r.hom, Category.assoc, Category.assoc, ha, hd, ht]
  have hw : t ≫ (S.pullback (graphsComplementι y)).proj = w := by
    have := hc.1
    have : Mono (graphsComplementRelabel some y) :=
      have : Mono (graphsComplementRelabel some y).left := inferInstance
      Over.mono_of_mono_left _
    rw [← cancel_mono (graphsComplementRelabel some y), hE.w, Category.assoc, ← a.isPullback.w,
      ← Category.assoc, htd, Category.assoc, d.isPullback.w, ← Category.assoc, q.triv_proj]
  obtain ⟨m', hm⟩ := exists_mapOver_of_point hc hE hw a d htd (graphsComplementRelabel_ι some y) hb
    m s' ht'
  refine ⟨m', fun p p' hp => ?_⟩
  have e : p' = p ≫ a.hom := by
    rw [← cancel_mono r.hom, Category.assoc, ha]
    exact hp
  exact (congrArg (· ≫ m'.hom) e).trans ((Category.assoc _ _ _).trans (congrArg (p ≫ ·) hm))

variable {I : Type u} [Fintype I] {x : I → (testScheme R ⟶ X)}
  {Q : SchemeTorsor (hopfGroup k H) (graphsComplement x)} (hx : AreApart x)

include hx in
/-- **A map of torsors off some points** that extends to the discs at some of them extends over
these points. -/
theorem exists_mapOver_of_discs (a : MapOver (graphsComplementι x) Q S)
    (a' : MapOver (graphsComplementι x) Q S') (j : J → I)
    (h : ∀ i ∉ Set.range j, ∃ (q : TrivialisedTorsor (hopfGroup k H)
        (functionsTestHom X (puncture (pointDisc (x i)))))
      (s : MapOver (pointDiscι (x i)) q.torsor S) (s' : MapOver (pointDiscι (x i)) q.torsor S')
      (t : testScheme (functionsFunctor.obj (allPunctured (pointDisc (x i)))) ⟶ Q.tot),
      q.triv ≫ s.hom = t ≫ a.hom ∧ q.triv ≫ s'.hom = t ≫ a'.hom) :
    ∃ m : MapOver (graphsComplementι (x ∘ j)) (S.pullback (graphsComplementι (x ∘ j))) S',
      ∀ {T : Over (Spec (CommRingCat.of k))} (p : T ⟶ Q.tot)
        (q : T ⟶ (S.pullback (graphsComplementι (x ∘ j))).tot),
        q ≫ S.pullbackFst (graphsComplementι (x ∘ j)) = p ≫ a.hom → q ≫ m.hom = p ≫ a'.hom := by
  induction hn : (Set.range j)ᶜ.ncard generalizing J with
  | zero =>
    have hj : Function.Surjective j := by
      rw [Set.ncard_eq_zero, Set.compl_empty_iff] at hn
      exact Set.range_eq_univ.1 hn
    let e := a.lift (.ofPullback S (graphsComplementι (x ∘ j))) (graphsComplementUnlabel j hj x)
      (graphsComplementUnlabel_ι j hj x)
    refine ⟨e.compOver a' (graphsComplementUnlabel_ι j hj x), fun p q h => ?_⟩
    have := a.isPullback.mono_fst_of_mono
    have hp : q ≫ e.hom = p := by
      rw [← cancel_mono a.hom, Category.assoc, MapOver.lift_hom_fst]
      exact h
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a'.hom) hp)
  | succ n ih =>
    obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero (hn.trans_ne n.succ_ne_zero)
    let j' (l : Option J) : I := l.elim i j
    have hj' : (Set.range j')ᶜ = (Set.range j)ᶜ \ {i} := by
      ext l
      simp [j', Option.exists, not_or, and_comm, eq_comm]
    obtain ⟨m', hm'⟩ := ih j' (fun l hl => h l (hj'.le hl).1) (by
      rw [hj', Set.ncard_sdiff_singleton_of_mem hi, hn, Nat.add_sub_cancel])
    obtain ⟨q, s, s', t, hs, hs'⟩ := h i hi
    let ρ : MapOver (graphsComplementRelabel j' x) Q (S.pullback (graphsComplementι (x ∘ j'))) :=
      (MapOver.ofPullback S (graphsComplementι (x ∘ j'))).lift a _ (graphsComplementRelabel_ι j' x)
    have hρ {T : Over (Spec (CommRingCat.of k))} (p : T ⟶ Q.tot) :
        (p ≫ ρ.hom) ≫ S.pullbackFst (graphsComplementι (x ∘ j')) = p ≫ a.hom := by
      rw [Category.assoc]
      exact congrArg (p ≫ ·) (MapOver.lift_hom_fst _ _ _ _)
    obtain ⟨m, hm⟩ := exists_mapOver_some (y := x ∘ j') (fun l => hx fun e => hi ⟨l, e.symm⟩) m'
      s s' (t := t ≫ ρ.hom) ((hρ t).trans hs.symm) ((hm' t (t ≫ ρ.hom) (hρ t)).trans hs'.symm)
    exact ⟨m, fun p q h => (hm (p ≫ ρ.hom) q (h.trans (hρ p).symm)).trans
      (hm' p (p ≫ ρ.hom) (hρ p))⟩

include hx in
/-- **A torsor can be changed at one point**: it gets any class there and stays the same on the
discs at the other points. -/
theorem exists_changed_at (a : MapOver (graphsComplementι x) Q S) (i : I)
    {t : testScheme (functionsFunctor.obj (allPunctured (pointDisc (x i)))) ⟶ Q.tot}
    (ht : (t ≫ Q.proj) ≫ graphsComplementι x =
      functionsTestHom X (puncture (pointDisc (x i))) ≫ pointDiscι (x i))
    (c : TrivialisedTorsor.Class (hopfGroup k H)
      (functionsTestHom X (puncture (pointDisc (x i))))) :
    ∃ (S' : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R))
      (a' : MapOver (graphsComplementι x) Q S'),
      (∃ (q : TrivialisedTorsor (hopfGroup k H) (functionsTestHom X (puncture (pointDisc (x i)))))
        (s : MapOver (pointDiscι (x i)) q.torsor S'),
        q.triv ≫ s.hom = t ≫ a'.hom ∧ q.toClass = c) ∧
      ∀ l ≠ i, ∀ (q : TrivialisedTorsor (hopfGroup k H)
          (functionsTestHom X (puncture (pointDisc (x l)))))
        (s : MapOver (pointDiscι (x l)) q.torsor S)
        (t : testScheme (functionsFunctor.obj (allPunctured (pointDisc (x l)))) ⟶ Q.tot),
        q.triv ≫ s.hom = t ≫ a.hom → ∃ s' : MapOver (pointDiscι (x l)) q.torsor S',
          q.triv ≫ s'.hom = t ≫ a'.hom := by
  let n (_ : PUnit.{u + 1}) : I := i
  have hy (l) : (x ∘ n) l = x i := rfl
  let r : MapOver (graphsComplementι (x ∘ n)) (S.pullback (graphsComplementι (x ∘ n))) S :=
    .ofPullback _ _
  have := r.isPullback.mono_fst_of_mono
  let ρ := r.lift a (graphsComplementRelabel n x) (graphsComplementRelabel_ι n x)
  have hρ : ρ.hom ≫ r.hom = a.hom := MapOver.lift_hom_fst _ _ _ _
  have hE := isPullback_pointBand hy
  have ht₀ : (t ≫ ρ.hom) ≫ (S.pullback (graphsComplementι (x ∘ n))).proj = pointBand hy := by
    refine graphsComplement.hom_ext (Eq.trans ?_ (ht.trans hE.w.symm))
    rw [Category.assoc, Category.assoc, ← Category.assoc ρ.hom, ρ.isPullback.w, Category.assoc,
      graphsComplementRelabel_ι, Category.assoc]
  have : CompactSpace (X ⊗ testScheme R).left := by
    have : CompactSpace (testScheme R).left := inferInstanceAs (CompactSpace (Spec (.of R)))
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd X.hom (testScheme R).hom)
  obtain ⟨S', a₁, h₁⟩ := TrivialisedTorsor.exists_toClass_ofPart_eq
    (exists_pointCharts hy (isDiscToCurve_pointDiscι (x i))).1 hE ht₀ c
  refine ⟨S', ρ.compOver a₁ (graphsComplementRelabel_ι n x), ⟨_, .ofPullback _ _, ?_, h₁⟩,
    fun l hl q s t h => ?_⟩
  · exact (IsPullback.lift_fst _ _ _ _).trans (Category.assoc _ _ _)
  · obtain ⟨b, hb⟩ := exists_discOff (x := x l) (y := x ∘ n) fun _ => hx hl
    have e : q.triv ≫ (r.lift s b hb).hom = t ≫ ρ.hom := by
      rw [← cancel_mono r.hom, Category.assoc, Category.assoc, MapOver.lift_hom_fst, hρ, h]
    exact ⟨(r.lift s b hb).compOver a₁ hb, (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ a₁.hom) e).trans (Category.assoc _ _ _))⟩

end Torsors

end SatakeTheory.MainEquivalence

end
