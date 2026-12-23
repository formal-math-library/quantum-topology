import Canon.Lemmas.MainEquivalence.Exchange.CommonPart
import Canon.Lemmas.MainEquivalence.Exchange.MovedSections
import Canon.Lemmas.MainEquivalence.Exchange.PartialClass

/-!
# Modifications of bundles that agree off a point

A loop at a point `x` of a curve changes a bundle into another one that is the same off `x`. Two
modifications of these bundles at a point `y` off `x`, with the same class in the affine
Grassmannian, are then the same off `x`.

## Main results

* `SatakeTheory.MainEquivalence.exists_mapOver_off`: **the modifications agree off `x`.**
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral SatakeTheory.OpenWindow Opposite
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.PointFibre (puncture allPunctured)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.MainEquivalence

open AlgebraicGeometry.SchemeTorsor (MapOver)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {C : DiscCover X} {P : OffPoint (hopfGroup k H) C}
  (E : Glueing P) {A : CommAlgCat.{u} k} (f : P.algebra ⟶ A)
  (g : C.meet.obj (op A) ⟶ hopfGroup k H) (Q : Glueing ((P.push f).move g))
  {B A' : CommAlgCat.{u} k} {j : P.algebra ⟶ B} {f' : B ⟶ A'} {τ : A ⟶ A'} (w : j ≫ f' = f ≫ τ)
  {y : testScheme P.algebra ⟶ X} (σ : PointSection E.toBun y) {V : X.left.Opens} {s : Γ(X.left, V)}
  (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s) (hy : ⊤ ≤ y.left ⁻¹ᵁ V)
  (hy' : ⊤ ≤ (testHom f ≫ y).left ⁻¹ᵁ V) {σ' : PointSection Q.toBun (testHom f ≫ y)}
  {s₁ : testScheme (functionsFunctor.obj (pointDisc (testHom f ≫ y))) ⟶ (P.push f).torsor.tot}
  (h₁ : s₁ ≫ P.torsor.pullbackFst (C.off.map f.op) ≫ E.off.hom =
    functionsTestHom X (PointSection.discMap f rfl) ≫ σ.hom)
  (h₁' : s₁ ≫ Q.off.hom = σ'.hom) {S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme B)}
  (a : MapOver (graphsComplementι (paramTuple (fun _ : PUnit.{u + 1} => y) j.hom))
    (E.torsor.pullback (offToBase (fun _ => y) j.hom)) S)
  {u : testScheme (functionsFunctor.obj (pointDisc (testHom τ ≫ testHom f ≫ y))) ⟶
    C.off.obj (op A')} (hu : u ≫ C.offMap.app (op A') = pointDiscι _)

include h₁ h₁' hu in
/-- **Modifications with one class agree off the other point**, compatibly with the common part of
the bundles. -/
theorem exists_mapOver_off {S' : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A')}
    (a' : MapOver (graphsComplementι (paramTuple (fun _ : PUnit.{u + 1} => testHom f ≫ y) τ.hom))
      (Q.torsor.pullback (offToBase (fun _ => testHom f ≫ y) τ.hom)) S')
    (hc : σ'.modificationClass (fun _ => rfl) hV hs hy' ⟨τ.hom, S', a'⟩ =
      (torsorGrassmannian (hopfGroup k H)).map f'
        (σ.modificationClass (fun _ => rfl) hV hs hy ⟨j.hom, S, a⟩)) :
    ∃ m : MapOver (C.offMap.app (op A'))
        ((S.pullback (C.offMap.app (op B))).pullback (C.off.map f'.op)) S',
      ∀ {T : Over (Spec (CommRingCat.of k))} (n : T ⟶ ((S.pullback _).pullback _).tot)
        (q : T ⟶ (E.torsor.pullback (offToBase (fun _ => y) j.hom)).tot)
        (p : T ⟶ (P.push f).torsor.tot)
        (q' : T ⟶ (Q.torsor.pullback (offToBase (fun _ => testHom f ≫ y) τ.hom)).tot),
        n ≫ (S.pullback _).pullbackFst _ ≫ S.pullbackFst _ = q ≫ a.hom →
        q ≫ E.torsor.pullbackFst _ = p ≫ P.torsor.pullbackFst _ ≫ E.off.hom →
        q' ≫ Q.torsor.pullbackFst _ = p ≫ Q.off.hom →
        q ≫ (E.torsor.pullback _).proj = q' ≫ (Q.torsor.pullback _).proj ≫
          graphsComplementMap (testHom f') _ _ (paramTuple_eq_comp f w) →
        n ≫ ((S.pullback _).pullback _).proj ≫ C.offMap.app (op A') =
          q' ≫ (Q.torsor.pullback _).proj ≫ graphsComplementι _ →
        n ≫ m.hom = q' ≫ a'.hom := by
  let z : PUnit.{u + 1} → (testScheme A' ⟶ X) := paramTuple (fun _ => testHom f ≫ y) τ.hom
  obtain ⟨W, r, r', hW⟩ : ∃ (W : Over (Spec (CommRingCat.of k))) (r : W ⟶ graphsComplement z)
      (r' : W ⟶ C.off.obj (op A')), IsPullback r r' (graphsComplementι z) (C.offMap.app (op A')) :=
    ⟨_, _, _, .of_hasPullback _ _⟩
  obtain ⟨b, b', hb, hb'⟩ := exists_commonTorsor E f g Q w a a' hW.w
  have h : ∃ m : MapOver (C.offMap.app (op A'))
      ((S.pullback (C.offMap.app (op B))).pullback (C.off.map f'.op)) S',
      b.hom ≫ m.hom = b'.hom := by
    have := (C.hasGlueCharts (op A')).1
    let y₂ := testHom τ ≫ testHom f ≫ y
    have hz : ∀ i, z i = y₂ := fun _ => rfl
    have hB := isPullback_pointBand hz
    let β := functionsTestHom X (puncture (pointDisc y₂))
    let δ := functionsTestHom X (PointSection.discMap τ (rfl : y₂ = testHom τ ≫ testHom f ≫ y))
    let v := hW.lift (pointBand hz) (β ≫ u) (by rw [hB.w, Category.assoc, hu])
    have hv : v ≫ r = pointBand hz := hW.lift_fst _ _ _
    have hv' : v ≫ r' = β ≫ u := hW.lift_snd _ _ _
    have hσ' : σ'.hom ≫ Q.torsor.proj = pointDiscι (testHom f ≫ y) :=
      discToCurve_eq σ'.isDiscToCurve (isDiscToCurve_pointDiscι _)
    have hδ : δ ≫ s₁ ≫ (P.push f).torsor.proj = u ≫ C.off.map τ.op := by
      rw [← cancel_mono (C.offMap.app (op A)), Category.assoc u, off_map_comp_offMap,
        ← Category.assoc u, hu]
      refine Eq.trans ?_ (PointSection.discMap_comp τ rfl (isDiscToCurve_pointDiscι _)
        (isDiscToCurve_pointDiscι _))
      rw [← hσ', ← h₁', Category.assoc, Category.assoc, Category.assoc]
      exact congrArg (fun p => δ ≫ s₁ ≫ p) Q.off.isPullback.w.symm
    let t := (P.torsor.isPullback_pullbackFst (r' ≫ C.off.map (f ≫ τ).op)).lift
      (β ≫ δ ≫ s₁ ≫ P.torsor.pullbackFst _) v (by
        rw [Category.assoc, Category.assoc, Category.assoc, (P.torsor.isPullback_pullbackFst _).w,
          op_comp, Functor.map_comp, reassoc_of% hv', ← reassoc_of% hδ])
    have ht : t ≫ P.torsor.pullbackFst _ = β ≫ δ ≫ s₁ ≫ P.torsor.pullbackFst _ :=
      IsPullback.lift_fst _ _ _ _
    have ht' : t ≫ (P.torsor.pullback _).proj = v := IsPullback.lift_snd _ _ _ _
    have hz' : y₂ = testHom f' ≫ movedPoint (P := E.toBun) y j.hom :=
      paramTuple_eq_comp (I := PUnit.{u + 1}) (y := fun _ => y) f w ⟨⟩
    let q := functionsTestHom X (discMapOff f' hz') ≫ PointSection.bandSection (P := E.toBun)
      (x := y) (y := fun _ : PUnit.{u + 1} => y) (A := B) (fun _ => rfl) σ j.hom
    let q' := PointSection.bandSection (P := Q.toBun) (x := testHom f ≫ y)
      (y := fun _ : PUnit.{u + 1} => testHom f ≫ y) (A := A') (fun _ => rfl) σ' τ.hom
    have h₂ := hb t q (by
      refine (PointSection.discMapOff_bandSection_fst _ σ hz' (PointSection.discMap f rfl)
        (PointSection.discMap τ rfl) w).trans ?_
      rw [← h₁, reassoc_of% ht]) (by
      refine (PointSection.discMapOff_bandSection_proj _ σ hz' hz (paramTuple_eq_comp f w)).trans ?_
      rw [reassoc_of% ht', reassoc_of% hv]
      rfl)
    have h₃ := hb' t (β ≫ δ ≫ s₁) q' (by rw [ht, Category.assoc, Category.assoc]) (by
      refine (PointSection.bandSection_fst _ σ' τ.hom).trans ?_
      rw [← h₁', Category.assoc, Category.assoc]
      rfl) (by
      refine (PointSection.bandSection_proj _ σ' τ.hom).trans ?_
      rw [reassoc_of% ht', hv])
    have hN : (t ≫ b.hom) ≫ ((S.pullback (C.offMap.app (op B))).pullback (C.off.map f'.op)).proj =
        β ≫ u := by
      rw [Category.assoc, b.isPullback.w, reassoc_of% ht', hv']
    have hD : IsDiscIn V (pointDisc y₂) := isDiscIn_pointDisc fun _ _ => hy' trivial
    have e := PointSection.seriesClass_ofPart (P := E.toBun) (x := y)
      (y := fun _ : PUnit.{u + 1} => y) (A := B) (fun _ => rfl) σ hV hs hy ⟨j.hom, S, a⟩ hz' hD
      ((MapOver.ofPullback (S.pullback (C.offMap.app (op B))) (C.off.map f'.op)).comp
        (.ofPullback S _)) (u := u) (by rw [off_map_comp_offMap, ← Category.assoc, hu])
      (t := t ≫ b.hom) hN (h₂.trans (Category.assoc _ _ _))
    refine TrivialisedTorsor.exists_mapOver_of_toClass_ofPart_eq hu hW b b' (t := t)
      (exists_pointCharts hz (isDiscToCurve_pointDiscι y₂)).1 hB (by rw [reassoc_of% ht', hv])
      (by rw [reassoc_of% ht', hv']) hN (by
        rw [Category.assoc, b'.isPullback.w, reassoc_of% ht', reassoc_of% hv, hB.w]) ?_
    have e' (p) (hp : p = t ≫ b'.hom) (hp') : seriesClass hV hs hD
        (TrivialisedTorsor.ofPart S' (pointDiscι y₂) β p hp').toClass =
        seriesClass hV hs hD (TrivialisedTorsor.ofPart S' (pointDiscι y₂) β (t ≫ b'.hom)
          (hp ▸ hp')).toClass := by
      subst hp
      rfl
    exact (bijective_seriesClass hV hs hD).1 (e.trans (hc.symm.trans (e' _ h₃.symm _)))
  obtain ⟨m, hm⟩ := h
  refine ⟨m, fun {T} n q p q' h₁ h₂ h₃ h₄ h₅ => ?_⟩
  let t := hW.lift (q' ≫ (Q.torsor.pullback _).proj) (n ≫ ((S.pullback _).pullback _).proj)
    ((Category.assoc _ _ _).trans (h₅.symm.trans (Category.assoc _ _ _).symm))
  have ht : t ≫ r = q' ≫ (Q.torsor.pullback _).proj := hW.lift_fst _ _ _
  have ht' : t ≫ r' = n ≫ ((S.pullback _).pullback _).proj := hW.lift_snd _ _ _
  have hp : p ≫ (P.push f).torsor.proj = t ≫ r' ≫ C.off.map τ.op := by
    rw [← cancel_mono (C.offMap.app (op A))]
    refine (Category.assoc _ _ _).trans ((congrArg (p ≫ ·) Q.off.isPullback.w.symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Q.torsor.proj) h₃.symm).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (q' ≫ ·)
      (Q.torsor.isPullback_pullbackFst _).w).trans ?_)
    rw [Category.assoc, Category.assoc, off_map_comp_offMap, ← Category.assoc r', ← hW.w,
      Category.assoc, ← Category.assoc t, ht, Category.assoc]
    rfl
  let s := (P.torsor.isPullback_pullbackFst (r' ≫ C.off.map (f ≫ τ).op)).lift
    (p ≫ P.torsor.pullbackFst _) t (by
      rw [Category.assoc, (P.torsor.isPullback_pullbackFst _).w, reassoc_of% hp, op_comp,
        Functor.map_comp])
  have hs₁ : s ≫ P.torsor.pullbackFst _ = p ≫ P.torsor.pullbackFst _ := IsPullback.lift_fst _ _ _ _
  have hs₂ : s ≫ (P.torsor.pullback _).proj = t := IsPullback.lift_snd _ _ _ _
  have hn : s ≫ b.hom = n := by
    refine ((MapOver.ofPullback (S.pullback (C.offMap.app (op B))) (C.off.map f'.op)).comp
      (.ofPullback S _)).isPullback.hom_ext ((hb s q ?_ ?_).trans h₁.symm) ?_
    · rw [h₂, ← Category.assoc, ← hs₁, Category.assoc]
    · rw [h₄, reassoc_of% hs₂, reassoc_of% ht]
    · rw [Category.assoc, b.isPullback.w, reassoc_of% hs₂, ht']
  rw [← hn, Category.assoc, hm]
  exact hb' s p q' hs₁.symm h₃ (by rw [reassoc_of% hs₂, ht])

end SatakeTheory.MainEquivalence

end
