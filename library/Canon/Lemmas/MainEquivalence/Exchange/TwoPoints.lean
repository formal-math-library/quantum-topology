import Canon.Lemmas.MainEquivalence.Exchange.DisjointDiscs
import Canon.Lemmas.MainEquivalence.Exchange.OffModifications

/-!
# Changes of bundles at two points

Let a bundle on a curve have sections on the discs at a rational point `x` and at a moving point `y`
off `x`. A loop at `x` changes it into another bundle. The modifications of this bundle at `y` are
those of the first one, changed by the loop: changes at different points of a curve commute.

## Main results

* `SatakeTheory.MainEquivalence.exists_glueing_of_off`: one modification, changed by the loop.
* `SatakeTheory.MainEquivalence.exists_modification_glueing`: **changes at two points.**
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral SatakeTheory.OpenWindow Opposite
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.MainEquivalence

open AlgebraicGeometry.SchemeTorsor (MapOver)

section Cover

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {C : DiscCover X} {P : OffPoint (hopfGroup k H) C}
  (E : Glueing P) {A : CommAlgCat.{u} k} (f : P.algebra ⟶ A)
  (g : C.meet.obj (op A) ⟶ hopfGroup k H) (Q : Glueing ((P.push f).move g))
  {B A' : CommAlgCat.{u} k} {j : P.algebra ⟶ B} {f' : B ⟶ A'} {τ : A ⟶ A'} (w : j ≫ f' = f ≫ τ)
  {y : testScheme P.algebra ⟶ X} (σ : PointSection E.toBun y) {V : X.left.Opens} {s : Γ(X.left, V)}
  (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s) (hy : ⊤ ≤ y.left ⁻¹ᵁ V)
  (hy' : ⊤ ≤ (testHom f ≫ y).left ⁻¹ᵁ V)

include w in
/-- **One modification, changed by a loop.** A modification of a bundle at a point has a section on
the disc of the covering. The loop changes it into the modification of the other bundle with the
same class. -/
theorem exists_glueing_of_off {σ' : PointSection Q.toBun (testHom f ≫ y)}
    {s₁ : testScheme (functionsFunctor.obj (pointDisc (testHom f ≫ y))) ⟶ (P.push f).torsor.tot}
    (h₁ : s₁ ≫ P.torsor.pullbackFst (C.off.map f.op) ≫ E.off.hom =
      functionsTestHom X (PointSection.discMap f rfl) ≫ σ.hom)
    (h₁' : s₁ ≫ Q.off.hom = σ'.hom)
    {S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme B)}
    (a : MapOver (graphsComplementι (paramTuple (fun _ : PUnit.{u + 1} => y) j.hom))
      (E.torsor.pullback (offToBase (fun _ => y) j.hom)) S)
    {G : C.disc.obj (op B) ⟶ (E.torsor.pullback (offToBase (fun _ => y) j.hom)).tot}
    (hG : G ≫ E.torsor.pullbackFst _ = C.disc.map j.op ≫ E.frame)
    (hG' : G ≫ (E.torsor.pullback _).proj ≫ graphsComplementι _ = C.discMap.app (op B))
    {p : C.meet.obj (op B) ⟶ (S.pullback (C.offMap.app (op B))).tot}
    (hp : p ≫ (S.pullback (C.offMap.app (op B))).proj = C.toOff.app (op B))
    (hp' : p ≫ S.pullbackFst _ = C.toDisc.app (op B) ≫ G ≫ a.hom)
    {u : testScheme (functionsFunctor.obj (pointDisc (testHom τ ≫ testHom f ≫ y))) ⟶
      C.off.obj (op A')} (hu : u ≫ C.offMap.app (op A') = pointDiscι _)
    {v : C.disc.obj (op A') ⟶
      graphsComplement (paramTuple (fun _ : PUnit.{u + 1} => testHom f ≫ y) τ.hom)}
    (hv : v ≫ graphsComplementι _ = C.discMap.app (op A')) :
    ∃ (D : Glueing (((⟨B, _, p, hp⟩ : OffPoint (hopfGroup k H) C).push f').move
        (C.meet.map τ.op ≫ g)))
      (M : Modification A' (fun _ : PUnit.{u + 1} => testHom f ≫ y) Q.torsor),
      M.map = τ.hom ∧ M.source = D.torsor ∧
        σ'.modificationClass (fun _ => rfl) hV hs hy' M =
          (torsorGrassmannian (hopfGroup k H)).map f'
            (σ.modificationClass (fun _ => rfl) hV hs hy ⟨j.hom, S, a⟩) := by
  obtain ⟨S', a', hc⟩ := PointSection.exists_modification (P := Q.toBun) (x := testHom f ≫ y)
    (y := fun _ : PUnit.{u + 1} => testHom f ≫ y) (A := A') (fun _ => rfl) σ' hV hs hy' τ.hom
    ((torsorGrassmannian (hopfGroup k H)).map f' (σ.modificationClass (fun _ => rfl) hV hs hy
      ⟨j.hom, S, a⟩))
  obtain ⟨m, hm⟩ := exists_mapOver_off E f g Q w σ hV hs hy hy' h₁ h₁' a hu a' hc
  obtain ⟨F, hF, hF'⟩ := exists_frame_off Q hv
  refine ⟨⟨S', m, F ≫ a'.hom, ?_, ?_⟩, ⟨τ.hom, S', a'⟩, rfl, rfl, hc⟩
  · rw [Category.assoc, a'.isPullback.w, reassoc_of% hF']
    exact hv
  · let R : OffPoint (hopfGroup k H) C := ⟨B, _, p, hp⟩
    have hD {S S' : CommAlgCat.{u} k} (φ : S ⟶ S') :
        C.toDisc.app (op S') ≫ C.disc.map φ.op = C.meet.map φ.op ≫ C.toDisc.app (op S) :=
      (C.toDisc.naturality φ.op).symm
    have hM {S S' : CommAlgCat.{u} k} (φ : S ⟶ S') :
        C.disc.map φ.op ≫ C.discMap.app (op S) = C.discMap.app (op S') ≫ X ◁ testHom φ :=
      C.discMap.naturality φ.op
    have hn : (R.push f').point ≫ ((R.push f').torsor).proj = C.toOff.app (op A') :=
      (R.push f').point_proj
    have hn' : (R.push f').point ≫ R.torsor.pullbackFst _ = C.meet.map f'.op ≫ p :=
      IsPullback.lift_fst _ _ _ _
    let r := C.meet.map τ.op ≫ (P.push f).point
    let q := (Q.torsor.isPullback_pullbackFst (offToBase (fun _ : PUnit.{u + 1} => testHom f ≫ y)
      τ.hom)).lift (r ≫ Q.off.hom) (C.toDisc.app (op A') ≫ v) (by
        refine (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) Q.off.isPullback.w).trans ?_)
        refine (Category.assoc _ _ _).trans ((congrArg (C.meet.map τ.op ≫ ·)
          ((reassoc_of% (P.push f).point_proj) (C.offMap.app (op A)))).trans ?_)
        rw [(C.isPullback (op A)).w, ← reassoc_of% hD, hM, ← hv]
        simp only [Category.assoc]
        rfl)
    have hq : q ≫ Q.torsor.pullbackFst _ = r ≫ Q.off.hom := IsPullback.lift_fst _ _ _ _
    have hq' : q ≫ (Q.torsor.pullback _).proj = C.toDisc.app (op A') ≫ v :=
      IsPullback.lift_snd _ _ _ _
    have h := hm (R.push f').point (C.meet.map f'.op ≫ C.toDisc.app (op B) ≫ G) r q (by
      rw [reassoc_of% hn', hp', Category.assoc, Category.assoc]) (by
      have hP : (P.push f).point ≫ P.torsor.pullbackFst _ = C.meet.map f.op ≫ P.point :=
        IsPullback.lift_fst _ _ _ _
      have hw : C.meet.map f'.op ≫ C.meet.map j.op = C.meet.map τ.op ≫ C.meet.map f.op := by
        rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, w]
      rw [Category.assoc, Category.assoc, hG, reassoc_of% hD, ← E.comm, reassoc_of% hw,
        Category.assoc, reassoc_of% hP]) hq (by
      refine graphsComplement.hom_ext ?_
      simp only [Category.assoc, graphsComplementMap_ι]
      rw [hG', reassoc_of% hq', reassoc_of% hv, ← reassoc_of% hD, hM]) (by
      rw [reassoc_of% hn, reassoc_of% hq', hv]
      exact (C.isPullback (op A')).w)
    have hF₁ : lift q (C.meet.map τ.op ≫ g) ≫ (Q.torsor.pullback _).act =
        C.toDisc.app (op A') ≫ F := by
      refine (Q.torsor.isPullback_pullbackFst _).hom_ext ?_ ?_
      · have hQ : (lift (P.push f).point g ≫ (P.push f).torsor.act) ≫ Q.off.hom =
          C.toDisc.app (op A) ≫ Q.frame := Q.comm
        have hQ' : (lift r (C.meet.map τ.op ≫ g) ≫ (P.push f).torsor.act) ≫ Q.off.hom =
            C.toDisc.app (op A') ≫ C.disc.map τ.op ≫ Q.frame := by
          rw [reassoc_of% hD, ← hQ, ← comp_lift, Category.assoc, Category.assoc, Category.assoc]
        refine Eq.trans ?_ (hQ'.trans ((congrArg (_ ≫ ·) hF).symm.trans
          (Category.assoc _ _ _).symm))
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (Q.torsor.act_pullbackFst _)).trans (Eq.trans ?_ ((congrArg (_ ≫ ·)
            Q.off.act_hom).symm.trans (Category.assoc _ _ _).symm)))
        rw [comp_lift_assoc, comp_lift_assoc, lift_fst_assoc, lift_snd, lift_fst_assoc, lift_snd,
          hq]
      · rw [Category.assoc, (Q.torsor.pullback _).act_proj, lift_fst_assoc, hq', Category.assoc,
          hF']
    show (lift (R.push f').point (C.meet.map τ.op ≫ g) ≫ (R.push f').torsor.act) ≫ m.hom =
      C.toDisc.app (op A') ≫ F ≫ a'.hom
    rw [← reassoc_of% hF₁, a'.act_hom, Category.assoc, m.act_hom, comp_lift_assoc, comp_lift_assoc,
      lift_fst_assoc, lift_snd, lift_fst_assoc, lift_snd, h]

end Cover

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {P : OffPoint (hopfGroup k H) (pointCover ht)}

/-- A section of a bundle on the disc at a point off `x` gives one of each bundle that is the same
off `x`. -/
theorem exists_pointSection_glueing (E : Glueing P) {y : testScheme P.algebra ⟶ X}
    (hy : ratPointImage x ∉ Set.range y.left) (σ : PointSection E.toBun y) {A : CommAlgCat.{u} k}
    (f : P.algebra ⟶ A) (g : (pointCover ht).meet.obj (op A) ⟶ hopfGroup k H)
    (Q : Glueing ((P.push f).move g)) :
    ∃ (σ' : PointSection Q.toBun (testHom f ≫ y))
      (s₁ : testScheme (functionsFunctor.obj (pointDisc (testHom f ≫ y))) ⟶ (P.push f).torsor.tot),
      s₁ ≫ P.torsor.pullbackFst ((pointCover ht).off.map f.op) ≫ E.off.hom =
        functionsTestHom X (PointSection.discMap f rfl) ≫ σ.hom ∧ s₁ ≫ Q.off.hom = σ'.hom := by
  obtain ⟨u₀, hu₀⟩ := exists_pointDisc_off ht hy
  obtain ⟨u₁, hu₁⟩ := exists_pointDisc_off ht (y := testHom f ≫ y) fun ⟨z, hz⟩ => hy ⟨_, hz⟩
  have hσ : σ.hom ≫ E.torsor.proj = pointDiscι y :=
    discToCurve_eq σ.isDiscToCurve (isDiscToCurve_pointDiscι y)
  have : Mono ((pointCover ht).offMap.app (op P.algebra)) := Over.mono_of_mono_left _
  let σ₀ := E.off.isPullback.lift σ.hom u₀ (hσ.trans hu₀.symm)
  have hσ₀ : σ₀ ≫ E.off.hom = σ.hom := IsPullback.lift_fst _ _ _ _
  let s₁ := (P.torsor.isPullback_pullbackFst ((pointCover ht).off.map f.op)).lift
    (functionsTestHom X (PointSection.discMap f rfl) ≫ σ₀) u₁ (by
      rw [← cancel_mono ((pointCover ht).offMap.app (op P.algebra)), Category.assoc u₁,
        off_map_comp_offMap, ← Category.assoc u₁, hu₁, Category.assoc, Category.assoc,
        ← E.off.isPullback.w, reassoc_of% hσ₀, hσ]
      exact PointSection.discMap_comp f rfl (isDiscToCurve_pointDiscι _)
        (isDiscToCurve_pointDiscι _))
  have h₁ : s₁ ≫ P.torsor.pullbackFst _ = functionsTestHom X (PointSection.discMap f rfl) ≫ σ₀ :=
    IsPullback.lift_fst _ _ _ _
  have h₂ : s₁ ≫ (P.push f).torsor.proj = u₁ := IsPullback.lift_snd _ _ _ _
  refine ⟨⟨s₁ ≫ Q.off.hom, ?_⟩, s₁, by rw [reassoc_of% h₁, hσ₀], rfl⟩
  have e : (s₁ ≫ Q.off.hom) ≫ Q.torsor.proj = pointDiscι (testHom f ≫ y) := by
    rw [Category.assoc, Q.off.isPullback.w, ← hu₁, ← h₂, Category.assoc]
  exact e ▸ isDiscToCurve_pointDiscι _

/-- **Changes at two points.** Let a bundle `E` have sections on the discs at `x` and at a point `y`
off `x`, and let a loop `g` at `x` change it into `Q`, over more parameters. The modifications of
`Q` at `y` are those of `E`, changed by `g`. -/
theorem exists_modification_glueing [Algebra.FinitePresentation k H] (E : Glueing P)
    {y : testScheme P.algebra ⟶ X} (hy : ratPointImage x ∉ Set.range y.left)
    (σ : PointSection E.toBun y) {A : CommAlgCat.{u} k} (f : P.algebra ⟶ A)
    (g : (pointCover ht).meet.obj (op A) ⟶ hopfGroup k H) (Q : Glueing ((P.push f).move g))
    {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
    (hyV : ⊤ ≤ y.left ⁻¹ᵁ V) (hyV' : ⊤ ≤ (testHom f ≫ y).left ⁻¹ᵁ V) :
    ∃ σ' : PointSection Q.toBun (testHom f ≫ y), ∀ {B : CommAlgCat.{u} k} (j : P.algebra ⟶ B)
      (c : (torsorGrassmannian (hopfGroup k H)).obj B),
      ∃ (T : SchemeTorsor (hopfGroup k H) ((pointCover ht).off.obj (op B)))
        (p : (pointCover ht).meet.obj (op B) ⟶ T.tot)
        (hp : p ≫ T.proj = (pointCover ht).toOff.app (op B)),
        ∀ {A' : CommAlgCat.{u} k} (f' : B ⟶ A') (τ : A ⟶ A') (_ : j ≫ f' = f ≫ τ),
          ∃ (D : Glueing (((⟨B, T, p, hp⟩ : OffPoint (hopfGroup k H) (pointCover ht)).push f').move
              ((pointCover ht).meet.map τ.op ≫ g)))
            (M : Modification A' (fun _ : PUnit.{u + 1} => testHom f ≫ y) Q.torsor),
            M.map = τ.hom ∧ M.source = D.torsor ∧
              σ'.modificationClass (fun _ => rfl) hV hs hyV' M =
                (torsorGrassmannian (hopfGroup k H)).map f' c := by
  obtain ⟨σ', s₁, h₁, h₂⟩ := exists_pointSection_glueing E hy σ f g Q
  refine ⟨σ', fun {B} j c => ?_⟩
  obtain ⟨S, a, rfl⟩ := PointSection.exists_modification (P := E.toBun) (x := y)
    (y := fun _ : PUnit.{u + 1} => y) (A := B) (fun _ => rfl) σ hV hs hyV j.hom c
  obtain ⟨v, hv⟩ := exists_disc_complement ht (y := paramTuple (fun _ : PUnit.{u + 1} => y) j.hom)
    fun _ ⟨z, hz⟩ => hy ⟨_, hz⟩
  obtain ⟨F, hF, hF'⟩ := exists_frame_off E hv
  let p := (S.isPullback_pullbackFst ((pointCover ht).offMap.app (op B))).lift
    ((pointCover ht).toDisc.app (op B) ≫ F ≫ a.hom) ((pointCover ht).toOff.app (op B)) (by
      rw [Category.assoc, Category.assoc, a.isPullback.w, reassoc_of% hF']
      exact (congrArg (_ ≫ ·) hv).trans ((pointCover ht).isPullback (op B)).w.symm)
  refine ⟨_, p, IsPullback.lift_snd _ _ _ _, fun {A'} f' τ w => ?_⟩
  obtain ⟨u, hu⟩ := exists_pointDisc_off ht (y := testHom τ ≫ testHom f ≫ y)
    fun ⟨z, hz⟩ => hy ⟨_, hz⟩
  obtain ⟨v', hv'⟩ := exists_disc_complement ht
    (y := paramTuple (fun _ : PUnit.{u + 1} => testHom f ≫ y) τ.hom) fun _ ⟨z, hz⟩ => hy ⟨_, hz⟩
  exact exists_glueing_of_off E f g Q w σ hV hs hyV hyV' h₁ h₂ a hF
    (by rw [reassoc_of% hF', hv]) _ (IsPullback.lift_fst _ _ _ _) hu hv'

end SatakeTheory.MainEquivalence

end
