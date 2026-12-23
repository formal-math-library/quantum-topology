import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.MovedPoints

/-!
# Classes of modifications of a bundle and of its base changes

A modification of a bundle on a curve may come with a map of the bundle to another one.  It is then
a modification of this bundle, too.  Frames of the two bundles on the disc at the point give it two
classes of loops.  They differ by the arc by which the frames differ, and are equal if the frames
agree to high order.

## Main results

* `SatakeTheory.HeckeSlices.modificationClass_modificationOf`: frames that differ by an arc.
* `SatakeTheory.HeckeSlices.sliceClass_cls_eq_of_hom`: frames that agree to high order.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement LanglandsSpectral
open SatakeTheory.OneLabel

namespace SatakeTheory.HeckeSlices

/-- The map off the graphs of a modification of two torsors, one over the other. -/
theorem comp_offOfIso_eq {B : Scheme.{u}} {G U Y U₀ U₁ Y₀ Y₁ W : Over B} [GrpObj G] {j : U ⟶ Y}
    {S T : SchemeTorsor G Y} {P : SchemeTorsor G Y₀} {Q : SchemeTorsor G Y₁} {b : Y ⟶ Y₀}
    {c : Y ⟶ Y₁} {a : Y₁ ⟶ Y₀} {e : MapOver b T P} {f : MapOver c T Q} {β : MapOver a Q P}
    (he : e.hom = f.hom ≫ β.hom) {κ : U₀ ⟶ U} {l : U₁ ⟶ U} {o : U₀ ⟶ Y₀} {p : U₁ ⟶ Y₁}
    {hκ : κ ≫ j ≫ b = o} {hl : l ≫ j ≫ c = p} {i : U₀ ⟶ Y} {hi : κ ≫ j = i} {i' : U₁ ⟶ Y}
    {hi' : l ≫ j = i'} {α : S.pullback j ≅ T.pullback j} {w : W ⟶ (P.pullback o).tot}
    {v : W ⟶ (Q.pullback p).tot} (h₁ : w ≫ P.pullbackFst o = v ≫ Q.pullbackFst p ≫ β.hom)
    (h₂ : w ≫ (P.pullback o).proj ≫ κ = v ≫ (Q.pullback p).proj ≫ l) :
    w ≫ (offOfIso e hκ hi α).hom = v ≫ (offOfIso f hl hi' α).hom := by
  rw [offOfIso_hom, offOfIso_hom, ← Category.assoc w, ← Category.assoc v]
  refine congrArg (· ≫ _) (((MapOver.ofPullback T j).comp e).isPullback.hom_ext ?_ ?_)
  · change _ ≫ T.pullbackFst j ≫ e.hom = _ ≫ T.pullbackFst j ≫ e.hom
    rw [Category.assoc, restrictionLift_hom, h₁, he, ← restrictionLift_hom f hl]
    simp only [Category.assoc]
  · rw [Category.assoc, Category.assoc, (restrictionLift j e hκ).isPullback.w,
      (restrictionLift j f hl).isPullback.w, h₂]

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Fintype I] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {R : Type u} [CommRing R] [Algebra k R] {R' : Type u} [CommRing R'] [Algebra k R']
  {A : Type u} [CommRing A] [Algebra k A] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {x' : I → ((Spec (.of R')).asOver (Spec (.of k)) ⟶ X)}
  {y : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {Q : SchemeTorsor G (X ⊗ (Spec (.of R')).asOver (Spec (.of k)))}
  {S T : SchemeTorsor G (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
  {α : S.pullback (graphsComplementι y) ≅ T.pullback (graphsComplementι y)} {f : R →ₐ[k] A}
  {f' : R' →ₐ[k] A} {hx : y = paramTuple x f} {hx' : y = paramTuple x' f'}
  {e : MapOver (X ◁ algHomEquivSpec f) T P} {e' : MapOver (X ◁ algHomEquivSpec f') T Q}
  {a : X ⊗ (Spec (.of R')).asOver (Spec (.of k)) ⟶ X ⊗ (Spec (.of R)).asOver (Spec (.of k))}
  {β : MapOver a Q P}

/-- The modifications of two torsors, one over the other. -/
theorem exists_modificationOfData_eq_of_comp (he : e.hom = e'.hom ≫ β.hom) :
    ∃ (off : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) S)
      (off' : MapOver (graphsComplementι (paramTuple x' f')) (Q.pullback (offToBase x' f')) S),
      modificationOfData f hx α e = ⟨f, S, off⟩ ∧ modificationOfData f' hx' α e' = ⟨f', S, off'⟩ ∧
      ∀ {W : Over (Spec (CommRingCat.of k))} (w : W ⟶ (P.pullback (offToBase x f)).tot)
        (v : W ⟶ (Q.pullback (offToBase x' f')).tot),
        w ≫ P.pullbackFst (offToBase x f) = v ≫ Q.pullbackFst (offToBase x' f') ≫ β.hom →
        w ≫ (P.pullback (offToBase x f)).proj ≫ graphsComplementι (paramTuple x f) =
          v ≫ (Q.pullback (offToBase x' f')).proj ≫ graphsComplementι (paramTuple x' f') →
        w ≫ off.hom = v ≫ off'.hom := by
  refine ⟨_, _, rfl, rfl, fun w v h₁ h₂ => comp_offOfIso_eq he h₁ (graphsComplement.hom_ext ?_)⟩
  simpa only [Category.assoc, LanglandsSpectral.tupleMap_ι] using h₂

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
  {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}

/-- Equal points have the same disc. -/
private theorem seriesDisc_congr {A : CommAlgCat.{u} k} {q q' : specOver A ⟶ X} (h : q = q')
    (hq : ⊤ ≤ q.left ⁻¹ᵁ V) (hq' : ⊤ ≤ q'.left ⁻¹ᵁ V) :
    seriesDisc hV hs hq = seriesDisc hV hs hq' := by
  subst h
  rfl

variable {R R' A : CommAlgCat.{u} k} {x : specOver R ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  {x' : specOver R' ⟶ X} {hx' : ⊤ ≤ x'.left ⁻¹ᵁ V}
  {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)}
  {Q : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R')} {σ : DiscFrame hV hs hx P}
  {σ' : DiscFrame hV hs hx' Q} {φ : R ⟶ R'} {β : MapOver (X ◁ algHomEquivSpec φ.hom) Q P}
  {a : ArcGroup k H R'}
  (ha : σ'.hom ≫ β.hom = lift (discOverMap φ ≫ σ.hom) (arcMap a) ≫ P.act)
  {M : Modification A (oneTuple x) P} {f' : (R' : Type u) →ₐ[k] A}
  {off : MapOver (graphsComplementι (paramTuple (oneTuple x') f'))
    (Q.pullback (offToBase (oneTuple x') f')) M.source} (hf : f'.comp φ.hom = M.map)
  (hoff : ∀ {W : Over (Spec (CommRingCat.of k))} (w : W ⟶ (P.pullback (offToBase (oneTuple x)
      M.map)).tot) (v : W ⟶ (Q.pullback (offToBase (oneTuple x') f')).tot),
    w ≫ P.pullbackFst _ = v ≫ Q.pullbackFst _ ≫ β.hom →
      w ≫ (P.pullback _).proj ≫ graphsComplementι (paramTuple (oneTuple x) M.map) =
        v ≫ (Q.pullback _).proj ≫ graphsComplementι (paramTuple (oneTuple x') f') →
      w ≫ M.off.hom = v ≫ off.hom)
  (hp : paramTuple (oneTuple x) M.map ⟨⟩ = paramTuple (oneTuple x') f' ⟨⟩)

include ha hf hoff hp

/-- The frames of the source of a modification of two bundles, one over the other. -/
theorem sourceFrame_eq_of_mapOver : sourceFrame σ' ⟨f', M.source, off⟩ =
    lift (sourceFrame σ M)
      (puncturedDiscInclusion k A ≫ arcMap (pointsMap k H (PowerSeries.mapAlgHom f') a)) ≫
        M.source.act := by
  let M' : Modification A (oneTuple x') Q := ⟨f', M.source, off⟩
  let b := puncturedDiscInclusion k A ≫ arcMap (pointsMap k H (PowerSeries.mapAlgHom f') a)
  let w := lift (offFrame σ M) b ≫ (P.pullback (offToBase (oneTuple x) M.map)).act
  have hφ : φ ≫ CommAlgCat.ofHom f' = CommAlgCat.ofHom M.map := CommAlgCat.hom_ext hf
  have h₁ : w ≫ P.pullbackFst (offToBase (oneTuple x) M.map) =
      offFrame σ' M' ≫ Q.pullbackFst (offToBase (oneTuple x') f') ≫ β.hom := by
    have h := discOverMap_twist (P := P) φ (CommAlgCat.ofHom f') (σ := σ.hom) a
    rw [hφ, ← ha] at h
    refine (act_lift_mapOver (MapOver.ofPullback P _) _ _).trans ((congrArg
      (fun t => lift t b ≫ P.act) (offFrame_fst σ M)).trans ((comp_lift_assoc _ _ _ _).symm.trans
        ((congrArg (puncturedDiscInclusion k A ≫ ·) h.symm).trans (Eq.symm ?_))))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ β.hom) (offFrame_fst σ' M')).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
  have h₂ : w ≫ (P.pullback _).proj ≫ graphsComplementι (paramTuple (oneTuple x) M.map) =
      offFrame σ' M' ≫ (Q.pullback _).proj ≫ graphsComplementι (paramTuple (oneTuple x') f') := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((act_lift_proj _ _ _).trans
      (offFrame_proj σ M))).trans ((paramOff_ι hV hs hx M.map).trans (Eq.symm ?_)))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (offFrame_proj σ' M')).trans
      ((paramOff_ι hV hs hx' f').trans (congrArg (_ ≫ ·) (seriesDisc_congr hp.symm _ _))))
  refine (hoff _ _ h₁ h₂).symm.trans ?_
  exact act_lift_mapOver M.off _ _

/-- The class of a modification of two bundles, one over the other. -/
theorem modificationClass_eq_of_mapOver [Algebra.FinitePresentation k H] {g : LoopGroup k H A}
    (hg : modificationClass σ' ⟨f', M.source, off⟩ = loopTorsorClass k H A g) :
    modificationClass σ M = loopTorsorClass k H A
      (ArcGroup.toLoopGroup k H A (pointsMap k H (PowerSeries.mapAlgHom f') a) * g) := by
  obtain ⟨τ, hτ⟩ := (exists_isLoopFrame_iff σ' _).2 hg
  refine (exists_isLoopFrame_iff σ M).1 ⟨τ, hτ.comp_proj.trans (seriesDisc_congr hp.symm _ _), ?_⟩
  refine hτ.comp_eq.trans ((congrArg (fun t => lift t (loopSection k H A g) ≫ M.source.act)
    (sourceFrame_eq_of_mapOver ha hf hoff hp)).trans ?_)
  rw [← GrpObj.RightAction.act_mul, loopSection_mul, loopSection_toLoopGroup]
  rfl

omit ha hf hoff hp in
/-- **The classes of a modification of two bundles**, one over the other, in frames that differ by
an arc. -/
theorem modificationClass_modificationOf [Algebra.FinitePresentation k H]
    {h : HeckePoint X (hopfGroup k H) PUnit.{u + 1}} {f : (R : Type u) →ₐ[k] h.algebra}
    {f' : (R' : Type u) →ₐ[k] h.algebra} {hp : h.points = paramTuple (oneTuple x) f}
    {hp' : h.points = paramTuple (oneTuple x') f'} {e : MapOver (X ◁ algHomEquivSpec f) h.target P}
    {e' : MapOver (X ◁ algHomEquivSpec f') h.target Q} (hf : f'.comp φ.hom = f)
    (he : e.hom = e'.hom ≫ β.hom)
    (ha : σ'.hom ≫ β.hom = lift (discOverMap φ ≫ σ.hom) (arcMap a) ≫ P.act)
    {g : LoopGroup k H h.algebra}
    (hg : modificationClass σ' (modificationOf h f' hp' e') = loopTorsorClass k H h.algebra g) :
    modificationClass σ (modificationOf h f hp e) = loopTorsorClass k H h.algebra
      (ArcGroup.toLoopGroup k H h.algebra (pointsMap k H (PowerSeries.mapAlgHom f') a) * g) := by
  obtain ⟨off, off', h1, h2, hoff⟩ := exists_modificationOfData_eq_of_comp (α := h.modification)
    (hx := hp) (hx' := hp') he
  have h1' : modificationOf h f hp e = ⟨f, h.source, off⟩ := .trans rfl h1
  have h2' : modificationOf h f' hp' e' = ⟨f', h.source, off'⟩ := .trans rfl h2
  rw [h1']
  rw [h2'] at hg
  exact modificationClass_eq_of_mapOver (M := ⟨f, h.source, off⟩) ha hf hoff
    (congrFun (hp.symm.trans hp') ⟨⟩) hg

omit ha hf hoff hp [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- **Arcs close to the unit do not change classes** of loops. -/
theorem loopTorsorClass_toLoopGroup_mul [Algebra.FinitePresentation k H]
    {ρ : MatrixRealisation k H} {N : ℕ} {g : LoopGroup k H A} (hg : HasLevel ρ N g)
    {a : ArcGroup k H A} (ha : ∀ c, ∀ i < 2 * N, PowerSeries.coeff i (a.val.ofConv c) =
      PowerSeries.coeff i ((1 : ArcGroup k H A).val.ofConv c)) :
    loopTorsorClass k H A (ArcGroup.toLoopGroup k H A a * g) = loopTorsorClass k H A g := by
  obtain ⟨w, hw⟩ := hg.exists_toLoopGroup_eq_conj ha
  rw [← loopTorsorClass_mul k H A g w, hw, mul_assoc, mul_inv_cancel_left]

omit ha hf hoff hp in
/-- **Modifications of two bundles**, one over the other, have the same classes in frames that agree
to high order. -/
theorem sliceClass_cls_eq_of_hom [Algebra.FinitePresentation k H] {ρ : MatrixRealisation k H}
    {N n : ℕ} (hn : 2 * N ≤ n) {b b' : BunPoint X (hopfGroup k H)} (β : BunPoint.Hom b b')
    {x : specOver b.algebra ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {x' : specOver b'.algebra ⟶ X}
    {hx' : ⊤ ≤ x'.left ⁻¹ᵁ V} (hβ : algHomEquivSpec β.map.hom ≫ x = x')
    {σ : DiscFrame hV hs hx b.torsor} {σ' : DiscFrame hV hs hx' b'.torsor}
    (h : jetι n _ ≫ σ'.hom ≫ β.torsor.hom = jetι n _ ≫ discOverMap β.map ≫ σ.hom)
    {y : HeckePoint X (hopfGroup k H) PUnit.{u + 1}}
    {m : BunPoint.Hom b' ⟨y.algebra, y.target⟩}
    {hm : y.points = paramTuple (oneTuple x') m.map.hom}
    {m' : BunPoint.Hom b ⟨y.algebra, y.target⟩}
    {hm' : y.points = paramTuple (oneTuple x) m'.map.hom}
    (e : β.map ≫ m.map = m'.map) (e' : m'.torsor.hom = m.torsor.hom ≫ β.torsor.hom)
    (hc : IsLoopClass ρ N ((sliceClass σ').cls ⟨y, m, hm⟩)) :
    (sliceClass σ).cls ⟨y, m', hm'⟩ = (sliceClass σ').cls ⟨y, m, hm⟩ := by
  obtain ⟨g, hgN, hg⟩ := hc
  obtain ⟨a, ha⟩ := σ.exists_twist β.torsor hx' hβ σ'
  have h1 := jetι_arcMap_eq_iff.1 (jetι_arcMap_of_act b.torsor ((congrArg (jetι n _ ≫ ·)
    ha.symm).trans (h.trans (congrArg (jetι n _ ≫ ·) (act_arcMap_one b.torsor _).symm))))
  refine (modificationClass_modificationOf (hp := hm') (hp' := hm) (congrArg CommAlgCat.Hom.hom e)
    e' ha hg.symm).trans ((loopTorsorClass_toLoopGroup_mul hgN fun c i hi => ?_).trans hg)
  exact (congrArg m.map.hom (h1 c i (hi.trans_le hn))).trans
    (congrArg (fun u : ArcGroup k H y.algebra => PowerSeries.coeff i (u.val.ofConv c))
      (map_one (pointsMap k H (PowerSeries.mapAlgHom m.map.hom))))

end SatakeTheory.HeckeSlices
