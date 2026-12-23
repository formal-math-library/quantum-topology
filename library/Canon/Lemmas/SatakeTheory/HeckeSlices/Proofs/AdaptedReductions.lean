import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.DiscSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.MovedReductions
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.FramedPoints
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ModifiedFrames
import Canon.Lemmas.SatakeTheory.OpenWindow.ClassLevel
import Canon.Lemmas.SatakeTheory.PointWindow.ArcConjugates

/-!
# Reductions of modified bundles

Let a bundle with a frame on the disc at a point be modified there, and let the source of the
modification have a reduction to a subgroup such that every loop is a product of an arc and a loop
of the subgroup.  Then the bundle has a reduction, too.  The deformations of this reduction and of
the point have frames on the disc such that the modifications with the same class have reductions
that deform the given one.

## Main definitions

* `SatakeTheory.HeckeSlices.paramCover`: the cover of the curve by the disc and its complement.

## Main results

* `SatakeTheory.HeckeSlices.exists_moved_reduction`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement SatakeTheory.CoarseFunctor
open HopfAlgebra SatakeTheory.OneLabel SatakeTheory.OpenWindow
open LanglandsSpectral (TorsorMapAlong)
open scoped MonObj

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
  {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)

section Cover

variable {R A B : CommAlgCat.{u} k} {x : specOver R ⟶ X} (hx : ⊤ ≤ x.left ⁻¹ᵁ V)

/-- The cover of a curve by the complement of a point and the disc around it, over an algebra under
the parameters. -/
def paramCover (f : (R : Type u) →ₐ[k] A) : DiscCover (X ⊗ specOver A) where
  off := graphsComplement (paramTuple (oneTuple x) f)
  disc := discOver k A
  punctured := puncturedDiscOver k A
  offι := graphsComplementι (paramTuple (oneTuple x) f)
  discι := seriesDisc hV hs (le_preimage_paramTuple hx f)
  toOff := paramOff hV hs hx f
  toDisc := puncturedDiscInclusion k A
  isPullback := (isPullback_puncturedOff hV hs (le_preimage_paramTuple hx f)).1
  hasGlueCharts := (isPullback_puncturedOff hV hs (le_preimage_paramTuple hx f)).2

/-- The covers are natural. -/
def paramCoverMap {f : (R : Type u) →ₐ[k] A} {f' : (R : Type u) →ₐ[k] B} {g : A ⟶ B}
    (hg : g.hom.comp f = f') :
    DiscCover.Hom (X ◁ algHomEquivSpec g.hom) (paramCover hV hs hx f') (paramCover hV hs hx f) where
  off := complementMap (oneTuple x) hg
  disc := discOverMap g
  punctured := puncturedDiscOverMap g
  off_comp := complementMap_ι (oneTuple x) hg
  disc_comp := (seriesDisc_comp hV hs _ _ g
    (paramTuple_comp (x := oneTuple x) hg PUnit.unit).symm).symm
  punctured_comp_toOff := (paramOff_complementMap (hx := hx) hg).symm
  punctured_comp_toDisc := puncturedDiscOverMap_comp g

variable {hV hs hx} {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)} {f : (R : Type u) →ₐ[k] A}

/-- An inverse image of a bundle with a frame on the disc. -/
def gluedOfMap {E : SchemeTorsor (hopfGroup k H) (X ⊗ specOver A)}
    (e : MapOver (X ◁ algHomEquivSpec f) E P) {τ : discOver k A ⟶ E.tot}
    (hτ : τ ≫ E.proj = seriesDisc hV hs (le_preimage_paramTuple hx f))
    {t : puncturedDiscOver k A ⟶ (P.pullback (offToBase (oneTuple x) f)).tot}
    (ht : t ≫ (P.pullback (offToBase (oneTuple x) f)).proj = paramOff hV hs hx f)
    (h : t ≫ P.pullbackFst (offToBase (oneTuple x) f) = puncturedDiscInclusion k A ≫ τ ≫ e.hom) :
    (paramCover hV hs hx f).Glued (P.pullback (offToBase (oneTuple x) f)) t where
  torsor := E
  off := e.lift (.ofPullback P _) _ rfl
  frame := τ
  frame_proj := hτ
  comp_off := by
    refine e.isPullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (t ≫ ·)
        (MapOver.lift_hom_fst _ _ _ _)) ?_)
      exact h.trans (Category.assoc _ _ _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (MapOver.isPullback _).w).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ht).trans ?_)
      refine (paramCover hV hs hx f).isPullback.w.trans ?_
      exact (congrArg (_ ≫ ·) hτ).symm.trans (Category.assoc _ _ _).symm

omit [IsAlgClosed k] in
/-- Maps of inverse images of a bundle off the disc. -/
theorem off_comp_eq {f' : (R : Type u) →ₐ[k] B} {g : A ⟶ B} (hg : g.hom.comp f = f')
    {E : SchemeTorsor (hopfGroup k H) (X ⊗ specOver A)}
    {E' : SchemeTorsor (hopfGroup k H) (X ⊗ specOver B)} (e : MapOver (X ◁ algHomEquivSpec f) E P)
    (e' : MapOver (X ◁ algHomEquivSpec f') E' P) (n : MapOver (X ◁ algHomEquivSpec g.hom) E' E)
    (hn : n.hom ≫ e.hom = e'.hom) :
    (e'.lift (.ofPullback P (offToBase (oneTuple x) f')) _ rfl).hom ≫ n.hom =
      (offMap (oneTuple x) P hg).hom ≫
        (e.lift (.ofPullback P (offToBase (oneTuple x) f)) _ rfl).hom := by
  let n₁ := (e'.lift (.ofPullback P (offToBase (oneTuple x) f')) _ rfl).comp n
  let n₂ := (offMap (oneTuple x) P hg).compOver
    (e.lift (.ofPullback P (offToBase (oneTuple x) f)) _ rfl) (complementMap_ι (oneTuple x) hg)
  refine e.isPullback.hom_ext ?_ (n₁.isPullback.w.trans n₂.isPullback.w.symm)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hn).trans
    ((MapOver.lift_hom_fst e' (.ofPullback P _) _ rfl).trans (Eq.symm ?_)))
  exact (Category.assoc _ _ _).trans ((congrArg ((offMap (oneTuple x) P hg).hom ≫ ·)
    (MapOver.lift_hom_fst e (.ofPullback P _) _ rfl)).trans (offMap_hom_fst hg))

/-- The source of a modification with a frame on the disc. -/
def gluedSource (M : Modification A (oneTuple x) P) {ν : discOver k A ⟶ M.source.tot}
    (hν : ν ≫ M.source.proj = seriesDisc hV hs (le_preimage_paramTuple hx M.map))
    {t : puncturedDiscOver k A ⟶ (P.pullback (offToBase (oneTuple x) M.map)).tot}
    (h : t ≫ M.off.hom = puncturedDiscInclusion k A ≫ ν) :
    (paramCover hV hs hx M.map).Glued (P.pullback (offToBase (oneTuple x) M.map)) t where
  torsor := M.source
  off := M.off
  frame := ν
  frame_proj := hν
  comp_off := h

end Cover

section Reduction

variable {hV hs} {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'}
  [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k H'] [Algebra.Smooth k H']
  {R A : CommAlgCat.{u} k} {x : specOver R ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)} (σ : DiscFrame hV hs hx P)
  {M : Modification A (oneTuple x) P} {r : MatrixRealisation k H} {N : ℕ}

/-- **Reductions of the source of a modification** move to the target. -/
theorem exists_moved_reduction (hM : IsLoopClass r N (modificationClass σ M))
    {Z : SchemeTorsor (hopfGroup k H') (X ⊗ specOver A)} (z : TorsorMapAlong π Z M.source)
    {ρ : discOver k A ⟶ Z.tot}
    (hρ : ρ ≫ Z.proj = seriesDisc hV hs (le_preimage_paramTuple hx M.map))
    (hπ : ∀ g : puncturedDiscOver k A ⟶ hopfGroup k H,
      ∃ (b : puncturedDiscOver k A ⟶ hopfGroup k H') (a : discOver k A ⟶ hopfGroup k H),
        g * (b ≫ algHomEquivSpec (π : H →ₐ[k] H')) = puncturedDiscInclusion k A ≫ a)
    {E : SchemeTorsor (hopfGroup k H) (X ⊗ specOver A)}
    (e : MapOver (X ◁ algHomEquivSpec M.map) E P) :
    ∃ (Z' : SchemeTorsor (hopfGroup k H') (X ⊗ specOver A)) (z' : TorsorMapAlong π Z' E),
      ∀ ⦃B : CommAlgCat.{u} k⦄ ⦃p : B ⟶ A⦄ (_ : Function.Surjective p.hom)
        (_ : ∀ a b, p.hom a = 0 → p.hom b = 0 → a * b = 0) ⦃i : A ⟶ B⦄ (_ : i ≫ p = 𝟙 A)
        ⦃y : specOver B ⟶ X⦄ (hy : ⊤ ≤ y.left ⁻¹ᵁ V)
        (_ : algHomEquivSpec p.hom ≫ y = algHomEquivSpec M.map ≫ x)
        ⦃E' : SchemeTorsor (hopfGroup k H) (X ⊗ specOver B)⦄
        (e' : MapOver (X ◁ algHomEquivSpec p.hom) E E')
        ⦃W' : SchemeTorsor (hopfGroup k H') (X ⊗ specOver B)⦄ (w' : TorsorMapAlong π W' E')
        (v' : MapOver (X ◁ algHomEquivSpec p.hom) Z' W') (_ : z'.hom ≫ e'.hom = v'.hom ≫ w'.hom),
        ∃ τ : DiscFrame hV hs hy E',
          (∃ τ₀ : DiscFrame hV hs (le_preimage_paramTuple hx M.map) E,
            τ₀.hom ≫ e.hom = discOverMap (CommAlgCat.ofHom M.map) ≫ σ.hom ∧
              discOverMap p ≫ τ.hom = τ₀.hom ≫ e'.hom) ∧
          ∀ ⦃M' : Modification B (oneTuple x) P⦄ (_ : algHomEquivSpec M'.map ≫ x = y)
            (f : MapOver (X ◁ algHomEquivSpec M'.map) E' P) (_ : e'.hom ≫ f.hom = e.hom)
            (_ : jetι (2 * N) B ≫ τ.hom ≫ f.hom =
              jetι (2 * N) B ≫ discOverMap (CommAlgCat.ofHom M'.map) ≫ σ.hom)
            (hp : p.hom.comp M'.map = M.map)
            (_ : (torsorGrassmannian (hopfGroup k H)).map i (modificationClass σ M) =
              modificationClass σ M')
            (n : MapOver (X ◁ algHomEquivSpec p.hom) M.source M'.source)
            (_ : M.off.hom ≫ n.hom = (offMap (oneTuple x) P hp).hom ≫ M'.off.hom),
            ∃ (W : SchemeTorsor (hopfGroup k H') (X ⊗ specOver B))
              (w : TorsorMapAlong π W M'.source) (v : MapOver (X ◁ algHomEquivSpec p.hom) Z W),
              z.hom ≫ n.hom = v.hom ≫ w.hom := by
  -- the loop of the modification
  have hν : (ρ ≫ z.hom) ≫ M.source.proj = seriesDisc hV hs (le_preimage_paramTuple hx M.map) := by
    rw [Category.assoc, z.hom_proj, hρ]
  obtain ⟨g, hg⟩ : ∃ g : LoopGroup k H A, lift (puncturedDiscInclusion k A ≫ ρ ≫ z.hom)
      (loopSection k H A g⁻¹) ≫ M.source.act = sourceFrame σ M := by
    obtain ⟨c, hc, -⟩ := M.source.existsUnique_act (puncturedDiscInclusion k A ≫ ρ ≫ z.hom)
      (sourceFrame σ M) (by rw [sourceFrame_proj, Category.assoc, hν])
    refine ⟨(Points.ofAlgHom k H (algHomEquivSpec.symm c))⁻¹, ?_⟩
    rw [inv_inv]
    exact (congrArg (fun c ↦ lift _ c ≫ M.source.act)
      (algHomEquivSpec.apply_symm_apply c)).trans hc
  have hgN : HasLevel r N g := by
    refine isLoopClass_loopTorsorClass.1 ?_
    rwa [← show modificationClass σ M = loopTorsorClass k H A g from
      onDisc_toClass_eq_ofSection _ (ρ ≫ z.hom) hν _ hg]
  obtain ⟨b, a, hab⟩ := hπ (loopSection k H A g)
  have hinv : loopSection k H A g⁻¹ = (loopSection k H A g)⁻¹ :=
    map_inv (MonoidHom.mk' (loopSection k H A) (loopSection_mul k H A)) g
  -- the source and the target, glued off the disc
  have ht : (lift (offFrame σ M) (loopSection k H A g) ≫
      (P.pullback (offToBase (oneTuple x) M.map)).act) ≫ M.off.hom =
        puncturedDiscInclusion k A ≫ ρ ≫ z.hom := by
    rw [act_lift_mapOver, ← sourceFrame, ← hg, ← GrpObj.RightAction.act_mul, hinv,
      inv_mul_cancel, GrpObj.RightAction.act_one_point]
  obtain ⟨τ₀, hτ₀, hτ₀e⟩ : ∃ τ₀ : discOver k A ⟶ E.tot,
      τ₀ ≫ E.proj = seriesDisc hV hs (le_preimage_paramTuple hx M.map) ∧
        τ₀ ≫ e.hom = discOverMap (CommAlgCat.ofHom M.map) ≫ σ.hom :=
    ⟨e.isPullback.lift _ (seriesDisc hV hs (le_preimage_paramTuple hx M.map))
      (σ.comp_proj (φ := CommAlgCat.ofHom M.map) (le_preimage_paramTuple hx M.map) rfl),
      IsPullback.lift_snd _ _ _ _, IsPullback.lift_fst _ _ _ _⟩
  have : CompactSpace (X ⊗ specOver A).left :=
    inferInstanceAs (CompactSpace (X ⊗ testScheme A).left)
  obtain ⟨Z', z', ρ', hρ', hz', h⟩ := DiscCover.Glued.exists_moved
    (C := paramCover hV hs hx M.map) (offFrame_proj σ M) (gluedSource (hx := hx) M hν ht)
    (gluedOfMap (hx := hx) e hτ₀ (offFrame_proj σ M)
      ((offFrame_fst σ M).trans (congrArg _ hτ₀e.symm))) z hρ rfl hab
  obtain ⟨z₁, ρ₁, hz₁, hρ₁, hρZ, hρz⟩ : ∃ (z₁ : TorsorMapAlong π Z' E)
      (ρ₁ : discOver k A ⟶ Z'.tot), z₁ = z' ∧ ρ₁ = ρ' ∧
        ρ₁ ≫ Z'.proj = seriesDisc hV hs (le_preimage_paramTuple hx M.map) ∧
          ρ₁ ≫ z₁.hom = lift τ₀ a ≫ E.act := ⟨z', ρ', rfl, rfl, hρ', hz'⟩
  refine ⟨Z', z₁, fun B p hp hp' i hi y hy hpy E' e' W' w' v' hv' ↦ ?_⟩
  obtain ⟨τ, hτ, hρv⟩ := exists_disc_section_lift hp hp' (d := seriesDisc hV hs hy)
    (s := ρ₁ ≫ v'.hom) (by
      rw [Category.assoc, v'.isPullback.w, ← Category.assoc, hρZ]
      exact seriesDisc_comp hV hs hy (le_preimage_paramTuple hx M.map) p hpy)
  refine ⟨⟨lift (τ ≫ w'.hom) (discOverMap i ≫ a)⁻¹ ≫ E'.act, by
    rw [act_lift_proj, Category.assoc, w'.hom_proj, hτ]⟩, ⟨⟨τ₀, hτ₀⟩, hτ₀e, ?_⟩, ?_⟩
  · have hpi : discOverMap p ≫ discOverMap i ≫ a = a := by
      rw [← Category.assoc, ← discOverMap_comp, hi, discOverMap_id, Category.id_comp]
    have h₁ : discOverMap p ≫ τ ≫ w'.hom = (lift τ₀ a ≫ E.act) ≫ e'.hom := by
      rw [← Category.assoc, hρv, Category.assoc, ← hv', ← Category.assoc, hρz]
    rw [comp_lift_assoc, GrpObj.comp_inv, hpi, h₁, ← act_lift_mapOver, ← GrpObj.RightAction.act_mul,
      mul_inv_cancel, GrpObj.RightAction.act_one_point]
  · intro M' hy' f hf hjet hpM hcls n hn
    subst hy'
    obtain ⟨τ₁, hτ₁, hτ₁f⟩ : ∃ τ₁ : discOver k B ⟶ E'.tot,
        τ₁ ≫ E'.proj = seriesDisc hV hs (le_preimage_paramTuple hx M'.map) ∧
          τ₁ ≫ f.hom = discOverMap (CommAlgCat.ofHom M'.map) ≫ σ.hom :=
      ⟨f.isPullback.lift _ (seriesDisc hV hs (le_preimage_paramTuple hx M'.map))
        (σ.comp_proj (φ := CommAlgCat.ofHom M'.map) (le_preimage_paramTuple hx M'.map) rfl),
        IsPullback.lift_snd _ _ _ _, IsPullback.lift_fst _ _ _ _⟩
    obtain ⟨u, hu⟩ : ∃ u : ArcGroup k H B, lift τ₁ (arcMap u) ≫ E'.act =
        lift (τ ≫ w'.hom) (discOverMap i ≫ a)⁻¹ ≫ E'.act := by
      obtain ⟨u, hu, -⟩ := E'.existsUnique_act τ₁ (lift (τ ≫ w'.hom) (discOverMap i ≫ a)⁻¹ ≫ E'.act)
        (by rw [act_lift_proj, Category.assoc, w'.hom_proj, hτ, hτ₁])
      obtain ⟨u, rfl⟩ := arcMap_surjective u
      exact ⟨u, hu⟩
    have hu₁ : ∀ a, ∀ n < 2 * N, PowerSeries.coeff n (u.val.ofConv a) =
        PowerSeries.coeff n ((1 : ArcGroup k H B).val.ofConv a) := by
      have h1 : arcMap (A := B) (1 : ArcGroup k H B) = 1 := algHomEquivSpec_one
      have h2 : jetι (2 * N) B ≫ lift (discOverMap (CommAlgCat.ofHom M'.map) ≫ σ.hom) (arcMap u) ≫
          P.act = jetι (2 * N) B ≫ discOverMap (CommAlgCat.ofHom M'.map) ≫ σ.hom := by
        rw [← hjet, ← hτ₁f, ← act_lift_mapOver, hu]
      refine (jetι_arcMap_eq_iff (A := B)).1 (jetι_arcMap_of_act P (h2.trans ?_))
      rw [h1, GrpObj.RightAction.act_one_point]
    obtain ⟨v, hv⟩ := (hgN.map i.hom).exists_toLoopGroup_eq_conj hu₁
    obtain ⟨ν', hν', hνc⟩ := exists_frame_of_map_onDisc (sourceFrame_proj σ M)
      (sourceFrame_proj σ M') hcls hν hg
    let g' := pointsMap k H (LaurentSeries.mapCoeffAlgHom i.hom) g
    have hg' : puncturedDiscOverMap i ≫ loopSection k H A g = loopSection k H B g' :=
      puncturedDiscOverMap_loopSection k H i g
    have ht' : (lift (offFrame σ M') (loopSection k H B g') ≫
        (P.pullback (offToBase (oneTuple x) M'.map)).act) ≫ M'.off.hom =
          puncturedDiscInclusion k B ≫ ν' := by
      rw [act_lift_mapOver, ← sourceFrame, ← hνc, ← GrpObj.RightAction.act_mul, hinv,
        GrpObj.comp_inv, hg', inv_mul_cancel, GrpObj.RightAction.act_one_point]
    have : CompactSpace (X ⊗ specOver B).left :=
      inferInstanceAs (CompactSpace (X ⊗ testScheme B).left)
    refine h (paramCoverMap hV hs hx hpM) (offMap (oneTuple x) P hpM) (offFrame_proj σ M')
      (gluedSource (hx := hx) M' hν' ht') (gluedOfMap (hx := hx) f hτ₁ (offFrame_proj σ M')
        ((offFrame_fst σ M').trans (congrArg _ hτ₁f.symm))) n hn e' ?_ w' v' ?_ hτ ?_
          (a' := arcMap u * (discOverMap i ≫ a)) ?_ (b' := puncturedDiscOverMap i ≫ b) ?_
            (u := arcMap v) ?_
    · exact off_comp_eq hpM f e e' hf
    · exact (congrArg (fun z : TorsorMapAlong π Z' E ↦ z.hom ≫ e'.hom) hz₁).symm.trans hv'
    · exact (congrArg (· ≫ v'.hom) hρ₁).symm.trans hρv.symm
    · change τ ≫ w'.hom = lift τ₁ (arcMap u * (discOverMap i ≫ a)) ≫ E'.act
      rw [GrpObj.RightAction.act_mul, hu, ← GrpObj.RightAction.act_mul, inv_mul_cancel,
        GrpObj.RightAction.act_one_point]
    · refine (Category.assoc _ _ _).symm.trans ?_
      change (puncturedDiscOverMap p ≫ puncturedDiscOverMap i) ≫ b = b
      rw [← puncturedDiscOverMap_comp', hi, puncturedDiscOverMap_id, Category.id_comp]
    · change puncturedDiscInclusion k B ≫ (arcMap u * (discOverMap i ≫ a)) = loopSection k H B g' *
        (puncturedDiscInclusion k B ≫ arcMap v) *
          ((puncturedDiscOverMap i ≫ b) ≫ algHomEquivSpec (π : H →ₐ[k] H'))
      have h1 : puncturedDiscInclusion k B ≫ arcMap v = loopSection k H B (g'⁻¹ *
          ArcGroup.toLoopGroup k H B u * g') := by
        rw [← hv]
        exact (loopSection_toLoopGroup k H B v).symm
      have h2 : puncturedDiscInclusion k B ≫ arcMap u =
          loopSection k H B (ArcGroup.toLoopGroup k H B u) := (loopSection_toLoopGroup k H B u).symm
      have h3 : puncturedDiscInclusion k B ≫ discOverMap i ≫ a = loopSection k H B g' *
          ((puncturedDiscOverMap i ≫ b) ≫ algHomEquivSpec (π : H →ₐ[k] H')) := by
        rw [← Category.assoc, ← puncturedDiscOverMap_comp, Category.assoc, ← hab, ← hg',
          MonObj.comp_mul, Category.assoc]
      rw [MonObj.comp_mul, h3, h1, h2, ← mul_assoc, ← loopSection_mul, ← loopSection_mul]
      rw [← mul_assoc, mul_inv_cancel_left]

end Reduction

end SatakeTheory.HeckeSlices

end
