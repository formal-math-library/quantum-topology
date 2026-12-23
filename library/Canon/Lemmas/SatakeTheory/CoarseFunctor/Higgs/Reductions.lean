import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Induced
import Canon.Lemmas.LanglandsSpectral.LS.GroupRestriction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.MapsAlong
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.PointForm
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Thickenings

/-!
# Deformations of a reduction of a bundle to a smooth subgroup

Let a bundle on a curve have a reduction to a smooth subgroup, with a frame on the disc around a
point, and let the complement of the point be affine.  Every deformation of the bundle with the
reduction is constant on the complement and on the disc.  So the value of a covector on it is that
of the residue form at the point on a tangent vector of the subgroup.

## Main results

* `SatakeTheory.CoarseFunctor.exists_deformationValue_eq_pointForm`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open ClassicalLanglands.CurveBridge DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsSpectral (TorsorMapAlong)
open scoped LaurentSeries MonObj

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'}

section Along

variable {Y Y' : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y}
  {Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) Y'}
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y'}
  {W : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) Y}
  {N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}

/-- Inverse images of a map of torsors along a map of groups. -/
theorem exists_torsorMapAlong_comp (w : TorsorMapAlong π W N) (m : MapOver f Z W)
    (n : MapOver f E N) : ∃ z : TorsorMapAlong π Z E, z.hom ≫ n.hom = m.hom ≫ w.hom := by
  let z := n.isPullback.lift (m.hom ≫ w.hom) Z.proj
    (by rw [Category.assoc, w.hom_proj, m.isPullback.w])
  have hz : z ≫ n.hom = m.hom ≫ w.hom := IsPullback.lift_fst _ _ _ _
  have hz' : z ≫ E.proj = Z.proj := IsPullback.lift_snd _ _ _ _
  refine ⟨⟨z, hz', n.isPullback.hom_ext ?_ ?_⟩, hz⟩
  · rw [act_lift_mapOver, Category.assoc, Category.assoc, hz, reassoc_of% m.act_hom, w.act_hom,
      comp_lift_assoc]
    simp
  · rw [Category.assoc, hz', act_lift_proj, Category.assoc, hz', Z.act_proj]

end Along

/-- Covectors vanish on constant deformations. -/
theorem deformationValue_eq_zero {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {R : CommAlgCat.{u} k} {P : SchemeTorsor G (X ⊗ testScheme R)}
    (ξ : Covector (X := bunStack X G) (bunPoint R P))
    {E : SchemeTorsor G (X ⊗ testScheme (dual R))} (n : MapOver (X ◁ testHom (dualπ R)) P E)
    (N : MapOver (X ◁ testHom (dualι R)) E P) (h : n.hom ≫ N.hom = 𝟙 _) :
    deformationValue ξ n = 0 := by
  refine (deformationValue_eq ξ n (dualι R) N dualι_dualπ
    (n' := MapOver.idMap P (by simp [testHom])) h).trans ?_
  refine (congrArg (familyValue ξ _) (Subtype.ext (LinearMap.ext fun x => ?_))).trans
    (map_zero _)
  exact TrivSqZeroExt.snd_inl R x

/-- Tangent vectors map along a map of groups. -/
theorem exists_tangent_along (π : H →ₐc[k] H') {Q : CommAlgCat.{u} k} (v : tangentSpace k H' Q) :
    ∃ u : tangentSpace k H Q, (∀ a, u.1 a = v.1 (π a)) ∧ groupPoint (A := dual Q) (tangentPoint u) =
      groupPoint (A := dual Q) (tangentPoint v) ≫ algHomEquivSpec (π : H →ₐ[k] H') := by
  have hπ (a : H) : Coalgebra.counit (R := k) (π a) = Coalgebra.counit (R := k) a :=
    CoalgHomClass.counit_comp_apply π a
  let u : tangentSpace k H Q := ⟨v.1 ∘ₗ (π : H →ₐ[k] H').toLinearMap, fun a b => by
    have h := v.2 (π a) (π b)
    rw [hπ, hπ, ← map_mul] at h
    exact h⟩
  refine ⟨u, fun _ => rfl, Eq.trans (congrArg algHomEquivSpec (AlgHom.ext fun a => ?_))
    (algHomEquivSpec_comp _ _)⟩
  exact TrivSqZeroExt.ext ((fst_tangentAlgHom u a).trans ((congrArg _ (hπ a).symm).trans
    (fst_tangentAlgHom v (π a)).symm)) rfl

namespace DiscCover

variable {X : Over (Spec (CommRingCat.of k))} {R Q : CommAlgCat.{u} k}
  {C : DiscCover (X ⊗ testScheme R)}

/-- A deformation of a reduction that is constant on the open and on the disc, where it differs by a
loop of the subgroup from the constant one, has the value of the residue form on this loop. -/
theorem deformationValue_eq_residueForm_of_loop [QuasiCompact X.hom]
    [Algebra.FinitePresentation k H] (r : R ⟶ Q) {u : C.punctured ⟶ testScheme Q}
    (hu : u ≫ testHom r = C.puncι ≫ snd X (testScheme R))
    {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R)}
    (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R E))
    {Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ testScheme R)}
    (z : TorsorMapAlong π Z E)
    {N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme (dual R))}
    {W : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ testScheme (dual R))}
    (w : TorsorMapAlong π W N) (m : MapOver (X ◁ testHom (dualπ R)) Z W)
    (n : MapOver (X ◁ testHom (dualπ R)) E N) (h : z.hom ≫ n.hom = m.hom ≫ w.hom)
    {ρ : C.disc ⟶ Z.tot} (hρ : ρ ≫ Z.proj = C.discι) {σ : C.disc ⟶ E.tot}
    (hσ : σ ≫ E.proj = C.discι) (hσρ : σ = ρ ≫ z.hom)
    (α : MapOver C.thick.offι ((Z.pullback C.offι).pullback C.thickFst.off) W)
    (hα : (constantMap (Z.pullback C.offι)).hom ≫ α.hom =
      ((MapOver.ofPullback Z C.offι).comp m).hom)
    {ρ' : C.thick.disc ⟶ W.tot} (hρ' : ρ' ≫ W.proj = C.thick.discι)
    (hρm : C.closed.disc ≫ ρ' = ρ ≫ m.hom) {v : tangentSpace k H' Q}
    (hv : (lift (constantFrame (C.puncturedFrame_proj Z hρ)) (loop r u hu v) ≫
      SchemeTorsor.act _) ≫ α.hom = C.thick.toDisc ≫ ρ') {t : tangentSpace k H Q}
    (ht : ∀ a, t.1 a = v.1 (π a)) : deformationValue ξ n =
      residueForm r u hu (.ofFrame C E hσ) (C.puncturedFrame_proj E hσ) ξ t := by
  obtain ⟨z₁, hz₁⟩ := exists_torsorMapAlong_comp z (MapOver.ofPullback Z C.offι)
    (MapOver.ofPullback E C.offι)
  obtain ⟨z₂, hz₂⟩ := exists_torsorMapAlong_comp z₁ (MapOver.ofPullback _ C.thickFst.off)
    (MapOver.ofPullback _ C.thickFst.off)
  obtain ⟨β, hβ⟩ := exists_mapOver_along z₂ w α
  -- the constant deformation
  let b := MapOver.ofPullback E (X ◁ testHom (dualι R))
  let n' := b.lift (MapOver.idMap E rfl) (X ◁ testHom (dualπ R))
    (by rw [whiskerLeft_testHom_comp, dualι_dualπ]; simp [testHom])
  have hn' : n'.hom ≫ b.hom = 𝟙 _ := MapOver.lift_hom_fst _ _ _ _
  let β' := b.lift ((MapOver.ofPullback _ C.thickFst.off).comp (MapOver.ofPullback E C.offι))
    C.thick.offι C.thickFst.off_comp.symm
  have hβ' : β'.hom ≫ b.hom = _ := MapOver.lift_hom_fst _ _ _ _
  let s' := b.isPullback.lift (C.thickFst.disc ≫ σ) C.thick.discι
    (by rw [Category.assoc, hσ, C.thickFst.disc_comp])
  have hs' : s' ≫ b.hom = _ := IsPullback.lift_fst _ _ _ _
  have hs'' : s' ≫ (E.pullback _).proj = C.thick.discι := IsPullback.lift_snd _ _ _ _
  -- the frames on the punctured disc
  let τ := C.puncturedFrame Z hρ
  have hτ : τ ≫ Z.pullbackFst C.offι = C.toDisc ≫ ρ := IsPullback.lift_fst _ _ _ _
  let κ₀ := constantFrame (C.puncturedFrame_proj Z hρ)
  let κ := lift κ₀ (loop r u hu v) ≫ ((Z.pullback C.offι).pullback C.thickFst.off).act
  have hκ' : κ ≫ ((Z.pullback C.offι).pullback C.thickFst.off).proj = C.thick.toOff := by
    rw [act_lift_proj, constantFrame_proj]
  obtain ⟨t', ht', htv⟩ := exists_tangent_along π v
  obtain rfl : t' = t := Subtype.ext (LinearMap.ext fun a => (ht' a).trans (ht a).symm)
  have h0 : κ₀ ≫ z₂.hom ≫ β'.hom = C.thick.toDisc ≫ s' := by
    refine b.isPullback.hom_ext ?_ ?_
    · have h1 : κ₀ ≫ (Z.pullback C.offι).pullbackFst C.thickFst.off = C.thickFst.punctured ≫ τ :=
        constantFrame_fst _
      have h2 : κ₀ ≫ z₂.hom ≫ β'.hom ≫ b.hom =
          (κ₀ ≫ (Z.pullback C.offι).pullbackFst C.thickFst.off) ≫ Z.pullbackFst C.offι ≫ z.hom := by
        rw [hβ', Category.assoc]
        refine congrArg (κ₀ ≫ ·) ((Category.assoc _ _ _).symm.trans ?_)
        exact (congrArg (· ≫ E.pullbackFst C.offι) hz₂).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) hz₁))
      rw [Category.assoc, Category.assoc, h2, h1, Category.assoc, reassoc_of% hτ, Category.assoc,
        hs', hσρ, ← Category.assoc, C.thickFst.punctured_comp_toDisc, Category.assoc]
    · rw [Category.assoc, Category.assoc, β'.isPullback.w, ← Category.assoc z₂.hom, z₂.hom_proj,
        ← Category.assoc, constantFrame_proj, Category.assoc, hs'', C.thick.isPullback.w]
  refine (deformationValue_eq_add_residueForm r u hu (.ofFrame C E hσ)
    (C.puncturedFrame_proj E hσ) ξ t' n n' (s := ρ' ≫ w.hom) ?_ ?_ hs'' β β'
    (constantMap (E.pullback C.offι)) ?_ ?_ (κ := κ ≫ z₂.hom) ?_ ?_ ?_).trans ?_
  · rw [Category.assoc, w.hom_proj, hρ']
  · rw [← Category.assoc, hρm, Category.assoc, ← h, ← Category.assoc, ← hσρ]
    rfl
  · refine hom_eq_of_along z₁ (n := (MapOver.ofPullback E C.offι).comp n)
      (n' := (constantMap (E.pullback C.offι)).compOver β C.closed.off_comp) ?_
    have h1 : z₁.hom ≫ (constantMap (E.pullback C.offι)).hom =
        (constantMap (Z.pullback C.offι)).hom ≫ z₂.hom := by
      refine ((E.pullback C.offι).isPullback_pullbackFst C.thickFst.off).hom_ext ?_ ?_
      · rw [Category.assoc, constantMap_fst, Category.comp_id, Category.assoc]
        refine Eq.trans ?_ (congrArg ((constantMap _).hom ≫ ·) hz₂).symm
        exact ((congrArg (· ≫ z₁.hom) (constantMap_fst (P := Z.pullback C.offι))).trans
          (Category.id_comp _)).symm.trans (Category.assoc _ _ _)
      · rw [Category.assoc, (constantMap _).isPullback.w, ← Category.assoc, z₁.hom_proj,
          Category.assoc, z₂.hom_proj, (constantMap _).isPullback.w]
    change z₁.hom ≫ (MapOver.ofPullback E C.offι).hom ≫ n.hom = z₁.hom ≫ (constantMap _).hom ≫ β.hom
    rw [reassoc_of% hz₁, h, reassoc_of% h1, hβ, reassoc_of% hα]
    rfl
  · exact congrArg MapOver.hom (b.hom_ext_of_comp (m := (MapOver.ofPullback E C.offι).comp n')
      (m' := (constantMap (E.pullback C.offι)).compOver β' C.closed.off_comp) (by
        change ((MapOver.ofPullback E C.offι).hom ≫ n'.hom) ≫ b.hom =
          ((constantMap _).hom ≫ β'.hom) ≫ b.hom
        rw [Category.assoc, hn', Category.assoc, hβ', Category.comp_id]
        refine Eq.trans ?_ (Category.assoc _ _ _)
        exact ((congrArg (· ≫ E.pullbackFst C.offι)
          (constantMap_fst (P := E.pullback C.offι))).trans (Category.id_comp _)).symm))
  · rw [Category.assoc, z₂.hom_proj, hκ']
  · rw [Category.assoc, hβ, ← Category.assoc, hv, Category.assoc]
  · have h1 : loop r u hu t' = loop r u hu v ≫ algHomEquivSpec (π : H →ₐ[k] H') :=
      (congrArg (_ ≫ ·) htv).trans (Category.assoc _ _ _).symm
    rw [h1, ← h0, act_lift_along, act_lift_mapOver, Category.assoc]
  · exact (congrArg (· + _) (deformationValue_eq_zero ξ n' b hn')).trans (zero_add _)

/-- **Deformations of a torsor of a smooth group** are constant on the open and on the disc if these
are affine, so they differ from the constant one by a loop `1 + ε v`. -/
theorem exists_loop_of_deformation [Algebra.Smooth k H'] [IsAffine C.off.left]
    [IsAffine C.disc.left] (r : R ⟶ Q) {u : C.punctured ⟶ testScheme Q} (hu' : IsIso u)
    (hu : u ≫ testHom r = C.puncι ≫ snd X (testScheme R))
    {Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ testScheme R)}
    {W : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ testScheme (dual R))}
    (m : MapOver (X ◁ testHom (dualπ R)) Z W) {ρ : C.disc ⟶ Z.tot} (hρ : ρ ≫ Z.proj = C.discι) :
    ∃ (v : tangentSpace k H' Q)
      (α : MapOver C.thick.offι ((Z.pullback C.offι).pullback C.thickFst.off) W)
      (ρ' : C.thick.disc ⟶ W.tot), (constantMap (Z.pullback C.offι)).hom ≫ α.hom =
          ((MapOver.ofPullback Z C.offι).comp m).hom ∧ ρ' ≫ W.proj = C.thick.discι ∧
        C.closed.disc ≫ ρ' = ρ ≫ m.hom ∧
          (lift (constantFrame (C.puncturedFrame_proj Z hρ)) (loop r u hu v) ≫
            SchemeTorsor.act _) ≫ α.hom = C.thick.toDisc ≫ ρ' := by
  obtain ⟨ρ', hρ', hρm⟩ := exists_thick_frame (C := C) (E := W) (s := ρ ≫ m.hom)
    (by rw [Category.assoc, m.isPullback.w, ← Category.assoc, hρ])
  obtain ⟨α, hα⟩ := exists_constantMap_comp (C := C) ((MapOver.ofPullback Z C.offι).comp m)
  let κ₀ := constantFrame (C.puncturedFrame_proj Z hρ)
  let κ := α.isPullback.lift (C.thick.toDisc ≫ ρ') C.thick.toOff
    (by rw [Category.assoc, hρ', C.thick.isPullback.w])
  have hκ : κ ≫ α.hom = C.thick.toDisc ≫ ρ' := IsPullback.lift_fst _ _ _ _
  have hκ' : κ ≫ ((Z.pullback C.offι).pullback C.thickFst.off).proj = C.thick.toOff :=
    IsPullback.lift_snd _ _ _ _
  obtain ⟨δ, hδ, -⟩ := SchemeTorsor.existsUnique_translation _ κ₀ κ
    ((constantFrame_proj _).trans hκ'.symm)
  have hδ' : C.closed.punctured ≫ δ = 1 := by
    refine (SchemeTorsor.existsUnique_translation _ (C.closed.punctured ≫ κ₀)
      (C.closed.punctured ≫ κ₀) rfl).unique ?_ (GrpObj.RightAction.act_one_point _ _)
    rw [← comp_lift_assoc, hδ, ← closed_constantFrame (C.puncturedFrame_proj Z hρ)]
    refine α.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, hκ, ← Category.assoc, C.closed.punctured_comp_toDisc, Category.assoc,
        hρm, Category.assoc, hα]
      have hτ : C.puncturedFrame Z hρ ≫ Z.pullbackFst C.offι = C.toDisc ≫ ρ :=
        IsPullback.lift_fst _ _ _ _
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m.hom) hτ.symm) |>.trans
        (Category.assoc _ _ _)
    · rw [Category.assoc, hκ', C.closed.punctured_comp_toOff, Category.assoc,
        (constantMap _).isPullback.w, ← Category.assoc, C.puncturedFrame_proj]
  obtain ⟨v, rfl⟩ := exists_loop_eq r u hu hδ'
  exact ⟨v, α, ρ', hα, hρ', hρm, (congrArg (· ≫ α.hom) hδ).trans hκ⟩

/-- **Deformations of a reduction to a smooth subgroup** have the values of the residue form on
tangent vectors of the subgroup, if the open and the disc are affine. -/
theorem exists_deformationValue_eq_residueForm [Algebra.Smooth k H'] [QuasiCompact X.hom]
    [Algebra.FinitePresentation k H] [IsAffine C.off.left] [IsAffine C.disc.left] (r : R ⟶ Q)
    {u : C.punctured ⟶ testScheme Q} (hu' : IsIso u)
    (hu : u ≫ testHom r = C.puncι ≫ snd X (testScheme R))
    {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R)}
    (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R E))
    {Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ testScheme R)}
    (z : TorsorMapAlong π Z E)
    {N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme (dual R))}
    {W : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ testScheme (dual R))}
    (w : TorsorMapAlong π W N) (m : MapOver (X ◁ testHom (dualπ R)) Z W)
    (n : MapOver (X ◁ testHom (dualπ R)) E N) (h : z.hom ≫ n.hom = m.hom ≫ w.hom)
    {ρ : C.disc ⟶ Z.tot} (hρ : ρ ≫ Z.proj = C.discι) {σ : C.disc ⟶ E.tot}
    (hσ : σ ≫ E.proj = C.discι) (hσρ : σ = ρ ≫ z.hom) :
    ∃ (t : tangentSpace k H Q) (v : tangentSpace k H' Q), (∀ a, t.1 a = v.1 (π a)) ∧
      deformationValue ξ n =
        residueForm r u hu (.ofFrame C E hσ) (C.puncturedFrame_proj E hσ) ξ t := by
  obtain ⟨v, α, ρ', hα, hρ', hρm, hv⟩ := exists_loop_of_deformation r hu' hu m hρ
  obtain ⟨t, ht, -⟩ := exists_tangent_along π v
  exact ⟨t, v, ht, deformationValue_eq_residueForm_of_loop r hu ξ z w m n h hρ hσ hσρ α hα hρ' hρm
    hv ht⟩

end DiscCover

variable {X : Over (Spec (CommRingCat.of k))} {V : X.left.Opens} [IsAlgClosed k]
  [IsSmoothProjectiveCurve X.hom] {s : Γ(X.left, V)} (hV : IsAffineOpen V)
  (hs : IsCoordinate X.hom s) {A : CommAlgCat.{u} k} {x : testScheme A ⟶ X}
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V) [Algebra.FinitePresentation k H]

/-- **Deformations of a reduction to a smooth subgroup** only differ from the constant one by a
loop of the subgroup around one point, if the complement of the point is affine. -/
theorem exists_deformationValue_eq_pointForm [Algebra.Smooth k H']
    [IsAffine (pointCover hx hV hs).off.left]
    {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme A)}
    (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint A E))
    {Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ testScheme A)}
    (z : TorsorMapAlong π Z E)
    {N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme (dual A))}
    {W : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ testScheme (dual A))}
    (w : TorsorMapAlong π W N) (m : MapOver (X ◁ testHom (dualπ A)) Z W)
    (n : MapOver (X ◁ testHom (dualπ A)) E N) (h : z.hom ≫ n.hom = m.hom ≫ w.hom)
    {ρ : discOver k A ⟶ Z.tot} (hρ : ρ ≫ Z.proj = (pointCover hx hV hs).discι)
    {σ : discOver k A ⟶ E.tot} (hσ : σ ≫ E.proj = (pointCover hx hV hs).discι)
    (hσρ : σ = ρ ≫ z.hom) :
    ∃ (u : tangentSpace k H (A : Type u)⸨X⸩) (v : tangentSpace k H' (A : Type u)⸨X⸩),
      (∀ a, u.1 a = v.1 (π a)) ∧ deformationValue ξ n = pointForm hV hs hx hσ ξ u := by
  have : IsAffine (pointCover hx hV hs).disc.left := inferInstanceAs (IsAffine (Spec _))
  exact DiscCover.exists_deformationValue_eq_residueForm (C := pointCover hx hV hs) (laurentConst A)
    (inferInstanceAs (IsIso (𝟙 (puncturedDiscOver k A)))) (pointCover_puncι_snd hV hs hx) ξ z w m n
    h hρ hσ hσρ

end SatakeTheory.CoarseFunctor

end
