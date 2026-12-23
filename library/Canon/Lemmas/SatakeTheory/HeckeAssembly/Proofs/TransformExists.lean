import Canon.LanglandsStatement.Hecke.Functor
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.SatakeTheory.Hecke.Proofs.TargetAdjointable
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorFamilies
import Canon.Lemmas.SatakeTheory.HeckeAssembly.Proofs.TwistedProducts

/-!
# Hecke functors exist

For a reductive group on a smooth projective curve the Hecke functors of every family of kernels
have values at every family of sheaves: the tensor product of `h^*F` and `r^*M` is twisted by both
lines and pullback along `h'` has a left adjoint.

## Main results

* `SatakeTheory.exists_isHeckeTransform`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry SSet InfinityCat

noncomputable section

namespace SatakeTheory

/-- **Composites of natural transformations exist.** -/
theorem exists_isCompositeTransformation {K E : SSet.{u}} [Quasicategory E] (a b : K ⊗ Δ[1] ⟶ E)
    (h : ι₁ ≫ a = ι₀ ≫ b) :
    ∃ c, IsCompositeTransformation a b c ∧ ι₀ ≫ c = ι₀ ≫ a ∧ ι₁ ≫ c = ι₁ ≫ b := by
  obtain ⟨c, c₀, c₁, hc⟩ := MapEdge.exists_cls_eq (MapEdge.cls a rfl h ≫ MapEdge.cls b rfl rfl)
  exact ⟨c, (MapEdge.cls_comp_cls_iff a b c rfl h rfl rfl c₀ c₁).1 hc.symm, c₀, c₁⟩

/-- The component of a family of coCartesian edges at an object lies over the edge of the base. -/
theorem app_component {K E B : SSet.{u}} {q : E ⟶ B} {f : B _⦋1⦌} {h : K ⊗ Δ[1] ⟶ E}
    (hh : IsCoCartesianTransformation q f h) (v : K _⦋0⦌) :
    q.app _ (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h)) = f := by
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hh.1, lift_snd_assoc, Category.id_comp,
    Equiv.apply_symm_apply]

/-- Values of a map from a subcomplex. -/
theorem app_val_eq {K D E : SSet.{u}} {A : D.Subcomplex} (f : K ⟶ A) (g : D ⟶ E) (v : K _⦋0⦌) :
    g.app _ (f.app _ v).1 = (f ≫ A.ι ≫ g).app _ v :=
  rfl

section

variable {k : Type u} [Field k] [CharZero k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [IsSeparated X.hom] {ι : Type u} [Fintype ι] (L : StackLine (bunStack X G))
  {H : ClassicalPrestack k} (ρ : StackLine H)
  (r : (heckeStack X G ι).toBasedCategory ⥤ᵇ H.toBasedCategory) {T : ClassicalPrestack k}
  (g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)

/-- Negation of the second root, as an element of the centre. -/
def negSndCentre : (heckeGerbe L ρ r g).baseCenter :=
  ⟨{ app := heckeGerbeNegSnd L ρ r g
     naturality := fun _ _ m => ClassicalPrestack.FiberProductPoint.Hom.ext
       (ClassicalPrestack.FiberProductPoint.Hom.ext
         ((Category.comp_id _).trans (Category.id_comp _).symm)
         ((gerbeNeg (ρ.pullback r)).hom.naturality m.fst.snd))
       ((Category.comp_id _).trans (Category.id_comp _).symm) },
    fun _ => (heckeStack X G ι).p.map_id _⟩

omit [CharZero k] in
theorem negSndCentre_mul_self : negSndCentre L ρ r g * negSndCentre L ρ r g = 1 :=
  Subtype.ext (NatTrans.ext (funext fun P => ClassicalPrestack.FiberProductPoint.Hom.ext
    (ClassicalPrestack.FiberProductPoint.Hom.ext (Category.id_comp _)
      ((gerbeNeg (ρ.pullback r)).hom_inv_id_app P.fst.snd)) (Category.id_comp _)))

omit [CharZero k] in
/-- Along `h` negation of the first root is negation of the root of the line. -/
theorem heckeGerbeSource_map_negFst (P : (heckeGerbe L ρ r g).obj) :
    (heckeGerbeSource L ρ r g).map (heckeGerbeNegFst L ρ r g P) =
      prodNeg L T ((heckeGerbeSource L ρ r g).obj P) := by
  refine ClassicalPrestack.FiberProductPoint.Hom.ext ?_ rfl
  exact SquareRootPoint.Hom.ext ((heckeSource X G ι).map_id _) rfl

omit [CharZero k] in
/-- Along `h` negation of the second root is the identity. -/
theorem heckeGerbeSource_map_negSnd (P : (heckeGerbe L ρ r g).obj) :
    (heckeGerbeSource L ρ r g).map (heckeGerbeNegSnd L ρ r g P) = 𝟙 _ := by
  refine ClassicalPrestack.FiberProductPoint.Hom.ext ?_ rfl
  exact SquareRootPoint.Hom.ext ((heckeSource X G ι).map_id _) rfl

omit [CharZero k] in
/-- Along `r` negation of the first root is the identity. -/
theorem heckeGerbeLocal_map_negFst (P : (heckeGerbe L ρ r g).obj) :
    (heckeGerbeLocal L ρ r g).map (heckeGerbeNegFst L ρ r g P) = 𝟙 _ :=
  SquareRootPoint.Hom.ext (r.map_id _) rfl

omit [CharZero k] in
/-- Along `r` negation of the second root is negation of the root of `ρ`. -/
theorem heckeGerbeLocal_map_negSnd (P : (heckeGerbe L ρ r g).obj) :
    (heckeGerbeLocal L ρ r g).map (heckeGerbeNegSnd L ρ r g P) =
      negHom ((heckeGerbeLocal L ρ r g).obj P) :=
  SquareRootPoint.Hom.ext (r.map_id _) rfl

variable {K : SSet.{u + 1}} (M : K ⟶ halfTwisted ρ) (F : K ⟶ halfTwistedProd L T)

/-- **The tensor product of `h^*F` and `r^*M` is twisted by both lines.** -/
theorem range_le_heckeTwisted {x pr b t}
    (h : IsPointwiseTensorOf (Prestack.qcohProj (heckeGerbe L ρ r g).deRham)
      (heckeFactors L ρ r g M F) x pr b t) :
    Subcomplex.range b ≤ heckeTwisted L ρ r g := by
  refine range_le_fullSubcomplex _ ?_
  intro v
  let A := heckeFactors L ρ r g M F
  let π (i : Fin 2) := MapEdge.component (pr i) (h.1.ι₀_proj i) (h.1.ι₁_proj i) v
  let θ := MapEdge.component t h.2.1.ι₀_eq h.2.1.ι₁_eq v
  have hπ (i : Fin 2) : IsCoCartesianEdge (Prestack.qcohProj (heckeGerbe L ρ r g).deRham)
      (π i).edge ∧ (Prestack.qcohProj (heckeGerbe L ρ r g).deRham).app _ (π i).edge =
        (NFin.rho.{u + 1} 2 i).edge :=
    ⟨(h.1.isCoCartesian i).2 v, app_component (h.1.isCoCartesian i) v⟩
  have hθ : IsCoCartesianEdge (Prestack.qcohProj (heckeGerbe L ρ r g).deRham) θ.edge ∧
      (Prestack.qcohProj (heckeGerbe L ρ r g).deRham).app _ θ.edge =
        (NFin.fold.{u + 1} 2).edge :=
    ⟨h.2.2.2 v, app_component h.2.2 v⟩
  rintro e (he | he)
  · refine isNegatedBy_tensor (heckeGerbe L ρ r g) (negFstCentre L ρ r g)
      (negFstCentre_mul_self L ρ r g) π hπ θ hθ 0 ?_ (fun i hi => ?_) e he
    · exact (vertex_mem_fullSubcomplex_iff _).1 (range_dmodPullback_negatedSheaves_le
        (heckeGerbeSource L ρ r g)
        (fun _ he => automorphismLoops_image _ (heckeGerbeSource_map_negFst L ρ r g) he)
          (op ⦋0⦌) ⟨F.app _ v, rfl⟩)
    · obtain rfl : i = 1 := by omega
      exact ⟨squareRootGerbe ρ, heckeGerbeLocal L ρ r g, (M.app _ v).1, heckeGerbeLocal_map_negFst L ρ r g,
        app_val_eq M _ v⟩
  · refine isNegatedBy_tensor (heckeGerbe L ρ r g) (negSndCentre L ρ r g)
      (negSndCentre_mul_self L ρ r g) π hπ θ hθ 1 ?_ (fun i hi => ?_) e he
    · exact (vertex_mem_fullSubcomplex_iff _).1 (range_dmodPullback_negatedSheaves_le
        (heckeGerbeLocal L ρ r g)
        (fun _ he => automorphismLoops_image _ (heckeGerbeLocal_map_negSnd L ρ r g) he)
          (op ⦋0⦌) ⟨M.app _ v, rfl⟩)
    · obtain rfl : i = 0 := by omega
      exact ⟨(squareRootGerbe L).prod T, heckeGerbeSource L ρ r g, (F.app _ v).1, heckeGerbeSource_map_negSnd L ρ r g,
        app_val_eq F _ v⟩

variable (φ : StackLine.Iso ((L.pullback (heckeSource X G ι)).tensor (ρ.pullback r))
  (L.pullback (heckeModified X G ι)))

/-- **Hecke functors exist** where pullback along `h'` has a left adjoint that keeps the twists. -/
theorem exists_isHeckeTransform_of_leftAdjointRestricts
    (h : LeftAdjointRestricts
      (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (heckeGerbeTarget L ρ r g φ)))
      (heckeTwisted L ρ r g) (halfTwistedProd L T)) :
    ∃ N x pr u, IsHeckeTransform L ρ r g φ M F N x pr u := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := Prestack.isSymmetricMonoidal_qcohProj hm (heckeGerbe L ρ r g).deRham
  have : Quasicategory (Prestack.QCohTensor (heckeGerbe L ρ r g).deRham : SSet.{u + 1}) :=
    Operators.quasicategory_total ⟨_, Prestack.qcohProj (heckeGerbe L ρ r g).deRham, this⟩
  obtain ⟨hC, hD, ⟨l, ⟨adj⟩⟩, hl⟩ := h
  obtain ⟨x, pr, b, t, hb⟩ := exists_isPointwiseTensorOf
    (Prestack.qcohProj (heckeGerbe L ρ r g).deRham) (heckeFactors L ρ r g M F)
  let c := Subcomplex.lift b (range_le_heckeTwisted L ρ r g M F hb)
  have hc : c ≫ (heckeTwisted L ρ r g).ι = b := Subcomplex.lift_ι _ _
  let P : Set ((Prestack.QCoh (heckeGerbe L ρ r g).deRham : SSet.{u + 1}) _⦋0⦌) :=
    {F | ∀ e ∈ automorphismLoops (heckeGerbeNegFst L ρ r g) ∪
      automorphismLoops (heckeGerbeNegSnd L ρ r g),
        Prestack.IsNegatedBy (heckeGerbe L ρ r g).deRham F e}
  let Q : Set ((Prestack.QCoh ((squareRootGerbe L).prod T).deRham : SSet.{u + 1}) _⦋0⦌) :=
    {F | ∀ e ∈ automorphismLoops (prodNeg L T),
      Prestack.IsNegatedBy ((squareRootGerbe L).prod T).deRham F e}
  have hP : ∀ M ∈ P, l.hom.app _ M ∈ Q := fun M hM => (vertex_mem_fullSubcomplex_iff _).1
    (hl l adj (op ⦋0⦌) ⟨⟨M, (vertex_mem_fullSubcomplex_iff _).2 hM⟩, rfl⟩)
  have hQ : ∀ M ∈ Q, (Prestack.underlyingPullback
      (ClassicalPrestack.deRhamMap (heckeGerbeTarget L ρ r g φ))).app _ M ∈ P := fun M hM =>
    (vertex_mem_fullSubcomplex_iff _).1 (range_dmodPullback_heckeGerbeTarget_le L ρ r g φ (op ⦋0⦌)
      ⟨⟨M, (vertex_mem_fullSubcomplex_iff _).2 hM⟩, rfl⟩)
  let adj' := adj.restrict hP hQ
  have hC' : Quasicategory (heckeTwisted L ρ r g : SSet.{u + 1}) := quasicategory_fullSubcomplex P
  have hB' : Quasicategory (halfTwistedProd L T : SSet.{u + 1}) := quasicategory_fullSubcomplex Q
  let l' : (⟨_, hC'⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hB'⟩ := fullQCatMap l hP
  let a : Adjunction l' (ObjectProperty.homMk (heckePullback L ρ r g φ)) := adj'
  obtain ⟨γ, hγ₀, hγ₁, hγ⟩ := areNaturallyEquivalent_refl (c ≫ l'.hom)
  obtain ⟨η, hη, hη₀, -⟩ := exists_isCompositeTransformation ((c ▷ Δ[1]) ≫ a.unit)
    (γ ≫ heckePullback L ρ r g φ) (by
      rw [ι₁_comp_assoc, a.ι₁_unit, ← Category.assoc, ← Category.assoc, hγ₀]
      rfl)
  obtain ⟨u, hu, -⟩ := exists_isCompositeTransformation t (η ≫ (heckeTwisted L ρ r g).ι ≫
    (Prestack.QCoh (heckeGerbe L ρ r g).deRham).ι) (by
      rw [hb.2.1.ι₁_eq, ← Category.assoc, hη₀, ι₀_comp_assoc, a.ι₀_unit]
      exact (congrArg (· ≫ (Prestack.QCoh (heckeGerbe L ρ r g).deRham).ι) hc.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (· ≫ _) (Category.comp_id c).symm)))
  refine ⟨c ≫ l'.hom, x, pr, u, hC', hB', l', a, c, t, γ, η, ?_, hγ₀, hγ₁, hγ, hη, hu⟩
  rwa [hc]

end

section Reductive

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type u} [Fintype ι]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))
  {Hl : ClassicalPrestack k} (ρ : StackLine Hl)
  (r : (heckeStack X ((Spec (.of H)).asOver (Spec (.of k))) ι).toBasedCategory ⥤ᵇ
    Hl.toBasedCategory)
  {T : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType T.hom] {κ : Type u} [Finite κ]
  (g : (pointsStack T κ).toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)
  (φ : StackLine.Iso ((L.pullback (heckeSource X _ ι)).tensor (ρ.pullback r))
    (L.pullback (heckeModified X _ ι)))
  {K : SSet.{u + 1}} (M : K ⟶ halfTwisted ρ) (F : K ⟶ halfTwistedProd L (pointsStack T κ))

include hG in
/-- **Hecke functors exist** for a reductive group on a smooth projective curve. -/
theorem exists_isHeckeTransform : ∃ N x pr u, IsHeckeTransform L ρ r g φ M F N x pr u :=
  exists_isHeckeTransform_of_leftAdjointRestricts L ρ r g M F φ
    (SatakeTheory.Hecke.heckePushforward_clauses hG L ρ r g φ).2.1

end Reductive

end SatakeTheory
