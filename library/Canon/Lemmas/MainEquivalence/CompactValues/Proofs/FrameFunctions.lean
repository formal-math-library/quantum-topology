import Canon.Lemmas.MainEquivalence.CompactValues.FrameSystems
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FrameStacks
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.LocalSystemPairs
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.SheafVectors
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.FullSheaves
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.MatrixFunctions
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.RestrictedLabels
import Canon.Lemmas.MainEquivalence.LinearFunctions.TransportedPairings

/-!
# Functions on frames of local systems

Let `M ⟶ L` be a closed subgroup and `σ` a family of local systems for `M`.  The local systems for
`M` with an isomorphism of their images with those of `σ` form an affine family.  A function on it
is a matrix function: a vector of a representation of `L` that `M` fixes, and a linear form on its
values at a point for `σ`.  The linear form is the pairing with a vector of the dual representation,
so the function is a pairing of two labels.

## Main results

* `SatakeTheory.MainEquivalence.exists_frameMatrix`: functions on frames as matrix functions.
* `SatakeTheory.MainEquivalence.exists_frameFunction_eq`: functions on frames as pairings.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne
  HopfAlgebra MonoidalCategory SatakeTheory.CoarseFunctor _root_.MainEquivalence Functor.LaxMonoidal
  Functor.OplaxMonoidal

attribute [local instance] DivisionRing.toRatAlgebra

namespace SatakeTheory.MainEquivalence

section Vectors

variable {k : Type u} [Field k] [CharZero k] {Y Y' Y'' : Prestack k} {f : Y'' ⟶ Y'} {m : Y' ⟶ Y}
  {m' : Y'' ⟶ Y}

/-- A restriction of a vector restricts to its restriction along the composite. -/
theorem exists_map_restriction_eq (hm : f ≫ m = m') {A : sheafColours Y} (u : 𝟙_ _ ⟶ A)
    {M : sheafColours Y'} (e : (colourPullback m).obj A = M) :
    ∃ h, ε (colourPullback f) ≫ (colourPullback f).map
      (ε (colourPullback m) ≫ (colourPullback m).map u ≫ eqToHom e) =
        ε (colourPullback m') ≫ (colourPullback m').map u ≫ eqToHom h := by
  obtain ⟨j, hj, hj'⟩ := areIdentified_colourPullback hm
  subst e
  obtain ⟨p, hp⟩ := hj' A
  refine ⟨p.symm, ?_⟩
  rw [eqToHom_refl, Category.comp_id]
  exact map_vector_comp_eq j hj' u p.symm

/-- The same for vectors of inverse images. -/
theorem exists_restrictSheafVector_eq {Z : Prestack k} (hm : f ≫ m = m') {A : sheafColours Y}
    (u : 𝟙_ _ ⟶ A) {g : Y' ⟶ Z} {g' : Y'' ⟶ Z} (w : f ≫ g = g') {N : sheafColours Z}
    (e : (colourPullback m).obj A = (colourPullback g).obj N) :
    ∃ h, restrictSheafVector w (ε (colourPullback m) ≫ (colourPullback m).map u ≫ eqToHom e) =
      ε (colourPullback m') ≫ (colourPullback m').map u ≫ eqToHom h := by
  obtain ⟨h, hh⟩ := exists_map_restriction_eq hm u e
  refine ⟨h.trans (colourPullback_obj_of_comp w N).symm, ?_⟩
  rw [restrictSheafVector, ← Category.assoc, hh]
  simp

end Vectors

section Labels

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {H H' : Type u}
  [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] {φ : H →ₐc[k] H'}
  {BM BL S T : Prestack k} {ηL : classifyingPoints k H ⟶ BL.obj}
  {ηM : classifyingPoints k H' ⟶ BM.obj} {v : BM ⟶ BL} {σ : S ⟶ localSystems X BM}
  {x : point k ⟶ schemeDeRham X}

/-- **Two vectors are a map of labels.** -/
theorem exists_map_pointLabels_eq [Algebra.FiniteType k H'] {G : _} {G' : _}
    (hG : IsRealisation ηL G) (hG' : IsRealisation ηM G')
    {e : hG.sheaves ⋙ colourPullback v ≅ restrictRep φ ⋙ hG'.sheaves}
    {w : prod (localSystems X BM) S ⟶ T} {τ τ' : T ⟶ localSystems X BL}
    {θ : valueLabels x hG.sheaves τ τ' ⋙ colourPullback w ≅
      labelFunctor φ hG' x σ ⋙ pointLabels x hG'.sheaves σ} {U U' : FDComod.{u, u} k H} {h₁ h₂}
    (hθ : θ.hom.app (U, U') = δ (colourPullback w) _ _ ≫
      ((eqToHom h₁ ≫ (colourPullback (prod.fst _ _ ≫ evaluationAt x BM)).map (e.hom.app U)) ⊗ₘ
        (eqToHom h₂ ≫ (colourPullback (prod.snd _ _)).map
          ((colourPullback (σ ≫ evaluationAt x BM)).map (e.hom.app U')))))
    (a : 𝟙_ _ ⟶ (colourPullback v).obj (hG.sheaves.obj U))
    (b : 𝟙_ _ ⟶ (colourPullback (σ ≫ evaluationAt x BM)).obj
      ((colourPullback v).obj (hG.sheaves.obj U'))) :
    ∃ κ : 𝟙_ _ ⟶ (labelFunctor φ hG' x σ).obj (U, U'), (ε (pointLabels x hG'.sheaves σ) ≫
      (pointLabels x hG'.sheaves σ).map κ) ≫ θ.inv.app (U, U') = (λ_ _).inv ≫
        ((ε (colourPullback (prod.fst (localSystems X BM) S ≫ evaluationAt x BM)) ≫
          (colourPullback (prod.fst (localSystems X BM) S ≫ evaluationAt x BM)).map a ≫
            eqToHom h₁.symm) ⊗ₘ
          (ε (colourPullback (prod.snd (localSystems X BM) S)) ≫
            (colourPullback (prod.snd (localSystems X BM) S)).map b ≫ eqToHom h₂.symm)) ≫
          μ (colourPullback w) _ _ := by
  have := hG'.full_sheaves
  let r := prod.fst (localSystems X BM) S ≫ evaluationAt x BM
  let r' := prod.snd (localSystems X BM) S
  let P := (hG'.sheaves ⋙ colourPullback (σ ≫ evaluationAt x BM)).essImage
  obtain ⟨κ, hκ⟩ := hG'.sheaves.map_surjective (η hG'.sheaves ≫ a ≫ e.hom.app U)
  let m := b ≫ (colourPullback (σ ≫ evaluationAt x BM)).map (e.hom.app U')
  let l : 𝟙_ P.FullSubcategory ⟶ ((labelFunctor φ hG' x σ).obj (U, U')).2 :=
    ObjectProperty.homMk m
  refine ⟨(κ, l), ?_⟩
  have ha : ε (hG'.sheaves ⋙ colourPullback r) ≫ (hG'.sheaves ⋙ colourPullback r).map κ =
      (ε (colourPullback r) ≫ (colourPullback r).map a ≫ eqToHom h₁.symm) ≫ eqToHom h₁ ≫
        (colourPullback r).map (e.hom.app U) := by
    refine ((Category.assoc _ _ _).trans (congrArg (ε _ ≫ ·) ((Functor.map_comp _ _ _).symm.trans
      (congrArg _ ((congrArg (ε hG'.sheaves ≫ ·) hκ).trans
        (Functor.Monoidal.ε_η_assoc _ _)))))).trans ?_
    simp
  have hb : ε (P.ι ⋙ colourPullback r') ≫ (P.ι ⋙ colourPullback r').map l =
      (ε (colourPullback r') ≫ (colourPullback r').map b ≫ eqToHom h₂.symm) ≫ eqToHom h₂ ≫
        (colourPullback r').map
          ((colourPullback (σ ≫ evaluationAt x BM)).map (e.hom.app U')) := by
    refine ((Category.assoc _ _ _).trans (congrArg (ε _ ≫ ·) ((Functor.map_comp _ _ _).symm.trans
      (congrArg _ (Category.id_comp m))))).trans ?_
    simp [m]
  exact ε_map_comp_inv_eq (P := hG'.sheaves ⋙ colourPullback r) (Q := P.ι ⋙ colourPullback r')
    (W := colourPullback w) (A := (hG.sheaves ⋙ colourPullback (τ ≫ evaluationAt x BL)).obj U)
    (B := (hG.sheaves ⋙ colourPullback (τ' ≫ evaluationAt x BL)).obj U') κ l
    (t := θ.hom.app (U, U')) (t' := θ.inv.app (U, U')) (θ.hom_inv_id_app (U, U')) hθ ha hb

end Labels

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {φ : H →ₐc[k] H'} {BM BL S : Prestack k} {ηL : classifyingPoints k H ⟶ BL.obj}
  {ηM : classifyingPoints k H' ⟶ BM.obj} {v : BM ⟶ BL} {σ : S ⟶ localSystems X BM}

/-- **Functions on frames are matrix functions.** -/
theorem exists_frameMatrix [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] (hH : HopfAlgebra.IsReductive k H)
    (hH' : HopfAlgebra.IsReductive k H') (hφ : Function.Surjective φ)
    (hηL : IsClassifyingStack k H ηL) (hηM : IsClassifyingStack k H' ηM)
    (hv : IsInducedClassifyingMap φ ηM ηL v) (x : point k ⟶ schemeDeRham X)
    {s : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hs : IsStronglyInitial s)
    {G : _} (hG : IsRealisation ηL G)
    (h : (frameSystems v σ ≫ evaluationAt x _) ≫ fibreProduct.snd v (𝟙 BL) =
      fibreProduct.snd (localSystemsMap X v) (σ ≫ localSystemsMap X v) ≫
        (σ ≫ localSystemsMap X v) ≫ evaluationAt x BL)
    (f : 𝟙_ (sheafColours (fibreProduct (localSystemsMap X v) (σ ≫ localSystemsMap X v))) ⟶ 𝟙_ _) :
    ∃ (U : FDComod.{u, u} k H)
      (u : 𝟙_ _ ⟶ (colourPullback (fibreProduct.snd v (𝟙 BL))).obj (hG.sheaves.obj U))
      (w : (colourPullback ((σ ≫ localSystemsMap X v) ≫ evaluationAt x BL)).obj (hG.sheaves.obj U) ⟶
        𝟙_ _), matrixFunction h u w = f := by
  have := hH.1
  have := hH'.1
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := geometricallyConnected_of_isAlgClosed X.hom
  obtain ⟨U, E, hE, u, w, rfl⟩ := exists_eq_matrixFunction_localSystems x hH hH' hηL
    (isClassifyingStack_constantFrame hηL hηM) (isInducedClassifyingMap_constantFrame hv)
    (fibreProduct.leftFibrations_snd v (𝟙 BL)) (isAffineMorphism_frames hH' hφ hηL hηM hv)
    (isPullback_frameSystems v σ) h hs f
  obtain ⟨i⟩ : Nonempty (hG.sheaves.obj U ≅ E) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
      (IsRepresentationClass.unique hηL (hG.isRepresentationClass_sheaves U) hE)
  refine ⟨U, u ≫ (colourPullback _).map i.inv, (colourPullback _).map i.hom ≫ w, ?_⟩
  exact (matrixFunction_comp h _ i.hom w).trans (congrArg (matrixFunction h · w) (by simp))

/-- **Functions on frames are pairings** of representations of the larger group. -/
theorem exists_frameFunction_eq [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] (hH : HopfAlgebra.IsReductive k H)
    (hH' : HopfAlgebra.IsReductive k H') (hφ : Function.Surjective φ)
    (hηL : IsClassifyingStack k H ηL) (hηM : IsClassifyingStack k H' ηM)
    (hv : IsInducedClassifyingMap φ ηM ηL v) (x : point k ⟶ schemeDeRham X)
    {s : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hs : IsStronglyInitial s)
    {G : _} {G' : _} (hG : IsRealisation ηL G) (hG' : IsRealisation ηM G')
    {e : hG.sheaves ⋙ colourPullback v ≅ restrictRep φ ⋙ hG'.sheaves}
    -- the pair of local systems
    {w : prod (localSystems X BM) S ⟶ localSystems X (prod BL BL)}
    {θ : valueLabels x hG.sheaves (localSystemsMap X (prod.fst BL BL))
      (localSystemsMap X (prod.snd BL BL)) ⋙ colourPullback w ≅
        labelFunctor φ hG' x σ ⋙ pointLabels x hG'.sheaves σ}
    (hθ : ∀ U U', ∃ h₁ h₂, θ.hom.app (U, U') = δ (colourPullback w) _ _ ≫
      ((eqToHom h₁ ≫ (colourPullback (prod.fst _ _ ≫ evaluationAt x BM)).map (e.hom.app U)) ⊗ₘ
        (eqToHom h₂ ≫ (colourPullback (prod.snd _ _)).map
          ((colourPullback (σ ≫ evaluationAt x BM)).map (e.hom.app U')))))
    -- the frames
    {ρ : fibreProduct (localSystemsMap X v) (σ ≫ localSystemsMap X v) ⟶ prod (localSystems X BM) S}
    (hρ : ρ = Prestack.prod.lift (fibreProduct.fst _ _) (fibreProduct.snd _ _))
    {Θ : colourPullback (localSystemsMap X (prod.lift (𝟙 BL) (𝟙 BL))) ⋙
        colourPullback (fibreProduct.snd (localSystemsMap X v) (σ ≫ localSystemsMap X v) ≫
          σ ≫ localSystemsMap X v) ≅ colourPullback w ⋙ colourPullback ρ}
    (hΘ : NatTrans.IsMonoidal Θ.hom)
    (hΘ₂ : ∀ N, ∃ h, Θ.hom.app ((colourPullback (localSystemsMap X (prod.snd BL BL))).obj N) =
      eqToHom h)
    (hΘ₁ : ∀ (N : sheafColours (localSystems X BL))
      (x : 𝟙_ _ ⟶ (colourPullback (localSystemsMap X (fibreProduct.snd v (𝟙 BL)))).obj N),
      ∃ h₁ h₂, restrictSheafVector (frameSystems_snd v σ) x ≫ eqToHom h₁ ≫
        Θ.hom.app ((colourPullback (localSystemsMap X (prod.fst BL BL))).obj N) =
          restrictSheafVector (Eq.refl (fibreProduct.fst (localSystemsMap X v)
            (σ ≫ localSystemsMap X v) ≫ localSystemsMap X v)) (restrictSheafVector
              ((localSystemsMap_comp X _ _).symm.trans (congrArg (localSystemsMap X)
                (constantFrame_snd v))) x) ≫ eqToHom h₂)
    (f : 𝟙_ (sheafColours (fibreProduct (localSystemsMap X v) (σ ≫ localSystemsMap X v))) ⟶ 𝟙_ _) :
    ∃ (U U' : FDComod.{u, u} k H) (_ : ExactPairing U' U)
      (κ : 𝟙_ _ ⟶ (labelFunctor φ hG' x σ).obj (U, U')),
      f = ε (pointLabels x hG'.sheaves σ ⋙ colourPullback ρ) ≫
        (pointLabels x hG'.sheaves σ ⋙ colourPullback ρ).map κ ≫
          (colourPullback ρ).map (θ.inv.app (U, U')) ≫ Θ.inv.app _ ≫
            (colourPullback (fibreProduct.snd (localSystemsMap X v) (σ ≫ localSystemsMap X v) ≫
              σ ≫ localSystemsMap X v)).map
                (pairingFunction x hG.sheaves diagonal_fst diagonal_snd (ε_ U' U)) ≫ η _ := by
  have h : (frameSystems v σ ≫ evaluationAt x _) ≫ fibreProduct.snd v (𝟙 BL) =
      fibreProduct.snd (localSystemsMap X v) (σ ≫ localSystemsMap X v) ≫
        (σ ≫ localSystemsMap X v) ≫ evaluationAt x BL := by
    rw [Category.assoc, ← localSystemsMap_comp_evaluationAt, ← Category.assoc, frameSystems_snd,
      Category.assoc]
  obtain ⟨U, u, q, rfl⟩ := exists_frameMatrix hH hH' hφ hηL hηM hv x hs hG h f
  obtain ⟨U', ⟨p⟩⟩ : ∃ U', Nonempty (ExactPairing U' U) :=
    have ⟨d⟩ := FDComod.nonempty_hasRightDual U
    ⟨d.rightDual, ⟨have := d.exact; BraidedCategory.exactPairing_swap U d.rightDual⟩⟩
  let V := localSystemsMap X v
  let Δ := localSystemsMap X (prod.lift (𝟙 BL) (𝟙 BL))
  let τ := localSystemsMap X (prod.fst BL BL) ≫ evaluationAt x BL
  let τ' := localSystemsMap X (prod.snd BL BL) ≫ evaluationAt x BL
  let E := hG.sheaves ⋙ colourPullback (𝟙 (localSystems X BL) ≫ evaluationAt x BL)
  let : ExactPairing (E.obj U') (E.obj U) := Functor.Monoidal.mapExactPairing E U' U
  obtain ⟨c, hc, hc'⟩ := areIdentified_colourPullback (Eq.refl (fibreProduct.snd V (σ ≫ V) ≫ σ ≫ V))
  obtain ⟨y, hy, hy'⟩ := areIdentified_colourPullback
    (show ρ ≫ prod.snd _ _ = fibreProduct.snd V (σ ≫ V) by rw [hρ, Prestack.prod.lift_snd])
  -- the pairing of two vectors
  have hA : (colourPullback Δ).obj ((colourPullback τ).obj (hG.sheaves.obj U)) = E.obj U :=
    (colourPullback_obj_of_comp (by rw [← diagonal_fst, Category.assoc]) _).symm
  have hB : (colourPullback Δ).obj ((colourPullback τ').obj (hG.sheaves.obj U')) = E.obj U' :=
    (colourPullback_obj_of_comp (by rw [← diagonal_snd, Category.assoc]) _).symm
  have hΘB : ∃ h, Θ.hom.app ((colourPullback τ').obj (hG.sheaves.obj U')) = eqToHom h := by
    rw [colourPullback_obj_of_comp rfl]
    exact hΘ₂ _
  have hq : (colourPullback (σ ≫ V)).obj (E.obj U) =
      (colourPullback ((σ ≫ V) ≫ evaluationAt x BL)).obj (hG.sheaves.obj U) :=
    (colourPullback_obj_of_comp (by rw [Category.id_comp]) _).symm
  obtain ⟨w', hw'⟩ := exists_pairing_transport_eq (P := E.obj U) (P' := E.obj U') Θ hΘ c
    hc hc' y hy hy' hA hB hΘB (eqToHom hq ≫ q)
  -- the vector of the first representation
  obtain ⟨h₁, h₂, hθ'⟩ := hθ U U'
  let r := prod.fst (localSystems X BM) S ≫ evaluationAt x BM
  let r' := prod.snd (localSystems X BM) S
  let t := fibreProduct.fst V (σ ≫ V)
  let i := constantFrame v
  let N := hG.sheaves.obj U
  have e₁ : (colourPullback i).obj ((colourPullback (fibreProduct.snd v (𝟙 BL))).obj N) =
      (colourPullback v).obj N :=
    (colourPullback_obj_of_comp (constantFrame_snd v) N).symm
  let u₁ := ε (colourPullback i) ≫ (colourPullback i).map u ≫ eqToHom e₁
  have h₁' : (colourPullback r).obj ((colourPullback v).obj N) =
      (colourPullback w).obj ((colourPullback τ).obj N) := h₁.symm
  let a := ε (colourPullback r) ≫ (colourPullback r).map u₁ ≫ eqToHom h₁'
  obtain ⟨g, hg⟩ : ∃ h, ε (colourPullback ρ) ≫ (colourPullback ρ).map a ≫
      Θ.inv.app ((colourPullback τ).obj N) =
        ε (colourPullback (frameSystems v σ ≫ evaluationAt x _)) ≫
          (colourPullback (frameSystems v σ ≫ evaluationAt x _)).map u ≫ eqToHom h := by
    have e₂ : (colourPullback (evaluationAt x _)).obj
        ((colourPullback (fibreProduct.snd v (𝟙 BL))).obj N) =
          (colourPullback (localSystemsMap X (fibreProduct.snd v (𝟙 BL)))).obj
            ((colourPullback (evaluationAt x BL)).obj N) :=
      (colourPullback_obj_of_comp (localSystemsMap_comp_evaluationAt _ _).symm _).symm.trans
        (colourPullback_obj_of_comp rfl _)
    obtain ⟨g₁, g₂, hx⟩ := hΘ₁ _ (ε (colourPullback (evaluationAt x _)) ≫
      (colourPullback (evaluationAt x _)).map u ≫ eqToHom e₂)
    obtain ⟨p₁, hp₁⟩ := exists_restrictSheafVector_eq
      (Eq.refl (frameSystems v σ ≫ evaluationAt x _)) u (frameSystems_snd v σ) e₂
    obtain ⟨p₂, hp₂⟩ := exists_restrictSheafVector_eq
      (localSystemsMap_comp_evaluationAt (X := X) x i) u ((localSystemsMap_comp X _ _).symm.trans
        (congrArg (localSystemsMap X) (constantFrame_snd v))) e₂
    obtain ⟨p₃, hp₃⟩ := exists_restrictSheafVector_eq (Eq.refl (t ≫ evaluationAt x BM ≫ i)) u
      (Eq.refl (t ≫ V)) p₂
    obtain ⟨p₄, hp₄⟩ := exists_map_restriction_eq (Eq.refl (r ≫ i)) u e₁
    obtain ⟨p₅, hp₅⟩ := exists_map_restriction_eq (f := ρ) (m := r ≫ i)
      (m' := t ≫ evaluationAt x BM ≫ i) (by
        rw [hρ, ← Category.assoc, ← Category.assoc, Prestack.prod.lift_fst, Category.assoc]) u
        (p₄.trans h₁')
    have ha : a = ε (colourPullback (r ≫ i)) ≫ (colourPullback (r ≫ i)).map u ≫
        eqToHom (p₄.trans h₁') := by
      rw [← eqToHom_trans p₄ h₁', ← Category.assoc _ _ (eqToHom h₁'),
        ← Category.assoc _ _ (eqToHom h₁'), ← hp₄, Category.assoc]
    rw [hp₁, hp₂, hp₃] at hx
    obtain ⟨g₃, hg₃⟩ := comp_inv_app_eq Θ (colourPullback_obj_of_comp rfl _) hx
      (z := ε (colourPullback ρ) ≫ (colourPullback ρ).map a) (e₃ := p₃.symm.trans p₅) (by
        rw [ha, hp₅]
        simp)
    refine ⟨p₁.trans g₃, ?_⟩
    rw [Category.assoc] at hg₃
    rw [hg₃]
    simp
  -- the vector of the second one
  have e₂ : (colourPullback (σ ≫ V)).obj (E.obj U') = (colourPullback (σ ≫ evaluationAt x BM)).obj
      ((colourPullback v).obj (hG.sheaves.obj U')) := by
    refine (colourPullback_obj_of_comp ?_ _).symm.trans (colourPullback_obj_of_comp rfl _)
    rw [Category.id_comp, Category.assoc, localSystemsMap_comp_evaluationAt, Category.assoc]
  have h₃ : (colourPullback (prod.snd _ S)).obj ((colourPullback (σ ≫ V)).obj (E.obj U')) =
      (colourPullback w).obj ((colourPullback τ').obj (hG.sheaves.obj U')) :=
    (congrArg (colourPullback _).obj e₂).trans h₂.symm
  obtain ⟨κ, hκ⟩ := exists_map_pointLabels_eq hG hG' hθ' u₁ (w' ≫ eqToHom e₂)
  have hb : (colourPullback (prod.snd (localSystems X BM) S)).map (w' ≫ eqToHom e₂) ≫
      eqToHom h₂.symm = (colourPullback (prod.snd _ S)).map w' ≫ eqToHom h₃ := by
    rw [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans]
  rw [hb] at hκ
  refine ⟨U, U', p, κ, ?_⟩
  have h₄ : (colourPullback (fibreProduct.snd V (σ ≫ V) ≫ σ ≫ V)).obj ((colourPullback Δ).obj
      ((colourPullback τ).obj N)) = (colourPullback (fibreProduct.snd V (σ ≫ V))).obj
        ((colourPullback (σ ≫ V)).obj (E.obj U)) := by
    rw [hA]
    exact colourPullback_obj_of_comp rfl _
  refine Eq.trans ?_ ((ε_comp_map_comp_eq hκ _).trans (hw' a h₃ h₄)).symm
  rw [hg]
  simp only [matrixFunction, restrictFunctions, Functor.map_comp, eqToHom_map, Category.assoc,
    eqToHom_trans_assoc]

end SatakeTheory.MainEquivalence
