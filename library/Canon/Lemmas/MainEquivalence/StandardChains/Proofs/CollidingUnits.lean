import Canon.Lemmas.MainEquivalence.Hecke.Proofs.CollidingValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.DiscLabels
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.StepPoints
import Canon.Lemmas.MainEquivalence.Kernels.CommonDomains
import Canon.Lemmas.MainEquivalence.StandardChains.GluedMaps
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.CollidingClasses
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.StepValues
import Canon.Lemmas.SatakeTheory.Existence.Proofs.TwistedMaps

/-!
# Values at glued modifications whose labels collide

Labels collide at a modification that a cocharacter glues at its labels.  The steps of the
modification are then points of the affine Grassmannian with the loops of the multiplicities as
classes.  If the values of a colour along the collision are invertible at these loops, the colour
has an invertible value at the modification, after an extension.

## Main results

* `MainEquivalence.exists_isUnit_of_isGluedBy`: **the value is invertible after an extension.**
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsSpectral
  ClassicalLanglands DerivedGeometry LanglandsTheory LanglandsTheory.Hecke InfinityCat SSet Simplicial
open SatakeTheory SatakeTheory.LocalHecke SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open SatakeTheory.OneLabel SatakeTheory.OpenWindow SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses pullbackClass sheafClass pullbackClass_pullbackClass)
open LanglandsStatement.FactorisationOperation (identity)
open SSet.Truncated (HomotopyCategory)

namespace MainEquivalence

/-- Points of a curve over a smooth domain lie, after an extension, in an affine open with a
coordinate. -/
theorem exists_smooth_domain_le_preimage {k : Type u} [Field k] [PerfectField k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}
    [Algebra.FiniteType k R] [IsDomain R] (y : testScheme R ⟶ X) :
    ∃ (S : CommAlgCat.{u} k) (_ : Algebra.Smooth k S) (_ : IsDomain S) (f : R ⟶ S)
      (_ : Function.Injective f.hom) (V : X.left.Opens) (s : Γ(X.left, V)),
        IsAffineOpen V ∧ IsCoordinate X.hom s ∧ ⊤ ≤ (testHom f ≫ y).left ⁻¹ᵁ V := by
  obtain ⟨B, f, q, V, s, hf, hq, hV, hs, h⟩ := exists_smooth_le_preimage y ⊥
  have : Algebra.FiniteType k B := by
    algebraize [f.hom.toRingHom]
    have : IsScalarTower k R B := .of_algHom f.hom
    exact .trans (S := R) inferInstance inferInstance
  obtain ⟨S, _, _, j, hj⟩ := exists_injective_smooth_domain f q (congrArg PrimeSpectrum.asIdeal hq)
  refine ⟨S, inferInstance, inferInstance, f ≫ j, hj, V, s, hV, hs, fun x _ => ?_⟩
  rw [PuncturedDiscData.testHom_comp, Category.assoc]
  exact h (x := (testHom j).left x) trivial

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (hH : IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}

include hH in
/-- **The value at a chain** with the class of a loop is invertible after an extension, if it is so
at the points of the affine Grassmannian. -/
theorem exists_isUnit_of_hasLabelClass {μ : Λ →+ ℤ}
    {c : SheafClasses (localFibre hL (identity (heckeColour.{u} 0))).deRham}
    (hu : ∀ {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
      (hs : IsCoordinate X.hom s) {b : (openGrassmannian H V).obj}
      [Algebra.Smooth k ((openGrassmannian H V).p.obj b)]
      (_ : (movingClass hV hs).cls b = loopTorsorClass k H _ (loopTranslation T μ _))
      (p : PrimeSpectrum ((openGrassmannian H V).p.obj b)),
      ∃ (v : (localFibre hL (identity (heckeColour.{u} 0))).obj) (m : openPointChain hL b ⟶ v),
        ((localFibre hL _).p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap ((localFibre hL _).p.map m).hom.toRingHom) ∧
        IsUnit (pullbackClass (deRhamMap (pointsTo v)) c))
    {w : (localFibre hL (identity (heckeColour.{u} 0))).obj} {R : CommAlgCat.{u} k}
    [Algebra.Smooth k R] [IsDomain R] {y : testScheme R ⟶ X} {V : X.left.Opens} {s : Γ(X.left, V)}
    (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s) (hy : ⊤ ≤ y.left ⁻¹ᵁ V)
    {a : PointClass (hopfGroup k H) y} (ha : HasLabelClass hL w (0 : Fin 1) a)
    (ha' : seriesClass hV hs (isDiscIn_pointDisc hy) a =
      loopTorsorClass k H _ (loopTranslation T μ _)) :
    ∃ (S : CommAlgCat.{u} k) (_ : Algebra.Smooth k S) (_ : IsDomain S) (i : R ⟶ S)
      (_ : Function.Injective i.hom), ∀ {R' : CommAlgCat.{u} k} (f : R ⟶ R') (g : S ⟶ R')
        (_ : i ≫ g = f) (h : (localFibre hL (identity (heckeColour.{u} 0))).p.obj w = R),
          IsUnit (pullbackClass (deRhamMap (pointsAlong w (eqToHom h ≫ f))) c) := by
  let U := localFibre hL (identity (heckeColour.{u} 0))
  obtain ⟨b, m, ψ, e, hψ, hm, -, hb⟩ := exists_openPoint_of_hasLabelClass hL hH hV hs hy ha
  have hψ' : IsIso ψ := by
    rw [← hψ]
    exact IsIso.comp_isIso' inferInstance hm
  rw [ha', map_loopTorsorClass_loopTranslation] at hb
  let ε : R ≃ₐ[k] (openGrassmannian H V).p.obj b := CommAlgCat.algEquivOfIso (asIso ψ)
  have : Algebra.Smooth k ((openGrassmannian H V).p.obj b) := .of_equiv ε
  have : IsDomain ((openGrassmannian H V).p.obj b) := ε.symm.toMulEquiv.isDomain
  obtain ⟨v, m', hm', ⟨Q, hQ⟩, hv⟩ := hu hV hs hb ⊥
  have : Algebra.FiniteType k (U.p.obj v) := by
    algebraize [(U.p.map m').hom.toRingHom]
    have : IsScalarTower k (U.p.obj (openPointChain hL b)) (U.p.obj v) :=
      .of_algHom (U.p.map m').hom
    have : Algebra.FiniteType k (U.p.obj (openPointChain hL b)) :=
      inferInstanceAs (Algebra.FiniteType k ((openGrassmannian H V).p.obj b))
    exact .trans (S := U.p.obj (openPointChain hL b)) inferInstance inferInstance
  obtain ⟨S, _, _, j, hj⟩ := exists_injective_smooth_domain (U.p.map m') Q
    (congrArg PrimeSpectrum.asIdeal hQ)
  refine ⟨S, inferInstance, inferInstance, ψ ≫ U.p.map m' ≫ j, hj.comp ε.injective,
    fun {R'} f g hg h => ?_⟩
  have hm₁ : U.p.map m = eqToHom h ≫ ψ := (Category.id_comp _).symm.trans
    ((eqToHom_trans_assoc h e _).symm.trans (congrArg (eqToHom h ≫ ·) hψ))
  obtain ⟨α⟩ := nonempty_pointsAlong_natTrans (Z := U) (Z' := U) (T := U) (G := .id _) (G' := .id _)
    (a := w) (b := v) (m := m ≫ m') (g := U.p.map (m ≫ m')) (f := eqToHom h ≫ f) (f' := j ≫ g)
      (.map (p := U.p) (m ≫ m')) ((congrArg (· ≫ j ≫ g) ((U.p.map_comp m m').trans
        (congrArg (· ≫ _) hm₁))).trans ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
          (congrArg (eqToHom h ≫ ·) (((congrArg (ψ ≫ ·) (Category.assoc _ _ _).symm).trans
            (Category.assoc _ _ _).symm).trans hg)))))
  have h₁ := DFunLike.congr_fun (Tori.pullbackClass_eq_of_natTrans α) c
  have h₂ := (congrArg (pullbackClass · c) (deRhamMap_comp
    (ClassicalPrestack.ofFunctorMap (coyoneda.map (j ≫ g).op)) (pointsTo v))).trans
      (pullbackClass_pullbackClass ..).symm
  have h := h₁.trans h₂
  exact h ▸ hv.map _

omit [IsAlgClosed k] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- An object over a Hecke colour is a section of correspondences. -/
theorem exists_section_of_index {n : ℕ} {M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    (hM : (twistedIndex k H X).obj (HomotopyCategory.mk M) =
      FactorisationOperad.single (heckeColour.{u} n)) :
    ∃ (v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k)
      (hv₀ : IsCorrespondenceSection
        (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        (colourChain.{u} n) v₀), M.1 = ⟨_, v₀, hv₀⟩ := by
  obtain ⟨⟨σ, v, hv⟩, hm⟩ := M
  obtain rfl : σ = colourChain n := nerveEquiv.injective hM
  exact ⟨v, hv, rfl⟩

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  [InnerFibration (automorphicFamily.proj k H X)] {n r : ℕ}

omit [Algebra.FinitePresentation k H] in
include hH in
/-- **The value of a colour at a chain with steps** is invertible if its values at the steps are. -/
theorem isUnit_pullbackClass_of_steps {M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    (hx : (twistedIndex k H X).obj (HomotopyCategory.mk M) =
      FactorisationOperad.single (heckeColour.{u} n))
    {q : Fin (n + 1) → Fin (r + 1)} {hq : Function.Surjective q}
    {c : Fin (r + 1) → SheafClasses (localFibre hL (identity (heckeColour.{u} 0))).deRham}
    (hc : HasValuesAlong hL M hq c)
    {v w : (localFibre hL (identity (heckeColour.{u} n))).obj} (K : CollidingSteps hL hq v)
    (m : v ⟶ w)
    (h : ∀ j, (localFibre hL (identity (heckeColour.{u} 0))).p.obj
      ((localTransport hL (aloneStep r j)).obj (K.member j)) =
        (localFibre hL (identity (heckeColour.{u} n))).p.obj v)
    (hu : ∀ j, IsUnit (pullbackClass (deRhamMap (pointsAlong
      ((localTransport hL (aloneStep r j)).obj (K.member j))
        (eqToHom (h j) ≫ (localFibre hL (identity (heckeColour.{u} n))).p.map m))) (c j))) :
    IsUnit (pullbackClass (deRhamMap (pointsTo w)) (pullbackClass
      (chainsIso hL (identity (heckeColour.{u} n))).hom
        (crystalClass hL hx (alone (heckeColour.{u} n))))) := by
  let Z := localFibre hL (identity (heckeColour.{u} n))
  let U := localFibre hL (identity (heckeColour.{u} 0))
  obtain ⟨v₀, hv₀, hT⟩ := exists_section_of_index hx
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hH)
      (isPushforwardClosed_isHalfTwisted hH)
  have h₀ := congrArg (pullbackClass (deRhamMap (pointsTo w)))
    (sheafClass_labelsDiscSheaf hL hv₀ hT hx)
  obtain ⟨α⟩ := nonempty_pointsAlong_pointsTo_natTrans (Z := Z) (Z' := Z) (T := Z) (G := .id _)
    (G' := .id _) (m := m) (.map (p := Z.p) m)
  have h₁ := DFunLike.congr_fun (Tori.pullbackClass_eq_of_natTrans α)
    (sheafClass (labelsDiscSheaf hL hv₀))
  have h₂ := K.pullbackClass_eq_prod hL hH hA hT hc (Z.p.map m)
  refine (congrArg IsUnit (h₀.symm.trans (h₁.symm.trans h₂))).mpr
    (IsUnit.prod_univ_iff.2 fun j => ?_)
  let G := localTransport hL (aloneStep r j)
  obtain ⟨β⟩ := nonempty_pointsAlong_natTrans (G := G) (G' := .id U.toBasedCategory)
    (a := K.member j) (b := G.obj (K.member j)) (g := eqToHom (G.w_obj _).symm)
    (m := 𝟙 (G.obj (K.member j))) (f := eqToHom (K.obj_member j) ≫ Z.p.map m)
    (f' := eqToHom (h j) ≫ Z.p.map m)
      (IsHomLift.of_fac' _ _ _ (G.w_obj _) rfl ((U.p.map_id _).trans
        (by simp; rfl)))
      (eqToHom_trans_assoc _ _ _)
  exact (congrArg IsUnit (DFunLike.congr_fun (Tori.pullbackClass_eq_of_natTrans β) (c j))).mpr
    (hu j)

variable {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ}
  {e : Fin (n + 1) → Fin s}
  {κ : Λ →+ ℤ}

include hH in
/-- **The value of a colour at a glued modification** whose labels collide is invertible after an
extension, if its values are so at the loops of the multiplicities. -/
theorem exists_isUnit_of_isGluedBy {M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    {x : TwistedHo k H X} (hM : x = HomotopyCategory.mk M)
    (hx : (twistedIndex k H X).obj x = FactorisationOperad.single (heckeColour.{u} n))
    {q : Fin (n + 1) → Fin (r + 1)} {hq : Function.Surjective q}
    {c : Fin (r + 1) → SheafClasses (localFibre hL (identity (heckeColour.{u} 0))).deRham}
    (hc : HasValuesAlong hL M hq c)
    (hu : ∀ (j) {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
      (hs : IsCoordinate X.hom s) {b : (openGrassmannian H V).obj}
      [Algebra.Smooth k ((openGrassmannian H V).p.obj b)]
      (_ : (movingClass hV hs).cls b =
        loopTorsorClass k H _ (loopTranslation T (Nat.card {i // q i = j} • κ) _))
      (p : PrimeSpectrum ((openGrassmannian H V).p.obj b)),
      ∃ (v : (localFibre hL (identity (heckeColour.{u} 0))).obj) (m : openPointChain hL b ⟶ v),
        ((localFibre hL _).p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap ((localFibre hL _).p.map m).hom.toRingHom) ∧
        IsUnit (pullbackClass (deRhamMap (pointsTo v)) (c j)))
    {a : (labelsActionFibre L e).obj} (ha : IsGluedBy T κ ((labelsModification L e).obj a))
    {b : (localFibre hL (identity (heckeColour.{u} n))).obj}
    (m : (labelsChainDisc hL hG e).obj a ⟶ b)
    [Algebra.Smooth k ((localFibre hL (identity (heckeColour.{u} n))).p.obj b)]
    [IsDomain ((localFibre hL (identity (heckeColour.{u} n))).p.obj b)]
    {p : ULift.{u} (Fin (r + 1)) →
      (testScheme ((localFibre hL (identity (heckeColour.{u} n))).p.obj b) ⟶ X)} (hp : AreApart p)
    (hl : ∀ i : Fin (n + 1), LocalHecke.labelPoint hL i b = p ⟨q i⟩) :
    ∃ (b' : (localFibre hL (identity (heckeColour.{u} n))).obj) (m' : b ⟶ b'),
      Function.Injective ((localFibre hL (identity (heckeColour.{u} n))).p.map m').hom ∧
        IsUnit (pullbackClass (deRhamMap (pointsTo b')) (pullbackClass
          (chainsIso hL (identity (heckeColour.{u} n))).hom
            (crystalClass hL hx (alone (heckeColour.{u} n))))) := by
  subst hM
  let Z := localFibre hL (identity (heckeColour.{u} n))
  let U := localFibre hL (identity (heckeColour.{u} 0))
  let Q := labelsActionFibre L e
  let Δ := labelsChainDisc hL hG e
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hH)
      (isPushforwardClosed_isHalfTwisted hH)
  have := IsAlgClosed.perfectField k
  -- after an extension the points lie in affine opens with coordinates
  choose S₂ _ _ p₂ hp₂ V t hV ht hpV using fun j => exists_smooth_domain_le_preimage (p ⟨j⟩)
  obtain ⟨S₃, _, _, p₃, hp₃, hp₃'⟩ := exists_common_smooth_domain p₂ hp₂
  obtain ⟨b₃, m₃, ε₃, hm₃⟩ := Z.exists_lift_iso b p₃
  -- after another one the chain has steps there
  obtain ⟨S₄, _, _, p₄, hp₄, hK⟩ := exists_collidingSteps_of_polynomial hL hH (hq := hq) (v := b₃)
    (CommAlgCat.isoMk ((MvPolynomial.isEmptyAlgEquiv S₃ PEmpty.{u + 1}).restrictScalars k) ≪≫ ε₃)
    (φ := Z.p.map m₃) hp fun i => (labelPoint_map hL i m₃).symm.trans (congrArg _ (hl i))
  obtain ⟨a₄, μ, ε₄, hμ⟩ :=
    Q.exists_lift_iso a (eqToHom (Δ.w_obj a).symm ≫ Z.p.map m ≫ p₃ ≫ p₄)
  have hν₀ : Z.p.map (Δ.map μ) = Z.p.map (m ≫ m₃) ≫ ε₃.inv ≫ p₄ ≫ ε₄.hom ≫
      eqToHom (Δ.w_obj a₄).symm := by
    rw [map_p_map, imageMap, hμ, Z.p.map_comp, hm₃]
    simp
  obtain ⟨ν, hν, hν'⟩ := Z.exists_factor (m ≫ m₃) (Δ.map μ) _ hν₀
  obtain ⟨K⟩ := hK ν (ε₄.hom ≫ eqToHom (Δ.w_obj a₄).symm) (by
    have h : CommAlgCat.ofHom (IsScalarTower.toAlgHom k S₃ (MvPolynomial PEmpty.{u + 1} S₃)) ≫
        (CommAlgCat.isoMk ((MvPolynomial.isEmptyAlgEquiv S₃ PEmpty.{u + 1}).restrictScalars
          k)).hom = 𝟙 S₃ := by
      ext x
      exact (MvPolynomial.isEmptyAlgEquiv S₃ PEmpty.{u + 1}).commutes x
    rw [hν, Iso.trans_hom, Category.assoc, ε₃.hom_inv_id_assoc, reassoc_of% h]
    exact Category.id_comp _)
  -- the points on the curve
  let C : HeckePoint X (hopfGroup k H) (ULift.{u} (Fin (n + 1))) := (labelsModification L e).obj a₄
  let ω : Z.p.obj b ⟶ C.algebra := p₃ ≫ p₄ ≫ ε₄.hom
  have hω : Z.p.map (m₃ ≫ ν) = ω ≫ eqToHom (Δ.w_obj a₄).symm := by
    rw [Z.p.map_comp, hν, hm₃, Category.assoc, ε₃.hom_inv_id_assoc]
    exact ((Category.assoc _ _ _).trans (congrArg (p₃ ≫ ·) (Category.assoc _ _ _))).symm
  have hl₄ (i : Fin (n + 1)) : C.points ⟨i⟩ = testHom ω ≫ p ⟨q i⟩ := by
    obtain ⟨h, h'⟩ := labelPoint_labelsChainDisc hL hG a₄ i
    have h'' := h'.symm.trans ((labelPoint_map hL i (m₃ ≫ ν)).symm.trans (congrArg _ (hl i)))
    rw [hω, PuncturedDiscData.testHom_comp, Category.assoc] at h''
    exact (cancel_epi (testHom (eqToHom h))).1 h''
  have hC : IsGluedBy T κ C := ha.of_hom ((labelsModification L e).map μ)
  have : Algebra.Smooth k C.algebra := .of_equiv (CommAlgCat.algEquivOfIso ε₄)
  have : IsDomain C.algebra := (CommAlgCat.algEquivOfIso ε₄).symm.toMulEquiv.isDomain
  -- after a third extension the values at the steps are invertible
  have key (j : Fin (r + 1)) : ∃ (S : CommAlgCat.{u} k) (_ : Algebra.Smooth k S) (_ : IsDomain S)
      (i : C.algebra ⟶ S) (_ : Function.Injective i.hom), ∀ {R' : CommAlgCat.{u} k}
        (f : C.algebra ⟶ R') (g : S ⟶ R') (_ : i ≫ g = f)
        (h : U.p.obj ((localTransport hL (aloneStep r j)).obj (K.member j)) = C.algebra),
          IsUnit (pullbackClass (deRhamMap (pointsAlong
            ((localTransport hL (aloneStep r j)).obj (K.member j)) (eqToHom h ≫ f))) (c j)) := by
    obtain ⟨τ, hτ⟩ := hp₃' j
    have hj : ⊤ ≤ (testHom ω ≫ p ⟨j⟩).left ⁻¹ᵁ V j := by
      have h : testHom ω ≫ p ⟨j⟩ = testHom (τ ≫ p₄ ≫ ε₄.hom) ≫ testHom (p₂ j) ≫ p ⟨j⟩ := by
        rw [← Category.assoc, ← PuncturedDiscData.testHom_comp, reassoc_of% hτ]
        rfl
      rw [h]
      exact fun x _ => hpV j (x := (testHom (τ ≫ p₄ ≫ ε₄.hom)).left x) trivial
    obtain ⟨a', ha', hs⟩ := hC.exists_hasCurveClass (hp.map ω) hl₄ (hq j) (hV j) (ht j) hj
    obtain ⟨i, rfl⟩ := hq j
    have h₁ := hasLabelClass_labelsDiscChain hL hG (x := testHom ω ≫ p ⟨q i⟩) (fun l => by
      rcases eq_or_ne (q i) (q l.1) with h | h
      · exact .inl (h ▸ hl₄ l.1)
      · refine .inr ?_
        rw [hl₄ l.1]
        exact hp.map ω (i := ⟨q i⟩) (j := ⟨q l.1⟩) fun h' => h (congrArg ULift.down h')) (hl₄ i) ha'
    have h {ρ σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ) (a : (localFibre hL ρ).obj) :
        ∃ m : a.1 ⟶ ((localTransport hL o).obj a).1,
          IsMapOver (RootedChainPoint.toBase k H X) o m :=
      ⟨_, isMapOver_transportHom (exists_isHomLift_of_leftFibrations hL) o a⟩
    obtain ⟨_, h₂⟩ := h (toOutputPart (identifyApart hq)) K.whole
    obtain ⟨_, h₃⟩ := h (LocalHecke.toStep r (q i)) K.apart
    obtain ⟨_, h₄⟩ := h (aloneStep r (q i)) (K.member (q i))
    exact exists_isUnit_of_hasLabelClass hL hH (hu (q i)) (hV _) (ht _) hj (hasLabelClass_step
      K.isMapOver_toChain h₂ K.isMapOver_join i h₃ (K.isMapOver_toStep (q i)) h₄ h₁) hs
  choose S₅ _ _ p₅ hp₅ hu₅ using key
  obtain ⟨S₆, _, _, p₆, hp₆, hp₆'⟩ := exists_common_smooth_domain p₅ hp₅
  obtain ⟨b₆, m₆, ε₆, hm₆⟩ := Z.exists_lift_iso (Δ.obj a₄) (eqToHom (Δ.w_obj a₄) ≫ p₆)
  have hm : Z.p.map (m₃ ≫ ν ≫ m₆) = ω ≫ p₆ ≫ ε₆.hom := by
    rw [← Category.assoc, Z.p.map_comp, hω, hm₆]
    exact (Category.assoc ω _ _).trans (congrArg (ω ≫ ·) ((congrArg (eqToHom _ ≫ ·)
      (Category.assoc _ _ _)).trans ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _))))
  refine ⟨b₆, m₃ ≫ ν ≫ m₆, ?_, ?_⟩
  · have h : Function.Injective (ω ≫ p₆ ≫ ε₆.hom).hom :=
      (CommAlgCat.algEquivOfIso ε₆).injective.comp (hp₆.comp
        ((CommAlgCat.algEquivOfIso ε₄).injective.comp (hp₄.comp hp₃)))
    rw [← hm] at h
    exact h
  have h (j) : U.p.obj ((localTransport hL (aloneStep r j)).obj (K.member j)) =
      Z.p.obj (Δ.obj a₄) := ((localTransport hL (aloneStep r j)).w_obj _).trans (K.obj_member j)
  refine isUnit_pullbackClass_of_steps hL hH hx hc K m₆ h fun j => ?_
  obtain ⟨τ, hτ⟩ := hp₆' j
  have h' := hu₅ j (p₆ ≫ ε₆.hom) (τ ≫ ε₆.hom) (by rw [reassoc_of% hτ]) ((h j).trans (Δ.w_obj a₄))
  have h'' : eqToHom ((h j).trans (Δ.w_obj a₄)) ≫ p₆ ≫ ε₆.hom = eqToHom (h j) ≫ Z.p.map m₆ := by
    rw [hm₆]
    exact (eqToHom_trans_assoc _ _ _).symm.trans (congrArg _ (Category.assoc _ _ _).symm)
  exact (congrArg (fun g => IsUnit (pullbackClass (deRhamMap (pointsAlong _ g)) (c j))) h'').mp h'

end MainEquivalence

end
