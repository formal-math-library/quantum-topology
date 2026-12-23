import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilySetting
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.GraphDeterminant
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.GraphTranslations
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.JetGraphImmersion
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.SliceEquivariance

/-!
# A graph and its translate by a jet determine the jet, algebraically

On graph matrices `[1 P; 0 Q]` and `[1 P'; 0 Q']` the translation by a jet with matrix `C` says
`C P = P'` on the kernel of `Q`, so `C` is given by a formula in the two matrices and a right
inverse of `[P; Q]`.  Hence the shear `(Γ, η) ↦ (Γ, Γ η)` is a closed immersion.

## Main results

* `LanglandsSatake.isClosedImmersion_lift_fst_rightJetAction`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement TopologicalSpace DerivedGeometry
  ClassicalLanglands Grassmannian

open scoped Matrix

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Formula

variable {A : Type u} [CommRing A] {ι κ : Type u} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {r r' : Type*} [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {J : Matrix ι ι A} {P P' : Matrix ι κ A} {Q : Matrix r κ A} {Q' : Matrix r' κ A}

omit [Fintype r'] [DecidableEq r'] in
/-- The factor between two equal relations `[1 J P; 0 Q]` and `[1 P'; 0 Q']`. -/
theorem toCols₁_eq_of_ker_eq
    (h : LinearMap.ker (Matrix.fromBlocks (1 : Matrix ι ι A) (J * P) 0 Q).mulVecLin =
      LinearMap.ker (Matrix.fromBlocks (1 : Matrix ι ι A) P' 0 Q').mulVecLin)
    {T : Matrix κ (ι ⊕ r) A} (hT : Matrix.fromRows P Q * T = 1) : (P' * T).toCols₁ = J := by
  refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
  simp only [Matrix.toLin'_apply]
  have hv : Matrix.fromRows P Q *ᵥ (T *ᵥ Sum.elim w 0) = Sum.elim w 0 := by
    rw [Matrix.mulVec_mulVec, hT, Matrix.one_mulVec]
  rw [Matrix.fromRows_mulVec, Sum.elim_eq_iff] at hv
  have hx : Sum.elim (-(J *ᵥ w)) (T *ᵥ Sum.elim w 0) ∈
      LinearMap.ker (Matrix.fromBlocks 1 (J * P) 0 Q).mulVecLin := by
    simp [Matrix.fromBlocks_mulVec, ← Matrix.mulVec_mulVec, hv.1, hv.2]
  rw [h] at hx
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec, ← Sum.elim_zero_zero,
    Sum.elim_eq_iff] at hx
  have e : (P' * T).toCols₁ *ᵥ w = (P' * T) *ᵥ Sum.elim w 0 := by
    conv_rhs => rw [← Matrix.fromCols_toCols (P' * T), Matrix.fromCols_mulVec]
    simp
  rw [e, ← Matrix.mulVec_mulVec]
  exact (neg_add_eq_zero.1 hx.1).symm

omit [Fintype r] [DecidableEq r] in
/-- The factor between two such relations is inverted by the opposite formula. -/
theorem mul_toCols₁_eq_one_of_ker_eq
    (h : LinearMap.ker (Matrix.fromBlocks (1 : Matrix ι ι A) (J * P) 0 Q).mulVecLin =
      LinearMap.ker (Matrix.fromBlocks (1 : Matrix ι ι A) P' 0 Q').mulVecLin)
    {T : Matrix κ (ι ⊕ r') A} (hT : Matrix.fromRows P' Q' * T = 1) :
    J * (P * T).toCols₁ = 1 := by
  have h' : LinearMap.ker (Matrix.fromBlocks (1 : Matrix ι ι A) ((1 : Matrix ι ι A) * P') 0
        Q').mulVecLin =
      LinearMap.ker (Matrix.fromBlocks (1 : Matrix ι ι A) (J * P) 0 Q).mulVecLin := by
    rw [Matrix.one_mul, h]
  have e := toCols₁_eq_of_ker_eq h' hT
  rw [← e]
  ext i i'
  simp only [Matrix.mul_assoc, Matrix.toCols₁_apply, Matrix.mul_apply]

omit [Fintype ι] [DecidableEq ι] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r'] in
/-- The first block of a product with a changed ring. -/
theorem map_toCols₁_mul (P' : Matrix ι κ A) (T : Matrix κ (ι ⊕ r) A) {B : Type u} [CommRing B]
    (f : A →+* B) : (P' * T).toCols₁.map f = (P'.map f * T.map f).toCols₁ := by
  rw [← Matrix.map_mul]
  rfl

/-- The rows `L` and `R` of a graph matrix have a right inverse. -/
theorem GraphMatrix.exists_rows_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (G : GraphMatrix A ι κ n r) :
    ∃ T : Matrix κ (ι ⊕ r) A,
      Matrix.fromRows (G.leftInv * G.target) (G.rest * G.target) * T = 1 := by
  obtain ⟨T, hT⟩ := G.exists_image_mul_eq_one (L := (1 : Matrix ι ι A)) (one_mul 1)
  refine ⟨T, ?_⟩
  rwa [GraphMatrix.image, Matrix.one_mul] at hT

end Formula

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {a b : ℕ}

attribute [local instance] sectionsAlgebra MatrixRealisation.isOpenImmersion_factorInjection

/-- The graph matrices of a graph and of its translate, at a point with values in a ring. -/
theorem ker_eq_of_lift_rightJetAction
    {U : (graphAmbient ρ a b ⨯ graphAmbient ρ a b).left.Opens} {hU : IsAffineOpen U}
    (j : Fin ρ.count) {n n' : ℕ}
    {G : GraphMatrix Γ((graphAmbient ρ a b ⨯ graphAmbient ρ a b).left, U) (ρ.Slots j a)
      (ρ.Slots j b) (Fin n) (Fin (n - Fintype.card (ρ.Slots j a)))}
    {G' : GraphMatrix Γ((graphAmbient ρ a b ⨯ graphAmbient ρ a b).left, U) (ρ.Slots j a)
      (ρ.Slots j b) (Fin n') (Fin (n' - Fintype.card (ρ.Slots j a)))}
    (hG : IsGraphMatrixOn (prod.fst : _ ⟶ graphAmbient ρ a b) hU G)
    (hG' : IsGraphMatrixOn (prod.snd : _ ⟶ graphAmbient ρ a b) hU G')
    {S : Type u} [CommRing S] [Algebra k S]
    (r : Γ((graphAmbient ρ a b ⨯ graphAmbient ρ a b).left, U) →ₐ[k] S)
    (φ : JetAlgebra k H (2 * a) →ₐ[k] S)
    (x : Spec (CommRingCat.of S) ⟶ (graphAmbient ρ a b ⨯ affineJetScheme k H (2 * a)).left)
    (hx : x ≫ (prod.lift prod.fst (rightJetAction ρ a b)).left =
      Spec.map (CommRingCat.ofHom r.toRingHom) ≫ hU.fromSpec)
    (hφ : x ≫ (prod.snd : graphAmbient ρ a b ⨯ _ ⟶ affineJetScheme k H (2 * a)).left =
      Spec.map (CommRingCat.ofHom φ.toRingHom)) :
    LinearMap.ker (Matrix.fromBlocks (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) S)
        ((ρ.jetMatrix j a).map φ * (G.leftInv * G.target).map r.toRingHom) 0
        ((G.rest * G.target).map r.toRingHom)).mulVecLin =
      LinearMap.ker (Matrix.fromBlocks (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) S)
        ((G'.leftInv * G'.target).map r.toRingHom) 0
        ((G'.rest * G'.target).map r.toRingHom)).mulVecLin := by
  let _ : Algebra Γ((graphAmbient ρ a b ⨯ graphAmbient ρ a b).left, U) S := r.toRingHom.toAlgebra
  have : IsScalarTower k Γ((graphAmbient ρ a b ⨯ graphAmbient ρ a b).left, U) S :=
    IsScalarTower.of_algebraMap_eq fun c => (r.commutes c).symm
  -- the values of the two projections
  have value : ∀ {g : graphAmbient ρ a b ⨯ graphAmbient ρ a b ⟶ graphAmbient ρ a b} {m : ℕ}
      {M : GraphMatrix Γ((graphAmbient ρ a b ⨯ graphAmbient ρ a b).left, U) (ρ.Slots j a)
        (ρ.Slots j b) (Fin m) (Fin (m - Fintype.card (ρ.Slots j a)))},
      IsGraphMatrixOn g hU M →
      IsPointOf (x ≫ ((prod.lift prod.fst (rightJetAction ρ a b) ≫ g) ≫ graphProj ρ a b j ≫
          graphFactorι k (ρ.Slots j a) (ρ.Slots j b)).left)
        (LinearMap.ker (Matrix.fromBlocks (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) S)
          ((M.leftInv * M.target).map r.toRingHom) 0
          ((M.rest * M.target).map r.toRingHom)).mulVecLin) := by
    intro g m M hM
    have h := IsPointOf.map hM S
    rw [extendSubmodule_ker_fintype M.matrix_mul_eq_one, ← GraphMatrix.map_matrix,
      GraphMatrix.ker_matrix, ← Category.assoc] at h
    rw [show CommRingCat.ofHom (algebraMap Γ((graphAmbient ρ a b ⨯ graphAmbient ρ a b).left, U) S)
      = CommRingCat.ofHom r.toRingHom from rfl, ← hx, Category.assoc] at h
    rw [Matrix.map_mul, Matrix.map_mul, Category.assoc, Over.comp_left]
    exact h
  have h1 := value hG
  have h2 := value hG'
  rw [prod.lift_fst] at h1
  rw [prod.lift_snd] at h2
  have hN : IsPointOf (x ≫ (((prod.snd : graphAmbient ρ a b ⨯ _ ⟶ _) ≫ jetGraph ρ a ≫
      graphProj ρ a a j) ≫ graphFactorι k (ρ.Slots j a) (ρ.Slots j a)).left)
      (LinearMap.ker (Matrix.fromCols (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) S)
        ((ρ.jetMatrix j a).map φ)).mulVecLin) := by
    rw [Category.assoc, ← point_comp prod.snd, hφ, Category.assoc]
    exact isPointOf_jetGraph φ j
  rw [← Category.assoc] at h1
  have key := isPointOf_lift_compHom h1 hN
  rw [relationComp_ker_fromBlocks] at key
  refine IsPointOf.submodule_unique key ?_
  convert h2 using 1
  refine congrArg (fun f : graphAmbient ρ a b ⨯ affineJetScheme k H (2 * a) ⟶ _ => x ≫ f.left) ?_
  rw [← Category.assoc (rightJetAction ρ a b)]
  refine congrArg (· ≫ _) ?_
  rw [rightJetAction, Category.assoc, graphComp_proj, prod.map_map_assoc, Category.id_comp]
  refine congrArg (· ≫ _) ?_
  ext1 <;> simp [prod.map_fst, prod.map_snd]

/-- Near a point two families of graphs have graph matrices in all factors. -/
theorem exists_graphMatrices_near {X : Over (Spec (CommRingCat.of k))}
    (g g' : X ⟶ graphAmbient ρ a b) (x : X.left) :
    ∃ (U : X.left.Opens) (hU : IsAffineOpen U), x ∈ U ∧ ∀ j : Fin ρ.count,
      (∃ (n : ℕ) (G : GraphMatrix Γ(X.left, U) (ρ.Slots j a) (ρ.Slots j b) (Fin n)
        (Fin (n - Fintype.card (ρ.Slots j a)))), IsGraphMatrixOn g hU G) ∧
      ∃ (n : ℕ) (G : GraphMatrix Γ(X.left, U) (ρ.Slots j a) (ρ.Slots j b) (Fin n)
        (Fin (n - Fintype.card (ρ.Slots j a)))), IsGraphMatrixOn g' hU G := by
  have htop : x ∈ (⊤ : X.left.Opens) := trivial
  choose V hV hxV _ n G hG using fun j => exists_graphMatrix_near g j htop
  choose V' hV' hxV' _ n' G' hG' using fun j => exists_graphMatrix_near g' j htop
  let W : X.left.Opens := ⟨⋂ j, (V j : Set X.left) ∩ V' j,
    isOpen_iInter_of_finite fun j => (V j).isOpen.inter (V' j).isOpen⟩
  obtain ⟨U, hU, hxU, hUW⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
    (U := W) (x := x) (Set.mem_iInter.2 fun j => ⟨hxV j, hxV' j⟩)
  exact ⟨U, hU, hxU, fun j =>
    ⟨⟨_, _, (hG j).map hU fun y hy => (Set.mem_iInter.1 (hUW hy) j).1⟩,
      ⟨_, _, (hG' j).map hU fun y hy => (Set.mem_iInter.1 (hUW hy) j).2⟩⟩⟩

/-- Over an affine open where the matrix of the jet is a given invertible matrix the shear is
closed, as the graphs of the jets are. -/
theorem isClosedImmersion_pullback_snd_lift_rightJetAction {K : Type u} [CommRing K] [Algebra k K]
    (i : baseOver k K ⟶ graphAmbient ρ a b ⨯ graphAmbient ρ a b)
    (C : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) K) (hC : ∀ j, ∃ D, C j * D = 1)
    (hval : ∀ (S : Type u) [CommRing S] [Algebra k S] (r : K →ₐ[k] S)
      (φ : JetAlgebra k H (2 * a) →ₐ[k] S)
      (x : Spec (CommRingCat.of S) ⟶ (graphAmbient ρ a b ⨯ affineJetScheme k H (2 * a)).left),
      x ≫ (prod.lift prod.fst (rightJetAction ρ a b)).left =
          Spec.map (CommRingCat.ofHom r.toRingHom) ≫ i.left →
      x ≫ (prod.snd : graphAmbient ρ a b ⨯ _ ⟶ affineJetScheme k H (2 * a)).left =
          Spec.map (CommRingCat.ofHom φ.toRingHom) →
        ∀ j, (C j).map r.toRingHom = (ρ.jetMatrix j a).map φ) :
    IsClosedImmersion (pullback.snd (prod.lift prod.fst (rightJetAction ρ a b)) i).left := by
  set s : graphAmbient ρ a b ⨯ affineJetScheme k H (2 * a) ⟶ _ :=
    prod.lift prod.fst (rightJetAction ρ a b)
  set p1 := pullback.fst s i
  set p2 := pullback.snd s i
  have hw : p1 ≫ s = p2 ≫ i := pullback.condition
  set c := translationGraph ρ C hC
  have hc : p2 ≫ c = (p1 ≫ prod.snd) ≫ jetGraph ρ a := by
    refine graphAmbient_hom_ext_of_values ρ (p := p2) (h := p2 ≫ c)
      fun j A _ _ _ _ x N hx _ => ?_
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective (x ≫ (p1 ≫ prod.snd).left)
    have hk : CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * a))) ≫ ψ =
        CommRingCat.ofHom (algebraMap k A) := by
      have hA : Spec.map (CommRingCat.ofHom (algebraMap k A)) =
          x ≫ (pullback s i).hom := by
        rw [IsScalarTower.algebraMap_eq k K A, CommRingCat.ofHom_comp, Spec.map_comp, ← hx,
          Category.assoc]
        exact congrArg (x ≫ ·) (Over.w p2)
      refine Spec.map_injective ((Spec.map_comp _ _).trans ?_)
      exact ((congrArg (· ≫ _) hψ).trans ((Category.assoc _ _ _).trans
        (congrArg (x ≫ ·) (Over.w (p1 ≫ prod.snd))))).trans hA.symm
    let φ : JetAlgebra k H (2 * a) →ₐ[k] A :=
      { toRingHom := ψ.hom
        commutes' := fun c => congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of A => f.hom c) hk }
    let r : K →ₐ[k] A := IsScalarTower.toAlgHom k K A
    have e := hval A r φ (x ≫ p1.left) (by
      rw [Category.assoc, ← Over.comp_left, hw, Over.comp_left, ← Category.assoc, hx]
      rfl) ((Category.assoc _ _ _).trans hψ.symm) j
    have hφ : x ≫ (p1 ≫ prod.snd).left = Spec.map (CommRingCat.ofHom φ.toRingHom) := hψ.symm
    refine ⟨_, isPointOf_translationGraph ρ C hC j hx, ?_⟩
    rw [show (C j).map (algebraMap K A) = (ρ.jetMatrix j a).map φ from e]
    rw [Category.assoc (p1 ≫ prod.snd), Category.assoc (p1 ≫ prod.snd),
      ← point_comp (p1 ≫ prod.snd),
      hφ, Category.assoc]
    exact isPointOf_jetGraph φ j
  have := isSeparated_graphAmbient ρ a b
  let F := prod.lift (i ≫ (prod.fst : _ ⟶ graphAmbient ρ a b)) c ≫ graphComp ρ a a b
  let F' := i ≫ (prod.snd : _ ⟶ graphAmbient ρ a b)
  let e := equalizer.ι F F'
  let q1 := pullback.fst (e ≫ c) (jetGraph ρ a)
  let q2 := pullback.snd (e ≫ c) (jetGraph ρ a)
  have hs : s ≫ (prod.snd : _ ⟶ graphAmbient ρ a b) =
      prod.lift prod.fst (prod.snd ≫ jetGraph ρ a) ≫ graphComp ρ a a b := by
    rw [prod.lift_snd, rightJetAction]
    refine congrArg (· ≫ _) ?_
    ext1 <;> simp [prod.lift_fst, prod.lift_snd, prod.map_fst, prod.map_snd]
  have hF : p2 ≫ F = p2 ≫ F' := by
    simp only [F, F', ← Category.assoc p2 i, ← hw, Category.assoc, hs, prod.comp_lift_assoc, hc]
    simp only [s, prod.lift_fst]
  let u := pullback.lift (f := e ≫ c) (g := jetGraph ρ a) (equalizer.lift p2 hF) (p1 ≫ prod.snd)
    (by rw [← Category.assoc, equalizer.lift_ι, hc])
  have hv : prod.lift (q1 ≫ e ≫ i ≫ prod.fst) q2 ≫ s = (q1 ≫ e) ≫ i := by
    ext1
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst]
      simp only [Category.assoc]
    · rw [Category.assoc, hs, prod.comp_lift_assoc, prod.lift_fst, prod.lift_snd_assoc,
        ← pullback.condition]
      have h := congrArg (q1 ≫ ·) (equalizer.condition F F')
      simp only [F, F', prod.comp_lift_assoc, Category.assoc] at h ⊢
      exact h
  let v := pullback.lift (f := s) (g := i) (prod.lift (q1 ≫ e ≫ i ≫ prod.fst) q2) (q1 ≫ e) hv
  have hug : u ≫ q1 ≫ e = p2 := by
    rw [pullback.lift_fst_assoc, equalizer.lift_ι]
  have : IsIso u := ⟨v, pullback.hom_ext (by
      rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      ext1
      · rw [Category.assoc, prod.lift_fst, ← Category.assoc q1, ← Category.assoc u (q1 ≫ e), hug,
          ← Category.assoc p2, ← hw, Category.assoc, prod.lift_fst]
      · rw [Category.assoc, prod.lift_snd, pullback.lift_snd]) (by
      rw [Category.assoc, pullback.lift_snd, Category.id_comp, hug]),
    pullback.hom_ext (by
      rw [← cancel_mono e, Category.assoc, Category.assoc, Category.assoc, hug,
        pullback.lift_snd, Category.id_comp]) (by
      rw [Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc, prod.lift_snd,
        Category.id_comp])⟩
  have : IsIso u.left := inferInstanceAs (IsIso ((Over.forget _).map u))
  have : IsClosedImmersion e.left := inferInstance
  have : IsClosedImmersion q1.left := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    ((IsPullback.of_hasPullback (e ≫ c) (jetGraph ρ a)).map (Over.forget _)).flip
    (isClosedImmersion_jetGraph ρ a)
  rw [show p2 = u ≫ q1 ≫ e from hug.symm, Over.comp_left, Over.comp_left]
  infer_instance

/-- **The shear of the action of the jets is a closed immersion.** -/
theorem isClosedImmersion_lift_fst_rightJetAction :
    IsClosedImmersion (prod.lift (prod.fst : _ ⟶ graphAmbient ρ a b)
      (rightJetAction ρ a b)).left := by
  classical
  set X := graphAmbient ρ a b ⨯ graphAmbient ρ a b
  set s : graphAmbient ρ a b ⨯ affineJetScheme k H (2 * a) ⟶ X :=
    prod.lift prod.fst (rightJetAction ρ a b)
  suffices key : ∀ z : X.left, ∃ (V : X.left.Opens) (hV : IsAffineOpen V), z ∈ V ∧
      IsClosedImmersion (pullback.snd s.left hV.fromSpec) by
    choose V hV hz h using key
    exact IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion)
      (Scheme.Cover.mkOfCovers X.left _ (fun z => (hV z).fromSpec)
        (fun z => ⟨z, (hV z).range_fromSpec.ge (hz z)⟩) fun z => inferInstance) h
  intro z
  obtain ⟨U, hU, hzU, hG⟩ := exists_graphMatrices_near (ρ := ρ) (a := a) (b := b)
    (prod.fst : X ⟶ _) prod.snd z
  choose n' G' hG' using fun j => (hG j).2
  choose n G hG using fun j => (hG j).1
  choose T hT using fun j => (G j).exists_rows_mul_eq_one
  choose T' hT' using fun j => (G' j).exists_rows_mul_eq_one
  let C := fun j => ((G' j).leftInv * (G' j).target * T j).toCols₁
  let C' := fun j => ((G j).leftInv * (G j).target * T' j).toCols₁
  -- the values of the two formulas
  have hval : ∀ (S : Type u) [CommRing S] [Algebra k S] (r : Γ(X.left, U) →ₐ[k] S)
      (φ : JetAlgebra k H (2 * a) →ₐ[k] S)
      (x : Spec (CommRingCat.of S) ⟶ (graphAmbient ρ a b ⨯ affineJetScheme k H (2 * a)).left),
      x ≫ s.left = Spec.map (CommRingCat.ofHom r.toRingHom) ≫ hU.fromSpec →
      x ≫ (prod.snd : graphAmbient ρ a b ⨯ _ ⟶ affineJetScheme k H (2 * a)).left =
          Spec.map (CommRingCat.ofHom φ.toRingHom) →
      ∀ j, (C j).map r.toRingHom = (ρ.jetMatrix j a).map φ ∧
        (C j * C' j).map r.toRingHom = 1 := by
    intro S _ _ r φ x hx hφ j
    have h := ker_eq_of_lift_rightJetAction j (hG j) (hG' j) r φ x hx hφ
    have hT₁ := congrArg (fun M : Matrix _ _ Γ(X.left, U) => M.map r.toRingHom) (hT j)
    have hT₂ := congrArg (fun M : Matrix _ _ Γ(X.left, U) => M.map r.toRingHom) (hT' j)
    simp only [Matrix.map_mul, Matrix.fromRows_map, Matrix.map_one _ (map_zero _) (map_one _)]
      at hT₁ hT₂
    simp only [Matrix.map_mul] at h
    have e : (C j).map r.toRingHom = (ρ.jetMatrix j a).map φ := by
      rw [map_toCols₁_mul, Matrix.map_mul]
      exact toCols₁_eq_of_ker_eq h hT₁
    refine ⟨e, ?_⟩
    rw [Matrix.map_mul, e, map_toCols₁_mul, Matrix.map_mul]
    exact mul_toCols₁_eq_one_of_ker_eq h hT₂
  obtain ⟨p, hp⟩ : z ∈ Set.range hU.fromSpec := hU.range_fromSpec.ge hzU
  have hmem : ∀ f ∉ p.asIdeal, z ∈ X.left.basicOpen (U := U) f := fun f hf => by
    rw [← hp, ← Scheme.Hom.mem_preimage, hU.fromSpec_preimage_basicOpen]
    exact hf
  -- pulling back along a basic open
  let res := fun f : Γ(X.left, U) => restrictSections X (X.left.basicOpen_le f)
  let ι := fun f : Γ(X.left, U) =>
    (Over.homMk (hU.basicOpen f).fromSpec (fromSpec_comp_hom X (hU.basicOpen f)) :
      baseOver k Γ(X.left, X.left.basicOpen f) ⟶ X)
  have hres : ∀ f (S : Type u) [CommRing S] [Algebra k S]
      (r : Γ(X.left, X.left.basicOpen f) →ₐ[k] S),
      Spec.map (CommRingCat.ofHom r.toRingHom) ≫ (hU.basicOpen f).fromSpec =
        Spec.map (CommRingCat.ofHom (r.comp (res f)).toRingHom) ≫ hU.fromSpec := by
    intro f S _ _ r
    rw [← hU.map_fromSpec (hU.basicOpen f) (homOfLE (X.left.basicOpen_le f)).op, ← Category.assoc,
      ← Spec.map_comp]
    rfl
  have hscheme : ∀ f, IsClosedImmersion (pullback.snd s (ι f)).left →
      IsClosedImmersion (pullback.snd s.left (hU.basicOpen f).fromSpec) := by
    intro f h
    have sq : IsPullback (pullback.fst s (ι f)).left (pullback.snd s (ι f)).left s.left
        (hU.basicOpen f).fromSpec := (IsPullback.of_hasPullback s (ι f)).map (Over.forget _)
    rw [← IsPullback.isoPullback_inv_snd sq]
    exact @IsClosedImmersion.comp _ _ _ _ _ inferInstance h
  by_cases hone : ∀ j i i', (C j * C' j - 1) i i' ∈ p.asIdeal
  · -- the dets are units near `z`
    have hdet : ∀ j, (C j).det ∉ p.asIdeal := fun j hj => by
      have h1 : (C j * C' j).map (Ideal.Quotient.mk p.asIdeal) = 1 := by
        ext i i'
        have := Ideal.Quotient.eq_zero_iff_mem.2 (hone j i i')
        rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
        rw [Matrix.map_apply, this, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have h2 := congrArg Matrix.det h1
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_mul, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.2 hj, zero_mul, Matrix.det_one] at h2
      have := Ideal.Quotient.nontrivial_iff.2 p.2.ne_top
      exact zero_ne_one h2
    set f : Γ(X.left, U) := ∏ j, (C j).det
    have hf : f ∉ p.asIdeal := fun h => by
      obtain ⟨j, -, hj⟩ := (p.2.prod_mem_iff).1 h
      exact hdet j hj
    refine ⟨_, hU.basicOpen f, hmem f hf, hscheme f ?_⟩
    have hu : ∀ j, IsUnit ((C j).map (res f).toRingHom).det := fun j => by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      refine isUnit_of_dvd_unit (map_dvd _
        (Finset.dvd_prod_of_mem (fun j => (C j).det) (Finset.mem_univ j))) ?_
      exact RingedSpace.isUnit_res_basicOpen _ f
    refine isClosedImmersion_pullback_snd_lift_rightJetAction (ι f)
      (fun j => (C j).map (res f).toRingHom)
      (fun j => ⟨_, Matrix.mul_nonsing_inv _ (hu j)⟩) fun S _ _ r φ x hx hφ j => ?_
    have e := (hval S (r.comp (res f)) φ x (hx.trans (hres f S r)) hφ j).1
    rw [Matrix.map_map]
    exact e
  · -- no translate lies near `z`
    push Not at hone
    obtain ⟨j, i, i', hf⟩ := hone
    set f : Γ(X.left, U) := (C j * C' j - 1) i i'
    refine ⟨_, hU.basicOpen f, hmem f hf, hscheme f ?_⟩
    have : IsEmpty (pullback s (ι f)).left := ⟨fun y => by
      obtain ⟨A, x, -, hy, _, _, _, N, -, hx⟩ := exists_nhd_over_isPointOf (pullback.snd s (ι f))
        (pullback.fst s (ι f) ≫ prod.fst ≫ graphProj ρ a b j ≫ graphFactorι k _ _) y
      obtain ⟨ψ, hψ⟩ := Spec.map_surjective
        (x ≫ (pullback.fst s (ι f) ≫ prod.snd : _ ⟶ affineJetScheme k H (2 * a)).left)
      have hk : CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * a))) ≫ ψ =
          CommRingCat.ofHom (algebraMap k A) := by
        have hA : Spec.map (CommRingCat.ofHom (algebraMap k A)) =
            x ≫ (pullback s (ι f)).hom := by
          rw [IsScalarTower.algebraMap_eq k Γ(X.left, X.left.basicOpen f) A,
            CommRingCat.ofHom_comp, Spec.map_comp, ← hx, Category.assoc]
          exact congrArg (x ≫ ·) (Over.w (pullback.snd s (ι f)))
        refine Spec.map_injective ((Spec.map_comp _ _).trans ?_)
        exact ((congrArg (· ≫ _) hψ).trans ((Category.assoc _ _ _).trans
          (congrArg (x ≫ ·) (Over.w _)))).trans hA.symm
      let φ : JetAlgebra k H (2 * a) →ₐ[k] A :=
        { toRingHom := ψ.hom
          commutes' := fun c =>
            congrArg (fun g : CommRingCat.of k ⟶ CommRingCat.of A => g.hom c) hk }
      let r : Γ(X.left, X.left.basicOpen f) →ₐ[k] A := IsScalarTower.toAlgHom k _ A
      have e := (hval A (r.comp (res f)) φ (x ≫ (pullback.fst s (ι f)).left) (by
        rw [Category.assoc, ← Over.comp_left, pullback.condition, Over.comp_left, ← Category.assoc,
          hx]
        exact hres f A r) ((Category.assoc _ _ _).trans hψ.symm) j).2
      have h0 : r ((res f) f) = 0 := by
        have := congrArg (fun M : Matrix _ _ A => M i i') e
        simp only [Matrix.map_apply] at this
        change (r.comp (res f)).toRingHom ((C j * C' j - 1) i i') = 0
        rw [Matrix.sub_apply, map_sub, this, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have hu := (RingedSpace.isUnit_res_basicOpen X.left.toLocallyRingedSpace.toRingedSpace f).map
        r.toRingHom
      obtain ⟨q, -⟩ := hy
      exact q.2.ne_top (Ideal.eq_top_of_isUnit_mem _ q.asIdeal.zero_mem (h0 ▸ hu))⟩
    infer_instance

end SatakePackage.LanglandsSatake

end
