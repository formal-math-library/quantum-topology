import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.DownwardScalar
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.LayerFunctor
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.UpwardScalar
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.VacuumPresheaf

/-!
# The layer at the vacuum

In a tensor product of two lowest representations the lowest vector tensor the highest one is
sent by an element `a ⊗ b` of the layer, at the block of content `ν'`, to a functional at an entry
of `b` times a flipped entry of `a`. So what kills the layer there is killed by all these values.

## Main statements

* `Canon.KLR.Cyclotomic.functionals_eq_zero_of_actionEval`
-/

noncomputable section

open CategoryTheory TensorProduct
open scoped ModuleCat.Algebra

namespace Canon.KLR.Cyclotomic

universe u v

open SizeAlgebra SignedIndex TwoKacMoody TwoKacMoody.Action CategorifiedQuantumGroup

open scoped Classical

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type v} [Field k]
  {P : KLRParameters D k} {a₁ a₂ : I → Polynomial k} {ν ν' : I →₀ ℕ}
  {Pr₁ : ObjectProperty (Modules P a₁)} {h₁ : ∀ s M, Pr₁ M → Pr₁ (((lowestAction P a₁).G s).obj M)}
  {Pr₂ : ObjectProperty (Modules P a₂)} {h₂ : ∀ s M, Pr₂ M → Pr₂ (((lowestAction P a₂).G s).obj M)}
  {S : TwoKacMoody.Action k (Presheaves Pr₁ Pr₂) I}
  {X : MixedCrossings (onValues h₁ Pr₂) (onArguments Pr₁ h₂)} (T : Blocks X S)

/-! ### Projections to the blocks -/

/-- The projection to the upward block at an argument. -/
def upProj (w : SignedSequence I) (N : Presheaves Pr₁ Pr₂) (Y : Pr₂.FullSubcategory) :
    (valueAt Y).obj (S.pathObj w N) ⟶ (lowestAction P a₁).pathObj w ((valueAt Y).obj N) :=
  (valueAt Y).map (T.projPath w N) ≫ eqToHom (valueAt_postPath h₁ w N Y)

/-- The projection to the downward block at an argument. -/
def downProj (w : SignedSequence I) (N : Presheaves Pr₁ Pr₂) (Y : Pr₂.FullSubcategory) :
    (valueAt Y).obj (S.pathObj w N) ⟶ (valueAt ((subAction h₂).backObj w Y)).obj N :=
  (valueAt Y).map (T.symm.projPath w N) ≫ eqToHom (valueAt_prePath w N Y)

@[reassoc (attr := simp)]
lemma upIncl_upProj (w : SignedSequence I) (N : Presheaves Pr₁ Pr₂) (Y : Pr₂.FullSubcategory) :
    upIncl T w N Y ≫ upProj T w N Y = 𝟙 _ := by
  rw [upIncl, upProj, Category.assoc, ← Functor.map_comp_assoc, T.inclPath_projPath,
    CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

@[reassoc (attr := simp)]
lemma downIncl_downProj (w : SignedSequence I) (N : Presheaves Pr₁ Pr₂)
    (Y : Pr₂.FullSubcategory) :
    downIncl T w N Y ≫ downProj T w N Y = 𝟙 _ := by
  rw [downIncl, downProj, Category.assoc, ← Functor.map_comp_assoc, T.symm.inclPath_projPath,
    CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

/-! ### Reading back along downward sequences -/

lemma readSeq_smul (s : Seq ν') (Y : Pr₂.FullSubcategory) (n : ℕ) (c : k)
    (y : ((subAction h₂).backObj (downwardSequence s) Y).obj 0) :
    readSeq s Y n (c • y) = c • readSeq s Y n y := by
  show readDown _ Y.obj n (((eqToHom (backObj_downwardSequence (h₂ := h₂) s Y)) 0).hom
      (algebraMap k (CyclotomicAlgebra P 0 a₂) c • y)) = _
  rw [LinearMap.map_smul, readDown_smul]
  rfl

/-- The functional of reading back followed by a functional of the block. -/
def readFunctional (s : Seq ν') (hY : Pr₂ (blockObj P a₂ ν'))
    (l : CyclotomicAlgebra P (size ν') a₂ →ₗ[k] k) :
    Module.Dual k (((subAction h₂).backObj (downwardSequence s) ⟨_, hY⟩).obj 0) where
  toFun y := l (readSeq s ⟨_, hY⟩ (size ν') y).1
  map_add' y y' := by rw [map_add]; exact map_add l _ _
  map_smul' c y := by
    rw [readSeq_smul, RingHom.id_apply]
    exact (congrArg l (Algebra.smul_def c _).symm).trans (l.map_smul c _)

/-! ### Generators of the two blocks -/

variable {X₀ : Type*} [AddCommGroup X₀] [Module.Free ℤ X₀] [Module.Finite ℤ X₀]
  {R : RootDatum D X₀} [P.IsCyclic] {HW : Presheaves Pr₁ Pr₂ → X₀ → Prop}

omit [P.IsCyclic] in
/-- The weight idempotent fixes the generator of the block of an upward sequence. -/
lemma weightQuot_smul_blockGen (N : Presheaves Pr₁ Pr₂) (Y : Pr₂.FullSubcategory)
    (x : (valueAt Y).obj N 0) (s : Seq ν) :
    weightQuot (P := P) (a := a₁) ⟨ν, rfl⟩ • blockGen T N Y x s = blockGen T N Y x s := by
  conv_lhs => rw [← flip_e_smul_blockGen s, smul_smul, ← map_mul]
  rw [show weightIdem P (size ν) ⟨ν, rfl⟩ * sizeIncl P ν (KLR.flip P ν (KLR.e P s)) =
    sizeIncl P ν (KLR.flip P ν (KLR.e P s)) from funext fun μ => by
      rw [Pi.mul_apply, weightIdem_apply, sizeIncl_apply]
      split_ifs with h
      · exact one_mul _
      · rw [zero_mul, Pi.single_eq_of_ne h], flip_e_smul_blockGen]

omit [P.IsCyclic] in
/-- The upward block is natural on generators. -/
lemma map_pathMap_blockGen {N N' : Presheaves Pr₁ Pr₂} (f : N ⟶ N') (Y : Pr₂.FullSubcategory)
    (x : (valueAt Y).obj N 0) (t : Seq ν) :
    (((valueAt Y).map (S.pathMap (upwardSequence t) f)) (size ν)).hom (blockGen T N Y x t) =
      blockGen T N' Y ((((valueAt Y).map f) 0).hom x) t :=
  ((LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (congrFun (upIncl_naturality T (t.1.map pos) f Y) (size ν)))
      (genWord t.1 ((valueAt Y).obj N) (size ν) x)).symm).trans
    (congrArg ((upIncl T (t.1.map pos) N' Y) (size ν)).hom (pathMap_genWord t.1 _ _ x))

variable (hS : S.IsRepresentation R.toGeneralized P.Q HW)
  (hPr : ∀ Y, Pr₂ Y → Pr₁ (functionals P a₁ Y)) {lam : X₀} (hM : HW (vacuumPresheaf hPr) lam)

/-- The image of a functional in the downward block. -/
def downVector (s : Seq ν') (Y : Pr₂.FullSubcategory)
    (φ : Module.Dual k (((subAction h₂).backObj (downwardSequence s) Y).obj 0)) :
    (valueAt Y).obj (S.pathObj (downwardSequence s) (vacuumPresheaf hPr)) 0 :=
  ((downIncl T (downwardSequence s) (vacuumPresheaf hPr) Y) 0).hom (ofFunctional hPr _ φ)

/-- The value at an element of the block of a pair of sequences. -/
def blockValue (t : Seq ν) (t' : Seq ν') (Y : Pr₂.FullSubcategory)
    (y : ((subAction h₂).backObj (downwardSequence t') Y).obj 0) :
    (valueAt Y).obj (S.pathObj (upwardSequence t)
      (S.pathObj (downwardSequence t') (vacuumPresheaf hPr))) ⟶ regular P a₁ :=
  upProj T (t.1.map pos) _ Y ≫ (lowestAction P a₁).pathMap (t.1.map pos)
    (downProj T (downwardSequence t') (vacuumPresheaf hPr) Y ≫ pairWith hPr _ y) ≫
      toRegular P a₁ t.1

omit [P.IsCyclic] in
lemma blockValue_blockGen (t : Seq ν) (t' : Seq ν') (Y : Pr₂.FullSubcategory)
    (y : ((subAction h₂).backObj (downwardSequence t') Y).obj 0)
    (φ : Module.Dual k (((subAction h₂).backObj (downwardSequence t') Y).obj 0)) :
    ((blockValue T hPr t t' Y y) (size ν)).hom
        (blockGen T _ Y (downVector T hPr t' Y φ) t) =
      φ y • cyclotomicMk P (size ν) a₁ (sizeIncl P ν (KLR.flip P ν (KLR.e P t))) := by
  let N' := S.pathObj (downwardSequence t') (vacuumPresheaf hPr)
  let x' : (valueAt Y).obj N' 0 := downVector T hPr t' Y φ
  let F : (valueAt Y).obj N' ⟶ vacuum P a₁ :=
    downProj T (downwardSequence t') (vacuumPresheaf hPr) Y ≫ pairWith hPr _ y
  have h1 : ((upProj T (t.1.map pos) N' Y) (size ν)).hom (blockGen T N' Y x' t) =
      genWord t.1 ((valueAt Y).obj N') (size ν) x' :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (congrFun (upIncl_upProj T (t.1.map pos) N' Y) (size ν))) _
  have h2 : (F 0).hom x' = ((pairWith hPr _ y) 0).hom (ofFunctional hPr _ φ) :=
    congrArg ((pairWith hPr _ y) 0).hom (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (congrFun (downIncl_downProj T (downwardSequence t') (vacuumPresheaf hPr) Y) 0))
        (ofFunctional hPr _ φ))
  refine (congrArg (fun v => ((toRegular P a₁ t.1) (size ν)).hom
    ((((lowestAction P a₁).pathMap (t.1.map pos) F) (size ν)).hom v)) h1).trans ?_
  rw [pathMap_genWord, h2]
  show ((toRegular P a₁ t.1) (size ν)).hom (genWord t.1 (vacuum P a₁) (size ν)
    (((pairWith hPr _ y) 0).hom (ofFunctional hPr _ φ))) = _
  rw [pairWith_ofFunctional]
  have hc : ∀ c : k, genWord t.1 (vacuum P a₁) (size ν)
      (algebraMap k (CyclotomicAlgebra P 0 a₁) c) =
      c • genWord t.1 (vacuum P a₁) (size ν) (1 : CyclotomicAlgebra P 0 a₁) := fun c => by
    have h := pathMap_genWord t.1 (c • 𝟙 (vacuum P a₁)) (size ν) (1 : CyclotomicAlgebra P 0 a₁)
    rw [TwoKacMoody.Action.pathMap_smul, TwoKacMoody.Action.pathMap_id] at h
    refine Eq.trans ?_ h.symm
    exact congrArg (genWord t.1 (vacuum P a₁) (size ν))
      (Algebra.algebraMap_eq_smul_one (A := CyclotomicAlgebra P 0 a₁) c)
  rw [hc]
  refine (((toRegular P a₁ t.1) (size ν)).hom.map_smul
    (algebraMap k (CyclotomicAlgebra P (size ν) a₁) (φ y)) _).trans ?_
  rw [flip_e, ← E_eq_sizeIncl, algebraMap_smul]
  refine congrArg (φ y • ·) ?_
  show ((toRegular P a₁ t.1) (size ν)).hom _ = cyclotomicMk P (size ν) a₁ (E P t.1.reverse)
  rw [← t.length_eq]
  exact toRegular_genWord t.1

/-! ### The values -/

omit [P.IsCyclic] in
lemma pathObj_sorted (M₀ : Presheaves Pr₁ Pr₂) (u : Seq ν) (u' : Seq ν') :
    S.pathObj (upwardSequence u) (S.pathObj (downwardSequence u') M₀) =
      S.pathObj (sortedPaths ν ν' (u, (u', ()))) M₀ :=
  ((congrArg (S.pathObj · M₀)
    (congrArg (upwardSequence u ++ ·) (List.append_nil (downwardSequence u')))).trans
      (S.pathObj_append _ _ M₀)).symm

/-- An element at the block of a pair of sequences. -/
def layerVector (s : Seq ν) (s' : Seq ν') (Y : Pr₂.FullSubcategory)
    (φ : Module.Dual k (((subAction h₂).backObj (downwardSequence s') Y).obj 0)) :
    (valueAt Y).obj (S.pathObj (sortedPaths ν ν' (s, (s', ()))) (vacuumPresheaf hPr)) (size ν) :=
  (((valueAt Y).map (eqToHom (pathObj_sorted (vacuumPresheaf hPr) s s'))) (size ν)).hom
    (blockGen T _ Y (downVector T hPr s' Y φ) s)

variable (R lam) in
/-- The value of a 2-arrow between sorted sequences on the element of one block, read at the
block of another. -/
def layerValue (s t : Seq ν) (s' t' : Seq ν') (Y : Pr₂.FullSubcategory)
    (φ : Module.Dual k (((subAction h₂).backObj (downwardSequence s') Y).obj 0))
    (y : ((subAction h₂).backObj (downwardSequence t') Y).obj 0)
    (r : (presentation R P).PathRing lam (sortedPaths (I := I) ν ν')) :
    CyclotomicAlgebra P (size ν) a₁ :=
  (((valueAt Y).map (eqToHom (pathObj_sorted (vacuumPresheaf hPr) t t').symm) ≫
      blockValue T hPr t t' Y y) (size ν)).hom
    ((((valueAt Y).map (pathEntry (toRouquier R P) S (vacuumPresheaf hPr) r (s, (s', ()))
      (t, (t', ())))) (size ν)).hom (layerVector T hPr s s' Y φ))

include hS hM

lemma layerValue_zero (s t : Seq ν) (s' t' : Seq ν') (Y : Pr₂.FullSubcategory)
    (φ : Module.Dual k (((subAction h₂).backObj (downwardSequence s') Y).obj 0))
    (y : ((subAction h₂).backObj (downwardSequence t') Y).obj 0) :
    layerValue T R hPr lam s t s' t' Y φ y 0 = 0 := by
  rw [layerValue, pathEntry_zero (respects_toRouquier R P) hS hM, Functor.map_zero]
  exact (((valueAt Y).map (eqToHom (pathObj_sorted (vacuumPresheaf hPr) t t').symm) ≫
    blockValue T hPr t t' Y y) (size ν)).hom.map_zero

lemma layerValue_add (s t : Seq ν) (s' t' : Seq ν') (Y : Pr₂.FullSubcategory)
    (φ : Module.Dual k (((subAction h₂).backObj (downwardSequence s') Y).obj 0))
    (y : ((subAction h₂).backObj (downwardSequence t') Y).obj 0)
    (r r' : (presentation R P).PathRing lam (sortedPaths (I := I) ν ν')) :
    layerValue T R hPr lam s t s' t' Y φ y (r + r') =
      layerValue T R hPr lam s t s' t' Y φ y r + layerValue T R hPr lam s t s' t' Y φ y r' := by
  rw [layerValue, pathEntry_add (respects_toRouquier R P) hS hM, Functor.map_add]
  exact (((valueAt Y).map (eqToHom (pathObj_sorted (vacuumPresheaf hPr) t t').symm) ≫
    blockValue T hPr t t' Y y) (size ν)).hom.map_add _ _

lemma layerValue_tmul (s t : Seq ν) (s' t' : Seq ν') (hY : Pr₂ (blockObj P a₂ ν'))
    (l : CyclotomicAlgebra P (size ν') a₂ →ₗ[k] k)
    {y : ((subAction h₂).backObj (downwardSequence t') ⟨blockObj P a₂ ν', hY⟩).obj 0}
    (hy : (readSeq t' ⟨blockObj P a₂ ν', hY⟩ (size ν') y).1 =
      cyclotomicMk P (size ν') a₂ (E P t'.1))
    (a : KLRAlgebra P ν) (b : KLRAlgebra P ν') :
    layerValue T R hPr lam s t s' t' _ (readFunctional s' hY l) y
        (layerMap R P lam ν ν' (a ⊗ₜ b)) =
      l (cyclotomicMk P (size ν') a₂ (sizeIncl P ν' (e P s' * b * e P t'))) •
        cyclotomicMk P (size ν) a₁ (sizeIncl P ν (KLR.flip P ν (e P s * a * e P t))) := by
  let Y : Pr₂.FullSubcategory := ⟨blockObj P a₂ ν', hY⟩
  show (((valueAt Y).map _ ≫ blockValue T hPr t t' Y y) (size ν)).hom _ = _
  obtain ⟨e₁, e₂, he⟩ := pathEntry_layerMap (respects_toRouquier R P) hS hM a b s t s' t'
  obtain ⟨G, hG, hread⟩ := exists_downIncl_entry (T := T)
      (N := (vacuumPresheaf hPr)) hS hM Y b s' t'
  have hN : HW (S.pathObj (downwardSequence s') (vacuumPresheaf hPr))
      (downwardWeight R lam ν') := by
    rw [downwardWeight_eq lam s']
    have h' := hS.pathObj_weight (TwoKacMoody.Generator.degree R) hM (downwardSequence s')
    rwa [show (TwoKacMoody.quiver R.toGeneralized (TwoKacMoody.Generator.degree R)).pathWeight
      (downwardSequence s') = R.seqWeight (downwardSequence s') from
        R.toGeneralized_seqWeight _] at h'
  have hmap : (((valueAt Y).map
      (pathEntry (toRouquier R P) S (vacuumPresheaf hPr) (downwardKLR R P lam ν' b) s' t')) 0).hom
        (downVector T hPr s' Y (readFunctional s' hY l)) =
      downVector T hPr t' Y ((readFunctional s' hY l).comp
        ((G.hom 0).hom.restrictScalars k)) := by
    rw [downVector, ← comp_hom_apply (downIncl T _ _ _), hG, comp_hom_apply,
      valueMap_ofFunctional]
    rfl
  have hval : readFunctional s' hY l ((G.hom 0).hom y) =
      l (cyclotomicMk P (size ν') a₂ (sizeIncl P ν' (e P s' * b * e P t'))) := by
    refine (congrArg (fun w => l w.1) (hread y)).trans (congrArg l ?_)
    refine (congrArg (_ * ·) hy).trans ?_
    rw [E_eq_sizeIncl, ← map_mul, ← sizeIncl_mul, mul_assoc _ (e P t'), e_mul_self]
  rw [he, layerVector, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  simp only [eqToHom_map, comp_hom_apply]
  simp only [← comp_hom_apply (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl]
  show ((blockValue T hPr t t' Y y) (size ν)).hom
    ((((valueAt Y).map (S.pathMap (upwardSequence t) _)) (size ν)).hom
      ((((valueAt Y).map (pathEntry (toRouquier R P) S _
        (upwardKLR R P (downwardWeight R lam ν') ν a) s t)) (size ν)).hom _)) = _
  let r := cyclotomicMk P (size ν) a₁
    (sizeIncl P ν (KLR.flip P ν (e P s * a * e P t)))
  let f := pathEntry (toRouquier R P) S (vacuumPresheaf hPr) (downwardKLR R P lam ν' b) s' t'
  refine (congrArg (fun v => ((blockValue T hPr t t' Y y) (size ν)).hom
    ((((valueAt Y).map (S.pathMap (upwardSequence t) f)) (size ν)).hom v))
      (actsUp hS hN a s t)).trans ?_
  refine (congrArg ((blockValue T hPr t t' Y y) (size ν)).hom
    ((LinearMap.map_smul _ r _).trans (congrArg (r • ·) ((map_pathMap_blockGen T f Y _ t).trans
      (congrArg (fun v => blockGen T _ Y v t) hmap))))).trans ?_
  refine (LinearMap.map_smul _ r _).trans ((congrArg (r • ·)
    (blockValue_blockGen T hPr t t' Y y _)).trans ?_)
  show r * _ = _
  rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hval]
  refine (mul_smul_comm _ r _).trans (congrArg (_ • ·) ?_)
  rw [← map_mul, ← sizeIncl_mul, ← map_mul, mul_assoc _ (e P t), e_mul_self]

include T in
/-- An element of the layer that the evaluation at the block of content `ν'` kills is killed by
every functional on the entries of the second factor. -/
theorem functionals_eq_zero_of_actionEval (hY : Pr₂ (blockObj P a₂ ν'))
    {z : LayerAlgebra P ν ν'}
    (h : (actionEval (respects_toRouquier R P) hS hM (layerFunctor ν ⟨blockObj P a₂ ν', hY⟩)
      ν ν').hom (layerMap R P lam ν ν' z) = 0)
    (s t : Seq ν) (s' t' : Seq ν') (l : CyclotomicAlgebra P (size ν') a₂ →ₗ[k] k) :
    TensorProduct.lift (LinearMap.mk₂ k
      (fun x y => l (cyclotomicMk P (size ν') a₂ (sizeIncl P ν' (e P s' * y * e P t'))) •
        cyclotomicMk P (size ν) a₁ (sizeIncl P ν (KLR.flip P ν (e P s * x * e P t))))
      (fun x x' y => by simp [mul_add, add_mul])
      (fun c x y => by simp [smul_comm c])
      (fun x y y' => by simp [mul_add, add_mul, add_smul])
      (fun c x y => by simp [mul_smul])) z = 0 := by
  let Y : Pr₂.FullSubcategory := ⟨blockObj P a₂ ν', hY⟩
  let M₀ : Presheaves Pr₁ Pr₂ := vacuumPresheaf hPr
  obtain ⟨y₀, hy₀⟩ := exists_readDown_blockObj (a := a₂) t'
  let y : ((subAction h₂).backObj (downwardSequence t') Y).obj 0 :=
    ((eqToHom (backObj_downwardSequence (h₂ := h₂) t' Y).symm) 0).hom y₀
  have hy : (readSeq t' Y (size ν') y).1 = cyclotomicMk P (size ν') a₂ (E P t'.1) := by
    refine Eq.trans ?_ hy₀
    show (readDown _ _ _ ((((eqToHom (backObj_downwardSequence (h₂ := h₂) t' Y).symm ≫
      eqToHom (backObj_downwardSequence (h₂ := h₂) t' Y))) 0).hom y₀)).1 = _
    rw [eqToHom_trans, eqToHom_refl]
    rfl
  have key : ∀ z : LayerAlgebra P ν ν',
      layerValue T R hPr lam s t s' t' Y (readFunctional s' hY l) y (layerMap R P lam ν ν' z) =
      TensorProduct.lift (LinearMap.mk₂ k
        (fun x y => l (cyclotomicMk P (size ν') a₂ (sizeIncl P ν' (e P s' * y * e P t'))) •
          cyclotomicMk P (size ν) a₁ (sizeIncl P ν (KLR.flip P ν (e P s * x * e P t))))
        (fun x x' y => by simp [mul_add, add_mul])
        (fun c x y => by simp [smul_comm c])
        (fun x y y' => by simp [mul_add, add_mul, add_smul])
        (fun c x y => by simp [mul_smul])) z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, layerValue_zero T hS hPr hM]
    | tmul a b => exact layerValue_tmul T hS hPr hM s t s' t' hY l hy a b
    | add z z' hz hz' => rw [map_add, map_add, layerValue_add T hS hPr hM, hz, hz']
  rw [← key]
  have hm : weightQuot (P := P) (a := a₁) ⟨ν, rfl⟩ •
      layerVector T hPr s s' Y (readFunctional s' hY l) =
        layerVector T hPr s s' Y (readFunctional s' hY l) :=
    (LinearMap.map_smul _ _ _).symm.trans (congrArg _ (weightQuot_smul_blockGen T _ Y _ s))
  rw [layerValue, apply_eq_zero_of_layerFunctor_map
    (map_pathEntry_eq_zero (respects_toRouquier R P) hS hM (layerFunctor ν Y) h
      (s, (s', ())) (t, (t', ()))) hm]
  exact (((valueAt Y).map (eqToHom (pathObj_sorted (vacuumPresheaf hPr) t t').symm) ≫
    blockValue T hPr t t' Y y) (size ν)).hom.map_zero

end Canon.KLR.Cyclotomic

end
