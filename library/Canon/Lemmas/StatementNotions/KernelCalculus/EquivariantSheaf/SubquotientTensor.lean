/-
Tensor products of cyclic subquotients.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientCyclic
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.DerivedTensorPairing

/-!
# Tensor products of cyclic subquotients

Products of coordinates pair the sheaves of two subquotients into that of their tensor product.  If
both are cyclic on every open and the quotients of the functions by their two ideals are
Tor-independent, the derived tensor product of the sheaves is that of the tensor product, in degree
zero.

## Main definitions and results

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Subquotient.tensorPairing`
* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Subquotient.nonempty_derivedTensor_iso`
-/

open CategoryTheory MonoidalCategory Matrix DirectSum TensorProduct

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Subquotient

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram
  _root_.AlgebraicGeometry.GradedRingDiagram.Subquotient

open KernelCalculus

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} {ι κ : Type}
  (S : X.Subquotient ι) (T : X.Subquotient κ)

theorem mul_mem_weightPart {U : P} {i j : ℤ} (v : S.weightPart (⟨U, i⟩ : X.Site))
    (w : T.weightPart (⟨U, j⟩ : X.Site)) :
    (fun p : ι × κ => v.1 p.1 * w.1 p.2) ∈ (S.tensorSpan T).weightPart (⟨U, i + j⟩ : X.Site) :=
  ⟨Submodule.subset_span ⟨v.1, v.2.1, w.1, w.2.1, rfl⟩, fun p => by
    show v.1 p.1 * w.1 p.2 ∈ X.piece U (i + j - (S.exp p.1 + T.exp p.2))
    rw [add_sub_add_comm]
    exact mul_mem_piece (v.2.2 p.1) (w.2.2 p.2)⟩

/-- The products of the coordinates of two sections. -/
def mulSection (U : P) (i j : ℤ) :
    S.weightPart (⟨U, i⟩ : X.Site) →ₗ[ℂ] T.weightPart (⟨U, j⟩ : X.Site) →ₗ[ℂ]
      (S.tensorSpan T).weightPart (⟨U, i + j⟩ : X.Site) :=
  LinearMap.mk₂ ℂ (fun v w => ⟨_, mul_mem_weightPart S T v w⟩)
    (fun v v' w => Subtype.ext (funext fun p => by simp [add_mul]))
    (fun c v w => Subtype.ext (funext fun p => by simp))
    (fun v w w' => Subtype.ext (funext fun p => by simp [mul_add]))
    fun c v w => Subtype.ext (funext fun p => by simp)

/-- The class of the product, among the sums of sections of all weights. -/
def mulTotOf (U : P) (i j : ℤ) :
    S.weightPart (⟨U, i⟩ : X.Site) →ₗ[ℂ] T.weightPart (⟨U, j⟩ : X.Site) →ₗ[ℂ]
      Tot (S.tensorSpan T).toModule U :=
  (mulSection S T U i j).compr₂
    (totOf (S.tensorSpan T).toModule U (i + j) ∘ₗ ((S.tensorSpan T).weightZero _).mkQ)

theorem mulTotOf_eq_zero {U : P} {i j : ℤ} (v : S.weightPart (⟨U, i⟩ : X.Site))
    (w : T.weightPart (⟨U, j⟩ : X.Site)) (h : v.1 ∈ S.den U ∨ w.1 ∈ T.den U) :
    mulTotOf S T U i j v w = 0 := by
  refine (congrArg (totOf (S.tensorSpan T).toModule U (i + j))
    ((Submodule.Quotient.mk_eq_zero _).2 ?_)).trans (map_zero _)
  show (fun p : ι × κ => v.1 p.1 * w.1 p.2) ∈ (S.tensorSpan T).den U
  rcases h with h | h
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨v.1, h, w.1, w.2.1, rfl⟩)
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨v.1, v.2.1, w.1, h, rfl⟩)

/-- The product on classes of sections of two weights. -/
def mulClass (U : P) (i j : ℤ) :
    S.toModule.obj.obj (⟨U, i⟩ : X.Site) →ₗ[ℂ] T.toModule.obj.obj (⟨U, j⟩ : X.Site) →ₗ[ℂ]
      Tot (S.tensorSpan T).toModule U :=
  Submodule.liftQ (S.weightZero _)
    (Submodule.liftQ (T.weightZero _) (mulTotOf S T U i j).flip fun w hw =>
      LinearMap.ext fun v => mulTotOf_eq_zero S T v w (.inr hw)).flip
    fun v hv => Submodule.linearMap_qext _ (LinearMap.ext fun w =>
      mulTotOf_eq_zero S T v w (.inl hv))

/-- The product on sums of sections of all weights. -/
def mulTot (U : P) :
    Tot S.toModule U →ₗ[ℂ] Tot T.toModule U →ₗ[ℂ] Tot (S.tensorSpan T).toModule U :=
  DirectSum.toModule ℂ ℤ _ fun i =>
    (DirectSum.toModule ℂ ℤ _ fun j => (mulClass S T U i j).flip).flip

theorem mulTot_totOf (U : P) (i j : ℤ) (v : S.weightPart (⟨U, i⟩ : X.Site))
    (w : T.weightPart (⟨U, j⟩ : X.Site)) :
    mulTot S T U (totOf _ U i (Submodule.Quotient.mk v)) (totOf _ U j (Submodule.Quotient.mk w)) =
      totOf _ U (i + j) (Submodule.Quotient.mk (mulSection S T U i j v w)) := by
  refine (LinearMap.congr_fun (DirectSum.toModule_lof ℂ (M := fun d : ℤ =>
    S.toModule.obj.obj (⟨U, d⟩ : X.Site)) _ _) _).trans ?_
  exact LinearMap.congr_fun (DirectSum.toModule_lof ℂ (M := fun d : ℤ =>
    T.toModule.obj.obj (⟨U, d⟩ : X.Site)) _ _) _

theorem totOf_mk_eq {S : X.Subquotient ι} {U : P} {k l : ℤ} (hkl : k = l)
    (v : S.weightPart (⟨U, k⟩ : X.Site)) (w : S.weightPart (⟨U, l⟩ : X.Site)) (h : v.1 = w.1) :
    totOf S.toModule U k (Submodule.Quotient.mk v) =
      totOf S.toModule U l (Submodule.Quotient.mk w) := by
  subst hkl
  rw [Subtype.ext h]

/-- A homogeneous multiple of a class of a section is the class of the multiple. -/
theorem smul_totOf_mk {S : X.Subquotient ι} {U : P} {k d : ℤ} {f : X.ring U}
    (hf : f ∈ X.piece U d) (v : S.weightPart (⟨U, k⟩ : X.Site)) :
    ∃ w : S.weightPart (⟨U, k + d⟩ : X.Site), w.1 = f • v.1 ∧
      f • totOf S.toModule U k (Submodule.Quotient.mk v) =
        totOf S.toModule U (k + d) (Submodule.Quotient.mk w) :=
  have h : f ∈ X.piece U (k + d - k) := by rwa [add_sub_cancel_left]
  ⟨⟨Subquotient.act (Site.homMk le_rfl h) v.1, S.act_mem _ v.2⟩, act_homMk h v.1,
    smul_totOf rfl hf _⟩

theorem mulTot_smul_left (U : P) (f : X.ring U) (x : Tot S.toModule U) (y : Tot T.toModule U) :
    mulTot S T U (f • x) y = f • mulTot S T U x y := by
  induction f using piece_induction with
  | hadd a b ha hb => simp only [add_smul, map_add, LinearMap.add_apply, ha, hb]
  | hpiece d a hd =>
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [smul_add, map_add, LinearMap.add_apply, hx, hx']
    | of i x =>
      induction y using DirectSum.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [smul_add, map_add, hy, hy']
      | of j y =>
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        obtain ⟨v', hv', hv⟩ := smul_totOf_mk hd v
        obtain ⟨u, hu, hu'⟩ := smul_totOf_mk hd (mulSection S T U i j v w)
        show mulTot S T U (a • totOf _ U i _) (totOf _ U j _) =
          a • mulTot S T U (totOf _ U i _) (totOf _ U j _)
        rw [hv, mulTot_totOf, mulTot_totOf, hu']
        refine totOf_mk_eq (by ring) _ _ ?_
        rw [hu]
        show (fun p : ι × κ => v'.1 p.1 * w.1 p.2) = a • fun p : ι × κ => v.1 p.1 * w.1 p.2
        funext p
        simp only [hv', Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem mulTot_smul_right (U : P) (f : X.ring U) (x : Tot S.toModule U) (y : Tot T.toModule U) :
    mulTot S T U x (f • y) = f • mulTot S T U x y := by
  induction f using piece_induction with
  | hadd a b ha hb => simp only [add_smul, map_add, ha, hb]
  | hpiece d a hd =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [smul_add, map_add, hy, hy']
    | of j y =>
      induction x using DirectSum.induction_on with
      | zero => simp
      | add x x' hx hx' => simp only [smul_add, map_add, LinearMap.add_apply, hx, hx']
      | of i x =>
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        obtain ⟨w', hw', hw⟩ := smul_totOf_mk hd w
        obtain ⟨u, hu, hu'⟩ := smul_totOf_mk hd (mulSection S T U i j v w)
        show mulTot S T U (totOf _ U i _) (a • totOf _ U j _) =
          a • mulTot S T U (totOf _ U i _) (totOf _ U j _)
        rw [hw, mulTot_totOf, mulTot_totOf, hu']
        refine totOf_mk_eq (by ring) _ _ ?_
        rw [hu]
        show (fun p : ι × κ => v.1 p.1 * w'.1 p.2) = a • fun p : ι × κ => v.1 p.1 * w.1 p.2
        funext p
        simp only [hw', Pi.smul_apply, smul_eq_mul, mul_left_comm]

theorem totRes_totOf_mk {S : X.Subquotient ι} {U V : P} (h : U ≤ V) {k : ℤ}
    (v : S.weightPart (⟨U, k⟩ : X.Site)) :
    ∃ w : S.weightPart (⟨V, k⟩ : X.Site), w.1 = X.res h ∘ v.1 ∧
      totRes S.toModule h (totOf S.toModule U k (Submodule.Quotient.mk v)) =
        totOf S.toModule V k (Submodule.Quotient.mk w) := by
  refine ⟨⟨Subquotient.act (homComponent h k k 1) v.1, S.act_mem _ v.2⟩, ?_,
    DirectSum.toModule_lof _ _ _⟩
  show Subquotient.act (homComponent h k k 1) v.1 = _
  rw [act_of_le _ h, homComponent_coe h (by rw [sub_self]; exact one_mem_piece V), one_smul]

theorem totRes_mulTot {U V : P} (h : U ≤ V) (x : Tot S.toModule U) (y : Tot T.toModule U) :
    totRes _ h (mulTot S T U x y) = mulTot S T V (totRes _ h x) (totRes _ h y) := by
  induction x using DirectSum.induction_on with
  | zero =>
    exact ((congrArg (totRes _ h) (LinearMap.congr_fun (map_zero (mulTot S T U)) y)).trans
      (map_zero (totRes _ h))).trans ((LinearMap.congr_fun ((congrArg (mulTot S T V)
        (map_zero (totRes S.toModule h))).trans (map_zero _)) _)).symm
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | of i x =>
    induction y using DirectSum.induction_on with
    | zero =>
      exact ((congrArg (totRes _ h) (map_zero _)).trans (map_zero (totRes _ h))).trans
        ((congrArg _ (map_zero (totRes T.toModule h))).trans (map_zero _)).symm
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | of j y =>
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨v', hv', hv⟩ := totRes_totOf_mk h v
      obtain ⟨w', hw', hw⟩ := totRes_totOf_mk h w
      obtain ⟨u, hu, hu'⟩ := totRes_totOf_mk h (mulSection S T U i j v w)
      show totRes _ h (mulTot S T U (totOf _ U i _) (totOf _ U j _)) =
        mulTot S T V (totRes _ h (totOf _ U i _)) (totRes _ h (totOf _ U j _))
      rw [hv, hw, mulTot_totOf, mulTot_totOf, hu']
      refine totOf_mk_eq rfl _ _ ?_
      rw [hu]
      show X.res h ∘ (fun p : ι × κ => v.1 p.1 * w.1 p.2) = fun p : ι × κ => v'.1 p.1 * w'.1 p.2
      funext p
      simp only [hv', hw', Function.comp_apply, map_mul]

/-- **The pairing of two subquotients into their tensor product.** -/
def tensorPairing : SectionPairing S.toModule T.toModule (S.tensorSpan T).toModule where
  bilin U := LinearMap.mk₂ (X.ring U) (fun x y => mulTot S T U x y)
    (fun x x' y => by rw [map_add, LinearMap.add_apply])
    (fun f x y => mulTot_smul_left S T U f x y) (fun x y y' => map_add _ _ _)
    fun f x y => mulTot_smul_right S T U f x y
  res h x y := totRes_mulTot S T h x y
  weight U i j x y := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨_, mulTot_totOf S T U i j v w⟩

variable [Fintype ι] [Fintype κ]

namespace IsCyclicBy

open _root_.AlgebraicGeometry.GradedRingDiagram.Subquotient.IsCyclicBy

variable {S T} {U : P} {g φ : ι → X.ring U} {η : ℤ} {I : Ideal (X.ring U)}
  {g' φ' : κ → X.ring U} {η' : ℤ} {J : Ideal (X.ring U)}
  (h : S.IsCyclicBy U g φ η I) (h' : T.IsCyclicBy U g' φ' η' J)

/-- The generator as a section. -/
@[reducible] def genSection : S.weightPart (⟨U, η⟩ : X.Site) :=
  ⟨g, h.mem_num, h.isHomogeneous⟩

theorem totEquiv_symm_one :
    h.totEquiv.symm 1 = totOf S.toModule U η (Submodule.Quotient.mk h.genSection) := by
  refine h.totEquiv.injective ((h.totEquiv.apply_symm_apply 1).trans ?_)
  rw [h.totEquiv_totOf, h.dot_eq_one, map_one]

theorem totEquiv_symm_mk (r : X.ring U) :
    h.totEquiv.symm (Ideal.Quotient.mk I r) = r • h.totEquiv.symm 1 := by
  rw [← map_smul]
  exact congrArg _ ((Algebra.smul_def r (1 : X.ring U ⧸ I)).trans (mul_one _)).symm

include h h' in
/-- The pairing of two cyclic subquotients makes theirs the tensor product. -/
theorem bijective_lift_tensorPairing :
    Function.Bijective (TensorProduct.lift ((tensorPairing S T).bilin U)) := by
  let x := h.totEquiv.symm 1
  let y := h'.totEquiv.symm 1
  let β := TensorProduct.lift ((tensorPairing S T).bilin U)
  have hxy : (h.tensor h').totEquiv (β (x ⊗ₜ y)) = 1 := by
    show (h.tensor h').totEquiv (mulTot S T U x y) = 1
    rw [show x = _ from h.totEquiv_symm_one, show y = _ from h'.totEquiv_symm_one, mulTot_totOf,
      totEquiv_totOf]
    exact (congrArg _ (h.tensor h').dot_eq_one).trans (map_one _)
  have hgen : ∀ z, ∃ r : X.ring U, z = r • (x ⊗ₜ[X.ring U] y) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, (zero_smul _ _).symm⟩
    | add z z' hz hz' =>
      obtain ⟨r, rfl⟩ := hz
      obtain ⟨r', rfl⟩ := hz'
      exact ⟨r + r', (add_smul _ _ _).symm⟩
    | tmul a b =>
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (h.totEquiv a)
      obtain ⟨r', hr'⟩ := Ideal.Quotient.mk_surjective (h'.totEquiv b)
      refine ⟨r * r', ?_⟩
      rw [← TensorProduct.smul_tmul_smul]
      congr 1
      · exact (h.totEquiv.symm_apply_apply a).symm.trans
          ((congrArg _ hr.symm).trans (h.totEquiv_symm_mk r))
      · exact (h'.totEquiv.symm_apply_apply b).symm.trans
          ((congrArg _ hr'.symm).trans (h'.totEquiv_symm_mk r'))
  have hβ : ∀ r : X.ring U,
      (h.tensor h').totEquiv (β (r • (x ⊗ₜ y))) = Ideal.Quotient.mk (I ⊔ J) r := fun r => by
    rw [map_smul, map_smul, hxy]
    exact (Algebra.smul_def r 1).trans (mul_one _)
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun w => ?_⟩
  · obtain ⟨r, rfl⟩ := hgen z
    have hr : Ideal.Quotient.mk (I ⊔ J) r = 0 :=
      (hβ r).symm.trans ((congrArg _ hz).trans (map_zero _))
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (Ideal.Quotient.eq_zero_iff_mem.1 hr)
    have hx : a • x = 0 := by
      rw [← h.totEquiv_symm_mk, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
    have hy : b • y = 0 := by
      rw [← h'.totEquiv_symm_mk, Ideal.Quotient.eq_zero_iff_mem.2 hb, map_zero]
    rw [add_smul, TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, hx, hy,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((h.tensor h').totEquiv w)
    exact ⟨r • (x ⊗ₜ y), (h.tensor h').totEquiv.injective ((hβ r).trans hr)⟩

end IsCyclicBy

/-- **The derived tensor product of cyclic subquotients with Tor-independent ideals** is their
tensor product. -/
theorem nonempty_derivedTensor_iso
    (h : ∀ U : P, ∃ (g φ : ι → X.ring U) (η : ℤ) (I : Ideal (X.ring U)),
      S.IsCyclicBy U g φ η I ∧
      ∃ (g' φ' : κ → X.ring U) (η' : ℤ) (J : Ideal (X.ring U)), T.IsCyclicBy U g' φ' η' J ∧
        ∃ (F : CochainComplex (ModuleCat.{0} (X.ring U)) ℤ) (_ : F.IsStrictlyLE 0)
          (_ : ∀ p, Module.Flat (X.ring U) (F.X p))
          (π : F ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
            (ModuleCat.of (X.ring U) (X.ring U ⧸ I))), QuasiIso π ∧ ∀ n : ℤ, n ≠ 0 →
          (((tensorRight (ModuleCat.of (X.ring U) (X.ring U ⧸ J))).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj F).ExactAt n) :
    Nonempty (((derivedTensor X).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj S.toModule)).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj T.toModule) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj (S.tensorSpan T).toModule) := by
  refine nonempty_derivedTensor_iso_of_sectionPairing (tensorPairing S T) (fun U => ?_) fun U => ?_
  · obtain ⟨g, φ, η, I, hS, g', φ', η', J, hT, -⟩ := h U
    exact hS.bijective_lift_tensorPairing hT
  · obtain ⟨g, φ, η, I, hS, g', φ', η', J, hT, F, h₁, h₂, π, h₃, h₄⟩ := h U
    let a : (totFunctor U).obj S.toModule ≅ ModuleCat.of (X.ring U) (X.ring U ⧸ I) :=
      hS.totEquiv.toModuleIso
    let b : (totFunctor U).obj T.toModule ≅ ModuleCat.of (X.ring U) (X.ring U ⧸ J) :=
      hT.totEquiv.toModuleIso
    refine ⟨F, h₁, h₂, π ≫ (HomologicalComplex.single _ _ 0).map a.inv, inferInstance,
      fun n hn => ?_⟩
    exact (h₄ n hn).of_iso
      (((NatIso.mapHomologicalComplex ((tensoringRight _).mapIso b.symm) _).app F))

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Subquotient

end
