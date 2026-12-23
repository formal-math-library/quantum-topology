import Canon.Other.Proofs.DiagramAlgebra.KLR.GrothendieckGroup
import Canon.Other.Proofs.Lemmas.Category.GradedProjective

/-!
# The bar involution and restriction on the Grothendieck group of KLR algebras

The bar involution is antilinear of square one, and the restriction of a projective module is
unique up to isomorphism.
-/

noncomputable section

namespace Canon.KLR

open Matrix TensorProduct CategoryTheory

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] {P : KLRParameters D k}
  {ν ν' : I →₀ ℕ}

lemma reflection_reflection (r : KLRAlgebra P ν) :
    (reflection P ν (reflection P ν r).unop).unop = r := by
  induction r using KLR.induction with
  | algebraMap c => simp [AlgHom.commutes, MulOpposite.algebraMap_apply]
  | e s => simp
  | x a => simp
  | tau a => simp
  | add a b ha hb => simp [ha, hb]
  | mul a b ha hb => simp [ha, hb]

/-- A projective module is its double dual. -/
def dualDualIso (M : Proj P ν) :
    GradedProjective.dualObj (reflection P ν) (reflection_mem_degreePiece P)
        (GradedProjective.dualObj (reflection P ν) (reflection_mem_degreePiece P) M) ≅ M :=
  GradedProjective.isoOfEquiv
    (X := GradedProjective.dualObj (reflection P ν) (reflection_mem_degreePiece P)
      (GradedProjective.dualObj (reflection P ν) (reflection_mem_degreePiece P) M))
    (Y := M) (Equiv.refl M.index) (fun i => (neg_neg (M.deg i)).symm)
    (Matrix.ext fun _ _ => (reflection_reflection _).symm)

/-- The bar involution has square one. -/
theorem bar_bar (u : K0 P) : bar P (bar P u) = u := by
  classical
  refine DFinsupp.ext fun μ => ?_
  simp only [bar, DirectSum.map_apply]
  have h : (GradedProjective.K0.dual (reflection P μ) (reflection_mem_degreePiece P)).comp
      (GradedProjective.K0.dual (reflection P μ) (reflection_mem_degreePiece P)) =
        AddMonoidHom.id _ := SplitK0.hom_ext fun M => by
    show GradedProjective.K0.dual _ _ (GradedProjective.K0.dual _ _ (GradedProjective.K0.of M)) =
      GradedProjective.K0.of M
    rw [GradedProjective.K0.dual_of, GradedProjective.K0.dual_of]
    exact GradedProjective.K0.of_eq_of_iso (dualDualIso M)
  exact DFunLike.congr_fun h (u μ)

/-- The bar involution sends `q` to `q⁻¹`. -/
theorem bar_smul (c : LaurentPolynomial ℤ) (u : K0 P) :
    bar P (c • u) = LaurentPolynomial.invert c • bar P u := by
  classical
  refine DFinsupp.ext fun μ => ?_
  simp only [bar, DirectSum.map_apply, DirectSum.smul_apply]
  exact GradedProjective.K0.dual_smul _ _ c _

lemma concatUnit_mul_juxtapose (c : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') :
    concatUnit P ν ν' * juxtapose P ν ν' c = juxtapose P ν ν' c := by
  rw [← juxtapose_one, ← map_mul, ← Algebra.TensorProduct.one_def, one_mul]

lemma juxtapose_mul_concatUnit (c : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') :
    juxtapose P ν ν' c * concatUnit P ν ν' = juxtapose P ν ν' c := by
  rw [← juxtapose_one, ← map_mul, ← Algebra.TensorProduct.one_def, mul_one]

lemma juxtapose_smul_mem_restrictionModule {M : Proj P (ν + ν')}
    (c : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') (v : restrictionModule M) :
    juxtapose P ν ν' c • v.1 ∈ restrictionModule M :=
  ⟨M.rowModule.smul_mem _ v.2.1, funext fun i => by
    show concatUnit P ν ν' * (juxtapose P ν ν' c * v.1 i) = juxtapose P ν ν' c * v.1 i
    rw [← mul_assoc, concatUnit_mul_juxtapose]⟩

/-- The restriction of a projective module is unique up to isomorphism. -/
theorem IsRestriction.nonempty_iso {M : Proj P (ν + ν')}
    {N N' : GradedProjective (tensorDegreePiece P ν ν')} (h : IsRestriction M N)
    (h' : IsRestriction M N') : Nonempty (N ≅ N') := by
  obtain ⟨f, hdeg, hf⟩ := h
  obtain ⟨f', hdeg', hf'⟩ := h'
  let res (u : N.rowModule) : restrictionModule M := f.symm ⟨u.1, u.2⟩
  have hres (u : N.rowModule) : (f (res u)).1 = u.1 :=
    congrArg Subtype.val (f.apply_symm_apply _)
  let g : N.rowModule →ₗ[KLRAlgebra P ν ⊗[k] KLRAlgebra P ν'] N'.rowModule :=
    { toFun := fun u => ⟨(f' (res u)).1, (f' (res u)).2⟩
      map_add' := fun a b => Subtype.ext <| by
        have h : res (a + b) = res a + res b :=
          f.injective (Subtype.ext (by rw [hres, map_add]; simp [hres]))
        show (f' (res (a + b))).1 = _
        rw [h, map_add]
        rfl
      map_smul' := fun c u => Subtype.ext <| by
        let w : restrictionModule M := ⟨_, juxtapose_smul_mem_restrictionModule c (res u)⟩
        have hw : res (c • u) = w :=
          f.injective (Subtype.ext (by rw [hres, hf c _ w rfl, hres]; rfl))
        show (f' (res (c • u))).1 = _
        rw [hw]
        exact hf' c _ w rfl }
  have hbij : Function.Bijective g := by
    refine ⟨fun a b hab => Subtype.ext ?_, fun y => ?_⟩
    · rw [← hres a, ← hres b, f'.injective (Subtype.ext (congrArg Subtype.val hab))]
    · let y' : N'.rowModule.restrictScalars k := ⟨y.1, y.2⟩
      refine ⟨⟨(f (f'.symm y')).1, (f (f'.symm y')).2⟩, Subtype.ext ?_⟩
      show (f' (f.symm (f (f'.symm y')))).1 = y.1
      rw [f.symm_apply_apply, f'.apply_symm_apply]
  refine GradedProjective.nonempty_iso_of_rowEquiv (LinearEquiv.ofBijective g hbij) fun v n => ?_
  show v.1 ∈ N.rowPiece n ↔ (f' (res v)).1 ∈ N'.rowPiece n
  rw [← hdeg' (res v) n, hdeg (res v) n, hres]

open scoped Classical in
/-- An element of `K₀(R) ⊗ K₀(R)` is determined by its components when the outer tensor products
are injective. -/
theorem eq_of_tensorComponent_eq
    (hinj : ∀ ν ν' : I →₀ ℕ, Function.Injective
      (GradedProjective.K0.tensorHom (degreePiece P ν) (degreePiece P ν')))
    {t t' : K0 P ⊗[LaurentPolynomial ℤ] K0 P}
    (h : ∀ ν ν', tensorComponent P ν ν' t = tensorComponent P ν ν' t') : t = t' := by
  let e := TensorProduct.directSum (LaurentPolynomial ℤ) (LaurentPolynomial ℤ)
    (fun ν => GradedProjective.K0 (degreePiece P ν)) (fun ν => GradedProjective.K0 (degreePiece P ν))
  have he : ∀ (u : K0 P ⊗[LaurentPolynomial ℤ] K0 P) (ν ν' : I →₀ ℕ),
      tensorComponent P ν ν' u =
        GradedProjective.K0.tensorHom (degreePiece P ν) (degreePiece P ν') (e u (ν, ν')) := by
    intro u ν ν'
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, DirectSum.add_apply, ha, hb]
    | tmul a b =>
      induction a using DirectSum.induction_on with
      | zero => simp
      | add a a' ha ha' => simp only [TensorProduct.add_tmul, map_add, DirectSum.add_apply, ha, ha']
      | of μ a =>
        induction b using DirectSum.induction_on with
        | zero => simp
        | add b b' hb hb' =>
          simp only [TensorProduct.tmul_add, map_add, DirectSum.add_apply, hb, hb']
        | of μ' b =>
          rw [← DirectSum.lof_eq_of (LaurentPolynomial ℤ),
              ← DirectSum.lof_eq_of (LaurentPolynomial ℤ)]
          simp only [e, TensorProduct.directSum_lof_tmul_lof, tensorComponent, LinearMap.comp_apply,
            TensorProduct.map_tmul,
            DirectSum.apply_eq_component (LaurentPolynomial ℤ)]
          rcases eq_or_ne μ ν with rfl | hμ
          · rcases eq_or_ne μ' ν' with rfl | hμ'
            · simp [DirectSum.component.lof_self]
            · simp [DirectSum.component.of, hμ', Ne.symm hμ', Prod.ext_iff]
          · simp [DirectSum.component.of, hμ, Ne.symm hμ, Prod.ext_iff]
  refine e.injective (DFinsupp.ext fun p => hinj p.1 p.2 ?_)
  rw [← he, ← he, h]

end Canon.KLR
