import Canon.RepresentationTheory.Smooth.UnramifiedTorus
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

universe u

open CategoryTheory AlgebraicGeometry.AffineGroupScheme

noncomputable section

namespace NT.Witnesses.RepresentationTheory.Smooth.UnramifiedTorus

section SL2

variable (k : Type u) [CommRing k]

/-- `SL₂` as a group functor: `R ↦ SL₂(R)`. -/
def specialLinearTwo : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Matrix.SpecialLinearGroup (Fin 2) R)
  map φ := GrpCat.ofHom (Matrix.SpecialLinearGroup.map (φ.hom : _ →+* _))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The generic matrix `(x_{ij})` over `k[x_{ij}]`. -/
def genericMatrix : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2) k) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

/-- The ideal `(det (x_{ij}) - 1)`. -/
def sl2Ideal : Ideal (MvPolynomial (Fin 2 × Fin 2) k) :=
  Ideal.span {(genericMatrix k).det - 1}

/-- The coordinate ring `k[x_{ij}] / (det - 1)` of `SL₂`. -/
abbrev sl2Ring : Type u := MvPolynomial (Fin 2 × Fin 2) k ⧸ sl2Ideal k

variable {k}

/-- Evaluation of `k[x_{ij}]` at a matrix. -/
def evalAt {R : Type u} [CommRing R] [Algebra k R] (M : Matrix (Fin 2) (Fin 2) R) :
    MvPolynomial (Fin 2 × Fin 2) k →ₐ[k] R :=
  MvPolynomial.aeval fun ij => M ij.1 ij.2

theorem evalAt_det {R : Type u} [CommRing R] [Algebra k R] (M : Matrix (Fin 2) (Fin 2) R) :
    evalAt M (genericMatrix k).det = M.det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp [evalAt, genericMatrix]

theorem mk_det : Ideal.Quotient.mk (sl2Ideal k) (genericMatrix k).det = 1 := by
  rw [← map_one (Ideal.Quotient.mk (sl2Ideal k)), Ideal.Quotient.eq]
  exact Ideal.subset_span rfl

/-- The evaluation `k[x_{ij}] / (det - 1) → R` at a point of `SL₂(R)`. -/
def evalSL {R : Type u} [CommRing R] [Algebra k R] (M : Matrix.SpecialLinearGroup (Fin 2) R) :
    sl2Ring k →ₐ[k] R :=
  Ideal.Quotient.liftₐ (sl2Ideal k) (evalAt (M : Matrix (Fin 2) (Fin 2) R)) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, map_sub, map_one, evalAt_det, M.2, sub_self, mul_zero]

/-- The point of `SL₂(R)` of a homomorphism `k[x_{ij}] / (det - 1) → R`. -/
def pointOf {R : Type u} [CommRing R] [Algebra k R] (f : sl2Ring k →ₐ[k] R) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨Matrix.of fun i j => f (Ideal.Quotient.mk _ (MvPolynomial.X (i, j))), by
    have h := congrArg f (mk_det (k := k))
    rw [map_one, ← Ideal.Quotient.mkₐ_eq_mk k, ← AlgHom.comp_apply, AlgHom.map_det] at h
    rw [← h]
    congr 1⟩

variable (k)

/-- `SL₂ = Spec k[x_{ij}] / (det - 1)`. -/
def sl2Corep : (specialLinearTwo k ⋙ forget GrpCat).CorepresentableBy
    (CommAlgCat.of k (sl2Ring k)) where
  homEquiv {R} :=
    { toFun := fun f => (pointOf f.hom : Matrix.SpecialLinearGroup (Fin 2) R)
      invFun := fun M => CommAlgCat.ofHom (evalSL (show Matrix.SpecialLinearGroup (Fin 2) R
        from M))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        apply Ideal.Quotient.algHom_ext
        apply MvPolynomial.algHom_ext
        intro ij
        simp only [evalSL, evalAt, pointOf, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        erw [Ideal.Quotient.lift_mk]
        simp
      right_inv := fun (M : Matrix.SpecialLinearGroup (Fin 2) R) => by
        apply Subtype.ext
        ext i j
        change evalAt (M : Matrix (Fin 2) (Fin 2) R) (MvPolynomial.X (i, j)) = M i j
        simp [evalAt] }
  homEquiv_comp _ _ := rfl

instance : (specialLinearTwo k ⋙ forget GrpCat).IsCorepresentable :=
  (sl2Corep k).isCorepresentable

end SL2

section Involution

variable (k : Type u) [CommRing k]

/-- `w₀ = !![0, 1; -1, 0] ∈ SL₂(R)`. -/
def wZero (R : Type u) [CommRing R] : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

theorem coe_wZero (R : Type u) [CommRing R] :
    (wZero R : Matrix (Fin 2) (Fin 2) R) = !![0, 1; -1, 0] := rfl

theorem map_wZero {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    Matrix.SpecialLinearGroup.map φ (wZero R) = wZero S := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.map_apply_coe, coe_wZero]

theorem wZero_conj_conj {R : Type u} [CommRing R] (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    wZero R * (wZero R * g * (wZero R)⁻¹) * (wZero R)⁻¹ = g := by
  apply Subtype.ext
  rw [Matrix.eta_fin_two (g : Matrix (Fin 2) (Fin 2) R)]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_wZero]
  rw [Matrix.eta_fin_two (g : Matrix (Fin 2) (Fin 2) R)]
  simp [Matrix.adjugate_fin_two]

/-- `Ad(w₀)` as an automorphism of the group functor `SL₂`. -/
def sl2Conj : specialLinearTwo k ≅ specialLinearTwo k :=
  NatIso.ofComponents (fun R => MulEquiv.toGrpIso (MulAut.conj (wZero R))) @fun R S φ => by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro (g : Matrix.SpecialLinearGroup (Fin 2) R)
    change wZero S * Matrix.SpecialLinearGroup.map (φ.hom : (R : Type u) →+* S) g * (wZero S)⁻¹ =
      Matrix.SpecialLinearGroup.map (φ.hom : (R : Type u) →+* S) (wZero R * g * (wZero R)⁻¹)
    rw [map_mul, map_mul, map_inv, map_wZero]

theorem sl2Conj_hom_hom : (sl2Conj k).hom ≫ (sl2Conj k).hom = 𝟙 _ := by
  ext R g
  exact wZero_conj_conj g

/-- `t ↦ t⁻¹` as an automorphism of the group functor `𝔾_m`. -/
def gmInv : multiplicativeGroup k ≅ multiplicativeGroup k :=
  NatIso.ofComponents (fun R => MulEquiv.toGrpIso (X := (multiplicativeGroup k).obj R)
      (Y := (multiplicativeGroup k).obj R) (MulEquiv.inv (R : Type u)ˣ)) @fun X Y φ => by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro (t : (X : Type u)ˣ)
    exact (map_inv (Units.map ((φ.hom : (X : Type u) →ₐ[k] Y) : (X : Type u) →* Y)) t).symm

theorem gmInv_hom_hom : (gmInv k).hom ≫ (gmInv k).hom = 𝟙 _ := by
  ext R t
  exact inv_inv t

end Involution

section Family

variable (k : Type u) [CommRing k]

/-- The `f`-group of a facet: `𝔾_m` for an alcove (`true`), `SL₂` for a vertex (`false`). -/
def facetGroup : Bool → CommAlgCat.{u} k ⥤ GrpCat.{u}
  | true => multiplicativeGroup k
  | false => specialLinearTwo k

instance (b : Bool) : (facetGroup k b ⋙ forget GrpCat).IsCorepresentable := by
  cases b
  · exact inferInstanceAs (specialLinearTwo k ⋙ forget GrpCat).IsCorepresentable
  · exact inferInstanceAs (multiplicativeGroup k ⋙ forget GrpCat).IsCorepresentable

/-- The involution of `G_F` induced by `w₀`. -/
def facetInvolution : (b : Bool) → facetGroup k b ≅ facetGroup k b
  | true => gmInv k
  | false => sl2Conj k

theorem facetInvolution_hom_hom (b : Bool) :
    (facetInvolution k b).hom ≫ (facetInvolution k b).hom = 𝟙 _ := by
  cases b
  · exact sl2Conj_hom_hom k
  · exact gmInv_hom_hom k

theorem facetInvolution_symm (b : Bool) : (facetInvolution k b).symm = facetInvolution k b :=
  Iso.ext (Iso.inv_ext (facetInvolution_hom_hom k b))

/-- The identification `G_{F₂} ≅ G_{F₁}` for facets of the same kind, twisted by the
involution when `r` (the orientation of `w`) is `true`. -/
def identAux (b₁ b₂ : Bool) (e : b₂ = b₁) (r : Bool) : facetGroup k b₂ ≅ facetGroup k b₁ :=
  eqToIso (congrArg (facetGroup k) e) ≪≫ if r then facetInvolution k b₁ else Iso.refl _

theorem identAux_refl (b : Bool) (e : b = b) : identAux k b b e false = Iso.refl _ := by
  simp [identAux]

theorem identAux_symm (b₁ b₂ : Bool) (e : b₂ = b₁) (e' : b₁ = b₂) (r : Bool) :
    identAux k b₂ b₁ e' r = (identAux k b₁ b₂ e r).symm := by
  subst e
  cases r <;> simp [identAux, facetInvolution_symm]

theorem identAux_trans (b₁ b₂ b₃ : Bool) (e : b₂ = b₁) (e' : b₃ = b₂) (e'' : b₃ = b₁)
    (r r' : Bool) :
    identAux k b₁ b₃ e'' (xor r r') = identAux k b₂ b₃ e' r' ≪≫ identAux k b₁ b₂ e r := by
  subst e e'
  apply Iso.ext
  cases r <;> cases r' <;> simp [identAux, facetInvolution_hom_hom]

end Family

/-- The roots `±2·id` of `SL₂`. -/
def a1Root : Bool ↪ Module.Dual ℝ ℝ :=
  ⟨fun b => if b then (2 : ℝ) • LinearMap.id else -((2 : ℝ) • LinearMap.id), by
    intro a b h
    cases a <;> cases b <;> first | rfl | (have := LinearMap.congr_fun h 1; norm_num at this)⟩

/-- The coroots `±1` of `SL₂`. -/
def a1Coroot : Bool ↪ ℝ :=
  ⟨fun b => if b then 1 else -1, by
    intro a b h
    cases a <;> cases b <;> first | rfl | norm_num at h⟩

@[simp] theorem a1Root_apply (b : Bool) :
    a1Root b = if b then (2 : ℝ) • LinearMap.id else -((2 : ℝ) • LinearMap.id) := rfl

@[simp] theorem a1Coroot_apply (b : Bool) : a1Coroot b = if b then 1 else -1 := rfl

/-- The root pairing of `SL₂` on the apartment `N = ℝ`: roots `±2·id`, coroots `±1`. -/
def a1 : RootPairing Bool ℝ (Module.Dual ℝ ℝ) ℝ where
  toLinearMap := LinearMap.id
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.id
  root := a1Root
  coroot := a1Coroot
  root_coroot_two i := by cases i <;> norm_num
  reflectionPerm _ := Equiv.swap true false
  reflectionPerm_root i j := by cases i <;> cases j <;> ext <;> norm_num
  reflectionPerm_coroot i j := by cases i <;> cases j <;> norm_num

/-- The coroot lattice `Λ = ℤ ⊆ ℝ` of `SL₂`. -/
def a1CorootLattice : AddSubgroup ℝ := AddSubgroup.zmultiples 1

/-- `F` spans the apartment: `true` for an alcove, `false` for a vertex. -/
def spansApartment (F : Set ℝ) : Bool := by
  classical exact decide (affineSpan ℝ F = ⊤)

theorem spansApartment_image (w : ℝ ≃ᵃ[ℝ] ℝ) (F : Set ℝ) :
    spansApartment (w '' F) = spansApartment F := by
  simp only [spansApartment, decide_eq_decide]
  exact (AffineEquiv.span_eq_top_iff w).symm

theorem spansApartment_eq {F₁ F₂ : Set ℝ} {w : ℝ ≃ᵃ[ℝ] ℝ}
    (h : affineSpan ℝ F₁ = affineSpan ℝ (w '' F₂)) : spansApartment F₂ = spansApartment F₁ := by
  rw [← spansApartment_image w F₂]
  simp only [spansApartment, decide_eq_decide, h]

/-- `w` reverses the orientation of `ℝ`: `det w < 0`. -/
def orient (w : ℝ ≃ᵃ[ℝ] ℝ) : Bool :=
  decide (((LinearEquiv.det (AffineEquiv.linearHom w) : ℝˣ) : ℝ) < 0)

theorem orient_one : orient 1 = false := by
  simp only [orient, map_one, Units.val_one]
  simp

theorem orient_inv (w : ℝ ≃ᵃ[ℝ] ℝ) : orient w⁻¹ = orient w := by
  simp only [orient, map_inv, Units.val_inv_eq_inv_val, inv_lt_zero]

theorem orient_mul (w w' : ℝ ≃ᵃ[ℝ] ℝ) : orient (w * w') = xor (orient w) (orient w') := by
  simp only [orient, map_mul, Units.val_mul]
  set a := ((LinearEquiv.det (AffineEquiv.linearHom w) : ℝˣ) : ℝ)
  set b := ((LinearEquiv.det (AffineEquiv.linearHom w') : ℝˣ) : ℝ)
  have ha : a ≠ 0 := Units.ne_zero _
  have hb : b ≠ 0 := Units.ne_zero _
  rcases ha.lt_or_gt with h | h <;> rcases hb.lt_or_gt with h' | h'
  · simp [h, h', not_lt.2 (mul_pos_of_neg_of_neg h h').le]
  · simp [h, not_lt.2 h'.le, mul_neg_of_neg_of_pos h h']
  · simp [not_lt.2 h.le, h', mul_neg_of_pos_of_neg h h']
  · simp [not_lt.2 h.le, not_lt.2 h'.le, not_lt.2 (mul_pos h h').le]

variable (k : Type u) [Field k]

/-- DeBacker's family of `f`-groups for `SL₂`: `G_F = 𝔾_m` at an alcove, `SL₂` at a vertex. -/
abbrev sl2FacetFamily (F : Set ℝ) : CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  facetGroup k (spansApartment F)

/-- DeBacker's identifications `ι_n : G_{F₂} ≅ G_{F₁}` for `G = SL₂` over a `p`-adic field with
residue field `f = k`: `Λ = ℤ` the coroot lattice, `Nrm = W̃ = {x ↦ ±x + m}` acting through
`ν = id` (the image of `N_G(A)`), `G_F = SL₂` at a vertex and `𝔾_m` at an alcove. `ι_w` is the
identity when `w` keeps orientation (`w` a translation, the image of `diag(ϖ^m, ϖ^{-m})`) and the
involution induced by `w₀ = !![0, 1; -1, 0]` when it reverses it: `Ad(w₀)` on `SL₂`,
`t ↦ t⁻¹` on `𝔾_m`. The laws hold because orientation is multiplicative and both are involutions.
See more: clay-harmonic-analysis-trace-formula, §6.5, unnumbered (`G = SL₂`, Ex. 6.5.2). -/
def sl2FacetGroupIdentification :
    a1.FacetGroupIdentification (sl2FacetFamily k) a1CorootLattice
      (a1.apartmentWeylGroup a1CorootLattice) where
  toWeyl := MonoidHom.id _
  toIso w F₁ F₂ _ _ h :=
    identAux k (spansApartment F₁) (spansApartment F₂) (spansApartment_eq h) (orient w)
  toIso_one F _ _ := by
    simp only [OneMemClass.coe_one, orient_one]
    exact identAux_refl k _ _
  toIso_inv w F₁ F₂ _ _ _ _ := by
    simp only [InvMemClass.coe_inv, orient_inv]
    exact identAux_symm k _ _ _ _ _
  toIso_mul w w' F₁ F₂ F₃ _ _ _ _ _ _ := by
    simp only [MulMemClass.coe_mul, orient_mul]
    exact identAux_trans k _ _ _ _ _ _ _ _

/-- DeBacker's identifications `ι_n : G_{F₂} ≅ G_{F₁}` for `SL₂(ℚ₃)`, residue field `f = 𝔽₃`:
`G_F = SL₂` at a vertex and `𝔾_m` at an alcove, `ι_w` the identity or the `w₀`-involution by the
orientation of `w ∈ W̃ = {x ↦ ±x + m}` (`sl2FacetGroupIdentification` at `k = 𝔽₃`).
See more: clay-harmonic-analysis-trace-formula, §6.5, unnumbered (`G = SL₂`, Ex. 6.5.2). -/
def sl2FacetGroupIdentificationF3 :
    a1.FacetGroupIdentification (sl2FacetFamily (ZMod 3)) a1CorootLattice
      (a1.apartmentWeylGroup a1CorootLattice) :=
  sl2FacetGroupIdentification (ZMod 3)

theorem det_linearHom (w : ℝ ≃ᵃ[ℝ] ℝ) :
    ((LinearEquiv.det (AffineEquiv.linearHom w) : ℝˣ) : ℝ) = w 1 - w 0 := by
  rw [LinearEquiv.coe_det, LinearMap.det_ring]
  simpa using w.toAffineMap.linearMap_vsub 1 0

/-- The reflection `s = s_{α,0} : x ↦ -x` of the apartment, in `W̃`. -/
def a1Reflection : a1.apartmentWeylGroup a1CorootLattice :=
  ⟨a1.flip.affineReflection true 0,
    Subgroup.mem_sup_left (Subgroup.subset_closure ⟨(true, 0), rfl⟩)⟩

theorem a1Reflection_apply (x : ℝ) : (a1Reflection : ℝ ≃ᵃ[ℝ] ℝ) x = -x := by
  simp [a1Reflection, RootPairing.reflection_apply, a1]
  ring

theorem orient_a1Reflection : orient (a1Reflection : ℝ ≃ᵃ[ℝ] ℝ) = true := by
  rw [orient, det_linearHom, a1Reflection_apply, a1Reflection_apply]
  norm_num

/-- The vertex `{0}` is a facet of the apartment of `SL₂`. -/
theorem a1_isFacet_zero : BruhatTits.IsFacet (Set.range a1.root') ({0} : Set ℝ) := by
  refine ⟨0, Set.ext fun y => ⟨?_, fun hy => ?_⟩⟩
  · rintro rfl ψ _
    rfl
  · have h := hy ((a1.root' true).toAffineMap + AffineMap.const ℝ ℝ ((0 : ℤ) : ℝ))
      ⟨_, ⟨true, rfl⟩, 0, rfl⟩
    simp [RootPairing.root', a1] at h
    exact h

theorem spansApartment_zero : spansApartment ({0} : Set ℝ) = false := by
  simp only [spansApartment, decide_eq_false_iff_not]
  intro h
  have h1 : (1 : ℝ) ∈ affineSpan ℝ ({0} : Set ℝ) := h ▸ AffineSubspace.mem_top ℝ ℝ 1
  exact one_ne_zero ((AffineSubspace.mem_affineSpan_singleton ℝ ℝ).mp h1)

theorem spansApartment_alcove : spansApartment (Set.Ioo (0 : ℝ) (1 / 2)) = true := by
  simp only [spansApartment, decide_eq_true_eq]
  exact isOpen_Ioo.affineSpan_eq_top (Set.nonempty_Ioo.mpr (by norm_num))

/-- `G_F` is `SL₂` at the vertex `{0}` and `𝔾_m` at the alcove `(0, 1/2)`. -/
theorem sl2FacetFamily_vertex_alcove (k : Type u) [Field k] :
    sl2FacetFamily k {0} = specialLinearTwo k ∧
      sl2FacetFamily k (Set.Ioo 0 (1 / 2)) = multiplicativeGroup k := by
  simp only [sl2FacetFamily, spansApartment_zero, spansApartment_alcove]
  exact ⟨rfl, rfl⟩

/-- The upper unipotent `!![1, 1; 0, 1] ∈ SL₂(R)`. -/
def upperUnipotent (R : Type u) [CommRing R] : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem coe_upperUnipotent (R : Type u) [CommRing R] :
    (upperUnipotent R : Matrix (Fin 2) (Fin 2) R) = !![1, 1; 0, 1] := rfl

theorem identAux_false_true_ne (k : Type u) [Field k] (b : Bool) (e : b = b) (hb : b = false) :
    identAux k b b e true ≠ Iso.refl _ := by
  subst hb
  intro h
  have h' := congrArg (fun i : facetGroup k false ≅ facetGroup k false =>
    ((show Matrix.SpecialLinearGroup (Fin 2) k from
      (i.hom.app (CommAlgCat.of k k)) (upperUnipotent k)) : Matrix (Fin 2) (Fin 2) k) 0 1) h
  change ((wZero k * upperUnipotent k * (wZero k)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) k) :
    Matrix (Fin 2) (Fin 2) k) 0 1 = (upperUnipotent k : Matrix (Fin 2) (Fin 2) k) 0 1 at h'
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_wZero,
    coe_upperUnipotent] at h'
  simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at h'

/-- `ι_s` at the vertex `{0}` is `Ad(w₀)` on `SL₂`, not the identity: the identifications are
not trivial. -/
theorem sl2FacetGroupIdentification_reflection_ne (k : Type u) [Field k]
    (h : affineSpan ℝ ({0} : Set ℝ) =
      affineSpan ℝ ((a1Reflection : ℝ ≃ᵃ[ℝ] ℝ) '' ({0} : Set ℝ))) :
    (sl2FacetGroupIdentification k).toIso a1Reflection {0} {0} a1_isFacet_zero a1_isFacet_zero h ≠
      Iso.refl _ := by
  change identAux k (spansApartment {0}) (spansApartment {0}) (spansApartment_eq h)
    (orient (a1Reflection : ℝ ≃ᵃ[ℝ] ℝ)) ≠ _
  rw [orient_a1Reflection]
  exact identAux_false_true_ne k _ _ spansApartment_zero

end NT.Witnesses.RepresentationTheory.Smooth.UnramifiedTorus
