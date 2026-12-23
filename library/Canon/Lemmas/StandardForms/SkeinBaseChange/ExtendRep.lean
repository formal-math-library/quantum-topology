import Canon.QuantumGroup.LusztigRepTensor
import Canon.Lemmas.QuantumGroup.LusztigRep.Fraction
import Canon.Lemmas.QuantumGroup.RestrictedBaseChange
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Extension of scalars of representations of the restricted quantum group

A representation over `k` of the restricted quantum group at `q` extends to one over a
`k`-algebra `L` at the image of `q`; this commutes with the tensor product of representations.
-/

universe u

open TensorProduct QuantumGroup QuantumGroup.RestrictedUq

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}
  {k : Type*} [CommRing k] {q : kˣ} (L : Type*) [CommRing L] [Algebra k L]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The scalar extension of the operators of the integral form on a module over `k` is semilinear
along the specialisation at the image of `q`. -/
theorem baseChange_ofLusztigForm_algebraMap (ρ : RestrictedUq R k q →ₐ[k] Module.End k V)
    (a : laurentSubalgebra ℤ ℚ) :
    Module.End.baseChangeHom k L V (ρ (ofLusztigForm R k q (algebraMap _ _ a))) =
      algebraMap L (Module.End L (L ⊗[k] V))
        (specializationHom L (Units.map (algebraMap k L : k →* L) q) a) := by
  rw [Algebra.algebraMap_eq_smul_one, ofLusztigForm_smul, map_one, map_smul, map_one, map_smul,
    map_one, ← algebraMap_smul L, Algebra.algebraMap_eq_smul_one]
  exact congrArg (fun c : L => c • (1 : Module.End L (L ⊗[k] V)))
    ((Algebra.algebraMap_eq_smul_one _).symm.trans
      (RingHom.congr_fun (comp_specializationHom (algebraMap k L) q) a))

/-- The representation on `L ⊗ V` at the image of `q`: the image `1 ⊗ u` of an element of the
integral form acts by the scalar extension of its action on `V`. -/
def extendRep (ρ : RestrictedUq R k q →ₐ[k] Module.End k V) :
    RestrictedUq R L (Units.map (algebraMap k L : k →* L) q) →ₐ[L]
      Module.End L (L ⊗[k] V) :=
  letI := specializationAlgebra L (Units.map (algebraMap k L : k →* L) q)
  (Algebra.TensorProduct.lift (Algebra.ofId L (Module.End L (L ⊗[k] V)))
    ({ toRingHom := ((Module.End.baseChangeHom k L V).toRingHom.comp ρ.toRingHom).comp
        (ofLusztigForm R k q)
       commutes' := fun a => (baseChange_ofLusztigForm_algebraMap L ρ a).trans
        (IsScalarTower.algebraMap_apply (laurentSubalgebra ℤ ℚ) L (Module.End L (L ⊗[k] V)) a).symm } :
      Uq.lusztigForm ℤ ℚ R →ₐ[laurentSubalgebra ℤ ℚ] Module.End L (L ⊗[k] V))
    fun b _ => Algebra.commute_algebraMap_left b _ :
    L ⊗[laurentSubalgebra ℤ ℚ] Uq.lusztigForm ℤ ℚ R →ₐ[L] Module.End L (L ⊗[k] V))

/-- The image of an element of the integral form acts on `L ⊗ V` by scalar extension. -/
theorem extendRep_ofLusztigForm (ρ : RestrictedUq R k q →ₐ[k] Module.End k V)
    (u : Uq.lusztigForm ℤ ℚ R) :
    extendRep L ρ (ofLusztigForm R L _ u) = (ρ (ofLusztigForm R k q u)).baseChange L := by
  let _ := specializationAlgebra L (Units.map (algebraMap k L : k →* L) q)
  change Algebra.ofId L (Module.End L (L ⊗[k] V)) 1 *
    Module.End.baseChangeHom k L V (ρ (ofLusztigForm R k q u)) = _
  rw [map_one, one_mul]
  rfl

/-- Two representations over `L` that agree on the image of the integral form are intertwined
by a linear map as soon as it intertwines them there. -/
theorem isRepHom_of_ofLusztigForm {ζ : Lˣ} {X Y : Type*} [AddCommGroup X] [Module L X]
    [AddCommGroup Y] [Module L Y] {ρ : RestrictedUq R L ζ →ₐ[L] Module.End L X}
    {σ : RestrictedUq R L ζ →ₐ[L] Module.End L Y} {f : X →ₗ[L] Y}
    (h : ∀ u : Uq.lusztigForm ℤ ℚ R,
      f ∘ₗ ρ (ofLusztigForm R L ζ u) = σ (ofLusztigForm R L ζ u) ∘ₗ f)
    (a : RestrictedUq R L ζ) : f ∘ₗ ρ a = σ a ∘ₗ f := by
  let _ := specializationAlgebra L ζ
  induction a using TensorProduct.induction_on with
  | zero =>
    change f ∘ₗ ρ (0 : RestrictedUq R L ζ) = σ (0 : RestrictedUq R L ζ) ∘ₗ f
    rw [map_zero, map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | tmul b u =>
    have e : (b ⊗ₜ[laurentSubalgebra ℤ ℚ] u : RestrictedUq R L ζ) =
        b • ofLusztigForm R L ζ u := by
      change _ = b • ((1 : L) ⊗ₜ[laurentSubalgebra ℤ ℚ] u)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, LinearMap.comp_smul, LinearMap.smul_comp, h u]
  | add a b ha hb =>
    refine (congrArg (f ∘ₗ ·) (map_add ρ (show RestrictedUq R L ζ from a) b)).trans
      (Eq.trans ?_ (congrArg (· ∘ₗ f) (map_add σ (show RestrictedUq R L ζ from a) b)).symm)
    exact (LinearMap.comp_add ..).trans ((congrArg₂ (· + ·) ha hb).trans (LinearMap.add_comp ..).symm)

/-- The scalar extension of an intertwiner intertwines the extended representations. -/
theorem baseChange_comp_extendRep {ρ : RestrictedUq R k q →ₐ[k] Module.End k V}
    {σ : RestrictedUq R k q →ₐ[k] Module.End k W} {f : V →ₗ[k] W}
    (h : ∀ a, f ∘ₗ ρ a = σ a ∘ₗ f)
    (a : RestrictedUq R L (Units.map (algebraMap k L : k →* L) q)) :
    f.baseChange L ∘ₗ extendRep L ρ a = extendRep L σ a ∘ₗ f.baseChange L :=
  isRepHom_of_ofLusztigForm L (fun u => by
    rw [extendRep_ofLusztigForm, extendRep_ofLusztigForm, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp, h]) a

/-- Scalar extension commutes with tensor products of representations. -/
theorem distribBaseChange_comp_extendRep [Fintype I] (hC : C.IsFiniteType)
    (ρ : RestrictedUq R k q →ₐ[k] Module.End k V) (σ : RestrictedUq R k q →ₐ[k] Module.End k W)
    (a : RestrictedUq R L (Units.map (algebraMap k L : k →* L) q)) :
    (AlgebraTensorModule.distribBaseChange k L V W).toLinearMap ∘ₗ
        extendRep L (tensorRep hC ρ σ) a =
      tensorRep hC (extendRep L ρ) (extendRep L σ) a ∘ₗ
        (AlgebraTensorModule.distribBaseChange k L V W).toLinearMap := by
  refine isRepHom_of_ofLusztigForm (X := L ⊗[k] (V ⊗[k] W))
    (Y := (L ⊗[k] V) ⊗[L] (L ⊗[k] W)) L (fun x => ?_) a
  have := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  obtain ⟨t, ht⟩ := Uq.comul_mem_range_tensorVal R x
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset t
  let _ := specializationAlgebra L (Units.map (algebraMap k L : k →* L) q)
  have hx : Uq.comul (RatFunc ℚ) (genericParameter ℚ) R
      (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      ∑ i ∈ S, (i.1 : Uq (RatFunc ℚ) (genericParameter ℚ) R) ⊗ₜ[RatFunc ℚ]
        (i.2 : Uq (RatFunc ℚ) (genericParameter ℚ) R) := by
    rw [← ht, hS]
    exact map_sum ((Uq.lusztigForm ℤ ℚ R).tensorVal (K := RatFunc ℚ)).toAddMonoidHom _ S
  rw [extendRep_ofLusztigForm, tensorRep_ofLusztigForm hC ρ σ S Prod.fst Prod.snd x hx,
    tensorRep_ofLusztigForm hC (extendRep L ρ) (extendRep L σ) S Prod.fst Prod.snd x hx]
  simp only [extendRep_ofLusztigForm]
  ext v w
  simp only [AlgebraTensorModule.curry_apply, TensorProduct.curry_apply, LinearMap.coe_restrictScalars,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul, LinearMap.sum_apply,
    AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul, map_sum, tmul_sum]

/-- `E_i^(n)` acts on the extended module by scalar extension. -/
theorem extendRep_E (ρ : RestrictedUq R k q →ₐ[k] Module.End k V) (i : I) (n : ℕ) :
    extendRep L ρ (RestrictedUq.E R L _ i n) = (ρ (RestrictedUq.E R k q i n)).baseChange L :=
  extendRep_ofLusztigForm L ρ _

/-- `F_i^(n)` acts on the extended module by scalar extension. -/
theorem extendRep_F (ρ : RestrictedUq R k q →ₐ[k] Module.End k V) (i : I) (n : ℕ) :
    extendRep L ρ (RestrictedUq.F R L _ i n) = (ρ (RestrictedUq.F R k q i n)).baseChange L :=
  extendRep_ofLusztigForm L ρ _

/-- `K_μ` acts on the extended module by scalar extension. -/
theorem extendRep_K (ρ : RestrictedUq R k q →ₐ[k] Module.End k V) (μ : Λ) :
    extendRep L ρ (RestrictedUq.K R L _ μ) = (ρ (RestrictedUq.K R k q μ)).baseChange L :=
  extendRep_ofLusztigForm L ρ _

/-- `[K_i; c choose t]` acts on the extended module by scalar extension. -/
theorem extendRep_kBinomial (ρ : RestrictedUq R k q →ₐ[k] Module.End k V) (i : I) (c : ℤ) (t : ℕ) :
    extendRep L ρ (RestrictedUq.kBinomial R L _ i c t) =
      (ρ (RestrictedUq.kBinomial R k q i c t)).baseChange L :=
  extendRep_ofLusztigForm L ρ _

/-- An operator that multiplies a submodule by a scalar multiplies its extension by the image of
the scalar. -/
theorem baseChange_apply_eq_smul {f : V →ₗ[k] V} {P : Submodule k V} {c : k}
    (h : ∀ v ∈ P, f v = c • v) {t : L ⊗[k] V} (ht : t ∈ P.baseChange L) :
    f.baseChange L t = algebraMap k L c • t := by
  rw [Submodule.baseChange_eq_span] at ht
  refine Submodule.span_induction ?_ ?_ (fun x y _ _ hx hy => ?_) (fun r x _ hx => ?_) ht
  · rintro _ ⟨v, hv, rfl⟩
    simp [h v hv, algebraMap_smul]
  · rw [map_zero, smul_zero]
  · rw [map_add, hx, hy, smul_add]
  · rw [map_smul, hx, smul_comm]

/-- An operator that maps one submodule into another maps the extensions likewise. -/
theorem baseChange_apply_mem {f : V →ₗ[k] W} {P : Submodule k V} {Q : Submodule k W}
    (h : ∀ v ∈ P, f v ∈ Q) {t : L ⊗[k] V} (ht : t ∈ P.baseChange L) :
    f.baseChange L t ∈ Q.baseChange L := by
  rw [Submodule.baseChange_eq_span] at ht
  refine Submodule.span_induction ?_ ?_ (fun x y _ _ hx hy => ?_) (fun r x _ hx => ?_) ht
  · rintro _ ⟨v, hv, rfl⟩
    exact Submodule.tmul_mem_baseChange_of_mem 1 (h v hv)
  · rw [map_zero]
    exact Submodule.zero_mem _
  · rw [map_add]
    exact Submodule.add_mem _ hx hy
  · rw [map_smul]
    exact Submodule.smul_mem _ r hx

/-- If each vector is killed by almost all operators of a family, each vector of the extension
is killed by almost all of their extensions. -/
theorem finite_baseChange_apply (f : ℕ → V →ₗ[k] V) (h : ∀ v, {r | f r v ≠ 0}.Finite)
    (t : L ⊗[k] V) : {r | (f r).baseChange L t ≠ 0}.Finite := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    refine (h v).subset fun r hr h0 => hr ?_
    rw [LinearMap.baseChange_tmul, h0, tmul_zero]
  | add s t hs ht =>
    refine (hs.union ht).subset fun r hr => ?_
    by_contra h0
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not, not_not] at h0
    exact hr (by rw [map_add, h0.1, h0.2, add_zero])

/-- The comparison `L → L ⊗ k` intertwines the trivial representation over `L` with the extension
of the trivial representation over `k`. -/
theorem isRepHom_rid_symm_extendRep
    (a : RestrictedUq R L (Units.map (algebraMap k L : k →* L) q)) :
    (AlgebraTensorModule.rid k L L).symm.toLinearMap ∘ₗ trivialRep R L _ a =
      extendRep L (trivialRep R k q) a ∘ₗ (AlgebraTensorModule.rid k L L).symm.toLinearMap := by
  refine isRepHom_of_ofLusztigForm (X := L) (Y := L ⊗[k] k) L (fun x => ?_) a
  obtain ⟨c, hc⟩ := Uq.counit_mem_range R x
  rw [extendRep_ofLusztigForm, trivialRep_ofLusztigForm R k q x c hc.symm,
    trivialRep_ofLusztigForm R L _ x c hc.symm, ← comp_specializationHom (algebraMap k L) q]
  ext
  simp [Algebra.smul_def]
  rw [Algebra.algebraMap_eq_smul_one, smul_tmul, smul_eq_mul, mul_one]

/-- The inverse of the tensor comparison intertwines the extended representations. -/
theorem isRepHom_distribBaseChange_symm [Fintype I] (hC : C.IsFiniteType)
    (ρ : RestrictedUq R k q →ₐ[k] Module.End k V) (σ : RestrictedUq R k q →ₐ[k] Module.End k W)
    (a : RestrictedUq R L (Units.map (algebraMap k L : k →* L) q)) :
    (AlgebraTensorModule.distribBaseChange k L V W).symm.toLinearMap ∘ₗ
        tensorRep hC (extendRep L ρ) (extendRep L σ) a =
      extendRep L (tensorRep hC ρ σ) a ∘ₗ
        (AlgebraTensorModule.distribBaseChange k L V W).symm.toLinearMap := by
  refine LinearMap.ext fun t => (AlgebraTensorModule.distribBaseChange k L V W).injective ?_
  have h := LinearMap.congr_fun (distribBaseChange_comp_extendRep L hC ρ σ a)
    ((AlgebraTensorModule.distribBaseChange k L V W).symm t)
  simpa using h.symm

section Weights

variable {Γ : Type*} [AddCommGroup Γ]

/-- The comparison `L → L ⊗ k` respects the gradings concentrated in degree `0`. -/
theorem rid_symm_mem_baseChange_singleDegree {x : Γ} {t : L}
    (ht : t ∈ singleDegree L L (0 : Γ) x) :
    (AlgebraTensorModule.rid k L L).symm t ∈ (singleDegree k k (0 : Γ) x).baseChange L := by
  by_cases h : x = 0
  · subst h
    rw [singleDegree_self, Submodule.baseChange_top]
    exact Submodule.mem_top
  · rw [singleDegree_of_ne L L h, Submodule.mem_bot] at ht
    rw [ht, map_zero]
    exact Submodule.zero_mem _

/-- The comparison `L ⊗ k → L` respects the gradings concentrated in degree `0`. -/
theorem rid_mem_singleDegree {x : Γ} {t : L ⊗[k] k}
    (ht : t ∈ (singleDegree k k (0 : Γ) x).baseChange L) :
    AlgebraTensorModule.rid k L L t ∈ singleDegree L L (0 : Γ) x := by
  by_cases h : x = 0
  · subst h
    rw [singleDegree_self]
    exact Submodule.mem_top
  · rw [singleDegree_of_ne k k h, Submodule.baseChange_bot, Submodule.mem_bot] at ht
    rw [ht, map_zero]
    exact Submodule.zero_mem _

variable {P : Γ → Submodule k V} {Q : Γ → Submodule k W} {x : Γ}

/-- The tensor comparison respects the tensor gradings. -/
theorem distribBaseChange_mem {t : L ⊗[k] (V ⊗[k] W)}
    (ht : t ∈ (Submodule.tensorGrading P Q x).baseChange L) :
    AlgebraTensorModule.distribBaseChange k L V W t ∈
      Submodule.tensorGrading (fun y => (P y).baseChange L) (fun y => (Q y).baseChange L) x := by
  rw [Submodule.tensorGrading, Submodule.baseChange_span] at ht
  refine (Submodule.span_le (p := (Submodule.tensorGrading (fun y => (P y).baseChange L)
    (fun y => (Q y).baseChange L) x).comap
      (AlgebraTensorModule.distribBaseChange k L V W).toLinearMap)).2 ?_ ht
  rintro _ ⟨_, ⟨a, b, rfl, v, hv, w, hw, rfl⟩, rfl⟩
  exact Submodule.tmul_mem_tensorGrading (P := fun y => (P y).baseChange L)
    (Q := fun y => (Q y).baseChange L) (Submodule.tmul_mem_baseChange_of_mem 1 hv)
    (Submodule.tmul_mem_baseChange_of_mem 1 hw)

/-- The inverse of the tensor comparison respects the tensor gradings. -/
theorem distribBaseChange_symm_mem {t : (L ⊗[k] V) ⊗[L] (L ⊗[k] W)}
    (ht : t ∈ Submodule.tensorGrading (fun y => (P y).baseChange L)
      (fun y => (Q y).baseChange L) x) :
    (AlgebraTensorModule.distribBaseChange k L V W).symm t ∈
      (Submodule.tensorGrading P Q x).baseChange L := by
  refine (Submodule.span_le (p := ((Submodule.tensorGrading P Q x).baseChange L).comap
    (AlgebraTensorModule.distribBaseChange k L V W).symm.toLinearMap)).2 ?_ ht
  rintro _ ⟨a, b, rfl, v, hv, w, hw, rfl⟩
  replace hv : v ∈ (P a).baseChange L := hv
  replace hw : w ∈ (Q b).baseChange L := hw
  rw [Submodule.baseChange_eq_span] at hv hw
  induction hv using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨v, hv, rfl⟩ := hv
    induction hw using Submodule.span_induction with
    | mem _ hw =>
      obtain ⟨w, hw, rfl⟩ := hw
      have e : (AlgebraTensorModule.distribBaseChange k L V W).symm
          (((1 : L) ⊗ₜ[k] v) ⊗ₜ[L] ((1 : L) ⊗ₜ[k] w)) = (1 : L) ⊗ₜ[k] (v ⊗ₜ[k] w) := by
        rw [LinearEquiv.symm_apply_eq, AlgebraTensorModule.distribBaseChange_tmul]
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe]
      exact e ▸ Submodule.tmul_mem_baseChange_of_mem 1 (Submodule.tmul_mem_tensorGrading hv hw)
    | zero => simp
    | add _ _ _ _ h h' =>
      rw [SetLike.mem_coe, tmul_add] at *
      exact Submodule.add_mem _ h h'
    | smul r _ _ h =>
      rw [SetLike.mem_coe, tmul_smul] at *
      exact Submodule.smul_mem _ r h
  | zero => simp
  | add _ _ _ _ h h' =>
    rw [SetLike.mem_coe, add_tmul] at *
    exact Submodule.add_mem _ h h'
  | smul r _ _ h =>
    rw [SetLike.mem_coe, ← smul_tmul'] at *
    exact Submodule.smul_mem _ r h

end Weights

section Comparisons

variable {V' W' U : Type*} [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
  [AddCommGroup U] [Module k U]

/-- The tensor comparison is natural. -/
theorem distribBaseChange_symm_map (f : V →ₗ[k] V') (g : W →ₗ[k] W') :
    (AlgebraTensorModule.distribBaseChange k L V' W').symm.toLinearMap ∘ₗ
        TensorProduct.map (f.baseChange L) (g.baseChange L) =
      (TensorProduct.map f g).baseChange L ∘ₗ
        (AlgebraTensorModule.distribBaseChange k L V W).symm.toLinearMap := by
  ext v w
  simp [AlgebraTensorModule.distribBaseChange_symm_tmul]

/-- The tensor comparison is natural in the first variable. -/
theorem distribBaseChange_symm_map_left (f : V →ₗ[k] V') :
    (AlgebraTensorModule.distribBaseChange k L V' W).symm.toLinearMap ∘ₗ
        TensorProduct.map (f.baseChange L) LinearMap.id =
      (TensorProduct.map f LinearMap.id).baseChange L ∘ₗ
        (AlgebraTensorModule.distribBaseChange k L V W).symm.toLinearMap := by
  rw [← distribBaseChange_symm_map, LinearMap.baseChange_id]

/-- The tensor comparison is natural in the second variable. -/
theorem distribBaseChange_symm_map_right (g : W →ₗ[k] W') :
    (AlgebraTensorModule.distribBaseChange k L V W').symm.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (g.baseChange L) =
      (TensorProduct.map LinearMap.id g).baseChange L ∘ₗ
        (AlgebraTensorModule.distribBaseChange k L V W).symm.toLinearMap := by
  rw [← distribBaseChange_symm_map, LinearMap.baseChange_id]

variable (U V W) in
/-- The tensor comparison is compatible with the associators. -/
theorem distribBaseChange_symm_assoc :
    (TensorProduct.assoc k U V W).toLinearMap.baseChange L ∘ₗ
        (AlgebraTensorModule.distribBaseChange k L (U ⊗[k] V) W).symm.toLinearMap ∘ₗ
        TensorProduct.map (AlgebraTensorModule.distribBaseChange k L U V).symm.toLinearMap
          LinearMap.id =
      (AlgebraTensorModule.distribBaseChange k L U (V ⊗[k] W)).symm.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id
          (AlgebraTensorModule.distribBaseChange k L V W).symm.toLinearMap ∘ₗ
        (TensorProduct.assoc L (L ⊗[k] U) (L ⊗[k] V) (L ⊗[k] W)).toLinearMap := by
  ext u v w
  simp [AlgebraTensorModule.distribBaseChange_symm_tmul]

variable (V) in
/-- The left unitor through the comparisons. -/
theorem lid_eq_distribBaseChange_symm :
    (TensorProduct.lid L (L ⊗[k] V)).toLinearMap =
      (TensorProduct.lid k V).toLinearMap.baseChange L ∘ₗ
        (AlgebraTensorModule.distribBaseChange k L k V).symm.toLinearMap ∘ₗ
        TensorProduct.map (AlgebraTensorModule.rid k L L).symm.toLinearMap LinearMap.id := by
  ext v
  simp [AlgebraTensorModule.distribBaseChange_symm_tmul]

variable (V) in
/-- The right unitor through the comparisons. -/
theorem rid_eq_distribBaseChange_symm :
    (TensorProduct.rid L (L ⊗[k] V)).toLinearMap =
      (TensorProduct.rid k V).toLinearMap.baseChange L ∘ₗ
        (AlgebraTensorModule.distribBaseChange k L V k).symm.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (AlgebraTensorModule.rid k L L).symm.toLinearMap := by
  ext v
  simp [AlgebraTensorModule.distribBaseChange_symm_tmul]

end Comparisons

end StandardForms.SkeinBaseChange

end
