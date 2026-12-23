/-
Every weight module of the unrolled quantum group of `sl(2)` is a direct sum of homogeneous ones.
-/
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.Lemmas.QuantumGroup.UnrolledSemisimple

/-!
# The decomposition of a weight module of `U_q^H sl(2)` into homogeneous modules

A weight module `V` of the unrolled quantum group at `q = exp (π i / r)` is the direct sum of its
weight spaces, and the generators `E`, `F` shift the weights by `± 2` while `H`, `K`, `K⁻¹`
preserve them. Hence, for every class `c` of `ℂ / 2ℤ`, the sum `V_c` of the weight spaces whose
weight lies in `c` is a submodule, and `V` is the direct sum of the finitely many non-zero `V_c`;
the module `V_c` has degree `c`.

## Main definitions and results

* `Module.End.classProj`: for a basis of eigenvectors and a map from the eigenvalues to a type of
  classes, the projection onto the span of the basis vectors whose eigenvalue has a given class.
* `QuantumGroup.UnrolledSl2.WeightModuleB.isWeightModule_sub`: a subspace of a weight module that
  is stable under the action is a weight module.
* `QuantumGroup.UnrolledSl2.WeightModuleB.exists_homogeneous_decomposition`,
  `QuantumGroup.UnrolledSl2.WeightModuleB.exists_decomposition`: every weight module is the direct
  sum of finitely many homogeneous weight modules.
-/

open CategoryTheory CategoryTheory.Limits

namespace Module.End

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {ι G : Type*}

open Classical in
/-- For a basis `b` of a vector space, scalars `wt i` attached to the basis vectors (the
eigenvalues, when `b` is a basis of eigenvectors of an endomorphism) and a map `cls` from the
scalars to a type of classes: the projection onto the span of the basis vectors `b i` with
`cls (wt i) = c`, along the span of the other basis vectors. -/
noncomputable def classProj (b : Basis ι k V) (wt : ι → k) (cls : k → G) (c : G) : V →ₗ[k] V :=
  b.constr k fun i => if cls (wt i) = c then b i else 0

open Classical in
/-- The projection of class `c` fixes the basis vectors of class `c` and kills the others. -/
theorem classProj_basis (b : Basis ι k V) (wt : ι → k) (cls : k → G) (c : G) (i : ι) :
    classProj b wt cls c (b i) = if cls (wt i) = c then b i else 0 :=
  b.constr_basis k _ i

open Classical in
/-- For a basis of eigenvectors of `T`, the projection of class `c` fixes the eigenvectors of
`T` whose eigenvalue has class `c` and kills the eigenvectors whose eigenvalue has another
class. -/
theorem classProj_apply_of_apply_eq_smul [Fintype ι] (T : Module.End k V) (b : Basis ι k V)
    (wt : ι → k) (hT : ∀ i, T (b i) = wt i • b i) (cls : k → G) (c : G) {μ : k} {v : V}
    (hv : T v = μ • v) : classProj b wt cls c v = if cls μ = c then v else 0 := by
  have key : ∀ i, classProj b wt cls c (b.repr v i • b i) =
      if cls μ = c then b.repr v i • b i else 0 := by
    intro i
    rw [map_smul, classProj_basis]
    by_cases hi : b.repr v i = 0
    · rw [hi, zero_smul, zero_smul, ite_self]
    · have h1 := repr_apply_of_basis T b wt hT v i
      rw [hv, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
      rw [← mul_right_cancel₀ hi h1]
      split_ifs
      · rfl
      · rw [smul_zero]
  calc classProj b wt cls c v = classProj b wt cls c (∑ i, b.repr v i • b i) := by
        rw [b.sum_repr]
    _ = ∑ i, if cls μ = c then b.repr v i • b i else 0 := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => key i
    _ = if cls μ = c then v else 0 := by
        split_ifs
        · exact b.sum_repr v
        · exact Finset.sum_const_zero

/-- For a basis of eigenvectors of `T`, the projection of class `c` commutes with every
endomorphism that maps each basis vector to an eigenvector of `T` whose eigenvalue has the same
class. -/
theorem classProj_comp_comm [Fintype ι] (T : Module.End k V) (b : Basis ι k V) (wt : ι → k)
    (hT : ∀ i, T (b i) = wt i • b i) (cls : k → G) (c : G) (S : Module.End k V)
    (hS : ∀ i, ∃ ν, T (S (b i)) = ν • S (b i) ∧ cls ν = cls (wt i)) :
    classProj b wt cls c ∘ₗ S = S ∘ₗ classProj b wt cls c := by
  classical
  refine b.ext fun i => ?_
  obtain ⟨ν, hν, hc⟩ := hS i
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    classProj_apply_of_apply_eq_smul T b wt hT cls c hν, classProj_basis, hc]
  split_ifs
  · rfl
  · rw [map_zero]

/-- The projection of class `c` is idempotent. -/
theorem classProj_classProj (b : Basis ι k V) (wt : ι → k) (cls : k → G) (c : G) (v : V) :
    classProj b wt cls c (classProj b wt cls c v) = classProj b wt cls c v := by
  classical
  have h : classProj b wt cls c ∘ₗ classProj b wt cls c = classProj b wt cls c := by
    refine b.ext fun i => ?_
    rw [LinearMap.comp_apply, classProj_basis]
    split_ifs with hi
    · rw [classProj_basis, if_pos hi]
    · rw [map_zero]
  exact LinearMap.congr_fun h v

/-- The projections of two different classes compose to zero. -/
theorem classProj_classProj_of_ne (b : Basis ι k V) (wt : ι → k) (cls : k → G) {c c' : G}
    (h : c ≠ c') (v : V) : classProj b wt cls c' (classProj b wt cls c v) = 0 := by
  classical
  have h0 : classProj b wt cls c' ∘ₗ classProj b wt cls c = 0 := by
    refine b.ext fun i => ?_
    rw [LinearMap.comp_apply, classProj_basis, LinearMap.zero_apply]
    split_ifs with hi
    · rw [classProj_basis, if_neg (hi ▸ h)]
    · rw [map_zero]
  exact LinearMap.congr_fun h0 v

/-- The projections of the classes of the scalars attached to the basis vectors add up to the
identity. -/
theorem sum_classProj [Fintype ι] [DecidableEq G] (b : Basis ι k V) (wt : ι → k) (cls : k → G)
    (v : V) : ∑ c ∈ Finset.univ.image fun i => cls (wt i), classProj b wt cls c v = v := by
  have h : ∑ c ∈ Finset.univ.image fun i => cls (wt i), classProj b wt cls c = LinearMap.id := by
    refine b.ext fun i => ?_
    rw [LinearMap.sum_apply, Finset.sum_eq_single (cls (wt i)), classProj_basis, if_pos rfl]
    · rfl
    · intro c _ hc
      rw [classProj_basis, if_neg (Ne.symm hc)]
    · intro hi
      exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hi
  have h2 := LinearMap.congr_fun h v
  rwa [LinearMap.sum_apply] at h2

end Module.End

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

variable {r : ℕ}

/-- A subspace of a weight module that is stable under the action is a weight module. -/
theorem isWeightModule_sub (V : WeightModuleB r) (W : Submodule ℂ V.obj.V)
    (hW : V.obj.IsStable W) : isWeightModule r (V.obj.sub W hW) := by
  refine ⟨Module.End.genEigenspace_restrict_eq_top (hW H) (k := 1) V.property.1,
    fun μ w hw => Subtype.ext (V.property.2.1 μ w.1 (congrArg Subtype.val hw)), ?_, ?_⟩
  · rw [← map_pow]
    refine LinearMap.ext fun w => Subtype.ext ?_
    show V.obj.ρ (E ^ r) w.1 = 0
    rw [map_pow, V.property.2.2.1]
    rfl
  · rw [← map_pow]
    refine LinearMap.ext fun w => Subtype.ext ?_
    show V.obj.ρ (F ^ r) w.1 = 0
    rw [map_pow, V.property.2.2.2]
    rfl

/-- Adding `2` does not change the class in `ℂ / 2ℤ`. -/
theorem mk_add_two (μ : ℂ) :
    ((μ + 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = μ := by
  rw [QuotientAddGroup.mk_add,
    (QuotientAddGroup.eq_zero_iff (2 : ℂ)).mpr (AddSubgroup.mem_zmultiples 2), add_zero]

/-- Subtracting `2` does not change the class in `ℂ / 2ℤ`. -/
theorem mk_sub_two (μ : ℂ) :
    ((μ - 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = μ := by
  rw [QuotientAddGroup.mk_sub,
    (QuotientAddGroup.eq_zero_iff (2 : ℂ)).mpr (AddSubgroup.mem_zmultiples 2), sub_zero]

/-- For a basis of weight vectors of a weight module, the projection onto the span of the basis
vectors whose weight lies in a class `c` of `ℂ / 2ℤ` commutes with the action of the algebra. -/
theorem isRepHom_classProj (V : WeightModuleB r) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ V.obj.V) (wt : ι → ℂ) (hb : ∀ i, V.obj.ρ H (b i) = wt i • b i)
    (c : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    Hopf.IsRepHom V.obj.ρ V.obj.ρ (Module.End.classProj b wt
      (fun μ : ℂ => (μ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) c) := by
  refine Hopf.isRepHom_of_adjoin_eq_top adjoin_generators_eq_top ?_
  rintro a (rfl | rfl | rfl | rfl | rfl)
  · exact Module.End.classProj_comp_comm _ b wt hb _ c _
      fun i => ⟨wt i + 2, H_apply_E (hb i), mk_add_two _⟩
  · exact Module.End.classProj_comp_comm _ b wt hb _ c _
      fun i => ⟨wt i - 2, H_apply_F (hb i), mk_sub_two _⟩
  · refine Module.End.classProj_comp_comm _ b wt hb _ c _ fun i => ⟨wt i, ?_, rfl⟩
    rw [V.K_apply (hb i), map_smul, hb i, smul_comm]
  · refine Module.End.classProj_comp_comm _ b wt hb _ c _ fun i => ⟨wt i, ?_, rfl⟩
    rw [V.Kinv_apply (hb i), map_smul, hb i, smul_comm]
  · refine Module.End.classProj_comp_comm _ b wt hb _ c _ fun i => ⟨wt i, ?_, rfl⟩
    rw [hb i, map_smul, hb i]

/-- **Decomposition into homogeneous modules.**  Every weight module `V` is the direct sum of
finitely many homogeneous weight modules `W i`, of degrees `g i`: there are morphisms
`ι i : W i ⟶ V` and `π i : V ⟶ W i` with `π i ∘ ι i = 1`, `π j ∘ ι i = 0` for `i ≠ j` and
`∑ ι i ∘ π i = 1`. The `W i` are the sums of the weight spaces of `V` whose weights lie in one
class of `ℂ / 2ℤ`. -/
theorem exists_homogeneous_decomposition (V : WeightModuleB r) :
    ∃ (n : ℕ) (g : Fin n → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (W : Fin n → WeightModuleB r)
      (ι : ∀ i, W i ⟶ V) (π : ∀ i, V ⟶ W i),
      (∀ i, ι i ≫ π i = 𝟙 (W i)) ∧ (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧
        ∑ i, π i ≫ ι i = 𝟙 V ∧ ∀ i, hasDegree r (g i) (W i) := by
  classical
  obtain ⟨κ, _, b, wt, hb⟩ := Module.End.exists_basis_of_iSup_eigenspace _ V.iSup_eigenspace
  let cls : ℂ → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := fun μ => μ
  let e : (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) → (V.obj ⟶ V.obj) := fun c =>
    ⟨Module.End.classProj b wt cls c, isRepHom_classProj V b wt hb c⟩
  have hst : ∀ c, V.obj.IsStable (LinearMap.range (Module.End.classProj b wt cls c)) :=
    fun c => Hopf.FDRep.isStable_range (e c)
  let S : Finset (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := Finset.univ.image fun i => cls (wt i)
  let eq : Fin S.card ≃ S := S.equivFin.symm
  let W : Fin S.card → WeightModuleB r := fun i =>
    ⟨V.obj.sub _ (hst (eq i)), isWeightModule_sub V _ _⟩
  let ι : ∀ i, W i ⟶ V := fun i =>
    ObjectProperty.homMk (Hopf.FDRep.subInclusion V.obj _ (hst (eq i)))
  let π : ∀ i, V ⟶ W i := fun i =>
    ObjectProperty.homMk (Hopf.FDRep.subLift (e (eq i)) _ (hst (eq i))
      fun x => LinearMap.mem_range_self _ x)
  refine ⟨S.card, fun i => (eq i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)), W, ι, π, fun i => ?_,
    fun i j hij => ?_, ?_, fun i => ?_⟩
  · ext1
    refine Subtype.ext (LinearMap.ext fun w => Subtype.ext ?_)
    obtain ⟨u, hu⟩ := w.2
    show Module.End.classProj b wt cls (eq i) w.1 = w.1
    rw [← hu, Module.End.classProj_classProj]
  · ext1
    refine Subtype.ext (LinearMap.ext fun w => Subtype.ext ?_)
    obtain ⟨u, hu⟩ := w.2
    show Module.End.classProj b wt cls (eq j) w.1 = 0
    rw [← hu]
    exact Module.End.classProj_classProj_of_ne b wt cls
      (fun h => hij (eq.injective (Subtype.ext h))) u
  · ext1
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    rw [sum_hom_apply]
    show ∑ i, Module.End.classProj b wt cls (eq i) x = x
    rw [Equiv.sum_comp eq (fun c : S => Module.End.classProj b wt cls c x),
      Finset.sum_coe_sort S (fun c => Module.End.classProj b wt cls c x)]
    exact Module.End.sum_classProj b wt cls x
  · intro μ hμ
    obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    have hw0 : (W i).obj.ρ H w = μ • w := Module.End.mem_eigenspace_iff.mp hw.1
    have hw1 : V.obj.ρ H w.1 = μ • w.1 := congrArg Subtype.val hw0
    obtain ⟨u, hu⟩ := w.2
    have h1 : Module.End.classProj b wt cls (eq i) w.1 = w.1 := by
      rw [← hu, Module.End.classProj_classProj]
    rw [Module.End.classProj_apply_of_apply_eq_smul _ b wt hb cls _ hw1] at h1
    by_contra hne
    rw [if_neg hne] at h1
    exact hw.2 (Subtype.ext h1.symm)

/-- Every weight module is the point of a bilimit bicone over finitely many homogeneous weight
modules: it is a direct sum of finitely many homogeneous weight modules. -/
theorem exists_decomposition (V : WeightModuleB r) :
    ∃ (n : ℕ) (g : Fin n → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (W : Fin n → WeightModuleB r)
      (b : Bicone W), b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, hasDegree r (g i) (W i) := by
  obtain ⟨n, g, W, ι, π, h1, h2, h3, h4⟩ := exists_homogeneous_decomposition V
  refine ⟨n, g, W, { pt := V, π := π, ι := ι, ι_π := fun j j' => ?_ }, rfl,
    ⟨isBilimitOfTotal _ h3⟩, h4⟩
  by_cases hjj : j = j'
  · subst hjj
    rw [dif_pos rfl, eqToHom_refl]
    exact h1 j
  · rw [dif_neg hjj]
    exact h2 j j' hjj

end WeightModuleB

end UnrolledSl2

end QuantumGroup
