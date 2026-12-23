/-
The weight modules of the unrolled quantum group of `sl(2)` as a relative spherical category.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.BasicData
import Canon.Lemmas.FurtherTheory.RelativeModular.GenericPair
import Canon.Lemmas.Hopf.FDRepPivotal
import Canon.Lemmas.QuantumGroup.SemiRestricted.UnrolledSpherical
import Canon.Lemmas.QuantumGroup.UnrolledDecomposition
import Canon.Lemmas.QuantumGroup.UnrolledPairing
import Canon.Lemmas.QuantumGroup.UnrolledPivotal
import Canon.Lemmas.QuantumGroup.UnrolledRepresentatives
import Canon.Lemmas.QuantumGroup.UnrolledTensorDecomposition

/-!
# Orbits of simple weight modules of `U_q^H sl(2)`

At `q = exp (π i / r)` the simple weight modules of a degree that is not the class of an integer are
modules `V_α`, and form `r` orbits under the one-dimensional modules `ε^t` of weight `2 r t`. The
results are the conditions on a relative spherical category with these modules.

## Main results

* `QuantumGroup.UnrolledSl2.WeightModuleB.simple_typicalModule`: `V_α` is a simple object.
* `QuantumGroup.UnrolledSl2.WeightModuleB.existsUnique_iso_oneDimModule_tensor_typicalModule`: the
  orbits.
* `QuantumGroup.UnrolledSl2.WeightModuleB.finrank_hom_typicalModule_tensor`: the multiplicities in
  `V_α ⊗ V_β`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.isPairwiseAmbidextrous`: the modified dimension.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory RelativeModular

/-- An object isomorphic to one whose endomorphisms are the scalars has this property as well. -/
theorem ModifiedTrace.IsSimple.of_iso {C : Type*} [Category* C] [Preadditive C] {k : Type*}
    [Field k] [Linear k C] {V W : C} (hV : IsSimple k V) (e : V ≅ W) : IsSimple k W := by
  have h : ⇑(Linear.homCongr k e e) ∘ (fun a : k => a • 𝟙 V) = fun a => a • 𝟙 W :=
    funext fun a => by simp [Linear.homCongr_apply]
  exact (congrArg Function.Bijective h).mp ((Linear.homCongr k e e).bijective.comp hV)

namespace QuantumGroup.UnrolledSl2.WeightModuleB

variable {r : ℕ}

/-- A monomorphism of weight modules is injective. -/
theorem injective_of_mono {V W : WeightModuleB r} (f : V ⟶ W) [Mono f] :
    Function.Injective f.hom.1 := by
  let K : WeightModuleB r := ⟨_, isWeightModule_sub V _ (Hopf.FDRep.isStable_ker f.hom)⟩
  let u : K ⟶ V := ObjectProperty.homMk (Hopf.FDRep.subInclusion V.obj _ _)
  have hu : u = 0 := by
    refine (cancel_mono f).mp ?_
    rw [zero_comp]
    exact ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (LinearMap.ext fun w =>
      LinearMap.mem_ker.mp (show LinearMap.ker f.hom.1 from w).2))
  refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun v hv => ?_)
  exact LinearMap.congr_fun (congrArg (fun t : K ⟶ V => t.hom.1) hu)
    (⟨v, hv⟩ : LinearMap.ker f.hom.1)

/-- The spaces of morphisms of weight modules are finite-dimensional. -/
instance (V W : WeightModuleB r) : Module.Finite ℂ (V ⟶ W) :=
  .of_injective ((isWeightModule r).ι.mapLinearMap ℂ) (isWeightModule r).ι.map_injective

variable [NeZero r]

section Simple

/-- `V_α` is a simple object for `α` not an integer. -/
theorem simple_typicalModule {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) : Simple (typicalModule r α) := by
  refine ⟨fun {Y} f _ => ⟨fun _ hf => ?_, fun hf => ?_⟩⟩
  · subst hf
    have h0 : (𝟙 (typicalModule r α) : typicalModule r α ⟶ typicalModule r α) = 0 := by
      rw [← IsIso.inv_hom_id (0 : Y ⟶ typicalModule r α), comp_zero]
    exact one_ne_zero (α := ℂ) ((isSimple_typicalModule α).1
      (show (1 : ℂ) • 𝟙 (typicalModule r α) = (0 : ℂ) • 𝟙 _ by rw [h0, smul_zero, smul_zero]))
  · have hS := Hopf.FDRep.isStable_range f.hom
    have htop : LinearMap.range f.hom.1 = ⊤ :=
      highestWeightRep_eq_top_of_stable _ (fun i => hwCoeff_typical_ne_zero (Or.inl hα)) _
        (hS E) (hS F) fun hbot => hf (ObjectProperty.hom_ext _
          (Hopf.FDRep.hom_ext (LinearMap.range_eq_bot.mp hbot)))
    let e := Hopf.FDRep.isoOfLinearEquiv (LinearEquiv.ofBijective f.hom.1
      ⟨injective_of_mono f, LinearMap.range_eq_top.mp htop⟩) f.hom.2
    exact inferInstanceAs (IsIso ((isWeightModule r).isoMk e).hom)

variable {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
  {V : WeightModuleB r} (hV : hasDegree r g V)
include hg hV

/-- A simple object whose degree is not the class of an integer is some `V_α`. -/
theorem exists_iso_typicalModule_of_simple (hs : Simple V) :
    ∃ α : ℂ, (∀ n : ℤ, α ≠ n) ∧ Nonempty (V ≅ typicalModule r α) := by
  obtain ⟨n, γ, b, rfl, ⟨hb⟩, hγ⟩ := exists_bicone_typicalModule V (ne_intCast_of_hasDegree hg hV)
  obtain _ | n := n
  · exact absurd ((IsBilimit.total hb).symm.trans (by simp)) (id_nonzero b.pt)
  · have := simple_typicalModule (r := r) (hγ 0).1
    have hne : b.ι 0 ≠ 0 := fun h0 => id_nonzero (typicalModule r (γ 0)) (by
      rw [← bicone_ι_π_self b 0, h0, zero_comp])
    have : Mono (b.ι 0) := mono_of_mono_fac (bicone_ι_π_self b 0)
    have : IsIso (b.ι 0) := isIso_of_mono_of_nonzero hne
    exact ⟨γ 0, (hγ 0).1, ⟨(asIso (b.ι 0)).symm⟩⟩

/-- **The simple objects of a degree that is not the class of an integer** are the objects whose
endomorphisms are the scalars, and the modules `V_α` of this degree. -/
theorem isSimple_iff_simple_and : (ModifiedTrace.IsSimple ℂ V ↔ Simple V) ∧
    (Simple V ↔ ∃ α : ℂ, (∀ n : ℤ, α ≠ n) ∧
      ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g ∧
        Nonempty (V ≅ typicalModule r α)) := by
  have h (α : ℂ) (hα : ∀ n : ℤ, α ≠ n) (e : Nonempty (V ≅ typicalModule r α)) : Simple V :=
    have := simple_typicalModule (r := r) hα
    .of_iso e.some
  refine ⟨⟨fun hs => ?_, fun hs => ?_⟩, fun hs => ?_, fun ⟨α, hα, _, e⟩ => h α hα e⟩
  · obtain ⟨α, hα, e⟩ := exists_iso_typicalModule_of_isSimple hg hV hs
    exact h α hα e
  · obtain ⟨α, -, ⟨e⟩⟩ := exists_iso_typicalModule_of_simple hg hV hs
    exact (isSimple_typicalModule α).of_iso e.symm
  · obtain ⟨α, hα, ⟨e⟩⟩ := exists_iso_typicalModule_of_simple hg hV hs
    exact ⟨α, hα, mk_eq_of_iso_typicalModule hV e, ⟨e⟩⟩

end Simple

section Orbits

/-- Tensoring `V_α` on the left with a one-dimensional module moves its parameter. -/
theorem nonempty_oneDimModule_tensor_typicalModule_iso (α : ℂ) (m : ℤ) {β : ℂ}
    (hβ : β = α + m * r) : Nonempty (oneDimModule r m ⊗ typicalModule r α ≅ typicalModule r β) :=
  (nonempty_typicalModule_tensor_oneDimModule_iso α m hβ).map fun e => β_ _ _ ≪≫ e

/-- An integer is `i + r t` for exactly one `i < r` and one `t`. -/
theorem eq_add_mul_iff (k t : ℤ) (i : Fin r) :
    k = i + r * t ↔ (i : ℤ) = k % r ∧ t = k / r := by
  have h := Int.ediv_emod_unique (a := k) (q := t) (r := i) (Int.natCast_pos.2 (NeZero.pos r))
  omega

/-- **The orbits of the modules `V_γ`** under the one-dimensional modules of weight `2 r t`: there
are `r` of them in each degree. -/
theorem existsUnique_iso_oneDimModule_tensor_typicalModule {α γ : ℂ}
    (h : ((γ + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = (α + r - 1 : ℂ)) :
    ∃! i : Fin r, ∃ t : ℤ, Nonempty (typicalModule r γ ≅
      oneDimModule r (2 * t) ⊗ typicalModule r (α + 2 * (i : ℕ))) := by
  rw [eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [zsmul_eq_mul] at hk
  have hr : 0 < (r : ℤ) := Int.natCast_pos.2 (NeZero.pos r)
  have h₀ := Int.emod_nonneg k hr.ne'
  have h₁ := Int.emod_lt_of_pos k hr
  have key : ∀ (i : Fin r) (t : ℤ), Nonempty (typicalModule r γ ≅ oneDimModule r (2 * t) ⊗
      typicalModule r (α + 2 * (i : ℕ))) ↔ (i : ℤ) = k % r ∧ t = k / r := fun i t => by
    obtain ⟨e⟩ := nonempty_oneDimModule_tensor_typicalModule_iso (r := r)
      (α + 2 * (i : ℕ)) (2 * t) rfl
    rw [← eq_add_mul_iff, ← @Int.cast_inj ℂ]
    push_cast
    refine ⟨fun ⟨f⟩ => ?_, fun h => ?_⟩
    · have := eq_of_typicalModule_iso (f ≪≫ e)
      push_cast at this
      linear_combination this / 2 + hk / 2
    · obtain rfl : γ = α + 2 * (i : ℕ) + (2 * t : ℤ) * r := by
        push_cast
        linear_combination 2 * h - hk
      exact ⟨e.symm⟩
  exact ⟨⟨(k % r).toNat, by omega⟩, ⟨_, (key _ _).2 ⟨Int.toNat_of_nonneg h₀, rfl⟩⟩,
    fun i ⟨t, ht⟩ => Fin.ext (by have := ((key i t).1 ht).1; simp; omega)⟩

/-- The one-dimensional modules of weight `2 r t` are among the modules `σ ^ n`. -/
theorem exists_sigmaModule_eq : ∃ c : ℤ →+ ℤ, (∀ t, t ≠ 0 → c t ≠ 0) ∧
    ∀ t, sigmaModule r (c t) = oneDimModule r (2 * t) := by
  by_cases hr : Even r
  · exact ⟨AddMonoidHom.mulLeft 2, by simp, fun t => congrArg (oneDimModule r) (by simp [hr])⟩
  · exact ⟨.id ℤ, by simp, fun t => congrArg (oneDimModule r) (by simp [hr])⟩

/-- The one-dimensional modules of weight `2 r t` are the values of a monoidal functor. -/
theorem nonempty_monoidal_oneDimModule_two_mul :
    Nonempty (Discrete.functor fun t : ℤ => oneDimModule r (2 * t)).Monoidal := by
  obtain ⟨h⟩ := nonempty_monoidal_sigmaModule (r := r)
  obtain ⟨c, -, hc⟩ := exists_sigmaModule_eq (r := r)
  exact ⟨.transport (F := Discrete.addMonoidalFunctor c ⋙ Discrete.functor (sigmaModule r))
    (Discrete.natIso fun t => eqToIso (hc t.as))⟩

/-- The one-dimensional modules of weight `2 r t` have degree `0`. -/
theorem hasDegree_oneDimModule_two_mul (t : ℤ) : hasDegree r 0 (oneDimModule r (2 * t)) := by
  have h := hasDegree_highestWeightRep (r := r) (hwCoeff_intCast_mul_one (NeZero.ne r) (2 * t))
    NeZero.one_le
  rwa [(QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨t * r, by
    rw [zsmul_eq_mul]
    push_cast
    ring⟩)] at h

end Orbits

section Tensor

/-- Between modules `V_δ`, `V_ε` with `ε` not an integer there are morphisms for `δ = ε` only, and
then they form a line. -/
theorem finrank_typicalModule_hom {δ ε : ℂ} (hε : ∀ n : ℤ, ε ≠ n) [Decidable (δ = ε)] :
    Module.finrank ℂ (typicalModule r δ ⟶ typicalModule r ε) = if δ = ε then 1 else 0 := by
  split_ifs with h
  · subst h
    have hs := isSimple_typicalModule (r := r) δ
    refine finrank_eq_one (𝟙 _) (fun h0 => ?_) hs.2
    exact one_ne_zero (hs.1 (show (1 : ℂ) • 𝟙 _ = (0 : ℂ) • 𝟙 _ by rw [h0, smul_zero, smul_zero]))
  · have h₀ := typicalModule_hom_eq_zero (r := r) (.inl hε) h
    have : Subsingleton (typicalModule r δ ⟶ typicalModule r ε) :=
      ⟨fun f f' => (h₀ f).trans (h₀ f').symm⟩
    exact Module.finrank_zero_of_subsingleton

/-- The morphisms to `V_α ⊗ V_β` are the families of morphisms to its summands. -/
theorem finrank_hom_typicalModule_tensor (V : WeightModuleB r) (α : ℂ) {β : ℂ}
    (hβ : ∀ a : ℤ, β ≠ a) (hαβ : ∀ a : ℤ, α + β ≠ a) :
    Module.finrank ℂ (V ⟶ typicalModule r α ⊗ typicalModule r β) =
      ∑ j : Fin r, Module.finrank ℂ (V ⟶ typicalModule r (α + β + r - 1 - 2 * (j : ℕ))) := by
  obtain ⟨ι, π, h₁, h₂, h₃⟩ :=
    exists_typicalModule_tensor_decomposition (r := r) α (.inl hβ) hαβ
  let e : (V ⟶ typicalModule r α ⊗ typicalModule r β) ≃ₗ[ℂ]
      ∀ j : Fin r, V ⟶ typicalModule r (α + β + r - 1 - 2 * (j : ℕ)) :=
    { toFun := fun f j => f ≫ π j
      map_add' := fun f g => funext fun j => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun a f => funext fun j => Linear.smul_comp _ _ _ _ _ _
      invFun := fun F => ∑ j, F j ≫ ι j
      left_inv := fun f => by
        simp only [Category.assoc, ← Preadditive.comp_sum, h₃, Category.comp_id]
      right_inv := fun F => funext fun j => by
        change (∑ i, F i ≫ ι i) ≫ π j = F j
        rw [Preadditive.sum_comp, Finset.sum_eq_single j]
        · rw [Category.assoc, h₁, Category.comp_id]
        · intro i _ h
          rw [Category.assoc, h₂ i j h, comp_zero]
        · simp }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

end Tensor

section Spherical

/-- The one-dimensional modules of weight `2 r t` have dimension `1`: the generator `K` acts on them
by `1`. -/
theorem dim_oneDimModule_two_mul (t : ℤ) :
    PivotalCategoryB.dim (oneDimModule r (2 * t)) = 𝟙 (𝟙_ (WeightModuleB r)) := by
  have hK : (oneDimModule r (2 * t)).obj.ρ Kinv = 1 := by
    refine (highestWeightRep_Kinv (hwCoeff_intCast_mul_one (NeZero.ne r) (2 * t))).trans ?_
    have h : (fun j : Fin 1 => CGP.qPow r (-(((2 * t : ℤ) : ℂ) * r - 2 * (j : ℕ)))) =
        fun _ => 1 := funext fun j => by
      rw [Fin.val_eq_zero, Nat.cast_zero, mul_zero, sub_zero, CGP.QPow.neg,
        qPow_intCast_mul_cast_self (NeZero.ne r), (even_two_mul t).neg_one_zpow, inv_one]
    rw [hwKinv, h, Matrix.diagonal_one, Matrix.toLin'_one]
    rfl
  have hg := isPivotalElem_Kinv_pow (NeZero.ne r)
  have h := congrArg (oneDimModule r (2 * t)).obj.ρ hg.1.antipode_mul_cancel
  rw [map_mul, map_pow (oneDimModule r (2 * t)).obj.ρ, hK, one_pow, mul_one, map_one] at h
  have h1 : Hopf.quantumTraceB (oneDimModule r (2 * t)).obj.ρ
      (HopfAlgebra.antipode ℂ (Kinv ^ (r - 1))) LinearMap.id = 1 := by
    rw [Hopf.quantumTraceB, h]
    exact (LinearMap.trace_id ℂ (Fin 1 → ℂ)).trans (by simp)
  exact ObjectProperty.hom_ext _ ((Hopf.FDRep.leftTrace_eq hg _).trans ((congrArg (· • 𝟙 (𝟙_
    (Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r))))) h1).trans (one_smul _ _)))

/-- The simple modules of the degrees that are not classes of integers are the modules `V_α`, for
`α` not an integer. -/
theorem isGenericSimple_iff {V : WeightModuleB r} :
    IsGenericSimple ℂ (hasDegree r)
        (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) V ↔
      ∃ α : {α : ℂ // ∀ n : ℤ, α ≠ n}, Nonempty (V ≅ typicalModule r α) := by
  refine ⟨fun ⟨hs, g, hg, hV⟩ => ?_, fun ⟨α, ⟨e⟩⟩ => ⟨(isSimple_typicalModule _).of_iso e.symm,
    ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)), fun ⟨n, hn⟩ => ?_, fun μ hμ => ?_⟩⟩
  · obtain ⟨α, hα, e⟩ := exists_iso_typicalModule_of_isSimple hg hV hs
    exact ⟨⟨α, hα⟩, e⟩
  · rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hn
    obtain ⟨k, hk⟩ := hn
    rw [zsmul_eq_mul] at hk
    exact α.2 (2 * k + n - r + 1) (by push_cast; linear_combination -hk)
  · obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    refine (hasDegree_typicalModule_iff _ _).2 rfl μ (Module.End.hasEigenvalue_of_hasEigenvector
      (x := e.hom.hom.1 v) ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h =>
        hv.2 (injective_of_mono e.hom (h.trans (map_zero _).symm))⟩)
    have h := LinearMap.congr_fun (e.hom.hom.2 H) v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hv.apply_eq_smul, map_smul] at h
    exact h.symm

/-- The modules `V_α`, for `α` not an integer, have basic data: the dual of `V_α` is `V_(-α)`, so
that none of them is isomorphic to its dual. -/
theorem nonempty_basicData_typicalModule : Nonempty (FurtherTheory.BasicData ℂ
    fun α : {α : ℂ // ∀ n : ℤ, α ≠ n} => typicalModule r α) := by
  have hneg {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) (n : ℤ) : -α ≠ n := fun h =>
    hα (-n) (by push_cast; rw [← h, neg_neg])
  refine (FurtherTheory.nonempty_basicData_iff (fun α => isSimple_typicalModule _)
    (fun α β h f => typicalModule_hom_eq_zero (.inl β.2) (fun h' => h (Subtype.ext h')) f)
    fun α => ?_).2 fun α ⟨e⟩ => ?_
  · obtain ⟨e⟩ := SemiRestricted.nonempty_rightDual_iso_typicalModule (r := r) (hneg α.2) (.refl _)
    exact ⟨⟨-α, hneg α.2⟩, ⟨eqToIso (by rw [neg_neg]) ≪≫ e.symm⟩⟩
  · obtain ⟨e'⟩ := SemiRestricted.nonempty_rightDual_iso_typicalModule (r := r) α.2 (.refl _)
    exact absurd (self_eq_neg.1 (eq_of_typicalModule_iso (e ≪≫ e'))) (by simpa using α.2 0)

/-- A function that is invariant under duality on the simple modules of the degrees that are not
classes of integers and respects the partial traces of the endomorphisms of `V ⊗ W` is pairwise
ambidextrous on them. -/
theorem isPairwiseAmbidextrous {d : WeightModuleB r → ℂ}
    (h₀ : ∀ V, IsGenericSimple ℂ (hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) V →
        d (Vᘁ : WeightModuleB r) = d V)
    (h : ∀ V W, IsGenericSimple ℂ (hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) V →
        IsGenericSimple ℂ (hasDegree r)
          (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) W →
            ∀ (f : V ⊗ W ⟶ V ⊗ W) (a b : ℂ),
              TensorCat.partialTracePlus PivotalCategoryB.pivotalNatIso f = a • 𝟙 V →
                TensorCat.partialTraceMinus PivotalCategoryB.pivotalNatIso f = b • 𝟙 W →
                  d V * a = d W * b) :
    ModifiedTrace.IsPairwiseAmbidextrous ℂ (IsGenericSimple ℂ (hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))) d where
  simple hV := hV.1
  dual_mem hV := (FurtherTheory.isTrivalentAmbidextrous_of_isGrading
    isSmallSymmetric_range_intCast.1 isGrading_hasDegree (fun _ => Iff.rfl) h₀ h).rightDual_mem _ hV
  apply_dual hV := h₀ _ hV
  ambidextrous hV hW f := h _ _ hV hW f _ _
    ((PivotalCategoryB.partialTracePlus_eq_ptrRight f).trans (hV.1.endScalar_smul_id_eq _).symm)
    ((PivotalCategoryB.partialTraceMinus_eq_ptrLeft f).trans (hW.1.endScalar_smul_id_eq _).symm)

/-- The simple modules of the degrees that are not classes of integers are the modules isomorphic to
some `V_α`. -/
theorem exists_iso_typicalModule_eq :
    (fun W => ∃ α : {α : ℂ // ∀ n : ℤ, α ≠ n}, Nonempty (W ≅ typicalModule r α)) =
      IsGenericSimple ℂ (hasDegree r)
        (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :=
  funext fun _ => propext isGenericSimple_iff.symm

/-- A module of a degree that is not the class of an integer is a direct sum of modules `V_α` of
this degree. -/
theorem exists_bicone_of_hasDegree {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (W : WeightModuleB r) (hW : hasDegree r g W) :
    ∃ (n : ℕ) (s : Fin n → {α : {α : ℂ // ∀ n : ℤ, α ≠ n} | hasDegree r g (typicalModule r α)})
      (b : Bicone fun q => typicalModule r (s q)), b.pt = W ∧ Nonempty b.IsBilimit := by
  obtain ⟨n, γ, b, rfl, hb, hγ⟩ := exists_bicone_typicalModule W (ne_intCast_of_hasDegree hg hW)
  exact ⟨n, fun q => ⟨⟨γ q, (hγ q).1⟩, let ⟨_, hx, hx'⟩ := (hγ q).2
    hasDegree_typicalModule_of_apply hW hx hx'⟩, b, rfl, hb⟩

end Spherical

end QuantumGroup.UnrolledSl2.WeightModuleB
