import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.Quotient
import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.SliceSolution

/-!
# Charts of the space of classes of irreducible representations in `SU(2)`

Around each irreducible representation of a surface group of genus `g` the solutions of the
relator and slice equations give a parametrisation by `6g - 6` parameters whose velocities are
independent modulo coboundaries, span the cocycles modulo coboundaries at the centre, and whose
classes fill a neighbourhood.
-/

noncomputable section

open Matrix Filter
open scoped Matrix.Norms.Operator Topology ContDiff

namespace Canon.CharacterVariety

variable {π : Type*} [Group π] {g : ℕ} {a b : Fin g → π}

/-- The homomorphism from the free group given by a system of generators. -/
def generatorMap (a b : Fin g → π) : FreeGroup (Fin g × Fin 2) →* π :=
  FreeGroup.lift fun p => ![a p.1, b p.1] p.2

theorem IsStandardSurfaceGenerators.surjective_generatorMap
    (h : IsStandardSurfaceGenerators a b) : Function.Surjective (generatorMap a b) :=
  h.surjective

theorem IsStandardSurfaceGenerators.generatorMap_relator (h : IsStandardSurfaceGenerators a b) :
    generatorMap a b (SurfaceWord.orientableWord g) = 1 := by
  refine MonoidHom.mem_ker.1 ?_
  rw [generatorMap, h.ker_eq]
  exact Subgroup.subset_normalClosure rfl

/-- The values of a representation on a system of generators. -/
def genTuple (a b : Fin g → π) (ρ : π →* specialUnitaryGroup (Fin 2) ℂ) :
    Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ :=
  fun p => ρ (generatorMap a b (FreeGroup.of p))

theorem lift_genTuple (ρ : π →* specialUnitaryGroup (Fin 2) ℂ) :
    FreeGroup.lift (genTuple a b ρ) = ρ.comp (generatorMap a b) :=
  FreeGroup.ext_hom _ _ fun p => by simp [genTuple]

theorem genTuple_relator (h : IsStandardSurfaceGenerators a b)
    (ρ : π →* specialUnitaryGroup (Fin 2) ℂ) :
    FreeGroup.lift (genTuple a b ρ) (SurfaceWord.orientableWord g) = 1 := by
  rw [lift_genTuple, MonoidHom.comp_apply, h.generatorMap_relator, map_one]

theorem isIrreducibleTuple_genTuple (h : IsStandardSurfaceGenerators a b)
    (ρ : IrreducibleSUTwoRep π) : IsIrreducibleTuple (genTuple a b ρ.1) := by
  intro X hX hcomm
  have hfix : adjointCoboundary ρ.1 X = 0 := by
    refine (isAdjointCocycle_adjointCoboundary X).ext_of_surjective (f := generatorMap a b)
      h.surjective_generatorMap (fun x y => by simp [adjointMap_zero]) fun p => ?_
    rw [adjointCoboundary, adjointMap, Pi.zero_apply,
      show (ρ.1 (generatorMap a b (FreeGroup.of p)) : Matrix (Fin 2) (Fin 2) ℂ) * X =
        X * (ρ.1 (generatorMap a b (FreeGroup.of p)) : Matrix (Fin 2) (Fin 2) ℂ) from (hcomm
            p).symm,
      mul_assoc, self_mul_star_suTwo, mul_one, sub_self]
  exact hX.eq_zero_of_fixed ρ fun x => sub_eq_zero.1 (congrFun hfix x)

/-- A homomorphism with a tuple without common centraliser but the scalars is irreducible. -/
theorem isIrreducible_of_isIrreducibleTuple {ρ : π →* specialUnitaryGroup (Fin 2) ℂ}
    (h : IsIrreducibleTuple (genTuple a b ρ)) : IsIrreducible (suTwoToSLTwo.comp ρ) := by
  refine (isIrreducible_iff_exists_not_commute ρ).2 ?_
  by_contra hne
  push Not at hne
  have hscal : ∀ p, ofCoords (toCoords (genTuple a b ρ p : Matrix (Fin 2) (Fin 2) ℂ)) = 0 :=
    fun p => h _ (isSUTwoMatrix_ofCoords _) fun q => by
      have e : (genTuple a b ρ p : Matrix (Fin 2) (Fin 2) ℂ) *
          (genTuple a b ρ q : Matrix (Fin 2) (Fin 2) ℂ) =
          (genTuple a b ρ q : Matrix (Fin 2) (Fin 2) ℂ) *
            (genTuple a b ρ p : Matrix (Fin 2) (Fin 2) ℂ) := congrArg Subtype.val (hne _ _)
      rw [suTwo_eq_re_add (genTuple a b ρ p)] at e
      simpa [add_mul, mul_add] using e
  have hbad := h (ofCoords (Pi.single 0 1)) (isSUTwoMatrix_ofCoords _) fun p => by
    rw [suTwo_eq_re_add (genTuple a b ρ p), hscal p]
    simp
  have := congrFun (congrArg toCoords hbad) 0
  simp at this

/-- The sum of velocities in coordinate directions is the velocity in the combined direction. -/
theorem velocityAt_sum {m : ℕ} (φ : (Fin m → ℝ) → π →* specialUnitaryGroup (Fin 2) ℂ)
    (t c : Fin m → ℝ) (x : π) :
    ∑ k, c k • velocityAt φ t (Pi.single k 1) x = velocityAt φ t c x := by
  conv_rhs => rw [pi_eq_sum_univ' c]
  simp [velocityAt, map_sum, Finset.sum_mul]

/-- A cocycle killing the relator is a kernel velocity of the equations plus a coboundary. -/
theorem exists_tangent_add_coboundary {A : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ}
    (hA : IsIrreducibleTuple A) (hW : FreeGroup.lift A (SurfaceWord.orientableWord g) = 1)
    {u : FreeGroup (Fin g × Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : IsAdjointCocycle (FreeGroup.lift A) u) (hsu : ∀ z, IsSUTwoMatrix (u z))
    (huW : u (SurfaceWord.orientableWord g) = 0) :
    ∃ e r, fderiv ℝ (chartEquations A) 0 e = 0 ∧
      ∀ z, u z = velocityAt (deformation A) 0 e z +
        adjointCoboundary (FreeGroup.lift A) (ofCoords r) z := by
  set dG := fderiv ℝ (chartEquations A) 0 with hdG
  set e₁ : Fin g × Fin 2 → Fin 3 → ℝ := fun p => toCoords (u (FreeGroup.of p))
  have hv₁ : velocityAt (deformation A) 0 e₁ = u := velocityAt_deformation_eq hu hsu
  obtain ⟨r, hr⟩ := (LinearMap.injective_iff_surjective
    (f := (orbitSlice A (tupleCoe A) 1).toLinearMap)).1
    (injective_orbitSlice_self hA (.inl rfl)) (-(dG e₁).2)
  set Y := adjointCoboundary (FreeGroup.lift A) (ofCoords r) with hY
  have hYsu : ∀ q, IsSUTwoMatrix (Y q) := fun q =>
    ((isSUTwoMatrix_ofCoords r).adjointMap q).sub (isSUTwoMatrix_ofCoords r)
  set e₂ : Fin g × Fin 2 → Fin 3 → ℝ := fun p => toCoords (Y (FreeGroup.of p))
  have hv₂ : velocityAt (deformation A) 0 e₂ = Y :=
    velocityAt_deformation_eq (isAdjointCocycle_adjointCoboundary _) hYsu
  have h2 : dG e₂ = dG e₁ := by
    refine Prod.ext ?_ ?_
    · rw [hdG, fderiv_chartEquations_zero hW, fderiv_chartEquations_zero hW, hv₁, hv₂, huW, hY,
        adjointCoboundary, adjointMap, hW]
      simp
    · have e2 : (dG e₂).2 = -orbitSlice A (tupleCoe A) 1 r := by
        rw [hdG, fderiv_chartEquations_zero hW, orbitSlice_apply, ← map_neg]
        show sliceMap A _ = _
        congr 1
        funext p
        rw [(hYsu _).ofCoords_toCoords, hY, adjointCoboundary, adjointMap, FreeGroup.lift_apply_of,
          sub_mul, mul_assoc, star_mul_self_suTwo]
        simp [tupleCoe]
      rw [e2]
      exact neg_eq_iff_eq_neg.2 hr
  refine ⟨e₁ - e₂, r, by rw [map_sub, h2, sub_self], fun z => ?_⟩
  have hlin : velocityAt (deformation A) 0 (e₁ - e₂) z =
      velocityAt (deformation A) 0 e₁ z - velocityAt (deformation A) 0 e₂ z := by
    simp [velocityAt, sub_mul]
  rw [hlin, congrFun hv₁ z, congrFun hv₂ z, hY, sub_add_cancel]

/-- A parametrisation around `ρ₀` by the slice: its velocities are independent modulo
coboundaries, span at the centre, and its classes fill neighbourhoods of the class of `ρ₀`. -/
structure IsSliceChart (ρ₀ : IrreducibleSUTwoRep π) (U : Set (Fin (6 * g - 6) → ℝ))
    (φ : (Fin (6 * g - 6) → ℝ) → IrreducibleSUTwoRep π) : Prop where
  /-- It is a parametrisation. -/
  param : IsClassParametrisation U φ
  /-- The centre is in the domain. -/
  zero_mem : 0 ∈ U
  /-- The centre goes to `ρ₀`. -/
  apply_zero : φ 0 = ρ₀
  /-- Velocities are independent modulo coboundaries. -/
  independent : ∀ t ∈ U, ∀ (c : Fin (6 * g - 6) → ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ),
    IsSUTwoMatrix X →
      (∀ x, ∑ k, c k • velocityCocycle φ t k x = adjointCoboundary (φ t).1 X x) → c = 0
  /-- At the centre velocities and coboundaries span the cocycles. -/
  spans : ∀ u, IsAdjointCocycle ρ₀.1 u → (∀ x, IsSUTwoMatrix (u x)) →
    ∃ (c : Fin (6 * g - 6) → ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ),
      ∀ x, u x = ∑ k, c k • velocityCocycle φ 0 k x + adjointCoboundary ρ₀.1 X x
  /-- Neighbourhoods of the centre have neighbourhoods of the class as images. -/
  image_mem_nhds : ∀ N ∈ 𝓝 (0 : Fin (6 * g - 6) → ℝ),
    (fun t => SUTwoCharacterSpace.mk (φ t)) '' N ∈ 𝓝 (SUTwoCharacterSpace.mk ρ₀)

/-- Every irreducible representation of a surface group is the centre of a slice chart. -/
theorem exists_isSliceChart (h : IsStandardSurfaceGenerators a b) (ρ₀ : IrreducibleSUTwoRep π) :
    ∃ U φ, IsSliceChart (g := g) ρ₀ U φ := by
  classical
  set A := genTuple a b ρ₀.1 with hAdef
  set f := generatorMap a b with hfdef
  have hA : IsIrreducibleTuple A := isIrreducibleTuple_genTuple h ρ₀
  have hW := genTuple_relator h ρ₀.1
  obtain ⟨U, sol, hs⟩ := exists_isSliceSolution hA hW
  have hdesc : ∀ t ∈ U, f.ker ≤ (deformation A (sol t)).ker := fun t ht => by
    rw [hfdef, generatorMap, h.ker_eq]
    refine Subgroup.normalClosure_le_normal ?_
    rintro z rfl
    exact MonoidHom.mem_ker.2 (hs.relator t ht)
  let ψ : ∀ t ∈ U, π →* specialUnitaryGroup (Fin 2) ℂ := fun t ht =>
    f.liftOfSurjective h.surjective_generatorMap ⟨deformation A (sol t), hdesc t ht⟩
  have hψ : ∀ t (ht : t ∈ U) z, ψ t ht (f z) = deformation A (sol t) z := fun t ht z =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ z
  have hirr : ∀ t (ht : t ∈ U), IsIrreducible (suTwoToSLTwo.comp (ψ t ht)) := fun t ht => by
    refine isIrreducible_of_isIrreducibleTuple (a := a) (b := b) ?_
    convert hs.irreducible t ht using 1
    exact funext fun p => hψ t ht _
  let φ : (Fin (6 * g - 6) → ℝ) → IrreducibleSUTwoRep π := fun t =>
    if ht : t ∈ U then ⟨ψ t ht, hirr t ht⟩ else ρ₀
  have hφ : ∀ t ∈ U, ∀ z, (φ t).1 (f z) = deformation A (sol t) z := fun t ht z => by
    rw [show φ t = ⟨ψ t ht, hirr t ht⟩ from dif_pos ht]
    exact hψ t ht z
  have hφev : ∀ t ∈ U, ∀ z, (fun s => ((φ s).1 (f z) : Matrix (Fin 2) (Fin 2) ℂ)) =ᶠ[𝓝 t]
      fun s => (deformation A (sol s) z : Matrix (Fin 2) (Fin 2) ℂ) := fun t ht z => by
    filter_upwards [hs.isOpen.mem_nhds ht] with s hs' using by rw [hφ s hs' z]
  have hφc : ∀ t ∈ U, ∀ x, ContDiffAt ℝ ∞
      (fun s => ((φ s).1 x : Matrix (Fin 2) (Fin 2) ℂ)) t := fun t ht x => by
    obtain ⟨z, rfl⟩ := h.surjective_generatorMap x
    exact ((contDiffAt_deformation A (hs.mem_ball t ht) z).comp t
      (hs.contDiffAt t ht)).congr_of_eventuallyEq (hφev t ht z)
  have hvel : ∀ t ∈ U, ∀ (c : Fin (6 * g - 6) → ℝ) z,
      ∑ k, c k • velocityCocycle φ t k (f z) =
        velocityAt (deformation A) (sol t) (fderiv ℝ sol t c) z := fun t ht c z => by
    have hd : ∀ x i j, DifferentiableAt ℝ
        (fun s => ((φ s).1 x : Matrix (Fin 2) (Fin 2) ℂ) i j) t := fun x i j =>
      (contDiffAt_matrix_iff.1 (hφc t ht x) i j).differentiableAt (by simp)
    simp only [velocityCocycle_eq hd]
    rw [velocityAt_sum, velocityAt, velocityAt, hφ t ht z, (hφev t ht z).fderiv_eq]
    congr 1
    exact DFunLike.congr_fun
      (((contDiffAt_deformation A (hs.mem_ball t ht) z).differentiableAt
        (by simp)).hasFDerivAt.comp t
          ((hs.contDiffAt t ht).differentiableAt (by simp)).hasFDerivAt).fderiv c
  refine ⟨U, φ, ⟨hs.isOpen, fun x i j t ht =>
    (contDiffAt_matrix_iff.1 (hφc t ht x) i j).contDiffWithinAt, ?_⟩, hs.zero_mem, ?_, ?_, ?_, ?_⟩
  · intro t₁ h₁ t₂ h₂ he
    obtain ⟨k, hk⟩ := mk_eq_mk_iff.1 he
    exact hs.eq_of_conj t₁ h₁ t₂ h₂ k fun p => by
      rw [← hφ t₁ h₁, ← hφ t₂ h₂, hk]; group
  · refine Subtype.ext (MonoidHom.ext fun x => ?_)
    obtain ⟨z, rfl⟩ := h.surjective_generatorMap x
    rw [hφ 0 hs.zero_mem, hs.sol_zero, deformation_zero, lift_genTuple]
    rfl
  · intro t ht c X hX hc
    refine hs.independent t ht c X hX fun p => ?_
    rw [← hvel t ht c, hc, adjointCoboundary, adjointCoboundary, adjointMap, adjointMap, hφ t ht]
  · intro u hu hsu
    have hu' : IsAdjointCocycle (FreeGroup.lift A) (fun z => u (f z)) := fun p q => by
      show u (f (p * q)) = _
      rw [map_mul, hu, hAdef, lift_genTuple]
      rfl
    obtain ⟨e, r, he, hur⟩ := exists_tangent_add_coboundary hA hW hu' (fun z => hsu _)
      (by show u (f _) = 0; rw [hfdef, h.generatorMap_relator, hu.map_one])
    obtain ⟨c, hc⟩ := hs.tangent e he
    refine ⟨c, ofCoords r, fun x => ?_⟩
    obtain ⟨z, rfl⟩ := h.surjective_generatorMap x
    rw [← hfdef, hvel 0 hs.zero_mem c z, hc, hs.sol_zero]
    refine (hur z).trans ?_
    rw [adjointCoboundary, adjointCoboundary, adjointMap, adjointMap, hAdef, lift_genTuple]
    rfl
  · intro N hN
    obtain ⟨V, hV, hVo, hAV⟩ := mem_nhds_iff.1 (hs.fill N hN)
    have hgt : Continuous fun σ : IrreducibleSUTwoRep π => genTuple a b σ.1 :=
      continuous_pi fun p => continuous_irreducible_eval _
    refine Filter.mem_of_superset ((isOpenMap_mk _ (hVo.preimage hgt)).mem_nhds
      ⟨ρ₀, hAV, rfl⟩) ?_
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨k, t, ht, htk⟩ := hV hσ (genTuple_relator h σ.1)
    refine ⟨t, ht.1, (mk_eq_mk_iff.2 ⟨k⁻¹, fun x => ?_⟩)⟩
    obtain ⟨z, rfl⟩ := h.surjective_generatorMap x
    have e : (FreeGroup.lift fun p => k * genTuple a b σ.1 p * k⁻¹) = (conjRep k σ).1.comp f :=
      FreeGroup.ext_hom _ _ fun p => by rw [FreeGroup.lift_apply_of]; rfl
    rw [hφ _ ht.2, htk, e]
    show σ.1 (f z) = k⁻¹ * (k * σ.1 (f z) * k⁻¹) * k⁻¹⁻¹
    group

end Canon.CharacterVariety

end
