import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Vanishing

/-!
# Frames of a cokernel near a point

Let `d` be a linear map to a projective module that becomes surjective with a finite kernel when
finitely many values are added. If `d` is injective at a point with values in a field, then finitely
many vectors are a basis of a complement of its image near the point.

## Main results

* `LinearMap.exists_forall_smul_ker`: a map that is bijective at a point is bijective near it.
* `LinearMap.exists_cokernelFrame`: frames of a cokernel near a point.
* `LinearMap.bijective_baseChange_coprod_iff`: frames after an extension of scalars.
-/

open TensorProduct

variable {R κ : Type*} [CommRing R] [Field κ] [Algebra R κ]

/-- A finite module that vanishes at a point with values in a field vanishes near the point. -/
theorem Module.exists_forall_smul_eq_zero (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] (hM : Subsingleton (κ ⊗[R] M)) :
    ∃ g : R, algebraMap R κ g ≠ 0 ∧ ∀ x : M, g • x = 0 := by
  obtain ⟨p, hp⟩ : ∃ p : PrimeSpectrum R, p.asIdeal = RingHom.ker (algebraMap R κ) :=
    ⟨⟨_, RingHom.ker_isPrime _⟩, rfl⟩
  have hp' {x : R} : algebraMap R κ x ≠ 0 ↔ x ∉ p.asIdeal := by rw [hp, RingHom.mem_ker]
  let : Algebra p.asIdeal.ResidueField κ := (Ideal.ResidueField.lift p.asIdeal (algebraMap R κ)
    hp.le fun x hx ↦ isUnit_iff_ne_zero.2 (hp'.2 hx)).toAlgebra
  have : IsScalarTower R p.asIdeal.ResidueField κ := IsScalarTower.of_algebraMap_eq fun x ↦
    (Ideal.ResidueField.lift_algebraMap ..).symm
  simp only [hp']
  refine Module.exists_notMem_forall_smul_eq_zero p
    ((Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right p.asIdeal.ResidueField κ).1 ?_)
  exact (AlgebraTensorModule.cancelBaseChange R p.asIdeal.ResidueField κ κ M).toEquiv.subsingleton

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A linear map with a finite cokernel that is surjective at a point is surjective near the
point. -/
theorem LinearMap.exists_forall_smul_mem_range {f : M →ₗ[R] N} [Module.Finite R (N ⧸ f.range)]
    (hf : Function.Surjective (f.baseChange κ)) :
    ∃ g : R, algebraMap R κ g ≠ 0 ∧ ∀ y, g • y ∈ f.range := by
  obtain ⟨g, hg, h⟩ := Module.exists_forall_smul_eq_zero (κ := κ) (N ⧸ f.range)
    (subsingleton_of_forall_eq 0 fun z ↦ by
      obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective κ (Submodule.mkQ_surjective f.range) z
      obtain ⟨x, rfl⟩ := hf y
      rw [LinearMap.baseChange_eq_ltensor, ← LinearMap.lTensor_comp_apply,
        LinearMap.range_mkQ_comp, LinearMap.lTensor_zero, LinearMap.zero_apply])
  exact ⟨g, hg, fun y ↦ (Submodule.Quotient.mk_eq_zero _).1 (h (Submodule.Quotient.mk y))⟩

/-- A multiple of the identity of a projective module that takes values in the range of a linear map
factors through the map. -/
theorem LinearMap.exists_comp_eq_smul_id [Module.Projective R N] {f : M →ₗ[R] N} {g : R}
    (h : ∀ y, g • y ∈ f.range) : ∃ s : N →ₗ[R] M, f ∘ₗ s = g • LinearMap.id := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict
    ((g • LinearMap.id).codRestrict f.range h) f.surjective_rangeRestrict
  exact ⟨s, LinearMap.ext fun y ↦ congrArg Subtype.val (LinearMap.congr_fun hs y)⟩

/-- A linear map between finite modules, the second projective, that is bijective at a point is
bijective near the point. -/
theorem LinearMap.exists_forall_smul_ker [Module.Finite R M] [Module.Finite R N]
    [Module.Projective R N] {f : M →ₗ[R] N} (hf : Function.Bijective (f.baseChange κ)) :
    ∃ g : R, algebraMap R κ g ≠ 0 ∧ (∀ y, g • y ∈ f.range) ∧ ∀ x ∈ f.ker, g • x = 0 := by
  obtain ⟨g, hg, h⟩ := exists_forall_smul_mem_range hf.surjective
  obtain ⟨s, hs⟩ := exists_comp_eq_smul_id h
  have hs' (z) : f.baseChange κ (s.baseChange κ z) = algebraMap R κ g • z := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hs, LinearMap.baseChange_smul,
      LinearMap.baseChange_id, algebraMap_smul]
    rfl
  obtain ⟨g', hg', h'⟩ := exists_forall_smul_mem_range (κ := κ) (f := s) fun z ↦
    ⟨(algebraMap R κ g)⁻¹ • f.baseChange κ z, hf.injective (by
      rw [map_smul, map_smul, hs', smul_smul, inv_mul_cancel₀ hg, one_smul])⟩
  refine ⟨g * g', by simp [hg, hg'], fun y ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (h y)
  · obtain ⟨y, hy⟩ := h' x
    have hy' : g • y = 0 := by
      have := congrArg f hy
      rwa [map_smul, LinearMap.mem_ker.1 hx, smul_zero, ← LinearMap.comp_apply, hs] at this
    rw [mul_smul, ← hy, ← map_smul, hy', map_zero]

/-- A linear map to a projective module that is bijective up to multiples by `g` becomes bijective
wherever `g` is invertible. -/
theorem LinearMap.bijective_baseChange_of_isUnit [Module.Projective R N] {f : M →ₗ[R] N} {g : R}
    (h : ∀ y, g • y ∈ f.range) (h' : ∀ x ∈ f.ker, g • x = 0) {R' : Type*} [CommRing R']
    [Algebra R R'] (hg : IsUnit (algebraMap R R' g)) : Function.Bijective (f.baseChange R') := by
  obtain ⟨s, hs⟩ := exists_comp_eq_smul_id h
  have hs' : (g • s) ∘ₗ f = (g * g) • LinearMap.id := LinearMap.ext fun x ↦ by
    have := h' (s (f x) - g • x) (by
      rw [LinearMap.mem_ker, map_sub, map_smul, ← LinearMap.comp_apply, hs, smul_apply, id_apply,
        sub_self])
    rw [smul_sub, sub_eq_zero, smul_smul] at this
    exact this
  refine ⟨fun z w hzw ↦ ?_, f.surjective_baseChange_of_isUnit h hg⟩
  have := congrArg ((g • s).baseChange R') hzw
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hs',
    LinearMap.baseChange_smul] at this
  simp only [LinearMap.baseChange_id, LinearMap.smul_apply, LinearMap.id_apply] at this
  rw [algebra_compatible_smul R', algebra_compatible_smul R' (g * g) w] at this
  exact (by simpa using hg.mul hg : IsUnit (algebraMap R R' (g * g))).smul_left_cancel.1 this

/-- Finitely many members of a spanning family are a basis of a complement of a subspace. -/
theorem LinearMap.exists_bijective_coprod {V W ι : Type*} [AddCommGroup V] [Module κ V]
    [AddCommGroup W] [Module κ W] [Finite ι] {f : W →ₗ[κ] V} (hf : Function.Injective f) {v : ι → V}
    (hv : Submodule.span κ (Set.range v) = ⊤) : ∃ (m : ℕ) (j : Fin m → ι),
      Function.Bijective (f.coprod (Fintype.linearCombination κ (v ∘ j))) := by
  obtain ⟨J, j, hj, hs, hl⟩ := exists_linearIndependent' κ (f.range.mkQ ∘ v)
  have := Finite.of_injective j hj
  have := Fintype.ofFinite J
  let e := (Fintype.equivFin J).symm
  have hq (y : Fin (Fintype.card J) → κ) : f.range.mkQ (Fintype.linearCombination κ (v ∘ j ∘ e) y) =
      Fintype.linearCombination κ (f.range.mkQ ∘ v ∘ j ∘ e) y := by
    simp [Fintype.linearCombination_apply]
  refine ⟨_, j ∘ e, (injective_iff_map_eq_zero _).2 fun ⟨x, y⟩ h ↦ ?_, fun w ↦ ?_⟩
  · rw [coprod_apply] at h
    have hy : y = 0 := by
      refine (hl.comp e e.injective).fintypeLinearCombination_injective ?_
      rw [map_zero]
      refine (hq y).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨-x, ?_⟩)
      rw [map_neg, neg_eq_of_add_eq_zero_right h]
    rw [hy, map_zero, add_zero] at h
    exact Prod.ext (hf (h.trans (map_zero f).symm)) hy
  · have hw : f.range.mkQ w ∈ Submodule.span κ (Set.range (f.range.mkQ ∘ v ∘ j ∘ e)) := by
      rw [show Set.range (f.range.mkQ ∘ v ∘ j ∘ e) = Set.range ((f.range.mkQ ∘ v) ∘ j) from
        e.surjective.range_comp ((f.range.mkQ ∘ v) ∘ j), hs, Set.range_comp, ← Submodule.map_span,
        hv]
      exact ⟨w, trivial, rfl⟩
    rw [← Fintype.range_linearCombination] at hw
    obtain ⟨y, hy⟩ := hw
    obtain ⟨x, hx⟩ := (Submodule.Quotient.eq _).1 ((hq y).trans hy)
    exact ⟨(-x, y), by rw [coprod_apply, map_neg, hx, neg_sub, sub_add_cancel]⟩

/-- Bijectivity of a linear map with a family of additional values may be tested along isomorphisms
with an extension of scalars. -/
theorem LinearMap.bijective_baseChange_coprod_iff {R' : Type*} [CommRing R'] [Algebra R R']
    {M' N' : Type*} [AddCommGroup M'] [Module R' M'] [AddCommGroup N'] [Module R' N']
    {f : M →ₗ[R] N} {f' : M' →ₗ[R'] N'} (e : R' ⊗[R] M ≃ₗ[R'] M') (e' : R' ⊗[R] N ≃ₗ[R'] N')
    (h : ∀ z, f' (e z) = e' (f.baseChange R' z)) {m : ℕ} (b : Fin m → N) :
    Function.Bijective ((f.coprod (Fintype.linearCombination R b)).baseChange R') ↔
      Function.Bijective (f'.coprod (Fintype.linearCombination R' fun i ↦ e' (1 ⊗ₜ b i))) := by
  let ε := TensorProduct.prodRight R R' R' M (Fin m → R) ≪≫ₗ
    e.prodCongr (TensorProduct.piScalarRight R R' R' (Fin m))
  have hε (z) : e' ((f.coprod (Fintype.linearCombination R b)).baseChange R' z) =
      f'.coprod (Fintype.linearCombination R' fun i ↦ e' (1 ⊗ₜ b i)) (ε z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul s x =>
      simp only [ε, LinearMap.baseChange_tmul, LinearMap.coprod_apply, TensorProduct.tmul_add,
        map_add, LinearEquiv.trans_apply, TensorProduct.prodRight_tmul, LinearEquiv.prodCongr_apply,
        h]
      simp [Fintype.linearCombination_apply, TensorProduct.tmul_sum, ← map_smul,
        TensorProduct.smul_tmul']
  rw [← Function.Bijective.of_comp_iff _ ε.bijective,
    ← Function.Bijective.of_comp_iff' e'.bijective]
  exact (congrArg Function.Bijective (funext hε)).to_iff

variable {Q : Type*} [AddCommGroup Q] [Module R Q] [Module.Projective R Q]

/-- **Frames of a cokernel near a point**: if a linear map `d` to a projective module becomes
surjective with a finite kernel when finitely many values are added, and is injective at a point,
then finitely many vectors are a basis of a complement of its image near the point. -/
theorem LinearMap.exists_cokernelFrame {d : N →ₗ[R] Q} {a : ℕ} {ψ : (Fin a → R) →ₗ[R] Q}
    (hψ : Function.Surjective (d.coprod ψ)) [Module.Finite R (d.coprod ψ).ker]
    (hd : Function.Injective (d.baseChange κ)) :
    ∃ g : R, algebraMap R κ g ≠ 0 ∧ ∃ (m : ℕ) (b : Fin m → Q),
      (∀ y, g • y ∈ (d.coprod (Fintype.linearCombination R b)).range) ∧
        ∀ x ∈ (d.coprod (Fintype.linearCombination R b)).ker, g • x = 0 := by
  let θ : (d.coprod ψ).ker →ₗ[R] Fin a → R := snd R N (Fin a → R) ∘ₗ (d.coprod ψ).ker.subtype
  obtain ⟨hi, hi'⟩ := ClassicalLanglands.DetCohomology.Lattice.baseChange_ker hψ κ
  have hθ : Function.Injective (θ.baseChange κ) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz ↦ hi ((Eq.trans ?_ (map_zero _).symm))
    have h := hi'.le ⟨z, rfl⟩
    rw [LinearMap.baseChange_comp, comp_apply] at hz
    generalize (d.coprod ψ).ker.subtype.baseChange κ z = u at h hz
    have h₁ : d.baseChange κ ((fst R N (Fin a → R)).baseChange κ u) = 0 := by
      rw [mem_ker, LinearMap.coprod, LinearMap.baseChange_add, add_apply, LinearMap.baseChange_comp,
        LinearMap.baseChange_comp, comp_apply, comp_apply, hz, map_zero, add_zero] at h
      exact h
    have h₂ : u = (inl R N (Fin a → R)).baseChange κ ((fst R N (Fin a → R)).baseChange κ u) +
        (inr R N (Fin a → R)).baseChange κ ((snd R N (Fin a → R)).baseChange κ u) := by
      rw [← comp_apply, ← comp_apply, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
        ← add_apply, ← LinearMap.baseChange_add, ← LinearMap.coprod, coprod_inl_inr,
        LinearMap.baseChange_id, id_apply]
    rw [h₂, hz, hd (h₁.trans (map_zero _).symm), map_zero, map_zero, add_zero]
  have hs : Submodule.span κ
      (Set.range fun i ↦ (1 : κ) ⊗ₜ[R] Pi.single (M := fun _ : Fin a ↦ R) i 1) = ⊤ := by
    rw [← ((Pi.basisFun R (Fin a)).baseChange κ).span_eq]
    exact congrArg (fun v ↦ Submodule.span κ (Set.range v)) (funext fun i ↦ by
      rw [Module.Basis.baseChange_apply, Pi.basisFun_apply])
  obtain ⟨m, j, hj⟩ := exists_bijective_coprod hθ hs
  obtain ⟨g, hg, h, h'⟩ := exists_forall_smul_ker
    ((bijective_baseChange_coprod_iff (.refl κ _) (.refl κ _) (fun _ ↦ rfl) _).2 hj)
  let c : (Fin m → R) →ₗ[R] Fin a → R := Fintype.linearCombination R fun i ↦ Pi.single (j i) 1
  have hc : Fintype.linearCombination R (fun i ↦ ψ (Pi.single (j i) 1)) = ψ ∘ₗ c := by
    ext
    simp [c]
  refine ⟨g, hg, m, fun i ↦ ψ (Pi.single (j i) 1), fun y ↦ ?_, fun ⟨x, y⟩ hx ↦ ?_⟩
  · obtain ⟨⟨x, v⟩, rfl⟩ := hψ y
    obtain ⟨⟨z, w⟩, hz⟩ := h v
    have hz' : d z.1.1 + ψ z.1.2 = 0 := z.2
    replace hz : z.1.2 + c w = g • v := hz
    refine ⟨(g • x - z.1.1, w), ?_⟩
    rw [hc, coprod_apply, coprod_apply, smul_add, ← map_smul ψ, ← hz, map_add, map_sub, map_smul,
      eq_neg_of_add_eq_zero_left hz', comp_apply]
    abel
  · rw [hc] at hx
    have := h' (⟨(x, c y), hx⟩, -y) (by
      change c y + c (-y) = 0
      rw [map_neg, add_neg_cancel])
    exact Prod.ext (congrArg (fun z ↦ z.1.1.1) this) (by
      have := congrArg Prod.snd this
      rwa [Prod.smul_snd, smul_neg, Prod.snd_zero, neg_eq_zero] at this)
