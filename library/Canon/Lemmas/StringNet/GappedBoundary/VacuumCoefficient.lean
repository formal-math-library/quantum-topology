/-
The coefficient of the vacuum in a plaquette loop and in a plaquette term.
-/
import Canon.Lemmas.StringNet.GappedBoundary.ColourMatch
import Canon.Lemmas.StringNet.GappedBoundary.LoopColour
import Canon.Lemmas.StringNet.GappedBoundary.VacuumState
import Canon.Lemmas.TensorCat.SphericalDimNeZero

/-!
# The vacuum coefficient of the plaquette terms

* `StringNet.SurfaceLattice.vacuumFun_vacuum`: the vacuum has coefficient one.
* `StringNet.SurfaceLattice.plaquetteLoop_eq_matchOperator`: a loop with the colour of the unit
  object keeps the states whose spins at the plaquette have the labels of their edges.
* `StringNet.SurfaceLattice.plaquetteLoop_unit_vacuum`: it fixes the vacuum.
* `StringNet.SurfaceLattice.vacuumFun_plaquetteLoop_eq_zero`: another simple loop pulled onto
  an edge takes the vacuum away from itself.
* `StringNet.SurfaceLattice.vacuumFun_plaquetteTerm`: the vacuum coefficient of `B_p` is `1 / D²`.
* `StringNet.SurfaceLattice.plaquetteTerm_ne_zero`: so `B_p` is not zero.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet.SurfaceLattice

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat GappedBoundary
open PivotalCategoryB (scalarDim)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [IsModuleCategory k C M] [IsSemisimple M]
  {V W E : Type*} (L : SurfaceLattice V W E) (m₀ : SimpleClass M)
  [Fintype V] [Fintype W] [Fintype E]

omit [IsAlgClosed k] [Fintype V] [Fintype W] [Fintype E] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsFusion k C] in
/-- The unitor has coefficient one in itself. -/
theorem unitorCoeff_unitorSpin (hu : UnitScalar k C) (split : Bool) {a b c : C} (ua : a ≅ 𝟙_ C)
    (ub : b ≅ 𝟙_ C) (uc : c ≅ 𝟙_ C) :
    unitorCoeff hu split ua ub uc (unitorSpin split ua ub uc) = 1 := by
  cases split
  · change mergeCoeff hu ua ub uc (mergeUnitor ua ub uc) = 1
    simp [mergeCoeff, mergeUnitor, scalarMap, endScalar_id k
      (id_ne_zero_of_bijective_algebraMap hu)]
  · change splitCoeff hu ua ub uc (splitUnitor ua ub uc) = 1
    simp [splitCoeff, splitUnitor, scalarMap, endScalar_id k
      (id_ne_zero_of_bijective_algebraMap hu)]

omit [IsAlgClosed k] [Fintype V] [Fintype W] [Fintype E] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion k C] [IsModuleCategory k C M] [IsSemisimple M] in
/-- The boundary unitor has coefficient one in itself. -/
theorem unitorBoundaryCoeff_unitorBoundarySpin {y : M}
    (hy : Function.Bijective (algebraMap k (End y))) (split : Bool) {x : C} (ux : x ≅ 𝟙_ C) :
    unitorBoundaryCoeff hy split ux (Iso.refl y) (Iso.refl y) (unitorBoundarySpin y split ux) =
      1 := by
  cases split
  · change inCoeff hy ux (Iso.refl y) (Iso.refl y) (ux.hom ⊵ₗ y ≫ (λₗ[C] y).hom) = 1
    simp [inCoeff, scalarMap, actionHom_def, ← comp_actionHomLeft_assoc,
      endScalar_id k (id_ne_zero_of_bijective_algebraMap hy)]
  · change outCoeff hy ux (Iso.refl y) (Iso.refl y) ((λₗ[C] y).inv ≫ ux.inv ⊵ₗ y) = 1
    simp [outCoeff, scalarMap, actionHom_def, ← comp_actionHomLeft_assoc,
      endScalar_id k (id_ne_zero_of_bijective_algebraMap hy)]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
  [IsSemisimple M] in
/-- The vacuum has coefficient one. -/
theorem vacuumFun_vacuum : vacuumFun k C L m₀ (vacuum k C L m₀) = 1 := by
  classical
  have h := vacuumFun_siteMap (k := k) (C := C) L m₀ 1 1 1 1
  have h1 : L.siteMap k C M 1 1 1 1 = 1 := by
    simp only [siteMap, Pi.one_def, PiTensorProduct.map_one, TensorProduct.map_one]
    rfl
  rw [h1, Module.End.one_apply] at h
  rw [h]
  simp only [Pi.one_apply, Module.End.one_apply, Pi.single_eq_same, Finset.prod_const_one, one_mul]
  refine (congrArg₂ (· * ·) (Finset.prod_eq_one fun v _ => ?_)
    (Finset.prod_eq_one fun w _ => ?_)).trans (one_mul 1)
  · exact unitorCoeff_unitorSpin _ _ _ _ _
  · exact unitorBoundaryCoeff_unitorBoundarySpin _ _ _

open scoped TensorProduct in
omit [IsAlgClosed k] in
/-- A pure tensor over four families, of which maps fix every factor, is fixed. -/
theorem map_tprod_of_fixed {ι₁ ι₂ ι₃ ι₄ : Type*} {U₁ : ι₁ → Type*} {U₂ : ι₂ → Type*}
    {U₃ : ι₃ → Type*} {U₄ : ι₄ → Type*}
    [∀ i, AddCommGroup (U₁ i)] [∀ i, Module k (U₁ i)] [∀ i, AddCommGroup (U₂ i)]
    [∀ i, Module k (U₂ i)] [∀ i, AddCommGroup (U₃ i)] [∀ i, Module k (U₃ i)]
    [∀ i, AddCommGroup (U₄ i)] [∀ i, Module k (U₄ i)] {g₁ : ∀ i, U₁ i →ₗ[k] U₁ i}
    {g₂ : ∀ i, U₂ i →ₗ[k] U₂ i} {g₃ : ∀ i, U₃ i →ₗ[k] U₃ i} {g₄ : ∀ i, U₄ i →ₗ[k] U₄ i}
    {x₁ : ∀ i, U₁ i} {x₂ : ∀ i, U₂ i} {x₃ : ∀ i, U₃ i} {x₄ : ∀ i, U₄ i}
    (h₁ : ∀ i, g₁ i (x₁ i) = x₁ i) (h₂ : ∀ i, g₂ i (x₂ i) = x₂ i)
    (h₃ : ∀ i, g₃ i (x₃ i) = x₃ i) (h₄ : ∀ i, g₄ i (x₄ i) = x₄ i) :
    TensorProduct.map (TensorProduct.map (PiTensorProduct.map g₁) (PiTensorProduct.map g₂))
        (TensorProduct.map (PiTensorProduct.map g₃) (PiTensorProduct.map g₄))
        ((PiTensorProduct.tprod k x₁ ⊗ₜ PiTensorProduct.tprod k x₂) ⊗ₜ
          (PiTensorProduct.tprod k x₃ ⊗ₜ PiTensorProduct.tprod k x₄)) =
      (PiTensorProduct.tprod k x₁ ⊗ₜ PiTensorProduct.tprod k x₂) ⊗ₜ
        (PiTensorProduct.tprod k x₃ ⊗ₜ PiTensorProduct.tprod k x₄) := by
  simp [h₁, h₂, h₃, h₄]

open scoped TensorProduct in
omit [IsAlgClosed k] in
/-- A pure tensor over four families, of which maps kill a factor of the first pair, is killed. -/
theorem map_tprod_eq_zero {ι₁ ι₂ ι₃ ι₄ : Type*} {U₁ : ι₁ → Type*} {U₂ : ι₂ → Type*}
    {U₃ : ι₃ → Type*} {U₄ : ι₄ → Type*}
    [∀ i, AddCommGroup (U₁ i)] [∀ i, Module k (U₁ i)] [∀ i, AddCommGroup (U₂ i)]
    [∀ i, Module k (U₂ i)] [∀ i, AddCommGroup (U₃ i)] [∀ i, Module k (U₃ i)]
    [∀ i, AddCommGroup (U₄ i)] [∀ i, Module k (U₄ i)] {g₁ : ∀ i, U₁ i →ₗ[k] U₁ i}
    {g₂ : ∀ i, U₂ i →ₗ[k] U₂ i} (g₃ : ∀ i, U₃ i →ₗ[k] U₃ i) (g₄ : ∀ i, U₄ i →ₗ[k] U₄ i)
    {x₁ : ∀ i, U₁ i} {x₂ : ∀ i, U₂ i} (x₃ : ∀ i, U₃ i) (x₄ : ∀ i, U₄ i)
    (h : (∃ i, g₁ i (x₁ i) = 0) ∨ ∃ i, g₂ i (x₂ i) = 0) :
    TensorProduct.map (TensorProduct.map (PiTensorProduct.map g₁) (PiTensorProduct.map g₂))
        (TensorProduct.map (PiTensorProduct.map g₃) (PiTensorProduct.map g₄))
        ((PiTensorProduct.tprod k x₁ ⊗ₜ PiTensorProduct.tprod k x₂) ⊗ₜ
          (PiTensorProduct.tprod k x₃ ⊗ₜ PiTensorProduct.tprod k x₄)) = 0 := by
  obtain ⟨i, hi⟩ | ⟨i, hi⟩ := h
  · simp [(PiTensorProduct.tprod k).map_coord_zero (m := fun j => g₁ j (x₁ j)) i hi]
  · simp [(PiTensorProduct.tprod k).map_coord_zero (m := fun j => g₂ j (x₂ j)) i hi]

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass M)] [DecidableEq E] [DecidableEq W]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsModuleCategory k C M] [IsSemisimple M] [Fintype V] in
/-- Keeping matched spins fixes the vacuum. -/
theorem matchOperator_vacuum (act : V → Prop) (actB : W → Prop) :
    L.matchOperator k C M act actB (vacuum k C L m₀) = vacuum k C L m₀ := by
  classical
  rw [matchOperator, LinearMap.sum_apply, Finset.sum_eq_single (vacuumLabels k C m₀)]
  · refine map_tprod_of_fixed (fun e => ?_) (fun w => ?_) (fun v => ?_) fun w => ?_
    · simp [relabel]
    · simp [relabel]
    · split_ifs <;> simp
    · split_ifs <;> simp
  · intro l _ hl
    refine map_tprod_eq_zero _ _ _ _ ?_
    by_cases h : l.1 = fun _ => SimpleClass.unit k C
    · obtain ⟨w, hw⟩ := Function.ne_iff.1 fun h' : l.2 = fun _ => m₀ => hl (Prod.ext h h')
      exact .inr ⟨w, by simp [relabel, hw]⟩
    · obtain ⟨e, he⟩ := Function.ne_iff.1 h
      exact .inl ⟨e, by simp [relabel, he]⟩
  · exact fun h => absurd (Finset.mem_univ _) h

omit [Fintype V] in
/-- A loop with the colour of the unit object keeps the matched spins around its plaquette. -/
theorem plaquetteLoop_eq_matchOperator (p : L.Plaquette) {X : C} (u : X ≅ 𝟙_ C) :
    L.plaquetteLoop k C M p X =
      L.matchOperator k C M (L.OnPlaquette p) (L.BoundaryOnPlaquette p) := by
  classical
  rw [plaquetteLoop_eq_colourOperator, ← colourOperator_one]
  refine colourOperator_congr ?_ (fun _ _ => rfl) fun q => ?_
  · rintro q (⟨v, hv, hq⟩ | ⟨w, hw, hq⟩) <;> refine Function.update_of_ne ?_ _ _ <;> rintro rfl
    exacts [hv hq, hw hq]
  · by_cases h : q = p
    · subst h
      rw [Function.update_self]
      exact ⟨u⟩
    · rw [Function.update_of_ne h]
      exact ⟨Iso.refl _⟩

omit [Fintype V] in
/-- The loop of the unit class fixes the vacuum. -/
theorem plaquetteLoop_unit_vacuum (p : L.Plaquette) :
    L.plaquetteLoop k C M p (SimpleClass.unit k C).out (vacuum k C L m₀) = vacuum k C L m₀ := by
  rw [plaquetteLoop_eq_matchOperator L p (unitOutIso (k := k)), matchOperator_vacuum]

/-- A simple loop other than the unit, pulled onto an edge on the left, has coefficient zero
between vacua. -/
theorem vacuumFun_plaquetteLoop_eq_zero {p : L.Plaquette} {e : E} (he : L.edgePos p e = .left)
    {i : SimpleClass C} (hi : i ≠ SimpleClass.unit k C) :
    vacuumFun k C L m₀ (L.plaquetteLoop k C M p i.out (vacuum k C L m₀)) = 0 := by
  classical
  have : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  have hsub : Subsingleton ((SimpleClass.unit k C).out ⟶ i.out ⊗ (SimpleClass.unit k C).out) := by
    refine subsingleton_of_forall_eq 0 fun f => ?_
    let r := whiskerLeftIso i.out (unitOutIso (k := k) (C := C)) ≪≫ ρ_ i.out
    have h : f ≫ r.hom = 0 := SimpleClass.homOrthogonal_out.eq_zero (Ne.symm hi) _
    rw [← cancel_mono r.hom, h, Limits.zero_comp]
  have hempty : IsEmpty (Fin (edgeResolution k i.out (SimpleClass.unit k C)
      (SimpleClass.unit k C) (L.edgePos p e)).length) := by
    rw [he]
    exact (finCongr (List.length_ofFn.trans Module.finrank_zero_of_subsingleton)).isEmpty
  unfold plaquetteLoop
  simp only [finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun l' _ =>
    Finset.sum_eq_zero fun r _ => ?_
  rw [vacuumFun_siteMap]
  refine mul_eq_zero_of_left ?_ _
  refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ e) ?_) _
  by_cases h : l.1 e = SimpleClass.unit k C
  · by_cases h' : l'.1 e = SimpleClass.unit k C
    · have r' := r.1 e
      rw [h, h'] at r'
      exact isEmptyElim r'
    · simp [relabel, h, Ne.symm h']
  · simp [relabel, h]

/-- **The vacuum coefficient of a plaquette term** next to the left side of an edge is the
inverse of the sum of the squares of the dimensions. -/
theorem vacuumFun_plaquetteTerm [IsSpherical C] {p : L.Plaquette} {e : E}
    (he : L.edgePos p e = .left) :
    vacuumFun k C L m₀ (L.plaquetteTerm k C M p (vacuum k C L m₀)) =
      (∑ᶠ i : SimpleClass C, scalarDim k i.out ^ 2)⁻¹ := by
  classical
  simp only [plaquetteTerm, finsum_eq_sum_of_fintype, LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul, map_sum, smul_eq_mul]
  refine (congrArg _ (Finset.sum_eq_single (SimpleClass.unit k C) ?_ ?_)).trans ?_
  · exact fun i _ hi => by rw [vacuumFun_plaquetteLoop_eq_zero L m₀ he hi, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h
  · rw [plaquetteLoop_unit_vacuum, vacuumFun_vacuum,
      PivotalCategoryB.scalarDim_eq_of_iso k (unitOutIso (k := k)),
      PivotalCategoryB.scalarDim_unit k IsFusion.unit_end, mul_one, mul_one]

include m₀ in
/-- In characteristic zero a plaquette term next to the left side of an edge is not zero. -/
theorem plaquetteTerm_ne_zero [CharZero k] [IsSpherical C] {p : L.Plaquette} {e : E}
    (he : L.edgePos p e = .left) : L.plaquetteTerm k C M p ≠ 0 := fun h => by
  have h1 := vacuumFun_plaquetteTerm (k := k) (C := C) L m₀ he
  rw [h, LinearMap.zero_apply, map_zero, eq_comm, inv_eq_zero] at h1
  exact PivotalCategoryB.categoryDim_out_ne_zero k (C := C) h1

end StringNet.SurfaceLattice
