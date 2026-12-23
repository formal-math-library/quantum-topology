import Canon.Lemmas.SatakeTheory.DeRhamLine.OperatorConnection

/-!
# The endomorphism `t ⊗ 1 - 1 ⊗ X` of a base change

Let `X` be an endomorphism of a complex `N` over the ground ring, and `R` an algebra with the powers
of an element `t` as a basis.  The endomorphism `t ⊗ 1 - 1 ⊗ X` of the base change of `N` to `R` is
injective, and every element of the base change is the sum of a constant and an element of its
image.

## Main definitions and results

* `SatakeTheory.DeRhamLine.constants R N`: the constants in the base change;
* `SatakeTheory.DeRhamLine.exists_eq_constants_add`: an element is a constant plus one of the image;
* `SatakeTheory.DeRhamLine.coordinateSub_injective`: the endomorphism is injective.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ConnectionModule SatakeTheory.ConnectionModule

namespace SatakeTheory.DeRhamLine

variable {k : Type u} [CommRing k]

/-- Maps of dg modules are linear. -/
theorem map_smul_apply {A : DGAlgCat.{u} k} {M N : DGModule A} (f : M ⟶ N) (a : A.carrier)
    (x : M.carrier) : f.toLinearMap (a • x) = a • f.toLinearMap x :=
  f.toLinearMap.map_smul a x

variable {R : CommDGAlgCat.{u} k} {δ : DGDerivation R}

section Constants

variable (R) (N : SemifreeModule (groundAlgebra k).obj)

/-- The constants in a base change. -/
def constants : N.toDGModule.carrier →+ (extended R N).carrier :=
  N.toBaseChange (unitMap R).hom

variable {R N}

theorem constants_mem {n : ℤ} {v : N.toDGModule.carrier} (hv : v ∈ N.toDGModule.deg n) :
    constants R N v ∈ (extended R N).deg n :=
  N.toBaseChange_mem (unitMap R).hom hv

theorem constants_d (v : N.toDGModule.carrier) :
    constants R N (N.toDGModule.d v) = (extended R N).d (constants R N v) :=
  N.toBaseChange_d (unitMap R).hom v

theorem constants_smul (c : k) (v : N.basis →₀ k) :
    constants R N (c • v : N.basis →₀ k) = algebraMap k R.obj.carrier c • constants R N v :=
  N.toBaseChange_smul (unitMap R).hom c v

/-- Additive maps out of a base change that agree on the multiples of the constants. -/
theorem extended_addHom_ext {G : Type u} [AddCommGroup G] {f g : (extended R N).carrier →+ G}
    (h : ∀ (v : N.toDGModule.carrier) (r : R.obj.carrier),
      f (r • constants R N v) = g (r • constants R N v)) : f = g :=
  SemifreeModule.addHom_ext_gen fun b r =>
    SemifreeModule.toBaseChange_gen (unitMap R).hom b ▸ h (N.gen b).val r

theorem coefficientDel_constants (v : N.toDGModule.carrier) :
    coefficientDel δ N (constants R N v) = 0 :=
  coefficientDel_toBaseChange δ v

theorem extendedHom_constants {N' : SemifreeModule (groundAlgebra k).obj}
    (f : N.toDGModule ⟶ N'.toDGModule) (v : N.toDGModule.carrier) :
    (extendedHom R f).toLinearMap (constants R N v) = constants R N' (f.toLinearMap v) :=
  SemifreeModule.baseChangeHom_toBaseChange (unitMap R).hom f v

end Constants

variable {t : R.obj.carrier} (ht : DGDerivation.IsCoordinate δ t)
  {N : SemifreeModule (groundAlgebra k).obj}
  (X : N.toDGModule ⟶ N.toDGModule)

/-- The sums of a constant and an element of the image of `t ⊗ 1 - 1 ⊗ X`, in one degree. -/
def constantsSupImage (n : ℤ) : AddSubgroup (extended R N).carrier :=
  (N.toDGModule.deg n).map (constants R N) ⊔
    ((extended R N).deg n).map (coordinateSub ht X).toLinearMap.toAddMonoidHom

variable {ht X}

theorem constants_mem_constantsSupImage {n : ℤ} {v : N.toDGModule.carrier}
    (hv : v ∈ N.toDGModule.deg n) : constants R N v ∈ constantsSupImage ht X n :=
  AddSubgroup.mem_sup_left ⟨v, hv, rfl⟩

theorem coordinateSub_mem_constantsSupImage {n : ℤ} {u : (extended R N).carrier}
    (hu : u ∈ (extended R N).deg n) :
    (coordinateSub ht X).toLinearMap u ∈ constantsSupImage ht X n :=
  AddSubgroup.mem_sup_right ⟨u, hu, rfl⟩

theorem smul_mem_constantsSupImage {n : ℤ} {u : (extended R N).carrier}
    (hu : u ∈ constantsSupImage ht X n) : t • u ∈ constantsSupImage ht X n := by
  obtain ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hu
  have h₁ : t • constants R N v = constants R N (X.toLinearMap v) +
      (coordinateSub ht X).toLinearMap (constants R N v) := by
    rw [coordinateSub_apply, extendedHom_constants, add_sub_cancel]
  have h₂ : t • (coordinateSub ht X).toLinearMap w = (coordinateSub ht X).toLinearMap (t • w) :=
    ((coordinateSub ht X).toLinearMap.map_smul t w).symm
  rw [smul_add, h₁]
  refine add_mem (add_mem (constants_mem_constantsSupImage (X.map_mem hv))
    (coordinateSub_mem_constantsSupImage (constants_mem hv))) ?_
  refine h₂ ▸ coordinateSub_mem_constantsSupImage ?_
  have := (extended R N).smul_mem ht.mem hw
  rwa [zero_add] at this

section Basis

variable (b : Module.Basis ℕ k R.obj.carrier) (hb : ∀ m, b m = t ^ m)

include hb

/-- A multiple of a constant is a constant plus an element of the image. -/
theorem smul_constants_mem {n : ℤ} (r : R.obj.carrier) {v : N.toDGModule.carrier}
    (hv : v ∈ N.toDGModule.deg n) : r • constants R N v ∈ constantsSupImage ht X n := by
  induction b.mem_span r using Submodule.span_induction generalizing v with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    rw [hb]
    induction m with
    | zero =>
      rw [pow_zero, one_smul]
      exact constants_mem_constantsSupImage hv
    | succ m ih =>
      rw [pow_succ', mul_smul]
      exact smul_mem_constantsSupImage ih
  | zero =>
    rw [zero_smul]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [add_smul]
    exact add_mem (hx hv) (hy hv)
  | smul c x _ hx =>
    have hc : (c • x) • constants R N v =
        x • constants R N (c • (show N.basis →₀ k from v) : N.basis →₀ k) := by
      rw [constants_smul, smul_smul, Algebra.smul_def, Algebra.commutes]
    rw [hc]
    exact hx fun i => (groundDeg k _).smul_mem c (hv i)

/-- The algebra is in degree zero. -/
theorem mem_zero_of_basis (h0 : t ∈ R.obj.deg 0) (r : R.obj.carrier) : r ∈ R.obj.deg 0 := by
  refine Submodule.span_le.2 ?_ (b.mem_span r)
  rintro _ ⟨n, rfl⟩
  simpa [hb] using SetLike.pow_mem_graded n h0

/-- **An element of the base change is a constant plus an element of the image** of
`t ⊗ 1 - 1 ⊗ X`. -/
theorem exists_eq_constants_add {n : ℤ} {u : (extended R N).carrier}
    (hu : u ∈ (extended R N).deg n) : ∃ v ∈ N.toDGModule.deg n, ∃ w ∈ (extended R N).deg n,
      u = constants R N v + (coordinateSub ht X).toLinearMap w := by
  suffices h : u ∈ constantsSupImage ht X n by
    obtain ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, h⟩ := AddSubgroup.mem_sup.1 h
    exact ⟨v, hv, w, hw, h.symm⟩
  let u' : N.basis →₀ R.obj.carrier := u
  have hu' : ∀ i, u' i ∈ R.obj.deg (n - N.degree i) := hu
  have key : ∀ S : AddSubgroup (N.basis →₀ R.obj.carrier),
      (∀ i, Finsupp.single i (u' i) ∈ S) → u' ∈ S := fun S h => by
    rw [← u'.sum_single]
    exact sum_mem fun i _ => h i
  refine key (constantsSupImage ht X n) fun i => ?_
  by_cases hi : u' i = 0
  · rw [hi, Finsupp.single_zero]
    exact zero_mem (constantsSupImage ht X n)
  · have hn : n - N.degree i = 0 := DirectSum.degree_eq_of_mem_mem R.obj.deg (hu' i)
      (mem_zero_of_basis b hb ht.mem _) hi
    have e : Finsupp.single i (u' i) = (u' i • Finsupp.single i 1 : N.basis →₀ R.obj.carrier) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have e' := e.trans (congrArg (u' i • ·)
      (SemifreeModule.toBaseChange_gen (unitMap R).hom i).symm)
    exact Eq.subst (motive := fun w => w ∈ constantsSupImage ht X n) e'.symm
      (smul_constants_mem b hb (u' i) (sub_eq_zero.1 hn ▸ N.gen_mem i))

omit hb

/-- The coefficient of a power of `t` in an element of a base change. -/
def powerCoeff (N : SemifreeModule (groundAlgebra k).obj) (m : ℕ) :
    (extended R N).carrier →+ N.toDGModule.carrier :=
  Finsupp.mapRange.addMonoidHom (b.coord m).toAddMonoidHom

theorem powerCoeff_smul_constants (m : ℕ) (r : R.obj.carrier) (v : N.basis →₀ k) :
    powerCoeff b N m (r • constants R N v) = (b.coord m r • v : N.basis →₀ k) := by
  refine Finsupp.ext fun i => ?_
  change b.coord m (r * algebraMap k R.obj.carrier (v i)) = b.coord m r * v i
  rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem powerCoeff_extendedHom (m : ℕ) (u : (extended R N).carrier) :
    powerCoeff b N m ((extendedHom R X).toLinearMap u) = X.toLinearMap (powerCoeff b N m u) := by
  refine DFunLike.congr_fun (extended_addHom_ext
    (f := (powerCoeff b N m).comp (extendedHom R X).toLinearMap.toAddMonoidHom)
    (g := X.toLinearMap.toAddMonoidHom.comp (powerCoeff b N m)) fun v r => ?_) u
  change powerCoeff b N m ((extendedHom R X).toLinearMap (r • _)) = _
  rw [map_smul, extendedHom_constants]
  exact (powerCoeff_smul_constants b m r _).trans ((map_smul_apply X (b.coord m r) v).symm.trans
    (congrArg X.toLinearMap (powerCoeff_smul_constants b m r v)).symm)

/-- An element of a base change has finitely many coefficients. -/
theorem exists_powerCoeff_eq_zero (u : N.basis →₀ R.obj.carrier) :
    ∃ m₀, ∀ m, m₀ ≤ m → powerCoeff b N m u = 0 := by
  induction u using Finsupp.induction_linear with
  | zero => exact ⟨0, fun m _ => (powerCoeff b N m).map_zero⟩
  | add x y hx hy =>
    obtain ⟨m₁, h₁⟩ := hx
    obtain ⟨m₂, h₂⟩ := hy
    refine ⟨max m₁ m₂, fun m hm => ((powerCoeff b N m).map_add x y).trans ?_⟩
    rw [h₁ m (le_of_max_le_left hm), h₂ m (le_of_max_le_right hm), add_zero]
  | single i r =>
    obtain ⟨m₀, h⟩ := (b.repr r).support.exists_nat_subset_range
    refine ⟨m₀, fun m hm => ?_⟩
    have h' : b.coord m r = 0 := Finsupp.notMem_support_iff.1 fun h'' =>
      hm.not_gt (Finset.mem_range.1 (h h''))
    exact (Finsupp.mapRange_single (hf := map_zero (b.coord m))).trans
      ((congrArg (Finsupp.single i) h').trans (Finsupp.single_zero i))

include hb

/-- **The endomorphism `t ⊗ 1 - 1 ⊗ X` is injective.** -/
theorem coordinateSub_injective : Function.Injective (coordinateSub ht X).toLinearMap := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  have hcoord : ∀ (m : ℕ) (r : R.obj.carrier), b.coord (m + 1) (t * r) = b.coord m r := fun m r =>
    LinearMap.congr_fun (b.ext (f₁ := (b.coord (m + 1)).comp (LinearMap.mulLeft k t))
      (f₂ := b.coord m) fun n => by
        rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, hb, ← pow_succ', ← hb, ← hb]
        simp [Finsupp.single_apply]) r
  have hsmul : ∀ m, powerCoeff b N (m + 1) (t • u) = powerCoeff b N m u := fun m =>
    Finsupp.ext fun i => hcoord m ((show N.basis →₀ R.obj.carrier from u) i)
  have hstep : ∀ m, powerCoeff b N m u = X.toLinearMap (powerCoeff b N (m + 1) u) := fun m => by
    rw [← hsmul, ← powerCoeff_extendedHom]
    exact congrArg (powerCoeff b N (m + 1)) (sub_eq_zero.1 hu)
  obtain ⟨m₀, h₀⟩ := exists_powerCoeff_eq_zero b u
  have hzero : ∀ m, powerCoeff b N m u = 0 := fun m => by
    rcases le_total m₀ m with h | h
    · exact h₀ m h
    · induction h using Nat.decreasingInduction with
      | self => exact h₀ _ le_rfl
      | of_succ m _ ih => rw [hstep, ih, map_zero]
  refine Finsupp.ext fun i => b.ext_elem fun m => ?_
  exact (congrArg (fun v : N.basis →₀ k => v i) (hzero m)).trans (map_zero (b.coord m)).symm

end Basis

end SatakeTheory.DeRhamLine
