/-
Classes of the base of a fibration on a central extension of its group.
-/
import Canon.Lemmas.StableMappingClass.ExtensionClass.Basic
import Canon.Lemmas.StableMappingClass.FibreIntegral.BaseLinearity
import Canon.Lemmas.StableMappingClass.Kappa.BundleTransport
import Canon.Lemmas.StableMappingClass.Kappa.SignedEuler

/-!
# Classes of the base on a central extension

A class of degree two that vanishes on a central extension by an infinite cyclic group is a
multiple of the class of the extension.  When that class has an invertible value on the fibre of a
homomorphism `p : B →* G`, no class pulled back from `G` is a non-zero multiple of it, and the
pull-back from `G` is injective by the projection formula.  So the classes of degree two of `G`
are seen on the extension.

## Main results

* `StableMappingClass.IsExtensionClass.exists_eq_smul_of_map_eq_zero`: the multiples.
* `StableMappingClass.IsExtensionClass.injective_map_comp`: the injectivity.
-/

universe u

open CategoryTheory groupCohomology

noncomputable section

namespace StableMappingClass

variable {k : Type u} [CommRing k] {A B G : Type u} [Group A] [Group B] [Group G]

/-- **A class that vanishes on a central extension** is a multiple of the class of the
extension. -/
theorem IsExtensionClass.exists_eq_smul_of_map_eq_zero {q : A →* B} {t : A}
    {e y : groupCohomology (Rep.trivial k B k) 2} (he : IsExtensionClass q t e)
    (hy : groupCohomology.map (A := Rep.trivial k B k) (B := Rep.trivial k A k) q
      (𝟙 (Rep.trivial k A k)) 2 y = 0) :
    ∃ c : k, y = c • e := by
  obtain ⟨-, -, -, hk, s, n, z, hs, hfs, hz, rfl⟩ := he
  have hqt : q t = 1 := MonoidHom.mem_ker.1 (hk ▸ Subgroup.mem_zpowers t)
  induction y using groupCohomology_induction_on with
  | h f =>
  obtain ⟨f', hf', hf'x⟩ := map_π q f
  have h0 := hf'.symm.trans hy
  rw [TrivialCup.π_eq_zero_iff, show (ComplexShape.up ℕ).prev 2 = 1 from
    CochainComplex.prev_nat_succ 1] at h0
  obtain ⟨v, hv⟩ := h0
  let m : A → k := fun a => v ![a]
  let F : B → B → k := fun a b => iCocycles (Rep.trivial k B k) 2 f ![a, b]
  have hd : ∀ a b, F (q a) (q b) = m b - m (a * b) + m a := fun a b => by
    have h := congrFun (congrArg (iCocycles (Rep.trivial k A k) 2) hv) ![a, b]
    rw [iCocycles_toCocycles, inhomogeneousCochains.d_def, hf'x] at h
    have h' := d_one_apply (k := k) m ![a, b]
    rw [show (fun y : Fin 1 → A => m (y 0)) = v from
      funext fun y => congrArg v (funext fun i => by fin_cases i; rfl)] at h'
    refine Eq.trans ?_ (h.symm.trans h')
    exact congrArg (iCocycles (Rep.trivial k B k) 2 f) (funext fun i => by fin_cases i <;> rfl)
  -- the function grows by a constant along the kernel
  have ht : ∀ a, m (t * a) = m a + (m t - m 1) := fun a => by
    have h := hd t a
    have h' := hd 1 a
    rw [hqt] at h
    rw [map_one, one_mul] at h'
    linear_combination h - h'
  have hm : ∀ (i : ℤ) a, m (t ^ i * a) = m a + i * (m t - m 1) := fun i a => by
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [add_comm, zpow_one_add, mul_assoc, ht, ih]
      push_cast
      ring
    | pred i ih =>
      have h := ht (t ^ (-(i : ℤ) - 1) * a)
      rw [← mul_assoc, ← zpow_one_add, add_sub_cancel, ih] at h
      push_cast at h ⊢
      linear_combination -h
  refine ⟨-(m t - m 1), ?_⟩
  rw [← map_smul, ← sub_eq_zero, ← map_sub, TrivialCup.π_eq_zero_iff,
    show (ComplexShape.up ℕ).prev 2 = 1 from CochainComplex.prev_nat_succ 1]
  refine ⟨fun y => m (s (y 0)), ?_⟩
  apply (ModuleCat.mono_iff_injective (iCocycles _ 2)).1 inferInstance
  rw [iCocycles_toCocycles, inhomogeneousCochains.d_def, map_sub, map_smul]
  funext x
  refine (d_one_apply (fun b => m (s b)) x).trans ?_
  have h := hd (s (x 0)) (s (x 1))
  rw [hs, hs, hfs, hm] at h
  have hx : x = ![x 0, x 1] := funext fun i => by fin_cases i <;> rfl
  change _ = iCocycles (Rep.trivial k B k) 2 f x - -(m t - m 1) * iCocycles _ 2 z x
  rw [hz, hx]
  change _ = F (x 0) (x 1) - _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -h

/-- **Classes of the base are seen on a central extension** whose class has an invertible value on
the fibre. -/
theorem IsExtensionClass.injective_map_comp {k A B G : Type} [CommRing k] [Group A] [Group B]
    [Group G] {q : A →* B} {t : A} {e : groupCohomology (Rep.trivial k B k) 2}
    (he : IsExtensionClass q t e) {p : B →* G} {T : ∀ n : ℕ, (Fin n → G) → FibreChain k G B (n + 2)}
    (hT : IsTransfer p T) {r : k} (hr : IsUnit r) (hv : IsFibreValue p e (T 0 ![]) r) :
    Function.Injective (groupCohomology.map (A := Rep.trivial k G k) (p.comp q)
      (𝟙 (Rep.trivial k A k)) 2) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨c, hc⟩ := he.exists_eq_smul_of_map_eq_zero ((map_hom_comp q p x).trans hx)
  -- a class of the base has the value zero on the fibre
  have hc0 : c = 0 := by
    obtain ⟨b, -, f, w, hf, -, hw⟩ := hT.exists_isTransferIntegral (n := 0) (c • e)
    have h0 := hT.π_eval_eq_zero_of_map (n := 0) x (hf.trans hc.symm) hw
    rw [TrivialCup.π_eq_zero_iff] at h0
    obtain ⟨y, rfl⟩ := h0
    rw [iCocycles_toCocycles, (inhomogeneousCochains _).shape _ _ (by simp)] at hw
    exact hr.mul_left_eq_zero.1 ((hv.smul c).unique ⟨hT.1 _, f, hf, (hw ![]).symm⟩)
  have hx0 : groupCohomology.map p (𝟙 (Rep.trivial k B k)) 2 x = 0 := by
    rw [hc, hc0, zero_smul]
  -- the projection formula
  obtain ⟨-, f, rfl, hf⟩ := hv
  obtain ⟨w, hw⟩ := exists_cocycle_pullCochain p (hT.transferHom_comm 0) f
  rw [pullCochain_transferHom] at hw
  have h := hT.π_eval_trivialCup x (a := f) (j := 0) (w := w) (f := 0) (c := 0) (congrFun hw)
    ((map_zero _).trans ((congrArg (fun y => trivialCup 2 2 y (π _ 2 f)) hx0).trans
      (LinearMap.map_zero₂ _ _)).symm) fun g => by
      rw [map_zero, map_zero]
      exact (chainEval_zero _).symm
  induction x using groupCohomology_induction_on with
  | h v =>
  rw [map_zero, EilenbergMacLane.trivialCup_π_cocycles] at h
  have e : (cocycleMul v w : cocycles (Rep.trivial k G k) (2 + 0)) = r • v := by
    apply (ModuleCat.mono_iff_injective (iCocycles _ 2)).1 inferInstance
    refine (iCocycles_cocycleMul (p := 2) (q := 0) v w).trans ?_
    rw [map_smul, hw]
    funext x
    change iCocycles (Rep.trivial k G k) 2 v x * chainEval _ (T 0 _) = r * iCocycles _ 2 v x
    rw [← hf, mul_comm, Subsingleton.elim (fun i : Fin 0 => x ⟨2 + i, by omega⟩) ![]]
  rw [e, map_smul] at h
  exact hr.smul_left_cancel.1 (h.symm.trans (smul_zero r).symm)

end StableMappingClass
