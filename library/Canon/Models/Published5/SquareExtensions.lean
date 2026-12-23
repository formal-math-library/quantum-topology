import Canon.Hopf.Dual
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.Comodule.Grothendieck
import Canon.Models.AdditiveGroupHopf
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.Data.Nat.Choose.Central

/-!
# The symmetric and the divided square in characteristic two

Let `V = k²` be a representation of an affine group scheme in characteristic two.  The squares of
the vectors span a copy of the twist `V^(1)` in the symmetric square of `V`, with quotient `Λ² V`,
and the twist is also the quotient of the divided square of `V` by `Λ² V`.

## Main results

* `Published5.extClass_comp_extClass_ne_zero`: a criterion for the product of two extensions of
  modules to be non-zero.
* `Published5.shortExact_symSquare`, `Published5.shortExact_divSquare`: the two extensions.
* `Published5.coeffHom`: the action of `k[ε]` on the representations of the additive group.
-/

noncomputable section

open CategoryTheory Abelian Limits Coalgebra
open scoped TensorProduct

universe u

namespace Published5

section Ext

variable {C : Type*} [Category* C] [Abelian C] [HasExt C] {S : ShortComplex C} (hS : S.ShortExact)

/-- The product of the class of an extension with a further class is not zero if the inclusion of
the extension factors through a projective object. -/
theorem extClass_comp_ne_zero {P : C} [Projective P] {i : S.X₁ ⟶ P} {j : P ⟶ S.X₂}
    (hij : i ≫ j = S.f) {Y : C} {m n : ℕ} {e : Ext S.X₁ Y (n + 1)} (he : e ≠ 0)
    (h : 1 + (n + 1) = m) : hS.extClass.comp e h ≠ 0 := by
  intro h₀
  obtain ⟨x, rfl⟩ := Ext.contravariant_sequence_exact₁ hS Y e h h₀
  refine he ?_
  rw [← hij, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    ((Ext.mk₀ j).comp x (zero_add _)).eq_zero_of_projective, Ext.comp_zero]

/-- The class of an extension vanishes if and only if the extension splits. -/
theorem extClass_eq_zero_iff : hS.extClass = 0 ↔ ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 _ := by
  refine ⟨fun h => ?_, fun ⟨s, hs⟩ => ?_⟩
  · obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ S.X₃ hS (Ext.mk₀ (𝟙 _)) (zero_add 1)
      (by rw [h, Ext.comp_zero])
    obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    exact ⟨s, (Ext.mk₀_bijective _ _).1 (by rw [← hx, Ext.mk₀_comp_mk₀])⟩
  · rw [← Ext.mk₀_id_comp hS.extClass, ← hs, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      hS.comp_extClass, Ext.comp_zero]

end Ext

section Modules

variable {R : Type u} [Ring R]

/-- A criterion for the product of the classes of two extensions `A` and `B` of modules to be
non-zero: the inclusion of `A` factors through the free module of rank one, and a scalar that
vanishes on the ends of `B` does not vanish on `B`. -/
theorem extClass_comp_extClass_ne_zero {L N N' A B : ModuleCat.{u} R} {f : L ⟶ A} {g : A ⟶ N}
    {w : f ≫ g = 0} (hA : (ShortComplex.mk f g w).ShortExact) {f' : N' ⟶ B} {g' : B ⟶ L}
    {w' : f' ≫ g' = 0} (hB : (ShortComplex.mk f' g' w').ShortExact) {a : A} {i : L →ₗ[R] R}
    (ha : ∀ x, i x • a = f.hom x) {r : R} (hL : ∀ x : L, r • x = 0) (hN' : ∀ x : N', r • x = 0)
    {b : B} (hb : r • b ≠ 0) {m : ℕ} (hm : 1 + 1 = m) : hA.extClass.comp hB.extClass hm ≠ 0 := by
  refine extClass_comp_ne_zero hA (n := 0) (i := ModuleCat.ofHom i)
    (j := ModuleCat.ofHom (LinearMap.toSpanSingleton R A a)) (ModuleCat.hom_ext (LinearMap.ext ha))
    (fun h₀ => hb ?_) hm
  obtain ⟨s, hs⟩ := (extClass_eq_zero_iff _).1 h₀
  have hs' : ∀ x, g'.hom (s.hom x) = x := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hs)
  obtain ⟨c, hc⟩ := ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hB.exact
    (s.hom (g'.hom b) - b)).1 ((map_sub g'.hom _ _).trans (by rw [hs']; exact sub_self _))
  have h : r • f'.hom c = 0 := by rw [← map_smul, hN', map_zero]
  rw [show f'.hom c = _ from hc, smul_sub, ← map_smul, hL, map_zero, zero_sub, neg_eq_zero] at h
  exact h

end Modules

section Block

/-- A sequence of comodules is exact if the underlying sequence of vector spaces is exact. -/
theorem shortExact_of_linear {k : Type u} [Field k] {O : Type u} [AddCommMonoid O] [Module k O]
    [Coalgebra k O] {S : ShortComplex (Comod.{u, u, u} k O)}
    (h₁ : Function.Injective (Comod.Hom.toLinearMap S.f))
    (h₂ : Function.Exact (Comod.Hom.toLinearMap S.f) (Comod.Hom.toLinearMap S.g))
    (h₃ : Function.Surjective (Comod.Hom.toLinearMap S.g)) : S.ShortExact :=
  .mk' ((S.exact_map_iff_of_faithful (Comod.forget k O)).1
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 h₂))
    ((Comod.forget k O).mono_of_mono_map ((ModuleCat.mono_iff_injective _).2 h₁))
    ((Comod.forget k O).epi_of_epi_map ((ModuleCat.epi_iff_surjective _).2 h₃))

theorem natAdd_ne_castAdd {m n : ℕ} (i : Fin n) (j : Fin m) : Fin.natAdd m i ≠ Fin.castAdd n j :=
  fun h => absurd (congrArg Fin.val h) (by rw [Fin.val_natAdd, Fin.val_castAdd]; omega)

variable {k : Type u} [Field k] {O : Type u} [Ring O] [Bialgebra k O] {m n : ℕ}
  {a : Fin m → Fin m → O} {ha : FDComod.IsComatrix (k := k) a}
  {b : Fin n → Fin n → O} {hb : FDComod.IsComatrix (k := k) b}
  {c : Fin (m + n) → Fin (m + n) → O} {hc : FDComod.IsComatrix (k := k) c}
  (h₀ : ∀ i j, c (Fin.natAdd m i) (Fin.castAdd n j) = 0)
  (h₁ : ∀ i j, c (Fin.castAdd n i) (Fin.castAdd n j) = a i j)
  (h₂ : ∀ i j, c (Fin.natAdd m i) (Fin.natAdd m j) = b i j)

/-- The subrepresentation given by the first block of a block triangular matrix. -/
def blockInl : (FDComod.ofMatrix a ha).toComod ⟶ (FDComod.ofMatrix c hc).toComod :=
  Comod.ofHom (M := (FDComod.ofMatrix a ha).toComod) (N := (FDComod.ofMatrix c hc).toComod)
    { toFun := fun x : Fin m → k => (Fin.append x 0 : Fin (m + n) → k)
      map_add' := fun x y => funext fun i => by refine i.addCases ?_ ?_ <;> simp
      map_smul' := fun r x => funext fun i => by refine i.addCases ?_ ?_ <;> simp }
    ((Pi.basisFun k (Fin m)).ext fun j => by
      have h (i : Fin m) : (Fin.append (Pi.single i 1) 0 : Fin (m + n) → k) =
        Pi.single (Fin.castAdd n i) 1 := funext fun l => by
          refine l.addCases ?_ ?_ <;> simp [Pi.single_apply, natAdd_ne_castAdd]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Pi.basisFun_apply,
        FDComod.ofMatrix_coact_single, map_sum]
      simp only [LinearMap.rTensor_tmul, LinearMap.coe_mk, AddHom.coe_mk, h]
      rw [FDComod.ofMatrix_coact_single, Fin.sum_univ_add]
      simp [h₀, h₁])

/-- The quotient representation given by the last block of a block triangular matrix. -/
def blockSnd : (FDComod.ofMatrix c hc).toComod ⟶ (FDComod.ofMatrix b hb).toComod :=
  Comod.ofHom (M := (FDComod.ofMatrix c hc).toComod) (N := (FDComod.ofMatrix b hb).toComod)
    (LinearMap.funLeft k k (Fin.natAdd m))
    ((Pi.basisFun k (Fin (m + n))).ext fun j => by
      have h (i : Fin m) : LinearMap.funLeft k k (Fin.natAdd m)
        (Pi.single (Fin.castAdd n i) 1 : Fin (m + n) → k) = 0 :=
          funext fun l => by simp [LinearMap.funLeft_apply, natAdd_ne_castAdd]
      have h' (i : Fin n) : LinearMap.funLeft k k (Fin.natAdd m)
        (Pi.single (Fin.natAdd m i) 1 : Fin (m + n) → k) = Pi.single i 1 :=
          funext fun l => by simp [LinearMap.funLeft_apply, Pi.single_apply]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Pi.basisFun_apply,
        FDComod.ofMatrix_coact_single, Fin.sum_univ_add, map_add, map_sum, map_sum]
      refine j.addCases (fun j => ?_) fun j => ?_
      · simp [h, h₀]
      · rw [h', FDComod.ofMatrix_coact_single]
        simp [h, h', h₂])

theorem blockInl_blockSnd :
    blockInl (ha := ha) (hc := hc) h₀ h₁ ≫ blockSnd (hb := hb) h₀ h₂ = 0 :=
  Comod.hom_ext <| LinearMap.ext fun _ => funext fun i => Fin.append_right _ _ i

/-- A block triangular matrix gives a short exact sequence of representations. -/
theorem shortExact_block : (ShortComplex.mk _ _
    (blockInl_blockSnd (ha := ha) (hb := hb) (hc := hc) h₀ h₁ h₂)).ShortExact := by
  refine shortExact_of_linear (fun x y h => funext fun i => ?_) (fun y => ⟨fun h => ?_, ?_⟩)
    fun y => ⟨Fin.append 0 y, funext fun i => Fin.append_right _ _ i⟩
  · have hi := congrFun h (Fin.castAdd n i)
    exact (Fin.append_left x (0 : Fin n → k) i).symm.trans (hi.trans (Fin.append_left y 0 i))
  · refine ⟨fun i => y (Fin.castAdd n i), funext fun i => i.addCases (fun i => ?_) fun i => ?_⟩
    · exact Fin.append_left (fun i => y (Fin.castAdd n i)) (0 : Fin n → k) i
    · exact (Fin.append_right (fun i => y (Fin.castAdd n i)) (0 : Fin n → k) i).trans
        (congrFun h i).symm
  · rintro ⟨x, rfl⟩
    exact funext fun i => Fin.append_right _ _ i

end Block

section Square

variable {k : Type u} [Field k] [CharP k 2] {O : Type u} [CommRing O] [Bialgebra k O]
  {g : Fin 2 → Fin 2 → O}

/-- The matrix of `Λ² V`, in characteristic two. -/
def extSquare (g : Fin 2 → Fin 2 → O) : Fin 1 → Fin 1 → O :=
  fun _ _ => g 0 0 * g 1 1 + g 0 1 * g 1 0

/-- The matrix of the symmetric square of `V` in the basis `u²`, `v²`, `uv`, in characteristic
two. -/
def symSquare (g : Fin 2 → Fin 2 → O) : Fin 3 → Fin 3 → O :=
  ![![g 0 0 ^ 2, g 0 1 ^ 2, g 0 0 * g 0 1], ![g 1 0 ^ 2, g 1 1 ^ 2, g 1 0 * g 1 1],
    ![0, 0, g 0 0 * g 1 1 + g 0 1 * g 1 0]]

/-- The matrix of the divided square of `V` in the basis `u ⊗ v + v ⊗ u`, `u ⊗ u`, `v ⊗ v`, in
characteristic two. -/
def divSquare (g : Fin 2 → Fin 2 → O) : Fin 3 → Fin 3 → O :=
  ![![g 0 0 * g 1 1 + g 0 1 * g 1 0, g 0 0 * g 1 0, g 0 1 * g 1 1],
    ![0, g 0 0 ^ 2, g 0 1 ^ 2], ![0, g 1 0 ^ 2, g 1 1 ^ 2]]

variable (hg : FDComod.IsComatrix (k := k) g)

include hg in
theorem isComatrix_squares : FDComod.IsComatrix (k := k) (extSquare g) ∧
    FDComod.IsComatrix (k := k) (symSquare g) ∧ FDComod.IsComatrix (k := k) (divSquare g) := by
  have := RingHom.domain_nontrivial (Bialgebra.counitAlgHom k O).toRingHom
  have := RingHom.domain_nontrivial (Algebra.TensorProduct.lmul' k (S := O)).toRingHom
  have := charP_of_injective_algebraMap' k (A := O ⊗[k] O) 2
  have h2 : (2 : O ⊗[k] O) = 0 := CharP.cast_eq_zero (O ⊗[k] O) 2
  have ht : ∀ x y : O, x ⊗ₜ[k] y = (Algebra.TensorProduct.includeLeft : O →ₐ[k] O ⊗[k] O) x *
    (Algebra.TensorProduct.includeRight : O →ₐ[k] O ⊗[k] O) y := fun x y => by simp
  have hΔ : ∀ i j, Bialgebra.comulAlgHom k O (g i j) = g i 0 ⊗ₜ[k] g 0 j + g i 1 ⊗ₜ[k] g 1 j :=
    fun i j => (hg.1 i j).trans (Fin.sum_univ_two _)
  have hε : ∀ i j, Bialgebra.counitAlgHom k O (g i j) = if i = j then 1 else 0 := hg.2
  refine ⟨⟨fun i j => ?_, fun i j => ?_⟩, ⟨fun i j => ?_, fun i j => ?_⟩, fun i j => ?_,
    fun i j => ?_⟩ <;>
  simp only [← Bialgebra.comulAlgHom_apply, ← Bialgebra.counitAlgHom_apply, Fin.sum_univ_three,
    Fin.sum_univ_one, extSquare, symSquare, divSquare] <;>
  fin_cases i <;> fin_cases j <;>
  simp only [hε, ht, hΔ, map_mul, map_add, map_pow, map_zero, Matrix.cons_val,
    Matrix.cons_val_zero, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_one] <;>
  clear ht hΔ hε hg <;>
  grind

variable (h : FDComod.IsComatrix (k := k) fun i j => g i j ^ 2 ^ 1)

/-- The symmetric square is an extension of `Λ² V` by the twist `V^(1)`. -/
theorem shortExact_symSquare : (ShortComplex.mk _ _ (blockInl_blockSnd (ha := h)
    (hb := (isComatrix_squares hg).1) (hc := (isComatrix_squares hg).2.1) (m := 2) (n := 1)
    (fun i j => by fin_cases i; fin_cases j <;> rfl)
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
    (fun i j => by fin_cases i; fin_cases j; rfl))).ShortExact :=
  shortExact_block _ _ _

/-- The divided square is an extension of the twist `V^(1)` by `Λ² V`. -/
theorem shortExact_divSquare : (ShortComplex.mk _ _ (blockInl_blockSnd
    (ha := (isComatrix_squares hg).1) (hb := h) (hc := (isComatrix_squares hg).2.2) (m := 1)
    (n := 2) (fun i j => by fin_cases j; fin_cases i <;> rfl)
    (fun i j => by fin_cases i; fin_cases j; rfl)
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl))).ShortExact :=
  shortExact_block _ _ _

end Square

section Additive

open AdditiveGroupHopf Polynomial DualNumber

variable (k : Type) [Field k]

/-- The coefficient of `X ^ m`, as a linear form on the coordinate ring `k[X]` of `𝔾_a`. -/
def coeffForm (m : ℕ) : Hopf.Dual k k[X] := (Hopf.Dual.linearEquiv k k[X]).symm (lcoeff k m)

variable [CharP k 2] {m : ℕ} (hm : m ≠ 0)

include hm in
theorem coeffForm_mul_self : coeffForm k m * coeffForm k m = 0 := by
  refine (Hopf.Dual.linearEquiv k k[X]).injective
    (Polynomial.lhom_ext' fun d => LinearMap.ext_ring ?_)
  change LinearMap.mul' k k
    (TensorProduct.map (lcoeff k m) (lcoeff k m) (comul (monomial d 1))) = 0
  rw [← X_pow_eq_monomial, Bialgebra.comul_pow, ga_comul_X, (Commute.all _ _).add_pow]
  simp only [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← nsmul_eq_mul', map_nsmul, map_nsmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
    lcoeff_apply, lcoeff_apply, coeff_X_pow, coeff_X_pow]
  split_ifs with h₁ h₂
  · have hd : d.choose i = m.centralBinom := by
      rw [Nat.centralBinom_eq_two_mul_choose, ← h₁]
      congr 1
      have := Finset.mem_range.1 hi
      omega
    rw [mul_one, nsmul_one, hd, CharP.cast_eq_zero_iff k 2]
    exact Nat.two_dvd_centralBinom_of_one_le (Nat.pos_of_ne_zero hm)
  all_goals simp

/-- The algebra `k[ε]` acts on the representations of `𝔾_a` through the coefficient of `X ^ m`. -/
def coeffHom : k[ε] →ₐ[k] Hopf.Dual k k[X] :=
  DualNumber.lift ⟨(Algebra.ofId k _, coeffForm k m), coeffForm_mul_self k hm,
    fun c => (Algebra.commutes c _).symm⟩

theorem coeffHom_eps : coeffHom k hm ε = coeffForm k m :=
  DualNumber.lift_apply_eps _

theorem coeffHom_apply (x : k[ε]) (f : k[X]) :
    coeffHom k hm x f = x.fst * f.coeff 0 + x.snd * f.coeff m := by
  have hx : x = algebraMap k k[ε] x.fst + x.snd • ε := by
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  have h₁ : (1 : Hopf.Dual k k[X]) f = f.coeff 0 := by
    refine Eq.trans ?_ (coeff_zero_eq_aeval_zero f).symm
    change (1 : WithConv (k[X] →ₗ[k] k)) f = _
    simp
    rfl
  conv_lhs =>
    rw [hx, map_add, map_smul, AlgHom.commutes, coeffHom_eps, Algebra.algebraMap_eq_smul_one]
  change x.fst * (1 : Hopf.Dual k k[X]) f + x.snd * f.coeff m = _
  rw [h₁]

end Additive

end Published5

end
