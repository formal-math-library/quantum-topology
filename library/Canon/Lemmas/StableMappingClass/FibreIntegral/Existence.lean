/-
Existence and uniqueness of integration along the fibres of an extension by a surface group.
-/
import Canon.Lemmas.StableMappingClass.FibreIntegral.Basic
import Canon.Lemmas.StableMappingClass.GroupHomology.SurfaceGroup
import Canon.Lemmas.StableMappingClass.GroupHomology.TransferCohomology
import Canon.Lemmas.StableMappingClass.GroupHomology.TransferExistence

/-!
# Integration along the fibre exists and is unique

The chains of the fibre are the induced bar complex (`StableMappingClass.toInduced`).  If the
homology of the kernel has rank one in degree two and none above, and a class takes a nonzero
value on some cycle, then a cycle of value zero is a boundary.  So every value is the start of a
transfer and all transfers of one starting value give one integral
(`StableMappingClass.existsUnique_isTransferIntegral`).

## Main results

* `StableMappingClass.existsUnique_isTransferIntegral`: the integral.
-/

universe u

open CategoryTheory Finsupp Rep groupCohomology

noncomputable section

namespace StableMappingClass

variable {k G E : Type u} [CommRing k] [Group G] [Group E] {p : E →* G}

variable (k G E) in
/-- The chains of the fibre as the induced bar complex. -/
def toInduced (n : ℕ) : FibreChain k G E n ≃ₗ[k] ((Fin n → E) →₀ MonoidAlgebra k G) :=
  LinearEquiv.ofLinearMap
    (Finsupp.lsum k fun b => Finsupp.lsingle b.2 ∘ₗ MonoidAlgebra.lsingle b.1)
    (Finsupp.lsum k fun x => (Finsupp.lsum k fun γ => Finsupp.lsingle (γ, x)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
    (Finsupp.lhom_ext' fun x => MonoidAlgebra.lhom_ext' fun γ => LinearMap.ext_ring (by simp))
    (Finsupp.lhom_ext' fun b => LinearMap.ext_ring (by simp))

omit [Group E] in
/-- The value of the comparison on a basis chain. -/
theorem toInduced_single {n : ℕ} (γ : G) (x : Fin n → E) (r : k) :
    toInduced k G E n (single (γ, x) r) = single x (.single γ r) := by
  simp [toInduced]

/-- The comparison commutes with the boundaries. -/
theorem toInduced_fibreBoundary {n : ℕ} (c : FibreChain k G E (n + 1)) :
    toInduced k G E n (fibreBoundary p n c) =
      (inducedBarD k p n).hom (toInduced k G E (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single b r =>
    obtain ⟨γ, x⟩ := b
    rw [fibreBoundary_single, toInduced_single, inducedBarD_single, map_add, map_sum,
      toInduced_single]
    simp only [toInduced_single, smul_single, smul_eq_mul, mul_comm r]

omit [Group E] in
/-- The comparison commutes with the translations. -/
theorem toInduced_translate {n : ℕ} (h : G) (c : FibreChain k G E n) :
    toInduced k G E n (translate h c) = translateChain k n h (toInduced k G E n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single b r =>
    obtain ⟨γ, x⟩ := b
    simp [translate, translateChain, toInduced_single]

omit [Group E] in
/-- The comparison keeps the values of cochains. -/
theorem evalChain_toInduced {n : ℕ} (f : (Fin n → E) → k) (c : FibreChain k G E n) :
    evalChain f (toInduced k G E n c) = chainEval f c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single b r =>
    obtain ⟨γ, x⟩ := b
    rw [toInduced_single, evalChain_single, chainEval_single]

/-- The equivariant maps of a family of chains. -/
def transferHom (T : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)) (n : ℕ) :
    Rep.free k G (Fin n → G) ⟶ Rep.free k G (Fin (n + 2) → E) :=
  Rep.freeLift k G _ fun g => toInduced k G E (n + 2) (T n g)

omit [Group E] in
/-- The value of the equivariant map of a family of chains. -/
theorem transferHom_single (T : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)) {n : ℕ}
    (g : Fin n → G) (γ : G) (r : k) :
    (transferHom T n).hom (single g (.single γ r)) =
      r • translateChain k (n + 2) γ (toInduced k G E (n + 2) (T n g)) :=
  Representation.freeLift_single_single (Representation.free k G (Fin (n + 2) → E)) g γ r
    fun g => toInduced k G E (n + 2) (T n g)

omit [Group E] in
/-- The equivariant map of a family of chains on a generator. -/
theorem transferHom_gen (T : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)) {n : ℕ}
    (g : Fin n → G) :
    (transferHom T n).hom (gen k g) = toInduced k G E (n + 2) (T n g) := by
  rw [gen, transferHom_single, one_smul, translateChain, map_one]
  rfl

/-- The maps of a transfer commute with the differentials. -/
theorem IsTransfer.transferHom_comm {T : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)}
    (hT : IsTransfer p T) (n : ℕ) :
    transferHom T (n + 1) ≫ inducedBarD k p (n + 2) = barComplex.d k G n ≫ transferHom T n := by
  refine free_ext k G _ _ _ fun g => ?_
  refine (congrArg (inducedBarD k p (n + 2)).hom (transferHom_gen T g)).trans ?_
  refine Eq.trans ?_ (congrArg (transferHom T n).hom (barComplex.d_single (k := k) n g)).symm
  rw [← toInduced_fibreBoundary, hT.2 n g, map_add, map_add, map_sum, map_sum,
    transferHom_single, one_smul, toInduced_translate]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [transferHom_single, map_smul, translateChain, map_one]
  rfl

omit [Group E] in
/-- Pulling back along the maps of a family is evaluation on its chains. -/
theorem pullCochain_transferHom (T : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)) {n : ℕ}
    (f : (Fin (n + 2) → E) → k) :
    pullCochain (transferHom T n) f = fun g => chainEval f (T n g) := by
  funext g
  exact (congrArg (evalChain f) (transferHom_gen T g)).trans (evalChain_toInduced f _)

section Vanishing

variable (hp : Function.Surjective p)
  (hvan : ∀ i, 3 ≤ i → Limits.IsZero (groupHomology (Rep.trivial k p.ker k) i))
include hp hvan

/-- **Transfers exist**: a cycle that differs from its translates by boundaries starts one. -/
theorem exists_isTransfer {z : FibreChain k G E 2} (hz : fibreBoundary p 1 z = 0)
    (hb : ∀ g : G, ∃ b, fibreBoundary p 2 b = translate g z - z) :
    ∃ T, IsTransfer p T ∧ T 0 ![] = z := by
  obtain ⟨f, hf0, hf⟩ := exists_transfer_of_translate hp hvan (c := toInduced k G E 2 z)
    fun g => by
      obtain ⟨b, hb⟩ := hb g
      exact ⟨toInduced k G E 3 b, by rw [← toInduced_fibreBoundary, hb, map_sub,
        toInduced_translate]⟩
  let T := fun n g => (toInduced k G E (n + 2)).symm ((f n).hom (gen k g))
  have hT : ∀ n g, toInduced k G E (n + 2) (T n g) = (f n).hom (gen k g) := fun n g =>
    (toInduced k G E (n + 2)).apply_symm_apply _
  have h0 : ∀ g, T 0 g = z := fun g => by
    refine (toInduced k G E 2).injective ?_
    rw [hT, hf0]
  refine ⟨T, ⟨fun g => by rw [h0, hz], fun n g => ?_⟩, h0 _⟩
  apply (toInduced k G E (n + 2)).injective
  rw [toInduced_fibreBoundary, hT, map_add, map_sum, toInduced_translate, hT]
  refine (congrArg (fun ψ : Rep.free k G (Fin (n + 1) → G) ⟶ Rep.free k G (Fin (n + 2) → E) =>
    ψ.hom (gen k g)) (hf n)).trans ?_
  refine (congrArg (f n).hom (barComplex.d_single (k := k) n g)).trans ?_
  rw [map_add, map_sum, hom_single, one_smul]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul, hT, hom_single, map_one]
  rfl

/-- **Transfers that start at homologous cycles give one integral.** -/
theorem IsTransferIntegral.eq_of_boundary {T T' : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)}
    {n : ℕ} {a : groupCohomology (Rep.trivial k E k) (n + 2)}
    {b b' : groupCohomology (Rep.trivial k G k) n}
    (h : IsTransferIntegral p T a b) (h' : IsTransferIntegral p T' a b')
    (h₀ : ∃ c, fibreBoundary p 2 c = T 0 ![] - T' 0 ![]) : b = b' := by
  obtain ⟨hT, f, w, ha, rfl, hw⟩ := h
  obtain ⟨w', hw'⟩ := exists_cocycle_pullCochain p (h'.1.transferHom_comm n) f
  rw [pullCochain_transferHom] at hw'
  refine Eq.trans ?_ (IsTransferIntegral.unique
    ⟨h'.1, f, w', ha, rfl, fun g => congrFun hw' g⟩ h')
  obtain ⟨c, hc⟩ := h₀
  obtain ⟨H, hH₀, hH⟩ := exists_transfer_homotopy hp hvan hT.transferHom_comm
    h'.1.transferHom_comm fun x => ⟨toInduced k G E 3 c, by
      rw [transferHom_gen, transferHom_gen, ← toInduced_fibreBoundary, hc,
        Subsingleton.elim x ![], map_sub]⟩
  refine π_eq_of_pullCochain p H hH₀ hH f w w' ?_ ?_
  · rw [pullCochain_transferHom]; exact funext hw
  · rw [pullCochain_transferHom]; exact hw'

end Vanishing

section Domain

/-- Every cycle of degree two of the fibre is homologous to one of the kernel. -/
theorem exists_kernel_cycle (hp : Function.Surjective p) {c : FibreChain k G E 2}
    (hc : fibreBoundary p 1 c = 0) :
    ∃ y : (groupHomology.inhomogeneousChains (Rep.trivial k p.ker k)).cycles 2, ∃ b,
      (inducedBarD k p 2).hom b = toInduced k G E 2 c - kernelToInducedBarF k p 2
        ((groupHomology.inhomogeneousChains (Rep.trivial k p.ker k)).iCycles 2 y) := by
  have hc' : (inducedBarD k p 1).hom (toInduced k G E 2 c) = 0 := by
    rw [← toInduced_fibreBoundary, hc, map_zero]
  obtain ⟨y, hy, b, hb⟩ := exists_cycle_lift (kernelToInducedBar k p) 1
    (isIso_homologyMap_kernelToInducedBar k p hp 2) ((inducedBarModules_d k p 1 _).trans hc')
  obtain ⟨y', rfl⟩ := exists_iCycles_eq 1 hy
  exact ⟨y', b, (inducedBarModules_d k p 2 b).symm.trans hb⟩

/-- A cycle of the kernel of class zero bounds in the fibre. -/
theorem exists_inducedBarD_eq_of_homologyπ
    {y : (groupHomology.inhomogeneousChains (Rep.trivial k p.ker k)).cycles 2}
    (hy : (groupHomology.inhomogeneousChains (Rep.trivial k p.ker k)).homologyπ 2 y = 0) :
    ∃ a, (inducedBarD k p 2).hom a = kernelToInducedBarF k p 2
      ((groupHomology.inhomogeneousChains (Rep.trivial k p.ker k)).iCycles 2 y) := by
  obtain ⟨x, hx⟩ := (homologyπ_eq_zero_iff_exists_d 2 y).1 hy
  exact ⟨kernelToInducedBarF k p 3 x, (kernelToInducedBarF_comm k p 2 x).trans
    (congrArg _ ((inhomogeneousChains_d_eq k 2 x).symm.trans hx))⟩

/-- A cycle on which a cocycle that is nonzero on some cycle vanishes is a boundary. -/
theorem exists_fibreBoundary_eq [IsDomain k] (hp : Function.Surjective p)
    (e₂ : groupHomology (Rep.trivial k p.ker k) 2 ≃ₗ[k] k)
    (f : cocycles (Rep.trivial k E k) 2) {z₀ z : FibreChain k G E 2}
    (hz₀ : fibreBoundary p 1 z₀ = 0)
    (h₀ : chainEval (iCocycles (Rep.trivial k E k) 2 f) z₀ ≠ 0)
    (hz : fibreBoundary p 1 z = 0) (h : chainEval (iCocycles (Rep.trivial k E k) 2 f) z = 0) :
    ∃ b, fibreBoundary p 2 b = z := by
  have hval : ∀ b, evalChain (iCocycles (Rep.trivial k E k) 2 f)
      ((inducedBarD k p 2).hom b) = 0 := fun b => by
    rw [evalChain_inducedBarD, TrivialCup.d_iCocycles]
    exact evalChain_zero b
  obtain ⟨y₀, b₀, hb₀⟩ := exists_kernel_cycle hp hz₀
  obtain ⟨y, b, hb⟩ := exists_kernel_cycle hp hz
  let j := fun y => kernelToInducedBarF k p 2
    ((groupHomology.inhomogeneousChains (Rep.trivial k p.ker k)).iCycles 2 y)
  let v := fun y => evalChain (iCocycles (Rep.trivial k E k) 2 f) (j y)
  have hv₀ : v y₀ ≠ 0 := by
    have h1 := hval b₀
    rw [hb₀, map_sub, evalChain_toInduced, sub_eq_zero] at h1
    rwa [← show _ = v y₀ from h1]
  have hv : v y = 0 := by
    have h1 := hval b
    rw [hb, map_sub, evalChain_toInduced, h, zero_sub, neg_eq_zero] at h1
    exact h1
  let θ : (groupHomology.inhomogeneousChains (Rep.trivial k p.ker k)).cycles 2 →ₗ[k] k :=
    e₂.toLinearMap ∘ₗ ((groupHomology.inhomogeneousChains
      (Rep.trivial k p.ker k)).homologyπ 2).hom
  -- the combination of the two cycles of class zero
  obtain ⟨a, ha⟩ := exists_inducedBarD_eq_of_homologyπ (y := θ y₀ • y - θ y • y₀)
    (e₂.map_eq_zero_iff.1 (show θ (θ y₀ • y - θ y • y₀) = 0 by
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]))
  have hj : j (θ y₀ • y - θ y • y₀) = θ y₀ • j y - θ y • j y₀ := by
    simp only [j, map_sub, map_smul]
  have h2 := hval a
  rw [ha] at h2
  rw [show kernelToInducedBarF k p 2 _ = _ from hj, map_sub, map_smul, map_smul] at h2
  change θ y₀ • v y - θ y • v y₀ = 0 at h2
  rw [hv, smul_zero, zero_sub, neg_eq_zero, smul_eq_mul, mul_eq_zero, or_iff_left hv₀] at h2
  obtain ⟨a, ha⟩ := exists_inducedBarD_eq_of_homologyπ (e₂.map_eq_zero_iff.1 h2)
  refine ⟨(toInduced k G E 3).symm (b + a), (toInduced k G E 2).injective ?_⟩
  rw [toInduced_fibreBoundary, LinearEquiv.apply_symm_apply, map_add, ha, hb]
  exact sub_add_cancel _ _

end Domain

section Field

variable {k G E : Type u} [Field k] [Group G] [Group E] {p : E →* G}
  (hp : Function.Surjective p)
  (e₂ : groupHomology (Rep.trivial k p.ker k) 2 ≃ₗ[k] k)
include hp e₂

/-- **Integration along the fibre exists and is unique**: for an extension by a group with one
dimensional homology in degree two and none above, and a class with a nonzero value on some cycle,
the transfers starting at a cycle of a given value give one integral of each class. -/
theorem existsUnique_isTransferIntegral
    (hvan : ∀ i, 3 ≤ i → Limits.IsZero (groupHomology (Rep.trivial k p.ker k) i))
    {e : groupCohomology (Rep.trivial k E k) 2} {z₀ : FibreChain k G E 2} {r₀ : k}
    (hr₀ : r₀ ≠ 0) (h₀ : IsFibreValue p e z₀ r₀) (r : k) {n : ℕ}
    (a : groupCohomology (Rep.trivial k E k) (n + 2)) :
    ∃! b, ∃ T, IsFibreValue p e (T 0 ![]) r ∧ IsTransferIntegral p T a b := by
  obtain ⟨hz₀, f, hf, hfz⟩ := h₀
  have det : ∀ z, fibreBoundary p 1 z = 0 → chainEval (iCocycles (Rep.trivial k E k) 2 f) z = 0 →
      ∃ b, fibreBoundary p 2 b = z := fun z hz h =>
    exists_fibreBoundary_eq hp e₂ f hz₀ (by rw [hfz]; exact hr₀) hz h
  have hzr : fibreBoundary p 1 ((r / r₀) • z₀) = 0 := by rw [map_smul, hz₀, smul_zero]
  have hcomm : ∀ g : G, fibreBoundary p 1 (translate g ((r / r₀) • z₀)) = 0 := fun g => by
    apply (toInduced k G E 1).injective
    rw [toInduced_fibreBoundary, toInduced_translate, translateChain, Rep.hom_comm_apply,
      ← toInduced_fibreBoundary, hzr]
    simp
  obtain ⟨T, hT, hT0⟩ := exists_isTransfer hp hvan hzr fun g => det _
    (by rw [map_sub, hcomm, hzr, sub_zero]) (by rw [map_sub, chainEval_translate, sub_self])
  obtain ⟨b, hb⟩ := hT.exists_isTransferIntegral a
  have hTv : IsFibreValue p e (T 0 ![]) r := ⟨hT.1 _, f, hf, by
    rw [hT0, map_smul, hfz, smul_eq_mul, div_mul_cancel₀ _ hr₀]⟩
  refine ⟨b, ⟨T, hTv, hb⟩, fun b' ⟨T', hv', hb'⟩ => ?_⟩
  refine hb'.eq_of_boundary hp hvan hb (det _ ?_ ?_)
  · rw [map_sub, hv'.1, hT.1, sub_zero]
  · rw [map_sub, sub_eq_zero, IsFibreValue.unique ⟨hv'.1, f, hf, rfl⟩ hv',
      IsFibreValue.unique ⟨hT.1 _, f, hf, rfl⟩ hTv]

end Field

end StableMappingClass
