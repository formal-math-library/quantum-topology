/-
The fundamental cycle of a fibre that is a surface group.
-/
import Canon.Lemmas.StableMappingClass.ExtensionClass.SurfaceCycle
import Canon.Lemmas.StableMappingClass.FibreIntegral.Existence
import Canon.Lemmas.Surface.SurfaceGroupInvolved.Basic

/-!
# The fundamental cycle of a surface as fibre

Let the kernel of a surjection be marked by a surface group.  The relation of the surface group
gives a cycle of the fibre that generates its second homology over every ring of coefficients.

## Main definitions and results

* `StableMappingClass.surfaceChain`: the cycle.
* `StableMappingClass.exists_fibreBoundary_eq_sub_smul_surfaceChain`: it generates.
-/

open CategoryTheory Finsupp groupCohomology
open Surface (surfaceGroup)
open Surface.surfaceGroup (genA genB)

noncomputable section

namespace StableMappingClass

section Sum

variable {E : Type*} [Group E] {M N : Type*} [AddCommGroup M] [AddCommGroup N] {g : ℕ}

/-- The commutator of a handle of the surface. -/
def handleWord (ι : surfaceGroup g →* E) (i : Fin g) : E :=
  ι (genA i) * ι (genB i) * (ι (genB i) * ι (genA i))⁻¹

/-- The sum of the values of `s` on the squares of the fundamental cycle of the surface. -/
def surfaceSum (ι : surfaceGroup g →* E) (s : E → E → M) : M :=
  ∑ i, (s (ι (genA i)) (ι (genB i)) - s (ι (genB i)) (ι (genA i)) -
    s (handleWord ι i) (ι (genB i) * ι (genA i)) +
    s (Fin.partialProd (handleWord ι) i.castSucc) (handleWord ι i))

theorem map_surfaceSum (φ : M →+ N) (ι : surfaceGroup g →* E) (s : E → E → M) :
    φ (surfaceSum ι s) = surfaceSum ι fun u v => φ (s u v) := by
  simp [surfaceSum]

/-- The sum for a surface group mapped into another group. -/
theorem surfaceSum_comp {F : Type*} [Group F] (ψ : E →* F) (ι : surfaceGroup g →* E)
    (s : F → F → M) : surfaceSum (ψ.comp ι) s = surfaceSum ι fun u v => s (ψ u) (ψ v) := by
  have hh : ∀ i, handleWord (ψ.comp ι) i = ψ (handleWord ι i) := fun i => by simp [handleWord]
  have hP : ∀ j, Fin.partialProd (handleWord (ψ.comp ι)) j =
      ψ (Fin.partialProd (handleWord ι) j) := fun j => by
    induction j using Fin.induction with
    | zero => simp
    | succ i ih => rw [Fin.partialProd_succ, Fin.partialProd_succ, map_mul, ih, hh]
  simp [surfaceSum, hh, hP]

/-- The product of the commutators is trivial. -/
theorem partialProd_handleWord (ι : surfaceGroup g →* E) :
    Fin.partialProd (handleWord ι) (Fin.last g) = 1 := by
  refine Eq.trans ?_ ((congrArg ι Surface.surfaceGroup.prod_handles).trans (map_one ι))
  simp only [Fin.partialProd, Fin.val_last, List.take_of_length_le, List.length_ofFn, le_refl,
    map_list_prod, List.map_ofFn]
  congr 2
  funext i
  simp [handleWord, mul_inv_rev, mul_assoc]

/-- Only the elements of the surface group count as first entries. -/
theorem surfaceSum_congr {ι : surfaceGroup g →* E} {s s' : E → E → M}
    (h : ∀ u ∈ ι.range, ∀ v, s u v = s' u v) : surfaceSum ι s = surfaceSum ι s' := by
  have hA : ∀ i, ι (genA i) ∈ ι.range := fun i => ⟨_, rfl⟩
  have hB : ∀ i, ι (genB i) ∈ ι.range := fun i => ⟨_, rfl⟩
  have hh : ∀ i, handleWord ι i ∈ ι.range := fun i =>
    mul_mem (mul_mem (hA i) (hB i)) (inv_mem (mul_mem (hB i) (hA i)))
  have hP : ∀ j, Fin.partialProd (handleWord ι) j ∈ ι.range := fun j => by
    induction j using Fin.induction with
    | zero => simp
    | succ i ih => exact Fin.partialProd_succ (handleWord ι) i ▸ mul_mem ih (hh i)
  exact Finset.sum_congr rfl fun i _ => by
    rw [h _ (hA i), h _ (hB i), h _ (hh i), h _ (hP _)]

/-- The fundamental cycle sees no coboundary. -/
theorem surfaceSum_coboundary (ι : surfaceGroup g →* E) (f : E → M) :
    surfaceSum ι (fun u v => f v - f (u * v) + f u) = 0 := by
  let p := fun j : Fin (g + 1) => f (Fin.partialProd (handleWord ι) j)
  have e : ∑ i : Fin g, (p i.castSucc - p i.succ) = 0 := by
    have h1 := Fin.sum_univ_castSucc p
    have h2 := Fin.sum_univ_succ p
    rw [show p (Fin.last g) = p 0 by
      simp only [p, partialProd_handleWord, Fin.partialProd_zero]] at h1
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact add_left_cancel ((add_comm _ _).trans (h1.symm.trans h2))
  refine (Finset.sum_congr rfl fun i _ => ?_).trans e
  simp only [p, Fin.partialProd_succ]
  rw [show handleWord ι i * (ι (genB i) * ι (genA i)) = ι (genA i) * ι (genB i) from
    inv_mul_cancel_right _ _]
  abel

end Sum

variable {k G E : Type} [CommRing k] [Group G] [Group E] {p : E →* G} {g : ℕ}

variable (k G) in
/-- The fundamental cycle of the surface as a chain of the fibre. -/
def surfaceChain (ι : surfaceGroup g →* E) : FibreChain k G E 2 :=
  surfaceSum ι fun u v => single (1, ![u, v]) 1

/-- The fundamental chain is a cycle of the fibre. -/
theorem fibreBoundary_surfaceChain {ι : surfaceGroup g →* E} (hι : ∀ v, p (ι v) = 1) :
    fibreBoundary p 1 (surfaceChain k G ι) = 0 := by
  refine ((map_surfaceSum (fibreBoundary p 1).toAddMonoidHom ι _).trans (surfaceSum_congr ?_)).trans
    (surfaceSum_coboundary ι fun u => (single (1, ![u]) 1 : FibreChain k G E 1))
  rintro _ ⟨u, rfl⟩ v
  refine (fibreBoundary_single p _ _ _).trans ?_
  rw [Fin.sum_univ_two, show (fun i : Fin 1 => ![ι u, v] i.succ) = ![v] from
    funext fun i => by fin_cases i; rfl, show Fin.contractNth 0 (· * ·) ![ι u, v] = ![ι u * v] from
    funext fun i => by fin_cases i; rfl, show Fin.contractNth 1 (· * ·) ![ι u, v] = ![ι u] from
    funext fun i => by fin_cases i; rfl]
  simp [hι]
  abel

/-- The value of a cochain on the fundamental cycle. -/
theorem chainEval_surfaceChain (f : (Fin 2 → E) → k) (ι : surfaceGroup g →* E) :
    chainEval f (surfaceChain k G ι) = surfaceSum ι fun u v => f ![u, v] :=
  (map_surfaceSum (chainEval f).toAddMonoidHom ι _).trans
    (surfaceSum_congr fun u _ v => (chainEval_single f _ _).trans (by simp))

section Generator

variable (hp : Function.Surjective p) (e : surfaceGroup g ≃* p.ker)

/-- The fundamental cycle as a chain of the kernel. -/
private def kernelChain : (Fin 2 → p.ker) →₀ k :=
  surfaceSum e.toMonoidHom fun u v => single ![u, v] 1

private theorem d_kernelChain :
    groupHomology.inhomogeneousChains.d (Rep.trivial k p.ker k) 1 (kernelChain (k := k) e) = 0 := by
  refine ((map_surfaceSum (groupHomology.inhomogeneousChains.d
    (Rep.trivial k p.ker k) 1).hom.toAddMonoidHom _ _).trans (surfaceSum_congr ?_)).trans
    (surfaceSum_coboundary e.toMonoidHom fun u => (single ![u] 1 : (Fin 1 → p.ker) →₀ k))
  intro u _ v
  refine (groupHomology.inhomogeneousChains.d_single (A := Rep.trivial k p.ker k) 1 _ _).trans ?_
  rw [Fin.sum_univ_two, show (fun i : Fin 1 => ![u, v] i.succ) = ![v] from
    funext fun i => by fin_cases i; rfl, show Fin.contractNth 0 (· * ·) ![u, v] = ![u * v] from
    funext fun i => by fin_cases i; rfl, show Fin.contractNth 1 (· * ·) ![u, v] = ![u] from
    funext fun i => by fin_cases i; rfl]
  simp
  abel

/-- The product of two characters as a function on the chains of degree two. -/
private def pairing (α β : p.ker →* Multiplicative k) : ((Fin 2 → p.ker) →₀ k) →ₗ[k] k :=
  linearCombination k fun x => (α (x 0)).toAdd * (β (x 1)).toAdd

/-- The product of two characters is zero on boundaries. -/
private theorem pairing_d (α β : p.ker →* Multiplicative k) (y : (Fin 3 → p.ker) →₀ k) :
    pairing α β (groupHomology.inhomogeneousChains.d (Rep.trivial k p.ker k) 2 y) = 0 := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
  | single x r =>
    refine (congrArg (pairing α β)
      (groupHomology.inhomogeneousChains.d_single (A := Rep.trivial k p.ker k) 2 x r)).trans ?_
    rw [map_add, map_sum, Fin.sum_univ_three]
    simp only [map_smul, pairing, linearCombination_single, smul_eq_mul]
    have h0 : ∀ i : Fin 2, Fin.contractNth (0 : Fin 3) (· * ·) x i = ![x 0 * x 1, x 2] i :=
      fun i => by fin_cases i <;> rfl
    have h1 : ∀ i : Fin 2, Fin.contractNth (1 : Fin 3) (· * ·) x i = ![x 0, x 1 * x 2] i :=
      fun i => by fin_cases i <;> rfl
    have h2 : ∀ i : Fin 2, Fin.contractNth (2 : Fin 3) (· * ·) x i = ![x 0, x 1] i :=
      fun i => by fin_cases i <;> rfl
    simp [h0, h1, h2]
    ring

/-- **The fundamental cycle generates**: every cycle of the fibre is homologous to a multiple of
it, over every ring of coefficients. -/
theorem exists_fibreBoundary_eq_sub_smul_surfaceChain (hp : Function.Surjective p) (hg : 1 ≤ g)
    (e : surfaceGroup g ≃* p.ker) {z : FibreChain k G E 2} (hz : fibreBoundary p 1 z = 0) :
    ∃ (c : k) (d : FibreChain k G E 3),
      fibreBoundary p 2 d = z - c • surfaceChain k G (p.ker.subtype.comp e.toMonoidHom) := by
  obtain ⟨e₂⟩ := nonempty_secondHomology_surfaceGroup k hg e
  let L := groupHomology.inhomogeneousChains (Rep.trivial k p.ker k)
  let θ : L.cycles 2 →ₗ[k] k := e₂.toLinearMap ∘ₗ (L.homologyπ 2).hom
  -- two characters whose product is one on the fundamental cycle
  have hχ : ∀ u v : k, ∃ χ : p.ker →* Multiplicative k,
      (∀ i, χ (e (genA i)) = if i = ⟨0, hg⟩ then .ofAdd u else 1) ∧
        ∀ i, χ (e (genB i)) = if i = ⟨0, hg⟩ then .ofAdd v else 1 := fun u v =>
    ⟨(Surface.surfaceGroup.ofHandles (fun i => if i = ⟨0, hg⟩ then .ofAdd u else 1)
      (fun i => if i = ⟨0, hg⟩ then .ofAdd v else 1) (List.prod_eq_one fun w hw => by
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hw
        exact mul_inv_eq_one.2 (mul_inv_eq_of_eq_mul (mul_comm _ _)))).comp e.symm.toMonoidHom,
      fun i => by simp, fun i => by simp⟩
  obtain ⟨α, hαA, hαB⟩ := hχ 1 0
  obtain ⟨β, hβA, hβB⟩ := hχ 0 1
  have hA : ∀ y : L.cycles 2, θ y = 0 → pairing α β (L.iCycles 2 y) = 0 := fun y hy => by
    obtain ⟨x, hx⟩ := (homologyπ_eq_zero_iff_exists_d 2 y).1 (e₂.map_eq_zero_iff.1 hy)
    rw [← hx]
    exact (congrArg _ (inhomogeneousChains_d_eq k 2 x)).trans (pairing_d _ _ x)
  obtain ⟨y₀, hy₀⟩ := exists_iCycles_eq (L := L) 1
    ((inhomogeneousChains_d_eq k 1 _).trans (d_kernelChain (k := k) e))
  have hF : pairing α β (L.iCycles 2 y₀) = 1 := by
    have hh : ∀ (χ : p.ker →* Multiplicative k) i,
        χ (handleWord (e : surfaceGroup g →* p.ker) i) = 1 := fun χ i => by
      rw [handleWord, map_mul, map_inv, map_mul, map_mul, mul_comm (χ _), mul_inv_cancel]
    rw [hy₀]
    refine (map_surfaceSum (pairing α β).toAddMonoidHom _ _).trans ?_
    refine (Finset.sum_eq_single (⟨0, hg⟩ : Fin g) (fun i _ hi => ?_) (by simp)).trans ?_
    · simp [pairing, hh, hαA, hαB, hβA, hβB, hi]
    · simp [pairing, hh, hαA, hαB, hβA, hβB]
  obtain ⟨y, b, hb⟩ := exists_kernel_cycle hp hz
  set c := pairing α β (L.iCycles 2 y) with hc
  have hθ : θ (y - c • y₀) = 0 := by
    have h := hA (θ y₀ • y - θ y • y₀) (by
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self])
    rw [map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, hF, ← hc] at h
    rw [map_sub, map_smul, smul_eq_mul, ← neg_eq_zero, ← h, smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨a, ha⟩ := exists_inducedBarD_eq_of_homologyπ (e₂.map_eq_zero_iff.1 hθ)
  have hj : kernelToInducedBarF k p 2 (L.iCycles 2 y₀) =
      toInduced k G E 2 (surfaceChain k G (p.ker.subtype.comp e.toMonoidHom)) := by
    rw [hy₀]
    refine (map_surfaceSum (kernelToInducedBarF k p 2).toAddMonoidHom _ _).trans (Eq.trans ?_
      (map_surfaceSum (toInduced k G E 2).toLinearMap.toAddMonoidHom _ _).symm)
    refine Eq.trans ?_ (surfaceSum_comp p.ker.subtype e.toMonoidHom _).symm
    refine surfaceSum_congr fun u _ v => (kernelToInducedBarF_single k p 2 _ _).trans
      (Eq.trans ?_ (toInduced_single _ _ _).symm)
    exact congrArg (single · _) (funext fun i => by fin_cases i <;> rfl)
  refine ⟨c, (toInduced k G E 3).symm (b + a), (toInduced k G E 2).injective ?_⟩
  rw [toInduced_fibreBoundary, LinearEquiv.apply_symm_apply, map_add, hb, ha,
    map_sub (toInduced k G E 2), map_smul (toInduced k G E 2), ← hj, map_sub (L.iCycles 2).hom,
    map_smul (L.iCycles 2).hom, map_sub (kernelToInducedBarF k p 2),
    map_smul (kernelToInducedBarF k p 2)]
  exact sub_add_sub_cancel _ _ _

end Generator

/-- **The value of the class of a central extension** on the fundamental cycle is the exponent in
the product of the commutators of lifts. -/
theorem IsExtensionClass.isFibreValue_surfaceChain {A : Type} [Group A] {q : A →* E} {t : A}
    {e : groupCohomology (Rep.trivial k E k) 2} (he : IsExtensionClass q t e)
    {ι : surfaceGroup g →* E} (hι : ∀ v, p (ι v) = 1) {y y' : Fin g → A}
    (hy : ∀ i, q (y i) = ι (genA i)) (hy' : ∀ i, q (y' i) = ι (genB i)) {m : ℤ}
    (hm : Fin.partialProd (fun i => y i * y' i * (y' i * y i)⁻¹) (Fin.last g) = t ^ m) :
    IsFibreValue p e (surfaceChain k G ι) (m : k) := by
  obtain ⟨z, hz, hsum⟩ := he.exists_cycle_sum (MonoidHom.id E) (fun i => ι (genA i))
    (fun i => ι (genB i)) y y' hy hy' (partialProd_handleWord ι) hm
  exact ⟨fibreBoundary_surfaceChain hι, z, hz.trans (ConcreteCategory.congr_hom
      (groupCohomology.map_id (B := Rep.trivial k E k) 2) e),
    (chainEval_surfaceChain _ ι).trans hsum⟩

/-- Transfers that start at cycles of one value other than zero give one integral. -/
theorem IsTransferIntegral.eq_of_isFibreValue [IsDomain k] (hp : Function.Surjective p) (hg : 1 ≤ g)
    (e : surfaceGroup g ≃* p.ker) {ev : groupCohomology (Rep.trivial k E k) 2} {r : k} (hr : r ≠ 0)
    {T T' : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)} (hv : IsFibreValue p ev (T 0 ![]) r)
    (hv' : IsFibreValue p ev (T' 0 ![]) r) {n : ℕ}
    {a : groupCohomology (Rep.trivial k E k) (n + 2)}
    {b b' : groupCohomology (Rep.trivial k G k) n} (h : IsTransferIntegral p T a b)
    (h' : IsTransferIntegral p T' a b') : b = b' := by
  obtain ⟨e₂⟩ := nonempty_secondHomology_surfaceGroup k hg e
  obtain ⟨hs, f, hf, hfs⟩ := id hv
  refine h.eq_of_boundary hp (fun i hi => isZero_groupHomology_surfaceGroup k hg e _ hi) h'
    (exists_fibreBoundary_eq hp e₂ f hs (by rw [hfs]; exact hr) ?_ ?_)
  · rw [map_sub, hs, hv'.1, sub_zero]
  · rw [map_sub, sub_eq_zero, hfs]
    exact (IsFibreValue.unique ⟨hv'.1, f, hf, rfl⟩ hv').symm

/-- **Integration along a surface**: if a two-class has a value other than zero on the fundamental
cycle, every class has exactly one integral along the fibre for the fundamental class of the fibre
with this value. -/
theorem existsUnique_isFibreIntegral_of_surface [IsDomain k] (hp : Function.Surjective p)
    (hg : 1 ≤ g) (e : surfaceGroup g ≃* p.ker) {ev : groupCohomology (Rep.trivial k E k) 2} {r : k}
    (hr : r ≠ 0)
    (hv : IsFibreValue p ev (surfaceChain k G (p.ker.subtype.comp e.toMonoidHom)) r) {n : ℕ}
    (a : groupCohomology (Rep.trivial k E k) (n + 2)) :
    ∃! b, ∃ T, IsFibreValue p ev (T 0 ![]) r ∧ IsFibreIntegral p T a b := by
  obtain ⟨e₂⟩ := nonempty_secondHomology_surfaceGroup k hg e
  set s := surfaceChain k G (p.ker.subtype.comp e.toMonoidHom)
  obtain ⟨hs, f, hf, hfs⟩ := id hv
  have hcomm : ∀ g : G, fibreBoundary p 1 (translate g s) = 0 := fun g => by
    apply (toInduced k G E 1).injective
    rw [toInduced_fibreBoundary, toInduced_translate, translateChain, Rep.hom_comm_apply,
      ← toInduced_fibreBoundary, hs]
    simp
  obtain ⟨T, hT, hT0⟩ := exists_isTransfer hp
    (fun i hi => isZero_groupHomology_surfaceGroup k hg e _ hi) hs fun g =>
      exists_fibreBoundary_eq hp e₂ f hs (by rw [hfs]; exact hr)
        (by rw [map_sub, hcomm, hs, sub_zero]) (by rw [map_sub, chainEval_translate, sub_self])
  obtain ⟨b, hb⟩ := hT.exists_isTransferIntegral a
  refine ⟨b, ⟨T, hT0 ▸ hv, fun z hz => ?_, fun c d hd => ?_, hb⟩, fun b' ⟨T', hv', _, _, hb'⟩ =>
    hb'.eq_of_isFibreValue hp hg e hr hv' (hT0 ▸ hv) hb⟩
  · rw [hT0]
    exact exists_fibreBoundary_eq_sub_smul_surfaceChain hp hg e hz
  · have h := chainEval_fibreBoundary p (iCocycles (Rep.trivial k E k) 2 f) d
    rw [hd, hT0, map_smul, hfs, TrivialCup.d_iCocycles] at h
    exact (mul_eq_zero.1 (h.trans (chainEval_zero d))).resolve_right hr

end StableMappingClass
