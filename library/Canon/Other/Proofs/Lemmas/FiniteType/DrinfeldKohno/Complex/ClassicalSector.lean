import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.BlockInvariance
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.MiddleSlice
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.Weights
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Fusion

/-!
# The classical sector

Take `p + n + b` places of a module `Y`, with a highest vector of weight `l` on the first `p`,
`n` copies of a summand `V` of `Y` in the middle and a highest vector on the last `b`. The sector
consists of the vectors that are highest of given weights for the prefixes from `p + n` on and
fixed by every operator that commutes with the first block, the middle actions and exchanges and
fixes the inserted vectors. After the rebracketing around the first block, contracting the outer
blocks carries the braid operators of the middle to those of `V^{⊗n}` and maps the sector onto
the vectors of weight `μ` fixed by a given equivariant operator, when `l` is big.

## Main definitions

* `Canon.FiniteType.KZ.IsSectorStabiliser`, `Canon.FiniteType.KZ.classicalSector`.
* `Canon.FiniteType.KZ.sectorMap`: the contraction after the rebracketing.

## Main results

* `Canon.FiniteType.KZ.assocBraid_mem_classicalSector`
* `Canon.FiniteType.KZ.sectorMap_assocBraid`
* `Canon.FiniteType.KZ.exists_mem_classicalSector`
-/

open scoped TensorProduct
open CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.KZ

open SerreAlgebra WeightRepresentation QuantumGroup RootDatum.TriangularModel

variable {I : Type} [DecidableEq I] {D : CartanDatum I} {Y V : Type} [AddCommGroup Y]
  [Module ℂ Y] [LieRingModule (D.lieAlgebra ℂ) Y] [LieModule ℂ (D.lieAlgebra ℂ) Y]
  [AddCommGroup V] [Module ℂ V] {p n b : ℕ}

/-- The places before `m`. -/
def prefixPlaces (N m : ℕ) : Finset (Fin N) := {a | (a : ℕ) < m}

variable (D) in
/-- An operator that commutes with the action of the first block, with the actions and exchanges of
the middle places, and fixes the inserted vectors. -/
structure IsSectorStabiliser (ι : V →ₗ[ℂ] Y) (Q : Module.End ℂ (⨂[ℂ] _ : Fin n, V))
    (x₀ : ⨂[ℂ] _ : Fin p, Y) (c₀ : ⨂[ℂ] _ : Fin b, Y)
    (P : Module.End ℂ (⨂[ℂ] _ : Fin (p + n + b), Y)) : Prop where
  commute_block : ∀ x, Commute P (blockLie D Y (prefixPlaces (p + n + b) p) x)
  commute_middle : ∀ (j : Fin n) (x : D.lieAlgebra ℂ),
    Commute P (placeLie (D.lieAlgebra ℂ) Y (midPlace p b j) x)
  commute_exchange : ∀ (i : Fin (n - 1)) (i' : Fin (p + n + b - 1)), (i' : ℕ) = p + i →
    Commute P (exchange Y i')
  fix : ∀ u, P (middleInsert ι c₀ (x₀ ⊗ₜ Q u)) = middleInsert ι c₀ (x₀ ⊗ₜ Q u)

variable (D) in
/-- The vectors fixed by the stabilisers that are highest of weight `wt k` for the first
`p + n + k` places, `k ≤ b`. -/
def classicalSector (ι : V →ₗ[ℂ] Y) (Q : Module.End ℂ (⨂[ℂ] _ : Fin n, V))
    (x₀ : ⨂[ℂ] _ : Fin p, Y) (c₀ : ⨂[ℂ] _ : Fin b, Y) (wt : ℕ → I → ℤ) :
    Submodule ℂ (⨂[ℂ] _ : Fin (p + n + b), Y) where
  carrier := {s | (∀ P, IsSectorStabiliser D ι Q x₀ c₀ P → P s = s) ∧ ∀ k ≤ b, ∀ i,
    blockLie D Y (prefixPlaces _ (p + n + k)) (genH ℂ (Matrix.of D.a) i) s = (wt k i : ℂ) • s ∧
      blockLie D Y (prefixPlaces _ (p + n + k)) (genE ℂ (Matrix.of D.a) i) s = 0}
  add_mem' {s s'} h h' := ⟨fun P hP => by rw [map_add, h.1 P hP, h'.1 P hP], fun k hk i => by
    rw [map_add, map_add, (h.2 k hk i).1, (h'.2 k hk i).1, (h.2 k hk i).2, (h'.2 k hk i).2,
      smul_add, add_zero]
    exact ⟨rfl, rfl⟩⟩
  zero_mem' := ⟨fun _ _ => map_zero _, fun _ _ _ => by simp⟩
  smul_mem' r s h := ⟨fun P hP => by rw [map_smul, h.1 P hP], fun k hk i => by
    rw [map_smul, map_smul, (h.2 k hk i).1, (h.2 k hk i).2, smul_zero, smul_comm]
    exact ⟨rfl, rfl⟩⟩

variable {ι : V →ₗ[ℂ] Y} {f : Y →ₗ[ℂ] V} {Q : Module.End ℂ (⨂[ℂ] _ : Fin n, V)}
  {x₀ : ⨂[ℂ] _ : Fin p, Y} {c₀ : ⨂[ℂ] _ : Fin b, Y} {φ : Module.Dual ℂ (⨂[ℂ] _ : Fin p, Y)}
  {ψ : Module.Dual ℂ (⨂[ℂ] _ : Fin b, Y)} {wt : ℕ → I → ℤ}
  {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} {ℏ : ℂ}

/-- An operator that commutes with the stabilisers and with the actions of the prefixes from
`p + n` on keeps the sector. -/
theorem mem_classicalSector_of_commute {A : Module.End ℂ (⨂[ℂ] _ : Fin (p + n + b), Y)}
    (hP : ∀ P, IsSectorStabiliser D ι Q x₀ c₀ P → Commute A P)
    (hk : ∀ k ≤ b, ∀ x, Commute A (blockLie D Y (prefixPlaces _ (p + n + k)) x))
    {s : ⨂[ℂ] _ : Fin (p + n + b), Y} (hs : s ∈ classicalSector D ι Q x₀ c₀ wt) :
    A s ∈ classicalSector D ι Q x₀ c₀ wt :=
  ⟨fun P h => by rw [← Module.End.mul_apply, ← (hP P h).eq, Module.End.mul_apply, hs.1 P h],
    fun k h i => by
      simp only [← Module.End.mul_apply, ← (hk k h _).eq]
      simp [Module.End.mul_apply, (hs.2 k h i).1, (hs.2 k h i).2]⟩

/-- A stabiliser commutes with the action at a middle place. -/
theorem commute_placeLie_of_stabiliser {P : Module.End ℂ (⨂[ℂ] _ : Fin (p + n + b), Y)}
    (hP : IsSectorStabiliser D ι Q x₀ c₀ P) {a : Fin (p + n + b)} (h₁ : p ≤ (a : ℕ))
    (h₂ : (a : ℕ) < p + n) (x : D.lieAlgebra ℂ) : Commute P (placeLie (D.lieAlgebra ℂ) Y a x) := by
  rw [show a = midPlace p b ⟨a - p, by omega⟩ from Fin.ext (by simp [midPlace]; omega)]
  exact hP.commute_middle _ x

/-- The action of a prefix that contains the first block and part of the middle. -/
theorem commute_prefix_of_stabiliser {P : Module.End ℂ (⨂[ℂ] _ : Fin (p + n + b), Y)}
    (hP : IsSectorStabiliser D ι Q x₀ c₀ P) {S : Finset (Fin (p + n + b))}
    (hS : ∀ a : Fin (p + n + b), (a : ℕ) < p → a ∈ S) (hS' : ∀ a ∈ S, (a : ℕ) < p + n)
    (x : D.lieAlgebra ℂ) : Commute P (blockLie D Y S x) := by
  rw [← Finset.sdiff_union_of_subset (s₁ := prefixPlaces (p + n + b) p) (s₂ := S)
    fun a ha => hS a (Finset.mem_filter.1 ha).2, blockLie_union Finset.sdiff_disjoint]
  refine Commute.add_right (Commute.sum_right _ _ _ fun a ha => ?_) (hP.commute_block x)
  simp only [prefixPlaces, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  exact commute_placeLie_of_stabiliser hP (not_lt.1 ha.2) (hS' a ha.1) x

/-- The action of a prefix from `p + n` on, on an inserted tensor. -/
theorem blockLie_middleInsert [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V]
    (hι : ∀ (x : D.lieAlgebra ℂ) v, ι ⁅x, v⁆ = ⁅x, ι v⁆) (k : ℕ) (x : D.lieAlgebra ℂ)
        (c : ⨂[ℂ] _ : Fin b, Y)
    (a : ⨂[ℂ] _ : Fin p, Y) (u : ⨂[ℂ] _ : Fin n, V) :
    blockLie D Y (prefixPlaces _ (p + n + k)) x (middleInsert ι c (a ⊗ₜ u)) =
      middleInsert ι c (blockLie D Y Finset.univ x a ⊗ₜ u) +
        middleInsert ι c (a ⊗ₜ blockLie D V Finset.univ x u) +
          middleInsert ι (blockLie D Y (prefixPlaces b k) x c) (a ⊗ₜ u) := by
  simp only [blockLie_apply, prefixPlaces, Finset.sum_filter, LinearMap.sum_apply,
    Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, map_sum]
  simp only [LinearMap.add_apply, LinearMap.sum_apply]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun j _ => ?_)) ?_
  · rw [if_pos (show (j : ℕ) < p + n + k by omega), placeLie_apply, placeLie_apply,
      middleInsert_placeEnd_left]
  · have h : ι ∘ₗ LieModule.toEnd ℂ (D.lieAlgebra ℂ) V x =
        LieModule.toEnd ℂ (D.lieAlgebra ℂ) Y x ∘ₗ ι := LinearMap.ext fun v => by simp [hι]
    rw [if_pos (show p + (j : ℕ) < p + n + k by omega), placeLie_apply, placeLie_apply,
      middleInsert_placeEnd_mid h]
    rfl
  · rw [middleInsert_apply ι (∑ d, _), TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← middleInsert_apply]
    simp only [add_lt_add_iff_left]
    split_ifs with h
    · rw [placeLie_apply, placeLie_apply, middleInsert_placeEnd_right]
    · simp [middleInsert]

/-- The action of a part of the first block, on an inserted tensor. -/
theorem blockLie_first_middleInsert {k : ℕ} (hk : k ≤ p) (x : D.lieAlgebra ℂ)
    (c : ⨂[ℂ] _ : Fin b, Y) (a : ⨂[ℂ] _ : Fin p, Y) (u : ⨂[ℂ] _ : Fin n, V) :
    blockLie D Y (prefixPlaces _ k) x (middleInsert ι c (a ⊗ₜ u)) =
      middleInsert ι c (blockLie D Y (prefixPlaces p k) x a ⊗ₜ u) := by
  simp only [blockLie_apply, prefixPlaces, Finset.sum_filter, LinearMap.sum_apply,
    Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd, TensorProduct.sum_tmul, map_sum]
  have h₂ : ∀ j : Fin n, ¬ p + (j : ℕ) < k := fun j => by omega
  have h₃ : ∀ j : Fin b, ¬ p + n + (j : ℕ) < k := fun j => by omega
  simp only [h₂, h₃, if_false, Finset.sum_const_zero, add_zero, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [placeLie_apply, placeLie_apply, middleInsert_placeEnd_left]
  · simp

variable [FiniteDimensional ℂ Y]

variable (ℏ) in
/-- The contraction of the outer blocks after the rebracketing around the first block. -/
def sectorMap (φ : Module.Dual ℂ (⨂[ℂ] _ : Fin p, Y)) (f : Y →ₗ[ℂ] V)
    (ψ : Module.Dual ℂ (⨂[ℂ] _ : Fin b, Y)) (t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ) :
    (⨂[ℂ] _ : Fin (p + n + b), Y) →ₗ[ℂ] ⨂[ℂ] _ : Fin n, V :=
  middleSlice φ f ψ ∘ₗ rebracket Y (p + n + b) p t ℏ (p + n)

variable (hℏ : ℏ ∈ braidDomain Y (p + n + b) t)
include hℏ

/-- The braid operators of the middle places keep the sector. -/
theorem assocBraid_mem_classicalSector
    (hinv : ∀ z, TensorProduct.map (LieAlgebra.ad ℂ (D.lieAlgebra ℂ) z) LinearMap.id t +
      TensorProduct.map LinearMap.id (LieAlgebra.ad ℂ (D.lieAlgebra ℂ) z) t = 0)
    (i : Fin (n - 1)) {i' : Fin (p + n + b - 1)} (h : (i' : ℕ) = p + i)
    {s : ⨂[ℂ] _ : Fin (p + n + b), Y} (hs : s ∈ classicalSector D ι Q x₀ c₀ wt) :
    assocBraid Y t i' ℏ s ∈ classicalSector D ι Q x₀ c₀ wt := by
  have hl : (BraidGroup.left i' : ℕ) = p + i := h
  have hr : (BraidGroup.right i' : ℕ) = p + i + 1 := by simp [BraidGroup.right, h]
  have hi := i.isLt
  refine mem_classicalSector_of_commute (fun P hP => (commute_assocBraidFrom hℏ (by simp)
    (hP.commute_exchange i i' h) ?_ ?_).symm) (fun k _ x => (commute_assocBraidFrom hℏ (by simp)
      ?_ ?_ ?_).symm) hs
  · rw [blockSum_eq_pairProduct t (by simp)]
    refine commute_pairProduct_of_forall (commute_prefix_of_stabiliser hP (fun a ha => by
      simp [Fin.lt_def, hl]; omega) fun a ha => by simp [Fin.lt_def, hl] at ha; omega)
      (fun x => Commute.sum_right _ _ _ fun a ha => ?_) t
    obtain rfl := Finset.mem_singleton.1 ha
    exact commute_placeLie_of_stabiliser hP (by omega) (by omega) x
  · rw [chord_eq_pairProduct t (left_ne_right i')]
    exact commute_pairProduct_of_forall
      (fun x => commute_placeLie_of_stabiliser hP (by omega) (by omega) x)
      (fun x => commute_placeLie_of_stabiliser hP (by omega) (by omega) x) t
  · simp only [blockLie_apply, Commute, SemiconjBy, Finset.sum_mul, Finset.mul_sum, placeLie_apply,
      exchange_mul_placeEnd]
    refine (Finset.sum_equiv (Equiv.swap (BraidGroup.left i') (BraidGroup.right i'))
      (fun a => ?_) fun a _ => rfl).symm
    simp only [prefixPlaces, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.swap_apply_def]
    split_ifs <;> simp_all <;> omega
  · exact (commute_blockSum_blockLie hinv (by simp) (fun a ha => by
      simp [prefixPlaces, Fin.lt_def, hl] at ha ⊢; omega) (fun a ha => by
      simp [prefixPlaces] at ha ⊢; subst ha; omega) x).symm
  · rw [← blockSum_singleton]
    exact (commute_blockSum_blockLie hinv (by simpa using left_ne_right i') (fun a ha => by
      simp [prefixPlaces] at ha ⊢; subst ha; omega) (fun a ha => by
      simp [prefixPlaces] at ha ⊢; subst ha; omega) x).symm

/-- The contraction after the rebracketing carries the braid operators of the middle places to
those of the middle factors. -/
theorem sectorMap_assocBraid [FiniteDimensional ℂ V] [LieRingModule (D.lieAlgebra ℂ) V]
    [LieModule ℂ (D.lieAlgebra ℂ) V]
    (ht : IsQuasitriangularTensor t) (hf : ∀ (x : D.lieAlgebra ℂ) y, f ⁅x, y⁆ = ⁅x, f y⁆)
    (hℏ' : ℏ ∈ braidDomain V n t)
    (i : Fin (n - 1)) {i' : Fin (p + n + b - 1)} (h : (i' : ℕ) = p + i)
    (s : ⨂[ℂ] _ : Fin (p + n + b), Y) :
    sectorMap ℏ φ f ψ t (assocBraid Y t i' ℏ s) =
      assocBraid V t i ℏ (sectorMap ℏ φ f ψ t s) := by
  have hi := i.isLt
  have e := LinearMap.congr_fun
    (rebracket_mul_assocBraid (p := p) ht hℏ (i := i') (by omega) (m := p + n) (by omega)) s
  have e' := LinearMap.congr_fun (middleSlice_comp_assocBraidFrom (φ := φ) (ψ := ψ) hf hℏ hℏ' i h)
    (rebracket Y (p + n + b) p t ℏ (p + n) s)
  simp only [Module.End.mul_apply, LinearMap.comp_apply] at e e'
  rw [sectorMap, LinearMap.comp_apply, LinearMap.comp_apply, e, e']

section Existence

variable [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V]
  [FiniteDimensional ℂ V] {l μ : I → ℤ}

/-- For big `l` every vector of weight `μ` fixed by an equivariant operator is the
contraction of a vector of the sector. -/
theorem exists_mem_classicalSector [Fintype I] (hD : D.IsFiniteType)
    (hinv : ∀ z, TensorProduct.map (LieAlgebra.ad ℂ (D.lieAlgebra ℂ) z) LinearMap.id t +
      TensorProduct.map LinearMap.id (LieAlgebra.ad ℂ (D.lieAlgebra ℂ) z) t = 0)
    (hι : ∀ (x : D.lieAlgebra ℂ) v, ι ⁅x, v⁆ = ⁅x, ι v⁆) (hfι : ∀ v, f (ι v) = v)
    (hQ : ∀ x, Commute Q (blockLie D V Finset.univ x))
    (hl : D.weightLattice.IsDominant l)
    (hbig : IsBig ((ofLieModule V hD).tensorPower n) l)
    (hx₀ : ∀ i, blockLie D Y Finset.univ (genH ℂ (Matrix.of D.a) i) x₀ = (l i : ℂ) • x₀ ∧
      blockLie D Y Finset.univ (genE ℂ (Matrix.of D.a) i) x₀ = 0)
    (hφ₀ : φ x₀ = 1)
    (hφ : ∀ i, φ ∘ₗ blockLie D Y Finset.univ (genH ℂ (Matrix.of D.a) i) = (l i : ℂ) • φ)
    (hc₀ : ∀ k ≤ b, ∀ i, blockLie D Y (prefixPlaces b k) (genH ℂ (Matrix.of D.a) i) c₀ =
      ((wt k i - l i - μ i : ℤ) : ℂ) • c₀ ∧
        blockLie D Y (prefixPlaces b k) (genE ℂ (Matrix.of D.a) i) c₀ = 0)
    (hψ₀ : ψ c₀ = 1) {u : ⨂[ℂ] _ : Fin n, V}
    (hu : ∀ i, blockLie D V Finset.univ (genH ℂ (Matrix.of D.a) i) u = (μ i : ℂ) • u)
    (hQu : Q u = u) :
    ∃ s ∈ classicalSector D ι Q x₀ c₀ wt, sectorMap ℏ φ f ψ t s = u := by
  obtain ⟨L, v, ξ, hL⟩ := exists_isHighest_one (k := ℂ) hD hl
  let ey := modulePowerEquiv Y hD p
  let ev := modulePowerEquiv V hD n
  have hy : ∀ x w, ey (serreAction _ x w) = blockLie D Y Finset.univ x (ey w) := fun x w =>
    modulePowerEquiv_serreAction hD x p w
  have hv : ∀ x w, ev (serreAction _ x w) = blockLie D V Finset.univ x (ev w) := fun x w =>
    modulePowerEquiv_serreAction hD x n w
  obtain ⟨g, hg⟩ := hL.desc ((ofLieModule Y hD).tensorPower p) (ey.symm x₀)
    (mem_weightSpace_of_genH fun i => ey.injective (by
      rw [hy, map_smul, LinearEquiv.apply_symm_apply, (hx₀ i).1]))
    (fun i => ey.injective (by
      rw [← (serreAction_gen _ i).2.1, hy, LinearEquiv.apply_symm_apply, (hx₀ i).2, map_zero]))
  set e : L.space →ₗ[ℂ] ⨂[ℂ] _ : Fin p, Y := ey.toLinearMap ∘ₗ g.toLinearMap with he
  have hev : e v = x₀ := by simp [he, hg]
  have hes : ∀ x a, e (serreAction L x a) = blockLie D Y Finset.univ x (e a) := fun x a => by
    simp only [he, LinearMap.comp_apply, LinearEquiv.coe_coe, map_serreAction, hy]
  have hξ : ∀ a, φ (e a) = ξ a := by
    refine LinearMap.congr_fun (f := φ ∘ₗ e) (g := ξ) (L.ext_weight fun ν a ha => ?_)
    rcases eq_or_ne ν l with rfl | hne
    · have hev' := hL.eq_smul_top hD ha
      rw [hev', map_smul, map_smul, LinearMap.comp_apply, hev, hφ₀, hL.apply_self]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    rw [LinearMap.comp_apply, hL.apply_of_ne ν hne a ha]
    have h := LinearMap.congr_fun (hφ i) (e a)
    rw [LinearMap.comp_apply, ← hes, (serreAction_gen L i).1,
      WeightRepresentation.weightScalar_apply _ _ ha, map_smul, map_smul, LinearMap.smul_apply,
      ← sub_eq_zero, ← sub_smul, smul_eq_zero] at h
    exact h.resolve_left fun h' => hi (Int.cast_injective (sub_eq_zero.1 h'))
  have hu' : ev.symm u ∈ ((ofLieModule V hD).tensorPower n).weightSpace μ :=
    mem_weightSpace_of_genH fun i => ev.injective (by
      rw [hv, map_smul, LinearEquiv.apply_symm_apply, hu i])
  obtain ⟨s', hs', hslice⟩ := hL.exists_singular hD hbig hu'
  let G : L.space ⊗[ℂ] ((ofLieModule V hD).tensorPower n).space →ₗ[ℂ]
      ⨂[ℂ] _ : Fin (p + n + b), Y :=
    middleInsert ι c₀ ∘ₗ TensorProduct.map e (Q ∘ₗ ev.toLinearMap)
  have hGk : ∀ k x (r : ℂ), blockLie D Y (prefixPlaces b k) x c₀ = r • c₀ → ∀ z,
      blockLie D Y (prefixPlaces _ (p + n + k)) x (G z) =
        G (serreAction (L.tensor ((ofLieModule V hD).tensorPower n)) x z) + r • G z := by
    intro k x r hr z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a a' ha ha' =>
      rw [map_add, map_add, ha, ha', map_add, map_add, smul_add]
      abel
    | tmul a w =>
      have hQw := LinearMap.congr_fun (hQ x).eq (ev w)
      simp only [Module.End.mul_apply] at hQw
      rw [serreAction_tensor]
      simp only [G, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.add_apply,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add, LinearEquiv.coe_coe]
      rw [blockLie_middleInsert hι k, hes, hv, hQw, hr]
      congr 1
      simp [middleInsert]
  have hGs : ∀ k ≤ b, ∀ i,
      blockLie D Y (prefixPlaces _ (p + n + k)) (genH ℂ (Matrix.of D.a) i) (G s') =
          (wt k i : ℂ) • G s' ∧
        blockLie D Y (prefixPlaces _ (p + n + k)) (genE ℂ (Matrix.of D.a) i) (G s') = 0 := by
    intro k hk i
    obtain ⟨hH, hE⟩ := hc₀ k hk i
    obtain ⟨hw, hw'⟩ := mem_singular.1 hs'
    refine ⟨?_, ?_⟩
    · rw [hGk k _ _ hH, (serreAction_gen _ i).1, WeightRepresentation.weightScalar_apply _ _ hw,
        map_smul, ← add_smul]
      congr 1
      simp only [Pi.add_apply]
      push_cast
      ring
    · rw [hGk k _ 0 (hE.trans (zero_smul ℂ c₀).symm), (serreAction_gen _ i).2.1, hw', map_zero,
        zero_smul, add_zero]
  have hGfix : ∀ P, IsSectorStabiliser D ι Q x₀ c₀ P → ∀ z, P (G z) = G z := by
    intro P hP z
    let S : Submodule ℂ L.space :=
      { carrier := {a | ∀ u, P (middleInsert ι c₀ (e a ⊗ₜ Q u)) = middleInsert ι c₀ (e a ⊗ₜ Q u)}
        add_mem' := fun {a a'} ha ha' u => by
          rw [map_add, TensorProduct.add_tmul, map_add, map_add, ha u, ha' u]
        zero_mem' := fun u => by simp
        smul_mem' := fun r a ha u => by
          rw [map_smul, ← TensorProduct.smul_tmul', map_smul, map_smul, ha u] }
    have hS : ∀ x, ∀ a ∈ S, serreAction L x a ∈ S := fun x a ha u => by
      rw [hes, ← show prefixPlaces p p = Finset.univ from Finset.filter_true_of_mem fun a _ =>
          a.isLt,
        ← blockLie_first_middleInsert le_rfl, ← Module.End.mul_apply, (hP.commute_block x).eq,
        Module.End.mul_apply, ha u]
    have htop : ∀ y, ∀ a ∈ S, L.lower y a ∈ S := by
      intro y
      induction y using Pos.induction with
      | algebraMap r =>
        intro a ha
        rw [AlgHom.commutes, Module.algebraMap_end_apply]
        exact S.smul_mem r ha
      | theta i =>
        intro a ha
        rw [lower_theta, ← (serreAction_gen L i).2.2]
        exact hS _ a ha
      | mul a a' ha ha' => exact fun z hz => by rw [map_mul]; exact ha _ (ha' _ hz)
      | add a a' ha ha' => exact fun z hz => by rw [map_add]; exact S.add_mem (ha _ hz) (ha' _ hz)
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a a' ha ha' => rw [map_add, map_add, ha, ha']
    | tmul a w =>
      obtain ⟨y, rfl⟩ := hL.generated a
      exact htop y v (fun u => by rw [hev]; exact hP.fix u) (ev w)
  obtain ⟨R, hR⟩ := isUnit_rebracket (p := p) hℏ (p + n)
  have hcomm : ∀ {X : Module.End ℂ (⨂[ℂ] _ : Fin (p + n + b), Y)},
      Commute X (rebracket Y (p + n + b) p t ℏ (p + n)) →
        Commute (↑R⁻¹ : Module.End ℂ (⨂[ℂ] _ : Fin (p + n + b), Y)) X :=
    fun h => (Commute.units_inv_right (hR ▸ h)).symm
  refine ⟨(↑R⁻¹ : Module.End ℂ _) (G s'), mem_classicalSector_of_commute
    (fun P hP => hcomm (commute_rebracket_of_forall hℏ hP.commute_block
      fun a x h₁ h₂ => commute_placeLie_of_stabiliser hP h₁ h₂ x))
    (fun k _ x => hcomm (commute_rebracket_blockLie hinv hℏ (fun a ha => by
      simp [prefixPlaces]; omega) x).symm)
    ⟨fun P hP => hGfix P hP s', hGs⟩, ?_⟩
  have hRinv : rebracket Y (p + n + b) p t ℏ (p + n)
      ((↑R⁻¹ : Module.End ℂ _) (G s')) = G s' := by
    rw [← hR, ← Module.End.mul_apply, R.mul_inv, Module.End.one_apply]
  have hslice' : middleSlice φ f ψ (G s') = Q (ev (slice _ ξ s')) := by
    clear hs' hslice hRinv hGs
    induction s' using TensorProduct.induction_on with
    | zero => simp
    | add a a' ha ha' =>
      rw [map_add G, map_add, ha, ha', map_add (slice _ ξ), map_add ev, map_add Q]
    | tmul a w =>
      simp only [G, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
        middleSlice_middleInsert hfι, hξ, hψ₀, mul_one, slice_tmul, map_smul]
  rw [sectorMap, LinearMap.comp_apply, hRinv, hslice', hslice, LinearEquiv.apply_symm_apply, hQu]

end Existence

end Canon.FiniteType.KZ

end
