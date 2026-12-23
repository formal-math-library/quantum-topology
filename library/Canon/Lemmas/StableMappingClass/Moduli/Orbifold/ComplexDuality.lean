/-
Duality of the fundamental cycle with complex coefficients.
-/
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.ChartDuality
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Duality with complex coefficients

If the pairing of a cycle `z` detects the coboundaries on an open set `W` of a compact space,
then every integral cycle `w` of `W` has a dual cocycle `ψ` with compact support in `W`: some
multiple of every cap product with `z` is an integral cycle, and a functional killing those
cycles would be a cocycle orthogonal to the cohomology with compact support.  The identity
`⟨γ ∪ ψ, z⟩ = ⟨γ, w⟩` then holds for complex cocycles `γ` as well, since both sides commute with
every `ℚ`-linear functional of `ℂ`.  A complex cocycle is a coboundary when it vanishes on every
integral cycle, so these classes make the pairing with `z` perfect.

## Main results

* `StableMappingClass.Moduli.IsCycleDualityOn.exists_dual_cocycle`: the dual cocycle.
* `StableMappingClass.Moduli.mem_singularCoboundariesB_of_forall`: detection on cycles.
* `StableMappingClass.Moduli.IsOrbifoldAtlas.isCycleDualityOn`: the fundamental cycle of a
  compact atlas gives duality on every open subset.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set

universe u

noncomputable section

namespace StableMappingClass.Moduli

section Complex

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- A complex cocycle which vanishes on every integral cycle is a coboundary. -/
theorem mem_singularCoboundariesB_of_forall {k : ℕ} {φ : singularCochain X ℂ k}
    (h : ∀ w : singularChain X k, singularChainBoundary X k w = 0 →
      Finsupp.linearCombination ℤ φ w = 0) :
    φ ∈ singularCoboundariesB ℂ X ℂ k := by
  cases k with
  | zero =>
    refine mem_singularCoboundaries_zero_iff.2 (funext fun σ => ?_)
    have h1 := h (Finsupp.single σ 1) rfl
    rwa [Finsupp.linearCombination_single, one_smul] at h1
  | succ m =>
    obtain ⟨χ, -, hχ⟩ := AlgebraicTopology.exists_isVanishingOn_coboundary_eq (R := ℂ) (S := (∅
      : Set X))
      (Module.Baer.of_divisible ℂ) (φ := φ) fun w hw => h w (Finsupp.support_eq_empty.1
        (Finset.eq_empty_of_forall_notMem fun σ hσ =>
          (mem_singularChainsIn_iff _).1 (mem_relativeCycles.1 hw) σ hσ (Classical.arbitrary _)))
    exact ⟨χ, hχ⟩

/-- An additive map commutes with the coboundary. -/
theorem singularCoboundary_comp_linearMap {k : ℕ} (f : ℂ →ₗ[ℚ] ℚ) (φ : singularCochain X ℂ k) :
    singularCoboundary ℚ X ℚ k (f ∘ φ) = f ∘ singularCoboundary ℂ X ℂ k φ := by
  funext σ
  simp only [singularCoboundary_apply_eq_sum, Function.comp_apply, map_sum, map_zsmul]

/-- An additive map commutes with the evaluation on integral chains. -/
theorem linearCombination_comp_linearMap {k : ℕ} (f : ℂ →ₗ[ℚ] ℚ) (φ : singularCochain X ℂ k)
    (c : singularChain X k) :
    Finsupp.linearCombination ℤ (f ∘ φ : singularCochain X ℚ k) c =
      f (Finsupp.linearCombination ℤ φ c) :=
  (Finsupp.apply_linearCombination ℤ f.toAddMonoidHom.toIntLinearMap φ c).symm

/-- An additive map commutes with the cup product by a rational cochain on the right. -/
theorem comp_cochainCupAux_cast_right {k l : ℕ} (f : ℂ →ₗ[ℚ] ℚ) (γ : singularCochain X ℂ l)
    (φ : singularCochain X ℚ k) :
    f ∘ cochainCupAux (LinearMap.mul ℂ ℂ) l k n γ (fun σ => (φ σ : ℂ)) =
      cochainCupAux (LinearMap.mul ℚ ℚ) l k n (f ∘ γ) φ := by
  funext σ
  simp only [Function.comp_apply, cochainCupAux, LinearMap.mk₂_apply, LinearMap.mul_apply']
  rw [mul_comm (γ _), show (φ _ : ℂ) * γ _ = (φ _ : ℚ) • γ _ from (Rat.smul_def _ _).symm,
    map_smul, smul_eq_mul, mul_comm]

/-- An additive map commutes with the cup product by a rational cochain on the left. -/
theorem comp_cochainCupAux_cast_left {k l : ℕ} (f : ℂ →ₗ[ℚ] ℚ) (ψ : singularCochain X ℚ l)
    (u : singularCochain X ℂ k) :
    f ∘ cochainCupAux (LinearMap.mul ℂ ℂ) l k n (fun σ => (ψ σ : ℂ)) u =
      cochainCupAux (LinearMap.mul ℚ ℚ) l k n ψ (f ∘ u) := by
  funext σ
  simp only [Function.comp_apply, cochainCupAux, LinearMap.mk₂_apply, LinearMap.mul_apply']
  rw [show (ψ _ : ℂ) * u _ = (ψ _ : ℚ) • u _ from (Rat.smul_def _ _).symm, map_smul, smul_eq_mul]

section Rational

variable [T2Space X] {z : singularChain X n} (hz : singularChainBoundary X n z = 0) {W : Set X}
  (hW : IsOpen W) {k l : ℕ} (hlk : l + k = n)

include hz hW hlk

/-- Some non-zero multiple of the cap product of a cocycle with compact support in `W` with the
cycle is an integral cycle of `W`. -/
theorem exists_cycle_cyclePairing_eq {φ : singularCochain X ℚ k}
    (hφ : φ ∈ compactSupportCocycles W k) :
    ∃ (D : ℤ) (y : singularChain X l), D ≠ 0 ∧ y ∈ singularChainsIn X W l ∧
      singularChainBoundary X l y = 0 ∧ ∀ γ ∈ cocyclesOn W l,
        Finsupp.linearCombination ℤ γ y = (D : ℚ) * cyclePairing z W γ φ := by
  classical
  obtain ⟨K, c, hK, hKW, hφK, hc, hcK⟩ :=
    exists_chain_of_mem_compactSupportCochains hz hW hφ.1
  have hδ := (mem_compactSupportCocycles.1 hφ).2
  let S := TopCat.toSSet.obj (TopCat.of X)
  let r : S _⦋n⦌ → ℚ := fun s => φ (S.map (backFace k n).op s)
  let D : ℤ := ∏ s ∈ c.support, ((r s).den : ℤ)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => Int.natCast_ne_zero.2 (r s).den_ne_zero
  have hint : ∀ s ∈ c.support, ∃ m : ℤ, (m : ℚ) = D * r s := fun s hs => by
    refine ⟨(r s).num * ∏ t ∈ c.support.erase s, ((r t).den : ℤ), ?_⟩
    simp only [D]
    rw [← Finset.mul_prod_erase _ _ hs]
    push_cast
    rw [mul_comm ((r s).den : ℚ), mul_assoc, Rat.den_mul_eq_num, mul_comm]
  choose m hm using hint
  let y : singularChain X l := ∑ s ∈ c.support.attach,
    Finsupp.single (S.map (frontFace l n).op s.1) (c s.1 * m s.1 s.2)
  have hval : ∀ γ : singularCochain X ℚ l, Finsupp.linearCombination ℤ γ y =
      (D : ℚ) * Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℚ ℚ) l k n γ φ) c := fun γ => by
    simp only [y, map_sum, Finsupp.linearCombination_single]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_attach c.support]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [cochainCupAux, LinearMap.mk₂_apply, LinearMap.mul_apply', zsmul_eq_mul,
      Int.cast_mul, hm s.1 s.2]
    change (c s.1 : ℚ) * ((D : ℚ) * φ (S.map (backFace k n).op s.1)) * _ = _
    ring
  refine ⟨D, y, hD, Submodule.sum_mem _ fun s _ => ?_, ?_, fun γ hγ => by
    rw [hval γ, cyclePairing_eq hz hW hlk hγ hδ hK hKW hφK hc hcK]⟩
  · refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) _
    exact (mem_singularChainsIn_iff c).1 hc s.1 s.2 _
  · cases l with
    | zero => rfl
    | succ i =>
      refine Finsupp.ext fun ρ => ?_
      let β : singularCochain X ℚ i := Pi.single ρ 1
      have hβ : singularCoboundary ℚ X ℚ i β ∈ coboundariesOn W (i + 1) :=
        mem_coboundariesOn_succ.2 ⟨β, fun σ _ => by rw [Pi.sub_apply, sub_self]⟩
      have h1 := hval (singularCoboundary ℚ X ℚ i β)
      rw [← cyclePairing_eq hz hW hlk (coboundariesOn_le_cocyclesOn W _ hβ) hδ hK hKW hφK hc hcK,
        cyclePairing_eq_zero_of_mem_coboundariesOn hz hW hlk hβ hφ, mul_zero,
        linearCombination_singularCoboundary_eq] at h1
      rw [Finsupp.linearCombination_apply, Finsupp.sum_eq_single ρ
        (fun τ _ hτ => by simp [β, hτ]) (fun _ => zero_smul ℤ _)] at h1
      simpa [β] using h1

/-- **The rational dual cocycle of a cycle in `W`.** -/
theorem IsCycleDualityOn.exists_compactSupport_dual (h : IsCycleDualityOn z W)
    {w : singularChain X l} (hwW : w ∈ singularChainsIn X W l)
    (hw : singularChainBoundary X l w = 0) :
    ∃ φ ∈ compactSupportCocycles W k, ∀ γ ∈ cocyclesOn W l,
      cyclePairing z W γ φ = Finsupp.linearCombination ℤ γ w := by
  let M : Submodule ℤ (singularChain X l) :=
    { carrier := {y | ∃ φ ∈ compactSupportCocycles W k, ∀ γ ∈ cocyclesOn W l,
        cyclePairing z W γ φ = Finsupp.linearCombination ℤ γ y}
      zero_mem' := ⟨0, Submodule.zero_mem _, fun γ hγ => by
        rw [map_zero, ← zero_smul ℚ (0 : singularCochain X ℚ k),
          cyclePairing_smul_right hz hW hlk 0 hγ (Submodule.zero_mem _), zero_mul]⟩
      add_mem' := by
        rintro y y' ⟨φ, hφ, h1⟩ ⟨φ', hφ', h2⟩
        exact ⟨φ + φ', Submodule.add_mem _ hφ hφ', fun γ hγ => by
          rw [cyclePairing_add_right hz hW hlk hγ hφ hφ', h1 γ hγ, h2 γ hγ, map_add]⟩
      smul_mem' := by
        rintro a y ⟨φ, hφ, h1⟩
        exact ⟨(a : ℚ) • φ, Submodule.smul_mem _ _ hφ, fun γ hγ => by
          rw [cyclePairing_smul_right hz hW hlk _ hγ hφ, h1 γ hγ, map_zsmul, zsmul_eq_mul]⟩ }
  by_contra hcon
  have hwM : w ∉ M := hcon
  -- an integral multiple of the cycle is not in `M` either
  have hsat : ∀ a : ℤ, a • w ∈ M → a = 0 := fun a ⟨φ, hφ, h1⟩ => by
    by_contra ha
    refine hwM ⟨(a : ℚ)⁻¹ • φ, Submodule.smul_mem _ _ hφ, fun γ hγ => ?_⟩
    rw [cyclePairing_smul_right hz hW hlk _ hγ hφ, h1 γ hγ, map_zsmul, zsmul_eq_mul,
      inv_mul_cancel_left₀ (Int.cast_ne_zero.2 ha)]
  obtain ⟨e, he⟩ := exists_linearMap_comp_eq_of_ker_le (Module.Baer.of_divisible ℚ)
    ((LinearMap.id.smulRight w).coprod M.subtype)
    ((Int.castAddHom ℚ).toIntLinearMap.comp (LinearMap.fst ℤ ℤ M)) (by
      rintro ⟨a, y⟩ hay
      rw [LinearMap.mem_ker, LinearMap.coprod_apply] at hay
      change a • w + (y : singularChain X l) = 0 at hay
      have ha := hsat a (by rw [eq_neg_of_add_eq_zero_left hay]; exact Submodule.neg_mem _ y.2)
      simp [LinearMap.mem_ker, ha])
  have hew : e w = 1 := by simpa using LinearMap.congr_fun he (1, 0)
  have heM : ∀ y ∈ M, e y = 0 := fun y hy => by
    simpa using LinearMap.congr_fun he (0, ⟨y, hy⟩)
  have hγ : cochainOfLinearMap e ∈ cocyclesOn W l := mem_cocyclesOn.2 fun τ hτ => by
    rw [singularCoboundary_cochainOfLinearMap_apply]
    refine heM _ ⟨0, Submodule.zero_mem _, fun γ hγ => ?_⟩
    rw [← zero_smul ℚ (0 : singularCochain X ℚ k),
      cyclePairing_smul_right hz hW hlk 0 hγ (Submodule.zero_mem _), zero_mul,
      ← linearCombination_singularCoboundary_eq (R := ℚ), Finsupp.linearCombination_single,
      one_smul]
    exact (mem_cocyclesOn.1 hγ τ hτ).symm
  have hex := h.mem_coboundariesOn hγ fun q hq φ hφ => by
    obtain rfl : q = k := by omega
    obtain ⟨D, y, hD, -, -, hy⟩ := exists_cycle_cyclePairing_eq hz hW hlk hφ
    have h1 := hy _ hγ
    rw [linearCombination_cochainOfLinearMap, heM y ⟨(D : ℚ) • φ, Submodule.smul_mem _ _ hφ,
      fun γ hγ => by rw [cyclePairing_smul_right hz hW hlk _ hγ hφ, hy γ hγ]⟩] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (Int.cast_ne_zero.2 hD)
  have h0 := linearCombination_eq_zero_of_mem_coboundariesOn hex hwW hw
  rw [linearCombination_cochainOfLinearMap, hew] at h0
  exact one_ne_zero h0

/-- **The dual cocycle of a cycle in `W`**, with complex coefficients. -/
theorem IsCycleDualityOn.exists_dual_cocycle [CompactSpace X] (h : IsCycleDualityOn z W)
    {w : singularChain X l} (hwW : w ∈ singularChainsIn X W l)
    (hw : singularChainBoundary X l w = 0) :
    ∃ ψ ∈ singularCocyclesB ℂ X ℂ k, (∃ V, IsOpen V ∧ Wᶜ ⊆ V ∧ IsVanishingOn ψ V) ∧
      ∀ γ ∈ singularCocyclesB ℂ X ℂ l,
        Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℂ ℂ) l k n γ ψ) z =
          Finsupp.linearCombination ℤ γ w := by
  obtain ⟨φ, hφ, hdual⟩ := h.exists_compactSupport_dual hz hW hlk hwW hw
  obtain ⟨K, hK, hKW, hφK⟩ := hφ.1
  have hδ := (mem_compactSupportCocycles.1 hφ).2
  let ι : ℚ →+ ℂ := (Rat.castHom ℂ).toAddMonoidHom
  refine ⟨fun σ => ι (φ σ), ?_, ⟨Kᶜ, hK.isClosed.isOpen_compl, compl_subset_compl.2 hKW,
    fun σ hσ => by simp only [hφK σ hσ, map_zero]⟩, fun γ hγ => ?_⟩
  · rw [mem_singularCocycles_iff]
    funext σ
    have h1 := congrArg ι (congrFun hδ σ)
    simp only [singularCoboundary_apply_eq_sum, map_sum, map_zsmul, Pi.zero_apply,
      map_zero] at h1 ⊢
    exact h1
  rw [mem_singularCocycles_iff] at hγ
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => ?_)
  have hfγ : singularCoboundary ℚ X ℚ l (f ∘ γ) = 0 := by
    rw [singularCoboundary_comp_linearMap, hγ]
    exact funext fun _ => map_zero f
  have hcup : cochainCupAux (LinearMap.mul ℚ ℚ) l k n (f ∘ γ) φ =
      f ∘ cochainCupAux (LinearMap.mul ℂ ℂ) l k n γ (fun σ => ι (φ σ)) :=
    (comp_cochainCupAux_cast_right f γ φ).symm
  have hfγW : f ∘ γ ∈ cocyclesOn W l := mem_cocyclesOn.2 fun σ _ => congrFun hfγ σ
  have hfγu : f ∘ γ ∈ cocyclesOn univ l := mem_cocyclesOn.2 fun σ _ => congrFun hfγ σ
  rw [map_sub, ← linearCombination_comp_linearMap, ← linearCombination_comp_linearMap, ← hcup,
    ← cyclePairing_univ hz hlk (mem_singularCocycles_iff.2 hfγ) (mem_singularCocycles_iff.2 hδ),
    ← cyclePairing_eq_of_subset hz hlk hW isOpen_univ (subset_univ W) hfγu hφ, hdual _ hfγW]
  exact sub_self _

end Rational

end Complex

variable {d : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {weight : X → ℕ}
  {chart : X → OrbifoldChart d X}

/-- **Rational Poincaré duality of a compact orbifold**: the fundamental cycle gives duality on
every open subset. -/
theorem IsOrbifoldAtlas.isCycleDualityOn (h : IsOrbifoldAtlas weight chart)
    (hd : d ≠ 0) {z : singularChain X (2 * d)} {L : ℤ} (hL : L ≠ 0)
    (hz : singularChainBoundary X (2 * d) z = 0) (hc : ∀ x, (chart x).IsChartClass z L)
    {W : Set X} (hW : IsOpen W) : IsCycleDualityOn z W :=
  isCycleDualityOn_of_cover hz (fun x => (chart x).isOpen_target)
    (fun x => ⟨x, 0, (chart x).zero_mem, h.apply_zero x⟩)
    (fun x _ hW hWc => (chart x).isCycleDualityOn hd hL hz (hc x) hW hWc) hW

end StableMappingClass.Moduli
