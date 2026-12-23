/-
The energy of the sewing elements.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Sewing
import Canon.Lemmas.ConformalBlock.Sewing.Horizontal
import Canon.Lemmas.ConformalBlock.Sugawara.ConformalRelations

/-!
# The energy of the sewing elements

The Sugawara operators of two integrable modules of dual weights move the degree of the sewing
elements across the factors, and `L 0` has on the element of degree `d` the eigenvalue `Δ + d`,
`Δ` being the conformal weight of the highest vector.

## Main results

* `FarTopology.ConformalBlocks.exists_sugawara_zero_eigenvalue`: `L 0` on the levels.
* `FarTopology.ConformalBlocks.exists_sewingElements_sugawara`.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

section Currents

variable {k g M M' : Type*} [Field k] [CharZero k] [LieRing g] [LieAlgebra k g] [AddCommGroup M]
  [Module k M] [AddCommGroup M'] [Module k M'] {κ : LinearMap.BilinForm k g} {ℓ : k}

/-- A map which intertwines currents intertwines their Sugawara operators. -/
theorem map_sugawara (J : Currents κ ℓ M) (J' : Currents κ ℓ M') {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hκn : κ.Nondegenerate) (b : Module.Basis ι k g) (hs : κ.IsSymm) (h : k)
    (f : M →ₗ[k] M') (hf : ∀ m x v, f (J.mode m x v) = J'.mode m x (f v)) (n : ℤ) (v : M) :
    f (J.sugawara hκn b hs h n v) = J'.sugawara hκn b hs h n (f v) := by
  obtain ⟨N, hN, hv⟩ := J.exists_bound v
  have hv' : ∀ m, N ≤ m → ∀ x, J'.mode m x (f v) = 0 := fun m hm x => by
    rw [← hf, hv m hm x, map_zero]
  simp only [Currents.sugawara, LinearMap.smul_apply, map_smul,
    J.sugawaraSum_apply_eq_sum hκn b hs n hN hv le_rfl le_rfl,
    J'.sugawaraSum_apply_eq_sum hκn b hs n hN hv' le_rfl le_rfl, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  simp [Currents.orderedPair, Currents.pairMode, hf, map_sum]

end Currents

section Energy

variable {n K : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm}
  {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ : LevelModule hκ hκs (K : ℂ) M}
  {a : Fin (n + 1) → ℕ} {v : M}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ (sl (Fin (n + 2)) ℂ))

/-- **The energy of an integrable module.**  `L 0` has one eigenvalue `Δ`, that of the highest
vector, on the vectors killed by the positive modes, and `Δ + d` on the level `d` of any grading
which the negative modes generate from the level zero. -/
theorem exists_sugawara_zero_eigenvalue
    (htr : ∀ X Y : sl (Fin (n + 2)) ℂ, κ X Y = (X.1 * Y.1).trace) (hκn : κ.Nondegenerate)
    (h : IsIntegrableModule ρ a v) (hρ : IsSmoothModule ρ) :
    ∃ Δ : ℂ, (currents ρ hρ).sugawara hκn b hκs ((n + 2 : ℕ) : ℂ) 0 v = Δ • v ∧
      (∀ w ∈ (currents ρ hρ).singularVectors,
        (currents ρ hρ).sugawara hκn b hκs ((n + 2 : ℕ) : ℂ) 0 w = Δ • w) ∧
      ∀ G : (currents ρ hρ).Grading,
        (∀ d, 0 < d → G.level d ≤
          ⨆ (k : ℤ) (_ : 0 < k), Submodule.map₂ (modeMap ρ (-k)) ⊤ (G.level (d - k))) →
        ∀ d, ∀ w ∈ G.level d,
          (currents ρ hρ).sugawara hκn b hκs ((n + 2 : ℕ) : ℂ) 0 w = (Δ + d) • w := by
  obtain rfl : κ = (sl (Fin (n + 2)) ℂ).matrixTraceForm :=
    LinearMap.ext fun X => LinearMap.ext fun Y =>
      (htr X Y).trans (LieSubalgebra.matrixTraceForm_apply ..).symm
  have hℓ := level_add_ne_zero K n
  set J := currents ρ hρ
  set L := J.sugawara hκn b hκs ((n + 2 : ℕ) : ℂ) 0
  obtain ⟨_, G₀, hv0, hfg, h0, hsimple, -⟩ := exists_grading_sl ρ htr hℓ h.ne_zero h.pos h.upper
    (irreducible_of_isIntegrableModule htr h) h.nil fun i => ⟨_, h.weight i⟩
  have hcomm : ∀ m x w, L (J.mode m x w) = J.mode m x (L w) + (-(m : ℂ)) • J.mode m x w :=
    fun m x w => by
      have hc := LinearMap.congr_fun (J.sugawara_commutator hκn b hκs hκ
        (sum_lie_lie_dualBasis_trace b) hℓ 0 m x) w
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, zero_add] at hc
      rw [← hc]
      abel
  have hstab : ∀ w ∈ G₀.level 0, L w ∈ G₀.level 0 := fun w hw => by
    simpa only [sub_zero] using G₀.sugawara_mem_level hκn b hκs ((n + 2 : ℕ) : ℂ) 0 0 hw
  have : Module.Finite ℂ (G₀.level 0) := Module.Finite.iff_fg.2 (hfg 0)
  have : Nontrivial (G₀.level 0) :=
    ⟨⟨⟨v, hv0⟩, 0, fun e => h.ne_zero (congrArg Subtype.val e)⟩⟩
  obtain ⟨Δ, hΔ⟩ := Module.End.exists_eigenvalue (L.restrict hstab)
  obtain ⟨u, hu⟩ := hΔ.exists_hasEigenvector
  have hsing : ∀ w ∈ J.singularVectors, L w = Δ • w := by
    have hE := hsimple (G₀.level 0 ⊓ L.eigenspace Δ) inf_le_left fun x w hw => by
      refine ⟨(sub_zero (0 : ℤ)) ▸ G₀.mode_mem 0 x 0 w hw.1, Module.End.mem_eigenspace_iff.2 ?_⟩
      have hm := hcomm 0 x w
      rw [Module.End.mem_eigenspace_iff.1 hw.2, map_smul, Int.cast_zero, neg_zero, zero_smul,
        add_zero] at hm
      exact hm
    rcases hE with hbot | htop
    · refine absurd ((Submodule.eq_bot_iff _).1 hbot u.1 ⟨u.2, Module.End.mem_eigenspace_iff.2 ?_⟩)
        fun e => hu.2 (Subtype.ext e)
      exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hu.1)
    · intro w hw
      rw [← h0] at hw
      exact Module.End.mem_eigenspace_iff.1 (inf_eq_left.1 htop hw)
  refine ⟨Δ, hsing v (h0 ▸ hv0), hsing, fun G hspan => ?_⟩
  have hlow : ∀ d : ℕ, ∀ w ∈ G.level (d : ℤ), L w = (Δ + d) • w := fun d => by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · intro w hw
        rw [Nat.cast_zero, add_zero]
        refine hsing w (J.mem_singularVectors.2 fun m hm x => ?_)
        have hm' := G.mode_mem m x 0 w hw
        rwa [G.level_neg _ (by omega), Submodule.mem_bot] at hm'
      · have hle : G.level (d : ℤ) ≤ L.eigenspace (Δ + d) := by
          refine (hspan d (by omega)).trans (iSup₂_le fun k hk => Submodule.map₂_le.2 ?_)
          intro x _ w hw
          rcases lt_or_ge ((d : ℤ) - k) 0 with hneg | hnn
          · rw [G.level_neg _ hneg, Submodule.mem_bot] at hw
            rw [hw, map_zero]
            exact zero_mem _
          · obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le hnn
            rw [he] at hw
            have hk' : (k : ℂ) = (d : ℂ) - (e : ℂ) := by
              rw [show k = (d : ℤ) - (e : ℤ) by omega]
              push_cast
              rfl
            rw [Module.End.mem_eigenspace_iff]
            refine (hcomm (-k) x w).trans ?_
            rw [ih e (by omega) w hw, map_smul, Int.cast_neg, neg_neg, hk']
            change (Δ + e) • modeMap ρ (-k) x w + ((d : ℂ) - e) • modeMap ρ (-k) x w = _
            rw [← add_smul]
            congr 1
            ring
        exact fun w hw => Module.End.mem_eigenspace_iff.1 (hle hw)
  intro d w hw
  rcases lt_or_ge d 0 with hd | hd
  · rw [G.level_neg d hd, Submodule.mem_bot] at hw
    simp [hw]
  · obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    simpa using hlow e w hw

/-- **The Sugawara operators on the sewing elements.**  For integrable modules of dual weights
there are sewing elements on which `L n` of one factor is `L (-n)` of the other, and `L 0` is
`Δ + d` in degree `d`, `Δ` being the eigenvalue on both highest vectors. -/
theorem exists_sewingElements_sugawara
    (htr : ∀ X Y : sl (Fin (n + 2)) ℂ, κ X Y = (X.1 * Y.1).trace) (hκn : κ.Nondegenerate)
    (h : IsIntegrableModule ρ a v) {M' : Type*} [AddCommGroup M'] [Module ℂ M']
    {ρ' : LevelModule hκ hκs (K : ℂ) M'} {a' : Fin (n + 1) → ℕ} {v' : M'}
    (h' : IsIntegrableModule ρ' a' v') (hrev : a' = fun i => a i.rev)
    (hρ : IsSmoothModule ρ) (hρ' : IsSmoothModule ρ') :
    ∃ (γ : ℤ → M ⊗[ℂ] M') (z : topSpace ρ ⊗[ℂ] topSpace ρ') (Δ : ℂ),
      (∀ d < 0, γ d = 0) ∧
      (∀ m d x, (modeMap ρ m x).rTensor M' (γ (d + m)) +
        (modeMap ρ' (-m) x).lTensor M (γ d) = 0) ∧
      γ 0 = topInclusion ρ ρ' z ∧ z ≠ 0 ∧ z ∈ diagInvariants (topPairAction ρ ρ') ∧
      (∀ j d, ((currents ρ hρ).sugawara hκn b hκs ((n + 2 : ℕ) : ℂ) j).rTensor M' (γ (d + j)) =
        ((currents ρ' hρ').sugawara hκn b hκs ((n + 2 : ℕ) : ℂ) (-j)).lTensor M (γ d)) ∧
      (∀ d, ((currents ρ hρ).sugawara hκn b hκs ((n + 2 : ℕ) : ℂ) 0).rTensor M' (γ d) =
        (Δ + d) • γ d) ∧
      (currents ρ hρ).sugawara hκn b hκs ((n + 2 : ℕ) : ℂ) 0 v = Δ • v ∧
      (currents ρ' hρ').sugawara hκn b hκs ((n + 2 : ℕ) : ℂ) 0 v' = Δ • v' := by
  obtain ⟨_, G, e, γ, hspan, he, hγ, hneg, hsew⟩ := exists_sewingPairing htr h h' hrev
  obtain ⟨z, hz, hz0, hzinv⟩ := exists_invariant_of_sewing h h' hspan hγ hneg hsew
  obtain ⟨Δ, hv, -, hlev⟩ := exists_sugawara_zero_eigenvalue b htr hκn h hρ
  obtain ⟨Δ', hv', hsing', -⟩ := exists_sugawara_zero_eigenvalue b htr hκn h' hρ'
  set h₀ : ℂ := ((n + 2 : ℕ) : ℂ)
  set L := fun j => (currents ρ hρ).sugawara hκn b hκs h₀ j with hL
  set L' := fun j => (currents ρ' hρ').sugawara hκn b hκs h₀ j with hL'
  have hinj : Function.Injective (e.toLinearMap.lTensor M) :=
    (e.lTensor M).injective
  have hr : ∀ (f : Module.End ℂ M) (u : M ⊗[ℂ] M'),
      f.rTensor G.boundedDual (e.toLinearMap.lTensor M u) =
        e.toLinearMap.lTensor M (f.rTensor M' u) := fun f u => by
    induction u with
    | zero => simp
    | tmul p q => rfl
    | add p q hp hq => simp only [map_add, hp, hq]
  have hl : ∀ j (u : M ⊗[ℂ] M'),
      (G.contragredient.sugawara hκn b hκs h₀ j).lTensor M (e.toLinearMap.lTensor M u) =
        e.toLinearMap.lTensor M ((L' j).lTensor M u) := fun j u => by
    induction u with
    | zero => simp
    | tmul p q =>
      simp only [LinearMap.lTensor_tmul, hL']
      rw [← map_sugawara (currents ρ' hρ') G.contragredient hκn b hκs h₀ e.toLinearMap
        (fun m x w' => Subtype.ext (LinearMap.ext fun w => he m x w' w)) j q]
    | add p q hp hq => simp only [map_add, hp, hq]
  have hsewL : ∀ j d, (L j).rTensor M' (γ (d + j)) = (L' (-j)).lTensor M (γ d) := fun j d =>
    hinj (by
      rw [← hr, ← hl]
      exact G.rTensor_sugawara_eq_lTensor hκn b hκs h₀
        (γ := fun d => e.toLinearMap.lTensor M (γ d)) hγ j d)
  have henergy : ∀ d, (L 0).rTensor M' (γ d) = (Δ + d) • γ d := fun d =>
    hinj (by
      rw [← hr, map_smul]
      exact G.rTensor_sugawara_zero hκn b hκs h₀ (hγ d) fun w hw => hlev G hspan d w hw)
  refine ⟨γ, z, Δ, hneg, hsew, hz, hz0, hzinv, hsewL, henergy, hv, ?_⟩
  -- the two factors have the same energy on the leading element
  suffices hΔ : Δ' = Δ by rw [← hΔ]; exact hv'
  have h1 : ∀ u : topSpace ρ ⊗[ℂ] topSpace ρ',
      (L' 0).lTensor M (topInclusion ρ ρ' u) = Δ' • topInclusion ρ ρ' u := fun u => by
    induction u with
    | zero => simp
    | tmul p q =>
      have hq : (q : M') ∈ (currents ρ' hρ').singularVectors :=
        (currents ρ' hρ').mem_singularVectors.2 fun m hm x =>
          mem_topSpace.1 q.2 _ (fun i hi => HahnSeries.coeff_single_of_ne (by omega)) x
      simp only [topInclusion, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
        Submodule.subtype_apply, hL', hsing' _ hq, TensorProduct.tmul_smul]
    | add p q hp hq => simp only [map_add, hp, hq, smul_add]
  have h2 := hsewL 0 0
  rw [neg_zero, add_zero, henergy, hz, h1, Int.cast_zero, add_zero] at h2
  by_contra hne
  have h3 : (Δ - Δ') • topInclusion ρ ρ' z = 0 := by rw [sub_smul, h2, sub_self]
  refine hz0 (topInclusion_injective ρ ρ' ?_)
  rw [map_zero]
  exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (Ne.symm hne))

end Energy

end FarTopology.ConformalBlocks
