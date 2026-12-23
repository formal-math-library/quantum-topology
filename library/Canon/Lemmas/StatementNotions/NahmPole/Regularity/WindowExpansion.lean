/-
Polyhomogeneity of the fields in a gauge fixed window.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.BlockSplit
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.QuadraticSystem

/-!
# Expansions in a gauge fixed window

In a gauge fixed window the blocks of the fields less the pole form a quadratic system with an
algebraic part.  So if the derivatives along the boundary of the fields less the pole are
`O(y ^ σ)` with `σ > -1`, the fields are polyhomogeneous.

## Main results

* `KapustinWitten.StatementNotions.IsFixedWindow.isPolyhomogeneousOn`: the theorem.
-/

open Set Filter Topology NahmPole
open scoped ContDiff Matrix RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten

/-- The reciprocal of the normal coordinate is a term of the exponent `-1`. -/
theorem hasFullExpansion_inv_height (W : Set Coord) :
    HasFullExpansion W fun z : Coord => (z 3)⁻¹ := fun L N => by
  refine (HasExpansionTo.of_mem (complexTerm_mem (-1 : ℂ) 0
    (c := fun _ => ((L 1 : ℝ) : ℂ)) contDiffOn_const)).congr fun z hz => ?_
  rw [show L (z 3)⁻¹ = (z 3)⁻¹ * L 1 by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]]
  simp [complexTerm, Complex.exp_neg, ← Complex.ofReal_exp,
    Real.exp_log (show 0 < z 3 from hz.2)]

namespace StatementNotions

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {G : Submonoid 𝔸} {t : Fin 3 → 𝔸} {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}
  {cl : Fin 3 → V →ₗ[ℝ] V} {ε σ : ℝ} {Ω : Set Coord} {e : Coord → Matrix (Fin 4) (Fin 4) ℝ}
  {A Φ : Coord → Fin 4 → 𝔸}

omit [FiniteDimensional ℝ 𝔸] in
/-- A pair of one-forms moved by a smooth coframe is smooth. -/
theorem contDiffOn_pairChange {J : Coord → Matrix (Fin 4) (Fin 4) ℝ}
    (hJ : ∀ a b, ContDiffOn ℝ ∞ (fun z => J z a b) Ω) (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    ContDiffOn ℝ ∞ (fun z => ((formChange (J z) LinearMap.id).prodMap
      (formChange (J z) LinearMap.id)) p) Ω := by
  have hid : (LinearMap.id : 𝔸 →ₗ[ℝ] 𝔸) = LinearMap.mulLeftRight ℝ ((1 : 𝔸), (1 : 𝔸)) := by
    ext X
    simp
  simp only [hid, LinearMap.prodMap_apply]
  exact (contDiffOn_formChange hJ contDiffOn_const contDiffOn_const (p := fun _ => p.1)
    fun _ => contDiffOn_const).prodMk
    (contDiffOn_formChange hJ contDiffOn_const contDiffOn_const (p := fun _ => p.2)
      fun _ => contDiffOn_const)

/-- The blocks of the fields less the pole in a gauge fixed window have expansions to every
order. -/
theorem IsFixedWindow.hasFullExpansion_windowBlocks (h : IsFixedWindow G t ε Ω e A Φ)
    (hm : IsPoleModel G t inc proj cl) (hσ : -1 < σ)
    (hU : IsTangentialUpTo 0 σ Ω (windowBlocks t e proj A Φ)) :
    HasFullExpansion Ω (windowBlocks t e proj A Φ) := by
  obtain ⟨S, A', L, T, hS, hann, hsplit, htri⟩ :=
    exists_blockSplit hm.skew hm.isTriple hm.casimir_le
  set U := windowBlocks t e proj A Φ
  have hΩ := h.window.isOpen
  have hO := hΩ.inter isOpen_upperPart
  have hUs : ∀ z ∈ Ω ∩ upperPart, ContDiffAt ℝ ∞ U z := fun z hz =>
    h.window.contDiffOn_windowBlocks.contDiffAt (hO.mem_nhds hz)
  set P : Fin 3 → Coord → Blocks V →L[ℝ] Blocks V := fun j z => frameSymbol e j.castSucc z
  set f : Coord → Blocks V := fun z => windowLinear Ω e inc proj z (poleBlock proj t)
  set g := systemSource P (windowLinear Ω e inc proj) (fun _ => quadraticMap inc proj) f U
  have key : ∀ z ∈ Ω ∩ upperPart,
      gaugeFree (conormalDeriv [3] U z) + A' (gaugeFree (U z)) = L (g z) ∧
        U z - gaugeFree (U z) = T (g z) := fun z hz => by
    refine hsplit _ _ _ ?_ (h.gaugeFree_poleMap hm hz) ?_
    · have he := (map_smul gaugeFree (z 3) _).trans
        ((congrArg (fun p => z 3 • p) (h.window.blockEquation hm hz)).trans (smul_zero _))
      refine Eq.trans (congrArg gaugeFree ?_) he
      have hne : z 3 ≠ 0 := (show 0 < z 3 from hz.2).ne'
      simp only [g, systemSource, P, f, conormalDeriv_castSucc, smul_add,
        smul_inv_smul₀ hne]
      simp only [conormalDeriv, if_pos]
      abel
    · have hd := conormalDeriv_congr hO (f := fun w => gaugeFree (poleMap cl (U w)))
        (g := fun w => poleMap cl (U w)) (fun w hw => h.gaugeFree_poleMap hm hw) [3] hz
      have h1 := conormalDeriv_clm hO hUs (gaugeFree.comp (poleMap cl)) [3] hz
      have h2 := conormalDeriv_clm hO hUs (poleMap cl) [3] hz
      simp only [ContinuousLinearMap.comp_apply] at h1 h2
      rw [h1, h2] at hd
      exact hd
  have hsys : IsQuadraticSystem Ω S A' gaugeFree L T P (windowLinear Ω e inc proj)
      (fun _ => quadraticMap inc proj) f U :=
    ⟨hΩ, hS, hann, hUs,
      fun j => (h.window.contDiffOn_frameSymbol j.castSucc).mono inter_subset_left,
      h.window.contDiffOn_windowLinear.mono inter_subset_left, contDiffOn_const,
      (h.window.contDiffOn_windowLinear.clm_apply contDiffOn_const).mono inter_subset_left,
      fun z hz => by rw [conormalDeriv_clm hO hUs gaugeFree [3] hz]; exact (key z hz).1,
      fun z hz => (key z hz).2, fun j z v => htri _ v⟩
  exact hsys.hasFullExpansion (lt_min hσ (by norm_num)) (min_le_right σ 0)
    (hsys.isConormal (lt_min hσ (by norm_num)) (min_le_right σ 0) (hU.mono (min_le_left σ 0)))

/-- **Polyhomogeneity in a gauge fixed window.**  If the derivatives along the boundary of the
blocks of the fields less the pole are `O(y ^ σ)` with `σ > -1`, the fields are polyhomogeneous on
the part `y ≥ 0` of the window. -/
theorem IsFixedWindow.isPolyhomogeneousOn (h : IsFixedWindow G t ε Ω e A Φ)
    (hm : IsPoleModel G t inc proj cl) (hσ : -1 < σ)
    (hb : IsTangentialUpTo 0 σ Ω (windowBlocks t e proj A Φ)) :
    IsPolyhomogeneousOn (Ω ∩ closedUpperPart) A ∧ IsPolyhomogeneousOn (Ω ∩ closedUpperPart) Φ := by
  have hw := h.window
  have hU := h.hasFullExpansion_windowBlocks hm hσ hb
  have hM : ContDiffOn ℝ ∞ (fun z => LinearMap.toContinuousLinearMap
      (fieldMap (e z)ᵀ LinearMap.id inc)) Ω :=
    contDiffOn_clm_apply.2 fun x =>
      contDiffOn_pairChange (fun a b => hw.coframe b a) (unblock inc x)
  have hp : HasFullExpansion Ω fun z => (A z, fun μ => Φ z μ - poleForm t e z μ) :=
    ((hasFullExpansion_of_contDiffOn hw.isOpen (hM.mono inter_subset_left)).bilinear hw.isOpen
      (ContinuousLinearMap.id ℝ _) hU).congr fun z hz =>
        hw.fieldMap_windowBlocks hm ⟨hz.1.1, hz.2⟩
  have hpole : HasFullExpansion Ω fun z => poleForm t e z :=
    (HasFullExpansion.bilinear hw.isOpen (ContinuousLinearMap.lsmul ℝ ℝ)
      (hasFullExpansion_inv_height Ω) (hasFullExpansion_of_contDiffOn hw.isOpen
        (f := fun z μ => ∑ a : Fin 3, e z a.castSucc μ • t a)
        ((contDiffOn_pi.2 fun μ => ContDiffOn.sum fun a _ =>
          (hw.coframe _ μ).smul contDiffOn_const).mono inter_subset_left))).congr
      fun z _ => rfl
  refine ⟨isPolyhomogeneousOn_of_hasExpansionTo hw.isOpen (contDiffOn_pi.2 hw.connection)
      ((hp.clm (ContinuousLinearMap.fst ℝ (Fin 4 → 𝔸) (Fin 4 → 𝔸))).congr fun z _ => rfl),
    isPolyhomogeneousOn_of_hasExpansionTo hw.isOpen (contDiffOn_pi.2 hw.higgs)
      (((hp.clm (ContinuousLinearMap.snd ℝ (Fin 4 → 𝔸) (Fin 4 → 𝔸))).add hpole).congr
        fun z _ => funext fun μ => ?_)⟩
  simp

end StatementNotions

end KapustinWitten

end
