import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TupleDegree.Composition
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.Isolation
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.Region

/-!
# The squeezed twist of the second map read from the first

In a gauge system the squeeze of the commutator of the second map may be replaced by that of the
first without changing the degree: the two commutators agree at every solution. Paths to `1` by
squeezes stay in a given neighbourhood of `1` when they start near it.

## Main results

* `Canon.CassonHeegaard.isCompact_gaugeRegion_solutions`
* `Canon.CassonHeegaard.tupleDegree_squeeze_commutator`
* `Canon.CassonHeegaard.eventually_forall_squeeze_mem`
-/

noncomputable section

open Matrix Set Filter Topology
open scoped ContDiff commutatorElement

namespace Canon.CassonHeegaard

variable {g : ℕ} {i₀ : Fin g} {d : ℝ} {hd : 0 < d ∧ d ≤ 1}
  {F R : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}

/-- The value of a gauge system depends only on those of the two maps. -/
theorem gaugeSystem_congr {F' H H' : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
    {z : SUTwoTuple (Fin g × Fin 2)} (hF : F z = F' z) (hH : H z = H' z) :
    gaugeSystem F H z = gaugeSystem F' H' z := by
  funext j
  simp [gaugeSystem, hF, hH]

theorem gaugeSystem_conjHandle_apply (k : SUTwoTuple (Fin g × Fin 2) → SUTwoGroup)
    (z : SUTwoTuple (Fin g × Fin 2)) :
    gaugeSystem F (fun z' => conjHandle (k z) (R z')) z =
      gaugeSystem F (fun z' => conjHandle (k z') (R z')) z :=
  gaugeSystem_congr rfl rfl


theorem one_mem_radius : (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 := ⟨one_pos, le_rfl⟩

/-- Commutators of smooth values are smooth. -/
theorem IsSmoothValue.commutator {κ : Type*} [Fintype κ] {φ ψ : ℝ → SUTwoTuple κ → SUTwoGroup}
    (hφ : IsSmoothValue φ) (hψ : IsSmoothValue ψ) :
    IsSmoothValue fun t u => ⁅φ t u, ψ t u⁆ := by
  simpa only [commutatorElement_def] using ((hφ.mul hψ).mul hφ.inv).mul hψ.inv

/-- The solutions over a target form a compact set, and lie in the open region, when none of them
is on its boundary. -/
theorem isCompact_gaugeRegion_solutions (hF : Continuous F) (hR : Continuous R)
    {k : SUTwoTuple (Fin g × Fin 2) → SUTwoGroup} (hk : Continuous k)
    {η : SUTwoTuple (Fin g × Fin 2)}
    (hside : ∀ l, ∀ z, z ∈ closedGaugeRegion i₀ d F (fun z => conjHandle l (R z)) →
      gaugeSystem F (fun z => conjHandle l (R z)) z = η →
        (0 < (firstRow (F z (i₀, 0))).1.im ∧ 0 < (firstRow (F z (i₀, 1))).2.re) ∧
          0 < (firstRow (conjHandle l (R z) (i₀, 0))).1.im ∧
          0 < (firstRow (conjHandle l (R z) (i₀, 1))).2.re)
    (hfr : ∀ z, z ∈ closedGaugeRegion i₀ d F (fun z => conjHandle (k z) (R z)) →
      gaugeSystem F (fun z => conjHandle (k z) (R z)) z = η →
        halfTrace ⁅F z (i₀, 0), F z (i₀, 1)⁆ ≠ d - 1) :
    IsCompact (gaugeRegion i₀ d F (fun z => conjHandle (k z) (R z)) ∩
      (gaugeSystem F fun z => conjHandle (k z) (R z)) ⁻¹' {η}) ∧
    ∀ z ∈ closedGaugeRegion i₀ d F (fun z => conjHandle (k z) (R z)),
      gaugeSystem F (fun z => conjHandle (k z) (R z)) z = η →
        z ∈ gaugeRegion i₀ d F (fun z => conjHandle (k z) (R z)) := by
  have := CharacterVariety.compactSpace_suTwo
  set H : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2) :=
    fun z => conjHandle (k z) (R z) with hHdef
  have hmem : ∀ z ∈ closedGaugeRegion i₀ d F H, gaugeSystem F H z = η →
      z ∈ gaugeRegion i₀ d F H := fun z hz e =>
    ⟨hz.1.lt_of_ne (hfr z hz e), hside (k z) z hz ((gaugeSystem_conjHandle_apply k z).trans e)⟩
  refine ⟨?_, hmem⟩
  have hF' : Continuous (Function.uncurry fun _ : Unit => F) := hF.comp continuous_snd
  have hH' : Continuous (Function.uncurry fun _ : Unit => H) :=
    (continuous_conjHandle hk hR).comp continuous_snd
  have hcl : IsClosed {z | z ∈ closedGaugeRegion i₀ d F H} := by
    have h := (isClosed_closedGaugeRegion (F := fun _ : Unit => F) (H := fun _ => H) (d := d)
      (i₀ := i₀) hF' hH').preimage (Continuous.prodMk_right ())
    simpa using h
  have hgs : Continuous fun z => gaugeSystem F H z := by
    have h := (continuous_gaugeSystem (F := fun _ : Unit => F) (H := fun _ => H) hF' hH').comp
      (Continuous.prodMk_right ())
    simpa [Function.comp_def] using h
  have heq : IsClosed {z | gaugeSystem F H z = η} := isClosed_eq hgs continuous_const
  convert (hcl.inter heq).isCompact using 1
  ext z
  exact ⟨fun h => ⟨gaugeRegion_subset_closedGaugeRegion d _ _ h.1, h.2⟩,
    fun h => ⟨hmem z h.1 h.2, h.2⟩⟩

/-- Over the sphere of radius `d` of the commutator of the first map, at a solution over `1`, a
squeeze of radius `d` of either commutator is `1`. -/
theorem commutator_eq_of_conjHandle_solution (hi₀ : (i₀ : ℕ) = 0) {z : SUTwoTuple (Fin g × Fin 2)}
    (hFr : relatorValue (F z) = 1) (hRr : relatorValue (R z) = 1) {k : SUTwoGroup}
    {η : SUTwoTuple (Fin g × Fin 2)} (hη : ∀ j : Fin g × Fin 2, (j.1 : ℕ) ≠ 0 → η j = 1)
    (e : gaugeSystem F (fun z => conjHandle k (R z)) z = η) :
    ⁅F z (i₀, 0), F z (i₀, 1)⁆ = ⁅R z (i₀, 0), R z (i₀, 1)⁆ :=
  commutator_eq_of_gaugeSystem hi₀ hFr hRr fun j hj => by
    have h := congrFun e j
    simp only [gaugeSystem, conjHandle, hj, if_false, hη j hj] at h
    exact h

theorem continuous_of_isSmoothValue {k : SUTwoTuple (Fin g × Fin 2) → SUTwoGroup}
    (hk : IsSmoothValue fun _ => k) : Continuous k := by
  have h := ((continuous_apply ()).comp
    (IsSmoothFamily.continuous_uncurry (ι := Unit) (φ := fun _ z _ => k z) fun _ => hk)).comp
      (Continuous.prodMk_right (0 : ℝ))
  exact h

theorem isOpen_gaugeRegion_conjHandle (hF : Continuous F) (hR : Continuous R)
    {k : SUTwoTuple (Fin g × Fin 2) → SUTwoGroup} (hk : Continuous k) :
    IsOpen (gaugeRegion i₀ d F fun z => conjHandle (k z) (R z)) := by
  have hF' : Continuous (Function.uncurry fun _ : Unit => F) := hF.comp continuous_snd
  have hH' : Continuous (Function.uncurry fun (_ : Unit) z => conjHandle (k z) (R z)) :=
    (continuous_conjHandle hk hR).comp continuous_snd
  have h := (isOpen_gaugeRegion (F := fun _ : Unit => F)
    (H := fun _ z => conjHandle (k z) (R z)) (d := d) (i₀ := i₀) hF' hH').preimage
    (Continuous.prodMk_right ())
  simpa using h

/-- Maps agreeing on an open set which holds the solutions in either region, and meets both
regions in the same set, have one degree. -/
theorem tupleDegree_eq_of_eqOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ ψ : SUTwoTuple ι → SUTwoTuple ι} {W W' O : Set (SUTwoTuple ι)} {c : SUTwoTuple ι}
    (hW : IsOpen W) (hW' : IsOpen W') (hO : IsOpen O) (hφ : IsSmoothFamily fun _ => φ)
    (hψ : IsSmoothFamily fun _ => ψ) (hc : IsCompact (W ∩ φ ⁻¹' {c}))
    (hc' : IsCompact (W' ∩ ψ ⁻¹' {c})) (hz : W ∩ φ ⁻¹' {c} ⊆ O) (hz' : W' ∩ ψ ⁻¹' {c} ⊆ O)
    (hreg : W ∩ O = W' ∩ O) (heq : EqOn φ ψ O) :
    tupleDegree φ W c = tupleDegree ψ W' c := by
  rw [tupleDegree_mono hW (hW.inter hO) inter_subset_left hφ hc fun z h => ⟨h.1, hz h⟩,
    tupleDegree_mono hW' (hW'.inter hO) inter_subset_left hψ hc' fun z h => ⟨h.1, hz' h⟩, hreg]
  exact tupleDegree_congr (hW'.inter hO) (heq.mono inter_subset_right)

/-- Rotations which agree on an open set holding the solutions give one degree. -/
theorem tupleDegree_gaugeSystem_congr_rotation (hF : IsSmoothFamily fun _ => F)
    (hR : IsSmoothFamily fun _ => R) {k k' : SUTwoTuple (Fin g × Fin 2) → SUTwoGroup}
    (hk : IsSmoothValue fun _ => k) (hk' : IsSmoothValue fun _ => k')
    {η : SUTwoTuple (Fin g × Fin 2)} {O : Set (SUTwoTuple (Fin g × Fin 2))} (hO : IsOpen O)
    (heq : EqOn k k' O)
    (hc : IsCompact (gaugeRegion i₀ d F (fun z => conjHandle (k z) (R z)) ∩
      (gaugeSystem F fun z => conjHandle (k z) (R z)) ⁻¹' {η}))
    (hc' : IsCompact (gaugeRegion i₀ d F (fun z => conjHandle (k' z) (R z)) ∩
      (gaugeSystem F fun z => conjHandle (k' z) (R z)) ⁻¹' {η}))
    (hz : ∀ z, gaugeSystem F (fun z => conjHandle (k z) (R z)) z = η → z ∈ O)
    (hz' : ∀ z, gaugeSystem F (fun z => conjHandle (k' z) (R z)) z = η → z ∈ O) :
    tupleDegree (gaugeSystem F fun z => conjHandle (k z) (R z))
        (gaugeRegion i₀ d F fun z => conjHandle (k z) (R z)) η =
      tupleDegree (gaugeSystem F fun z => conjHandle (k' z) (R z))
        (gaugeRegion i₀ d F fun z => conjHandle (k' z) (R z)) η := by
  set W := gaugeRegion i₀ d F fun z => conjHandle (k z) (R z) with hWdef
  set W' := gaugeRegion i₀ d F fun z => conjHandle (k' z) (R z) with hW'def
  have hW : IsOpen W :=
    isOpen_gaugeRegion_conjHandle hF.continuous hR.continuous (continuous_of_isSmoothValue hk)
  have hW' : IsOpen W' :=
    isOpen_gaugeRegion_conjHandle hF.continuous hR.continuous (continuous_of_isSmoothValue hk')
  have hreg : W ∩ O = W' ∩ O := by
    ext z
    refine and_congr_left fun hz => ?_
    simp only [hWdef, hW'def, gaugeRegion, mem_ofPred_eq, heq hz]
  exact tupleDegree_eq_of_eqOn hW hW' hO (hF.gaugeSystem (IsSmoothFamily.conjHandle hk hR))
    (hF.gaugeSystem (IsSmoothFamily.conjHandle hk' hR)) hc hc' (fun z h => hz z h.2)
    (fun z h => hz' z h.2) hreg
    fun z h => gaugeSystem_congr rfl (by rw [heq h])

/-- The squeeze of the commutator of the second map and that of the first give one degree. -/
theorem tupleDegree_squeeze_commutator (hi₀ : (i₀ : ℕ) = 0) (hF : IsSmoothFamily fun _ => F)
    (hR : IsSmoothFamily fun _ => R) (hFr : ∀ z, relatorValue (F z) = 1)
    (hRr : ∀ z, relatorValue (R z) = 1)
    (hfr : ∀ z ∈ closedGaugeRegion i₀ d F R, gaugeSystem F R z = 1 →
      halfTrace ⁅F z (i₀, 0), F z (i₀, 1)⁆ ≠ d - 1) :
    tupleDegree (gaugeSystem F fun z => squeezedTwist d hd 1 (R z))
        (gaugeRegion i₀ d F fun z => squeezedTwist d hd 1 (R z)) 1 =
      tupleDegree
        (gaugeSystem F fun z => conjHandle (squeeze d hd 1 ⁅F z (i₀, 0), F z (i₀, 1)⁆) (R z))
        (gaugeRegion i₀ d F fun z =>
          conjHandle (squeeze d hd 1 ⁅F z (i₀, 0), F z (i₀, 1)⁆) (R z)) 1 := by
  set SU := fun z => squeeze d hd 1 ⁅F z (i₀, 0), F z (i₀, 1)⁆ with hSUdef
  set SR := fun z => squeeze d hd 1 ⁅R z (i₀, 0), R z (i₀, 1)⁆ with hSRdef
  have hSU : IsSmoothValue fun _ => SU :=
    ((hF (i₀, 0)).commutator (hF (i₀, 1))).squeeze contDiff_const contDiff_const fun _ => hd
  have hSR : IsSmoothValue fun _ => SR :=
    ((hR (i₀, 0)).commutator (hR (i₀, 1))).squeeze contDiff_const contDiff_const fun _ => hd
  set k : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoGroup :=
    fun t z => SU z * squeeze 1 one_mem_radius t ((SU z)⁻¹ * SR z) with hkdef
  have hk : IsSmoothValue k :=
    hSU.mul ((hSU.inv.mul hSR).squeeze contDiff_const contDiff_id fun _ => one_mem_radius)
  have hside := (eventually_inGaugeSides (d := d) hi₀ hd.2 hF.continuous hR.continuous hFr
    hRr).self_of_nhds
  have hC : ∀ {l : SUTwoGroup} z, gaugeSystem F (fun z => conjHandle l (R z)) z = 1 →
      SR z = SU z := fun z e => by
    simp only [hSUdef, hSRdef,
      commutator_eq_of_conjHandle_solution hi₀ (hFr z) (hRr z) (fun _ _ => rfl) e]
  have hone : ∀ {l : SUTwoTuple (Fin g × Fin 2) → SUTwoGroup},
      (∀ z, gaugeSystem F (fun z => conjHandle (l z) (R z)) z = 1 →
        halfTrace ⁅F z (i₀, 0), F z (i₀, 1)⁆ = d - 1 → l z = 1) →
      ∀ z, z ∈ closedGaugeRegion i₀ d F (fun z => conjHandle (l z) (R z)) →
        gaugeSystem F (fun z => conjHandle (l z) (R z)) z = 1 →
          halfTrace ⁅F z (i₀, 0), F z (i₀, 1)⁆ ≠ d - 1 := fun {l} hl z hz e h => by
    refine hfr z ⟨hz.1, hz.2.1, by simpa [hl z e h] using hz.2.2⟩ ?_ h
    exact (gaugeSystem_congr rfl (by simp [hl z e h])).trans e
  have hkκ : ∀ t z, gaugeSystem F (fun z => conjHandle (k t z) (R z)) z = 1 →
      halfTrace ⁅F z (i₀, 0), F z (i₀, 1)⁆ = d - 1 → k t z = 1 := fun t z e h => by
    simp [hkdef, hC (l := k t z) z ((gaugeSystem_conjHandle_apply (k t) z).trans e), squeeze_one, hSUdef,
      squeeze_eq_one h.ge]
  have hhom := tupleDegree_gaugeSystem_eq_of_homotopy (i₀ := i₀) (d := d) hF hR hk
    (γ := fun _ => 1) (fun j => isSmoothValue_const 1) (κ := fun _ => 1)
    (fun _ _ l z hz e => (hside l z hz e).1)
    (fun _ _ => hone (l := fun _ => 1) fun _ _ _ => rfl) fun t _ z _ => hkκ t z
  have e0 : (fun z => squeezedTwist d hd 1 (R z)) = fun z => conjHandle (k 0 z) (R z) :=
    funext fun z => by simp [hkdef, hSRdef, squeeze_zero, squeezedTwist_eq_conjHandle hi₀]
  rw [e0, hhom]
  have hk1 : IsSmoothValue fun _ => k 1 :=
    hSU.mul ((hSU.inv.mul hSR).squeeze contDiff_const contDiff_const fun _ => one_mem_radius)
  have cU := continuous_of_isSmoothValue hSU
  have hO : IsOpen {z | 0 < halfTrace ((SU z)⁻¹ * SR z)} :=
    isOpen_lt continuous_const
      (continuous_halfTrace.comp (cU.inv.mul (continuous_of_isSmoothValue hSR)))
  refine tupleDegree_gaugeSystem_congr_rotation hF hR hk1 hSU hO (fun z hz => ?_)
    (isCompact_gaugeRegion_solutions hF.continuous hR.continuous
      (continuous_of_isSmoothValue hk1) (fun l z hz e => (hside l z hz e).1)
      (hone (hkκ 1))).1
    (isCompact_gaugeRegion_solutions hF.continuous hR.continuous cU
      (fun l z hz e => (hside l z hz e).1) (hone fun z _ h => squeeze_eq_one h.ge)).1
    (fun z e => ?_) fun z e => ?_
  · simp only [hkdef]
    rw [squeeze_eq_one (by simpa using le_of_lt (show 0 < halfTrace ((SU z)⁻¹ * SR z) from hz)),
      mul_one]
  · simp [hC (l := k 1 z) z ((gaugeSystem_conjHandle_apply (k 1) z).trans e), halfTrace_one]
  · simp [hC (l := SU z) z ((gaugeSystem_conjHandle_apply SU z).trans e), halfTrace_one]

/-- Paths to `1` by squeezes which start near `1` stay in a neighbourhood of `1`. -/
theorem eventually_forall_squeeze_mem {ι : Type*} [Fintype ι] {N : Set (SUTwoTuple ι)}
    (hN : N ∈ 𝓝 1) :
    ∀ᶠ x : SUTwoTuple ι in 𝓝 1, ∀ s ∈ Icc (0 : ℝ) 1,
      (fun j => squeeze 1 one_mem_radius s (x j)) ∈ N := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
  have h : ∀ j, Continuous fun p : SUTwoTuple ι × ℝ => squeeze 1 one_mem_radius p.2 (p.1 j) :=
    fun j => Continuous.comp₂ (g := fun q : ℝ × SUTwoGroup => squeeze 1 one_mem_radius q.1 q.2)
      continuous_squeeze continuous_snd ((continuous_apply j).comp continuous_fst)
  have h1 : (fun j => squeeze 1 one_mem_radius s ((1 : SUTwoTuple ι) j)) = 1 :=
    funext fun _ => squeeze_one s
  exact ((continuous_pi h).tendsto' ((1 : SUTwoTuple ι), s) 1 h1).eventually hN

end Canon.CassonHeegaard

end
