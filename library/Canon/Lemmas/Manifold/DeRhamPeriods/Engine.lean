/-
Mayer-Vietoris for periods of closed forms and for smoothing of chains.
-/
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.Manifold.DeRhamPeriods.Smoothing

/-!
# The Mayer-Vietoris step of the de Rham theorem

A compact set `K` is determined by periods when, on small enough neighbourhoods of `K`: a closed
form with zero periods is exact; every linear function on chains which vanishes on relative
boundaries is given on relative cycles by the periods of a closed form; and a chain whose boundary
is smooth relative to `R` is homologous to one which is smooth relative to `R`.  The union of two
such compact sets whose intersection is one is again one, by the Mayer-Vietoris argument on forms
and chains together: the periods of the difference of two primitives extend to functions on
chains because the real numbers are divisible.

## Main definitions

* `Manifold.DeRhamPeriods.IsPeriodDetermined P R K`.

## Main results

* `Manifold.DeRhamPeriods.IsPeriodDetermined.union`
* `Manifold.DeRhamPeriods.isPeriodDetermined_biUnion`
-/

open Set Filter SingularSubdivision Finsupp
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

open LocalCohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable (P : (q : ℕ) → (x : M) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ))

/-- Near the compact set `K` closed forms are determined by their periods relative to `R`, all
periods occur, and chains can be smoothed relative to `R`. -/
structure IsPeriodDetermined (R K : Set M) : Prop where
  /-- A closed form with zero periods is exact near `K`. -/
  exists_primitive : ∀ (q : ℕ) (U : Set M), IsOpen U → K ⊆ U →
    ∀ η ∈ cocyclesOn P U q, (∀ z ∈ relCycles I R U q, schainIntegral I η z = 0) →
      ∃ W, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ η ∈ coboundariesOn P W q
  /-- A function on chains vanishing on relative boundaries is given by periods near `K`. -/
  exists_form : ∀ (q : ℕ) (U : Set M), IsOpen U → K ⊆ U → ∀ c : SChain M q →ₗ[ℤ] ℝ,
    (∀ z ∈ relBoundaries I R U q, c z = 0) →
      ∃ W, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧
        ∃ η ∈ cocyclesOn P W q, ∀ z ∈ relCycles I R W q, schainIntegral I η z = c z
  /-- A chain near `K` with boundary smooth relative to `R` can be smoothed relative to `R`. -/
  exists_smoothing : CanSmooth I R (fun _ => univ) K

variable {P} {R : Set M}

/-- The empty set is determined by periods. -/
theorem isPeriodDetermined_empty : IsPeriodDetermined P R (∅ : Set M) where
  exists_primitive q U _ _ η _ _ := ⟨∅, isOpen_empty, subset_rfl, empty_subset U, by
    cases q with
    | zero => exact fun x hx => hx.elim
    | succ q => exact ⟨0, Submodule.zero_mem _, fun x hx => hx.elim⟩⟩
  exists_form q U _ _ c _ := ⟨∅, isOpen_empty, subset_rfl, empty_subset U, 0,
    ⟨fun x hx => hx.elim, fun x hx => hx.elim⟩, fun z hz => by
      have : z = 0 := support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem fun σ hσ =>
        ((relCycles_le_smoothIn hz).2 hσ ⟨stdSimplex.vertex 0, rfl⟩).elim
      rw [this, map_zero, map_zero]⟩
  exists_smoothing := canSmooth_empty

/-- A set with sets determined by periods arbitrarily close above it is determined by periods. -/
theorem isPeriodDetermined_of_forall_exists_between {K : Set M}
    (h : ∀ U, IsOpen U → K ⊆ U → ∃ K', K ⊆ K' ∧ K' ⊆ U ∧ IsPeriodDetermined P R K') :
    IsPeriodDetermined P R K where
  exists_primitive q U hU hKU η hη hz := by
    obtain ⟨K', hKK', hK'U, hK'⟩ := h U hU hKU
    obtain ⟨W, hW, hKW, hWU, hex⟩ := hK'.exists_primitive q U hU hK'U η hη hz
    exact ⟨W, hW, hKK'.trans hKW, hWU, hex⟩
  exists_form q U hU hKU c hc := by
    obtain ⟨K', hKK', hK'U, hK'⟩ := h U hU hKU
    obtain ⟨W, hW, hKW, hWU, hex⟩ := hK'.exists_form q U hU hK'U c hc
    exact ⟨W, hW, hKK'.trans hKW, hWU, hex⟩
  exists_smoothing := canSmooth_of_forall_exists_between fun U hU hKU => by
    obtain ⟨K', hKK', hK'U, hK'⟩ := h U hU hKU
    exact ⟨K', hKK', hK'U, hK'.exists_smoothing⟩

section Union

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] {K₁ K₂ : Set M}

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- Two smooth chains in `V₁` and `V₂` with boundaries cancelling outside `R` have a common
relative cycle on `V₁ ∩ V₂`. -/
theorem exists_connecting_cycle {V₁ V₂ : Set M} {k : ℕ} {a b : SChain M (k + 1)}
    (ha : a ∈ smoothIn I V₁ (k + 1)) (hb : b ∈ chainsIn V₂ (k + 1))
    (hab : sbdry M k a + sbdry M k b ∈ chainsIn R k) :
    ∃ u ∈ relCycles I R (V₁ ∩ V₂) k,
      sbdry M k a - u ∈ chainsIn R k ∧ sbdry M k b + u ∈ chainsIn R k := by
  obtain ⟨u, hua, hub, h₁, h₂⟩ := exists_common_part _ hab
  refine ⟨u, mem_relCycles.2 ⟨⟨fun σ hσ => (sbdry_mem_smoothIn ha).1 (hua hσ),
    fun σ hσ => subset_inter ((sbdry_mem_smoothIn ha).2 (hua hσ))
      ((sbdry_mem_chainsIn hb) (hub hσ))⟩, ?_⟩, h₁, h₂⟩
  have h := (isRelCycle_sbdry (R := R) a).add (isRelCycle_of_mem (neg_mem h₁))
  rwa [show sbdry M k a + -(sbdry M k a - u) = u by abel] at h

variable (hd : IsStableUnderExtDeriv P) (hvan : IntegralVanishesOn P R)
  (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
  (h₁ : IsPeriodDetermined P R K₁) (h₂ : IsPeriodDetermined P R K₂)
  (h₁₂ : IsPeriodDetermined P R (K₁ ∩ K₂))

include hd hvan hK₁ hK₂ h₁ h₂ h₁₂

/-- A closed form with zero periods near a union is exact near it. -/
theorem exists_primitive_union {q : ℕ} {U : Set M} (hU : IsOpen U) (hKU : K₁ ∪ K₂ ⊆ U)
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hη : η ∈ cocyclesOn P U q)
    (hz : ∀ z ∈ relCycles I R U q, schainIntegral I η z = 0) :
    ∃ W, IsOpen W ∧ K₁ ∪ K₂ ⊆ W ∧ W ⊆ U ∧ η ∈ coboundariesOn P W q := by
  cases q with
  | zero => exact ⟨U, hU, hKU, subset_rfl, fun x hx => eq_zero_of_forall_schainIntegral_zero hz hx⟩
  | succ p =>
    obtain ⟨W₁, hW₁, hKW₁, hW₁U, α, hα, hαd⟩ :=
      h₁.exists_primitive _ U hU (subset_union_left.trans hKU) η hη hz
    obtain ⟨W₂, hW₂, hKW₂, hW₂U, β, hβ, hβd⟩ :=
      h₂.exists_primitive _ U hU (subset_union_right.trans hKU) η hη hz
    have hW : IsOpen (W₁ ∩ W₂) := hW₁.inter hW₂
    set δ := α - β
    have hα' := smoothFormsOn_anti (V := W₁ ∩ W₂) inter_subset_left p hα
    have hβ' := smoothFormsOn_anti (V := W₁ ∩ W₂) inter_subset_right p hβ
    -- the periods of the difference as two functions on chains
    let A := relCycles I R (W₁ ∩ W₂) p × relBoundaries I R W₁ p × relBoundaries I R W₂ p
    let pz : A →ₗ[ℤ] SChain M p := (relCycles I R (W₁ ∩ W₂) p).subtype ∘ₗ LinearMap.fst ℤ _ _
    let px : A →ₗ[ℤ] SChain M p :=
      (relBoundaries I R W₁ p).subtype ∘ₗ LinearMap.fst ℤ _ _ ∘ₗ LinearMap.snd ℤ _ _
    let py : A →ₗ[ℤ] SChain M p :=
      (relBoundaries I R W₂ p).subtype ∘ₗ LinearMap.snd ℤ _ _ ∘ₗ LinearMap.snd ℤ _ _
    obtain ⟨g, hg⟩ := AlgebraicTopology.exists_linearMap_comp_eq_of_ker_le
      (Module.Baer.of_divisible ℝ) ((pz + px).prod (py - pz)) (schainIntegral I δ ∘ₗ pz)
      fun ⟨⟨z, hzz⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩ hker => by
        obtain ⟨_, ⟨a, ha, rfl⟩, r, hr, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨_, ⟨b, hb, rfl⟩, s, hs, rfl⟩ := Submodule.mem_sup.1 hy
        have e₁ : z + (sbdry M p a + r) = 0 := congrArg Prod.fst hker
        have e₂ : sbdry M p b + s - z = 0 := congrArg Prod.snd hker
        show schainIntegral I δ z = 0
        obtain ⟨hzs, hzc⟩ := relCycles_le_smoothIn hzz
        have hab : a + b ∈ relCycles I R U (p + 1) := by
          refine mem_relCycles.2 ⟨add_mem (smoothIn_mono hW₁U ha) (smoothIn_mono hW₂U hb), ?_⟩
          show sbdry M p (a + b) ∈ chainsIn R p
          rw [map_add, show sbdry M p a + sbdry M p b = -(r + s) by
            rw [eq_neg_iff_add_eq_zero]
            linear_combination (norm := abel) e₁ + e₂]
          exact neg_mem (add_mem (chainsIn_mono inter_subset_right hr.2)
            (chainsIn_mono inter_subset_right hs.2))
        have hia : schainIntegral I α (sbdry M p a) = schainIntegral I η a := by
          rw [← schainIntegral_extDeriv hW₁ hα ha.1 ha.2, schainIntegral_congr ha.2 hαd]
        have hib : schainIntegral I β (sbdry M p b) = schainIntegral I η b := by
          rw [← schainIntegral_extDeriv hW₂ hβ hb.1 hb.2, schainIntegral_congr hb.2 hβd]
        have hza : z = -(sbdry M p a + r) := eq_neg_of_add_eq_zero_left e₁
        have hzb : z = sbdry M p b + s := (sub_eq_zero.1 e₂).symm
        rw [schainIntegral_sub hW hα' hβ' hzs hzc, show schainIntegral I α z = -schainIntegral I η a
            by rw [hza, map_neg, map_add, hia, hvan p W₁ hW₁ α hα r hr, add_zero],
          show schainIntegral I β z = schainIntegral I η b
            by rw [hzb, map_add, hib, hvan p W₂ hW₂ β hβ s hs, add_zero]]
        linarith [(map_add (schainIntegral I η) a b).symm.trans (hz _ hab)]
    have hg' : ∀ z ∈ relCycles I R (W₁ ∩ W₂) p, ∀ x ∈ relBoundaries I R W₁ p,
        ∀ y ∈ relBoundaries I R W₂ p, g (z + x, y - z) = schainIntegral I δ z :=
      fun z hzz x hx y hy => LinearMap.congr_fun hg (⟨z, hzz⟩, ⟨x, hx⟩, ⟨y, hy⟩)
    obtain ⟨V₁, hV₁, hKV₁, hV₁W, γ₁, hγ₁, hγ₁c⟩ := h₁.exists_form p W₁ hW₁ hKW₁
      (g ∘ₗ LinearMap.inl ℤ _ _) fun x hx => by
        simpa using hg' 0 (zero_mem _) x hx 0 (zero_mem _)
    obtain ⟨V₂, hV₂, hKV₂, hV₂W, γ₂, hγ₂, hγ₂c⟩ := h₂.exists_form p W₂ hW₂ hKW₂
      (g ∘ₗ LinearMap.inr ℤ _ _) fun y hy => by
        simpa using hg' 0 (zero_mem _) 0 (zero_mem _) y hy
    set α' := α - γ₁
    set β' := β - γ₂
    have ha' : α' ∈ smoothFormsOn P V₁ p := sub_mem (smoothFormsOn_anti hV₁W p hα) hγ₁.1
    have hb' : β' ∈ smoothFormsOn P V₂ p := sub_mem (smoothFormsOn_anti hV₂W p hβ) hγ₂.1
    have had' : ∀ x ∈ V₁, extDeriv I α' x = η x := fun x hx => by
      rw [extDeriv_sub_apply (smoothFormsOn_anti hV₁W p hα) hγ₁.1 hx, hγ₁.2 x hx, sub_zero,
        hαd x (hV₁W hx)]
    have hbd' : ∀ x ∈ V₂, extDeriv I β' x = η x := fun x hx => by
      rw [extDeriv_sub_apply (smoothFormsOn_anti hV₂W p hβ) hγ₂.1 hx, hγ₂.2 x hx, sub_zero,
        hβd x (hV₂W hx)]
    have hV : IsOpen (V₁ ∩ V₂) := hV₁.inter hV₂
    have ha₂ := smoothFormsOn_anti (V := V₁ ∩ V₂) inter_subset_left p ha'
    have hb₂ := smoothFormsOn_anti (V := V₁ ∩ V₂) inter_subset_right p hb'
    obtain ⟨W, hWo, hKW, -, hex⟩ := h₁₂.exists_primitive p (V₁ ∩ V₂) hV
      (inter_subset_inter hKV₁ hKV₂) (α' - β') ⟨sub_mem ha₂ hb₂, fun x hx => by
        rw [extDeriv_sub_apply ha₂ hb₂ hx, had' x hx.1, hbd' x hx.2, sub_self]⟩ fun z hzr => by
        obtain ⟨hzs, hzc⟩ := relCycles_le_smoothIn hzr
        have hzW : z ∈ relCycles I R (W₁ ∩ W₂) p :=
          relCycles_mono (inter_subset_inter hV₁W hV₂W) hzr
        have e := hg' z hzW 0 (zero_mem _) 0 (zero_mem _)
        simp only [add_zero, zero_sub] at e
        have hc₁ := hγ₁c z (relCycles_mono inter_subset_left hzr)
        have hc₂ := hγ₂c z (relCycles_mono inter_subset_right hzr)
        simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply] at hc₁ hc₂
        rw [show (z, -z) = (z, (0 : SChain M p)) - (0, z) by simp, map_sub, ← hc₁, ← hc₂,
          schainIntegral_sub hW hα' hβ' (relCycles_le_smoothIn hzW).1
            (relCycles_le_smoothIn hzW).2] at e
        rw [schainIntegral_sub hV ha₂ hb₂ hzs hzc,
          schainIntegral_sub hV₁ (smoothFormsOn_anti hV₁W p hα) hγ₁.1 hzs
            (chainsIn_mono inter_subset_left hzc),
          schainIntegral_sub hV₂ (smoothFormsOn_anti hV₂W p hβ) hγ₂.1 hzs
            (chainsIn_mono inter_subset_right hzc)]
        linarith
    obtain ⟨f, X₁, X₂, hf, hX₁, hX₂, hKX₁, hKX₂, hX₁V, hX₂V, hX₁f, hX₂f, hXW⟩ :=
      exists_separated (I := I) hK₁ hK₂ hV₁ hV₂ hWo hKV₁ hKV₂ hKW
    exact ⟨X₁ ∪ X₂, hX₁.union hX₂, union_subset_union hKX₁ hKX₂,
      union_subset ((hX₁V.trans hV₁W).trans hW₁U) ((hX₂V.trans hV₂W).trans hW₂U),
      exists_glued_primitive hd hX₁ hX₂ hWo hf hX₁f hX₂f hXW (smoothFormsOn_anti hX₁V p ha')
        (fun x hx => had' x (hX₁V hx)) (smoothFormsOn_anti hX₂V p hb')
        (fun x hx => hbd' x (hX₂V hx)) hex⟩

omit h₁ h₂ in
/-- A function on chains which vanishes on the relative boundaries in a union and on the relative
cycles in each piece is given, after shrinking, by the periods of a closed form. -/
theorem exists_form_correction {p : ℕ} {V₁ V₂ : Set M} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hKV₁ : K₁ ⊆ V₁) (hKV₂ : K₂ ⊆ V₂) (F : SChain M (p + 1) →ₗ[ℤ] ℝ)
    (hF : ∀ z ∈ relBoundaries I R (V₁ ∪ V₂) (p + 1), F z = 0)
    (hF₁ : ∀ z ∈ relCycles I R V₁ (p + 1), F z = 0)
    (hF₂ : ∀ z ∈ relCycles I R V₂ (p + 1), F z = 0) :
    ∃ X₁ X₂, IsOpen X₁ ∧ IsOpen X₂ ∧ K₁ ⊆ X₁ ∧ K₂ ⊆ X₂ ∧ X₁ ⊆ V₁ ∧ X₂ ⊆ V₂ ∧
      ∃ χ ∈ cocyclesOn P (X₁ ∪ X₂) (p + 1),
        ∀ z ∈ relCycles I R (X₁ ∪ X₂) (p + 1), schainIntegral I χ z = F z := by
  classical
  let A : Submodule ℤ ((smoothIn I V₁ (p + 1) × smoothIn I V₂ (p + 1)) ×
      (relCycles I R (V₁ ∩ V₂) p × relBoundaries I R (V₁ ∩ V₂) p)) :=
    { carrier := {v | sbdry M p v.1.1 - v.2.1 ∈ chainsIn R p ∧
        sbdry M p v.1.2 + v.2.1 ∈ chainsIn R p}
      zero_mem' := by simp
      add_mem' := fun {v w} hv hw => by
        constructor
        · convert add_mem hv.1 hw.1 using 1
          simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
          abel
        · convert add_mem hv.2 hw.2 using 1
          simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
          abel
      smul_mem' := fun r v hv => by
        constructor
        · convert Submodule.smul_mem _ r hv.1 using 1
          simp [smul_sub]
        · convert Submodule.smul_mem _ r hv.2 using 1
          simp [smul_add] }
  let pa : A →ₗ[ℤ] SChain M (p + 1) := (smoothIn I V₁ (p + 1)).subtype ∘ₗ
    LinearMap.fst ℤ _ _ ∘ₗ LinearMap.fst ℤ _ _ ∘ₗ A.subtype
  let pb : A →ₗ[ℤ] SChain M (p + 1) := (smoothIn I V₂ (p + 1)).subtype ∘ₗ
    LinearMap.snd ℤ _ _ ∘ₗ LinearMap.fst ℤ _ _ ∘ₗ A.subtype
  let pu : A →ₗ[ℤ] SChain M p := (relCycles I R (V₁ ∩ V₂) p).subtype ∘ₗ
    LinearMap.fst ℤ _ _ ∘ₗ LinearMap.snd ℤ _ _ ∘ₗ A.subtype
  let pt : A →ₗ[ℤ] SChain M p := (relBoundaries I R (V₁ ∩ V₂) p).subtype ∘ₗ
    LinearMap.snd ℤ _ _ ∘ₗ LinearMap.snd ℤ _ _ ∘ₗ A.subtype
  obtain ⟨e, he⟩ := AlgebraicTopology.exists_linearMap_comp_eq_of_ker_le
    (Module.Baer.of_divisible ℝ) (pu + pt) (F ∘ₗ (pa + pb))
    fun ⟨⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, ⟨u, hu⟩, ⟨t, ht⟩⟩, hua, hub⟩ hker => by
      obtain ⟨_, ⟨w, hw, rfl⟩, r, hr, rfl⟩ := Submodule.mem_sup.1 ht
      have hu' : u = -(sbdry M p w + r) := eq_neg_of_add_eq_zero_left hker
      replace hua : sbdry M p a - u ∈ chainsIn R p := hua
      replace hub : sbdry M p b + u ∈ chainsIn R p := hub
      have hrR : r ∈ chainsIn R p := chainsIn_mono inter_subset_right hr.2
      have haw : a + w ∈ relCycles I R V₁ (p + 1) := by
        refine mem_relCycles.2 ⟨add_mem ha (smoothIn_mono inter_subset_left hw), ?_⟩
        show sbdry M p (a + w) ∈ chainsIn R p
        rw [map_add, show sbdry M p a + sbdry M p w = (sbdry M p a - u) - r by rw [hu']; abel]
        exact sub_mem hua hrR
      have hbw : b - w ∈ relCycles I R V₂ (p + 1) := by
        refine mem_relCycles.2 ⟨sub_mem hb (smoothIn_mono inter_subset_right hw), ?_⟩
        show sbdry M p (b - w) ∈ chainsIn R p
        rw [map_sub, show sbdry M p b - sbdry M p w = (sbdry M p b + u) + r by rw [hu']; abel]
        exact add_mem hub hrR
      show F (a + b) = 0
      rw [show a + b = (a + w) + (b - w) by abel, map_add,
        show F (a + w) = 0 from hF₁ _ haw,
        show F (b - w) = 0 from hF₂ _ hbw, add_zero]
  have he' : ∀ a ∈ smoothIn I V₁ (p + 1), ∀ b ∈ smoothIn I V₂ (p + 1),
      ∀ u ∈ relCycles I R (V₁ ∩ V₂) p, ∀ t ∈ relBoundaries I R (V₁ ∩ V₂) p,
      sbdry M p a - u ∈ chainsIn R p → sbdry M p b + u ∈ chainsIn R p →
        e (u + t) = F (a + b) :=
    fun a ha b hb u hu t ht hua hub =>
      LinearMap.congr_fun he ⟨((⟨a, ha⟩, ⟨b, hb⟩), (⟨u, hu⟩, ⟨t, ht⟩)), hua, hub⟩
  obtain ⟨W', hW', hKW', hW'V, δ, hδ, hδe⟩ := h₁₂.exists_form p (V₁ ∩ V₂) (hV₁.inter hV₂)
    (inter_subset_inter hKV₁ hKV₂) e fun t ht => by
      simpa using he' 0 (zero_mem _) 0 (zero_mem _) 0 (zero_mem _) t ht (by simp) (by simp)
  obtain ⟨g, X₁, X₂, hg, hX₁, hX₂, hKX₁, hKX₂, hX₁V, hX₂V, hX₁g, hX₂g, hXW⟩ :=
    exists_separated (I := I) hK₁ hK₂ hV₁ hV₂ hW' hKV₁ hKV₂ hKW'
  obtain ⟨η₁, hη₁def⟩ : ∃ η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ,
      η = fun x => if x ∈ W' then g x • δ x else 0 := ⟨_, rfl⟩
  obtain ⟨η₂, hη₂def⟩ : ∃ η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ,
      η = fun x => if x ∈ W' then (g x - 1) • δ x else 0 := ⟨_, rfl⟩
  have hη₁ : η₁ ∈ smoothFormsOn P X₁ p := hη₁def ▸ indicator_fun_smul_mem hW' hg hδ.1 hX₁g
  have hη₂ : η₂ ∈ smoothFormsOn P X₂ p :=
    hη₂def ▸ indicator_fun_smul_mem hW' (hg.sub contMDiff_const) hδ.1 (by
      simpa [sub_eq_zero] using hX₂g)
  have hη : ∀ x ∈ W', η₁ x - η₂ x = δ x := fun x hx => by
    rw [hη₁def, hη₂def]
    simp only [if_pos hx]
    rw [← sub_smul, sub_sub_cancel, one_smul]
  obtain ⟨χ, hχ, hχ₁, hχ₂⟩ := exists_glued_cocycle hX₁ hX₂
    (extDeriv_mem_cocyclesOn hd hX₁ hη₁) (extDeriv_mem_cocyclesOn hd hX₂ hη₂) fun x hx => by
      refine sub_eq_zero.1 ?_
      rw [← extDeriv_sub_apply (U := X₁ ∩ X₂) (smoothFormsOn_anti inter_subset_left p hη₁)
        (smoothFormsOn_anti inter_subset_right p hη₂) hx,
        extDeriv_congr_of_eqOn hW' (η := η₁ - η₂) (η' := δ)
          (fun y hy => hη y hy) (hXW hx), hδ.2 x (hXW hx)]
  refine ⟨X₁, X₂, hX₁, hX₂, hKX₁, hKX₂, hX₁V, hX₂V, χ, hχ, fun z hz => ?_⟩
  have hXV : X₁ ∪ X₂ ⊆ V₁ ∪ V₂ := union_subset_union hX₁V hX₂V
  obtain ⟨a, ha, b, hb, hab, hzab⟩ := exists_relCycles_decomposition hX₁ hX₂ hz
  obtain ⟨u, hu, hua, hub⟩ := exists_connecting_cycle ha hb.2 hab
  obtain ⟨hus, huc⟩ := relCycles_le_smoothIn hu
  have hFz : F z = F (a + b) :=
    sub_eq_zero.1 ((map_sub F z (a + b)).symm.trans (hF _ (relBoundaries_mono hXV hzab)))
  have hχz : schainIntegral I χ z = schainIntegral I χ (a + b) := sub_eq_zero.1 <| by
    rw [← map_sub]
    exact schainIntegral_eq_zero_of_mem_relBoundaries hvan (hX₁.union hX₂) hχ hzab
  have hχa : schainIntegral I χ a = schainIntegral I η₁ u := by
    have h0 : schainIntegral I η₁ (sbdry M p a - u) = 0 :=
      hvan p X₁ hX₁ η₁ hη₁ _ ⟨sub_mem (sbdry_mem_smoothChains ha.1) hus, by
        rw [chainsIn_inter]
        exact ⟨sub_mem (sbdry_mem_chainsIn ha.2) (chainsIn_mono inter_subset_left huc), hua⟩⟩
    rw [map_sub, sub_eq_zero] at h0
    rw [schainIntegral_congr ha.2 hχ₁, schainIntegral_extDeriv hX₁ hη₁ ha.1 ha.2, h0]
  have hχb : schainIntegral I χ b = -schainIntegral I η₂ u := by
    have h0 : schainIntegral I η₂ (sbdry M p b + u) = 0 :=
      hvan p X₂ hX₂ η₂ hη₂ _ ⟨add_mem (sbdry_mem_smoothChains hb.1) hus, by
        rw [chainsIn_inter]
        exact ⟨add_mem (sbdry_mem_chainsIn hb.2) (chainsIn_mono inter_subset_right huc), hub⟩⟩
    rw [map_add] at h0
    rw [schainIntegral_congr hb.2 hχ₂, schainIntegral_extDeriv hX₂ hη₂ hb.1 hb.2]
    linarith
  have hδu : schainIntegral I δ u = F (a + b) := by
    have huW := relCycles_mono hXW hu
    rw [hδe u huW]
    simpa using he' a (smoothIn_mono hX₁V ha) b (smoothIn_mono hX₂V hb) u
      (relCycles_mono (inter_subset_inter hX₁V hX₂V) hu) 0 (zero_mem _) hua hub
  have hsub : schainIntegral I δ u = schainIntegral I η₁ u - schainIntegral I η₂ u := by
    rw [← schainIntegral_sub (P := P) (hX₁.inter hX₂)
      (smoothFormsOn_anti inter_subset_left p hη₁)
      (smoothFormsOn_anti inter_subset_right p hη₂) hus huc]
    exact schainIntegral_congr huc fun y hy => (hη y (hXW hy)).symm
  linarith [map_add (schainIntegral I χ) a b]

/-- Every function on chains which vanishes on relative boundaries near a union is given by the
periods of a closed form near it. -/
theorem exists_form_union {q : ℕ} {U : Set M} (hU : IsOpen U) (hKU : K₁ ∪ K₂ ⊆ U)
    (c : SChain M q →ₗ[ℤ] ℝ) (hc : ∀ z ∈ relBoundaries I R U q, c z = 0) :
    ∃ W, IsOpen W ∧ K₁ ∪ K₂ ⊆ W ∧ W ⊆ U ∧
      ∃ η ∈ cocyclesOn P W q, ∀ z ∈ relCycles I R W q, schainIntegral I η z = c z := by
  classical
  obtain ⟨W₁, hW₁, hKW₁, hW₁U, γ₁, hγ₁, hc₁⟩ :=
    h₁.exists_form q U hU (subset_union_left.trans hKU) c hc
  obtain ⟨W₂, hW₂, hKW₂, hW₂U, γ₂, hγ₂, hc₂⟩ :=
    h₂.exists_form q U hU (subset_union_right.trans hKU) c hc
  have hW : IsOpen (W₁ ∩ W₂) := hW₁.inter hW₂
  have hγ₁' := cocyclesOn_mono (V := W₁ ∩ W₂) inter_subset_left hγ₁
  have hγ₂' := cocyclesOn_mono (V := W₁ ∩ W₂) inter_subset_right hγ₂
  obtain ⟨W, hWo, hKW, -, hex⟩ := h₁₂.exists_primitive q (W₁ ∩ W₂) hW
    (inter_subset_inter hKW₁ hKW₂) (γ₁ - γ₂) (sub_mem hγ₁' hγ₂') fun z hz => by
      rw [schainIntegral_sub hW hγ₁'.1 hγ₂'.1 (relCycles_le_smoothIn hz).1
        (relCycles_le_smoothIn hz).2, hc₁ z (relCycles_mono inter_subset_left hz),
        hc₂ z (relCycles_mono inter_subset_right hz), sub_self]
  obtain ⟨f, V₁, V₂, hf, hV₁, hV₂, hKV₁, hKV₂, hV₁W, hV₂W, hV₁f, hV₂f, hVW⟩ :=
    exists_separated (I := I) hK₁ hK₂ hW₁ hW₂ hWo hKW₁ hKW₂ hKW
  obtain ⟨a, b, ha, had, hb, hbd, hax, hbx, hab⟩ := exists_agreeing hd hV₁ hV₂ hWo hf hV₁f hV₂f hVW
    (smoothFormsOn_anti hV₁W q hγ₁.1) (smoothFormsOn_anti hV₂W q hγ₂.1) hex
  obtain ⟨θ, hθ, hθ₁, hθ₂⟩ := exists_glued_cocycle hV₁ hV₂
    (a := a) (b := b) ⟨ha, fun x hx => (had x hx).trans (hγ₁.2 x (hV₁W hx))⟩
    ⟨hb, fun x hx => (hbd x hx).trans (hγ₂.2 x (hV₂W hx))⟩ hab
  have hVU : V₁ ∪ V₂ ⊆ U :=
    union_subset (hV₁W.trans hW₁U) (hV₂W.trans hW₂U)
  -- the periods on each piece
  have hper₁ : ∀ z ∈ relCycles I R V₁ q, schainIntegral I θ z = c z := fun z hz => by
    obtain ⟨hzs, hzc⟩ := relCycles_le_smoothIn hz
    have := schainIntegral_eq_zero_of_mem_coboundariesOn hvan hV₁ hax hz
    rw [schainIntegral_sub hV₁ ha (smoothFormsOn_anti hV₁W q hγ₁.1) hzs hzc, sub_eq_zero] at this
    rw [schainIntegral_congr hzc hθ₁, this, hc₁ z (relCycles_mono hV₁W hz)]
  have hper₂ : ∀ z ∈ relCycles I R V₂ q, schainIntegral I θ z = c z := fun z hz => by
    obtain ⟨hzs, hzc⟩ := relCycles_le_smoothIn hz
    have := schainIntegral_eq_zero_of_mem_coboundariesOn hvan hV₂ hbx hz
    rw [schainIntegral_sub hV₂ hb (smoothFormsOn_anti hV₂W q hγ₂.1) hzs hzc, sub_eq_zero] at this
    rw [schainIntegral_congr hzc hθ₂, this, hc₂ z (relCycles_mono hV₂W hz)]
  cases q with
  | zero =>
    refine ⟨V₁ ∪ V₂, hV₁.union hV₂, union_subset_union hKV₁ hKV₂, hVU, θ, hθ, fun z hz => ?_⟩
    refine sub_eq_zero.1 (eq_zero_of_mem_chainsIn_zero (S := V₁ ∪ V₂)
      (schainIntegral I θ - c) (fun x hx => sub_eq_zero.2 ?_) hz.2)
    exact hx.elim (fun h => hper₁ _ (single_mem_relCycles_zero h 1))
      fun h => hper₂ _ (single_mem_relCycles_zero h 1)
  | succ p =>
    -- the defect as a function on cycles of the intersection
    set F : SChain M (p + 1) →ₗ[ℤ] ℝ := schainIntegral I θ - c
    have hF : ∀ z ∈ relBoundaries I R (V₁ ∪ V₂) (p + 1), F z = 0 := fun z hz => by
      show schainIntegral I θ z - c z = 0
      rw [schainIntegral_eq_zero_of_mem_relBoundaries hvan (hV₁.union hV₂) hθ hz,
        hc z (relBoundaries_mono hVU hz), sub_zero]
    obtain ⟨X₁, X₂, hX₁, hX₂, hKX₁, hKX₂, hX₁V, hX₂V, χ, hχ, hχc⟩ :=
      exists_form_correction hd hvan hK₁ hK₂ h₁₂ hV₁ hV₂ hKV₁ hKV₂ F hF
        (fun z hz => sub_eq_zero.2 (hper₁ z hz)) fun z hz => sub_eq_zero.2 (hper₂ z hz)
    have hXV : X₁ ∪ X₂ ⊆ V₁ ∪ V₂ := union_subset_union hX₁V hX₂V
    refine ⟨X₁ ∪ X₂, hX₁.union hX₂, union_subset_union hKX₁ hKX₂, hXV.trans hVU, θ - χ,
      sub_mem (cocyclesOn_mono hXV hθ) hχ, fun z hz => ?_⟩
    rw [schainIntegral_sub (hX₁.union hX₂) (cocyclesOn_mono hXV hθ).1 hχ.1
      (relCycles_le_smoothIn hz).1 (relCycles_le_smoothIn hz).2, hχc z hz]
    exact sub_sub_cancel _ _

/-- **Mayer-Vietoris.**  The union of two compact sets determined by periods whose intersection is
determined by periods is determined by periods. -/
theorem IsPeriodDetermined.union : IsPeriodDetermined P R (K₁ ∪ K₂) where
  exists_primitive _ _ hU hKU _ hη hz :=
    exists_primitive_union hd hvan hK₁ hK₂ h₁ h₂ h₁₂ hU hKU hη hz
  exists_form _ _ hU hKU c hc := exists_form_union hd hvan hK₁ hK₂ h₁ h₂ h₁₂ hU hKU c hc
  exists_smoothing :=
    h₁.exists_smoothing.union isAffineStable_univ hK₁ hK₂ h₂.exists_smoothing h₁₂.exists_smoothing

omit hK₁ hK₂ h₁ h₂ h₁₂ in
/-- A finite union of members of a class, closed under intersections, of compact sets determined
by periods is determined by periods. -/
theorem isPeriodDetermined_biUnion (𝒞 : Set (Set M)) (hc : ∀ C ∈ 𝒞, IsCompact C)
    (hi : ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, C ∩ D ∈ 𝒞) (hQ : ∀ C ∈ 𝒞, IsPeriodDetermined P R C) {ι : Type*}
    (s : Finset ι) (C : ι → Set M) (hC : ∀ i ∈ s, C i ∈ 𝒞) :
    IsPeriodDetermined P R (⋃ i ∈ s, C i) :=
  biUnion_induction isPeriodDetermined_empty
    (fun _ _ hc₁ hc₂ a b c => IsPeriodDetermined.union hd hvan hc₁ hc₂ a b c) 𝒞 hc hi hQ s C hC

end Union

end Manifold.DeRhamPeriods
