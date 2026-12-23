/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.BundleIso
import Canon.Lemmas.QuantumRep.BundleMaps.FlatPhases
import Canon.Lemmas.QuantumRep.BundleMaps.LocalMap
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeCharts

/-!
# Maps between the line bundles of moduli spaces

Let a map from one moduli space of flat connections to another, given by a map of representations,
take the Chern form of the line bundle of the second back to `k` times that of the first. Then it is
covered by a map from the circle bundle of the first to that of the second that turns by `cᵏ` when
the first is turned by `c`, and takes the connection form back to `k` times the first one: the line
bundle of the second moduli space goes back to the `k`-th power of that of the first.

## Main results

* `QuantumRep.SUn.QuantumModuli.exists_powerBundleMap`
-/

open FurtherTheory.Faithful FlatConnection Filter QuantumRep.BundleMaps Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace QuantumRep.BundleMaps

variable {T : Type*} [MulAction Circle T] (hf : ∀ (c : Circle) (p : T), c • p = p → c = 1)
include hf

/-- The phase between two points of a fibre is the rotation that takes one to the other. -/
theorem circlePhase_eq_of_free {p q : T} {c : Circle} (h : c • p = q) : circlePhase p q = c :=
  circle_eq_of_smul_eq hf ((circlePhase_smul ⟨c, h⟩).trans h.symm)

/-- The phases of two points of a fibre relative to a third one. -/
theorem circlePhase_div {p q r : T} (hq : ∃ c : Circle, c • p = q) (hr : ∃ c : Circle, c • p = r) :
    circlePhase p r / circlePhase p q = circlePhase q r :=
  (circlePhase_eq_of_free hf (by
    rw [div_eq_mul_inv, mul_smul, inv_smul_eq_iff.2 (circlePhase_smul hq).symm,
      circlePhase_smul hr])).symm

end QuantumRep.BundleMaps

namespace QuantumRep.SUn.QuantumModuli

variable {g n n' : ℕ} {d : ZMod n} {d' : ZMod n'}

attribute [local instance] irrAction

/-- **Maps between the line bundles of moduli spaces** over a map that takes the Chern form of the
second back to a multiple of that of the first. -/
theorem exists_powerBundleMap (Q : QuantumModuli g n d) (Q' : QuantumModuli g n' d') {k : ℕ}
    {f : centralHolonomyVariety g _ (specialUnitaryCentre n d) →
      centralHolonomyVariety g _ (specialUnitaryCentre n' d')}
    (hfs : ∀ γ, IsSmoothCurve γ → IsSmoothCurve fun t => f (γ t))
    {φ : SpecialUnitaryModuli g n d → SpecialUnitaryModuli g n' d'} (hφ : Continuous φ)
    (hf : ∀ ρ, φ (Quotient.mk'' ρ) = Quotient.mk'' (f ρ))
    {ψ : irreducibleModuli g n d → irreducibleModuli g n' d'} (hψφ : ∀ m, (ψ m).1 = φ m.1)
    (hψ : letI := Q.charted; letI := Q'.charted
      ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n')) ∞ ψ)
    (hψΩ : letI := Q.charted; letI := Q'.charted
      ∀ m (v w : EuclideanSpace ℝ (Fin (moduliDim g n))),
        Q'.form (ψ m) (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n')) ψ m v)
          (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n')) ψ m w) = k * Q.form m v w) :
    ∃ (Ψ : Q.Total → Q'.Total) (Ψ' : IrrTotal Q → IrrTotal Q'), Continuous Ψ ∧
      (∀ (c : Circle) p, Ψ (c • p) = c ^ k • Ψ p) ∧ (∀ p, Q'.proj (Ψ p) = φ (Q.proj p)) ∧
      (∀ p, (Ψ' p).1 = Ψ p.1) ∧
      ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n' + 1)) ∞ Ψ' ∧
      ∀ p (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))),
        Q'.θ (Ψ' p) (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n' + 1)) Ψ' p v) =
          k * Q.θ p v := by
  let _ := Q.charted
  let _ := Q'.charted
  have := Q.isManifold
  have := Q'.isManifold
  have hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin (moduliDim g n)))
      (fun (t : ℝ) (p : IrrTotal Q) => Circle.exp t • p) Q.projIrr Q.θ :=
    isCircleConnection Q.toPrequantumModuli
  have hc' : IsCircleConnection (E := EuclideanSpace ℝ (Fin (moduliDim g n')))
      (fun (t : ℝ) (p : IrrTotal Q') => Circle.exp t • p) Q'.projIrr Q'.θ :=
    isCircleConnection Q'.toPrequantumModuli
  have hπ := Q.isQuotientMap_proj.continuous
  have hπ' := Q'.isQuotientMap_proj.continuous
  obtain ⟨s, hs⟩ := Q.isQuotientMap_proj.surjective.hasRightInverse
  obtain ⟨s', hs'⟩ := Q'.isQuotientMap_proj.surjective.hasRightInverse
  -- sections of the first bundle near every class, and the maps to which they are taken
  have hloc (m : SpecialUnitaryModuli g n d) : ∃ (O : Set (SpecialUnitaryModuli g n d))
      (σ : SpecialUnitaryModuli g n d → Q.Total) (τ : SpecialUnitaryModuli g n d → Q'.Total),
      IsOpen O ∧ m ∈ O ∧ ContinuousOn σ O ∧ ContinuousOn τ O ∧ (∀ x ∈ O, Q.proj (σ x) = x) ∧
        (∀ x ∈ O, Q'.proj (τ x) = φ x) ∧ (m ∈ irreducibleModuli g n d →
          ∃ (σ' : irreducibleModuli g n d → IrrTotal Q)
            (τ' : irreducibleModuli g n d → IrrTotal Q'), ∀ x ∈ O, ∃ y : irreducibleModuli g n d,
              y.1 = x ∧ (σ' y).1 = σ x ∧ (τ' y).1 = τ x ∧
                IsLocalBundleMap (EuclideanSpace ℝ (Fin (moduliDim g n))) Q.projIrr Q.θ Q'.projIrr
                  Q'.θ ψ k σ' τ' y) := by
    by_cases hm : m ∈ irreducibleModuli g n d
    · obtain ⟨σ, τ, hστ⟩ := exists_isLocalBundleMap hc hc' (surjective_projIrr Q)
        (surjective_projIrr Q') (Ω := Q.form) (Ω' := Q'.form) Q.curvature Q'.curvature hψ hψΩ
        ⟨m, hm⟩
      obtain ⟨U, hU, hUo, hmU⟩ := eventually_nhds_iff.1 hστ
      have hv := isOpen_irreducibleModuli.isOpenEmbedding_subtypeVal
        (X := SpecialUnitaryModuli g n d) (s := irreducibleModuli g n d)
      let σ₁ := Function.extend Subtype.val (fun y => (σ y).1) s
      let τ₁ := Function.extend Subtype.val (fun y => (τ y).1) (s' ∘ φ)
      have hσ (y) : σ₁ y.1 = (σ y).1 := Subtype.val_injective.extend_apply _ _ y
      have hτ (y) : τ₁ y.1 = (τ y).1 := Subtype.val_injective.extend_apply _ _ y
      refine ⟨Subtype.val '' U, σ₁, τ₁, hv.isOpenMap _ hUo, ⟨_, hmU, rfl⟩, ?_, ?_, ?_, ?_,
        fun _ => ⟨σ, τ, ?_⟩⟩
      · rintro _ ⟨y, hy, rfl⟩
        refine (hv.continuousAt_iff.1 ?_).continuousWithinAt
        exact (continuous_subtype_val.continuousAt.comp
          (hU y hy).contMDiffAt_section.continuousAt).congr (.of_forall fun y => (hσ y).symm)
      · rintro _ ⟨y, hy, rfl⟩
        refine (hv.continuousAt_iff.1 ?_).continuousWithinAt
        exact (continuous_subtype_val.continuousAt.comp
          (hU y hy).contMDiffAt_map.continuousAt).congr (.of_forall fun y => (hτ y).symm)
      · rintro _ ⟨y, hy, rfl⟩
        rw [hσ]
        exact congrArg Subtype.val (hU y hy).proj_section
      · rintro _ ⟨y, hy, rfl⟩
        rw [hτ, ← hψφ]
        exact congrArg Subtype.val (hU y hy).proj_map
      · rintro _ ⟨y, hy, rfl⟩
        exact ⟨y, rfl, (hσ y).symm, (hτ y).symm, hU y hy⟩
    · obtain ⟨O, σ, hO, hmO, hσ, hσπ⟩ := exists_continuousOn_section Q.proj_eq_iff Q.free
        Q.isQuotientMap_proj m
      obtain ⟨O', τ, hO', hmO', hτ, hτπ⟩ := exists_continuousOn_section Q'.proj_eq_iff Q'.free
        Q'.isQuotientMap_proj (φ m)
      exact ⟨O ∩ φ ⁻¹' O', σ, τ ∘ φ, hO.inter (hO'.preimage hφ), ⟨hmO, hmO'⟩,
        hσ.mono inter_subset_left, hτ.comp hφ.continuousOn fun x hx => hx.2,
        fun x hx => hσπ x hx.1, fun x hx => hτπ _ hx.2, fun h => absurd h hm⟩
  choose O σ τ hO hmO hσ hτ hσπ hτπ hirr using hloc
  -- the phases of a point over a class and of a point over its image
  let e (x : SpecialUnitaryModuli g n d) (p : Q.Total) (p' : Q'.Total) : Circle :=
    circlePhase (s' (φ x)) p' / circlePhase (s x) p ^ k
  have he {m x} (hx : x ∈ O m) {p p'} (hp : Q.proj p = x) (hp' : Q'.proj p' = φ x) :
      e x p p' / e x (σ m x) (τ m x) = circlePhase (τ m x) p' / circlePhase (σ m x) p ^ k := by
    have h1 := circlePhase_div Q'.free ((Q'.proj_eq_iff (s' (φ x)) (τ m x)).1
      ((hs' _).trans (hτπ m x hx).symm)) ((Q'.proj_eq_iff _ p').1 ((hs' _).trans hp'.symm))
    have h2 := circlePhase_div Q.free ((Q.proj_eq_iff (s x) (σ m x)).1
      ((hs x).trans (hσπ m x hx).symm)) ((Q.proj_eq_iff _ p).1 ((hs x).trans hp.symm))
    rw [← h1, ← h2, div_pow, div_div_div_comm]
  have hcont {T : Type} [TopologicalSpace T] {S : Set T} {x : T → SpecialUnitaryModuli g n d}
      {p : T → Q.Total} {p' : T → Q'.Total} {m} (hx : ContinuousOn x S) (hp : ContinuousOn p S)
      (hp' : ContinuousOn p' S) (hxS : ∀ t ∈ S, x t ∈ O m) (hpx : ∀ t ∈ S, Q.proj (p t) = x t)
      (hpx' : ∀ t ∈ S, Q'.proj (p' t) = φ (x t)) :
      ContinuousOn (fun t => e (x t) (p t) (p' t) / e (x t) (σ m (x t)) (τ m (x t))) S := by
    refine ContinuousOn.congr (ContinuousOn.div' (ContinuousOn.circlePhase Q'.proj_eq_iff Q'.free
      ((hτ m).comp hx hxS) hp' fun t ht => ?_) ((ContinuousOn.circlePhase Q.proj_eq_iff Q.free
        ((hσ m).comp hx hxS) hp fun t ht => ?_).pow k))
      fun t ht => he (hxS t ht) (hpx t ht) (hpx' t ht)
    · exact (hτπ m _ (hxS t ht)).trans (hpx' t ht).symm
    · exact (hσπ m _ (hxS t ht)).trans (hpx t ht).symm
  -- the phases along the smooth curves of representations
  let Ph (γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)) (ε : ℝ → Circle) : Prop :=
    ∃ c c', IsParallelLift Q γ c ∧ IsParallelLift Q' (fun t => f (γ t)) c' ∧
      ε = fun t => e (Quotient.mk'' (γ t)) (c t) (c' t)
  have hPh (γ) (hγ : IsSmoothCurve γ) :
      Continuous (fun t => (Quotient.mk'' (γ t) : SpecialUnitaryModuli g n d)) ∧ ∃ ε, Ph γ ε ∧
        ∀ m t, Quotient.mk'' (γ t) ∈ O m → ContinuousAt (fun s => ε s /
          e (Quotient.mk'' (γ s)) (σ m (Quotient.mk'' (γ s))) (τ m (Quotient.mk'' (γ s)))) t := by
    obtain ⟨c, hc⟩ := exists_isParallelLift Q hγ
    obtain ⟨c', hc'⟩ := exists_isParallelLift Q' (hfs γ hγ)
    have hγc := (hπ.comp hc.continuous).congr hc.proj_eq
    refine ⟨hγc, _, ⟨c, c', hc, hc', rfl⟩, fun m t ht => ?_⟩
    exact (hcont (S := {s | Quotient.mk'' (γ s) ∈ O m}) hγc.continuousOn hc.continuous.continuousOn
      hc'.continuous.continuousOn (fun s hs => hs) (fun s _ => hc.proj_eq s) fun s _ =>
        (hc'.proj_eq s).trans (hf _).symm).continuousAt (((hO m).preimage hγc).mem_nhds ht)
  have hconst (m) (hm : m ∈ irreducibleModuli g n d) (γ ε) (h : Ph γ ε) (t)
      (ht : Quotient.mk'' (γ t) ∈ O m) : ∃ r : Circle, ∀ᶠ s in 𝓝 t, ε s /
        e (Quotient.mk'' (γ s)) (σ m (Quotient.mk'' (γ s))) (τ m (Quotient.mk'' (γ s))) = r := by
    obtain ⟨c, c', hγ, hγ', rfl⟩ := h
    obtain ⟨σ', τ', h'⟩ := hirr m hm
    have hγc := (hπ.comp hγ.continuous).congr hγ.proj_eq
    have hφc (s) : Q'.proj (c' s) = φ (Quotient.mk'' (γ s)) := (hγ'.proj_eq s).trans (hf _).symm
    obtain ⟨y, hy, -⟩ := h' _ ht
    obtain ⟨q, hq⟩ := hγ.exists_curve (t := t) (by
      rw [hγ.proj_eq, ← hy]
      exact y.2)
    obtain ⟨q', hq'⟩ := hγ'.exists_curve (t := t) (by
      rw [hφc, ← hy, ← hψφ]
      exact (ψ y).2)
    have hqγ (s) (hs : (q s).1 = c s) : (Q.projIrr (q s)).1 = Quotient.mk'' (γ s) :=
      (congrArg Q.proj hs).trans (hγ.proj_eq s)
    have h1 (x : irreducibleModuli g n d) (hx : x.1 ∈ O m) : (σ' x).1 = σ m x ∧
        (τ' x).1 = τ m x ∧ IsLocalBundleMap (EuclideanSpace ℝ (Fin (moduliDim g n))) Q.projIrr Q.θ
          Q'.projIrr Q'.θ ψ k σ' τ' x := by
      obtain ⟨y, hy, h2⟩ := h' _ hx
      exact (Subtype.ext hy : y = x) ▸ h2
    have hm' := (continuous_subtype_val.isOpen_preimage _ (hO m)).mem_nhds
      (by rwa [mem_preimage, hqγ t hq.self_of_nhds.1] : Q.projIrr (q t) ∈ Subtype.val ⁻¹' O m)
    obtain ⟨a, r, har⟩ := IsLocalBundleMap.exists_angle hc hc' (by simp) (by simp) (q := q)
      (q' := q') (eventually_of_mem hm' fun x hx => (h1 x hx).2.2) (hq.mono fun s hs => hs.2)
      (hq'.mono fun s hs => hs.2) (by
        filter_upwards [hq, hq'] with s hs hs'
        refine Subtype.ext ?_
        rw [hψφ, hqγ s hs.1, ← hφc]
        exact congrArg Q'.proj hs'.1)
    refine ⟨Circle.exp r, ?_⟩
    filter_upwards [har, hq, hq', ((hO m).preimage hγc).mem_nhds ht] with s h2 h3 h4 h5
    have hx := hqγ s h3.1
    obtain ⟨h6, h7, -⟩ := h1 (Q.projIrr (q s)) (hx ▸ h5)
    rw [hx] at h6 h7
    rw [he h5 (hγ.proj_eq s) (hφc s), circlePhase_eq_of_free Q.free (c := Circle.exp (a s)),
      circlePhase_eq_of_free Q'.free (c := Circle.exp (r + k * a s)), Circle.exp_add,
      Circle.exp_natCast_mul, mul_div_cancel_right]
    · rw [← h7, ← h4.1]
      exact congrArg Subtype.val h2.2
    · rw [← h6, ← h3.1]
      exact congrArg Subtype.val h2.1
  obtain ⟨b, hb⟩ := exists_flat_phase
    (LaszloCone.hasConeCharts (d := d) Q.two_le_genus Q.rank_pos).hasPhaseFunctions Q.two_le_genus
    Q.rank_pos (u := fun m x => e x (σ m x) (τ m x)) hO hmO
    (fun m m' => hcont continuousOn_id ((hσ m).mono inter_subset_left)
      ((hτ m).mono inter_subset_left) (fun x hx => hx.2) (fun x hx => hσπ m x hx.1)
      fun x hx => hτπ m x hx.1) hPh fun m hm γ ε h t ht => by
    obtain ⟨r, hr⟩ := hconst m hm γ ε h t ht
    exact hr.mono fun s hs => hs.trans hr.self_of_nhds.symm
  let u (m x : SpecialUnitaryModuli g n d) : Circle := e x (σ m x) (τ m x)
  let Ψ (p : Q.Total) : Q'.Total :=
    (circlePhase (s (Q.proj p)) p ^ k * b (Q.proj p)) • s' (φ (Q.proj p))
  have hphase (p : Q.Total) := (Q.proj_eq_iff (s (Q.proj p)) p).1 (hs _)
  have hsmul (c : Circle) (p : Q.Total) : Q.proj (c • p) = Q.proj p :=
    ((Q.proj_eq_iff p _).2 ⟨c, rfl⟩).symm
  have hΨ (c : Circle) (p : Q.Total) : Ψ (c • p) = c ^ k • Ψ p := by
    have h1 : circlePhase (s (Q.proj p)) (c • p) = c * circlePhase (s (Q.proj p)) p :=
      circlePhase_eq_of_free Q.free (by rw [mul_smul, circlePhase_smul (hphase p)])
    simp only [Ψ, hsmul, h1, mul_pow, mul_smul]
  have hΨπ (p : Q.Total) : Q'.proj (Ψ p) = φ (Q.proj p) :=
    ((Q'.proj_eq_iff _ _).2 ⟨_, rfl⟩).symm.trans (hs' _)
  -- the map near a class
  have hΨτ {m p} (hp : Q.proj p ∈ O m) : Ψ p = (circlePhase (σ m (Q.proj p)) p ^ k *
      (b (Q.proj p) / u m (Q.proj p))) • τ m (Q.proj p) := by
    have h1 := circlePhase_smul ((Q'.proj_eq_iff (s' (φ (Q.proj p))) (τ m (Q.proj p))).1
      ((hs' _).trans (hτπ m _ hp).symm))
    have h2 := circlePhase_div Q.free ((Q.proj_eq_iff (s (Q.proj p)) (σ m (Q.proj p))).1
      ((hs _).trans (hσπ m _ hp).symm)) (hphase p)
    conv_rhs => rw [← h1, ← mul_smul]
    refine congrArg (· • s' (φ (Q.proj p))) ?_
    rw [← h2, div_pow, div_div_eq_mul_div, mul_assoc, div_mul_cancel, div_mul_eq_mul_div,
      ← mul_assoc, mul_div_cancel_right]
  let Ψ' (p : IrrTotal Q) : IrrTotal Q' := ⟨Ψ p.1, by
    rw [hΨπ, ← hψφ ⟨_, p.2⟩]
    exact (ψ _).2⟩
  obtain ⟨h1, h2⟩ := contMDiff_of_isLocalBundleMap hc hc' (by simp) (ψ := ψ) (k := k) (Ψ := Ψ')
    (fun c p => Subtype.ext (hΨ c p.1)) fun m => by
      obtain ⟨σ', τ', h'⟩ := hirr m.1 m.2
      refine ⟨σ', fun x => (b m / u m m) • τ' x, ?_⟩
      filter_upwards [continuous_subtype_val.continuousAt.eventually ((hb m).2 m.2),
        continuous_subtype_val.continuousAt.eventually ((hO m).mem_nhds (hmO m))] with x hx hxO
      obtain ⟨y, hy, h3, h4, h5⟩ := h' x hxO
      obtain rfl : y = x := Subtype.ext hy
      have h6 : Q.proj (σ' y).1 = y.1 := congrArg Subtype.val h5.proj_section
      refine ⟨h5.smul hc' _, Subtype.ext ((hΨτ (h6 ▸ hxO)).trans ?_)⟩
      rw [h6, circlePhase_eq_of_free Q.free (c := 1) (by rw [one_smul, h3]), one_pow, one_mul, ← h4]
      exact congrArg (· • (τ' y).1) hx
  refine ⟨Ψ, Ψ', continuous_iff_continuousAt.2 fun p => ?_, hΨ, hΨπ, fun _ => rfl, h1, h2⟩
  have hp := ((hO (Q.proj p)).preimage hπ).mem_nhds (hmO (Q.proj p))
  have h3 := (ContinuousOn.circlePhase Q.proj_eq_iff Q.free ((hσ (Q.proj p)).comp hπ.continuousOn
    fun q hq => hq) continuousOn_id fun q hq => hσπ _ _ hq).continuousAt hp
  have h4 := (hb (Q.proj p)).1.self_of_nhds.comp (f := Q.proj) hπ.continuousAt
  have h5 := ((hτ (Q.proj p)).comp hπ.continuousOn fun q hq => hq).continuousAt hp
  exact (((h3.pow k).mul h4).smul h5).congr (eventually_of_mem hp fun q hq => (hΨτ hq).symm)

end QuantumRep.SUn.QuantumModuli
