/-
Monopole complexes that show the numbers of holomorphic discs contain parts of the plus complex.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ClusteredCoefficients
import Canon.Lemmas.MonopoleFloer.Levels.ComplexExists
import Canon.Lemmas.MonopoleFloer.Levels.ExactLevels
import Canon.Lemmas.MonopoleFloer.Lines.ClusteredData
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscCounts

/-!
# Parts of the plus complex in monopole complexes

Let the complexes of the admissible perturbations near a one-form show the numbers of holomorphic
discs of a Heegaard diagram.  Then some of them are close to complexes that contain the part of the
plus complex of the diagram below a given action.

## Main results

* `SeibergWitten.HeegaardPlug.exists_isPlusPart_of_isEmpty`: without generators.
* `SeibergWitten.HeegaardPlug.exists_isPlusPart_of_hasDiscCounts`: the plus complex.
-/

open Filter Finsupp FloerAnalysis HeegaardFloer Manifold MonopoleFloer Set
open MonopoleFloer.LevelComplex FurtherProofs.MonopoleKnot FurtherProofs.MonopoleKnot.SliceDatum
open SeibergWitten (imQCLM)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A complex is close to itself. -/
private theorem isClose_self {N : ℕ} {R : Type*} [CommRing R] (K : LevelComplex N R) (S : Set ℤ)
    (c : ℝ) {η : ℝ} (hη : 0 ≤ η) : IsClose S c η K K := by
  have h1 : IsChainMap K K S c η LinearMap.id :=
    ⟨fun _ _ => id, fun _ _ _ _ => rfl, fun _ _ _ _ _ => ⟨0, zero_mem _, by simp⟩,
      fun _ _ _ _ hx => K.chainsBelow_mono _ (by linarith) hx⟩
  have h2 : IsHomotopy K S c (2 * η) (LinearMap.id ∘ₗ LinearMap.id) 0 :=
    ⟨fun _ _ _ _ => zero_mem _, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ _ => zero_mem _⟩
  exact ⟨_, _, _, _, h1, h1, h2, h2⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}
  {s : Manifold.VectorFieldClass (𝓡 3) Y} {A : E.spinGenerators s → ℝ} {a κ η C : ℝ}
  {D : SliceDatum} {lab : GradedLabel (fun l : E.spinGenerators s × ℕ => A l.1 + l.2) →
    Set (MonopoleFloer.Field D.Slice)} {v : D.Slice → Fin 3 → ℝ} {R : Type*} [CommRing R]
  {or : E.Orientations} {N : ℕ} {d : E.spinGenerators s × ℕ → ZMod N} {M : ℤ} {S : Set ℤ}
  (hv : D.perturbation = fun _ => (v, 0)) (hM : D.HasHighReducibles M) (hN : D.HasDegreePeriod N)
include hv hM hN

/-- **Without generators** the plus complex is zero, and all levels are large. -/
theorem exists_isPlusPart_of_isEmpty [IsEmpty (E.spinGenerators s)] (hκ : 0 < κ) {b : ℝ}
    (hlab : D.IsClusterLabelling lab (fun _ => v) κ (fun _ => b) (a + 1) η C)
    (hS : ∀ k ∈ S, |κ * (2 * Real.pi ^ 2 * k)| ≤ 1 / 2) {η' : ℝ} (hη' : 0 ≤ η') {δ : ℝ}
    (hδ : 0 < δ) : ∃ K ∈ D.complexes κ b M N ℤ δ, ∃ K' : LevelComplex N R,
      (∀ q, IsClose S q η' (K.map (Int.castRingHom R)) K') ∧
        ∃ (σ : ZMod N → Rˣ) (hσ : Function.Periodic σ 2) (w : _) (ε : _), ∀ ζ > 0,
          IsPlusPart A (fun x y n => (discCount or s x y n : R)) d S a ζ (K'.twist hσ) w ε := by
  obtain ⟨δ₁, hδ₁, h1⟩ := hlab.exists_forall_lt hv hκ (η' := 1 / 2) (by norm_num)
  obtain ⟨K, q, hq, hqδ, hadm, hreg, e, p, τ, i, hK⟩ :=
    complexes_nonempty hM hv hN κ b ℤ (lt_min hδ hδ₁)
  refine ⟨K, ⟨q, hq, hqδ.mono (min_le_left _ _), hadm, hreg, e, p, τ, i, hK⟩, K.map _,
    fun q => isClose_self _ _ _ hη', 1, fun _ => rfl, fun l => isEmptyElim l.1, 1, fun ζ hζ =>
      { injOn := fun l => isEmptyElim l.1
        degree_eq := fun {l} => isEmptyElim l.1
        abs_level_sub_le := fun {l} => isEmptyElim l.1
        exists_eq := fun {k} hk x _ hl => ?_
        differential_apply := fun {l} => isEmptyElim l.1
        differential_eq_zero := fun {l} => isEmptyElim l.1
        action_zero := fun {x} => isEmptyElim x
        action_succ := fun {x} => isEmptyElim x }⟩
  obtain ⟨y, hy⟩ := (i x).exists_isRepresentedBy
  obtain ⟨j, hj⟩ := exists_hasFlow (zeroPart_mem_symmOps hy.isMonopole.smooth)
  have h2 := h1 q hq (hqδ.mono (min_le_right _ _)) y hy.isMonopole.toIsStationary j hj
  have h3 : K.level x k = κ * ((D.perturb hq).value y j - 2 * Real.pi ^ 2 * k) + b :=
    (hK.level_eq hy hj k).trans (by rw [value_sub]; rfl)
  have h4 : K.level x k ≤ a - ζ := hl
  linarith [(abs_le.1 (hS k hk)).2]

variable {w : ℝ → D.Slice → Fin 3 → ℝ} {b : ℝ → ℝ}

/-- **Monopole complexes contain parts of the plus complex**, if the data near the one-form `v` show
the numbers of holomorphic discs. -/
theorem exists_isPlusPart_of_hasDiscCounts [IsDomain R] [Fact (∀ u : Rˣ, u * u = 1)]
    [Finite (E.spinGenerators s)] [Nonempty (E.spinGenerators s)]
    (hlab : D.IsClusterLabelling lab w κ b (a + 1 + 4 * η) η C) (hw : w 0 = v) (hη : 0 < η)
    (hgap : ∀ x (k : ℕ), A x + k ≤ a + 1 ∨ a + 1 + 4 * η < A x + k) (ha : ∀ x, A x ≤ a)
    (hd : ∀ x k, d (x, k + 1) = d (x, k) + 2)
    (hdeg : ∀ l, ∀ z ∈ lab l, IsSmoothField z → (l.degree : ZMod N) = d l.label)
    (hS : ∀ k ∈ S, |κ * (2 * Real.pi ^ 2 * k)| ≤ η)
    (h : ∀ q, D.TendsToForm q v →
      (∀ i, IsAdmissiblePerturbation D.isLocalFrameOn D.field (q i)) → ∀ᶠ i in atTop,
        (∀ (hq : IsTame D.isLocalFrameOn D.field (q i)) {x l},
          IsStationary D.isLocalFrameOn D.field (q i) x → x ∈ lab l →
            A l.label.1 + l.label.2 ≤ a + 1 → x ∈ ((D.perturb hq).upTo M).allowed) ∧
        ∀ X₀ : D.LabelledDatum lab (a + 1), X₀.perturbation = q i →
          let act (l : E.spinGenerators s × ℕ) : ℝ := A l.1 + l.2
          IsClusterMap act (a + 1) X₀.label X₀.degree X₀.label X₀.degree (-1)
            X₀.counted.differential ∧
          IsFilteredMap act (a + 1) X₀.label X₀.label X₀.action ∧
          ∃ (X : E.spinGenerators s → D.LabelledDatum lab (a + 1)) (K P : _) (y : _)
            (σ : ZMod N → Rˣ) (ε : E.spinGenerators s × ℕ → Rˣ), Function.Periodic σ 2 ∧ (∀ x,
              IsClusterMap act (a + 1) (X x).label (X x).degree (X x).label (X x).degree (-1)
                (X x).counted.differential ∧ (X x).IsEquiv X₀ (K x) ∧ X₀.IsEquiv (X x) (P x) ∧
              (X x).AreSingle x (y x)) ∧
            HasDiscCounts or X₀ X K P y (fun l => σ (d l)) ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K ∈ D.complexes κ (b 0) M N ℤ δ, ∃ K' : LevelComplex N R,
      (∀ q, IsClose S q (6 * η) (K.map (Int.castRingHom R)) K') ∧
        ∃ (σ : ZMod N → Rˣ) (hσ : Function.Periodic σ 2) (w : _) (ε : _), ∀ ζ > 0,
          IsPlusPart A (fun x y n => (discCount or s x y n : R)) d S a ζ (K'.twist hσ) w ε := by
  obtain ⟨x₀⟩ := ‹Nonempty (E.spinGenerators s)›
  obtain ⟨q, hq, hadm, hlim⟩ := exists_tendsToForm (D := D) (w := v) (hv ▸ D.isTame)
  have hδ' : 0 < min δ (3 + ‖imQCLM‖)⁻¹ := by positivity
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (a + 1 - A x₀)
  obtain ⟨i, hi1, ⟨l, deg, hcl, hlev⟩, hallow, hi⟩ := ((hlim.eventually_isSmallChange hv hδ').and
    ((hlab.eventually_hasClusters hv hη ⟨le_rfl, zero_le_one⟩ hq (hw.symm ▸ hlim) le_rfl
      (fun l => hgap l.1 l.2) ⟨(x₀, k₀), by linarith⟩ M).and (h q hlim hadm))).exists
  have hreg := hM.isRegular_upTo hv (hq i) (hi1.mono (min_le_right _ _)) (hadm i)
  obtain ⟨e⟩ : Nonempty ((D.perturb (hq i)).upTo M).OrientationData :=
    nonempty_orientationData D.contMDiff_field D.field_ne_zero (hq i) (hadm i).1
  obtain ⟨p⟩ : Nonempty D.Slice := inferInstance
  obtain ⟨τ, hτ⟩ := exists_isGenericSection D.contMDiff_field D.field_ne_zero (hq i) (hadm i) p
  let X₀ : D.LabelledDatum lab (a + 1) :=
    { perturbation := q i
      isTame := hq i
      allowed := ((D.perturb (hq i)).upTo M).allowed
      gaugeField_mem := ((D.perturb (hq i)).upTo M).gaugeField_mem
      isAdmissible := hadm i
      isRegular := hreg
      orientation := e
      point := p
      cut := ⟨τ, hτ⟩
      label := l
      degree := deg
      hasClusters := hcl
      mem_allowed := hallow (hq i) }
  obtain ⟨hδ₀, hU₀, X, K, P, y, σ, ε, hσ, hX, hc⟩ := hi X₀ rfl
  have hN' : ((D.perturb (hq i)).upTo M).HasDegreePeriod N := hN.perturb (hq i)
  obtain ⟨K₁, j, hK₁⟩ := hreg.exists_isComplex hN' e (p := p) ⟨τ, hτ⟩ κ (b 0) ℤ
  have := hreg.finite_criticalClass
  have hK := hcl.isClustered hdeg hlev hS le_rfl hK₁ hδ₀
  have hdiff : (K₁.rename j).differential = X₀.counted.differential := hK₁.differential_eq
  have hact : (K₁.rename j).action = X₀.action := hK₁.action_eq
  choose K' hK' using fun x => (hX x).2.1.exists_inverse
  choose P' hP' using fun x => (hX x).2.2.1.exists_inverse
  obtain ⟨K₂, h3, w, h4⟩ := hK.exists_isPlusPart_map (Int.castRingHom R)
    (c := fun x y n => (discCount or s x y n : R)) (by positivity) hd (hact ▸ hU₀)
    (U := fun x => (X x).action) (fun x => (hX x).1) (hdiff ▸ hK') (hdiff ▸ hP')
    (fun x k hk => (hX x).2.2.2 k hk) hσ
    (fun l m hl hm => by
      rw [hdiff]
      exact hc.differential_apply l m hl hm)
    (fun x => ⟨hc.isShiftMap x, fun n hn => hc.action_apply x n (by linarith), by
      rw [hdiff, hact]
      exact (hX x).2.1.exists_homotopy⟩) ⟨x₀, ha x₀⟩
  obtain ⟨f, hf, h5⟩ := h4.exists_level (by positivity)
  refine ⟨K₁.rename j, ⟨q i, hq i, hi1.mono (min_le_left _ _), hadm i, hreg, e, p, ⟨τ, hτ⟩,
    .refl _, hK₁.rename⟩, { K₂ with level := f }, fun q => ?_, σ, hσ, w, ε, h5⟩
  have h6 := (h3 q).of_abs_level_sub_le (by positivity) hf
  rwa [show 3 * η + 3 * η = 6 * η by ring] at h6

end SeibergWitten.HeegaardPlug
