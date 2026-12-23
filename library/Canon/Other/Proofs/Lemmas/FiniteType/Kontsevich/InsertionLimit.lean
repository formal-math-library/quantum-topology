import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.InsertionSplit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Limits of the integral along families with fixed heights

For curves whose heights do not depend on the parameter, whose rates converge chord by chord and
stay within a constant multiple of those of one member, the common value of the integrals is the
integral of the limiting rates, as soon as that member's integrand converges absolutely.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Canon.Kontsevich

open FiniteType

variable {n m : ℕ} {γ : ℕ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
  {γ₀ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {r : (Fin n × ℝ) × (Fin n × ℝ) → ℂ}

/-- The pairings at the levels `t` whose diagram is non-zero modulo the relations. -/
def livePairings (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (t : Fin m → ℝ) :
    Set (Fin m → (Fin n × ℝ) × (Fin n × ℝ)) :=
  {P ∈ pairings γ t | ChordSpace.ofDiagram ℂ (pairingDiagram P) ≠ 0}

/-- The sum of the absolute weights of the pairings with non-zero diagram. -/
def absWeight (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (m : ℕ) (t : Fin m → ℝ) : ℝ :=
  ∑ᶠ P ∈ livePairings γ t, ‖pairingWeight γ P‖

/-- The common term of curves with fixed heights whose rates tend to `r` is the integral of the
integrand with the rates `r`, by dominated convergence. -/
theorem hasTerm_weighted_of_tendsto {x : ChordSpace ℂ (Skeleton.circles n) m}
    (hs : ∀ i, ContDiff ℝ ∞ (γ₀ i)) (hp : ∀ i, Function.Periodic (γ₀ i) 1)
    (hheight : ∀ k i, height ∘ γ k i = height ∘ γ₀ i)
    (hterm : ∀ k, HasTerm (γ k) m x)
    (habs : IntegrableOn (absWeight γ₀ m) (simplex γ₀ m))
    (C : ℝ) (hbound : ∀ k, ∀ t ∈ levels γ₀, ∀ c ∈ chordsAt γ₀ t,
      ‖signedRate (γ k) c‖ ≤ C * ‖signedRate γ₀ c‖)
    (hlim : ∀ᵐ t : ℝ, t ∈ levels γ₀ → ∀ c ∈ chordsAt γ₀ t,
      Tendsto (fun k => signedRate (γ k) c) atTop (𝓝 (r c)))
    (φ : ChordSpace ℂ (Skeleton.circles n) m →ₗ[ℂ] ℂ) :
    IntegrableOn (fun t => φ (weightedIntegrand γ₀ r m t)) (simplex γ₀ m) ∧
      φ x = prefactor m * ∫ t in simplex γ₀ m, φ (weightedIntegrand γ₀ r m t) := by
  classical
  have hha : ∀ k a, heightAt (γ k) a = heightAt γ₀ a := fun k a => congrFun (hheight k a.1) a.2
  have hch : ∀ k t, chordsAt (γ k) t = chordsAt γ₀ t := fun k t => by simp [chordsAt, hha k]
  have hlev : ∀ k, levels (γ k) = levels γ₀ := fun k => by
    simp [levels, hha k, heightSpeed, hheight k]
  have hsx : ∀ k, simplex (γ k) m = simplex γ₀ m := fun k => by simp [simplex, hlev k]
  have hpr : ∀ k t, pairings (γ k) (t : Fin m → ℝ) = pairings γ₀ t := fun k t => by
    simp [pairings, hch k]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ D : ChordDiagram (Skeleton.circles n) m,
      ‖φ (ChordSpace.ofDiagram ℂ D)‖ ≤ B := by
    have := Fintype.ofFinite (ChordDiagram (Skeleton.circles n) m)
    exact ⟨∑ D, ‖φ (ChordSpace.ofDiagram ℂ D)‖,
      fun D => Finset.single_le_sum (f := fun D => ‖φ (ChordSpace.ofDiagram ℂ D)‖)
        (fun D _ => norm_nonneg _) (Finset.mem_univ D)⟩
  set F : ℕ → (Fin m → ℝ) → ℂ := fun k t => φ (integrand (γ k) m t)
  set G : (Fin m → ℝ) → ℂ := fun t => φ (weightedIntegrand γ₀ r m t)
  have hS := measurableSet_simplex hs hp m
  have hexpand : ∀ (f : (Fin n × ℝ) × (Fin n × ℝ) → ℂ) {t : Fin m → ℝ}
      (hf : (pairings γ₀ t).Finite),
      φ (∑ᶠ P ∈ pairings γ₀ t, (∏ j, f (P j)) • ChordSpace.ofDiagram ℂ (pairingDiagram P)) =
        ∑ P ∈ hf.toFinset, (∏ j, f (P j)) * φ (ChordSpace.ofDiagram ℂ (pairingDiagram P)) := by
    intro f t hf
    simp [finsum_mem_eq_finite_toFinset_sum _ hf, map_sum]
  have hFk : ∀ k t (hf : (pairings γ₀ t).Finite), F k t = ∑ P ∈ hf.toFinset,
      (∏ j, signedRate (γ k) (P j)) * φ (ChordSpace.ofDiagram ℂ (pairingDiagram P)) := by
    intro k t hf
    rw [← hexpand _ hf]
    simp only [F, integrand, hpr k]
    rfl
  have hdom : ∀ k, ∀ t ∈ simplex γ₀ m, ‖F k t‖ ≤ |C| ^ m * B * absWeight γ₀ m t := by
    intro k t ht
    have hf := finite_pairings hs ht.2
    have hl : (livePairings γ₀ t).Finite := hf.subset fun _ hP => hP.1
    rw [hFk k t hf, absWeight, finsum_mem_eq_finite_toFinset_sum _ hl, Finset.mul_sum,
      ← Finset.sum_filter_of_ne (p := fun P => P ∈ livePairings γ₀ t) fun P hP hne =>
        ⟨(Finite.mem_toFinset _).1 hP, fun h0 => hne (by simp [h0])⟩]
    refine (norm_sum_le _ _).trans ?_
    rw [show hf.toFinset.filter (fun P => P ∈ livePairings γ₀ t) = hl.toFinset by
      ext Q; simp only [Finset.mem_filter, Finite.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩]
    refine Finset.sum_le_sum fun P hP => ?_
    rw [Finite.mem_toFinset] at hP
    rw [norm_mul, norm_prod, show pairingWeight γ₀ P = ∏ j, signedRate γ₀ (P j) from rfl,
      norm_prod, mul_comm (|C| ^ m) B, mul_assoc, mul_comm]
    refine mul_le_mul (hB _) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      ((norm_nonneg _).trans (hB (pairingDiagram P)))
    calc ∏ j, ‖signedRate (γ k) (P j)‖ ≤ ∏ j, |C| * ‖signedRate γ₀ (P j)‖ :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ =>
            (hbound k _ (ht.2 j) _ (hP.1 j)).trans
              (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
      _ = |C| ^ m * ∏ j, ‖signedRate γ₀ (P j)‖ := by simp [Finset.prod_mul_distrib]
  have hgood : ∀ᵐ t ∂volume.restrict (simplex γ₀ m),
      Tendsto (fun k => F k t) atTop (𝓝 (G t)) := by
    rw [ae_restrict_iff' hS]
    have hall : ∀ᵐ t : Fin m → ℝ, ∀ j, t j ∈ levels γ₀ → ∀ c ∈ chordsAt γ₀ (t j),
        Tendsto (fun k => signedRate (γ k) c) atTop (𝓝 (r c)) :=
      ae_all_iff.2 fun j => by
        rw [volume_pi]
        exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => (volume : Measure ℝ)) j).ae
            hlim
    filter_upwards [hall] with t ht hts
    have hf := finite_pairings hs hts.2
    simp only [G, weightedIntegrand, hexpand r hf, hFk _ t hf]
    refine tendsto_finsetSum _ fun P hP => Tendsto.mul_const _ (tendsto_finsetProd _ fun j _ => ?_)
    exact ht j (hts.2 j) _ ((Finite.mem_toFinset _).1 hP j)
  have hmeas : ∀ k, AEStronglyMeasurable (F k) (volume.restrict (simplex γ₀ m)) := fun k =>
    (hsx k ▸ (hterm k φ).1).aestronglyMeasurable
  have hb : Integrable (fun t => |C| ^ m * B * absWeight γ₀ m t)
      (volume.restrict (simplex γ₀ m)) := habs.const_mul _
  have hle : ∀ k, ∀ᵐ t ∂volume.restrict (simplex γ₀ m),
      ‖F k t‖ ≤ |C| ^ m * B * absWeight γ₀ m t := fun k =>
    (ae_restrict_iff' hS).2 (ae_of_all _ (hdom k))
  refine ⟨hb.mono' (aestronglyMeasurable_of_tendsto_ae atTop hmeas hgood) ?_, ?_⟩
  · filter_upwards [hgood, ae_all_iff.2 hle] with t ht hbt
    exact le_of_tendsto ht.norm (Eventually.of_forall hbt)
  have hlimit := (tendsto_integral_of_dominated_convergence _ hmeas hb hle hgood).const_mul
    (prefactor m)
  have hconst : ∀ k, prefactor m * ∫ t in simplex γ₀ m, F k t = φ x := fun k => by
    rw [(hterm k φ).2, hsx k]
  simp only [hconst] at hlimit
  exact (tendsto_nhds_unique hlimit tendsto_const_nhds).symm

end Canon.Kontsevich
