/-
The signs of monopole trajectories near those of a given datum.
-/
import Canon.Lemmas.MonopoleFloer.Stable.TranslatedPaths
import Canon.Lemmas.SeibergWitten.VortexSurface.HalfLineSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbySigns

/-!
# Signs of trajectories of nearby data

Let the flow lines of a datum with a constant perturbation have signed systems. Regular data nearby
have flow lines near the given ones. Their official signs are those of the systems, up to a sign for
each monopole.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isSignOf_iff_of_isSignedSystem`
-/

open Filter Manifold MonopoleFloer Set Topology
open SeibergWitten SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum}

private theorem eventually_norm_sub_le {l : Filter ℝ} {z : ℝ → MonopoleFloer.Field D.Slice}
    {x : MonopoleFloer.Field D.Slice} (h : TendsToField D.frame l z x) {φ : D.Slice → ℍ[ℝ]}
    (hφ : ∀ p, ‖φ p‖ = ‖x.2 p‖) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in l, ∀ p, |‖(z t).2 p‖ - ‖φ p‖| ≤ ε :=
  (h.2 [] ε hε).mono fun t ht p => by
    rw [hφ]
    exact (abs_norm_sub_norm_le _ _).trans (ht p).le

private theorem exists_coe_eq {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) :
    ∃ g' : D.turns, (fun y => (g'.1 y : ℂ)) = g :=
  ⟨⟨fun y => ⟨g y, mem_sphere_zero_iff_norm.2 (hg.2 y)⟩, hg.1⟩, rfl⟩

/-- **The signs of the lines of regular data** near lines with signed systems. -/
theorem exists_isSignOf_iff_of_isSignedSystem {w : MonopoleFloer.Field D.Slice}
    (hw : D.perturbation = fun _ => w) (hDa : ∀ x, x ∈ D.allowed) {𝒢 ι : Type*} [Finite ι]
    {lower upper : ι → 𝒢} {x : 𝒢 → MonopoleFloer.Field D.Slice}
    (hx₀ : ∀ i, IsSmoothField (x (lower i))) (hx₁ : ∀ i, IsSmoothField (x (upper i)))
    {z : ι → ℝ → MonopoleFloer.Field D.Slice} (hz : ∀ i, ∃ g ∈ gaugeGroup D.Slice,
      IsFlowLine D.isLocalFrameOn D.field D.perturbation (x (lower i))
        (gaugeField D.isLocalFrameOn D.field g (x (upper i))) (z i))
    {v : D.Slice → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {r δ a : ℝ} (ha : 0 < a) {F F' : 𝒢 → FunctionBorder D.Slice}
    (hF : ∀ m, Even (F m).m) {ζ : 𝒢 → ℤˣ} {ς : ι → ℤ}
    (hS : ∀ i, ∃ g ∈ gaugeGroup D.Slice, ∃ t₀ s₀ K χ c 𝒮,
      IsSignedSystem D.isLocalFrameOn D.field v r δ a s₀ K
        (fun t => gaugeField D.isLocalFrameOn D.field g (z i (t + t₀))) χ c (F (lower i))
          (F' (lower i)) (F (upper i)) (ς i * ζ (upper i) * ζ (lower i)) 𝒮) :
    ∃ η > 0, ∀ {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
      (hq : IsTame D.isLocalFrameOn D.field q) (d : (D.perturb hq).OrientationData) {A : ℝ}
      {x' : 𝒢 → MonopoleFloer.Field D.Slice} {z' : ι → ℝ → MonopoleFloer.Field D.Slice}
      {w' : 𝒢 → (D.perturb hq).BlownUpClass},
      IsAdmissiblePerturbation D.isLocalFrameOn D.field q →
      (D.perturb hq).IsRigidSystem A x' lower upper z' →
      (∀ m, (w' m).IsRepresentedBy _ _ _ (blowUp D.frame (x' m))) →
      (∀ i, IsNearPath D.isLocalFrameOn D.field η (z i) (z' i) ∧
        ∀ t h, IsSmoothField h → fieldNorm D.frame 0
          (fieldDerivative (q - fun _ => w) ![h] (z' i t)) ≤ η * fieldNorm D.frame 0 h) →
      ∃ ε : 𝒢 → ℤˣ, ∀ i s,
        d.IsSignOf (fun γ β => IsRigidBorder D.isLocalFrameOn D.field q γ β ∧ β.m = 0)
          (w' (lower i)) (w' (upper i)) (unparametrisedOrbit D.isLocalFrameOn D.field fun t =>
            blowUp D.frame (z' i t)) s ↔ s = ε (upper i) * ε (lower i) * ς i := by
  choose g hg hz using hz
  choose h hh t₀ s₀ K χ c 𝒮 hS using hS
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  have hx' i := isSmoothField_gaugeField hn (hg i) (hx₁ i)
  have hz1 i := (isFlowLine_shift (hz i) (t₀ i)).gaugeField D.contMDiff_field D.field_ne_zero
    D.isTame (hx₀ i) (hx' i) (hh i)
  choose η hη hη' using fun i => exists_hasSignedOperators hw (hz1 i)
    (isSmoothField_gaugeField hn (hh i) (hx₀ i)) (isSmoothField_gaugeField hn (hh i) (hx' i)) ha.ne'
    (hS i)
  obtain ⟨η₀, hle, hη₀⟩ := ((eventually_all.2 fun i => Ioc_mem_nhdsGT (hη i)).and
    self_mem_nhdsWithin).exists
  refine ⟨η₀, hη₀, fun {q} hq d {A x' z' w'} hqa hR hw' hnear => ?_⟩
  have hD : (D.perturb hq).HasRegularLines := hasRegularLines (D := D.perturb hq) hqa
  obtain ⟨G, hG, ε, hGv, hε⟩ := exists_isSignOf_iff (D := D.perturb hq) hD d hv hv1 r δ ha
  let X m : (D.perturb hq).Monopole := ⟨x' m, hR.isMonopole m, hDa (x' m)⟩
  have hX m : w' m = (X m).toClass := (hw' m).elim fun _ h => h.symm
  refine ⟨fun m => ζ m * ε (X m) (x m).2 (F m), fun i s => ?_⟩
  obtain ⟨k, hk, hzl, hfl⟩ := hR.isFlowLine i
  obtain ⟨k, rfl⟩ := exists_coe_eq (D := D.perturb hq) hk
  have hzl' := isFlowLine_shift (D := D.perturb hq) hzl (t₀ i)
  obtain ⟨g', hg', h1⟩ := hη' i hq hD (x' := X (lower i)) (y' := k • X (upper i)) hzl' hfl
    (((hnear i).1.mono (hle i).2).gaugeField_shift D.field_ne_zero (hh i) (t₀ i))
    (fun t h hh => ((hnear i).2 _ h hh).trans
      (mul_le_mul_of_nonneg_right (hle i).2 (Real.sqrt_nonneg _))) hG hGv
  obtain ⟨g', rfl⟩ := exists_coe_eq (D := D.perturb hq) hg'
  have hnorm {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) (x : MonopoleFloer.Field D.Slice) (p) :
      ‖x.2 p‖ = ‖(gaugeField D.isLocalFrameOn D.field g x).2 p‖ :=
    (norm_spinorSMul (direction_sq_add_sq_add_sq D.isLocalFrameOn D.field (D.field_ne_zero p))
      (hg.2 p) _).symm
  have h2 := hε (x := X (lower i)) (y := X (upper i)) (k := k) (g := g') (hS i).nonneg (hF _) (hF _)
    (hS i).isBounded_of_mem (hz1 i).smooth.2
    (eventually_norm_sub_le (hz1 i).tendsto_atBot (φ := (x (lower i)).2) (hnorm (hh i) _))
    (eventually_norm_sub_le (hz1 i).tendsto_atTop (φ := (x (upper i)).2)
      fun p => (hnorm (hg i) _ p).trans (hnorm (hh i) _ p)) hzl' hfl h1 s
  rw [hX, hX, ← unparametrisedOrbit_shift D.field_ne_zero _ (t₀ i)]
  refine h2.trans ?_
  push_cast
  constructor <;> rintro rfl <;> ring

end FurtherProofs.MonopoleKnot.SliceDatum
