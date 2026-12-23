/-
The bracket of the series of two motions of a family.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Duality
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Vacua

/-!
# The bracket of two motions

When series `a` and `b` carry families of functions, differentiated along two directions, to
families of functions, so does `a b' - b a' + ∂ b - ∂ a` at each parameter: apply the two in both
orders and use that the mixed derivatives agree.

## Main results

* `FarTopology.ConformalBlocks.IsMotionSeries.bracket_mem`: the bracket keeps the functions.
-/

open Set Filter HahnSeries
open scoped Topology

noncomputable section

namespace FarTopology.ConformalBlocks

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : WithTop ℕ∞} {J : Set P}

/-- The coefficients of a product differentiate by the rule of Leibniz. -/
theorem hasLineDerivAt_coeff_mul {c d : P → LaurentSeries ℂ} {c' d' : LaurentSeries ℂ} {t e : P}
    {a b : ℤ} (ha : ∀ s, ∀ k < a, (c s).coeff k = 0) (hb : ∀ s, ∀ k < b, (d s).coeff k = 0)
    (hc : ∀ k, HasLineDerivAt ℝ (fun s => (c s).coeff k) (c'.coeff k) t e)
    (hd : ∀ k, HasLineDerivAt ℝ (fun s => (d s).coeff k) (d'.coeff k) t e) (k : ℤ) :
    HasLineDerivAt ℝ (fun s => (c s * d s).coeff k) ((c' * d t + c t * d').coeff k) t e := by
  have ha' : ∀ j < a, c'.coeff j = 0 := fun j hj => (hc j).unique (by
    simpa [HasLineDerivAt, ha _ j hj] using hasDerivAt_const (0 : ℝ) (0 : ℂ))
  have hb' : ∀ j < b, d'.coeff j = 0 := fun j hj => (hd j).unique (by
    simpa [HasLineDerivAt, hb _ j hj] using hasDerivAt_const (0 : ℝ) (0 : ℂ))
  simp only [HahnSeries.coeff_add, IsSeriesFamily.coeff_mul_eq_sum (ha _) (hb _),
    IsSeriesFamily.coeff_mul_eq_sum ha' (hb t), IsSeriesFamily.coeff_mul_eq_sum (ha t) hb',
    ← Finset.sum_add_distrib, HasLineDerivAt]
  refine HasDerivAt.fun_sum fun j _ => ?_
  simpa only [zero_smul, add_zero] using! (hc j).fun_mul (hd (k - j))

/-- The coefficients of the Euler derivative differentiate with those of the series. -/
theorem hasLineDerivAt_coeff_euler {c : P → LaurentSeries ℂ} {c' : LaurentSeries ℂ} {t e : P}
    (hc : ∀ k, HasLineDerivAt ℝ (fun s => (c s).coeff k) (c'.coeff k) t e) (k : ℤ) :
    HasLineDerivAt ℝ (fun s => (single (-1 : ℤ) (1 : ℂ) *
        LaurentSeries.eulerDerivation ℂ (c s)).coeff k)
      ((single (-1 : ℤ) (1 : ℂ) * LaurentSeries.eulerDerivation ℂ c').coeff k) t e := by
  refine hasLineDerivAt_coeff_single_mul (fun j => ?_) k
  simp only [LaurentSeries.coeff_eulerDerivation, HasLineDerivAt]
  exact (hc j).const_mul _

/-- Mixed line derivatives agree. -/
theorem lineDeriv_comm_of_contDiffOn {f g g' : P → ℂ} (hJ : IsOpen J) (hn : n + 1 ≤ n)
    (hf : ContDiffOn ℝ n f J) {e e' : P} (hg : ∀ s ∈ J, HasLineDerivAt ℝ f (g s) s e)
    (hg' : ∀ s ∈ J, HasLineDerivAt ℝ f (g' s) s e') {t : P} (ht : t ∈ J) {v v' : ℂ}
    (hv : HasLineDerivAt ℝ g v t e') (hv' : HasLineDerivAt ℝ g' v' t e) : v = v' := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have h2 : (2 : WithTop ℕ∞) ≤ n := by
    induction n with
    | top => exact le_top
    | coe n =>
      induction n with
      | top => exact WithTop.coe_le_coe.2 le_top
      | coe n =>
        rw [← Nat.cast_one, ← WithTop.coe_natCast, ← WithTop.coe_add, WithTop.coe_le_coe] at hn
        norm_cast at hn
        omega
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) t :=
    ((hf.fderiv_of_isOpen hJ hn).differentiableOn hn0).differentiableAt (hJ.mem_nhds ht)
  have key : ∀ (e e' : P) (g : P → ℂ) (v : ℂ), (∀ s ∈ J, HasLineDerivAt ℝ f (g s) s e) →
      HasLineDerivAt ℝ g v t e' → v = fderiv ℝ (fderiv ℝ f) t e' e := by
    intro e e' g v hg hv
    have h1 : HasFDerivAt (fun s => fderiv ℝ f s e) ((fderiv ℝ (fderiv ℝ f) t).flip e) t := by
      simpa using hdf.hasFDerivAt.clm_apply (hasFDerivAt_const e t)
    have hev : g =ᶠ[𝓝 t] fun s => fderiv ℝ f s e := eventually_of_mem (hJ.mem_nhds ht) fun s hs =>
      (hg s hs).unique (((hf.differentiableOn hn0).differentiableAt
        (hJ.mem_nhds hs)).hasFDerivAt.hasLineDerivAt e)
    exact (hv.congr_of_eventuallyEq hev.symm).unique (h1.hasLineDerivAt e')
  rw [key e e' g v hg hv, key e' e g' v' hg' hv']
  exact ((hf.contDiffAt (hJ.mem_nhds ht)).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact h2)) e' e

variable {ι : Type*} [DecidableEq ι] {X : P → Submodule ℂ (ι → LaurentSeries ℂ)}

/-- **The bracket of two motions keeps the functions.** -/
theorem IsMotionSeries.bracket_mem (hJ : IsOpen J) (hn : n + 1 ≤ n)
    (hX : HasFunctionFamilies n J X) {e e' : P} {a b : P → ι → LaurentSeries ℂ}
    (ha : IsMotionSeries n J e X a) (hb : IsMotionSeries n J e' X b) {t : P} (ht : t ∈ J)
    {da db : ι → LaurentSeries ℂ}
    (hda : ∀ i k, HasLineDerivAt ℝ (fun s => (a s i).coeff k) ((da i).coeff k) t e')
    (hdb : ∀ i k, HasLineDerivAt ℝ (fun s => (b s i).coeff k) ((db i).coeff k) t e)
    {f : ι → LaurentSeries ℂ} (hf : f ∈ X t) :
    (fun i => (a t * Connection.differential (b t) - b t * Connection.differential (a t) +
        db - da) i * (single (-1) 1 * LaurentSeries.eulerDerivation ℂ (f i))) ∈ X t := by
  obtain ⟨φ, hφ, rfl⟩ := hX.exists_eq t ht f hf
  set D : LaurentSeries ℂ → LaurentSeries ℂ :=
    fun x => single (-1) 1 * LaurentSeries.eulerDerivation ℂ x
  have hsf : ∀ {c : P → LaurentSeries ℂ}, IsSeriesFamily n J c →
      IsSeriesFamily n J fun s => D (c s) := fun hc => hc.euler.single_mul
  choose φe hφe hde using fun i => (hφ.1 i).exists_lineDeriv hJ hn e
  choose φe' hφe' hde' using fun i => (hφ.1 i).exists_lineDeriv hJ hn e'
  choose φee' hφee' hdee' using fun i => (hφe i).exists_lineDeriv hJ hn e'
  choose φe'e hφe'e hde'e using fun i => (hφe' i).exists_lineDeriv hJ hn e
  have hmix : ∀ i, φee' i t = φe'e i t := fun i => HahnSeries.ext (funext fun k =>
    lineDeriv_comm_of_contDiffOn hJ hn ((hφ.1 i).1 k) (fun s hs => hde i k s hs)
      (fun s hs => hde' i k s hs) ht (hdee' i k t ht) (hde'e i k t ht))
  choose a' ha' hda' using fun i => (ha.isSeriesFamily i).exists_lineDeriv hJ hn e'
  choose b' hb' hdb' using fun i => (hb.isSeriesFamily i).exists_lineDeriv hJ hn e
  have ha't : ∀ i, a' i t = da i := fun i => HahnSeries.ext (funext fun k =>
    (hda' i k t ht).unique (hda i k))
  have hb't : ∀ i, b' i t = db i := fun i => HahnSeries.ext (funext fun k =>
    (hdb' i k t ht).unique (hdb i k))
  have hψa : (fun s i => φe i s + a s i * D (φ s i)) ∈ functionFamilies n J X :=
    ⟨fun i => (hφe i).add ((ha.isSeriesFamily i).mul (hsf (hφ.1 i))), fun s hs =>
      ha.derivative_mem φ hφ (fun s i => φe i s) (fun i k s hs => hde i k s hs) s hs⟩
  have hψb : (fun s i => φe' i s + b s i * D (φ s i)) ∈ functionFamilies n J X :=
    ⟨fun i => (hφe' i).add ((hb.isSeriesFamily i).mul (hsf (hφ.1 i))), fun s hs =>
      hb.derivative_mem φ hφ (fun s i => φe' i s) (fun i k s hs => hde' i k s hs) s hs⟩
  have hder : ∀ (d : P) (c c' : ι → P → LaurentSeries ℂ) (g g' φ' : ι → P → LaurentSeries ℂ),
      (∀ i, IsSeriesFamily n J (c i)) →
      (∀ i k, ∀ s ∈ J, HasLineDerivAt ℝ (fun s => (c i s).coeff k) ((c' i s).coeff k) s d) →
      (∀ i k, ∀ s ∈ J, HasLineDerivAt ℝ (fun s => (g i s).coeff k) ((g' i s).coeff k) s d) →
      (∀ i k, ∀ s ∈ J, HasLineDerivAt ℝ (fun s => (φ s i).coeff k) ((φ' i s).coeff k) s d) →
      ∀ i k, ∀ s ∈ J, HasLineDerivAt ℝ (fun s => (g i s + c i s * D (φ s i)).coeff k)
        ((g' i s + (c' i s * D (φ s i) + c i s * D (φ' i s))).coeff k) s d := by
    intro d c c' g g' φ' hcf hc hg hp i k s hs
    obtain ⟨α, hα⟩ := (hcf i).2
    obtain ⟨β, hβ⟩ := (hsf (hφ.1 i)).2
    simp only [HahnSeries.coeff_add (x := g i _), HahnSeries.coeff_add (x := g' i _)]
    exact HasDerivAt.fun_add (hg i k s hs) (hasLineDerivAt_coeff_mul hα hβ (fun j => hc i j s hs)
      (fun j => hasLineDerivAt_coeff_euler (fun j => hp i j s hs) j) k)
  have h1 := hb.derivative_mem _ hψa
    (fun s i => φee' i s + (a' i s * D (φ s i) + a s i * D (φe' i s)))
    (hder e' (fun i s => a s i) a' φe φee' φe' (fun i => ha.isSeriesFamily i) hda' hdee' hde') t ht
  have h2 := ha.derivative_mem _ hψb
    (fun s i => φe'e i s + (b' i s * D (φ s i) + b s i * D (φe i s)))
    (hder e (fun i s => b s i) b' φe' φe'e φe (fun i => hb.isSeriesFamily i) hdb' hde'e hde) t ht
  refine (congrArg (· ∈ X t) (funext fun i => ?_)).mp (sub_mem h2 h1)
  have hD : ∀ x y, D (x * y) = D x * y + x * D y := fun x y => by
    simp only [D, Derivation.leibniz, smul_eq_mul]
    ring
  have hadd : ∀ x y, D (x + y) = D x + D y := fun x y => by simp only [D, map_add, mul_add]
  show φe'e i t + (b' i t * D (φ t i) + b t i * D (φe i t)) +
      a t i * D (φe' i t + b t i * D (φ t i)) -
      (φee' i t + (a' i t * D (φ t i) + a t i * D (φe' i t)) +
        b t i * D (φe i t + a t i * D (φ t i))) =
    (a t i * D (b t i) - b t i * D (a t i) + db i - da i) * D (φ t i)
  rw [hadd, hadd, hD (a t i) (D (φ t i)), hD (b t i) (D (φ t i)), hmix i, ha't, hb't]
  ring

end FarTopology.ConformalBlocks

end
