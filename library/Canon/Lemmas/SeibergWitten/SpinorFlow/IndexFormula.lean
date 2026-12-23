/-
The spectral flow between vortices is the index of the surfaces between them.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.Crossings
import Canon.Lemmas.SeibergWitten.SpinorFlow.RegularSection
import Canon.Lemmas.SeibergWitten.SpinorFlow.SectionDegree
import Canon.Lemmas.SeibergWitten.SpinorFlow.SectionZeros
import Canon.Lemmas.SeibergWitten.SpinorFlow.SpinorFlow
import Canon.Lemmas.SeibergWitten.SpinorFlow.TubeIndex
import Canon.Lemmas.SeibergWitten.SpinorFlow.VortexEnd
import Canon.Lemmas.SeibergWitten.VortexLine.LinearFlow

/-!
# The index formula for monopoles

Monopoles over the product of a line and a three-manifold, for a large multiple of a Reeb field,
have zeros near holomorphic curves.  The spectral flow between their limits, vortices along closed
orbits, is the index of these curves.

## Main result

* `SeibergWitten.SpinorFlow.eventually_flow_eq_indexValue`
-/

open Complex EmbeddedContact Filter Manifold Manifold3 Set Topology
open InstantonFloer.Closed (OrientedFrame)
open MonopoleFloer (conjugateField)
open FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface (IsReebFrame orbitSpinor)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The sum over the covers of distinct orbits. -/
theorem _root_.EmbeddedContact.coverSum_sum_single {ι A : Type*} [Fintype ι] {f : ι → A}
    (hf : Function.Injective f) (n : A → ℕ → ℤ) (r : ι → ℕ) :
    coverSum n (∑ i, Finsupp.single (f i) (r i)) = ∑ i, ∑ k ∈ Finset.Icc 1 (r i), n (f i) k := by
  classical
  have h1 (i : ι) : (∑ j, Finsupp.single (f j) (r j)) (f i) = r i := by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i (fun j _ hj =>
      Finsupp.single_eq_of_ne fun h => hj (hf h).symm) (by simp), Finsupp.single_eq_same]
  have h2 : (∑ j, Finsupp.single (f j) (r j)).support ⊆ Finset.univ.image f := fun C hC => by
    by_contra h
    refine Finsupp.mem_support_iff.1 hC ?_
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne fun h' => h ?_
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, h'.symm⟩
  rw [coverSum, Finset.sum_subset h2 fun C _ hC => by rw [Finsupp.notMem_support_iff.1 hC]; simp,
    Finset.sum_image hf.injOn]
  simp only [h1]

section Tube

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {X : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {h : Y → ℍ[ℝ]}

variable {ι : Type*} {T : ι → LinearTube e} {κ : ℝ} {m : ι → ℕ} {g : ι → ℂ → ℝ}
  {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {x : MonopoleFloer.Field Y} {a : Y → ℍ[ℝ]}

/-- A section near the vacuum of a vortex set has no phase along the orbits. -/
theorem norm_sub_orbitSpinor_lt
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hm : IsVortexSet he X v T κ m g η x) (h1 : ∀ y, Quaternion.normSq (h y) = 1)
    (ha : ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 4)) → ‖a y * h y - x.2 y‖ < 1) (i : ι)
    (t : ℝ) : ‖a (T i (t, ((T i).radius / 3 : ℝ))) -
      orbitSpinor 1 * star (h (T i (t, ((T i).radius / 3 : ℝ))))‖ < 1 := by
  have hr := (T i).radius_pos
  set p : ℝ × ℂ := (t, ((T i).radius / 3 : ℝ)) with hp
  have hp1 : ‖p.2‖ = (T i).radius / 3 := by
    rw [hp, norm_real, Real.norm_of_nonneg (by positivity)]
  have hp2 : ‖p.2‖ < (T i).radius := by rw [hp1]; linarith
  have h2 := ha (T i p) fun i' hy => by
    rcases eq_or_ne i' i with rfl | hne
    · rw [(T i').apply_mem_image hp2 (by linarith), hp1] at hy
      linarith
    · obtain ⟨q, hq, hqy⟩ := hy
      refine disjoint_left.1 (hd hne) ⟨q, ?_, hqy⟩ ⟨p, hp2, rfl⟩
      have := (T i').radius_pos
      exact lt_trans (show ‖q.2‖ < _ from hq) (by linarith)
  have hp0 : p.2 ≠ 0 := norm_pos_iff.1 (by rw [hp1]; positivity)
  have h3 : p.2 / ‖p.2‖ = 1 := by
    rw [hp1, hp]
    exact div_self (ofReal_ne_zero.2 (by positivity))
  rw [hm.eq_orbitSpinor i p hp0 hp2, h3, one_pow] at h2
  have hs : h (T i p) * star (h (T i p)) = 1 := by
    rw [Quaternion.self_mul_star, h1, Quaternion.coe_one]
  have h4 : a (T i p) - orbitSpinor 1 * star (h (T i p)) =
      (a (T i p) * h (T i p) - orbitSpinor 1) * star (h (T i p)) := by
    rw [sub_mul, mul_assoc, hs, mul_one]
  have h5 : ‖star (h (T i p))‖ = 1 := by
    rw [norm_star, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, sq,
      ← Quaternion.normSq_eq_norm_mul_self, h1]
  rwa [h4, norm_mul, h5, mul_one]

end Tube

/-- **The index formula for monopoles.** Sections which follow a family of surfaces lead from
vortices along the orbits with the multiplicities `m` to those with the multiplicities `p`. In the
limit the spectral flow between these pairs is the index of the family. -/
theorem eventually_flow_eq_indexValue (D : SliceDatum) {o : Manifold.Orientation (𝓡 3) D.Slice}
    {c₀ : MonopoleFloer.Field D.Slice} (hq : D.perturbation = fun _ => c₀)
    {α : (y : D.Slice) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v : D.Slice → Fin 3 → ℝ}
    (hα : IsReebFrame o D.isLocalFrameOn α v)
    {J : (y : D.Slice) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
    (hJ : IsCompatibleStructure α J) {ι : Type*} [Fintype ι] {T : ι → LinearTube D.frame}
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {κ : ℝ} (hκ : 0 < κ)
    -- the two ends: conjugate fields, and vortices along the orbits
    {X X' : (y : D.Slice) → TangentSpace (𝓡 3) y}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, X y⟩ : TangentBundle (𝓡 3) D.Slice))
    (hX' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, X' y⟩ : TangentBundle (𝓡 3) D.Slice))
    (hX0 : ∀ y, X y ≠ 0) (hX0' : ∀ y, X' y ≠ 0) {h h' : D.Slice → ℍ[ℝ]}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ h) (hh' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ h')
    (h1 : ∀ y, Quaternion.normSq (h y) = 1) (h1' : ∀ y, Quaternion.normSq (h' y) = 1)
    (hhX : ∀ y, imQ (direction D.isLocalFrameOn X y) =
      star (h y) * imQ (direction D.isLocalFrameOn D.field y) * h y)
    (hhX' : ∀ y, imQ (direction D.isLocalFrameOn X' y) =
      star (h' y) * imQ (direction D.isLocalFrameOn D.field y) * h' y)
    {m p : ι → ℕ} {g g' : ι → ℂ → ℝ} {η η' : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}
    {x x' : MonopoleFloer.Field D.Slice}
    (hm : IsVortexSet D.isLocalFrameOn X v T κ m g η x)
    (hp : IsVortexSet D.isLocalFrameOn X' v T κ p g' η' x')
    -- the surfaces and their numbers
    {ψ : (y : D.Slice) → TangentSpace (𝓡 3) y}
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, ψ y⟩ : TangentBundle (𝓡 3) D.Slice))
    (hψα : ∀ y, α y (fun _ => ψ y) = 0) (hψT : ∀ i, ∀ y ∈ (T i).orbit, ψ y = D.frame 1 y)
    {K : Type} [Fintype K] {u : K → Parametrisation D.Slice} (hu : ∀ k, IsFramedSurface α ψ (u k))
    (hu' : {q | ¬ (fibre u q).Subsingleton}.Finite)
    (hend : ∀ k, ∀ z ∈ (u k).punctures, ∃ σ i m, (u k).IsEnd α z σ (T i).orbit m)
    {c : K → ℤ} (hc : ∀ k, HasRelativeChernNumber α ψ (u k) (c k)) {q : K → K → ℤ}
    (hq' : ∀ k l, HasRelativeIntersection α ψ (u k) (u l) (q k l)) {n : Set D.Slice → ℕ → ℤ}
    (hn : ∀ i, ∀ k ∈ Finset.Icc 1 (max (m i) (p i)), HasOrbitIndex α J ψ (T i).orbit k
      (n (T i).orbit k))
    -- the section and the two pairs
    {d : K → ℕ} {N : Type*} {l : Filter N} {a : N → ℝ × D.Slice → ℍ[ℝ]}
    (ha : Follows α v (direction D.isLocalFrameOn D.field) d u l a) {C : ℝ} {ρ : N → ℝ}
    (hρ : Tendsto ρ l atTop) {w w' : N → MonopoleFloer.Field D.Slice}
    (hw : ∀ j, IsApproximate T κ (fun i => realConnection (g i))
      (fun i z => z ^ m i * Real.exp (g i z)) x η C (ρ j)
      (conjugateField D.isLocalFrameOn D.field h (w j)))
    (hw' : ∀ j, IsApproximate T κ (fun i => realConnection (g' i))
      (fun i z => z ^ p i * Real.exp (g' i z)) x' η' C (ρ j)
      (conjugateField D.isLocalFrameOn D.field h' (w' j)))
    (h₀ : ∀ᶠ j in l, ∀ᶠ s in atBot, ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 4)) →
      ‖a j (s, y) * h y - x.2 y‖ < 1)
    (h₁ : ∀ᶠ j in l, ∀ᶠ s in atTop, ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 4)) →
      ‖a j (s, y) * h' y - x'.2 y‖ < 1) :
    ∀ᶠ j in l, D.flow (w j) (w' j) = indexValue d c q n (∑ i, Finsupp.single (T i).orbit (p i))
      (∑ i, Finsupp.single (T i).orbit (m i)) := by
  rcases eq_or_neBot l with rfl | hl
  · exact eventually_bot
  let e : OrientedFrame o := ⟨D.frame, D.isLocalFrameOn, hα.orientation⟩
  have hdir := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  have hdir1 (y : D.Slice) := dotProduct_direction_self D.isLocalFrameOn D.field (D.field_ne_zero y)
  have hs1 (y : D.Slice) : h y * star (h y) = 1 := by
    rw [Quaternion.self_mul_star, h1, Quaternion.coe_one]
  have hs1' (y : D.Slice) : h' y * star (h' y) = 1 := by
    rw [Quaternion.self_mul_star, h1', Quaternion.coe_one]
  -- a section of the second line bundle with regular zeros
  have hb₀ : ∀ i, ∀ y ∈ (T i).image (T i).radius, star (h y) ≠ 0 ∧ imQ (v y) * star (h y) =
      -(star (h y) * imQ (direction D.isLocalFrameOn D.field y)) :=
    fun i y hy => imQ_mul_star (hm.isAdapted i) h1 hhX hy
  have hb₁ : ∀ i, ∀ y ∈ (T i).image (T i).radius, star (h' y) ≠ 0 ∧ imQ (v y) * star (h' y) =
      -(star (h' y) * imQ (direction D.isLocalFrameOn D.field y)) :=
    fun i y hy => imQ_mul_star (hp.isAdapted i) h1' hhX' hy
  obtain ⟨b, hb, hbv, hbT, -, hbs, hbu⟩ := exists_section_regular e (T := T) hα.contMDiff hdir
    hα.dotProduct_self hdir1 hu hu' (contMDiff_star_quaternion hh)
    (contMDiff_star_quaternion hh') hb₀ hb₁
  have hr (i : ι) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ (T i).radius / 2) :
      T i p ∈ (T i).image (T i).radius :=
    ⟨p, lt_of_le_of_lt hp (half_lt_self (T i).radius_pos), rfl⟩
  have hbT' : ∀ i p, ‖p.2‖ ≤ (T i).radius / 2 → ∀ s : ℝ, 1 ≤ |s| → b (s, T i p) ≠ 0 := by
    intro i p hp s hs
    rcases le_abs.1 hs with hs | hs
    · rw [(hbT i p hp s).2 hs]
      exact (hb₁ i _ (hr i hp)).1
    · rw [(hbT i p hp s).1 (by linarith)]
      exact (hb₀ i _ (hr i hp)).1
  -- the zeros of the sum
  have hN := eventually_hasZeroNumber_add e hα.isContactForm hα.contMDiff.continuous
    hdir.continuous hα.dotProduct_self hdir1 hu hend hb hbv hbT' hbs hbu ha
  have hab : ∀ᶠ j in l, ∀ i, ∀ᶠ s in cocompact ℝ, ∀ (t : ℝ) (y : D.Slice),
      y = T i (t, ((T i).radius / 3 : ℝ)) →
        ‖a j (s, y) - orbitSpinor 1 * b (s, y)‖ < ‖b (s, y)‖ := by
    have h2 {f : D.Slice → ℍ[ℝ]} (hf : ∀ y, Quaternion.normSq (f y) = 1) (y : D.Slice) :
        ‖star (f y)‖ = 1 := by
      rw [norm_star, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, sq,
        ← Quaternion.normSq_eq_norm_mul_self, hf]
    have h3 (i : ι) (t : ℝ) : ‖((t, ((T i).radius / 3 : ℝ)) : ℝ × ℂ).2‖ ≤ (T i).radius / 2 := by
      have := (T i).radius_pos
      rw [norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    filter_upwards [h₀, h₁] with j h₀ h₁ i
    rw [cocompact_eq_atBot_atTop, eventually_sup]
    constructor
    · filter_upwards [h₀, eventually_le_atBot (-1)] with s hs hs1 t y hy
      subst hy
      rw [(hbT i _ (h3 i t) s).1 hs1, h2 h1]
      exact norm_sub_orbitSpinor_lt hd hm h1 hs i t
    · filter_upwards [h₁, eventually_ge_atTop 1] with s hs hs1 t y hy
      subst hy
      rw [(hbT i _ (h3 i t) s).2 hs1, h2 h1']
      exact norm_sub_orbitSpinor_lt hd hp h1' hs i t
  have hcr (k₀ : K) : crossingCount (direction D.isLocalFrameOn D.field) b (u k₀) =
      c k₀ + ∑ k, d k * q k k₀ :=
    crossingCount_eq (e := e) hα hJ hdir.continuous hdir1 hψ hψα hψT
      (fun i y hy => by obtain ⟨p, hp, rfl⟩ := hy; exact (hm.isAdapted i).field_eq p hp) hd hu hu'
      hend (hend k₀) hb hbv hbT' (hbu k₀) (hc k₀) (fun k => hq' k k₀) ha hab
  -- the ends
  choose Φ hΦ0 hΦ using fun i => (T i).exists_linearFlow
  have hcz (i : ι) (k : ℕ) (hk : k ∈ Finset.Icc 1 (max (m i) (p i))) :=
    hasOrbitIndex_orbit e hα (hm.isAdapted i) (hψT i) (hn i k hk) (hΦ0 i) (hΦ i)
  have hnd (i : ι) (k : ℕ) (hk : k ∈ Finset.Icc 1 (max (m i) (p i))) (z : ℂ) :=
    orbit_nondegenerate (z := z) e hα (hm.isAdapted i) (hψT i) (hn i k hk) (hΦ0 i) (hΦ i)
  obtain ⟨ρ₁, hρ₁⟩ := exists_path_flow D hq hX hX0 hh h1 hhX hd hκ hm hΦ0 hΦ
    (fun i k hk => hnd i k (Finset.Icc_subset_Icc_right (le_max_left _ _) hk)) e rfl C
  obtain ⟨ρ₂, hρ₂⟩ := exists_path_flow D hq hX' hX0' hh' h1' hhX' hd hκ hp hΦ0 hΦ
    (fun i k hk => hnd i k (Finset.Icc_subset_Icc_right (le_max_right _ _) hk)) e rfl C
  filter_upwards [hN, h₀, h₁, hρ.eventually_ge_atTop (max ρ₁ ρ₂)] with j hNj h₀ h₁ hρj
  have hf : Continuous fun r : ℝ × D.Slice => a j r + b r := (ha.continuous j).add hb.continuous
  obtain ⟨R, hR⟩ : ∃ R, ∀ r : ℝ × D.Slice, a j r + b r = 0 → |r.1| ≤ R := by
    obtain ⟨K, -, hK, -, hKz, -⟩ := hNj
    obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.exists_norm_le
    refine ⟨R, fun r hr => hR _ ⟨r, interior_subset (hKz r (mem_univ r) ?_), rfl⟩⟩
    beta_reduce
    rw [hr]
    refine Prod.ext rfl (PiLp.ext fun i => ?_)
    fin_cases i <;> rfl
  obtain ⟨s, hs, hsR⟩ := (h₀.and (eventually_le_atBot (min (-1) (-R - 1)))).exists
  obtain ⟨s', hs', hsR'⟩ := (h₁.and (eventually_ge_atTop (max 1 (R + 1)))).exists
  obtain ⟨hs2, hs3⟩ := le_min_iff.1 hsR
  obtain ⟨hs2', hs3'⟩ := max_le_iff.1 hsR'
  -- the two paths to the vortices
  obtain ⟨φ, hφ, hφ1, hφ0, hφs, hws, hflow⟩ := hρ₁ (ρ j) ((le_max_left _ _).trans hρj) (w j) (hw j)
    (fun y => a j (s, y)) (fun y => b (s, y)) ((ha.continuous j).comp (by fun_prop))
    (hb.continuous.comp (by fun_prop)) (fun y => ha.imQ_mul j (s, y)) (fun y => hbv (s, y))
    (fun i p hp => (hbT i p hp s).1 hs2) hs
  obtain ⟨φ', hφ', hφ1', hφ0', hφs', hws', hflow'⟩ := hρ₂ (ρ j) ((le_max_right _ _).trans hρj)
    (w' j) (hw' j) (fun y => a j (s', y)) (fun y => b (s', y))
    ((ha.continuous j).comp (by fun_prop)) (hb.continuous.comp (by fun_prop))
    (fun y => ha.imQ_mul j (s', y)) (fun y => hbv (s', y)) (fun i p hp => (hbT i p hp s').2 hs2')
    hs'
  have hdeg := eq_spinorDegree_sub e hf hNj (by linarith : s < s')
    (fun r hr => ⟨by linarith [(abs_le.1 (hR r hr)).1], by linarith [(abs_le.1 (hR r hr)).2]⟩)
    hφ hφ' hφ1 hφ1' hφ0 hφ0' hφs hφs'
  -- the flow
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨t₀, ht₀⟩ := exists_forall_flow_eq D e rfl hq (x := ((w j).1, φ 0))
    (y := ((w' j).1, φ' 0)) ⟨hws.1, hφs⟩ ⟨hws'.1, hφs'⟩ (hφ0 0 h01) (hφ0' 0 h01)
  have h2 := ht₀ (max t₀ 1) (le_max_left _ _) (max t₀ 1) (le_max_left _ _)
  have h3 := hflow (max t₀ 1) (le_max_right _ _)
  have h4 := hflow' (max t₀ 1) (le_max_right _ _)
  have h5 {f : D.Slice → ℍ[ℝ]} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (max t₀ 1 • f) :=
    (max t₀ 1 • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hf
  have h6 := SliceDatum.flow_add (D := D) (y := ((w j).1, max t₀ 1 • φ 0))
    (z := ((w' j).1, max t₀ 1 • φ' 0)) hws ⟨hws.1, h5 hφs⟩ ⟨hws'.1, h5 hφs'⟩
  have h7 := SliceDatum.flow_add (D := D) (z := ((w' j).1, max t₀ 1 • φ' 0)) hws hws'
    ⟨hws'.1, h5 hφs'⟩
  have h8 : D.flow ((w j).1, max t₀ 1 • φ 0) ((w' j).1, max t₀ 1 • φ' 0) =
      ∑ k, d k * (c k + ∑ k', d k' * q k' k) := by
    have h9 := h2.trans (neg_sub _ _).symm
    rw [← hdeg] at h9
    simp only [hcr] at h9
    rw [← Int.cast_neg, neg_neg] at h9
    exact_mod_cast h9
  have h10 : ∀ r : ι → ℕ, (∀ i, r i ≤ max (m i) (p i)) →
      coverSum n (∑ i, Finsupp.single (T i).orbit (r i)) =
        ∑ i, ∑ k ∈ Finset.Icc 1 (r i), conleyZehnderIndex (Φ i) (k * (T i).period) := by
    intro r hr
    rw [coverSum_sum_single fun i i' hi => ?_]
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk =>
        hcz i k (Finset.Icc_subset_Icc_right (hr i) hk)
    · by_contra hne
      have h11 : T i (0, 0) ∈ (T i').orbit := hi ▸ ⟨(0, 0), rfl, rfl⟩
      obtain ⟨r, hr, hri⟩ := h11
      exact disjoint_left.1 (hd hne) ⟨(0, 0), by simpa using (T i).radius_pos, rfl⟩
        ⟨r, by simpa [show r.2 = 0 from hr] using (T i').radius_pos, hri⟩
  rw [indexValue, h10 p fun i => le_max_right _ _, h10 m fun i => le_max_left _ _]
  have h11 : ∑ k, (d k : ℤ) * (c k + ∑ k', d k' * q k' k) =
      ∑ k, (d k : ℤ) * c k + ∑ k, ∑ k', (d k : ℤ) * d k' * q k k' := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring)
  linarith

end SeibergWitten.SpinorFlow
