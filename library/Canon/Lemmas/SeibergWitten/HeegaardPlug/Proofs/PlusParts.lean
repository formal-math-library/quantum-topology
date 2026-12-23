/-
The complexes of a plug contain parts of the plus complex of its Heegaard diagram.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonDirection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscPlusPart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugNumbers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedClose
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.AlignedBarriers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FineLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.NoGenerators
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.PlugCounts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ZeroEnergy

/-!
# Parts of the plus complex in the complexes of a plug

The monopole complexes for large multiples of the field of a plug are close to complexes that
contain the part of the plus complex of the Heegaard diagram below a given action.

## Main result

* `SeibergWitten.HeegaardPlug.exists_plusParts`
-/

open Filter FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer MonopoleFloer.LevelComplex
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {or : E.Orientations}
  {R : Type*} [CommRing R]

omit [CompactSpace Y] [ConnectedSpace Y] in
/-- Every generator has points on all curves. -/
private theorem IsAligning.exists_forall_mem_points {w : ℝ} {A : ℕ → Set Y}
    {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
    {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
    (hA : IsAligning F w A P ν ε δ δ₀) {x : E.SymProduct}
    (hx : x ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower)) :
    ∃ x' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ,
      ∀ j, P j (x' j) ∈ SymmetricProductSpace.points x := by
  have h1 (c : Fin (E.genus + 1 - 1) → Set E.Surface) (hc : x ∈ torus c) (i) :
      ∃ p ∈ c i, p ∈ SymmetricProductSpace.points x := by
    obtain ⟨p, hp, rfl⟩ := hc
    exact ⟨p i, hp i, SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩⟩
  have h2 (j) : ∃ p ∈ range (Sum.elim E.upper E.lower j), p ∈ SymmetricProductSpace.points x :=
    match j with
    | .inl i => h1 _ hx.1 i
    | .inr i => h1 _ hx.2 i
  choose p hp hpx using h2
  choose z hz hzp using fun j => (hA.isCollar j).subset (hp j)
  refine ⟨fun j => (z j).re, fun j => ?_⟩
  rw [show ((z j).re : ℂ) = z j from Complex.ext rfl (hz j).symm, hzp]
  exact hpx j

omit [ConnectedSpace Y] in
/-- The connection zero has an energy for a field of a plug. -/
theorem PlugField.exists_isZeroEnergy {thin : Set (E.Surface × ℝ)}
    (F : PlugField (-o) E.inclusion E.upper E.lower c thin T L) {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm0 : ∀ y, m y ≠ 0) :
    ∃ b, F.IsZeroEnergy m b :=
  ExactField.exists_isZeroEnergy (σ := Sum.elim (fun _ => 1) fun _ => -1)
    (f := Sum.elim F.lower F.upper) (Sum.forall.2 ⟨F.isFlatZero_lower, F.isFlatZero_upper⟩)
    (Sum.forall.2 ⟨fun _ => abs_one, fun _ => by simp⟩) F.scale_pos (fun x hx => by
      obtain ⟨i, h | h⟩ := F.eq_of_field_eq_zero x hx
      exacts [⟨.inl i, h⟩, ⟨.inr i, h⟩]) hm hm0

/-- The connection zero has an energy at the end of a growing path if it has one at the start. -/
private theorem IsGrowing.exists_isZeroEnergy {G : ℝ → ExactField (-o)} {μ : ℝ → ℝ}
    (hG : IsGrowing G μ) {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
    (hm0 : ∀ y, m y ≠ 0) {b : ℝ} (hb : (G 0).IsZeroEnergy m b) : ∃ b', (G 1).IsZeroEnergy m b' := by
  obtain ⟨Q, rfl, hQf, hQ⟩ := hG.exists_dataPath hm hm0
  obtain ⟨c, -, hc, -⟩ := hG.exists_isZeroEnergy_slope hQf hQ hb
  exact ⟨_, hc 1⟩

/-- The period of the degrees depends on the direction alone. -/
theorem hasDegreePeriod_of_direction_eq {P P' : DataPath Y} (h : P'.direction = P.direction) {N : ℕ}
    (hN : (P.datum 0).HasDegreePeriod N) : (P'.datum 0).HasDegreePeriod N :=
  hasPeriod_of_conjugate (h := 1) contMDiff_const (fun _ => norm_one) (fun y => by simp [h]) hN

/-- The period of the degrees does not depend on the time, nor on the orientation. -/
private theorem hasDegreePeriod_opposite {P : DataPath Y} {N : ℕ}
    (hN : (P.datum 0).HasDegreePeriod N) (r : ℝ) : (P.opposite.datum r).HasDegreePeriod N :=
  hasPeriod_of_conjugate (h := 1) contMDiff_const (fun _ => norm_one)
    (fun y => by simp [DataPath.opposite]) hN

/-- For large multiples the levels of one pair in finitely many degrees are nearly equal. -/
private theorem eventually_forall_abs_le {S : Set ℤ} (hS : S.Finite) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r : ℝ in atTop, ∀ k ∈ S, |(Real.pi * r)⁻¹ * (2 * Real.pi ^ 2 * k)| ≤ η := by
  refine (eventually_all_finite hS).2 fun k _ => ?_
  have h1 : Tendsto (fun r : ℝ => (Real.pi * r)⁻¹ * (2 * Real.pi ^ 2 * k)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_id.const_mul_atTop Real.pi_pos)).mul_const (2 * Real.pi ^ 2 * (k : ℝ))
  have h2 := h1.abs
  rw [abs_zero] at h2
  exact h2.eventually_le_const hη

variable (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) (hF : IsThinning F)
  (hfe : ∀ n x, (F 0).field x = 0 →
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 x, ∀ k, (F n).frame k y = r • (F 0).frame k y)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1) (hF0 : ∀ n, (F n).HasMildZeros)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) (hLT : L ≤ T) {a : ℝ}
  (haL : a + 1 < L) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  (ha : ∀ (x : E.spinGenerators s) (i : ℕ), (F 0).action x.1.1 + i ≠ a)
  (hcount : HasPlugCounts or s R) {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
  (hm1 : ∀ y, m y ⬝ᵥ m y = 1) {ζ : ℝ} (hζ : 0 < ζ)
include hD hz hF hfe ht hcl hF0 hv haL hm1 hζ

variable (or R) in
/-- Without generators the complexes of some field of the plug contain parts of the plus complex,
which is zero. -/
private theorem exists_plusParts_of_isEmpty [IsEmpty (E.spinGenerators s)] :
    ∃ n, ∀ P, IsFieldPath P (F n).toExactField → P.direction = m →
      (P.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ b, (F n).IsZeroEnergy m b →
      ∀ N, Even N → (P.datum 0).HasDegreePeriod N → ((P.datum 0).HasDegreePeriod 0 → N = 0) →
      ∃ (G : ExactField (-o)) (Q : DataPath Y) (b' : ℝ), G.HasMildZeros ∧ IsFieldPath Q G ∧
        (Q.datum 0).HasDegreePeriod N ∧
        AreLogClose (reebComplexes P N b) (reebComplexes Q N b') 0 0 ∧
        ∃ d : E.spinGenerators s × ℕ → ZMod N, ∀ S : Set ℤ, S.Finite → ∀ η > 0, ∀ᶠ r in atTop,
          ∀ δ > 0, ∃ K ∈ reebComplexes Q N b' r δ, ∃ K' : LevelComplex N R,
            (∀ q, IsClose S q (ζ + η) (K.map (Int.castRingHom R)) K') ∧
              ∃ (σ : ZMod N → Rˣ) (hσ : Function.Periodic σ 2) (w : _) (ε : _),
                IsPlusPart (fun x => (F 0).action x.1.1)
                  (fun x y n => (discCount or s x y n : R)) d S a η (K'.twist hσ) w ε := by
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  obtain ⟨A, _, _, _, _, _, hA, -⟩ := hF.exists_barrier hD ht one_pos hfe
  obtain ⟨n, hn⟩ := (hF.eventually_isClusterLabelling (s := s) hD hz ht (hcl 0) hF0 hv
    hA.toIsShrinking haL).exists
  refine ⟨n, fun P hP hPm hs b hb N _ hN hN0 => ⟨_, P, b, hF0 n, hP, hN, ?_, 0, fun S hS η hη => ?_⟩⟩
  · exact hP.areLogClose_of_isUnitHomotopic (hF0 n) hP (h := 1) ⟨fun _ => 1, contMDiff_const,
      fun _ => norm_one, fun _ => rfl, fun _ => rfl⟩ (fun y => by simp) (hPm ▸ hb) (hPm ▸ hb) hN hN0
  · filter_upwards [hn P hP (hPm ▸ hm1) hs b (hPm ▸ hb), hP.eventually_hasHighReducibles (hF0 n),
      eventually_forall_abs_le hS one_half_pos, eventually_gt_atTop 0]
      with r ⟨lab, η', C, hlab⟩ hM hr hr0 δ hδ
    obtain ⟨K, hK, K', h1, σ, hσ, w, ε, h2⟩ := exists_isPlusPart_of_isEmpty (or := or) (R := R)
      (d := 0) (A := fun x : E.spinGenerators s => (F n).action x.1.1) (D := P.opposite.datum r)
      (v := r • (F n).field) (funext fun _ => Prod.ext (funext (hP.form_eq r)) rfl) hM
        (hasDegreePeriod_opposite hN r) (by positivity) hlab hr (η' := ζ + η) (by positivity) hδ
    exact ⟨K, hK, K', h1, σ, hσ, w, ε, hF.action_eq n ▸ h2 η hη⟩

include hE hshort hLT hx ha hcount hm

/-- **Parts of the plus complex**: for large multiples of some field of the plug the monopole
complexes are close to complexes that contain the part of the plus complex below the action `a`. -/
theorem exists_plusParts [IsDomain R] [Fact (∀ u : Rˣ, u * u = 1)] :
    ∃ n, ∀ P, IsFieldPath P (F n).toExactField → P.direction = m →
      (P.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ b, (F n).IsZeroEnergy m b →
      ∀ N, Even N → (P.datum 0).HasDegreePeriod N → ((P.datum 0).HasDegreePeriod 0 → N = 0) →
      ∃ (G : ExactField (-o)) (Q : DataPath Y) (b' : ℝ), G.HasMildZeros ∧ IsFieldPath Q G ∧
        (Q.datum 0).HasDegreePeriod N ∧
        AreLogClose (reebComplexes P N b) (reebComplexes Q N b') 0 0 ∧
        ∃ d : E.spinGenerators s × ℕ → ZMod N, ∀ S : Set ℤ, S.Finite → ∀ η > 0, ∀ᶠ r in atTop,
          ∀ δ > 0, ∃ K ∈ reebComplexes Q N b' r δ, ∃ K' : LevelComplex N R,
            (∀ q, IsClose S q (ζ + η) (K.map (Int.castRingHom R)) K') ∧
              ∃ (σ : ZMod N → Rˣ) (hσ : Function.Periodic σ 2) (w : _) (ε : _),
                IsPlusPart (fun x => (F 0).action x.1.1)
                  (fun x y n => (discCount or s x y n : R)) d S a η (K'.twist hσ) w ε := by
  rcases isEmpty_or_nonempty (E.spinGenerators s) with h | h
  · exact exists_plusParts_of_isEmpty or R hD hz hF hfe ht hcl hF0 hv haL hm1 hζ
  have := AnalyticBridge.finite_generator E
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have hxT (x : E.spinGenerators s) : x.1.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) :=
    ⟨x.1.2.2, x.1.2.1⟩
  have hx1 (x : E.spinGenerators s) : (F 0).action x.1.1 ≤ a + 1 := (hx x).trans (by linarith)
  have ha1 (x : E.spinGenerators s) (i : ℕ) : (F 0).action x.1.1 + i ≠ a + 1 := by
    intro h
    cases i with
    | zero => linarith [hx x, (Nat.cast_zero : ((0 : ℕ) : ℝ) = 0)]
    | succ i => exact ha x i (by push_cast at h; linarith)
  have hm0 (y : Y) : m y ≠ 0 := fun h => by simpa [h] using hm1 y
  -- a small tube about the short orbit
  obtain ⟨k, q, hk, hkw⟩ := (F 0).exists_winding_short hD.lt hD.irrational
  set ρ := min ((F 0).short.radius / 2) (‖k‖ / 2)
  have hρ0 : 0 < ρ := lt_min (half_pos (F 0).short.radius_pos) (half_pos (norm_pos_iff.2 hk))
  have hρ (n) : ρ < (F n).short.radius := (min_le_left _ _).trans_lt <|
    (half_lt_self (F 0).short.radius_pos).trans_eq (hF.short_eq n).1.symm
  let F' n := (F n).shrink hρ0 (hρ n).le
  have hF' : IsThinning F' := hF.shrink hρ0 fun n => (hρ n).le
  have hv' : ∀ᶠ n in atTop, (F' n).IsVariant (F' n).handles (F' n).toExactField L 0 :=
    hv.mono fun n hn => hn.shrink hρ0 (hρ n).le
  have hcl' (n) : (F' n).HasClasses E.upperBody E.lowerBody := (hcl n).shrink hρ0 (hρ n).le
  have hwind : ∀ y ∈ (F' 0).short.image (F' 0).short.radius, ‖(F' 0).winding y‖ < 1 / 2 := by
    rintro _ ⟨p, hp, rfl⟩
    have hp' : ‖p.2‖ < ρ := hp
    have h1 := congrArg norm (hkw p (hp'.trans (hρ 0)))
    rw [norm_mul, norm_mul, Complex.norm_exp] at h1
    have h2 : ‖k‖ * ‖(F 0).winding ((F 0).short p)‖ < ‖k‖ * (1 / 2) := by
      rw [h1]
      have h3 : (2 * Real.pi * Complex.I * q * p.1 : ℂ).re = 0 := by simp
      rw [h3, Real.exp_zero, one_mul]
      linarith [min_le_right ((F 0).short.radius / 2) (‖k‖ / 2)]
    exact lt_of_mul_lt_mul_left h2 (norm_nonneg k)
  -- a direction that is standard on all handles, and fine fields
  obtain ⟨h, m', hh, hm', hm1', hmm', -, hfit⟩ := hF.exists_forall_isFitting_eq hρ0 hρ hm hm1
  have hm0' (y : Y) : m' y ≠ 0 := fun h => by simpa [h] using hm1' y
  obtain ⟨A, P, ν, ε, δ, δ₀, hA, hbar⟩ := hF'.exists_barrier hD ht one_pos hfe
  choose x' hx' using fun x => hA.exists_forall_mem_points (hxT x)
  have hfit := hfit 1 A P ν ε δ
  have hcount' := holdsForLabels_hasDiscCounts hD hF' ht hv' one_pos hA ha1 hx' hm1'
    (hcount hD hz hF' ht hcl' hshort (hF0 0).density_pos hwind hv' one_pos hA hx' hLT haL hx1 ha1
      hm' hm1' (hfit.mono fun _ _ _ h => h.2))
  obtain ⟨η₂, hη₂, hηζ, hgap, hold⟩ := hcount'.exists_holds hE hD hz hF' hcl' ht hshort hv' hwind
    hm' hm1' one_pos hA hx' hx1 haL hLT (η₁ := ζ / 6) (by positivity)
  obtain ⟨n, d, H, μ, B, η', N, -, -, hR, hold, ⟨G, hG⟩, hfit⟩ :=
    ((hold.and ((hA.holds_isStill hD one_pos hxT hx').and hfit)).eventually_exists
      one_pos (R := fun {n _ _ _ _} N => (F' n).HasMildZeros → ∃ G : ℝ → ExactField (-o),
        IsGrowing G 0 ∧ G 0 = (F' n).toExactField ∧ (G 1).form = (F' n).form ∧
          (G 1).frame = N.frame) (hbar.mono fun r h => h.mono fun δ₁ h d hd H =>
            (h d hd H).mono fun n h H' h1 h2 h3 => (h H' h1 h2 h3).frequently)).exists
  obtain ⟨G', hG', hG0, hGf, hGN⟩ := hR (hF0 n)
  refine ⟨n, fun P₀ hP₀ hPm hs b hb N₀ hN₀ hN hN0 => ?_⟩
  -- the data for the fine field
  have hP₀' : IsFieldPath P₀ (G' 0) := hG0 ▸ hP₀
  have hb₀ : (G' 0).IsZeroEnergy m b := hG0 ▸ hb
  obtain ⟨Q₁, hQ₁, hQ₁m⟩ := exists_isFieldPath (G' 1) hm hm0
  obtain ⟨Q, hQ, hQm⟩ := exists_isFieldPath (G' 1) hm' hm0'
  obtain ⟨b₁, hb₁⟩ := hG'.exists_isZeroEnergy hm hm0 hb₀
  obtain ⟨b₂, hb₂⟩ : ∃ b₂, (G' 1).IsZeroEnergy m' b₂ := by
    obtain ⟨b₀, hb₀⟩ := (F n).exists_isZeroEnergy hm' hm0'
    exact hG'.exists_isZeroEnergy hm' hm0' (hG0 ▸ hb₀)
  have hmild := hG'.hasMildZeros_apply 1
  have hd (y : Y) : imQ (Q.direction y) = star (h y) * imQ (Q₁.direction y) * h y := by
    rw [hQm, hQ₁m, hmm']
  have hN₁ := hasDegreePeriod_of_direction_eq (hQ₁m.trans hPm.symm) hN
  have hN₁0 (h : (Q₁.datum 0).HasDegreePeriod 0) :=
    hN0 (hasDegreePeriod_of_direction_eq (hPm.trans hQ₁m.symm) h)
  have hN₂ : (Q.datum 0).HasDegreePeriod N₀ := hasPeriod_of_conjugate hh.contMDiff hh.norm_eq hd hN₁
  have hmono (P : DataPath Y) (b r : ℝ) : Monotone (reebComplexes P N₀ b r) :=
    P.opposite.monotone_complexes _ _ _ _ _ r
  have hs' : (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) :=
    hQ₁.isOver_of_isUnitHomotopic hQ hh hd (hG'.isOver hP₀' hQ₁ (hQ₁m.trans hPm.symm) hs)
  obtain ⟨d, hd', hold⟩ :=
    hold G (G' 1) Q ⟨hG, hGN, hGf, hQ, hQm ▸ hfit.1⟩ hQm hmild hs' b₂ hb₂ N₀ hN₂
  refine ⟨_, Q, b₂, hmild, hQ, hN₂, ?_, d, fun S hS η hη => ?_⟩
  · have h1 := hG'.areLogClose hP₀' hQ₁ (hQ₁m.trans hPm.symm) (hPm ▸ hb₀) (hPm ▸ hb₁) hN hN0
    have h2 := hQ₁.areLogClose_of_isUnitHomotopic hmild hQ hh hd (hQ₁m ▸ hb₁) (hQm ▸ hb₂) hN₁ hN₁0
    simpa using h1.trans (by simp) le_rfl h2 (hQ₁.eventually_nonempty hmild hN₁ b₁) (hmono _ _)
      (hmono _ _) (hmono _ _)
  filter_upwards [hold, hQ.eventually_hasHighReducibles hmild, eventually_forall_abs_le hS hη₂,
    eventually_gt_atTop 0] with r ⟨lab, hdeg, hclus, hleaf, hcounts⟩ hM hr hr0 δ hδ
  obtain ⟨x₀⟩ := ‹Nonempty (E.spinGenerators s)›
  obtain ⟨β, C, rfl, hclus'⟩ := hclus x₀
  have hw : (fun t : ℝ => r • ((G' 1).field + t • ((G x₀).field - (G' 1).field))) 0 =
      r • (G' 1).field := by simp
  obtain ⟨K, hK, K', h1, σ, hσ, w, ε, h2⟩ := exists_isPlusPart_of_hasDiscCounts (or := or) (R := R)
    (D := Q.opposite.datum r) (v := r • (G' 1).field)
    (funext fun _ => Prod.ext (funext (hQ.form_eq r)) rfl) hM (hasDegreePeriod_opposite hN₂ r)
    hclus' hw hη₂ (hF'.action_eq n ▸ hgap) (hF'.action_eq n ▸ hx) hd' hdeg hr (hcounts hN₀ hleaf) hδ
  exact ⟨K, hK, K', fun q => (h1 q).mono subset_rfl le_rfl (by linarith), σ, hσ, w, ε,
    hF.action_eq n ▸ h2 η hη⟩

end SeibergWitten.HeegaardPlug
