/-
Continuity of the families of tori at the collision of points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Compact
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.DiagonalSquare
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.CollisionPoints
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Images
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Hausdorff
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.ForgetLaws

/-!
# Continuity at the collision

As `ζ → 0` the torus with the points `u, 0, -ζ` tends to the torus with `u, 0` with a sphere
glued at `0`: a nodal limit is determined by two forgetful maps, and a smooth one would be a
torus with three distinct points near which the classes determine the parameters.  Forgetting the
first point gives the same for the points `ζ, 0`.

Route: compactness, and openness of the classes near a limit curve for a generic point `u`.

## Main results

* `continuousAt_collision₃`, `eventually_continuousAt_collision₃`.
* `continuousAt_collision₂`, `eventually_continuousAt_collision₂`.
-/

open Filter Topology Set Metric Function
open scoped ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- Every class lies in a chart which lifts families. -/
theorem exists_mem_target_liftsFamilies {g n : ℕ} (h : 2 < 2 * g + n)
    (x : StableNodalCurve.Moduli g n) :
    ∃ c : OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n),
      x ∈ c.target ∧ LiftsFamilies c := by
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  obtain ⟨c, hc, -, -, hl, -⟩ := exists_orbifoldChart h C
  exact ⟨c, hc ▸ c.center_mem_target, hl⟩

/-- The marks of a pointed torus are distinct modulo periods. -/
theorem IsPointedTorus.isAdmissibleTorus {n : ℕ} {τ : ℂ} {a : Fin (n + 1) → ℂ}
    {C : StableNodalCurve 1 (n + 1)} (h : IsPointedTorus τ a C) (hτ : 0 < τ.im) :
    IsAdmissibleTorus τ a := by
  obtain ⟨p, hp, hm⟩ := h.2
  exact ⟨hτ, fun i j hij => C.injective_mark (by rw [hm, hm, (hp.eq_iff _ _).2 hij])⟩

/-- New coordinates of admissible points are admissible. -/
theorem IsAdmissibleTorus.map {n : ℕ} {τ τ' : ℂ} {a a' : Fin (n + 1) → ℂ}
    (h : IsAdmissibleTorus τ a) (hτ' : 0 < τ'.im) {c : ℂ} (hc : MapsPeriods c τ τ')
    (ha : ∀ j, IsPeriod τ' (c * a j - a' j)) : IsAdmissibleTorus τ' a' := by
  refine ⟨hτ', fun i j hij => h.2 i j ((hc.2 _).1 ?_)⟩
  rw [show c * (a j - a i) = c * a j - a' j + (a' j - a' i) + -(c * a i - a' i) by ring]
  exact ((ha j).add hij).add (ha i).neg

variable {B : StableNodalCurve 0 3}

/-- The second section followed by forgetting the last point. -/
theorem forgetClass_sectionSnd (h : 2 < 2 * 1 + 2) (y : StableNodalCurve.Moduli 1 2) :
    forgetClass h (sectionSnd B y) = y := by
  obtain ⟨B₀, hB, hBc, hB0⟩ := exists_threePointedSphere
  obtain ⟨C, rfl⟩ := exists_mk_eq y
  simp only [sectionSnd, ContinuousMap.comp_apply, ContinuousMap.prod_eval,
    ContinuousMap.id_apply, ContinuousMap.const_apply]
  rw [@Subsingleton.elim _ subsingleton_moduli_zero_three (StableNodalCurve.Moduli.mk B) (.mk B₀)]
  exact forgetClass_glueSepMap_sphere (g := 1) (m := 1) h C hB hBc hB0

/-- The second section followed by forgetting the first point. -/
theorem forgetClass_relabelMap_sectionSnd (h : 2 < 2 * 1 + 2) (h₁ : 2 < 2 * 1 + 1)
    (y : StableNodalCurve.Moduli 1 2) :
    forgetClass h (relabelMap 1 (finRotate 3)⁻¹ (sectionSnd B y)) =
      sectionFst B (forgetClass h₁ (relabelMap 1 (Equiv.swap 0 1) y)) := by
  obtain ⟨B₀, hB, hBc, hB0⟩ := exists_threePointedSphere
  have hB₀ := @Subsingleton.elim _ subsingleton_moduli_zero_three
    (StableNodalCurve.Moduli.mk B) (.mk B₀)
  simp only [sectionFst, sectionSnd, ContinuousMap.comp_apply, ContinuousMap.prod_eval,
    ContinuousMap.id_apply, ContinuousMap.const_apply, hB₀]
  exact forgetClass_relabelMap_glueSepMap_comm (g := 1) h h₁ y hB

variable {τ₀ u₀ : ℂ}

/-- Two points near a generic one: the classes depend continuously on the parameters. -/
theorem continuousAt_torusClass_two (h₀ : 0 < τ₀.im) (hu : ¬IsPeriod τ₀ u₀) :
    ContinuousAt (fun p : ℂ × ℂ => torusClass p.1 ![p.2, 0]) (τ₀, u₀) := by
  set Ω : Set (Fin 2 → ℂ) := {w | 0 < (w 0).im ∧ ¬IsPeriod (w 0) (w 1)}
  have hΩ : IsOpen Ω := isOpen_notPeriod.preimage
    (f := fun w : Fin 2 → ℂ => (w 0, w 1)) (by fun_prop)
  have hc : ContinuousOn (fun w : Fin 2 → ℂ => torusClass (w 0) ![w 1, 0]) Ω :=
    continuousOn_torusClass (exists_mem_target_liftsFamilies (g := 1) (n := 2) (by norm_num)) hΩ
      ((contDiff_apply ℂ ℂ (0 : Fin 2)).contDiffOn) (fun j => by
        fin_cases j
        · exact (contDiff_apply ℂ ℂ (1 : Fin 2)).contDiffOn
        · exact contDiffOn_const)
      fun w hw => isAdmissibleTorus_two hw.1 hw.2
  exact (hc.continuousAt (hΩ.mem_nhds (show (![τ₀, u₀] : Fin 2 → ℂ) ∈ Ω from ⟨h₀, hu⟩))).comp_of_eq
    (f := fun p : ℂ × ℂ => (![p.1, p.2] : Fin 2 → ℂ))
    (Continuous.continuousAt (by fun_prop)) rfl

/-- One point: the classes depend continuously on the modulus. -/
theorem continuousAt_torusClass_one (h₀ : 0 < τ₀.im) :
    ContinuousAt (fun τ : ℂ => torusClass τ ![0]) τ₀ := by
  set Ω : Set (Fin 1 → ℂ) := {w | 0 < (w 0).im}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply 0))
  have hc : ContinuousOn (fun w : Fin 1 → ℂ => torusClass (w 0) ![0]) Ω :=
    continuousOn_torusClass (exists_mem_target_liftsFamilies (g := 1) (n := 1) (by norm_num)) hΩ
      ((contDiff_apply ℂ ℂ (0 : Fin 1)).contDiffOn) (fun j => contDiffOn_const)
      fun w hw => isAdmissibleTorus_one hw
  exact (hc.continuousAt (hΩ.mem_nhds (show (![τ₀] : Fin 1 → ℂ) ∈ Ω from h₀))).comp_of_eq
    (f := fun p : ℂ => (![p] : Fin 1 → ℂ)) (Continuous.continuousAt (by fun_prop)) rfl

/-- **Three points cannot collide on a smooth limit**: the classes of tori with the points
`u, 0, w` near a generic `u` are open and differ from those of the points `u, 0, -ζ` for small
`ζ`. -/
theorem eventually_exists_nhds_torusClass_ne (h₀ : 0 < τ₀.im) (hu : IsRigidPoint τ₀ u₀) {w₀ : ℂ}
    (hw : IsAdmissibleTorus τ₀ ![u₀, 0, w₀]) :
    ∃ O : Set (StableNodalCurve.Moduli 1 3), IsOpen O ∧ torusClass τ₀ ![u₀, 0, w₀] ∈ O ∧
      ∀ᶠ v : Fin 3 → ℂ in 𝓝 ![0, τ₀, u₀], v 0 ≠ 0 → torusClass (v 1) ![v 2, 0, -v 0] ∉ O := by
  have hw₁ : ¬IsPeriod τ₀ w₀ := fun h => absurd (hw.2 1 2 (by simpa using h)) (by decide)
  have hw₂ : ¬IsPeriod τ₀ (w₀ - u₀) := fun h => absurd (hw.2 0 2 (by simpa using h)) (by decide)
  set q₀ : Fin 3 → ℂ := ![τ₀, u₀, w₀]
  set v₀ : Fin 3 → ℂ := ![0, τ₀, u₀]
  have hgood : ∀ᶠ q : Fin 3 → ℂ in 𝓝 q₀, IsAdmissibleTorus (q 0) ![q 1, 0, q 2] := by
    have h := isOpen_notPeriod
    filter_upwards [((by fun_prop :
          Continuous fun q : Fin 3 → ℂ => (q 0, q 1)).tendsto q₀).eventually
        (h.eventually_mem (show (τ₀, u₀) ∈ _ from ⟨h₀, hu.1⟩)),
      ((by fun_prop : Continuous fun q : Fin 3 → ℂ => (q 0, q 2)).tendsto q₀).eventually
        (h.eventually_mem (show (τ₀, w₀) ∈ _ from ⟨h₀, hw₁⟩)),
      ((by fun_prop : Continuous fun q : Fin 3 → ℂ => (q 0, q 2 - q 1)).tendsto q₀).eventually
        (h.eventually_mem (show (τ₀, w₀ - u₀) ∈ _ from ⟨h₀, hw₂⟩))] with q h₁ h₂ h₃
    exact isAdmissibleTorus_three h₁.1 h₁.2 h₂.2 h₃.2
  have hinj : ∀ᶠ p : (Fin 3 → ℂ) × (Fin 3 → ℂ) in 𝓝 (q₀, q₀),
      torusClass (p.1 0) ![p.1 1, 0, p.1 2] = torusClass (p.2 0) ![p.2 1, 0, p.2 2] →
        p.2 = p.1 := by
    filter_upwards [((by fun_prop : Continuous fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) =>
        ((p.1 0, p.1 1, p.1 2), (p.2 0, p.2 1, p.2 2))).tendsto (q₀, q₀)).eventually
          (eventually_eq_of_torusClass_three h₀ hu hw₁ hw₂)] with p hp he
    obtain ⟨h1, h2, h3⟩ := by simpa only [Prod.mk.injEq] using hp he
    funext i
    fin_cases i <;> assumption
  have hne : ∀ᶠ p : (Fin 3 → ℂ) × (Fin 3 → ℂ) in 𝓝 (q₀, v₀), p.2 0 ≠ 0 →
      torusClass (p.1 0) ![p.1 1, 0, p.1 2] ≠ torusClass (p.2 1) ![p.2 2, 0, -p.2 0] := by
    filter_upwards [((by fun_prop : Continuous fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) =>
        ((p.1 0, p.1 1), (p.2 1, p.2 2))).tendsto (q₀, v₀)).eventually
          (eventually_eq_one_of_mapsPeriods h₀ hu),
      (continuous_fst.tendsto (q₀, v₀)).eventually hgood,
      ((by fun_prop : Continuous fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => (p.2 1, p.2 2)).tendsto
        (q₀, v₀)).eventually (isOpen_notPeriod.eventually_mem
          (show (τ₀, u₀) ∈ _ from ⟨h₀, hu.1⟩)),
      ((by fun_prop :
          Continuous fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => (p.2 1, p.1 2 + p.2 0)).tendsto'
        (q₀, v₀) (τ₀, w₀) (by simp [q₀, v₀])).eventually (isOpen_notPeriod.eventually_mem
          (show (τ₀, w₀) ∈ _ from ⟨h₀, hw₁⟩)),
      ((by fun_prop :
          Continuous fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => (p.2 1, p.2 2 + p.2 0)).tendsto'
        (q₀, v₀) (τ₀, u₀) (by simp [v₀])).eventually (isOpen_notPeriod.eventually_mem
          (show (τ₀, u₀) ∈ _ from ⟨h₀, hu.1⟩)),
      ((by fun_prop : Continuous fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => (p.2 1, p.2 0)).tendsto'
        (q₀, v₀) (τ₀, 0) (by simp [v₀])).eventually (eventually_eq_zero_of_isPeriod h₀)]
      with p hp h₁ h₂ hsum huv hzero hζ he
    obtain ⟨c, hc, hcj⟩ := exists_mul_of_torusClass_eq h₁
      (isAdmissibleTorus_three h₂.1 h₂.2 (fun h => hζ (hzero (by simpa using h.neg)))
        (fun h => huv.2 (by simpa [add_comm] using h.neg))) he (i := 1) rfl rfl
    obtain ⟨rfl, -⟩ := hp c hc (hcj 0)
    exact hsum.2 (by simpa using hcj 2)
  rw [nhds_prod_eq, eventually_prod_iff] at hne
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hne
  rw [nhds_prod_eq] at hinj
  obtain ⟨N₁, hN₁, N₂, hN₂, hNi⟩ := eventually_prod_iff.1 hinj
  obtain ⟨Ω, hΩsub, hΩ, hqΩ⟩ := _root_.eventually_nhds_iff.1
    ((hgood.and hP).and (hN₁.and hN₂))
  have hΩo : IsOpen ((fun q : Fin 3 → ℂ => torusClass (q 0) ![q 1, 0, q 2]) '' Ω) :=
    isOpen_image_torusClass (exists_mem_target_liftsFamilies (g := 1) (n := 3) (by norm_num)) hΩ
      (contDiff_apply ℂ ℂ (0 : Fin 3)).contDiffOn (fun j => by
        fin_cases j
        · exact (contDiff_apply ℂ ℂ (1 : Fin 3)).contDiffOn
        · exact contDiffOn_const
        · exact (contDiff_apply ℂ ℂ (2 : Fin 3)).contDiffOn)
      (fun q hq => (hΩsub q hq).1.1)
      (fun x hx y hy he => (hNi (hΩsub x hx).2.1 (hΩsub y hy).2.2 he).symm) subset_rfl hΩ
  refine ⟨_, hΩo, ⟨q₀, hqΩ, rfl⟩, ?_⟩
  filter_upwards [hQ] with v hv hv0
  rintro ⟨q, hq, he⟩
  exact hPQ (hΩsub q hq).1.2 hv hv0 he

/-- **Continuity at the collision of three points.** -/
theorem continuousAt_collision₃ (h₀ : 0 < τ₀.im) (hu : IsRigidPoint τ₀ u₀) :
    ContinuousAt (collision₃ B) ![0, τ₀, u₀] := by
  have := compactSpace_moduli 1 3
  have := t2Space 1 2
  have h12 : 2 < 2 * 1 + 2 := by norm_num
  set v₀ : Fin 3 → ℂ := ![0, τ₀, u₀] with hv₀
  set y₀ := torusClass τ₀ ![u₀, 0]
  have hval : collision₃ B v₀ = sectionSnd B y₀ := if_pos rfl
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun l hl => ?_
  rw [hval]
  have hπ : Tendsto (fun v : Fin 3 → ℂ => torusClass (v 1) ![v 2, 0]) l (𝓝 y₀) :=
    ((continuousAt_torusClass_two h₀ hu.1).tendsto.comp
      ((by fun_prop : Continuous fun v : Fin 3 → ℂ => (v 1, v 2)).tendsto' v₀ (τ₀, u₀)
        rfl)).mono_left hl
  rcases Ultrafilter.em l fun v : Fin 3 → ℂ => v 0 = 0 with hzero | hne
  · exact ((map_continuous (sectionSnd B)).tendsto y₀).comp hπ |>.congr'
      (hzero.mono fun v hv => (if_pos hv).symm)
  obtain ⟨z, -, hz⟩ := isCompact_univ.ultrafilter_le_nhds (l.map (collision₃ B)) (by simp)
  change Tendsto (collision₃ B) l (𝓝 z) at hz
  -- the parameters are admissible
  have hadm : ∀ᶠ v : Fin 3 → ℂ in (l : Filter (Fin 3 → ℂ)),
      IsAdmissibleTorus (v 1) ![v 2, 0, -v 0] := by
    filter_upwards [hne, hl ((by fun_prop : Continuous fun v : Fin 3 → ℂ => (v 1, v 2)).tendsto'
        v₀ (τ₀, u₀) rfl |>.eventually (isOpen_notPeriod.eventually_mem
          (show (τ₀, u₀) ∈ _ from ⟨h₀, hu.1⟩))),
      hl ((by fun_prop : Continuous fun v : Fin 3 → ℂ => (v 1, v 2 + v 0)).tendsto'
        v₀ (τ₀, u₀) (by simp [hv₀]) |>.eventually (isOpen_notPeriod.eventually_mem
          (show (τ₀, u₀) ∈ _ from ⟨h₀, hu.1⟩))),
      hl ((by fun_prop : Continuous fun v : Fin 3 → ℂ => (v 1, v 0)).tendsto'
        v₀ (τ₀, 0) (by simp [hv₀]) |>.eventually (eventually_eq_zero_of_isPeriod h₀))]
      with v hv h₁ h₂ h₃
    exact isAdmissibleTorus_three h₁.1 h₁.2 (fun h => hv (h₃ (by simpa using h.neg)))
      fun h => h₂.2 (by simpa [add_comm] using h.neg)
  -- the two forgetful images of the limit
  have hlast : forgetClass h12 z = y₀ := by
    refine tendsto_nhds_unique (((continuous_forgetClass_moduli h12).tendsto z).comp hz)
      (hπ.congr' ?_)
    filter_upwards [hadm, hne] with v hv hv0
    rw [comp_apply, collision₃, if_neg hv0, forgetClass_torusClass h12 hv]
    congr 1
    funext j
    fin_cases j <;> rfl
  have hmid : forgetClass h12 (relabelMap 1 (Equiv.swap 1 2) z) = y₀ := by
    refine tendsto_nhds_unique ((((continuous_forgetClass_moduli h12).comp
      (map_continuous (relabelMap 1 (Equiv.swap 1 2)))).tendsto z).comp hz) ?_
    refine ((continuousAt_torusClass_two h₀ hu.1).tendsto.comp
      (((by fun_prop : Continuous fun v : Fin 3 → ℂ => (v 1, v 2 + v 0)).tendsto' v₀ (τ₀, u₀)
        (by simp [hv₀])).mono_left hl)).congr' ?_
    filter_upwards [hadm, hne] with v hv hv0
    have hswap : IsAdmissibleTorus (v 1)
        fun j => ![v 2, 0, -v 0] ((Equiv.swap (1 : Fin 3) 2).symm j) :=
      ⟨hv.1, fun i j h => (Equiv.swap (1 : Fin 3) 2).symm.injective (hv.2 _ _ h)⟩
    simp only [comp_apply, collision₃, if_neg hv0]
    rw [relabelMap_torusClass hv, forgetClass_torusClass h12 hswap]
    refine (torusClass_eq_of_affine ?_ (mapsPeriods_one _) (-v 0) fun j => ?_).trans rfl
    · exact ⟨hv.1, fun i j h => Fin.castSucc_injective _ (hswap.2 _ _ h)⟩
    · fin_cases j <;> simp [Equiv.swap_apply_of_ne_of_ne, isPeriod_zero]
  obtain ⟨C, rfl⟩ := exists_mk_eq z
  obtain ⟨D₀, hD₀⟩ := (isAdmissibleTorus_two h₀ hu.1).exists_isPointedTorus
  have hy₀ : y₀ = StableNodalCurve.Moduli.mk D₀ := torusClass_eq hD₀
  by_cases hC : C.nodes = 0
  · exfalso
    obtain ⟨τ, hτ, a, ha1, hCt⟩ := exists_isPointedTorus_of_smooth C hC 1
    have hA := hCt.isAdmissibleTorus hτ
    have hA₂ : IsAdmissibleTorus τ (a ∘ Fin.castSucc) :=
      ⟨hτ, fun i j h => Fin.castSucc_injective _ (hA.2 _ _ h)⟩
    rw [← torusClass_eq hCt, forgetClass_torusClass h12 hA] at hlast
    obtain ⟨c, hc, hcj⟩ := exists_mul_of_torusClass_eq hA₂ (isAdmissibleTorus_two h₀ hu.1) hlast
      (i := 1) ha1 rfl
    have hper : ∀ j, IsPeriod τ₀ (c * a j - ![u₀, 0, c * a 2] j) := fun j => by
      fin_cases j
      · exact hcj 0
      · simp [ha1, isPeriod_zero]
      · simp [isPeriod_zero]
    have hw := hA.map h₀ hc hper
    obtain ⟨O, hO, hzO, hev⟩ := eventually_exists_nhds_torusClass_ne h₀ hu hw
    have hz' : StableNodalCurve.Moduli.mk C = torusClass τ₀ ![u₀, 0, c * a 2] := by
      rw [← torusClass_eq hCt]
      exact torusClass_eq_of_affine hw hc 0 fun j => by rw [add_zero]; exact hper j
    rw [hz'] at hz
    obtain ⟨v, hvO, hv0, hv⟩ := ((hz.eventually (hO.eventually_mem hzO)).and
      (hne.and (hl hev))).exists
    rw [collision₃, if_neg hv0] at hvO
    exact hv hv0 hvO
  · obtain ⟨y, hy⟩ := mk_mem_range_section_of_forgetClass_two h12 B hC (hlast.trans hy₀) hD₀.1
      (hmid.trans hy₀) hD₀.1
    change sectionSnd B y = StableNodalCurve.Moduli.mk C at hy
    rw [← hy, forgetClass_sectionSnd h12 y] at hlast
    rw [← hy, hlast] at hz
    exact hz

/-- The same at all nearby parameters. -/
theorem eventually_continuousAt_collision₃ (h₀ : 0 < τ₀.im) (hu : IsRigidPoint τ₀ u₀) :
    ∀ᶠ v in 𝓝 (![0, τ₀, u₀] : Fin 3 → ℂ), ContinuousAt (collision₃ B) v := by
  filter_upwards [((by fun_prop : Continuous fun v : Fin 3 → ℂ => (v 1, v 2)).tendsto'
      ![0, τ₀, u₀] (τ₀, u₀) rfl).eventually (eventually_isRigidPoint h₀ hu),
    ((by fun_prop : Continuous fun v : Fin 3 → ℂ => (v 1, v 2 + v 0)).tendsto'
      ![0, τ₀, u₀] (τ₀, u₀) (by simp)).eventually
        (isOpen_notPeriod.eventually_mem (show (τ₀, u₀) ∈ _ from ⟨h₀, hu.1⟩)),
    ((by fun_prop : Continuous fun v : Fin 3 → ℂ => (v 1, v 0)).tendsto'
      ![0, τ₀, u₀] (τ₀, 0) (by simp)).eventually (eventually_eq_zero_of_isPeriod h₀)]
    with v h₁ h₂ h₃
  by_cases hv : v 0 = 0
  · have : v = ![0, v 1, v 2] := by
      funext i
      fin_cases i <;> simp [hv]
    rw [this]
    exact continuousAt_collision₃ h₁.1 h₁.2
  · set Ω : Set (Fin 3 → ℂ) :=
      {w | (0 < (w 1).im ∧ ¬IsPeriod (w 1) (w 2)) ∧ (0 < (w 1).im ∧ ¬IsPeriod (w 1) (w 0)) ∧
        (0 < (w 1).im ∧ ¬IsPeriod (w 1) (w 2 + w 0))}
    have hΩ : IsOpen Ω := by
      simp only [Ω, ofPred_and]
      exact (isOpen_notPeriod.preimage (f := fun w : Fin 3 → ℂ => (w 1, w 2)) (by fun_prop)).inter
        ((isOpen_notPeriod.preimage (f := fun w : Fin 3 → ℂ => (w 1, w 0)) (by fun_prop)).inter
          (isOpen_notPeriod.preimage (f := fun w : Fin 3 → ℂ => (w 1, w 2 + w 0)) (by fun_prop)))
    have hc : ContinuousOn (fun w : Fin 3 → ℂ => torusClass (w 1) ![w 2, 0, -w 0]) Ω :=
      continuousOn_torusClass (exists_mem_target_liftsFamilies (g := 1) (n := 3) (by norm_num)) hΩ
        (contDiff_apply ℂ ℂ (1 : Fin 3)).contDiffOn (fun j => by
          fin_cases j
          · exact (contDiff_apply ℂ ℂ (2 : Fin 3)).contDiffOn
          · exact contDiffOn_const
          · exact (contDiff_apply ℂ ℂ (0 : Fin 3)).neg.contDiffOn)
        fun w hw => isAdmissibleTorus_three hw.1.1 hw.1.2
          (fun h => hw.2.1.2 (by simpa using h.neg))
          fun h => hw.2.2.2 (by simpa [add_comm] using h.neg)
    have hvΩ : v ∈ Ω :=
      ⟨⟨h₁.1, h₁.2.1⟩, ⟨h₁.1, fun h => hv (h₃ h)⟩, h₂⟩
    refine (hc.continuousAt (hΩ.mem_nhds hvΩ)).congr ?_
    filter_upwards [(continuous_apply 0).continuousAt.eventually_ne hv] with w hw
    exact (if_neg hw).symm

/-- **Continuity at the collision of two points.** -/
theorem continuousAt_collision₂ (h₀ : 0 < τ₀.im) : ContinuousAt (collision₂ B) ![0, τ₀] := by
  obtain ⟨u, hu⟩ := (dense_isRigidPoint τ₀).nonempty
  have h12 : 2 < 2 * 1 + 2 := by norm_num
  have h11 : 2 < 2 * 1 + 1 := by norm_num
  set P : StableNodalCurve.Moduli 1 3 → StableNodalCurve.Moduli 1 2 :=
    fun z => forgetClass h12 (relabelMap 1 (finRotate 3)⁻¹ z) with hPdef
  have hP : Continuous P := (continuous_forgetClass_moduli h12).comp (map_continuous _)
  have hc : ContinuousAt (fun v : Fin 2 → ℂ => P (collision₃ B ![v 0, v 1, u])) ![0, τ₀] :=
    hP.continuousAt.comp ((continuousAt_collision₃ h₀ hu).comp_of_eq
      (f := fun v : Fin 2 → ℂ => (![v 0, v 1, u] : Fin 3 → ℂ))
      (Continuous.continuousAt (by fun_prop)) rfl)
  refine hc.congr ?_
  filter_upwards [((by fun_prop : Continuous fun v : Fin 2 → ℂ => (v 1, u)).tendsto'
      ![0, τ₀] (τ₀, u) rfl).eventually
        (isOpen_notPeriod.eventually_mem (show (τ₀, u) ∈ _ from ⟨h₀, hu.1⟩)),
    ((by fun_prop : Continuous fun v : Fin 2 → ℂ => (v 1, u + v 0)).tendsto'
      ![0, τ₀] (τ₀, u) (by simp)).eventually
        (isOpen_notPeriod.eventually_mem (show (τ₀, u) ∈ _ from ⟨h₀, hu.1⟩)),
    ((by fun_prop : Continuous fun v : Fin 2 → ℂ => (v 1, v 0)).tendsto'
      ![0, τ₀] (τ₀, 0) (by simp)).eventually (eventually_eq_zero_of_isPeriod h₀)]
    with v h₁ h₂ h₃
  by_cases hv : v 0 = 0
  · have hadm := isAdmissibleTorus_two h₁.1 h₁.2
    have hswap : IsAdmissibleTorus (v 1) fun j => ![u, 0] ((Equiv.swap (0 : Fin 2) 1).symm j) :=
      ⟨h₁.1, fun i j h => (Equiv.swap (0 : Fin 2) 1).symm.injective (hadm.2 _ _ h)⟩
    simp only [hPdef, collision₃, collision₂, Matrix.cons_val_zero, hv, if_pos]
    rw [show (![(0 : ℂ), v 1, u] : Fin 3 → ℂ) 1 = v 1 from rfl,
      show (![(0 : ℂ), v 1, u] : Fin 3 → ℂ) 2 = u from rfl,
      forgetClass_relabelMap_sectionSnd h12 h11, relabelMap_torusClass hadm,
      forgetClass_torusClass h11 hswap]
    congr 2
    funext j
    fin_cases j
    simp
  · have hadm : IsAdmissibleTorus (v 1) ![u, 0, -v 0] :=
      isAdmissibleTorus_three h₁.1 h₁.2 (fun h => hv (h₃ (by simpa using h.neg)))
        fun h => h₂.2 (by simpa [add_comm] using h.neg)
    have hrot : IsAdmissibleTorus (v 1)
        fun j => ![u, 0, -v 0] (((finRotate 3)⁻¹).symm j) :=
      ⟨h₁.1, fun i j h => ((finRotate 3)⁻¹).symm.injective (hadm.2 _ _ h)⟩
    simp only [hPdef, collision₃, collision₂, Matrix.cons_val_zero, hv, ↓reduceIte]
    rw [show (![v 0, v 1, u] : Fin 3 → ℂ) 1 = v 1 from rfl,
      show (![v 0, v 1, u] : Fin 3 → ℂ) 2 = u from rfl, relabelMap_torusClass hadm,
      forgetClass_torusClass h12 hrot]
    refine torusClass_eq_of_affine (isAdmissibleTorus_two h₁.1 fun h => hv (h₃ h))
      (mapsPeriods_one _) (v 0) fun j => ?_
    fin_cases j <;> simp [isPeriod_zero, Equiv.Perm.inv_def]

/-- The same at all nearby parameters. -/
theorem eventually_continuousAt_collision₂ (h₀ : 0 < τ₀.im) :
    ∀ᶠ v in 𝓝 (![0, τ₀] : Fin 2 → ℂ), ContinuousAt (collision₂ B) v := by
  filter_upwards [((Complex.continuous_im.comp (continuous_apply 1)).tendsto'
      (![0, τ₀] : Fin 2 → ℂ) τ₀.im rfl).eventually_const_lt h₀,
    ((by fun_prop : Continuous fun v : Fin 2 → ℂ => (v 1, v 0)).tendsto'
      ![0, τ₀] (τ₀, 0) (by simp)).eventually (eventually_eq_zero_of_isPeriod h₀)]
    with v h₁ h₃
  by_cases hv : v 0 = 0
  · have : v = ![0, v 1] := by
      funext i
      fin_cases i <;> simp [hv]
    rw [this]
    exact continuousAt_collision₂ h₁
  · refine ((continuousAt_torusClass_two h₁ fun h => hv (h₃ h)).comp_of_eq
      (f := fun w : Fin 2 → ℂ => (w 1, w 0)) (Continuous.continuousAt (by fun_prop)) rfl).congr ?_
    filter_upwards [(continuous_apply 0).continuousAt.eventually_ne hv] with w hw
    exact (if_neg hw).symm

end StableMappingClass.Moduli
