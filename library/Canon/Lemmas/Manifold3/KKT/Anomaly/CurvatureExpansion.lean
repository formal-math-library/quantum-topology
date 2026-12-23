/-
The dependence of the density on screens on the curvature.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.ScreenDensity
import Canon.Manifold.SolidAngle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option

/-!
# The density of a twisted solid angle form

On base directions times screens, the form of an edge is the solid angle form of the difference of
its ends plus a multiple of the component of the curvature along the direction of the edge.  The
density on screens is then a symmetric quadratic function of the three components of the curvature
through their products on the four base directions.

## Main definitions

* `Manifold3.KKT.edgeDifference`, `Manifold3.KKT.flatEdgeForm`: the form of an edge.
* `Manifold3.KKT.curvaturePair`: the test curvatures.

## Main results

* `Manifold3.KKT.screenValue_flatEdgeForm`: the density in terms of its values on test curvatures.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Manifold3.KKT

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Type*} [AddCommGroup P] [Module ℝ P]
  {p : V × Fin 3 → V × Fin 3} {T : Finset (V × Fin 3)}

/-- The solid angle form at a point as a bilinear form. -/
def solidBilinear (y : R3) : R3 →ₗ[ℝ] R3 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Z => Manifold.solidAngleForm y ![X, Z])
    (fun X X' Z => (Manifold.solidAngleForm y).vecCons_add ![Z] X X')
    (fun c X Z => (Manifold.solidAngleForm y).vecCons_smul ![Z] c X)
    (fun X Z Z' => by
      have h := (Manifold.solidAngleForm y).map_update_add ![X, Z] 1 Z Z'
      have e : ∀ v, Function.update ![X, Z] 1 v = ![X, v] := fun v => by
        ext i; fin_cases i <;> simp
      rwa [e, e, e] at h)
    (fun c X Z => by
      have h := (Manifold.solidAngleForm y).map_update_smul ![X, Z] 1 c Z
      have e : ∀ v, Function.update ![X, Z] 1 v = ![X, v] := fun v => by
        ext i; fin_cases i <;> simp
      rwa [e, e] at h)

@[simp]
theorem solidBilinear_apply (y X Z : R3) :
    solidBilinear y X Z = Manifold.solidAngleForm y ![X, Z] := rfl

/-- The solid angle form vanishes on its point in either place. -/
theorem solidBilinear_radial (y X : R3) :
    solidBilinear y y X = 0 ∧ solidBilinear y X y = 0 := by
  have h : ∀ v : Fin 2 → R3, ∀ i : Fin 2, v i = y → Manifold.solidAngleForm y v = 0 := by
    intro v i hv
    have h0 : Manifold.spaceVolume.curryLeft y v = 0 :=
      Manifold.spaceVolume.map_eq_zero_of_eq (Matrix.vecCons y v) (i := 0) (j := i.succ)
        (by simp [hv]) (Fin.succ_ne_zero i).symm
    simp [Manifold.solidAngleForm, h0]
  exact ⟨h _ 0 rfl, h _ 1 rfl⟩

/-- The difference of the ends of the edge of a slot, the head less the tail. -/
def edgeDifference (p : V × Fin 3 → V × Fin 3) (h : V × Fin 3) : (V → R3) →ₗ[ℝ] R3 :=
  LinearMap.proj (R := ℝ) (φ := fun _ : V => R3) (p h).1 - LinearMap.proj h.1

/-- One summand of the form of an edge: the solid angle form, or a component of the curvature
times a multiple of the coordinate of the direction. -/
def edgeSummand (k : ℝ) (p : V × Fin 3 → V × Fin 3) (u : V → R3)
    (F : Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (h : V × Fin 3) :
    Option (Fin 3) → P × (V → R3) →ₗ[ℝ] P × (V → R3) →ₗ[ℝ] ℝ
  | none => (solidBilinear (edgeDifference p h u)).compl₁₂
      ((edgeDifference p h).comp (LinearMap.snd ℝ P (V → R3)))
      ((edgeDifference p h).comp (LinearMap.snd ℝ P (V → R3)))
  | some i => (k * (edgeDifference p h u i / ‖edgeDifference p h u‖)) •
      (F i).compl₁₂ (LinearMap.fst ℝ P (V → R3)) (LinearMap.fst ℝ P (V → R3))

/-- The form of an edge without connection: solid angle plus curvature. -/
def flatEdgeForm (k : ℝ) (p : V × Fin 3 → V × Fin 3) (u : V → R3)
    (F : Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (h : V × Fin 3) :
    P × (V → R3) →ₗ[ℝ] P × (V → R3) →ₗ[ℝ] ℝ :=
  ∑ c, edgeSummand k p u F h c

omit [Fintype V] [DecidableEq V] in
theorem flatEdgeForm_apply (k : ℝ) (p : V × Fin 3 → V × Fin 3) (u : V → R3)
    (F : Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (h : V × Fin 3) (X Z : P × (V → R3)) :
    flatEdgeForm k p u F h X Z =
      Manifold.solidAngleForm (edgeDifference p h u)
          ![edgeDifference p h X.2, edgeDifference p h Z.2] +
        k * ∑ i, edgeDifference p h u i / ‖edgeDifference p h u‖ * F i X.1 Z.1 := by
  simp only [flatEdgeForm, edgeSummand, Fintype.sum_option, LinearMap.add_apply,
    LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
    LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.fst_apply, solidBilinear_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]

omit [Fintype V] [DecidableEq V] in
/-- The flat forms kill the radial vector of the screen. -/
theorem killsRadial_flatEdgeForm (k : ℝ) (T : Finset (V × Fin 3)) (u : V → R3)
    (F : Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) : KillsRadial T (flatEdgeForm k p u F) u := by
  intro h _ x
  simp only [flatEdgeForm_apply, map_zero, LinearMap.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero]
  exact ⟨(solidBilinear_radial _ _).1, (solidBilinear_radial _ _).2⟩

/-- A function of curvatures and four directions that is quadratic through their products. -/
def IsCurvatureQuadratic (φ : (Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) → (Fin 4 → P) → ℝ) : Prop :=
  ∃ C : Fin 3 → Fin 3 → ℝ, ∀ F Y, φ F Y = ∑ i, ∑ j, C i j * fourValue (F i) (F j) Y

theorem isCurvatureQuadratic_zero :
    IsCurvatureQuadratic (fun (_ : Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (_ : Fin 4 → P) => (0 : ℝ)) :=
  ⟨0, fun F Y => by simp⟩

/-- Finite combinations of quadratic functions are quadratic. -/
theorem IsCurvatureQuadratic.sum {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    {φ : ι → (Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) → (Fin 4 → P) → ℝ}
    (hφ : ∀ i ∈ s, IsCurvatureQuadratic (φ i)) :
    IsCurvatureQuadratic fun F Y => ∑ i ∈ s, r i * φ i F Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCurvatureQuadratic_zero (P := P)
  | @insert a s ha ih =>
    obtain ⟨C, hC⟩ := hφ a (Finset.mem_insert_self a s)
    obtain ⟨C', hC'⟩ := ih fun i hi => hφ i (Finset.mem_insert_of_mem hi)
    refine ⟨fun i j => r a * C i j + C' i j, fun F Y => ?_⟩
    beta_reduce at hC' ⊢
    rw [Finset.sum_insert ha, hC, hC', Finset.mul_sum]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype V] [DecidableEq V] in
theorem fourValue_smul_compl (c c' : ℝ) (α α' : P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (Y : Fin 4 → P) :
    fourValue (c • α.compl₁₂ (LinearMap.fst ℝ P (V → R3)) (LinearMap.fst ℝ P (V → R3)))
        (c' • α'.compl₁₂ (LinearMap.fst ℝ P (V → R3)) (LinearMap.fst ℝ P (V → R3)))
        (baseVectors Y) = c * c' * fourValue α α' Y := by
  simp only [fourValue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [baseVectors]
  ring

variable {a : V} (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)

include hp hT

/-- One choice of summands gives a quadratic function on one slot frame. -/
theorem isCurvatureQuadratic_choice (k : ℝ) (u : V → R3) {b : V × Fin 3} (hb : b.1 ≠ a)
    (χ : T → Option (Fin 3)) :
    IsCurvatureQuadratic fun (F : Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) Y => ∑ σ : Equiv.Perm (V × Fin 3),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ h : T, edgeSummand k p u F h.1 (χ h)
        (slotFrame a (baseVectors Y) (some b) (σ h.1))
        (slotFrame a (baseVectors Y) (some b) (σ (p h.1))) := by
  classical
  set χ' : V × Fin 3 → Option (Fin 3) := fun h => if hh : h ∈ T then χ ⟨h, hh⟩ else none with hχ'
  have hprod : ∀ (F : Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (w : V × Fin 3 → P × (V → R3))
      (σ : Equiv.Perm (V × Fin 3)),
      ∏ h : T, edgeSummand k p u F h.1 (χ h) (w (σ h.1)) (w (σ (p h.1))) =
        ∏ h ∈ T, edgeSummand k p u F h (χ' h) (w (σ h)) (w (σ (p h))) := fun F w σ => by
    rw [← Finset.prod_coe_sort T]
    exact Finset.prod_congr rfl fun h _ => by simp [hχ', h.2]
  simp only [hprod]
  -- the slots of the four base directions
  set posFun : Fin 4 → V × Fin 3 := Fin.cases b fun i => (a, i) with hposFun
  have hposinj : Function.Injective posFun := by
    intro i j e
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [hposFun, Prod.ext_iff] at e ⊢ <;> try exact e
    exacts [absurd e.1 hb, absurd e.1.symm hb]
  set pos : Fin 4 ↪ V × Fin 3 := ⟨posFun, hposinj⟩ with hpos
  set B : Finset (V × Fin 3) := Finset.univ.map pos with hB
  set e : V × Fin 3 → P × (V → R3) := fun c => (0, screenVector c) with he
  have hrange : ∀ c, c ∉ Set.range pos → (c ≠ b ∧ c.1 ≠ a) := fun c hc =>
    ⟨fun h => hc ⟨0, h.symm⟩, fun h => hc ⟨c.2.succ, by simp [hpos, hposFun, ← h]⟩⟩
  have hw : ∀ (Y : Fin 4 → P) c, c ∉ Set.range pos →
      slotFrame a (baseVectors Y) (some b) c = e c := fun Y c hc => by
    obtain ⟨h1, h2⟩ := hrange c hc
    simp [slotFrame, he, h1, h2]
  have hbase : ∀ (Y : Fin 4 → P) i,
      slotFrame a (baseVectors (V := V) Y) (some b) (pos i) = baseVectors Y i := fun Y i => by
    cases i using Fin.cases with
    | zero => simp [slotFrame, hpos, hposFun]
    | succ i => simp [slotFrame, hpos, hposFun, Prod.ext_iff, Ne.symm hb]
  -- a summand is zero unless its two vectors are of its kind
  have hnone : ∀ (F : Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (Y : Fin 4 → P) h c d, χ' h = none →
      (c ∈ B ∨ d ∈ B) → edgeSummand k p u F h (χ' h) (slotFrame a (baseVectors Y) (some b) c)
        (slotFrame a (baseVectors Y) (some b) d) = 0 := by
    intro F Y h c d hh hcd
    rw [hh]
    rcases hcd with h' | h' <;> obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 h' <;>
      simp [edgeSummand, hbase, baseVectors, -solidBilinear_apply]
  have hsome : ∀ (F : Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (Y : Fin 4 → P) h c d, χ' h ≠ none →
      (c ∉ B ∨ d ∉ B) → edgeSummand k p u F h (χ' h) (slotFrame a (baseVectors Y) (some b) c)
        (slotFrame a (baseVectors Y) (some b) d) = 0 := by
    intro F Y h c d hh hcd
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hh
    have hm : ∀ x, x ∉ B → x ∉ Set.range pos := fun x hx ⟨j, hj⟩ =>
      hx (Finset.mem_map.2 ⟨j, Finset.mem_univ _, hj⟩)
    rw [hi]
    rcases hcd with h' | h' <;> simp [edgeSummand, hw Y _ (hm _ h'), he]
  set S := T.filter fun h => χ' h ≠ none with hS
  by_cases hcard : S.card = 2
  · obtain ⟨f, g, hfg, hSfg⟩ := Finset.card_eq_two.1 hcard
    have hf : f ∈ S := by simp [hSfg]
    have hg : g ∈ S := by simp [hSfg]
    obtain ⟨hfT, hfs⟩ := Finset.mem_filter.1 hf
    obtain ⟨hgT, hgs⟩ := Finset.mem_filter.1 hg
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hfs
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hgs
    set U := T \ {f, g} with hU
    have hUnone : ∀ h ∈ U, χ' h = none := fun h hh => by
      obtain ⟨hhT, hne⟩ := Finset.mem_sdiff.1 hh
      by_contra hc
      exact hne (hSfg ▸ Finset.mem_filter.2 ⟨hhT, hc⟩)
    have hfp : p f ≠ f := fun e => (hT f).1 hfT (e.symm ▸ hfT)
    have hgp : p g ≠ g := fun e => (hT g).1 hgT (e.symm ▸ hgT)
    have hgf : g ≠ p f := fun e => (hT f).1 hfT (e ▸ hgT)
    have hfg' : f ≠ p g := fun e => (hT g).1 hgT (e ▸ hfT)
    set q : Fin 4 ↪ V × Fin 3 := ⟨![f, p f, g, p g], by
      intro m n hmn
      fin_cases m <;> fin_cases n <;>
        simp [hfg, hfg.symm, hfp, hfp.symm, hgp, hgp.symm, hgf, hgf.symm, hfg', hfg'.symm,
          hp.injective.ne hfg, hp.injective.ne hfg.symm] at hmn ⊢⟩ with hq
    set cf := k * (edgeDifference p f u i / ‖edgeDifference p f u‖) with hcf
    set cg := k * (edgeDifference p g u j / ‖edgeDifference p g u‖) with hcg
    set G := splitCoefficient p U q pos
      (fun h => edgeSummand (P := P) k p u 0 h none) e with hG
    refine ⟨fun i' j' => if i' = i ∧ j' = j then cf * cg * G else 0, fun F Y => ?_⟩
    have hsplit := edgeForm_split_two hp hT (T := T) (U := U) hfg (by simp [hU]) (by simp [hU])
      (by
        ext x
        simp only [hU, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · intro hx; tauto
        · rintro (rfl | rfl | ⟨hx, -⟩) <;> assumption)
      q rfl rfl rfl rfl pos (fun h => edgeSummand k p u F h (χ' h))
      (slotFrame a (baseVectors Y) (some b)) e (hw Y) (by
        rintro h (rfl | rfl) c hc x <;> rw [hw Y c hc] <;> first
          | (rw [hi]; simp [edgeSummand, he])
          | (rw [hj]; simp [edgeSummand, he]))
    beta_reduce
    rw [hsplit]
    have hcoef : splitCoefficient p U q pos (fun h => edgeSummand k p u F h (χ' h)) e = G := by
      refine Finset.sum_congr rfl fun σ _ => congrArg (_ * ·)
        (Finset.prod_congr rfl fun h hh => ?_)
      beta_reduce
      rw [hUnone h hh]
      rfl
    have hfour : (slotFrame a (baseVectors Y) (some b) ∘ pos) = baseVectors (V := V) Y :=
      funext (hbase Y)
    rw [hcoef, hfour, hi, hj]
    simp only [edgeSummand]
    rw [fourValue_smul_compl]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp only [and_self, if_true, ← hcf, ← hcg]
      ring
    · intro x _ hx; simp [hx]
    · simp
    · intro x _ hx; simp [hx]
    · simp
  · refine ⟨0, fun F Y => ?_⟩
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_
    by_contra hne
    have hfac := fun h hh => Finset.prod_ne_zero_iff.1 hne h hh
    refine hcard ?_
    -- the slots of the curvature summands are sent onto the base slots
    have himg : (S ∪ S.image p).map σ.toEmbedding = B := by
      ext c
      simp only [Finset.mem_map, Finset.mem_union, Finset.mem_image, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hx | ⟨h, hh, rfl⟩, rfl⟩
        · by_contra hcB
          obtain ⟨hxT, hxs⟩ := Finset.mem_filter.1 hx
          exact hfac x hxT (hsome F Y x _ _ hxs (Or.inl hcB))
        · by_contra hcB
          obtain ⟨hhT, hhs⟩ := Finset.mem_filter.1 hh
          exact hfac h hhT (hsome F Y h _ _ hhs (Or.inr hcB))
      · intro hcB
        refine ⟨σ.symm c, ?_, σ.apply_symm_apply c⟩
        by_cases hxT : σ.symm c ∈ T
        · left
          refine Finset.mem_filter.2 ⟨hxT, fun hnone' => ?_⟩
          exact hfac _ hxT (hnone F Y _ _ _ hnone' (Or.inl (by simpa using hcB)))
        · right
          have hpT : p (σ.symm c) ∈ T := (hT _).2 (by rwa [hp])
          refine ⟨p (σ.symm c), Finset.mem_filter.2 ⟨hpT, fun hnone' => ?_⟩, hp _⟩
          exact hfac _ hpT (hnone F Y _ _ _ hnone' (Or.inr (by rw [hp]; simpa using hcB)))
    have hdisj : Disjoint S (S.image p) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hx'
      exact (hT h).1 (Finset.mem_filter.1 hh).1 (Finset.mem_filter.1 hx).1
    have hc := congrArg Finset.card himg
    rw [Finset.card_map, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hp.injective, hB, Finset.card_map, Finset.card_univ,
      Fintype.card_fin] at hc
    omega

/-- The density is quadratic in the curvature. -/
theorem isCurvatureQuadratic_screenValue (k : ℝ) {u : V → R3} (hua : u a = 0) (hu : u ≠ 0)
    (ρ : (V → R3) →ₗ[ℝ] ℝ) :
    IsCurvatureQuadratic fun (F : Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) Y =>
      screenValue a hp hT (flatEdgeForm k p u F) ρ Y := by
  have hφ : ∀ c ∈ Finset.univ.filter (fun c : V × Fin 3 => c.1 ≠ a),
      IsCurvatureQuadratic fun (F : Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) Y =>
        edgeForm hp hT (flatEdgeForm k p u F) (slotFrame a (baseVectors Y) (some c)) := by
    intro c hc
    obtain ⟨C, hC⟩ := IsCurvatureQuadratic.sum
      (Fintype.piFinset fun _ : T => (Finset.univ : Finset (Option (Fin 3)))) (fun _ => 1)
      fun χ _ => isCurvatureQuadratic_choice (P := P) hp hT k u (Finset.mem_filter.1 hc).2 χ
    refine ⟨C, fun F Y => ?_⟩
    rw [← hC F Y]
    simp only [one_mul]
    exact edgeForm_sum hp hT _ _
  obtain ⟨C, hC⟩ := IsCurvatureQuadratic.sum _ (fun c => ρ (screenVector c)) hφ
  refine ⟨C, fun F Y => ?_⟩
  rw [← hC F Y]
  exact screenValue_eq_sum hp hT (killsRadial_flatEdgeForm k T u F) hua hu ρ Y

omit hp hT

/-- The four coordinate directions. -/
def standardDirections : Fin 4 → Fin 4 → ℝ := fun i => Pi.single i 1

/-- The product of two coordinates. -/
def coordinatePair (i j : Fin 4) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => x i * y j) (fun x x' y => by simp [add_mul])
    (fun c x y => by simp [mul_assoc]) (fun x y y' => by simp [mul_add])
    (fun c x y => by simp [mul_left_comm])

/-- The test curvature with the first product in the component `i` and the second in `j`. -/
def curvaturePair (i j : Fin 3) : Fin 3 → (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  fun l => (if l = i then coordinatePair 0 1 else 0) + (if l = j then coordinatePair 2 3 else 0)

theorem fourValue_add_left (α α' β : P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (Y : Fin 4 → P) :
    fourValue (α + α') β Y = fourValue α β Y + fourValue α' β Y := by
  simp only [fourValue, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun π _ => by simp; ring

theorem fourValue_add_right (α β β' : P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (Y : Fin 4 → P) :
    fourValue α (β + β') Y = fourValue α β Y + fourValue α β' Y := by
  rw [fourValue_comm, fourValue_add_left, fourValue_comm α β, fourValue_comm α β']

theorem fourValue_zero_left (β : P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (Y : Fin 4 → P) :
    fourValue 0 β Y = 0 := by simp [fourValue]

theorem fourValue_zero_right (α : P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (Y : Fin 4 → P) :
    fourValue α 0 Y = 0 := by simp [fourValue]

theorem fourValue_coordinatePair :
    fourValue (coordinatePair 0 1) (coordinatePair 2 3) standardDirections = 1 ∧
      fourValue (coordinatePair 0 1) (coordinatePair 0 1) standardDirections = 0 ∧
      fourValue (coordinatePair 2 3) (coordinatePair 2 3) standardDirections = 0 := by
  have hval : ∀ (i j l m : Fin 4) (π : Equiv.Perm (Fin 4)),
      coordinatePair i j (standardDirections (π 0)) (standardDirections (π 1)) *
        coordinatePair l m (standardDirections (π 2)) (standardDirections (π 3)) =
      if π 0 = i ∧ π 1 = j ∧ π 2 = l ∧ π 3 = m then 1 else 0 := by
    intro i j l m π
    simp only [coordinatePair, standardDirections, LinearMap.mk₂_apply, Pi.single_apply,
      eq_comm (a := i), eq_comm (a := j), eq_comm (a := l), eq_comm (a := m)]
    split_ifs <;> simp_all
  have huniq : ∀ π : Equiv.Perm (Fin 4),
      (π 0 = 0 ∧ π 1 = 1 ∧ π 2 = 2 ∧ π 3 = 3) ↔ π = 1 := by decide
  have hno : ∀ (i j : Fin 4) (π : Equiv.Perm (Fin 4)),
      ¬ (π 0 = i ∧ π 1 = j ∧ π 2 = i ∧ π 3 = j) :=
    fun i j π h => absurd (π.injective (h.1.trans h.2.2.1.symm)) (by decide)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [fourValue, hval]
  · simp [huniq]
  · simp [hno]
  · simp [hno]

/-- The products of the components of a test curvature. -/
theorem fourValue_curvaturePair (i j l m : Fin 3) :
    fourValue (curvaturePair i j l) (curvaturePair i j m) standardDirections =
      (if l = i ∧ m = j then (1 : ℝ) else 0) + (if l = j ∧ m = i then 1 else 0) := by
  obtain ⟨h01, h00, h11⟩ := fourValue_coordinatePair
  have h10 : fourValue (coordinatePair 2 3) (coordinatePair 0 1) standardDirections = 1 := by
    rw [fourValue_comm, h01]
  simp only [curvaturePair, fourValue_add_left, fourValue_add_right]
  split_ifs <;> simp_all [fourValue_zero_left, fourValue_zero_right]

include hp hT

/-- The density is a combination of the products of the curvature components whose coefficients
are its values on the test curvatures. -/
theorem screenValue_flatEdgeForm (k : ℝ) {u : V → R3} (hua : u a = 0) (hu : u ≠ 0)
    (ρ : (V → R3) →ₗ[ℝ] ℝ) (F : Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (Y : Fin 4 → P) :
    screenValue a hp hT (flatEdgeForm k p u F) ρ Y =
      (1 / 2) * ∑ i, ∑ j,
        screenValue a hp hT (flatEdgeForm k p u (curvaturePair i j)) ρ standardDirections *
          fourValue (F i) (F j) Y := by
  -- the directions as the image of the coordinate ones
  set L : (Fin 4 → ℝ) →ₗ[ℝ] P := Fintype.linearCombination ℝ Y with hL
  have hLY : ∀ i, L (standardDirections i) = Y i := fun i => by
    rw [hL, Fintype.linearCombination_apply]
    simp only [standardDirections, Pi.single_apply, ite_smul, one_smul, zero_smul]
    simp
  set g : (Fin 4 → ℝ) × (V → R3) →ₗ[ℝ] P × (V → R3) := L.prodMap LinearMap.id with hg
  have hpull : screenValue a hp hT (flatEdgeForm k p u F) ρ Y =
      screenValue a hp hT (flatEdgeForm k p u fun i => (F i).compl₁₂ L L) ρ
        standardDirections := by
    refine edgeForm_congr hp hT fun h _ c d => ?_
    have hframe : ∀ c, g (frameVector a ρ standardDirections c) = frameVector a ρ Y c := fun c => by
      by_cases hc : c.1 = a <;> simp [hg, frameVector, hc, hLY, map_smul]
    rw [← hframe c, ← hframe d, flatEdgeForm_apply, flatEdgeForm_apply]
    simp [hg]
  obtain ⟨C, hC⟩ := isCurvatureQuadratic_screenValue (P := Fin 4 → ℝ) (a := a) hp hT k hua hu ρ
  beta_reduce at hC
  have hpair : ∀ i j, screenValue a hp hT (flatEdgeForm k p u (curvaturePair i j)) ρ
      standardDirections = C i j + C j i := by
    intro i j
    rw [hC]
    simp only [fourValue_curvaturePair, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
    simp [ite_and]
  rw [hpull, hC]
  have hfour : ∀ i j, fourValue ((F i).compl₁₂ L L) ((F j).compl₁₂ L L) standardDirections =
      fourValue (F i) (F j) Y := fun i j => by
    simp [fourValue, hLY]
  simp only [hfour, hpair]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => C j i * fourValue (F i) (F j) Y)]
  simp only [fun i j => fourValue_comm (F j) (F i) Y]
  ring

end Manifold3.KKT

end
