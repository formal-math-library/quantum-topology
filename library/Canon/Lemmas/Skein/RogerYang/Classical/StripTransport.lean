/-
The matrices of strips over a punctured surface.
-/
import Canon.Lemmas.Skein.FrameSign.StripFrame
import Canon.Lemmas.Skein.RogerYang.Classical.SpinGroup

/-!
# The matrices of strips over a punctured surface

A strip over the punctured surface gets a `2 × 2` matrix: the element of the group that moves the
chosen lift of the end of its core to the lift that starts at the chosen lift of its start, times
the sign of its frames, with a correction at each end that depends on the frame there alone.  The
matrices multiply along a strip, a strip run backwards has the transposed matrix, and the trace
at a closed band is the value of the knot.  So cutting the bands of a link into strips computes
its value by contracting matrices.

## Main definitions and statements

* `Skein.RogerYang.Classical.stripDeck`, `Skein.RogerYang.Classical.stripMatrix`.
* `Skein.RogerYang.Classical.stripMatrix_mul`, `stripMatrix_reverse`: the laws of the matrices.
* `Skein.RogerYang.Classical.knotValue_eq_trace_stripMatrix`: the value of a knot is the trace.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Teichmuller FundamentalGroup Skein.FrameSign
open Skein.RibbonSurgery (IsStrip)

noncomputable section

namespace Skein.RogerYang.Classical

/-- The correction of the matrix of a strip at a frame: `1` or the quarter turn, as the half turn
of the frame has the sign `1` or `-1`. -/
def halfTurn (F : Frame) : Matrix (Fin 2) (Fin 2) ℝ :=
  if halfTurnSign F = 1 then 1 else !![0, 1; -1, 0]

/-- The correction is orthogonal. -/
theorem transpose_halfTurn_mul_self (F : Frame) : (halfTurn F).transpose * halfTurn F = 1 := by
  unfold halfTurn
  split_ifs
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The correction after a half turn of the frame. -/
theorem halfTurn_rot (F : Frame) :
    halfTurn (rot F 0 2 (by decide) Real.pi) =
      (((halfTurnSign F : ℤˣ) : ℤ) : ℝ) • (halfTurn F * !![0, 1; -1, 0]) := by
  rcases Int.units_eq_one_or (halfTurnSign F) with h | h
  · simp [halfTurn, halfTurnSign_rot, h]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [halfTurn, halfTurnSign_rot, h]

/-- The inverse of a matrix of determinant `1`, conjugated by the quarter turn, is the transpose. -/
theorem quarterTurn_mul_inv_mul (g : SL(2, ℝ)) :
    !![0, 1; -1, 0] * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * !![0, -1; 1, 0] =
      (g : Matrix (Fin 2) (Fin 2) ℝ).transpose := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

variable {Sbar : Type*} {U : Type*} [TopologicalSpace U]

/-- The map `σ` chooses a lift of every point of the punctured surface. -/
def IsLiftSection (ι : U → Sbar) (p : ℍ → U) (σ : Sbar → ℍ) : Prop :=
  ∀ u, ι (p (σ (ι u))) = ι u

/-- A uniformisation has a choice of lifts. -/
theorem exists_isLiftSection {ι : U → Sbar} (hι : Function.Injective ι) {p : ℍ → U}
    {Γ : Subgroup SL(2, ℝ)} (hu : IsUniformization Γ p) :
    ∃ σ : Sbar → ℍ, IsLiftSection ι p σ := by
  obtain ⟨s, hs⟩ := hu.2.1.surjective.hasRightInverse
  exact ⟨Function.extend ι s fun _ => UpperHalfPlane.I, fun u => by
    rw [hι.extend_apply, hs u]⟩

open scoped _root_.Classical in
/-- The element that moves the chosen lift of the end of the core of a strip to the end of the
lift that starts at the chosen lift of the start, and `1` when there is none. -/
def stripDeck (ι : U → Sbar) (p : ℍ → U) (Γ : Subgroup SL(2, ℝ)) (σ : Sbar → ℍ)
    (S : ℝ × ℝ → Sbar × ℝ) (ℓ : ℝ) : SL(2, ℝ) :=
  if h : ∃ lg : C(ℝ, ℍ) × SL(2, ℝ), (∀ x ∈ Icc 0 ℓ, ι (p (lg.1 x)) = (S (x, 0)).1) ∧ lg.2 ∈ Γ ∧
      lg.1 0 = σ (S (0, 0)).1 ∧ lg.1 ℓ = lg.2 • σ (S (ℓ, 0)).1 then h.choose.2 else 1

variable [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] {ι : U → Sbar}
  {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → U} {Γ : Subgroup SL(2, ℝ)} {σ : Sbar → ℍ}

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- Two lifts of one path that agree up to an element of the group at the start agree so up to
the end. -/
theorem lift_eq_smul {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hu : IsUniformization Γ p) {l l' : C(ℝ, ℍ)}
    (h : ∀ x ∈ Icc 0 ℓ, p (l x) = p (l' x)) {g : SL(2, ℝ)} (hg : g ∈ Γ) (h0 : l' 0 = g • l 0) :
    ∀ x ∈ Icc 0 ℓ, l' x = g • l x := by
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Γ p hu.2.1 hu.2.2.1 hu.2.2.2
  let q : ℝ → ℝ := fun x => projIcc 0 ℓ hℓ x
  have hq : Continuous q := continuous_subtype_val.comp continuous_projIcc
  have hq0 : ∀ x ∈ Icc 0 ℓ, q x = x := fun x hx => congrArg Subtype.val (projIcc_of_mem hℓ hx)
  have he := cov.eq_of_comp_eq (g₁ := fun x => l' (q x)) (g₂ := fun x => g • l (q x))
    (l'.continuous.comp hq) ((continuous_const_smul g).comp (l.continuous.comp hq))
    (funext fun x => by
      simp only [Function.comp_apply]
      rw [hu.apply_smul hg, h _ (Subtype.prop _)]) 0
    (by simp only [hq0 0 ⟨le_rfl, hℓ⟩, h0])
  intro x hx
  have := congrFun he x
  rwa [hq0 x hx] at this

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- **The element of a strip from any lift of its core.** -/
theorem stripDeck_eq (hι : Function.Injective ι) (hu : IsUniformization Γ p)
    (hneg : (-1 : SL(2, ℝ)) ∉ Γ) {S : ℝ × ℝ → Sbar × ℝ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {l : C(ℝ, ℍ)}
    (hl : ∀ x ∈ Icc 0 ℓ, ι (p (l x)) = (S (x, 0)).1) {g₀ g₁ : SL(2, ℝ)} (hg₀ : g₀ ∈ Γ)
    (hg₁ : g₁ ∈ Γ) (h₀ : l 0 = g₀ • σ (S (0, 0)).1) (h₁ : l ℓ = g₁ • σ (S (ℓ, 0)).1) :
    stripDeck ι p Γ σ S ℓ = g₀⁻¹ * g₁ := by
  have hex : ∃ lg : C(ℝ, ℍ) × SL(2, ℝ), (∀ x ∈ Icc 0 ℓ, ι (p (lg.1 x)) = (S (x, 0)).1) ∧
      lg.2 ∈ Γ ∧ lg.1 0 = σ (S (0, 0)).1 ∧ lg.1 ℓ = lg.2 • σ (S (ℓ, 0)).1 := by
    refine ⟨(⟨fun x => g₀⁻¹ • l x, (continuous_const_smul _).comp l.continuous⟩, g₀⁻¹ * g₁),
      fun x hx => ?_, Γ.mul_mem (Γ.inv_mem hg₀) hg₁, ?_, ?_⟩
    · simp only [ContinuousMap.coe_mk, hu.apply_smul (Γ.inv_mem hg₀), hl x hx]
    · simp only [ContinuousMap.coe_mk, h₀, inv_smul_smul]
    · simp only [ContinuousMap.coe_mk, h₁, mul_smul]
  rw [stripDeck, dif_pos hex]
  obtain ⟨hl', hM', hs, he⟩ := hex.choose_spec
  generalize hex.choose = lM at hl' hM' hs he ⊢
  obtain ⟨l', M'⟩ := lM
  have hrel := lift_eq_smul hℓ hu (fun x hx => hι ((hl x hx).trans (hl' x hx).symm))
    (Γ.inv_mem hg₀) (by rw [hs, h₀, inv_smul_smul]) ℓ ⟨hℓ, le_rfl⟩
  have hfix : ((g₀⁻¹ * g₁)⁻¹ * M') • σ (S (ℓ, 0)).1 = σ (S (ℓ, 0)).1 := by
    rw [mul_smul, ← he, hrel, h₁, ← mul_smul g₀⁻¹, inv_smul_smul]
  rcases hu.eq_one_or_eq_neg_one (Γ.mul_mem (Γ.inv_mem (Γ.mul_mem (Γ.inv_mem hg₀) hg₁)) hM')
    hfix with h | h
  · exact (inv_mul_eq_one.1 h).symm
  · exact absurd (h ▸ Γ.mul_mem (Γ.inv_mem (Γ.mul_mem (Γ.inv_mem hg₀) hg₁)) hM') hneg

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- The core of a strip over the punctured surface has a lift from the chosen lift of its
start. -/
theorem exists_coreLift (hι : IsOpenEmbedding ι) (hu : IsUniformization Γ p)
    (hσ : IsLiftSection ι p σ) {S : ℝ × ℝ → Sbar × ℝ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hc : ContinuousOn (fun x : ℝ => (S (x, 0)).1) (Icc 0 ℓ))
    (hS : ∀ x ∈ Icc 0 ℓ, (S (x, 0)).1 ∈ range ι) :
    ∃ (l : C(ℝ, ℍ)) (g : SL(2, ℝ)), g ∈ Γ ∧ (∀ x ∈ Icc 0 ℓ, ι (p (l x)) = (S (x, 0)).1) ∧
      l 0 = σ (S (0, 0)).1 ∧ l ℓ = g • σ (S (ℓ, 0)).1 := by
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Γ p hu.2.1 hu.2.2.1 hu.2.2.2
  choose f hf using fun x : Icc (0 : ℝ) ℓ => hS x.1 x.2
  have hfc : Continuous f := by
    rw [hι.isInducing.continuous_iff]
    exact hc.domRestrict.congr fun x => (hf x).symm
  obtain ⟨u₀, hu₀⟩ : ∃ u, ι u = (S (0, 0)).1 := hS 0 ⟨le_rfl, hℓ⟩
  have hstart : p (σ (S (0, 0)).1) = f (projIcc 0 ℓ hℓ 0) := hι.injective <| by
    rw [← hu₀, hσ u₀, hu₀, hf, projIcc_left]
  obtain ⟨l, ⟨hl0, hlp⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    ⟨fun x => f (projIcc 0 ℓ hℓ x), hfc.comp continuous_projIcc⟩ 0 (σ (S (0, 0)).1) hstart
  have hl : ∀ x ∈ Icc 0 ℓ, ι (p (l x)) = (S (x, 0)).1 := fun x hx => by
    rw [show p (l x) = f (projIcc 0 ℓ hℓ x) from congrFun hlp x, hf, projIcc_of_mem hℓ hx]
  obtain ⟨u₁, hu₁⟩ : ∃ u, ι u = (S (ℓ, 0)).1 := hS ℓ ⟨hℓ, le_rfl⟩
  obtain ⟨g, hg, hge⟩ := (hu.2.2.2 (σ (S (ℓ, 0)).1) (l ℓ)).1 (hι.injective (by
    rw [hl ℓ ⟨hℓ, le_rfl⟩, ← hu₁, hσ u₁]))
  exact ⟨l, g, hg, hl, hl0, hge.symm⟩

/-- The matrix of a strip over the punctured surface: the sign of its frames times its element,
corrected at the two ends. -/
def stripMatrix (ι : U → Sbar) (j N : Sbar → EuclideanSpace ℝ (Fin 3)) (p : ℍ → U)
    (Γ : Subgroup SL(2, ℝ)) (σ : Sbar → ℍ) (S : ℝ × ℝ → Sbar × ℝ) (ℓ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let F := stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) S ℓ
  (((seg F 0 ℓ : ℤˣ) : ℤ) : ℝ) •
    (halfTurn (F 0) * (stripDeck ι p Γ σ S ℓ : Matrix (Fin 2) (Fin 2) ℝ) *
      (halfTurn (F ℓ)).transpose)

variable [IsManifold (𝓡 2) ∞ Sbar] {T : Set (Sbar × ℝ)} {S : ℝ × ℝ → Sbar × ℝ} {ℓ : ℝ}

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The strips over the punctured surface have lifts. -/
theorem exists_coreLift_of_isStrip (hι : IsOpenEmbedding ι) (hu : IsUniformization Γ p)
    (hσ : IsLiftSection ι p σ)
    (hS : IsStrip ((𝓡 2).prod 𝓘(ℝ, ℝ)) T S ℓ)
    (hU : ∀ x ∈ Icc 0 ℓ, (S (x, 0)).1 ∈ range ι) :
    ∃ (l : C(ℝ, ℍ)) (g : SL(2, ℝ)), g ∈ Γ ∧ (∀ x ∈ Icc 0 ℓ, ι (p (l x)) = (S (x, 0)).1) ∧
      l 0 = σ (S (0, 0)).1 ∧ l ℓ = g • σ (S (ℓ, 0)).1 :=
  exists_coreLift hι hu hσ hS.pos.le
    (continuous_fst.comp_continuousOn (hS.contMDiffOn.continuousOn.comp
      (by fun_prop : Continuous fun x : ℝ => (x, (0 : ℝ))).continuousOn
      fun x hx => mk_zero_mem_rect hx))
    hU

variable (hι : IsOpenEmbedding ι) (hu : IsUniformization Γ p) (hneg : (-1 : SL(2, ℝ)) ∉ Γ)
  (hσ : IsLiftSection ι p σ)
  (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
include hι hu hneg hσ

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- A strip matters on its rectangle only. -/
theorem stripMatrix_congr {S' : ℝ × ℝ → Sbar × ℝ}
    (hS : IsStrip ((𝓡 2).prod 𝓘(ℝ, ℝ)) T S ℓ) (hU : ∀ x ∈ Icc 0 ℓ, (S (x, 0)).1 ∈ range ι)
    (h : EqOn S S' (Icc 0 ℓ ×ˢ Icc (-1) 1)) :
    stripMatrix ι j N p Γ σ S ℓ = stripMatrix ι j N p Γ σ S' ℓ := by
  have hF : EqOn (stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) S ℓ)
      (stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) S' ℓ) (uIcc 0 ℓ) :=
    fun x hx => stripFrame_congr h (uIcc_of_le hS.pos.le ▸ hx)
  obtain ⟨l, g, hg, hl, h0, h1⟩ := exists_coreLift_of_isStrip hι hu hσ hS hU
  have hz : ∀ x ∈ Icc 0 ℓ, S (x, 0) = S' (x, 0) := fun x hx => h (mk_zero_mem_rect hx)
  have hd : stripDeck ι p Γ σ S ℓ = stripDeck ι p Γ σ S' ℓ := by
    rw [stripDeck_eq hι.injective hu hneg hS.pos.le hl Γ.one_mem hg (by rw [h0, one_smul]) h1,
      stripDeck_eq hι.injective hu hneg hS.pos.le (l := l) (g₀ := 1) (g₁ := g)
        (fun x hx => by rw [hl x hx, hz x hx]) Γ.one_mem hg
        (by rw [h0, one_smul, hz 0 ⟨le_rfl, hS.pos.le⟩])
        (by rw [h1, hz ℓ ⟨hS.pos.le, le_rfl⟩])]
  simp only [stripMatrix]
  rw [seg, segValue_congr hF, hd, hF left_mem_uIcc, hF right_mem_uIcc]

include hτ

/-- A strip read with a positive speed has the matrix of the strip. -/
theorem stripMatrix_scale {w ℓ' : ℝ} (hw : 0 < w) (hℓ : w * ℓ' = ℓ)
    (hS : IsStrip ((𝓡 2).prod 𝓘(ℝ, ℝ)) T S ℓ) (hU : ∀ x ∈ Icc 0 ℓ, (S (x, 0)).1 ∈ range ι) :
    stripMatrix ι j N p Γ σ (fun q => S (w * q.1, q.2)) ℓ' = stripMatrix ι j N p Γ σ S ℓ := by
  have hℓ' : 0 < ℓ' := pos_of_mul_pos_right (hℓ.symm ▸ hS.pos) hw.le
  have hmap : ∀ x ∈ Icc 0 ℓ', 0 + w * x ∈ Icc 0 ℓ := fun x hx =>
    ⟨by nlinarith [hx.1], by rw [← hℓ]; nlinarith [hx.2]⟩
  have hF : EqOn (stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N)
      (fun q => S (w * q.1, q.2)) ℓ')
      (stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) S ℓ ∘ (w * ·))
      (uIcc 0 ℓ') := fun x hx => by
    have h := stripFrame_affine hτ hS hw hℓ' hmap (uIcc_of_le hℓ'.le ▸ hx)
    simpa using h
  obtain ⟨l, g, hg, hl, h0, h1⟩ := exists_coreLift_of_isStrip hι hu hσ hS hU
  have hd : stripDeck ι p Γ σ (fun q => S (w * q.1, q.2)) ℓ' = stripDeck ι p Γ σ S ℓ := by
    rw [stripDeck_eq hι.injective hu hneg hS.pos.le hl Γ.one_mem hg (by rw [h0, one_smul]) h1,
      stripDeck_eq (σ := σ) (S := fun q => S (w * q.1, q.2)) hι.injective hu hneg hℓ'.le
        (l := l.comp ⟨fun x => w * x, by fun_prop⟩) (g₀ := 1) (g₁ := g)
        (fun x hx => hl (w * x) (by simpa using hmap x hx)) Γ.one_mem hg
        (by simp [h0]) (by simp [hℓ, h1])]
  simp only [stripMatrix]
  rw [seg, segValue_congr hF, segValue_comp ordConnected_Icc (continuousOn_stripFrame hτ hS)
      (by fun_prop) (fun x hx => by simpa using hmap x (uIcc_of_le hℓ'.le ▸ hx)), hd,
    hF left_mem_uIcc, hF right_mem_uIcc]
  simp [hℓ]

/-- A strip run backwards has the transposed matrix. -/
theorem stripMatrix_reverse
    (hS : IsStrip ((𝓡 2).prod 𝓘(ℝ, ℝ)) T S ℓ) (hU : ∀ x ∈ Icc 0 ℓ, (S (x, 0)).1 ∈ range ι) :
    stripMatrix ι j N p Γ σ (fun q => S (ℓ - q.1, q.2)) ℓ =
      (stripMatrix ι j N p Γ σ S ℓ).transpose := by
  let F := stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) S ℓ
  have hmap : ∀ x ∈ Icc 0 ℓ, ℓ + -1 * x ∈ Icc 0 ℓ := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hfun : (fun q : ℝ × ℝ => S (ℓ - q.1, q.2)) = fun q => S (ℓ + -1 * q.1, q.2) :=
    funext fun q => by rw [neg_one_mul, ← sub_eq_add_neg]
  have hFc : ContinuousOn F (Icc 0 ℓ) := continuousOn_stripFrame hτ hS
  have hF : EqOn (stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N)
      (fun q => S (ℓ - q.1, q.2)) ℓ)
      ((fun x => rot (F x) 0 2 (by decide) Real.pi) ∘ (ℓ + -1 * ·)) (uIcc 0 ℓ) := fun x hx => by
    rw [hfun]
    exact stripFrame_affine_neg hτ hS neg_one_lt_zero hS.pos hmap (uIcc_of_le hS.pos.le ▸ hx)
  have hrc : ContinuousOn (fun x => rot (F x) 0 2 (by decide) Real.pi) (Icc 0 ℓ) :=
    hFc.mul continuousOn_const
  obtain ⟨l, g, hg, hl, h0, h1⟩ := exists_coreLift_of_isStrip hι hu hσ hS hU
  have hd : stripDeck ι p Γ σ (fun q => S (ℓ - q.1, q.2)) ℓ =
      (stripDeck ι p Γ σ S ℓ)⁻¹ := by
    rw [stripDeck_eq hι.injective hu hneg hS.pos.le hl Γ.one_mem hg (by rw [h0, one_smul]) h1,
      stripDeck_eq (σ := σ) (S := fun q => S (ℓ - q.1, q.2)) hι.injective hu hneg hS.pos.le
        (l := l.comp ⟨fun x => ℓ - x, by fun_prop⟩) (g₀ := g) (g₁ := 1)
        (fun x hx => hl (ℓ - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩) hg Γ.one_mem
        (by simp [h1]) (by simp [h0]), inv_one, one_mul, mul_one]
  have hseg : seg ((fun x => rot (F x) 0 2 (by decide) Real.pi) ∘ (ℓ + -1 * ·)) 0 ℓ =
      seg F 0 ℓ * halfTurnSign (F 0) * halfTurnSign (F ℓ) := by
    rw [seg, segValue_comp ordConnected_Icc hrc (by fun_prop)
      (fun x hx => hmap x (uIcc_of_le hS.pos.le ▸ hx))]
    rw [show ℓ + -1 * 0 = ℓ by ring, show ℓ + -1 * ℓ = 0 by ring, ← seg, seg_symm]
    exact seg_rot_right (uIcc_of_le hS.pos.le ▸ hFc) 0 2 _ Real.pi
  simp only [stripMatrix]
  rw [seg, segValue_congr hF, ← seg, hseg, hd, hF left_mem_uIcc, hF right_mem_uIcc]
  simp only [Function.comp_apply]
  rw [show ℓ + -1 * 0 = ℓ by ring, show ℓ + -1 * ℓ = 0 by ring, halfTurn_rot, halfTurn_rot]
  have key := quarterTurn_mul_inv_mul (stripDeck ι p Γ σ S ℓ)
  have het : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).transpose = !![0, -1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, smul_smul,
    Matrix.smul_mul, Matrix.mul_smul, het, F]
  rw [← key]
  simp only [Matrix.mul_assoc]
  congr 1
  generalize seg (stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) S ℓ) 0 ℓ = e
  generalize halfTurnSign (stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (thickenedParallelization (𝓡 2) j N) S ℓ 0) = a
  generalize halfTurnSign (stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (thickenedParallelization (𝓡 2) j N) S ℓ ℓ) = b
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp

/-- The matrices multiply along a strip. -/
theorem stripMatrix_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hS : IsStrip ((𝓡 2).prod 𝓘(ℝ, ℝ)) T S (a + b))
    (hU : ∀ x ∈ Icc 0 (a + b), (S (x, 0)).1 ∈ range ι) :
    stripMatrix ι j N p Γ σ S (a + b) =
      stripMatrix ι j N p Γ σ S a * stripMatrix ι j N p Γ σ (fun q => S (a + q.1, q.2)) b := by
  let F := stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) S (a + b)
  have hFc : ContinuousOn F (Icc 0 (a + b)) := continuousOn_stripFrame hτ hS
  have hab : (0 : ℝ) ≤ a + b := hS.pos.le
  have hF₁ : EqOn (stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) S a) F
      (uIcc 0 a) := fun x hx => by
    have hx' : x ∈ Icc 0 a := uIcc_of_le ha.le ▸ hx
    have h := stripFrame_affine hτ hS one_pos ha
      (c := 0) (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) hx'
    simp only [zero_add, one_mul] at h
    exact h
  have hF₂ : EqOn (stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N)
      (fun q => S (a + q.1, q.2)) b) (F ∘ (a + ·)) (uIcc 0 b) := fun x hx => by
    have hx' : x ∈ Icc 0 b := uIcc_of_le hb.le ▸ hx
    have h := stripFrame_affine hτ hS one_pos hb
      (c := a) (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) hx'
    simp only [one_mul] at h
    exact h
  obtain ⟨l, g, hg, hl, h0, h1⟩ := exists_coreLift_of_isStrip hι hu hσ hS hU
  have haI : a ∈ Icc 0 (a + b) := ⟨ha.le, by linarith⟩
  obtain ⟨u, hu'⟩ : (S (a, 0)).1 ∈ range ι := hU a haI
  obtain ⟨g', hg', hge⟩ := (hu.2.2.2 (σ (S (a, 0)).1) (l a)).1 (hι.injective (by
    rw [hl a haI, ← hu', hσ u]))
  have hd₁ : stripDeck ι p Γ σ S a = g' := by
    rw [stripDeck_eq hι.injective hu hneg ha.le
      (fun x hx => hl x ⟨hx.1, by linarith [hx.2]⟩) Γ.one_mem hg' (by rw [h0, one_smul])
      hge.symm, inv_one, one_mul]
  have hd₂ : stripDeck ι p Γ σ (fun q => S (a + q.1, q.2)) b = g'⁻¹ * g := by
    refine stripDeck_eq (σ := σ) (S := fun q => S (a + q.1, q.2)) hι.injective hu hneg hb.le
      (l := l.comp ⟨fun x => a + x, by fun_prop⟩)
      (fun x hx => hl (a + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩) hg' hg ?_ ?_
    · simp [hge]
    · simp [h1]
  have hd : stripDeck ι p Γ σ S (a + b) = g := by
    rw [stripDeck_eq hι.injective hu hneg hab hl Γ.one_mem hg (by rw [h0, one_smul]) h1,
      inv_one, one_mul]
  simp only [stripMatrix, seg]
  rw [segValue_congr hF₁, segValue_congr hF₂, segValue_comp ordConnected_Icc hFc
      (by fun_prop) (fun x hx => ⟨by linarith [(uIcc_of_le hb.le ▸ hx : x ∈ Icc 0 b).1],
        by linarith [(uIcc_of_le hb.le ▸ hx : x ∈ Icc 0 b).2]⟩),
    hd, hd₁, hd₂, hF₁ left_mem_uIcc, hF₁ right_mem_uIcc, hF₂ left_mem_uIcc, hF₂ right_mem_uIcc]
  simp only [Function.comp_apply, add_zero]
  rw [← segValue_mul_segValue ordConnected_Icc hFc (left_mem_Icc.2 hab) haI (right_mem_Icc.2 hab)]
  simp only [Units.val_mul, Int.cast_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  · exact mul_comm _ _
  rw [Matrix.mul_assoc (halfTurn (F 0) * _), ← Matrix.mul_assoc (halfTurn (F a)).transpose,
    ← Matrix.mul_assoc (halfTurn (F a)).transpose, transpose_halfTurn_mul_self, Matrix.one_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc (halfTurn (F 0)) (g' : Matrix (Fin 2) (Fin 2) ℝ),
    ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left, Matrix.mul_assoc]

omit [IsManifold (𝓡 2) ∞ Sbar] hτ in
/-- **The value of a knot is the trace of the matrix of its band.** -/
theorem knotValue_eq_trace_stripMatrix (hΓ : IsSpinGroup ι j N p Γ) {n : ℕ}
    {c : Fin n → ℝ × ℝ → Sbar × ℝ} (hc : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) c)
    (hV : ∀ i s, (c i (s, 0)).1 ∈ range ι) (i : Fin n) :
    knotValue ι j N p Γ (c i) = (((stripMatrix ι j N p Γ σ (c i) 1).trace : ℝ) : ℂ) := by
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Γ p hu.2.1 hu.2.2.1 hu.2.2.2
  choose f hf using hV i
  have hfc : Continuous f := by
    rw [hι.isInducing.continuous_iff]
    exact (continuous_fst.comp ((hc.1 i).continuous.comp
      (by fun_prop : Continuous fun s : ℝ => (s, (0 : ℝ))))).congr fun s => (hf s).symm
  have hstart : p (σ (c i (0, 0)).1) = f 0 := hι.injective <| by rw [← hf, hσ (f 0)]
  obtain ⟨l, ⟨hl0, hlp⟩, -⟩ :=
    cov.existsUnique_continuousMap_lifts ⟨f, hfc⟩ 0 (σ (c i (0, 0)).1) hstart
  have hl : ∀ s, ι (p (l s)) = (c i (s, 0)).1 := fun s => by
    rw [show p (l s) = f s from congrFun hlp s, hf]
  have hper : c i (1, 0) = c i (0, 0) := by simpa using hc.2.1 i 0 0
  obtain ⟨M, hM, hMl⟩ := (hu.2.2.2 (l 0) (l 1)).1 (hι.injective (by rw [hl, hl, hper]))
  have hd : stripDeck ι p Γ σ (c i) 1 = M := by
    rw [stripDeck_eq hι.injective hu hneg zero_le_one (fun x _ => hl x) Γ.one_mem hM
      (by rw [hl0, one_smul]) (by rw [← hMl, hl0, hper]), inv_one, one_mul]
  have hF : ∀ x ∈ Icc (0 : ℝ) 1,
      stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) (c i) 1 x =
        bandFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) (c i) (x, 0) :=
    fun x hx => stripFrame_eq_bandFrame one_pos hx ((hc.1 i).mdifferentiableAt (by simp))
  have hend : bandFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) (c i) (1, 0) =
      bandFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) (c i) (0, 0) := by
    simpa using bandFrame_add_one (τ := thickenedParallelization (𝓡 2) j N) (hc.1 i) (hc.2.1 i) 0 0
  rw [knotValue_eq hΓ hι.injective hl hM hMl]
  simp only [stripMatrix]
  rw [seg, segValue_congr (fun x hx => hF x (uIcc_of_le (zero_le_one' ℝ) ▸ hx)), hd,
    hF 0 ⟨le_rfl, zero_le_one⟩, hF 1 ⟨zero_le_one, le_rfl⟩, hend, Matrix.trace_smul,
    Matrix.trace_mul_cycle, transpose_halfTurn_mul_self, Matrix.one_mul, Matrix.trace_fin_two,
    smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_intCast]
  rfl

end Skein.RogerYang.Classical

end
