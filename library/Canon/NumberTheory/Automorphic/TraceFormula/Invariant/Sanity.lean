import Canon.Lemmas.ComplementaryLemmas.TraceFormula.QuaternionOrbit
import Canon.Lemmas.ComplementaryLemmas.TraceFormula.RotationPair
import Canon.Lemmas.ComplementaryLemmas.TraceFormula.SmoothConvergence
import Canon.Lemmas.ComplementaryLemmas.TraceFormula.UnramifiedIntegral
import Canon.NumberTheory.Automorphic.TraceFormula.Invariant
import Canon.RepresentationTheory.Smooth.Tempered
import Mathlib.Analysis.Calculus.BumpFunction.Normed

noncomputable section

open MeasureTheory TensorProduct Pointwise
open scoped ContDiff Manifold Topology

namespace InvariantTraceFormulaSanity

open ComplementaryLemmas.UnramifiedIntegral (eulerFactor integral_spherical)

/-- `ℝ`, as `Multiplicative ℝ`, charted by itself. -/
instance : ChartedSpace ℝ (Multiplicative ℝ) := chartedSpaceSelf ℝ

instance : IsManifold 𝓘(ℝ, ℝ) ∞ (Multiplicative ℝ) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℝ) ∞ ℝ)

/-- Every function of `S` is `1`-finite. -/
theorem mem_kFinite_bot {X : Type*} [Group X] {S : Submodule ℂ (X → ℂ)} {f : X → ℂ}
    (hf : f ∈ S) : f ∈ S.kFinite ⊥ := by
  refine ⟨hf, Submodule.finiteDimensional_of_le (S₂ := ℂ ∙ f)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => ?_))⟩
  have h1 : (k.1 : X) = 1 := Subgroup.mem_bot.1 k.1.2
  have h2 : (k.2 : X) = 1 := Subgroup.mem_bot.1 k.2.2
  simp only [h1, h2, one_mul, mul_one, SetLike.mem_coe]
  exact Submodule.mem_span_singleton_self f

/-- `tsupport` of `p ↦ ψ p` lies over `tsupport φ` when `ψ p = 0` wherever `φ(p.1) = 0`. -/
theorem tsupport_subset_fst {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : X → ℂ) (ψ : X × Y → ℂ) (h : ∀ p, φ p.1 = 0 → ψ p = 0) :
    tsupport ψ ⊆ Prod.fst ⁻¹' tsupport φ :=
  closure_minimal (fun p hp => subset_tsupport φ fun h0 => hp (h p h0))
    ((isClosed_tsupport φ).preimage continuous_fst)

/-- A bump of radii `1/4 < 1/2` at `c`. -/
def bump (c : ℝ) : ContDiffBump c := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The bump `b` as a function on `Multiplicative ℝ`. -/
def bumpR {c : ℝ} (b : ContDiffBump c) : Multiplicative ℝ → ℂ :=
  fun x => ((b (Multiplicative.toAdd x) : ℝ) : ℂ)

/-- A bump is compactly supported. -/
theorem bumpR_hasCompactSupport {c : ℝ} (b : ContDiffBump c) : HasCompactSupport (bumpR b) :=
  b.hasCompactSupport.comp_left Complex.ofReal_zero

/-- A bump is smooth. -/
theorem bumpR_contMDiff {c : ℝ} (b : ContDiffBump c) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (bumpR b) :=
  contMDiff_iff_contDiff.2 (Complex.ofRealCLM.contDiff.comp b.contDiff)

/-- The bump of radii `1/4 < 1/2` at `c` is `1` at `c`. -/
theorem bumpR_bump_self (c : ℝ) : bumpR (bump c) (Multiplicative.ofAdd c) = 1 := by
  simp [bumpR, (bump c).one_of_mem_closedBall (Metric.mem_closedBall_self (bump c).rIn_pos.le)]

/-- The bump of radius `1/2` at `c` vanishes at distance `≥ 1/2` from `c`. -/
theorem bumpR_bump_of_le (c x : ℝ) (h : 1 / 2 ≤ |x - c|) :
    bumpR (bump c) (Multiplicative.ofAdd x) = 0 := by
  simp [bumpR, (bump c).zero_of_le_dist (by rw [Real.dist_eq]; exact h)]

/-- The unit `2 ∈ ℂˣ`. -/
def two : ℂˣ := Units.mk0 2 two_ne_zero

/-- The character `ζ₂(n) = 2ⁿ` of `Multiplicative ℤ`. -/
def ζ₂ : Multiplicative ℤ →* ℂˣ := zpowersHom ℂˣ two

/-- `G_V = ℝ × 1`. -/
abbrev GV : Type := Multiplicative ℝ × Unit

/-- `G_V = ℝ × ℤ`. -/
abbrev GV₂ : Type := Multiplicative ℝ × Multiplicative ℤ

/-- `Z = 1 × ℤ ≤ ℝ × ℤ`. -/
abbrev Z₂ : Subgroup GV₂ := (⊥ : Subgroup (Multiplicative ℝ)).prod ⊤

/-- `ζ(x, n) = 2ⁿ` on `Z = 1 × ℤ`. -/
def ζZ : Z₂ →* ℂˣ := ζ₂.comp ((MonoidHom.snd _ _).comp Z₂.subtype)

/-- `x ↦ b(x)` on `ℝ × 1`. -/
def bumpFn {c : ℝ} (b : ContDiffBump c) : GV → ℂ := fun p => bumpR b p.1

/-- `(x, n) ↦ b(x) ζ₂(n)^e` on `ℝ × ℤ`. -/
def bumpChar {c : ℝ} (b : ContDiffBump c) (e : ℤ) : GV₂ → ℂ :=
  fun p => bumpR b p.1 * ((ζ₂ p.2 ^ e : ℂˣ) : ℂ)

/-- `H_G = 1`, into `a_G = ℝ`. -/
def HG₁ {G : Type*} [Group G] : G →* Multiplicative ℝ := 1

/-- With `H_G = 1`, `G_V^Z = G_V`. -/
theorem mem_GZ {G : Type*} [Group G] [TopologicalSpace G] (Z : Subgroup G) (x : G) :
    x ∈ Z.centralHarishChandraSubgroup HG₁ :=
  show Multiplicative.toAdd (HG₁ x) ∈ Submodule.span ℝ _ by simp [HG₁]

/-- Evaluation `f ↦ f(g)` on `H(G_V, ζ_V)`. -/
def evalAt {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (𝓜 : ModelWithCorners ℝ E H) {Ginf : Type*} [Group Ginf] [TopologicalSpace Ginf]
    [ChartedSpace H Ginf] {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin]
    (Z : Subgroup (Ginf × Gfin)) (ζ : Z →* ℂˣ) (K : Subgroup (Ginf × Gfin)) (g : Ginf × Gfin) :
    Module.Dual ℂ (Z.equivariantHeckeSpace 𝓜 ζ K) :=
  (LinearMap.proj g).comp (Z.equivariantHeckeSpace 𝓜 ζ K).subtype

/-- Every bump on `ℝ × 1` lies in `H(ℝ × 1, 1)` (`Z = K = 1`). -/
theorem bumpFn_mem {c : ℝ} (b : ContDiffBump c) :
    bumpFn b ∈ (⊥ : Subgroup GV).equivariantHeckeSpace 𝓘(ℝ, ℝ) 1 ⊥ := by
  refine mem_kFinite_bot ⟨fun _ => bumpR_contMDiff b,
    ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ => rfl⟩, fun z g => ?_,
    tsupport (bumpR b) ×ˢ Set.univ, (bumpR_hasCompactSupport b).prod isCompact_univ,
    fun x hx => Set.mem_mul.2 ⟨1, Subgroup.one_mem _, x,
      ⟨tsupport_subset_fst _ _ (fun p h => h) hx, trivial⟩, one_mul x⟩⟩
  rw [Subgroup.mem_bot.1 z.2, one_mul]
  simp

/-- A function of `H(ℝ × 1, 1)` is differentiable in the archimedean variable. -/
theorem differentiableAt_of_mem {f : GV → ℂ}
    (hf : f ∈ (⊥ : Subgroup GV).equivariantHeckeSpace 𝓘(ℝ, ℝ) 1 ⊥) :
    DifferentiableAt ℝ (fun x : ℝ => f (Multiplicative.ofAdd x, ())) 0 := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun x : ℝ => f (Multiplicative.ofAdd x, ())) :=
    hf.1.1 ()
  exact (contMDiff_iff_contDiff.1 h).differentiable (by simp) 0

/-- A nonzero smooth compactly supported function on `ℝ` (a bump, `= 1` at `0`) lies in
`H(ℝ, 1)`; the locally constant reading made `H(ℝ, 1) = 0`. -/
theorem bump_mem_equivariantHeckeSpace_real :
    bumpFn (bump 0) ∈ (⊥ : Subgroup GV).equivariantHeckeSpace 𝓘(ℝ, ℝ) 1 ⊥ ∧
      bumpFn (bump 0) (Multiplicative.ofAdd 0, ()) = 1 :=
  ⟨bumpFn_mem _, bumpR_bump_self 0⟩

/-- The constant `1` on `ℝ × 1` is not compactly supported, so not in `H(ℝ, 1)`. -/
theorem one_notMem_equivariantHeckeSpace_real :
    (fun _ => (1 : ℂ)) ∉ (⊥ : Subgroup GV).equivariantHeckeSpace 𝓘(ℝ, ℝ) 1 ⊥ := by
  rintro ⟨⟨-, -, -, C, hC, hsupp⟩, -⟩
  have hC' : IsCompact ((fun p : GV => Multiplicative.toAdd p.1) '' C) :=
    hC.image (continuous_toAdd.comp continuous_fst)
  refine noncompact_univ ℝ (hC'.of_isClosed_subset isClosed_univ fun y _ => ?_)
  have hy : ((Multiplicative.ofAdd y, ()) : GV) ∈ tsupport (fun _ : GV => (1 : ℂ)) :=
    subset_tsupport _ (by simp)
  obtain ⟨a, ha, c, hc, hac⟩ := Set.mem_mul.1 (hsupp hy)
  rw [SetLike.mem_coe, Subgroup.mem_bot] at ha
  subst ha
  rw [one_mul] at hac
  exact ⟨c, hc, by rw [hac]; rfl⟩

/-- `(x, n) ↦ b(x) ζ₂(n)^e` is smooth in `x`, locally constant in `n`, `1`-finite, and compactly
supported modulo `Z = 1 × ℤ`; only the equivariance is left to check. -/
theorem bumpChar_mem_iff {c : ℝ} (b : ContDiffBump c) (e : ℤ) :
    bumpChar b e ∈ Z₂.equivariantHeckeSpace 𝓘(ℝ, ℝ) ζZ ⊥ ↔
      ∀ (z : Z₂) (g : GV₂), bumpChar b e (z * g) = ((ζZ z)⁻¹ : ℂˣ) * bumpChar b e g := by
  refine ⟨fun h => h.1.2.2.1, fun h => mem_kFinite_bot ⟨fun y => ?_, ⟨{1}, by simp [nhds_discrete],
    fun x y u hu => by rw [Set.mem_singleton_iff.1 hu, mul_one]⟩, h,
    tsupport (bumpR b) ×ˢ {1}, (bumpR_hasCompactSupport b).prod isCompact_singleton,
    fun x hx => ?_⟩⟩
  · change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun x : ℝ => ((b x : ℝ) : ℂ) * ((ζ₂ y ^ e : ℂˣ) : ℂ)
    exact contMDiff_iff_contDiff.2
      ((Complex.ofRealCLM.contDiff.comp b.contDiff).mul contDiff_const)
  · have hx1 := tsupport_subset_fst (bumpR b) (bumpChar b e)
      (fun p h => by simp [bumpChar, h]) hx
    exact Set.mem_mul.2 ⟨(1, x.2), ⟨Subgroup.one_mem _, trivial⟩, (x.1, 1), ⟨hx1, rfl⟩,
      by simp⟩

/-- `(x, n) ↦ b(x) ζ₂(n)⁻¹` is `ζ₂⁻¹`-equivariant, so lies in `H(ℝ × ℤ, ζ₂)`. -/
theorem bumpChar_inv_mem {c : ℝ} (b : ContDiffBump c) :
    bumpChar b (-1) ∈ Z₂.equivariantHeckeSpace 𝓘(ℝ, ℝ) ζZ ⊥ := by
  refine (bumpChar_mem_iff b _).2 fun z g => ?_
  have h1 : (z : GV₂).1 = 1 := Subgroup.mem_bot.1 (Subgroup.mem_prod.1 z.2).1
  simp only [bumpChar, Prod.fst_mul, Prod.snd_mul, h1, one_mul, ζZ, MonoidHom.comp_apply,
    Subgroup.coe_subtype, MonoidHom.coe_snd, map_mul, zpow_neg, zpow_one, mul_inv, Units.val_mul]
  ring

/-- Non-instance: `(x, n) ↦ b(x) ζ₂(n)` transforms by `ζ₂`, not `ζ₂⁻¹`. -/
theorem bumpChar_one_notMem :
    bumpChar (bump 0) 1 ∉ Z₂.equivariantHeckeSpace 𝓘(ℝ, ℝ) ζZ ⊥ := by
  intro h
  have := (bumpChar_mem_iff _ _).1 h ⟨(1, Multiplicative.ofAdd 1), Subgroup.one_mem _, trivial⟩
    (Multiplicative.ofAdd 0, 1)
  simp only [bumpChar, Prod.mk_mul_mk, one_mul, mul_one, zpow_one, ζZ, MonoidHom.comp_apply,
    Subgroup.coe_subtype, MonoidHom.coe_snd, map_one, Units.val_one] at this
  rw [show (Multiplicative.ofAdd (0 : ℝ)) = Multiplicative.ofAdd 0 from rfl,
    bumpR_bump_self] at this
  simp [ζ₂, two] at this
  norm_num at this

/-- With no characters (`Θ = 0`), `I` is `0`: the constant `1` is not of the form `π ↦ Θ_π(f)`. -/
theorem one_notMem_invariantHeckeSpace_zero :
    (fun _ => (1 : ℂ)) ∉
      (⊥ : Subgroup GV).invariantHeckeSpace 𝓘(ℝ, ℝ) 1 ⊥ (fun _ : Unit => 0) := by
  rintro ⟨f, hf⟩
  have := congrFun hf ()
  simp at this

/-- Two nonzero characters: `Θ_true = δ_0` and `Θ_false = 2 δ_0` (evaluations at `0 ∈ ℝ`). -/
def Θ₂ (b : Bool) : Module.Dual ℂ ((⊥ : Subgroup GV).equivariantHeckeSpace 𝓘(ℝ, ℝ) 1 ⊥) :=
  (if b then (1 : ℂ) else 2) • evalAt 𝓘(ℝ, ℝ) ⊥ 1 ⊥ (Multiplicative.ofAdd 0, ())

/-- For the characters `Θ₂`, `I = ℂ · (1, 2)`, the range of `f ↦ (f(0), 2 f(0))`. -/
theorem invariantHeckeSpace_Θ₂ :
    (⊥ : Subgroup GV).invariantHeckeSpace 𝓘(ℝ, ℝ) 1 ⊥ Θ₂ =
      LinearMap.range (LinearMap.toSpanSingleton ℂ (Bool → ℂ) fun b => if b then 1 else 2) := by
  ext v
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨(f : GV → ℂ) (Multiplicative.ofAdd 0, ()), funext fun b => ?_⟩
    cases b <;> simp [Θ₂, evalAt, mul_comm]
  · rintro ⟨a, rfl⟩
    refine ⟨a • ⟨bumpFn (bump 0), bumpFn_mem _⟩, funext fun b => ?_⟩
    have h0 : bumpR (bump 0) 1 = 1 := bumpR_bump_self 0
    cases b <;> simp [Θ₂, evalAt, bumpFn, h0, mul_comm]

/-- Membership and non-membership: `(1, 2) ∈ I`, `(1, 1) ∉ I` for the characters `Θ₂`. -/
theorem invariantHeckeSpace_Θ₂_mem :
    (fun b : Bool => if b then (1 : ℂ) else 2) ∈
        (⊥ : Subgroup GV).invariantHeckeSpace 𝓘(ℝ, ℝ) 1 ⊥ Θ₂ ∧
      (fun _ : Bool => (1 : ℂ)) ∉ (⊥ : Subgroup GV).invariantHeckeSpace 𝓘(ℝ, ℝ) 1 ⊥ Θ₂ := by
  rw [invariantHeckeSpace_Θ₂]
  refine ⟨⟨1, by simp⟩, ?_⟩
  rintro ⟨a, ha⟩
  have h1 := congrFun ha true
  have h2 := congrFun ha false
  simp at h1 h2
  rw [h1] at h2
  norm_num at h2

/-- For `Z = 1`, `G_V^Z = ker H_G = G(F_V)¹` (the source's remark). -/
theorem centralHarishChandraSubgroup_bot {G E : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup E] [Module ℝ E] (HG : G →* Multiplicative E) :
    (⊥ : Subgroup G).centralHarishChandraSubgroup HG = Subgroup.comap HG ⊥ := by
  ext x
  simp only [Subgroup.centralHarishChandraSubgroup, Subgroup.mem_comap, Subgroup.mem_bot]
  show Multiplicative.toAdd (HG x) ∈ Submodule.span ℝ _ ↔ HG x = 1
  rw [Subgroup.coe_bot, Set.image_singleton, map_one, toAdd_one,
    Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot]
  exact toAdd_eq_zero

/-- `Z_V ≤ G_V^Z`. -/
theorem le_centralHarishChandraSubgroup {G E : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup E] [Module ℝ E] (Z : Subgroup G) (HG : G →* Multiplicative E) :
    Z ≤ Z.centralHarishChandraSubgroup HG :=
  fun z hz => show Multiplicative.toAdd (HG z) ∈ Submodule.span ℝ _ from
    Submodule.subset_span ⟨z, hz, rfl⟩

/-- `G^Z = G_V` for `Z = 1 × ℤ` and `H_G = 1`. -/
abbrev GZ₂ : Subgroup GV₂ := Z₂.centralHarishChandraSubgroup HG₁

/-- `(x, n) ↦ b(x) ζ₂(n)⁻¹` on `G^Z` lies in `H(G, V, ζ₂)` (`H_G = 1`). -/
theorem bumpChar_inv_mem_central :
    (fun x : GZ₂ => bumpChar (bump 0) (-1) x) ∈
      Z₂.centralEquivariantHeckeSpace 𝓘(ℝ, ℝ) ζZ ⊥ HG₁ :=
  ⟨_, bumpChar_inv_mem _, rfl⟩

/-- Non-instance: `(x, n) ↦ b(x) ζ₂(n)` on `G^Z` is not in `H(G, V, ζ₂)`. -/
theorem bumpChar_one_notMem_central :
    (fun x : GZ₂ => bumpChar (bump 0) 1 x) ∉
      Z₂.centralEquivariantHeckeSpace 𝓘(ℝ, ℝ) ζZ ⊥ HG₁ := by
  rintro ⟨F, hF, hFeq⟩
  have hF' : F = bumpChar (bump 0) 1 := by
    funext x
    exact congrFun hFeq ⟨x, mem_GZ _ x⟩
  exact bumpChar_one_notMem (hF' ▸ hF)

section Distributions

/-- A smooth function of compact support on `G_∞` gives one on `G_∞ × 1`. -/
theorem fst_mem {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {𝓜 : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G] [ChartedSpace H G] {f : G → ℂ}
    (hf : ContMDiff 𝓜 𝓘(ℝ, ℂ) ∞ f) (hc : HasCompactSupport f) :
    (fun x => f x.1) ∈ (⊥ : Subgroup (G × Unit)).equivariantHeckeSpace 𝓜 1 ⊥ := by
  refine mem_kFinite_bot ⟨fun _ => hf, ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ => rfl⟩,
    fun z g => ?_, tsupport f ×ˢ Set.univ, hc.prod isCompact_univ, fun x hx => ?_⟩
  · rw [Subgroup.mem_bot.1 z.2, one_mul]
    simp
  · exact Set.mem_mul.2 ⟨1, Subgroup.one_mem _, x,
      ⟨tsupport_comp_subset_preimage f continuous_fst hx, trivial⟩, one_mul x⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓜 : ModelWithCorners ℝ E H) {Ginf : Type*} [Group Ginf] [TopologicalSpace Ginf]
  [ChartedSpace H Ginf] {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin]
  (Z : Subgroup (Ginf × Gfin)) (ζ : Z →* ℂˣ)

/-- The smooth functions (`K = 1`) contain the `K`-finite ones: a distribution is a linear form on
`H(G_V, ζ_V)` by restriction. -/
theorem equivariantHeckeSpace_le (K : Subgroup (Ginf × Gfin)) :
    Z.equivariantHeckeSpace 𝓜 ζ K ≤ Z.equivariantHeckeSpace 𝓜 ζ ⊥ :=
  fun _ hf => mem_kFinite_bot hf.1

/-- Every smooth function lies in a step. -/
theorem exists_mem_equivariantStep [IsTopologicalGroup Gfin] (f : Z.equivariantHeckeSpace 𝓜 ζ ⊥) :
    ∃ (C : {C : Set (Ginf × Gfin) // IsCompact C}) (U : OpenSubgroup Gfin),
      f ∈ ComplementaryLemmas.equivariantStep 𝓜 Z ζ C U := by
  obtain ⟨-, ⟨U, hU, hf⟩, -, C, hC, hfC⟩ := f.2.1
  refine ⟨⟨C, hC⟩, ⟨Subgroup.closure U, Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (Filter.mem_of_superset hU Subgroup.subset_closure)⟩, hfC, fun x y u hu => ?_⟩
  induction hu using Subgroup.closure_induction generalizing y with
  | mem u hu => exact hf x y u hu
  | one => rw [mul_one]
  | mul u v _ _ h h' => rw [← mul_assoc, h', h]
  | inv u _ h => rw [← h, inv_mul_cancel_right]

/-- The conjugates of a smooth function are smooth (`Z_V` central). -/
theorem conjTestFunction_mem [LieGroup 𝓜 ∞ Ginf] [IsTopologicalGroup Gfin]
    (hZ : Z ≤ Subgroup.center _) (y : Ginf × Gfin) {f : Ginf × Gfin → ℂ}
    (hf : f ∈ Z.equivariantHeckeSpace 𝓜 ζ ⊥) :
    TraceFormula.conjTestFunction y f ∈ Z.equivariantHeckeSpace 𝓜 ζ ⊥ := by
  have : IsTopologicalGroup Ginf := topologicalGroup_of_lieGroup 𝓜 ∞
  obtain ⟨hs, ⟨U, hU, hfU⟩, hz, C, hC, hfC⟩ := hf.1
  refine mem_kFinite_bot ⟨fun x => ?_, ⟨(fun u => y.2 * u * y.2⁻¹) ⁻¹' U, ?_, fun x x' u hu => ?_⟩,
    fun z g => ?_, (fun x => y⁻¹ * x * y) '' C, hC.image (by fun_prop), ?_⟩
  · exact (hs (y.2 * x * y.2⁻¹)).comp ((contMDiff_mul_right (I := 𝓜) (n := ∞) (a := y.1⁻¹)).comp
      (contMDiff_mul_left (I := 𝓜) (n := ∞) (a := y.1)))
  · exact (Continuous.tendsto' (by fun_prop) 1 1 (by simp)).eventually hU
  · have h := hfU (y.1 * x * y.1⁻¹) (y.2 * x' * y.2⁻¹) _ hu
    simpa [TraceFormula.conjTestFunction, Prod.mul_def, mul_assoc] using h
  · have h := hz z (y * g * y⁻¹)
    have h1 := Subgroup.mem_center_iff.1 (hZ z.2) y
    simpa only [TraceFormula.conjTestFunction, ← mul_assoc, h1] using h
  · intro x hx
    obtain ⟨z, hzZ, c, hc, h⟩ := hfC (tsupport_comp_subset_preimage f
      (by fun_prop : Continuous fun x => y * x * y⁻¹) hx)
    refine ⟨z, hzZ, _, ⟨c, hc, rfl⟩, ?_⟩
    have h1 : y⁻¹ * z = z * y⁻¹ := Subgroup.mem_center_iff.1 (hZ hzZ) y⁻¹
    change z * (y⁻¹ * c * y) = x
    change z * c = y * x * y⁻¹ at h
    rw [← mul_assoc, ← mul_assoc, ← h1, mul_assoc _ z, h]
    group

variable {𝓜 Z ζ}

/-- A linear form bounded by the supremum over a compact set, with one value on all conjugates of a
function and supported on finitely many classes modulo `Z_V`, lies in `D(G_V, ζ_V)`. -/
theorem mem_equivariantInvariantDistributions [IsManifold 𝓜 ∞ Ginf] [R1Space Ginf]
    {T : Module.Dual ℂ (Z.equivariantHeckeSpace 𝓜 ζ ⊥)} {y₀ : Gfin} {K : Set Ginf}
    (hK : IsCompact K) {C : ℝ} (hT : ∀ (f : Z.equivariantHeckeSpace 𝓜 ζ ⊥) (ε : ℝ),
      (∀ x ∈ K, ‖(f : Ginf × Gfin → ℂ) (x, y₀)‖ ≤ ε) → ‖T f‖ ≤ C * ε)
    (hinv : ∀ (y : Ginf × Gfin) (f f' : Z.equivariantHeckeSpace 𝓜 ζ ⊥),
      (f' : Ginf × Gfin → ℂ) = TraceFormula.conjTestFunction y f → T f' = T f)
    (S : Finset (Ginf × Gfin)) (hS : ∀ f : Z.equivariantHeckeSpace 𝓜 ζ ⊥,
      (∀ s ∈ S, ∀ g, g * s * g⁻¹ ∉ tsupport (f : Ginf × Gfin → ℂ)) → T f = 0) :
    T ∈ Z.equivariantInvariantDistributions 𝓜 ζ := by
  refine ⟨⟨fun ⟨D, U⟩ => ?_, hinv⟩, S, fun f hf => hS f fun s hs g hg => ?_⟩
  · exact ComplementaryLemmas.TraceFormula.continuous_of_norm_le 𝓜
      (α := ComplementaryLemmas.equivariantStep 𝓜 Z ζ D U)
      ((Submodule.subtype _).comp (Submodule.subtype _)) (T := T.comp (Submodule.subtype _)) hK
      fun f => hT f
  · exact Set.disjoint_left.1 hf hg (subset_closure (Set.mem_mul.2 ⟨1, Subgroup.one_mem _, _,
      Set.mem_biUnion hs ⟨g, rfl⟩, one_mul _⟩))

/-- The evaluation `δ_g` at a central `g` is an invariant distribution supported on `{g}`. -/
theorem evalAt_mem_equivariantInvariantDistributions [IsManifold 𝓜 ∞ Ginf] [R1Space Ginf]
    {g : Ginf × Gfin} (hg : ∀ y, y * g = g * y) :
    evalAt 𝓜 Z ζ ⊥ g ∈ Z.equivariantInvariantDistributions 𝓜 ζ := by
  refine mem_equivariantInvariantDistributions (y₀ := g.2) (isCompact_singleton (x := g.1)) (C := 1)
    (fun f ε h => (h _ rfl).trans_eq (one_mul ε).symm) (fun y f f' h => ?_) {g} fun f h => ?_
  · show (f' : Ginf × Gfin → ℂ) g = (f : Ginf × Gfin → ℂ) g
    rw [h, TraceFormula.conjTestFunction, hg, mul_inv_cancel_right]
  · show (f : Ginf × Gfin → ℂ) g = 0
    exact image_eq_zero_of_notMem_tsupport (by simpa using h g (Finset.mem_singleton_self g) 1)

end Distributions

section Quaternions

open scoped Quaternion
open Metric (sphere)

variable [MeasurableSpace (sphere (0 : ℍ[ℝ]) 1)] [BorelSpace (sphere (0 : ℍ[ℝ]) 1)]
  (μ : Measure (sphere (0 : ℍ[ℝ]) 1))

omit [MeasurableSpace (sphere (0 : ℍ[ℝ]) 1)] [BorelSpace (sphere (0 : ℍ[ℝ]) 1)] in
/-- The conjugates of `s` by the unit quaternions depend continuously on these. -/
theorem continuous_sphere_conj (s : ℍ[ℝ]ˣ) : Continuous fun g : sphere (0 : ℍ[ℝ]) 1 =>
    unitSphereToUnits ℍ[ℝ] g * s * (unitSphereToUnits ℍ[ℝ] g)⁻¹ := by
  have h : Continuous (unitSphereToUnits ℍ[ℝ]) := Units.continuous_iff.2
    ⟨continuous_subtype_val, (continuous_subtype_val.comp continuous_inv).congr fun g => by simp⟩
  fun_prop

/-- The orbital integral of `s ∈ ℍˣ`, the inner form of `GL(2, ℝ)`: the integral over the conjugates
by the unit quaternions, which are all conjugates. -/
def quaternionOrbit [IsFiniteMeasure μ] (s : ℍ[ℝ]ˣ) : Module.Dual ℂ
    ((⊥ : Subgroup (ℍ[ℝ]ˣ × Unit)).equivariantHeckeSpace 𝓘(ℝ, ℍ[ℝ]) 1 ⊥) :=
  have : ProperSpace ℍ[ℝ] := FiniteDimensional.proper_real _
  have h (f : (⊥ : Subgroup (ℍ[ℝ]ˣ × Unit)).equivariantHeckeSpace 𝓘(ℝ, ℍ[ℝ]) 1 ⊥) :
      Integrable (fun g => (f : ℍ[ℝ]ˣ × Unit → ℂ)
        (unitSphereToUnits ℍ[ℝ] g * s * (unitSphereToUnits ℍ[ℝ] g)⁻¹, ())) μ :=
    (((f.2.1.1 ()).continuous).comp (continuous_sphere_conj s)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  { toFun f := ∫ g, (f : ℍ[ℝ]ˣ × Unit → ℂ)
      (unitSphereToUnits ℍ[ℝ] g * s * (unitSphereToUnits ℍ[ℝ] g)⁻¹, ()) ∂μ
    map_add' f f' := integral_add (h f) (h f')
    map_smul' c _ := integral_const_mul c _ }

/-- **Orbital integrals are invariant distributions**: on `ℍˣ` the integral over the conjugacy class
of `s` lies in `D`. -/
theorem quaternionOrbit_mem [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (s : ℍ[ℝ]ˣ) :
    quaternionOrbit μ s ∈
      (⊥ : Subgroup (ℍ[ℝ]ˣ × Unit)).equivariantInvariantDistributions 𝓘(ℝ, ℍ[ℝ]) 1 := by
  have : ProperSpace ℍ[ℝ] := FiniteDimensional.proper_real _
  refine mem_equivariantInvariantDistributions (y₀ := ()) (C := 1)
    (isCompact_range (continuous_sphere_conj s)) (fun f ε h => ?_) (fun y f f' h => ?_) {(s, ())}
    fun f h => ?_
  · refine (norm_integral_le_of_norm_le_const (.of_forall fun g => h _ ⟨g, rfl⟩)).trans_eq ?_
    simp [mul_comm]
  · have h1 := ComplementaryLemmas.TraceFormula.integral_conj_sphere μ
      (fun x => (f : ℍ[ℝ]ˣ × Unit → ℂ) (x, ())) s y.1⁻¹
    rw [inv_inv] at h1
    refine Eq.trans (integral_congr_ae (.of_forall fun g => ?_)) h1
    exact congrFun h _
  · refine integral_eq_zero_of_ae (.of_forall fun g => ?_)
    exact image_eq_zero_of_notMem_tsupport (h _ (Finset.mem_singleton_self _)
      (unitSphereToUnits ℍ[ℝ] g, ()))

end Quaternions

section Rotations

open ComplementaryLemmas.TraceFormula (exists_bump planeEquiv rotation)

/-- **A pair of inverse rotations is not invariant**: on `GL(2, ℝ)`, the real-linear automorphisms
of `ℂ`, the form `f ↦ f(r) + f(r⁻¹)` for a rotation `r ≠ ±1` is not in `D`. It is the same at every
`K`-finite function and its `K`-finite conjugates: all smooth functions must be compared. -/
theorem notMem_of_rotation_pair {θ : ℝ} (hθ : Real.sin θ ≠ 0) (T : Module.Dual ℂ
      ((⊥ : Subgroup ((ℂ →L[ℝ] ℂ)ˣ × Unit)).equivariantHeckeSpace 𝓘(ℝ, ℂ →L[ℝ] ℂ) 1 ⊥))
    (hT : ∀ f, T f = (f : (ℂ →L[ℝ] ℂ)ˣ × Unit → ℂ) (planeEquiv (rotation θ), ()) +
      (f : (ℂ →L[ℝ] ℂ)ˣ × Unit → ℂ) ((planeEquiv (rotation θ))⁻¹, ())) :
    T ∉ (⊥ : Subgroup ((ℂ →L[ℝ] ℂ)ˣ × Unit)).equivariantInvariantDistributions
      𝓘(ℝ, ℂ →L[ℝ] ℂ) 1 := by
  rintro ⟨⟨-, h⟩, -⟩
  let Y : GL (Fin 2) ℝ := .mkOfDetNeZero !![1, 0; 0, 2] (by simp)
  set r := planeEquiv (rotation θ) with hr
  set y := planeEquiv Y with hy
  have hentry (η : ℝ) (h : rotation θ * Y = Y * rotation η) : Real.sin θ = 2 * Real.sin η := by
    have h1 := congrArg (fun A : GL (Fin 2) ℝ => A.1 1 0) h
    simpa [Y, Matrix.mul_apply, Fin.sum_univ_two, ComplementaryLemmas.TraceFormula.coe_rotation,
      Matrix.GeneralLinearGroup.mkOfDetNeZero] using h1
  have hinv : r⁻¹ = planeEquiv (rotation (-θ)) := by
    rw [ComplementaryLemmas.TraceFormula.rotation_neg, map_inv]
  have hA : r ∉ ({r⁻¹, y * r * y⁻¹, y * r⁻¹ * y⁻¹} : Set (ℂ →L[ℝ] ℂ)ˣ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, eq_mul_inv_iff_mul_eq, hinv]
    simp only [hr, hy, ← map_mul, planeEquiv.injective.eq_iff]
    refine ⟨fun h => hθ ?_, fun h => hθ ?_, fun h => hθ ?_⟩
    · have h1 := congrArg (fun A : GL (Fin 2) ℝ => A.1 1 0) h
      simp only [ComplementaryLemmas.TraceFormula.coe_rotation] at h1
      simp at h1
      linarith
    · linarith [hentry _ h]
    · linarith [hentry _ h, Real.sin_neg θ]
  obtain ⟨f, hf, hc, h1, h0⟩ := exists_bump 𝓘(ℝ, ℂ →L[ℝ] ℂ) (by simp) hA
  have hf' : ContMDiff 𝓘(ℝ, ℂ →L[ℝ] ℂ) 𝓘(ℝ, ℂ) ∞ fun x => f (y * x * y⁻¹) :=
    hf.comp ((contMDiff_mul_right (a := y⁻¹)).comp (contMDiff_mul_left (a := y)))
  have h2 := h (y, ()) ⟨_, fst_mem hf hc⟩ ⟨_, fst_mem hf' (hc.comp_homeomorph
    ((Homeomorph.mulLeft y).trans (Homeomorph.mulRight y⁻¹)))⟩ rfl
  rw [hT, hT] at h2
  simp only [h1, h0 _ (Or.inl rfl), h0 _ (Or.inr (Or.inl rfl)), h0 _ (Or.inr (Or.inr rfl))] at h2
  simp at h2

end Rotations

section Line

/-- **Lebesgue measure is not supported on finitely many classes**: on `ℝ × 1` (`Z = 1`) the
integral is not in `D`. It is not zero on a bump far from a given finite set. -/
theorem notMem_of_integral (T : Module.Dual ℂ
      ((⊥ : Subgroup GV).equivariantHeckeSpace 𝓘(ℝ, ℝ) 1 ⊥))
    (hT : ∀ f, T f = ∫ x : ℝ, (f : GV → ℂ) (Multiplicative.ofAdd x, ())) :
    T ∉ (⊥ : Subgroup GV).equivariantInvariantDistributions 𝓘(ℝ, ℝ) 1 := by
  rintro ⟨-, S, hS⟩
  have hpos (c : ℝ) : T ⟨bumpFn (bump c), bumpFn_mem _⟩ ≠ 0 := by
    rw [hT]
    exact (integral_ofReal (f := bump c)).trans_ne
      (Complex.ofReal_ne_zero.2 (bump c).integral_pos.ne')
  set c : ℝ := ∑ s ∈ S, |Multiplicative.toAdd s.1| + 1
  refine hpos c (hS _ ?_)
  have hcl : closure (((⊥ : Subgroup GV) : Set GV) *
      ⋃ s ∈ S, Set.range fun g : GV => g * s * g⁻¹) ⊆ (S : Set GV) := by
    refine closure_minimal ?_ S.finite_toSet.isClosed
    rintro _ ⟨a, ha, y, hy, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_bot] at ha
    simp only [Set.mem_iUnion, Set.mem_range] at hy
    obtain ⟨s, hs, g, rfl⟩ := hy
    simpa [ha, mul_comm g s] using hs
  refine Set.disjoint_left.2 fun x hx hxS => ?_
  have hx1 := tsupport_subset_fst (bumpR (bump c)) (bumpFn (bump c)) (fun p h => h) hx
  have hx2 : Multiplicative.toAdd x.1 ∈ Metric.closedBall c (1 / 2) := by
    have h := tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero (bump c) hx1
    rwa [(bump c).tsupport_eq] at h
  have hle : |Multiplicative.toAdd x.1| ≤ c - 1 := by
    simp only [c, add_sub_cancel_right]
    exact Finset.single_le_sum (f := fun s : GV => |Multiplicative.toAdd s.1|)
      (fun _ _ => abs_nonneg _) (hcl hxS)
  rw [Metric.mem_closedBall, Real.dist_eq] at hx2
  have h3 := abs_le.1 hx2
  have h4 := abs_le.1 hle
  linarith [h3.1, h4.2]

/-- `D` contains a normal derivative: on `ℝ × 1` (`Z = 1`) the derivative at `0`,
`f ↦ (d/dx) f(x)|_{x = 0}`, which does not vanish on `f` that merely vanish at `0`. -/
def derivAtZero : Module.Dual ℂ ((⊥ : Subgroup GV).equivariantHeckeSpace 𝓘(ℝ, ℝ) 1 ⊥) where
  toFun f := deriv (fun x : ℝ => (f : GV → ℂ) (Multiplicative.ofAdd x, ())) 0
  map_add' f g := deriv_add (differentiableAt_of_mem f.2) (differentiableAt_of_mem g.2)
  map_smul' c f := deriv_const_smul c (differentiableAt_of_mem f.2)

/-- The derivative at `0` lies in `D(ℝ × 1, 1)`, supported on the class `{0}`. -/
theorem derivAtZero_mem_distributions :
    derivAtZero ∈ (⊥ : Subgroup GV).equivariantInvariantDistributions 𝓘(ℝ, ℝ) 1 := by
  refine ⟨⟨fun ⟨C, U⟩ => ?_, fun y f f' h => ?_⟩, {1}, fun f hf => ?_⟩
  · let := ComplementaryLemmas.equivariantStepTopology 𝓘(ℝ, ℝ) (⊥ : Subgroup GV) 1 C U
    refine (ComplementaryLemmas.TraceFormula.continuous_mfderiv 𝓘(ℝ, ℝ)
      (S := ComplementaryLemmas.equivariantStep 𝓘(ℝ, ℝ) (⊥ : Subgroup GV) 1 C U)
      (g := fun f x => (f : GV → ℂ) (x, ())) (fun f => (f.1.2.1.1 ()).mdifferentiable (by simp))
      (continuous_iInf_dom (i := ()) continuous_induced_dom) 1 (1 : ℝ)).congr fun f => ?_
    show (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun x : ℝ => (f : GV → ℂ) (Multiplicative.ofAdd x, ())) 0 1 :
      ℂ) = deriv (fun x : ℝ => (f : GV → ℂ) (Multiplicative.ofAdd x, ())) 0
    exact (congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) mfderiv_eq_fderiv).trans fderiv_apply_one_eq_deriv
  · have : f' = f := Subtype.ext (funext fun x => by
      rw [h, TraceFormula.conjTestFunction, mul_comm y x, mul_inv_cancel_right])
    rw [this]
  · have h1 : (1 : GV) ∉ tsupport (f : GV → ℂ) :=
      Set.disjoint_right.1 hf (subset_closure (Set.mem_mul.2 ⟨1, Subgroup.one_mem _, 1,
        Set.mem_biUnion (Finset.mem_singleton_self 1) ⟨1, by simp⟩, one_mul 1⟩))
    rw [notMem_tsupport_iff_eventuallyEq] at h1
    have h2 : (fun x : ℝ => (f : GV → ℂ) (Multiplicative.ofAdd x, ())) =ᶠ[𝓝 0] fun _ => 0 :=
      ((continuous_ofAdd.prodMk continuous_const).tendsto' (0 : ℝ) (1 : GV) rfl).eventually h1
    show deriv _ 0 = 0
    rw [h2.deriv_eq, deriv_const]

/-- **A form that is not continuous is no distribution**: on `ℝ × 1` some linear form depends on `f`
near `0` only, but is not in `D`. -/
theorem exists_notMem_equivariantInvariantDistributions :
    ∃ T : Module.Dual ℂ ((⊥ : Subgroup GV).equivariantHeckeSpace 𝓘(ℝ, ℝ) 1 ⊥),
      (∀ f : (⊥ : Subgroup GV).equivariantHeckeSpace 𝓘(ℝ, ℝ) 1 ⊥,
        (1 : GV) ∉ tsupport (f : GV → ℂ) → T f = 0) ∧
        T ∉ (⊥ : Subgroup GV).equivariantInvariantDistributions 𝓘(ℝ, ℝ) 1 := by
  obtain ⟨L, h1, h0⟩ := ComplementaryLemmas.TraceFormula.exists_germ_form
  let Λ : (⊥ : Subgroup GV).equivariantHeckeSpace 𝓘(ℝ, ℝ) 1 ⊥ →ₗ[ℂ] (𝓝 (0 : ℝ)).Germ ℂ :=
    { toFun f := (fun x : ℝ => (f : GV → ℂ) (Multiplicative.ofAdd x, ()) : ℝ → ℂ)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let T := L ∘ₗ Λ
  refine ⟨T, fun f hf => ?_, fun ⟨⟨h, _⟩, _⟩ => ?_⟩
  · refine (congrArg L (Filter.Germ.coe_eq.2 ?_)).trans (map_zero L)
    exact ((continuous_ofAdd.prodMk continuous_const).tendsto' (0 : ℝ) (1 : GV) rfl).eventually
      (notMem_tsupport_iff_eventuallyEq.1 hf)
  -- the functions `b(x) exp(s x)` depend smoothly on `s`
  let g (s : ℝ) (x : Multiplicative ℝ) : ℂ := bumpR (bump 0) x * Complex.exp (s * x.toAdd)
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      fun z : ℝ × Multiplicative ℝ => g z.1 z.2 := by
    have h : ContDiff ℝ ∞ fun z : ℝ × ℝ => ((bump 0 z.2 : ℝ) : ℂ) * Complex.exp (z.1 * z.2) :=
      (Complex.ofRealCLM.contDiff.comp ((bump 0).contDiff.comp contDiff_snd)).mul
        (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
          (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp)
    have h1 := contMDiff_iff_contDiff.2 h
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h1
    exact h1
  have hc (s : ℝ) : HasCompactSupport (g s) := (bumpR_hasCompactSupport _).mul_right
  have hgs (s : ℝ) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (g s) :=
    hg.comp (contMDiff_const.prodMk contMDiff_id)
  let F (s : ℝ) : ComplementaryLemmas.equivariantStep 𝓘(ℝ, ℝ) (⊥ : Subgroup GV) 1
      (tsupport (bumpR (bump 0)) ×ˢ Set.univ) ⊤ :=
    ⟨⟨_, fst_mem (hgs s) (hc s)⟩, fun x hx => Set.mem_mul.2 ⟨1, Subgroup.one_mem _, x,
      ⟨tsupport_subset_fst _ _ (fun p h => by simp [g, h]) hx, trivial⟩, one_mul x⟩,
      fun _ _ _ _ => rfl⟩
  have hF : Continuous fun s => T (F s) := by
    let := ComplementaryLemmas.equivariantStepTopology 𝓘(ℝ, ℝ) (⊥ : Subgroup GV) 1
      (tsupport (bumpR (bump 0)) ×ˢ Set.univ) ⊤
    have hF : Continuous F := continuous_iInf_rng.2 fun _ => continuous_induced_rng.2
      (ComplementaryLemmas.TraceFormula.continuous_zeroForm 𝓘(ℝ, ℝ) (V := ℝ) (g := g) hg)
    exact (h (⟨_, (bumpR_hasCompactSupport (bump 0)).prod isCompact_univ⟩, ⊤)).comp hF
  have hTF (s : ℝ) : T (F s) = L (fun x : ℝ => Complex.exp (s * x) : ℝ → ℂ) := by
    refine congrArg L (Filter.Germ.coe_eq.2 ?_)
    filter_upwards [(bump 0).eventuallyEq_one] with x hx
    simp [F, g, bumpR, hx]
  have h2 := congrFun (hF.ext_on (dense_compl_singleton 0) continuous_const
    (g := fun _ => 0) fun s hs => (hTF s).trans (h0 s hs)) 0
  refine one_ne_zero (h1.symm.trans (Eq.trans ?_ ((hTF 0).symm.trans h2)))
  exact congrArg L (Filter.Germ.coe_eq.2 (.of_forall fun x => by simp))

end Line

/-- `G_V^Z = G_V = ℝ × 1` for `Z = 1`, `H_G = 1`. -/
abbrev GZ : Subgroup GV := (⊥ : Subgroup GV).centralHarishChandraSubgroup HG₁

/-- `H(ℝ × 1, V, 1)` with `Z = K = 1`, `H_G = 1`. -/
abbrev HZ : Submodule ℂ (GZ → ℂ) := (⊥ : Subgroup GV).centralEquivariantHeckeSpace 𝓘(ℝ, ℝ) 1 ⊥ HG₁

/-- The point `a ∈ ℝ` of `G_V^Z`. -/
def pt (a : ℝ) : GZ := ⟨(Multiplicative.ofAdd a, ()), mem_GZ _ _⟩

/-- The characters `Θ_true = δ_0`, `Θ_false = δ_1` on `H(ℝ × 1, V, 1)`. -/
def Θc (b : Bool) : Module.Dual ℂ HZ :=
  (LinearMap.proj (pt (if b then 0 else 1))).comp HZ.subtype

/-- `Π_t = Bool` for `t ≤ 0`, empty for `t > 0`: only `t = 0` survives `t ≥ 0`. -/
def Pt (t : ℝ) : Set Bool := if t ≤ 0 then Set.univ else ∅

/-- The bump at `a`, restricted to `G_V^Z`. -/
def fc (a : ℝ) : HZ := ⟨fun x : GZ => bumpFn (bump a) x, _, bumpFn_mem _, rfl⟩

theorem Θc_fc (b : Bool) (a : ℝ) :
    Θc b (fc a) = bumpR (bump a) (Multiplicative.ofAdd (if b then 0 else 1)) := rfl

/-- `δ_0` and `δ_1` are linearly independent on `H(ℝ × 1, V, 1)`. -/
theorem Θc_linearIndependent : LinearIndependent ℂ Θc := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h01 : bumpR (bump 0) (Multiplicative.ofAdd 1) = 0 := bumpR_bump_of_le 0 1 (by norm_num)
  have h10 : bumpR (bump 1) (Multiplicative.ofAdd 0) = 0 := bumpR_bump_of_le 1 0 (by norm_num)
  have key : ∀ a : Bool, (∑ i, g i • Θc i) (fc (if a then 0 else 1)) = g a := by
    intro a
    rw [Fintype.sum_bool]
    cases a <;> simp only [LinearMap.add_apply, LinearMap.smul_apply, Θc_fc, if_true,
      Bool.false_eq_true, if_false, bumpR_bump_self, h01, h10, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add]
  intro a
  rw [← key a, hg, LinearMap.zero_apply]

/-- The basis element at `t = 0`, `π = true` is `δ_0`: its value on the bump at `0`
is `1`. -/
theorem irreducibleCharacterBasis_apply :
    Representation.irreducibleCharacterBasis 𝓘(ℝ, ℝ) (⊥ : Subgroup GV) 1 ⊥ HG₁ Pt Θc
      ⟨⟨0, Set.mem_Ici.2 le_rfl⟩, ⟨true, by simp [Pt]⟩⟩ (fc 0) = 1 :=
  bumpR_bump_self 0

/-- The character basis is linearly independent; only `t ≥ 0` is indexed (a union over all real
`t` would repeat each `Θ_π` at every `t ≤ 0`). -/
theorem irreducibleCharacterBasis_linearIndependent :
    LinearIndependent ℂ
      (Representation.irreducibleCharacterBasis 𝓘(ℝ, ℝ) (⊥ : Subgroup GV) 1 ⊥ HG₁ Pt Θc) := by
  have hzero : ∀ p : Σ t : Set.Ici (0 : ℝ), Pt t, (p.1 : ℝ) = 0 := fun p => by
    refine le_antisymm ?_ p.1.2
    by_contra hc
    have h' := p.2.2
    simp only [Pt, if_neg hc] at h'
    exact h'
  have hinj : Function.Injective fun p : (Σ t : Set.Ici (0 : ℝ), Pt t) => (p.2 : Bool) :=
    fun p q h => Sigma.subtype_ext (Subtype.ext ((hzero p).trans (hzero q).symm)) h
  unfold Representation.irreducibleCharacterBasis
  exact Θc_linearIndependent.comp _ hinj

/-- Two nonzero characters on `H(ℝ × 1, V, 1)`: `Θ_true = δ_0` and `Θ_false = 2 δ_0`. -/
def Θc₂ (b : Bool) : Module.Dual ℂ HZ := (if b then (1 : ℂ) else 2) • Θc true

/-- For the characters `Θc₂` on `H(G, V, ζ)`, `I(G, V, ζ) = ℂ · (1, 2)`, the range of
`f ↦ (f(0), 2 f(0))`. -/
theorem centralInvariantHeckeSpace_Θc₂ :
    (⊥ : Subgroup GV).centralInvariantHeckeSpace 𝓘(ℝ, ℝ) 1 ⊥ HG₁ Θc₂ =
      LinearMap.range (LinearMap.toSpanSingleton ℂ (Bool → ℂ) fun b => if b then 1 else 2) := by
  ext v
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨(f : GZ → ℂ) (pt 0), funext fun b => ?_⟩
    cases b <;> simp [Θc₂, Θc, mul_comm]
  · rintro ⟨a, rfl⟩
    refine ⟨a • fc 0, funext fun b => ?_⟩
    have h0 := Θc_fc true 0
    rw [if_pos rfl, bumpR_bump_self] at h0
    cases b <;> simp [Θc₂, h0, mul_comm]

/-- Membership and non-membership: `(1, 2) ∈ I(G, V, ζ)`, `(1, 1) ∉ I(G, V, ζ)` for `Θc₂`. -/
theorem centralInvariantHeckeSpace_Θc₂_mem :
    (fun b : Bool => if b then (1 : ℂ) else 2) ∈
        (⊥ : Subgroup GV).centralInvariantHeckeSpace 𝓘(ℝ, ℝ) 1 ⊥ HG₁ Θc₂ ∧
      (fun _ : Bool => (1 : ℂ)) ∉
        (⊥ : Subgroup GV).centralInvariantHeckeSpace 𝓘(ℝ, ℝ) 1 ⊥ HG₁ Θc₂ := by
  rw [centralInvariantHeckeSpace_Θc₂]
  refine ⟨⟨1, by simp⟩, ?_⟩
  rintro ⟨a, ha⟩
  have h1 := congrFun ha true
  have h2 := congrFun ha false
  simp at h1 h2
  rw [h1] at h2
  norm_num at h2

/-- `L(s) = s + 3` gives `r = L(0) / L(1) = 3/4`. -/
theorem unramifiedNormalizingFactor_example :
    Representation.unramifiedNormalizingFactor (fun _ s => s + 3) (0 : Unit → ℂ) = 3 / 4 := by
  simp [Representation.unramifiedNormalizingFactor]
  norm_num

/-- `r_{Q|P}(c_λ) = 0` iff `L(0, c_λ, ρ) = 0` or `L(1, c_λ, ρ) = 0`. -/
theorem unramifiedNormalizingFactor_eq_zero_iff {ι : Type*} (L : (ι → ℂ) → ℂ → ℂ) (ν : ι → ℂ) :
    Representation.unramifiedNormalizingFactor L ν = 0 ↔ L ν 0 = 0 ∨ L ν 1 = 0 := by
  simp [Representation.unramifiedNormalizingFactor]

/-- Agreement: the factor is Langlands' factor (28.12) with the ε-factor `1`. -/
theorem unramifiedNormalizingFactor_eq_normalizingFactor {ι : Type*} (L : (ι → ℂ) → ℂ → ℂ)
    (ν : ι → ℂ) : Representation.unramifiedNormalizingFactor L ν =
      Representation.normalizingFactor L (fun _ _ => 1) ν := by
  simp [Representation.unramifiedNormalizingFactor, Representation.normalizingFactor]

/-- Real example: on `SL(2, ℚ_p)` let `φ` be the spherical function of the principal series of the
character `a ↦ ‖a‖ ^ ν`, that is `φ(b k) = ‖a‖ ^ (ν + 1)` for `b` upper triangular with the entry
`a` and `k` integral. Its intertwining integral, over the lower unipotent matrices, is the
normalizing factor. -/
theorem unramifiedNormalizingFactor_eq_integral {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]]
    [BorelSpace ℚ_[p]] (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure]
    (h1 : μ (Metric.closedBall 0 1) = 1) {ν : ℂ} (hν : 0 < ν.re)
    (φ : Matrix (Fin 2) (Fin 2) ℚ_[p] → ℂ)
    (hφ : ∀ (a b : ℚ_[p]) (k : Matrix (Fin 2) (Fin 2) ℤ_[p]), a ≠ 0 → k.det = 1 →
      φ (!![a, b; 0, a⁻¹] * k.map PadicInt.Coe.ringHom) = (‖a‖ : ℂ) ^ (ν + 1)) :
    Representation.unramifiedNormalizingFactor (eulerFactor p) (fun _ => ν) =
      ∫ x, φ !![1, 0; x, 1] ∂μ :=
  (integral_spherical h1 hν hφ).symm

/-- For `r(c_ν) = (ν + 1) / (ν + 2)`, `r_Q(Λ = 2, c_0) = r(c_0)⁻¹ r(c_1) = 4/3` (the shift
is `Λ/2`). -/
theorem unramifiedGMFamily_example :
    Representation.unramifiedGMFamily (fun (_ : Unit) ν s => ν () + s + 1) () 0 (fun _ => 2) =
      4 / 3 := by
  simp [Representation.unramifiedGMFamily, Representation.unramifiedNormalizingFactor]
  norm_num

/-- At `Λ = 0` the family is `1` (wherever `r_{Q|Q̄}(c_λ) ≠ 0`). -/
theorem unramifiedGMFamily_zero {Q ι : Type*} (L : Q → (ι → ℂ) → ℂ → ℂ) (q : Q) (ν : ι → ℂ)
    (h : Representation.unramifiedNormalizingFactor (L q) ν ≠ 0) :
    Representation.unramifiedGMFamily L q ν 0 = 1 := by
  simp [Representation.unramifiedGMFamily, h]

/-- Real example: on `SL(2, ℚ_p)` the member of the family at the opposite Borel subgroup is the
quotient of the intertwining integrals of the spherical functions `φ'` at `ν + Λ/2` and `φ` at
`ν`. -/
theorem unramifiedGMFamily_eq_integral {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]]
    [BorelSpace ℚ_[p]] (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure]
    (h1 : μ (Metric.closedBall 0 1) = 1) {ν Λ : ℂ} (hν : 0 < ν.re) (hΛ : 0 < (ν + Λ / 2).re)
    (φ φ' : Matrix (Fin 2) (Fin 2) ℚ_[p] → ℂ)
    (hφ : ∀ (a b : ℚ_[p]) (k : Matrix (Fin 2) (Fin 2) ℤ_[p]), a ≠ 0 → k.det = 1 →
      φ (!![a, b; 0, a⁻¹] * k.map PadicInt.Coe.ringHom) = (‖a‖ : ℂ) ^ (ν + 1) ∧
      φ' (!![a, b; 0, a⁻¹] * k.map PadicInt.Coe.ringHom) = (‖a‖ : ℂ) ^ (ν + Λ / 2 + 1)) :
    Representation.unramifiedGMFamily (fun _ : Unit => eulerFactor p) () (fun _ => ν)
      (fun _ => Λ) = (∫ x, φ !![1, 0; x, 1] ∂μ)⁻¹ * ∫ x, φ' !![1, 0; x, 1] ∂μ := by
  have h : (fun _ : Unit => ν) + (1 / 2 : ℂ) • (fun _ : Unit => Λ) = fun _ => ν + Λ / 2 := by
    ext
    simp [div_eq_inv_mul]
  rw [integral_spherical h1 hν fun a b k ha hk => (hφ a b k ha hk).1,
    integral_spherical h1 hΛ fun a b k ha hk => (hφ a b k ha hk).2,
    Representation.unramifiedGMFamily, h]
  rfl

/-- `(π × c)(g, h)(v ⊗ w) = π(g) v ⊗ π^V(c)(h) w`. -/
theorem unramifiedProduct_tmul {GV GW W W' : Type*} [Group GV] [Group GW] [AddCommGroup W]
    [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] (π : Representation ℂ GV W)
    (πc : Representation ℂ GW W') (g : GV) (h : GW) (v : W) (w : W') :
    Representation.unramifiedProduct π πc (g, h) (v ⊗ₜ w) = π g v ⊗ₜ πc h w := by
  simp [Representation.unramifiedProduct]

/-- Agreement: restricted to the diagonal, `π × c` is Mathlib's tensor product `π ⊗ π^V(c)`. -/
theorem unramifiedProduct_diag {G W W' : Type*} [Group G] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup W'] [Module ℂ W'] (π : Representation ℂ G W) (πc : Representation ℂ G W') :
    (Representation.unramifiedProduct π πc).comp ((MonoidHom.id G).prod (MonoidHom.id G)) =
      Representation.tprod π πc :=
  MonoidHom.ext fun _ => rfl

section WeightedOrbital

variable {G : Type*} [CommGroup G] [MeasurableSpace G] [TopologicalSpace G] [BorelSpace G]
  {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) (L : Set ι)
  (Mₗ K : Subgroup G) (U : Set ι → Subgroup G)
  (H : Mₗ →* Multiplicative (N ⧸ Submodule.span ℤ (P.coroot '' L))) {κ : Type*} [Fintype κ]
  (e : Module.Basis κ ℤ (P.leviCorootKernel L)) {A : Subgroup G} (μ : QuotientHaarData G A)

/-- Test (`G` commutative, `v_M ≡ 1`, `k ∈ K`): `r(k) = |D(k)|^{1/2} vol(A\G)`. -/
theorem unramifiedWeightedOrbitalIntegral_of_mem (hv : ∀ g, P.leviWeightFactor L Mₗ K U H e g = 1)
    (D : ℝ) {k : G} (hk : k ∈ K) :
    μ.unramifiedWeightedOrbitalIntegral P L Mₗ K U H e D k =
      ((|D| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((μ.quot.real Set.univ : ℝ) : ℂ) := by
  have h1 : ∀ q : Quotient (QuotientGroup.rightRel A), (K : Set G).indicator (1 : G → ℂ)
      (MulAut.conj q.out⁻¹ k) * ((P.leviWeightFactor L Mₗ K U H e q.out).toReal : ℂ) = 1 := by
    intro q
    rw [hv, MulAut.conj_apply, inv_inv, mul_comm q.out⁻¹ k, inv_mul_cancel_right,
      Set.indicator_of_mem hk]
    simp
  rw [QuotientHaarData.unramifiedWeightedOrbitalIntegral]
  congr 1
  refine (integral_congr_ae (μ := μ.quot) (Filter.Eventually.of_forall h1)).trans ?_
  simp [integral_const]

/-- (`G` commutative) `k ∉ K` gives `r(k) = 0`: `u_v` is the characteristic function of `K`. -/
theorem unramifiedWeightedOrbitalIntegral_of_notMem (D : ℝ) {k : G} (hk : k ∉ K) :
    μ.unramifiedWeightedOrbitalIntegral P L Mₗ K U H e D k = 0 := by
  have h0 : ∀ q : Quotient (QuotientGroup.rightRel A), (K : Set G).indicator (1 : G → ℂ)
      (MulAut.conj q.out⁻¹ k) * ((P.leviWeightFactor L Mₗ K U H e q.out).toReal : ℂ) = 0 := by
    intro q
    rw [MulAut.conj_apply, inv_inv, mul_comm q.out⁻¹ k, inv_mul_cancel_right,
      Set.indicator_of_notMem hk, zero_mul]
  rw [QuotientHaarData.unramifiedWeightedOrbitalIntegral]
  refine mul_eq_zero_of_right _ ?_
  exact (integral_congr_ae (μ := μ.quot) (Filter.Eventually.of_forall h0)).trans (integral_zero _ _)

end WeightedOrbital

/-- One Levi, `|W^M| = 1`, `|W^G| = 2`, two classes `k` with `a^ell = 1`, `r = 3`:
`a^G = (1/2)(3 + 3) = 3`. -/
theorem geometricCoefficient_example :
    TraceFormula.geometricCoefficient (κ := fun _ : Unit => Bool) (fun _ => 1) 2 (fun _ _ => 1)
      (fun _ _ => 3) = 3 := by
  simp [TraceFormula.geometricCoefficient, finsum_eq_sum_of_fintype]

/-- With the single Levi `M = G` (`|W^M| = |W^G| ≠ 0`), `a^G(γ) = Σ_k a^ell(k) r(k)`. -/
theorem geometricCoefficient_single {κ : Unit → Type*} (w : ℕ) (hw : w ≠ 0)
    (aEll r : ∀ M, κ M → ℂ) :
    TraceFormula.geometricCoefficient (fun _ => w) w aEll r = ∑ᶠ k, aEll () k * r () k := by
  simp [TraceFormula.geometricCoefficient, hw]

/-- With `ℒ = {G}`, `I^G = J` (the sum runs over `M ≠ G`). -/
theorem invariantLinearForm_unit {H : Type*} [AddCommGroup H] [Module ℂ H] {IM : Unit → Type*}
    [∀ M, AddCommGroup (IM M)] [∀ M, Module ℂ (IM M)] (wM : Unit → ℕ) (J : Module.Dual ℂ H)
    (φ : ∀ M, H →ₗ[ℂ] IM M) (Ihat : ∀ M, Module.Dual ℂ (IM M)) :
    TraceFormula.invariantLinearForm () wM J φ Ihat = J := by
  simp [TraceFormula.invariantLinearForm]

/-- `ℒ = {M, G}`, `|W^M| = 1`, `|W^G| = 2`, `J = φ_M = Î^M = id` on `ℂ`:
`I^G(1) = 1 - 1/2 = 1/2` (the correction is subtracted). -/
theorem invariantLinearForm_example :
    TraceFormula.invariantLinearForm (IM := fun _ => ℂ) true (fun b => if b then 2 else 1)
      LinearMap.id (fun _ => LinearMap.id) (fun _ => LinearMap.id) 1 = 1 / 2 := by
  rw [TraceFormula.invariantLinearForm,
    show (Finset.univ : Finset Bool).erase true = {false} by decide]
  simp
  norm_num

/-- Only `t ≥ 0` counts: a discrete set placed at `t < 0` gives no families. -/
theorem discreteUnramifiedFamilies_neg :
    TraceFormula.discreteUnramifiedFamilies (fun (_ : Unit) (c : Unit) => c)
      (fun t => if t < 0 then Set.univ else ∅) = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ ⟨t, ht, _, h⟩ => by simp [not_lt.2 ht] at h

/-- With `π × c = π c` in `ℤ` and `Π_{0,disc} = {10}`, `5 ∈ C` (`π = 2`), `3 ∉ C`. -/
theorem discreteUnramifiedFamilies_example :
    (5 : ℤ) ∈ TraceFormula.discreteUnramifiedFamilies (fun π c : ℤ => π * c)
      (fun t => if t = 0 then {10} else ∅) ∧
    (3 : ℤ) ∉ TraceFormula.discreteUnramifiedFamilies (fun π c : ℤ => π * c)
      (fun t => if t = 0 then {10} else ∅) := by
  refine ⟨⟨0, le_refl 0, 2, by simp⟩, ?_⟩
  rintro ⟨t, -, π, h⟩
  by_cases ht : t = 0 <;> simp [ht] at h
  omega

/-- With `Π_{t,disc}(M) = ∅`, `Π_t(G, V, ζ) = ∅`. -/
theorem spectralSupport_empty :
    TraceFormula.spectralSupport (X := fun _ : Unit => Unit) (Λ := fun _ => Unit)
      (fun _ => ∅) (fun _ _ _ => true) = ∅ := by
  simp [TraceFormula.spectralSupport]

/-- One `π`, all `π_λ^G = true`: `Π_t(G, V, ζ) = {true}`. -/
theorem spectralSupport_example :
    TraceFormula.spectralSupport (X := fun _ : Unit => Unit) (Λ := fun _ => Unit)
      (fun _ => Set.univ) (fun _ _ _ => true) = {true} := by
  ext b
  cases b <;> simp [TraceFormula.spectralSupport]

/-- One Levi, `|W^M| = 1`, `|W^G| = 2`, one `π`, `dλ = δ`: `dπ {true} = 1/2`. -/
theorem spectralMeasure_example :
    TraceFormula.spectralMeasure (X := fun _ : Unit => Unit) (Λ := fun _ => Unit) (fun _ => 1) 2
      (fun _ => Set.univ) (fun _ _ _ => true) (fun _ => Measure.dirac ()) {true} = 1 / 2 := by
  simp [TraceFormula.spectralMeasure]

/-- With `Π_{t,disc}(M) = ∅`, `dπ = 0`. -/
theorem spectralMeasure_empty :
    TraceFormula.spectralMeasure (X := fun _ : Unit => Unit) (Λ := fun _ => Unit) (fun _ => 1) 2
      (fun _ => ∅) (fun _ _ _ => true) (fun _ => Measure.dirac ()) = 0 := by
  simp [TraceFormula.spectralMeasure]

end InvariantTraceFormulaSanity
