/-
The four-torus as a cobordism between spaces with no points.
-/
import Canon.Lemmas.GaugeAnalysis.WebCobordismIndex.Unique
import Canon.Lemmas.Supplements.Cobordisms.BallCobordism
import Canon.Lemmas.Supplements.Cobordisms.SplitTorus

/-!
# The four-torus as a cobordism

The flat four-torus is a cobordism from the space with no points to itself.  At the product
connection the linearised equation has twelve constant solutions and twelve constant obstructions,
so this instanton has index zero and is not regular.

## Main definitions

* `Supplements.ClosedCobordism`: the cobordisms from the space with no points to itself.
* `Supplements.torusCobordism`: the cobordism.

## Main results

* `Supplements.hasIndex_torusCobordism_iff`: the index of the product connection is zero.
* `Supplements.not_isRegular_torusCobordism`: it is not regular.
-/

open scoped Manifold ContDiff Matrix
open Set InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel InstantonWeb.EmptyModel
open FarTopology.Excision.FourTorus (sdMatrix)
open GaugeAnalysis.WebCobordismIndex

noncomputable section

namespace Supplements

open SplitTorus

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {S₄ U₄ w₄ : Set W}

/-- The sign of an arrangement of the four coordinates, zero if one is repeated. -/
def coordSign (a b c d : Fin 4) : ℝ :=
  (((b : ℕ) : ℝ) - (a : ℕ)) * (((c : ℕ) : ℝ) - (a : ℕ)) * (((d : ℕ) : ℝ) - (a : ℕ)) *
    (((c : ℕ) : ℝ) - (b : ℕ)) * (((d : ℕ) : ℝ) - (b : ℕ)) * (((d : ℕ) : ℝ) - (c : ℕ)) / 12

/-- The self-dual part of a 2-form on a 4-dimensional bifold. -/
def selfDualForm {A : BifoldAtlas 4 I W S₄} (g : BifoldMetric A) (v : FrameTwoForm A) :
    FrameTwoForm A := fun i z μ ν =>
  (2 : ℝ)⁻¹ • (v i z μ ν + (2 * √(g.1 i z).det)⁻¹ • ∑ α, ∑ β, ∑ γ, ∑ δ,
    (g.1 i z μ α * g.1 i z ν β * coordSign α β γ δ) • v i z γ δ)

variable (I) in
/-- A cobordism from the space with no points to itself: a closed oriented bifold with a metric. -/
structure ClosedCobordism (S₄ U₄ w₄ : Set W) where
  /-- The bifold structure. -/
  atlas : BifoldAtlas 4 I W S₄
  isOriented : atlas.IsOriented
  /-- The metric. -/
  metric : BifoldMetric atlas
  isCompact : IsCompact (univ : Set W)

namespace ClosedCobordism

variable (X : ClosedCobordism I S₄ U₄ w₄)

/-- A connection with its limits, which are connections on the space with no points. -/
abbrev Triple : Type _ :=
  MarkedConnection X.atlas U₄ w₄ × MarkedConnection baseAtlas univ ∅ ×
    MarkedConnection baseAtlas univ ∅

/-- The connection is anti-self-dual. As there are no ends, it has all limits. -/
def IsInstanton (T : X.Triple) : Prop :=
  ∀ i, ∀ z ∈ X.atlas.domain i, ∀ μ ν, selfDualForm X.metric (curvature T.1.form) i z μ ν = 0

/-- The variations of a connection. -/
def variations (T : X.Triple) : Set (FrameOneForm X.atlas) :=
  {u | T.1.bundle.IsOneForm u}

/-- The pairs of a 0-form and a self-dual 2-form. -/
def obstructions (T : X.Triple) : Set (FrameZeroForm X.atlas × FrameTwoForm X.atlas) :=
  {v | T.1.bundle.IsZeroForm v.1 ∧ T.1.bundle.IsTwoForm v.2 ∧
    ∀ i, ∀ z ∈ X.atlas.domain i, ∀ μ ν, selfDualForm X.metric v.2 i z μ ν = v.2 i z μ ν}

/-- The linearised equation with the gauge fixing. -/
def SolvesLinearized (T : X.Triple) (u : FrameOneForm X.atlas)
    (y : FrameZeroForm X.atlas × FrameTwoForm X.atlas) : Prop :=
  (∀ i, ∀ z ∈ X.atlas.domain i, covAdjoint X.metric T.1.form u i z = y.1 i z) ∧
    ∀ i, ∀ z ∈ X.atlas.domain i, ∀ μ ν,
      selfDualForm X.metric (covCurl T.1.form u) i z μ ν = y.2 i z μ ν

/-- The linearised equation has a kernel and a cokernel of finite dimensions with difference
`d`. -/
def HasIndex (T : X.Triple) (d : ℤ) : Prop :=
  ∃ (m n : ℕ) (r : Fin m → FrameOneForm X.atlas)
    (s : Fin n → FrameZeroForm X.atlas × FrameTwoForm X.atlas), d = (m : ℤ) - n ∧
    LinearIndependent ℝ r ∧ (∀ j, r j ∈ X.variations T ∧ X.SolvesLinearized T (r j) 0) ∧
    (∀ u ∈ X.variations T, X.SolvesLinearized T u 0 → u ∈ Submodule.span ℝ (range r)) ∧
    (∀ j, s j ∈ X.obstructions T) ∧
    ∀ y ∈ X.obstructions T, ∃! c : Fin n → ℝ, ∃ u ∈ X.variations T,
      X.SolvesLinearized T u (y - ∑ j, c j • s j)

/-- The linearised equation is solvable for all obstructions. -/
def IsRegular (T : X.Triple) : Prop :=
  ∀ y ∈ X.obstructions T, ∃ u ∈ X.variations T, X.SolvesLinearized T u y

end ClosedCobordism

/-- Sums of 1-forms are 1-forms. -/
private theorem isOneForm_add_smul {A : BifoldAtlas 4 I W S₄} {P : BifoldBundle A}
    {a b : FrameOneForm A} (ha : P.IsOneForm a) (hb : P.IsOneForm b) (c : ℝ) :
    P.IsOneForm (a + c • b) := by
  have hs : ∀ x y : End3, star (x + c • y) = star x + c • star y := fun x y =>
    (star_add x (c • y)).trans (congrArg (star x + ·)
      ((star_smul c y).trans (congrArg (· • star y) (star_trivial c))))
  have hl : ∀ x y : End3, (c • x) * y = c • (x * y) := fun x y => by
    first
    | exact ContinuousLinearMap.ext fun _ => rfl
    | exact Matrix.smul_mul c x y
    | exact Algebra.smul_mul_assoc c x y
    | apply smul_mul_end3
  have hm : ∀ x y : End3, x * (c • y) = c • (x * y) := fun x y => by
    first
    | exact ContinuousLinearMap.ext fun v => x.map_smul c (y v)
    | exact ContinuousLinearMap.ext fun v => map_smul x c (y v)
    | exact Matrix.mul_smul x c y
    | exact Algebra.mul_smul_comm c x y
    | apply mul_smul_end3
  refine ⟨fun i μ => (ha.1 i μ).add ((hb.1 i μ).const_smul c), fun i x hx => ?_,
    fun i x μ => ?_, fun i j U ψ h r hr hf μ => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, ha.2.1 i x hx, hb.2.1 i x hx]
    module
  · simp only [Pi.add_apply, Pi.smul_apply, hs, ha.2.2.1 i x μ, hb.2.2.1 i x μ]
    module
  · simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_comm _ c, Finset.sum_add_distrib,
      ← Finset.smul_sum, add_mul, mul_add, hl, hm,
      ha.2.2.2 i j U ψ h r hr hf μ, hb.2.2.2 i j U ψ h r hr hf μ]

end Closed

/-- **The flat four-torus as a cobordism** from the space with no points to itself, with everything
marked and nothing dual to `w₂`. -/
def torusCobordism : ClosedCobordism lineModel (∅ : Set SplitTorus) univ ∅ where
  atlas := SplitTorus.atlas
  isOriented i j U ψ hl r hr := by simp [jacobian_lift hl hr]
  metric := SplitTorus.metric
  isCompact := isCompact_univ

/-- The product connection on the torus with its limits. -/
def torusTriple : torusCobordism.Triple :=
  (productConnection SplitTorus.atlas, productConnection baseAtlas, productConnection baseAtlas)

/-- The product connection is an instanton on the torus. -/
theorem isInstanton_torusCobordism : torusCobordism.IsInstanton torusTriple := fun i z _ μ ν => by
  have h0 : ∀ (i : SplitTorus.atlas.Index) (z : Coord 4) (a b : Fin 4),
      curvature (0 : FrameOneForm SplitTorus.atlas) i z a b = 0 := fun i z a b => by
    simp [curvature, pderiv]
  have h : ∀ a b, curvature torusTriple.1.form i z a b = 0 := fun a b => h0 i z a b
  simp [selfDualForm, h, smul_zero_end]

/-- The self-dual part of an antisymmetric form on the flat torus. -/
theorem selfDualPart_flat {v : FrameTwoForm SplitTorus.atlas} {i : SplitTorus.atlas.Index}
    {z : Coord 4} (h : ∀ μ ν, v i z ν μ = -v i z μ ν) (μ ν : Fin 4) :
    selfDualForm SplitTorus.metric v i z μ ν =
      sdMatrix ((2 : ℝ)⁻¹ • (v i z 0 1 + v i z 2 3))
      ((2 : ℝ)⁻¹ • (v i z 0 2 - v i z 1 3)) ((2 : ℝ)⁻¹ • (v i z 0 3 + v i z 1 2)) μ ν := by
  have hd : ∀ a, v i z a a = 0 := fun a => by
    have h : (2 : ℝ) • v i z a a = 0 :=
      (two_smul ℝ (v i z a a)).trans (eq_neg_iff_add_eq_zero.1 (h a a))
    exact ((smul_eq_zero (R := ℝ) (M := End3)).1 h).resolve_left two_ne_zero
  simp only [selfDualForm, SplitTorus.metric, Matrix.det_one,
    Real.sqrt_one, mul_one,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, ite_smul, zero_smul_end,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  fin_cases μ <;> fin_cases ν <;>
    simp [sdMatrix, Fin.sum_univ_four, coordSign, zero_smul_end, smul_zero_end, hd, h 0 1,
      h 0 2, h 0 3, h 1 2, h 1 3, h 2 3] <;> (try norm_num) <;> module

/-- Paths of forms on the space with no points are small. -/
theorem isExpSmall_noPoints (T : Set ℝ) (u : ℝ → FramePair baseAtlas) : IsExpSmall T u :=
  ⟨1, one_pos, fun i => i.elim⟩

/-- The variations are the 1-forms. -/
theorem mem_variations_torus {u : FrameOneForm torusCobordism.atlas} :
    u ∈ torusCobordism.variations torusTriple ↔
      (trivialBifoldBundle SplitTorus.atlas).IsOneForm u :=
  Iff.rfl

/-- The obstructions are given by 1-forms. -/
theorem mem_obstructions_torus
    {v : FrameZeroForm torusCobordism.atlas × FrameTwoForm torusCobordism.atlas} :
    v ∈ torusCobordism.obstructions torusTriple ↔
      ∃ u, (trivialBifoldBundle SplitTorus.atlas).IsOneForm u ∧ v = value u := by
  constructor
  · intro h
    refine exists_value h.1 h.2.1 fun i z hz μ ν => ?_
    have e : ∀ a b, sdMatrix ((2 : ℝ)⁻¹ • (v.2 i z 0 1 + v.2 i z 2 3))
        ((2 : ℝ)⁻¹ • (v.2 i z 0 2 - v.2 i z 1 3)) ((2 : ℝ)⁻¹ • (v.2 i z 0 3 + v.2 i z 1 2)) a b =
          v.2 i z a b := fun a b =>
      (selfDualPart_flat (h.2.1.2.2.2.1 i z) a b).symm.trans (h.2.2 i z hz a b)
    exact (congr (congr (congr (congr (congrArg sdMatrix (e 0 1).symm) (e 0 2).symm) (e 0 3).symm)
      rfl) rfl).trans (e μ ν)
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(value_spec hu).1, (value_spec hu).2, fun i z hz μ ν => ?_⟩
    refine (selfDualPart_flat ((value_spec hu).2.2.2.2.1 i z) μ ν).trans ?_
    show _ = sdMatrix (u i z 1) (u i z 2) (u i z 3) μ ν
    congr 2 <;> simp [value, sdMatrix] <;> module

/-- The linearised equation at the product connection of the torus is that of flat coordinates. -/
theorem solvesLinearized_torus_iff {u v : FrameOneForm SplitTorus.atlas}
    {y : FrameZeroForm SplitTorus.atlas × FrameTwoForm SplitTorus.atlas} (hy : y = value v) :
    torusCobordism.SolvesLinearized torusTriple u y ↔ Solves u v := by
  subst hy
  have hs : ∀ i z μ ν, selfDualForm SplitTorus.metric (covCurl 0 u) i z μ ν =
      sdMatrix ((2 : ℝ)⁻¹ • (covCurl 0 u i z 0 1 + covCurl 0 u i z 2 3))
        ((2 : ℝ)⁻¹ • (covCurl 0 u i z 0 2 - covCurl 0 u i z 1 3))
        ((2 : ℝ)⁻¹ • (covCurl 0 u i z 0 3 + covCurl 0 u i z 1 2)) μ ν := fun i z =>
    selfDualPart_flat fun μ ν => by simp [covCurl_zero_apply]
  constructor
  · intro h i z hz
    have h2 := fun μ ν => (hs i z μ ν).symm.trans (h.2 i z hz μ ν)
    exact ⟨h.1 i z hz, h2 0 1, h2 0 2, h2 0 3⟩
  · refine fun h => ⟨fun i z hz => (h i z hz).1, fun i z hz μ ν => ?_⟩
    obtain ⟨-, h1, h2, h3⟩ := h i z hz
    exact (hs i z μ ν).trans (by rw [h1, h2, h3]; rfl)

/-- The constants with one component one. -/
def torusBasis : Module.Basis (Fin 12) ℝ (Fin 4 → Fin 3 → ℝ) :=
  (Pi.basis fun _ => Pi.basisFun ℝ (Fin 3)).reindex
    ((Equiv.sigmaEquivProd (Fin 4) (Fin 3)).trans finProdFinEquiv)

theorem torusBasis_apply (i : Fin 4) (j : Fin 3) :
    torusBasis (finProdFinEquiv (i, j)) = Pi.single i (Pi.single j 1) := by
  simp [torusBasis]

/-- The solutions of the homogeneous equation are the constants. -/
theorem solvesLinearized_torus_zero_iff {u : FrameOneForm torusCobordism.atlas}
    (hu : u ∈ torusCobordism.variations torusTriple) :
    torusCobordism.SolvesLinearized torusTriple u 0 ↔ ∃ a, u = constantForm a :=
  (solvesLinearized_torus_iff ((map_zero value).symm.trans
    (congrArg value (map_zero constantForm).symm))).trans
      ((solves_constantForm_iff (mem_variations_torus.1 hu)).trans (and_iff_right rfl))

/-- **The index** of the product connection on the torus is zero: the kernel and the cokernel of the
linearised equation are the constants, of dimension twelve. -/
theorem hasIndex_torusCobordism : torusCobordism.HasIndex torusTriple 0 := by
  have hm := fun a => mem_variations_torus.2 (isOneForm_constantForm a)
  refine ⟨12, 12, fun j => constantForm (torusBasis j),
    fun j => value (constantForm (torusBasis j)), by simp,
    torusBasis.linearIndependent.map' constantForm (LinearMap.ker_eq_bot.2 constantForm_injective),
    fun j => ⟨hm _, (solvesLinearized_torus_zero_iff (hm _)).2 ⟨_, rfl⟩⟩,
    fun r hr h => ?_, fun j => mem_obstructions_torus.2 ⟨_, isOneForm_constantForm _, rfl⟩,
    fun y hy => ?_⟩
  · obtain ⟨b, rfl⟩ := (solvesLinearized_torus_zero_iff hr).1 h
    exact range_comp constantForm torusBasis ▸
      Submodule.apply_mem_span_image_of_mem_span _ (torusBasis.mem_span b)
  · obtain ⟨u, hu, rfl⟩ := mem_obstructions_torus.1 hy
    have key : ∀ c : Fin 12 → ℝ, value u - ∑ j, c j • value (constantForm (torusBasis j)) =
        value (u - constantForm (torusBasis.equivFun.symm c)) := fun c => by
      simp only [map_sub, Module.Basis.equivFun_symm_apply, map_sum, map_smul]
    obtain ⟨a, ⟨r, hr, h⟩, ha⟩ := existsUnique_constantForm hu
    refine ⟨torusBasis.equivFun a, ⟨r, mem_variations_torus.2 hr,
      (solvesLinearized_torus_iff (key _)).2 ?_⟩, fun c ⟨r', hr', h'⟩ =>
        (LinearEquiv.symm_apply_eq _).1 (ha _ ⟨r', mem_variations_torus.1 hr',
          (solvesLinearized_torus_iff (key c)).1 h'⟩)⟩
    rwa [LinearEquiv.symm_apply_apply]

/-- The equation in flat coordinates is linear. -/
private theorem solves_add_smul {u u' v v' : FrameOneForm SplitTorus.atlas}
    (hu : (trivialBifoldBundle SplitTorus.atlas).IsOneForm u)
    (hu' : (trivialBifoldBundle SplitTorus.atlas).IsOneForm u') (h : Solves u v)
    (h' : Solves u' v') (t : ℝ) : Solves (u + t • u') (v + t • v') := fun i z hz => by
  obtain ⟨h0, h1, h2, h3⟩ := h i z hz
  obtain ⟨k0, k1, k2, k3⟩ := h' i z hz
  have ho : IsOpen (SplitTorus.atlas.domain i) := by
    first
    | exact SplitTorus.atlas.isOpen_domain i
    | exact isOpen_univ
    | simp [SplitTorus.atlas]
  have hd : ∀ w : FrameOneForm SplitTorus.atlas,
      (trivialBifoldBundle SplitTorus.atlas).IsOneForm w →
        ∀ μ, DifferentiableAt ℝ (fun y => w i y μ) z := fun w hw μ =>
    ((hw.1 i μ).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have hp : ∀ μ ν : Fin 4,
      fderiv ℝ (fun y => (u + t • u') i y ν) z (EuclideanSpace.single μ (1 : ℝ)) =
        fderiv ℝ (fun y => u i y ν) z (EuclideanSpace.single μ (1 : ℝ)) +
          t • fderiv ℝ (fun y => u' i y ν) z (EuclideanSpace.single μ (1 : ℝ)) := fun μ ν => by
    have e := ((hd u hu ν).hasFDerivAt.add ((hd u' hu' ν).hasFDerivAt.const_smul t)).fderiv
    have e' := DFunLike.congr_fun e (EuclideanSpace.single μ (1 : ℝ))
    exact e'
  have hq : ∀ a b c d : End3, (a + t • b) - (c + t • d) = (a - c) + t • (b - d) :=
    fun a b c d => by module
  have hc : ∀ μ ν, covCurl 0 (u + t • u') i z μ ν =
      covCurl 0 u i z μ ν + t • covCurl 0 u' i z μ ν := fun μ ν => by
    simp only [covCurl_zero_apply]
    exact (congrArg₂ (fun a b : End3 => a - b) (hp μ ν) (hp ν μ)).trans (hq _ _ _ _)
  have ha : covAdjoint SplitTorus.metric 0 (u + t • u') i z =
      covAdjoint SplitTorus.metric 0 u i z + t • covAdjoint SplitTorus.metric 0 u' i z := by
    first
    | exact covAdjoint_add_smul _ hu hu' t hz
    | exact covAdjoint_add_smul _ _ hu hu' t hz
    | exact covAdjoint_add_smul _ torusTriple.1.isConnection hu hu' t hz
    | (apply covAdjoint_add_smul <;>
        first
        | exact hu
        | exact hu'
        | exact hz
        | exact torusTriple.1.isConnection
        | exact hd u hu
        | exact hd u' hu'
        | exact hu.1 i
        | exact hu'.1 i
        | exact ho
        | exact fun _ => differentiableAt_const _)
    | (simp [-Pi.add_apply, -Pi.smul_apply, covAdjoint, SplitTorus.metric, pderiv,
        Matrix.one_apply, Fin.sum_univ_four, zero_smul_end, smul_zero_end, hp] <;> module)
  refine ⟨ha.trans (congrArg₂ (fun a b => a + t • b) h0 k0), ?_, ?_, ?_⟩
  · show _ = v i z 1 + t • v' i z 1
    rw [hc, hc, ← h1, ← k1]
    module
  · show _ = v i z 2 + t • v' i z 2
    rw [hc, hc, ← h2, ← k2]
    module
  · show _ = v i z 3 + t • v' i z 3
    rw [hc, hc, ← h3, ← k3]
    module

/-- Sums of solutions in flat coordinates are solutions. -/
private theorem solves_add_sum {n : ℕ} {g u : Fin n → FrameOneForm SplitTorus.atlas}
    (hg : ∀ j, (trivialBifoldBundle SplitTorus.atlas).IsOneForm (g j))
    (h : ∀ j, Solves (g j) (u j)) {r v : FrameOneForm SplitTorus.atlas}
    (hr : (trivialBifoldBundle SplitTorus.atlas).IsOneForm r) (hv : Solves r v) (c : Fin n → ℝ) :
    (trivialBifoldBundle SplitTorus.atlas).IsOneForm (r + ∑ j, c j • g j) ∧
      Solves (r + ∑ j, c j • g j) (v + ∑ j, c j • u j) := by
  have key : ∀ s : Finset (Fin n),
      (trivialBifoldBundle SplitTorus.atlas).IsOneForm (r + ∑ j ∈ s, c j • g j) ∧
        Solves (r + ∑ j ∈ s, c j • g j) (v + ∑ j ∈ s, c j • u j) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, add_zero] using And.intro hr hv
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, add_left_comm r, add_left_comm v,
        add_comm (c j • g j), add_comm (c j • u j)]
      exact ⟨isOneForm_add_smul ih.1 (hg j) _, solves_add_smul ih.1 (hg j) ih.2 (h j) _⟩
  exact key Finset.univ

/-- It has no other index. -/
theorem hasIndex_torusCobordism_iff {d : ℤ} :
    torusCobordism.HasIndex torusTriple d ↔ d = 0 := by
  refine ⟨?_, fun h => h ▸ hasIndex_torusCobordism⟩
  rintro ⟨m, n, r, s, rfl, hli, hr, hspan, hs, hy⟩
  have hm := fun a => mem_variations_torus.2 (isOneForm_constantForm a)
  have hV : Module.finrank ℝ (Fin 4 → Fin 3 → ℝ) = 12 := by
    rw [Module.finrank_eq_card_basis torusBasis, Fintype.card_fin]
  have hm12 : m = 12 := by
    have e : Submodule.span ℝ (range r) = LinearMap.range constantForm := by
      refine le_antisymm (Submodule.span_le.2 ?_) ?_
      · rintro _ ⟨j, rfl⟩
        obtain ⟨b, hb⟩ := (solvesLinearized_torus_zero_iff (hr j).1).1 (hr j).2
        exact ⟨b, hb.symm⟩
      · rintro _ ⟨b, rfl⟩
        exact hspan _ (hm b) ((solvesLinearized_torus_zero_iff (hm b)).2 ⟨b, rfl⟩)
    have h := finrank_span_eq_card hli
    rw [e] at h
    exact (Fintype.card_fin m).symm.trans (h.symm.trans
      ((LinearMap.finrank_range_of_inj constantForm_injective).trans hV))
  have hn12 : n = 12 := by
    choose u hu hsu using fun j => mem_obstructions_torus.1 (hs j)
    obtain rfl := funext hsu
    choose a ha using fun j => (existsUnique_constantForm (hu j)).exists
    choose g hg hga using ha
    have e : ∀ (b : Fin 4 → Fin 3 → ℝ) (c : Fin n → ℝ),
        value (constantForm b) - ∑ j, c j • value (u j) =
          value (constantForm b - ∑ j, c j • u j) := fun b c => by
      simp only [map_sub, map_sum, map_smul]
    have key : ∀ (b : Fin 4 → Fin 3 → ℝ) (c : Fin n → ℝ)
        {y : FrameZeroForm SplitTorus.atlas × FrameTwoForm SplitTorus.atlas},
        y = value (constantForm b - ∑ j, c j • u j) →
          ((∃ r ∈ torusCobordism.variations torusTriple,
            torusCobordism.SolvesLinearized torusTriple r y) ↔
              Fintype.linearCombination ℝ a c = b) := fun b c y hv => by
      constructor
      · rintro ⟨r, hr, h⟩
        have k := solves_add_sum hg hga (mem_variations_torus.1 hr)
          ((solvesLinearized_torus_iff hv).1 h) c
        have e' : constantForm b - ∑ j, c j • u j + ∑ j, c j • (u j - constantForm (a j)) =
            constantForm (b - Fintype.linearCombination ℝ a c) := by
          simp only [Fintype.linearCombination_apply, map_sub, map_sum, map_smul, smul_sub,
            Finset.sum_sub_distrib]
          abel
        exact (sub_eq_zero.1 ((solves_constantForm_iff k.1).1 (e' ▸ k.2)).1).symm
      · rintro rfl
        have k := solves_add_sum hg hga (isOneForm_constantForm 0)
          ((solves_constantForm_iff (isOneForm_constantForm 0)).2 ⟨rfl, 0, rfl⟩) (-c)
        have hneg : ∀ j, (-c) j • (u j - constantForm (a j)) =
            c j • constantForm (a j) - c j • u j := fun j =>
          (neg_smul (c j) (u j - constantForm (a j))).trans
            ((congrArg Neg.neg (smul_sub (c j) (u j) (constantForm (a j)))).trans (neg_sub _ _))
        have e' : constantForm 0 + ∑ j, (-c) j • (u j - constantForm (a j)) =
            constantForm (Fintype.linearCombination ℝ a c) - ∑ j, c j • u j := by
          simp only [hneg, Fintype.linearCombination_apply, map_zero, map_sum, map_smul,
            Finset.sum_sub_distrib]
          abel
        exact ⟨_, mem_variations_torus.2 k.1, (solvesLinearized_torus_iff hv).2 (e' ▸ k.2)⟩
    have ho := fun b => hy _ (mem_obstructions_torus.2 ⟨_, isOneForm_constantForm b, rfl⟩)
    have hb : Function.Bijective (Fintype.linearCombination ℝ a) :=
      ⟨fun c c' h => (ho (Fintype.linearCombination ℝ a c')).unique
        ((key (Fintype.linearCombination ℝ a c') c (e _ c)).2 h)
        ((key (Fintype.linearCombination ℝ a c') c' (e _ c')).2 rfl), fun b =>
        (ho b).exists.imp fun c hc => (key b c (e b c)).1 hc⟩
    have h := (LinearEquiv.ofBijective _ hb).finrank_eq
    rwa [hV, Module.finrank_fin_fun] at h
  subst hm12 hn12
  simp

/-- The linearised equation has a kernel. -/
theorem exists_ne_zero_torusCobordism : ∃ u ∈ torusCobordism.variations torusTriple,
    u ≠ 0 ∧ torusCobordism.SolvesLinearized torusTriple u 0 :=
  have hm := mem_variations_torus.2 (isOneForm_constantForm 1)
  ⟨constantForm 1, hm, fun h => one_ne_zero (constantForm_injective (h.trans (map_zero _).symm)),
    (solvesLinearized_torus_zero_iff hm).2 ⟨1, rfl⟩⟩

/-- **The product connection on the torus is not regular**: no constant but zero is a value of the
linearised equation. -/
theorem not_isRegular_torusCobordism : ¬ torusCobordism.IsRegular torusTriple := fun h => by
  obtain ⟨u, hu, h⟩ := h _ (mem_obstructions_torus.2 ⟨_, isOneForm_constantForm 1, rfl⟩)
  exact one_ne_zero ((solves_constantForm_iff (mem_variations_torus.1 hu)).1
    ((solvesLinearized_torus_iff rfl).1 h)).1

end Supplements

end
