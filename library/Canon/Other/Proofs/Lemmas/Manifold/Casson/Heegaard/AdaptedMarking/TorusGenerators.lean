import Canon.Other.Proofs.Lemmas.CharacterVariety.GoldmanForm
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking.Reflection
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.OuterMarking
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationGerms
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Standard generators seen from a punctured torus

A punctured torus in a surface carries two circles through the point opposite the puncture.
Standard generators of the surface fit the torus when these circles are the first two and the
others are conjugates by the diagonal of loops off the far torus, each pair also being two simple
loops off the far torus that cross once, with the sign of the crossing of the two circles. This
notion is carried by homeomorphisms that respect the torus away from the puncture, and it survives
the reflection of the torus.

## Main definitions

* `Canon.CassonHeegaard.torusChart`
* `Canon.CassonHeegaard.IsCrossingPair`
* `Canon.CassonHeegaard.HasTorusGenerators`

## Main results

* `Canon.CassonHeegaard.HasTorusGenerators.comp_homeomorph`
* `Canon.CassonHeegaard.HasTorusGenerators.reflect`
-/

noncomputable section

open Set Function Filter
open scoped unitInterval Topology ComplexConjugate
open Path.Homotopic.Quotient (mk)

namespace Canon.CassonHeegaard

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {g : ℕ}
  {ι : Circle × Circle → X}

/-- The point of the torus opposite the puncture. -/
def torusBase : Circle × Circle := (Circle.exp Real.pi, Circle.exp Real.pi)

/-- The points of the torus outside the open disc of radius `5 / 4` about the puncture. -/
def outerTorus : Set (Circle × Circle) :=
  {z | ∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 < 25 / 16 → (Circle.exp v.1, Circle.exp v.2) ≠ z}

/-- The chart of the torus about the point opposite the puncture whose axes run along the two
circles through that point. -/
def torusChart (z : ℂ) : Circle × Circle :=
  (Circle.exp (Real.pi + Real.arctan z.re), Circle.exp (Real.pi + Real.arctan z.im))

/-- Two classes of simple loops off the far torus, based by one path, that cross only once and do so
with the sign of the crossing of the circles of the torus: their germs run along the axes of an
embedded plane that is positive exactly when the chart of the torus is. -/
def IsCrossingPair (ι : Circle × Circle → X) {x₀ : X} (a b : FundamentalGroup X x₀) : Prop :=
  ∃ (y : X) (p q : Path y y) (d : Path x₀ y) (f : ℂ → X),
    FundamentalGroup.fromPath (mk ((d.trans p).trans d.symm)) = a ∧
    FundamentalGroup.fromPath (mk ((d.trans q).trans d.symm)) = b ∧
    (∀ t, p t ∉ ι '' {z | (z, 0) ∈ farTorus} ∧ q t ∉ ι '' {z | (z, 0) ∈ farTorus}) ∧
    InjOn p {t | t ≠ 1} ∧ InjOn q {t | t ≠ 1} ∧ range p ∩ range q = {y} ∧
    Topology.IsOpenEmbedding f ∧ f 0 = y ∧
    (∀ᶠ t : I in 𝓝[≠] 0, (∃ s : ℝ, 0 < s ∧ p t = f s) ∧
      (∃ s : ℝ, 0 < s ∧ p (unitInterval.symm t) = f (-s : ℝ)) ∧
      (∃ s : ℝ, 0 < s ∧ q t = f (s * Complex.I)) ∧
      ∃ s : ℝ, 0 < s ∧ q (unitInterval.symm t) = f ((-s : ℝ) * Complex.I)) ∧
    ∀ o : SurfaceOrientation X, o.IsPositiveAt (ι ∘ torusChart) 0 ↔ o.IsPositiveAt f 0

/-- Standard generators whose first two are the circles of the torus through the point opposite
the puncture, the others being conjugates by the diagonal of loops off the far torus and in pairs
crossing loops off it. -/
def HasTorusGenerators (g : ℕ) (ι : Circle × Circle → X) : Prop :=
  ∃ a b : Fin g → FundamentalGroup X (ι torusBase),
    CharacterVariety.IsStandardSurfaceGenerators a b ∧
    (∀ i : Fin g, (i : ℕ) = 0 → ∃ p q : Path (ι torusBase) (ι torusBase),
      FundamentalGroup.fromPath (mk p) = a i ∧ FundamentalGroup.fromPath (mk q) = b i ∧
      (∀ t : I, p t = ι (Circle.exp (Real.pi + 2 * Real.pi * t), Circle.exp Real.pi)) ∧
      ∀ t : I, q t = ι (Circle.exp Real.pi, Circle.exp (Real.pi + 2 * Real.pi * t))) ∧
    (∀ i : Fin g, (i : ℕ) ≠ 0 → ∀ j : Fin 2,
      ∃ (x : X) (w : Path (ι torusBase) x) (c : Path x x),
        (∀ t, w t = ι (diagonalArc t).1) ∧ (∀ t, c t ∉ ι '' {z | (z, 0) ∈ farTorus}) ∧
        FundamentalGroup.fromPath (mk ((w.trans c).trans w.symm)) = ![a i, b i] j) ∧
    ∀ i : Fin g, (i : ℕ) ≠ 0 → IsCrossingPair ι (a i) (b i)

/-- Circles of numbers differing by whole turns agree. -/
theorem exp_eq_of_sub_eq {a b : ℝ} (m : ℤ) (h : a - b = m * (2 * Real.pi)) :
    Circle.exp a = Circle.exp b :=
  Circle.exp_eq_exp.2 ⟨m, by linarith⟩

/-- The far torus is in the outer one. -/
theorem mem_outerTorus_of_mem_farTorus {z : Circle × Circle} (h : (z, (0 : ℝ)) ∈ farTorus) :
    z ∈ outerTorus := fun v hv => h.2 v (by linarith)

/-- The outer torus misses the puncture. -/
theorem ne_one_of_mem_outerTorus {z : Circle × Circle} (h : z ∈ outerTorus) : z ≠ 1 := fun e =>
  h 0 (by norm_num) (by simp [e, Prod.ext_iff])

/-- A point with an angle at distance `5 / 4` from the whole turns is in the outer torus. -/
theorem mem_outerTorus_of_le {a b : ℝ}
    (h : ∀ m n : ℤ, 25 / 16 ≤ (a - m * (2 * Real.pi)) ^ 2 + (b - n * (2 * Real.pi)) ^ 2) :
    (Circle.exp a, Circle.exp b) ∈ outerTorus := fun v hv e => by
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e1
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 e2
  have := h (-m) (-n)
  rw [show a - (-m : ℤ) * (2 * Real.pi) = v.1 by push_cast; linarith,
    show b - (-n : ℤ) * (2 * Real.pi) = v.2 by push_cast; linarith] at this
  linarith

/-- An odd multiple of a half turn is far from the whole turns. -/
theorem le_sq_pi_sub (m : ℤ) : 25 / 16 ≤ (Real.pi - m * (2 * Real.pi)) ^ 2 := by
  have h1 : (1 : ℝ) ≤ (1 - 2 * (m : ℝ)) ^ 2 := by
    have : (1 : ℤ) ≤ (1 - 2 * m) ^ 2 := by
      have : (1 - 2 * m) ≠ 0 := by omega
      nlinarith [Int.one_le_abs this, sq_abs (1 - 2 * m)]
    exact_mod_cast this
  rw [show Real.pi - m * (2 * Real.pi) = Real.pi * (1 - 2 * m) by ring, mul_pow]
  nlinarith [Real.two_le_pi]

/-- The two circles through the base point lie in the outer torus. -/
theorem circle_mem_outerTorus (a : ℝ) :
    (Circle.exp a, Circle.exp Real.pi) ∈ outerTorus ∧
      (Circle.exp Real.pi, Circle.exp a) ∈ outerTorus :=
  ⟨mem_outerTorus_of_le fun m n => by nlinarith [le_sq_pi_sub n, sq_nonneg (a - m * (2 * Real.pi))],
    mem_outerTorus_of_le fun m n => by
      nlinarith [le_sq_pi_sub m, sq_nonneg (a - n * (2 * Real.pi))]⟩

/-- The diagonal lies in the outer torus. -/
theorem diagonalArc_mem_outerTorus (t : I) : (diagonalArc t).1 ∈ outerTorus := by
  refine mem_outerTorus_of_le ?_
  have hπ := Real.pi_gt_three
  set θ := Real.pi + t * (1 - Real.pi) with hθ
  have h1 : 1 ≤ θ ∧ θ ≤ Real.pi := by constructor <;> nlinarith [t.2.1, t.2.2]
  have key : ∀ m : ℤ, 25 / 32 ≤ (θ - m * (2 * Real.pi)) ^ 2 := fun m => by
    rcases lt_trichotomy m 0 with hm | hm | hm
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      have : 1 ≤ θ - m * (2 * Real.pi) := by nlinarith
      nlinarith
    · subst hm; simp; nlinarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have : θ - m * (2 * Real.pi) ≤ -1 := by nlinarith
      nlinarith
  intro m n
  linarith [key m, key n]

/-- The chart of the torus lies in the outer torus. -/
theorem torusChart_mem_outerTorus (z : ℂ) : torusChart z ∈ outerTorus := by
  refine mem_outerTorus_of_le ?_
  have key : ∀ (x : ℝ) (m : ℤ), 25 / 32 ≤ (Real.pi + Real.arctan x - m * (2 * Real.pi)) ^ 2 :=
    fun x m => by
    have := Real.pi_gt_three
    obtain ⟨h1, h2⟩ := Real.arctan_mem_Ioo x
    rcases le_or_gt m 0 with hm | hm
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
      have : 1 ≤ Real.pi + Real.arctan x - m * (2 * Real.pi) := by nlinarith
      nlinarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have : Real.pi + Real.arctan x - m * (2 * Real.pi) ≤ -1 := by nlinarith
      nlinarith
  intro m n
  linarith [key z.re m, key z.im n]

/-- The chart of the torus is an open embedding of the plane. -/
theorem isOpenEmbedding_torusChart : Topology.IsOpenEmbedding torusChart := by
  have harc : IsLocalHomeomorph fun x : ℝ => Circle.exp (Real.pi + Real.arctan x) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.comp
      ((Homeomorph.addLeft Real.pi).isLocalHomeomorph.comp
      (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap Real.continuous_arctan
        Real.arctan_injective fun U hU => isOpen_image_of_continuousOn_injOn hU
          Real.continuous_arctan.continuousOn Real.arctan_injective.injOn).isLocalHomeomorph)
  have hinj : Injective fun x : ℝ => Circle.exp (Real.pi + Real.arctan x) := fun x y h =>
    Real.arctan_injective (by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
      obtain ⟨h1, h2⟩ := Real.arctan_mem_Ioo x
      obtain ⟨h3, h4⟩ := Real.arctan_mem_Ioo y
      have h5 : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := by constructor <;> nlinarith [Real.pi_pos]
      have : -1 < m ∧ m < 1 := by exact_mod_cast h5
      obtain rfl : m = 0 := by omega
      simpa using hm)
  exact (harc.isOpenEmbedding_of_injective hinj).prodMap (harc.isOpenEmbedding_of_injective hinj)
    |>.comp Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding

/-- On a punctured torus embedded as an open set the chart of the torus gives an embedded plane. -/
theorem isOpenEmbedding_comp_torusChart
    (hι : Topology.IsOpenEmbedding fun z : ({1}ᶜ : Set (Circle × Circle)) => ι z) :
    Topology.IsOpenEmbedding (ι ∘ torusChart) :=
  hι.comp <| Topology.IsOpenEmbedding.of_comp
    (f := fun z : ℂ => (⟨torusChart z, ne_one_of_mem_outerTorus (torusChart_mem_outerTorus z)⟩ :
      ({1}ᶜ : Set (Circle × Circle))))
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal isOpenEmbedding_torusChart

/-- Homeomorphisms respecting the outer torus carry fitting generators. -/
theorem HasTorusGenerators.comp_homeomorph (h : HasTorusGenerators g ι) (φ : X ≃ₜ Y)
    {κ : Circle × Circle → Y} (hκ : ∀ z ∈ outerTorus, κ z = φ (ι z)) :
    HasTorusGenerators g κ := by
  obtain ⟨a, b, hab, hpq, hout, hcross⟩ := h
  set f : C(X, Y) := ⟨φ, φ.continuous⟩
  have h0 : f (ι torusBase) = κ torusBase := (hκ _ (circle_mem_outerTorus _).1).symm
  set F := FundamentalGroup.mapOfEq f h0
  have hF : Bijective F := by
    have key : ∀ {y : Y} (e : f (ι torusBase) = y),
        Bijective (FundamentalGroup.mapOfEq f e) := fun {y} e => by
      subst e
      rw [show FundamentalGroup.mapOfEq f rfl = FundamentalGroup.map f (ι torusBase) from
        MonoidHom.ext fun c => (FundamentalGroup.mapOfEq_apply _ _ _).trans
          (Path.Homotopic.Quotient.cast_rfl_rfl _)]
      exact (FundamentalGroupoidFunctor.equivOfHomotopyEquiv
        φ.toHomotopyEquiv).fullyFaithfulFunctor.map_bijective _ _
    exact key h0
  have hFp : ∀ p : Path (ι torusBase) (ι torusBase), F (FundamentalGroup.fromPath (mk p)) =
      FundamentalGroup.fromPath (mk ((p.map f.continuous).cast h0.symm h0.symm)) := fun p => by
    rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
  refine ⟨F ∘ a, F ∘ b, hab.map hF, fun i hi => ?_, fun i hi j => ?_, fun i hi => ?_⟩
  · obtain ⟨p, q, hp, hq, hpt, hqt⟩ := hpq i hi
    exact ⟨_, _, by rw [comp_apply, ← hp, hFp], by rw [comp_apply, ← hq, hFp],
      fun t => (congrArg φ (hpt t)).trans (hκ _ (circle_mem_outerTorus _).1).symm,
      fun t => (congrArg φ (hqt t)).trans (hκ _ (circle_mem_outerTorus _).2).symm⟩
  · obtain ⟨x, w, c, hw, hc, he⟩ := hout i hi j
    refine ⟨φ x, (w.map f.continuous).cast h0.symm rfl, c.map f.continuous,
      fun t => by simp [f, hw, hκ _ (diagonalArc_mem_outerTorus t)], fun t => ?_, ?_⟩
    · rintro ⟨z, hz, e⟩
      rw [hκ z (mem_outerTorus_of_mem_farTorus hz)] at e
      exact hc t ⟨z, hz, φ.injective e⟩
    · have e2 : ((((w.map f.continuous).cast h0.symm rfl).trans (c.map f.continuous)).trans
          ((w.map f.continuous).cast h0.symm rfl).symm) =
          (((w.trans c).trans w.symm).map f.continuous).cast h0.symm h0.symm := by
        ext t
        simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, comp_apply, Path.symm_apply]
        split_ifs <;> rfl
      rw [e2, ← hFp, he]
      fin_cases j <;> rfl
  · obtain ⟨y, p, q, d, c, hp, hq, havoid, hip, hiq, hmeet, hc, hc0, hev, hsign⟩ := hcross i hi
    have hd : ∀ l : Path y y,
        ((((d.map f.continuous).cast h0.symm rfl).trans (l.map f.continuous)).trans
          ((d.map f.continuous).cast h0.symm rfl).symm) =
          (((d.trans l).trans d.symm).map f.continuous).cast h0.symm h0.symm := fun l => by
      ext t
      simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, comp_apply, Path.symm_apply]
      split_ifs <;> rfl
    refine ⟨φ y, p.map f.continuous, q.map f.continuous, (d.map f.continuous).cast h0.symm rfl,
      φ ∘ c, by rw [hd, ← hFp, hp]; rfl, by rw [hd, ← hFp, hq]; rfl, fun t => ⟨?_, ?_⟩,
      φ.injective.comp_injOn hip, φ.injective.comp_injOn hiq, ?_,
      φ.isOpenEmbedding.comp hc, congrArg φ hc0, ?_, fun o => ?_⟩
    · rintro ⟨z, hz, e⟩
      rw [hκ z (mem_outerTorus_of_mem_farTorus hz)] at e
      exact (havoid t).1 ⟨z, hz, φ.injective e⟩
    · rintro ⟨z, hz, e⟩
      rw [hκ z (mem_outerTorus_of_mem_farTorus hz)] at e
      exact (havoid t).2 ⟨z, hz, φ.injective e⟩
    · show range (φ ∘ p) ∩ range (φ ∘ q) = {φ y}
      rw [range_comp, range_comp, ← image_inter φ.injective, hmeet, image_singleton]
    · filter_upwards [hev] with t ⟨⟨s₁, h₁, e₁⟩, ⟨s₂, h₂, e₂⟩, ⟨s₃, h₃, e₃⟩, s₄, h₄, e₄⟩
      exact ⟨⟨s₁, h₁, congrArg φ e₁⟩, ⟨s₂, h₂, congrArg φ e₂⟩, ⟨s₃, h₃, congrArg φ e₃⟩,
        s₄, h₄, congrArg φ e₄⟩
    · rw [show κ ∘ torusChart = φ ∘ (ι ∘ torusChart) from
        funext fun z => hκ _ (torusChart_mem_outerTorus z), ← o.isPositiveAt_comap_iff,
        ← o.isPositiveAt_comap_iff]
      exact hsign _

/-- The reflection of the torus. -/
def reflectTorus (z : Circle × Circle) : Circle × Circle := (z.1, z.2⁻¹)

/-- The reflection keeps the far torus. -/
theorem reflectTorus_mem_farTorus {z : Circle × Circle} (h : (z, (0 : ℝ)) ∈ farTorus) :
    (reflectTorus z, (0 : ℝ)) ∈ farTorus :=
  ⟨rfl, fun v hv e => h.2 (v.1, -v.2) (by simpa using hv) (by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only [reflectTorus] at e1 e2
    rw [Circle.exp_neg, e1, e2, inv_inv])⟩

/-- A segment from `(1, -1)` to `(1, 1)` in angles is not in the far torus. -/
theorem segment_notMem_farTorus (t : I) :
    (((Circle.exp 1, Circle.exp (2 * t - 1)) : Circle × Circle), (0 : ℝ)) ∉ farTorus :=
  fun h => h.2 (1, 2 * t - 1) (by
    show (1 : ℝ) ^ 2 + (2 * (t : ℝ) - 1) ^ 2 ≤ 9 / 4
    nlinarith [t.2.1, t.2.2]) rfl

/-- The puncture is not in the far torus. -/
theorem one_notMem_farTorus : ((1 : Circle × Circle), (0 : ℝ)) ∉ farTorus :=
  fun h => h.2 0 (by norm_num) (by simp [Prod.ext_iff])

/-- The mirror image of the diagonal runs, up to homotopy, round the second circle backwards,
down the diagonal and along a segment across the angle zero. -/
theorem exists_reflect_diagonal (hι : ContinuousOn ι {1}ᶜ) {x : X} (w : Path (ι torusBase) x)
    (hw : ∀ t, w t = ι (diagonalArc t).1) (q : Path (ι torusBase) (ι torusBase))
    (hq : ∀ t : I, q t = ι (Circle.exp Real.pi, Circle.exp (Real.pi + 2 * Real.pi * t))) :
    ∃ (x' : X) (w' : Path (ι torusBase) x') (κ : Path x' x),
      (∀ t, w' t = ι (reflectTorus (diagonalArc t).1)) ∧
      (∀ t : I, κ t = ι (Circle.exp 1, Circle.exp (2 * t - 1))) ∧
      mk (w'.trans κ) = mk (q.trans w) := by
  let B : Set (ℝ × ℝ) := Ioo 0 (2 * Real.pi) ×ˢ univ
  have hB : Convex ℝ B := (convex_Ioo _ _).prod convex_univ
  have hmem : ∀ {v : ℝ × ℝ}, v ∈ B → (Circle.exp v.1, Circle.exp v.2) ≠ (1 : Circle × Circle) :=
    fun {v} hv e => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (Prod.ext_iff.1 e).1
    obtain ⟨h1, h2⟩ := hv.1
    rw [hm] at h1 h2
    have h3 : 0 < (m : ℝ) ∧ (m : ℝ) < 1 := by constructor <;> nlinarith [Real.pi_pos]
    have : 0 < m ∧ m < 1 := by exact_mod_cast h3
    omega
  let F : C(↥B, X) := ⟨fun v => ι (Circle.exp v.1.1, Circle.exp v.1.2),
    hι.comp_continuous (by fun_prop) fun v => hmem v.2⟩
  have hπ := Real.pi_gt_three
  have hθ : ∀ t : I, Real.pi + t * (1 - Real.pi) ∈ Ioo (0 : ℝ) (2 * Real.pi) := fun t => by
    constructor <;> nlinarith [t.2.1, t.2.2]
  let P₀ : ↥B := ⟨(Real.pi, -Real.pi), ⟨by constructor <;> linarith, trivial⟩⟩
  let P₁ : ↥B := ⟨(1, -1), ⟨by constructor <;> linarith, trivial⟩⟩
  let P₂ : ↥B := ⟨(Real.pi, Real.pi), ⟨by constructor <;> linarith, trivial⟩⟩
  let P₃ : ↥B := ⟨(1, 1), ⟨by constructor <;> linarith, trivial⟩⟩
  let aP : Path P₀ P₁ := ⟨⟨fun t => ⟨(Real.pi + t * (1 - Real.pi),
      -(Real.pi + t * (1 - Real.pi))), ⟨hθ t, trivial⟩⟩, by fun_prop⟩,
    Subtype.ext (by simp [P₀]), Subtype.ext (by simp [P₁])⟩
  let kP : Path P₁ P₃ := ⟨⟨fun t => ⟨(1, 2 * t - 1), ⟨by constructor <;> linarith, trivial⟩⟩,
    by fun_prop⟩, Subtype.ext (by simp [P₁]), Subtype.ext (by norm_num [P₃])⟩
  let qP : Path P₀ P₂ := ⟨⟨fun t => ⟨(Real.pi, 2 * Real.pi * t - Real.pi),
      ⟨by constructor <;> linarith, trivial⟩⟩, by fun_prop⟩,
    Subtype.ext (by simp [P₀]), Subtype.ext (Prod.ext rfl (by simp [P₂]; ring))⟩
  let wP : Path P₂ P₃ := ⟨⟨fun t => ⟨(Real.pi + t * (1 - Real.pi), Real.pi + t * (1 - Real.pi)),
      ⟨hθ t, trivial⟩⟩, by fun_prop⟩,
    Subtype.ext (by simp [P₂]), Subtype.ext (by simp [P₃])⟩
  have : ContractibleSpace ↥B := Convex.contractibleSpace hB ⟨_, P₀.2⟩
  have hh := (SimplyConnectedSpace.paths_homotopic (aP.trans kP) (qP.trans wP)).map F
  have hbase : ι torusBase = F P₀ := by
    show ι (_, _) = ι (_, _)
    exact congrArg ι (Prod.ext rfl (exp_eq_of_sub_eq 1 (by simp [P₀]; ring)))
  have hend : x = F P₃ := by
    rw [show x = w 1 from w.target.symm, hw]
    simp [F, P₃, diagonalArc]
  refine ⟨F P₁, (aP.map F.continuous).cast hbase rfl, (kP.map F.continuous).cast rfl hend,
    fun t => ?_, fun t => rfl, ?_⟩
  · simp [F, aP, reflectTorus, diagonalArc, Circle.exp_neg]
  · refine Path.Homotopic.Quotient.eq.2 ?_
    convert hh.pathCast hbase hend using 1
    · ext t
      simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, comp_apply]
      split_ifs <;> rfl
    · ext t
      simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, comp_apply]
      split_ifs
      · rw [hq]
        exact congrArg ι (Prod.ext rfl (exp_eq_of_sub_eq 1 (by simp [qP]; ring)))
      · rw [hw]
        rfl

/-- Generators fitting a torus give generators fitting its mirror image. -/
theorem HasTorusGenerators.reflect (h : HasTorusGenerators g ι)
    (he : Topology.IsOpenEmbedding fun z : ({1}ᶜ : Set (Circle × Circle)) => ι z) :
    HasTorusGenerators g (ι ∘ reflectTorus) := by
  have hι : ContinuousOn ι {1}ᶜ := continuousOn_iff_continuous_domRestrict.2 he.continuous
  have hinj : InjOn ι {1}ᶜ := injOn_iff_injective.2 he.injective
  have hbase : (ι ∘ reflectTorus) torusBase = ι torusBase :=
    congrArg ι (Prod.ext rfl (by
      rw [reflectTorus, torusBase, ← Circle.exp_neg]
      exact exp_eq_of_sub_eq (-1) (by push_cast; ring)))
  suffices H : ∀ (x₀ : X) (e : x₀ = ι torusBase), ∃ a b : Fin g → FundamentalGroup X x₀,
      CharacterVariety.IsStandardSurfaceGenerators a b ∧
      (∀ i : Fin g, (i : ℕ) = 0 → ∃ p q : Path x₀ x₀,
        FundamentalGroup.fromPath (mk p) = a i ∧ FundamentalGroup.fromPath (mk q) = b i ∧
        (∀ t : I, p t = ι (reflectTorus (Circle.exp (Real.pi + 2 * Real.pi * t),
          Circle.exp Real.pi))) ∧
        ∀ t : I, q t = ι (reflectTorus (Circle.exp Real.pi,
          Circle.exp (Real.pi + 2 * Real.pi * t)))) ∧
      (∀ i : Fin g, (i : ℕ) ≠ 0 → ∀ j : Fin 2,
        ∃ (x : X) (w : Path x₀ x) (c : Path x x),
          (∀ t, w t = ι (reflectTorus (diagonalArc t).1)) ∧
          (∀ t, c t ∉ (ι ∘ reflectTorus) '' {z | (z, 0) ∈ farTorus}) ∧
          FundamentalGroup.fromPath (mk ((w.trans c).trans w.symm)) = ![a i, b i] j) ∧
      ∀ i : Fin g, (i : ℕ) ≠ 0 → IsCrossingPair (ι ∘ reflectTorus) (a i) (b i) from
    H _ hbase
  rintro x₀ rfl
  obtain ⟨a, b, hab, hpq, hout, hcross⟩ := h
  rcases g with _ | n
  · exact ⟨a, b, hab, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨p, q, hp, hq, hpt, hqt⟩ := hpq 0 rfl
  have hflip : (Circle.exp Real.pi)⁻¹ = Circle.exp Real.pi := by
    rw [← Circle.exp_neg]
    exact exp_eq_of_sub_eq (-1) (by push_cast; ring)
  refine ⟨_, _, hab.reflect, fun i hi => ?_, fun i hi j => ?_, fun i hi => ?_⟩
  · obtain rfl : i = 0 := Fin.ext hi
    refine ⟨p, q.symm, hp, by rw [Fin.cases_zero, ← hq, FundamentalGroup.inv_def]; rfl,
      fun t => by rw [hpt, reflectTorus, hflip], fun t => ?_⟩
    rw [Path.symm_apply, comp_apply, hqt, reflectTorus, ← Circle.exp_neg]
    exact congrArg ι (Prod.ext rfl (exp_eq_of_sub_eq 2 (by
      rw [unitInterval.coe_symm_eq]; push_cast; ring)))
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 fun e : i = 0 => hi (congrArg Fin.val e)
    obtain ⟨x, w, c, hw, hc, he⟩ := hout k.rev.succ (by simp) j.rev
    obtain ⟨x', w', κ, hw', hκ, hh⟩ := exists_reflect_diagonal hι w hw q hqt
    refine ⟨x', w', (κ.trans c).trans κ.symm, hw', fun t => ?_, ?_⟩
    · rintro ⟨z, hz, e⟩
      have hz' := reflectTorus_mem_farTorus hz
      have hz1 : reflectTorus z ≠ 1 := fun e => one_notMem_farTorus (e ▸ hz')
      have hk : ∀ s : I, ι (reflectTorus z) ≠ κ s := fun s e => by
        rw [hκ] at e
        refine segment_notMem_farTorus s (hinj hz1 (fun e1 => ?_) e ▸ hz')
        obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (Prod.ext_iff.1 e1).1
        have hπ := Real.pi_gt_three
        have h1 : 0 < (m : ℝ) ∧ (m : ℝ) < 1 := by constructor <;> nlinarith
        have : 0 < m ∧ m < 1 := by exact_mod_cast h1
        omega
      simp only [comp_apply, Path.trans_apply, Path.symm_apply] at e
      split_ifs at e
      · exact hk _ e
      · exact hc _ ⟨_, hz', e⟩
      · exact hk _ e
    · suffices E : FundamentalGroup.fromPath
          (mk ((w'.trans ((κ.trans c).trans κ.symm)).trans w'.symm)) =
          (b 0)⁻¹ * ![a k.rev.succ, b k.rev.succ] j.rev * b 0 by
        rw [E]
        fin_cases j <;> simp
      rw [← he, ← hq]
      have hrev : ∀ {u v z : X} (γ : Path.Homotopic.Quotient u v)
          (δ : Path.Homotopic.Quotient v z), (γ.trans δ).symm = δ.symm.trans γ.symm := fun γ δ => by
        induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
        induction δ using Path.Homotopic.Quotient.ind with | mk δ => ?_
        simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
          Path.trans_symm]
      simp only [FundamentalGroup.mul_def, FundamentalGroup.inv_def, FundamentalGroup.fromPath,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hh ⊢
      calc ((mk w').trans (((mk κ).trans (mk c)).trans (mk κ).symm)).trans (mk w').symm
          = (((mk w').trans (mk κ)).trans (mk c)).trans
              ((mk w').trans (mk κ)).symm := by
            simp only [hrev, Path.Homotopic.Quotient.trans_assoc]
        _ = _ := by
            rw [hh]
            simp only [hrev, Path.Homotopic.Quotient.trans_assoc]
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 fun e : i = 0 => hi (congrArg Fin.val e)
    obtain ⟨y, p', q', d, f, hp', hq', havoid, hip, hiq, hmeet, hf, hf0, hev, hsign⟩ :=
      hcross k.rev.succ (by simp)
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    -- exchanging the axes is a quarter turn after conjugation
    let swap : ℂ → ℂ := fun z => Complex.I * conj z
    have hswap : Topology.IsOpenEmbedding swap :=
      (Homeomorph.mulLeft₀ Complex.I hI).isOpenEmbedding.comp
        Complex.conjLIE.toHomeomorph.isOpenEmbedding
    have hswap' : ∀ s : ℝ, swap s = s * Complex.I ∧ swap (s * Complex.I) = s := fun s => by
      simp [swap, mul_comm Complex.I, mul_assoc]
    refine ⟨y, q', p', q.trans d, f ∘ swap, ?_, ?_, fun t => ⟨?_, ?_⟩, hiq, hip,
      by rw [inter_comm, hmeet], hf.comp hswap, by simp [swap, hf0], ?_, fun o => ?_⟩
    · show _ = (b 0)⁻¹ * b k.rev.succ * b 0
      rw [← hq', ← hq]
      simp only [FundamentalGroup.mul_def, FundamentalGroup.inv_def, FundamentalGroup.fromPath,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc, Path.trans_symm]
    · show _ = (b 0)⁻¹ * a k.rev.succ * b 0
      rw [← hp', ← hq]
      simp only [FundamentalGroup.mul_def, FundamentalGroup.inv_def, FundamentalGroup.fromPath,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc, Path.trans_symm]
    · rintro ⟨z, hz, e⟩
      exact (havoid t).2 ⟨_, reflectTorus_mem_farTorus hz, e⟩
    · rintro ⟨z, hz, e⟩
      exact (havoid t).1 ⟨_, reflectTorus_mem_farTorus hz, e⟩
    · filter_upwards [hev] with t ⟨⟨s₁, h₁, e₁⟩, ⟨s₂, h₂, e₂⟩, ⟨s₃, h₃, e₃⟩, s₄, h₄, e₄⟩
      exact ⟨⟨s₃, h₃, by rw [e₃, comp_apply, (hswap' _).1]⟩,
        ⟨s₄, h₄, by rw [e₄, comp_apply, (hswap' _).1]⟩,
        ⟨s₁, h₁, by rw [e₁, comp_apply, (hswap' _).2]⟩,
        s₂, h₂, by rw [e₂, comp_apply, (hswap' _).2]⟩
    · have hι₁ : (ι ∘ reflectTorus) ∘ torusChart = (ι ∘ torusChart) ∘ conj := funext fun z =>
        congrArg ι (Prod.ext (by simp [reflectTorus, torusChart]) (by
          simp only [reflectTorus, torusChart, Complex.conj_im, ← Circle.exp_neg]
          exact exp_eq_of_sub_eq (-1) (by rw [Real.arctan_neg]; push_cast; ring)))
      have hrot : Topology.IsOpenEmbedding (f ∘ fun z : ℂ => Complex.I * z) :=
        hf.comp (Homeomorph.mulLeft₀ Complex.I hI).isOpenEmbedding
      have hturn : o.IsPositiveAt (f ∘ fun z : ℂ => Complex.I * z) 0 ↔ o.IsPositiveAt f 0 := by
        have := o.isPositiveAt_comp_left_iff isOpen_univ hf.continuous.continuousOn
          hf.injective.injOn (Homeomorph.mulLeft₀ Complex.I hI).isOpenEmbedding (mem_univ _)
          (by simpa using isPlaneOrientationPreservingAt_affine hI 0 0)
        simpa using this
      rw [hι₁, show f ∘ swap = (f ∘ fun z : ℂ => Complex.I * z) ∘ conj from rfl,
        o.isPositiveAt_conj_iff (isOpenEmbedding_comp_torusChart he),
        o.isPositiveAt_conj_iff hrot, hturn, hsign o]

end Canon.CassonHeegaard

end
