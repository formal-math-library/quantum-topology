/-
The Seifert fibration of Seifert blocks.
-/
import Canon.Lemmas.Manifold3.SeifertBlocks.Action
import Canon.Lemmas.Manifold3.SeifertIsotopy.BlocksFibration
import Canon.Lemmas.Manifold3.SeifertFibred.Projection
import Canon.Lemmas.Manifold3.SeifertFibred.Regime
import Canon.Manifold.ModelChangeEuclidean
import Canon.Manifold.Orientation.ModelChange

/-!
# The orbit fibration of Seifert blocks

The orbits of the circle action of Seifert blocks with positive `β i` are the fibres of a Seifert
fibration: around the core of the `i`-th solid torus it is fibred of type `(-b i, β i)`, and
around a circle over a point of the pants of type `(0, 1)`.

## Main definitions

* `Manifold3.SeifertBlocks.fibration`: the fibration by the orbits.
* `Manifold3.SeifertBlocks.coreTube`, `Manifold3.SeifertBlocks.regularTube`: its fibred tubes
  around the cores and around the circles over the points of the pants.

## Main results

* `Manifold3.SeifertBlocks.fibration_fibres_iff`: the fibres are the orbits.
* `Manifold3.SeifertBlocks.core_coreTube`, `Manifold3.SeifertBlocks.core_regularTube`.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b)

/-- The action of the angle zero is trivial. -/
theorem circleAction_zero (x : M) : B.circleAction 0 x = x := by
  rcases B.cover x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
  · rw [B.circleAction_pants 0 φ hz, add_zero]
  · rw [B.circleAction_torus]
    simp [torusShift]

/-- The action is additive in the angle. -/
theorem circleAction_add (s s' : ℝ) (x : M) :
    B.circleAction (s + s') x = B.circleAction s (B.circleAction s' x) := by
  rcases B.cover x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
  · simp only [B.circleAction_pants _ _ hz]
    congr 2
    ring
  · simp only [B.circleAction_torus, torusShift, mul_zero]
    congr 2
    ring

/-- The orbits of the circle action. -/
def orbits : Setoid M where
  r x y := ∃ s, B.circleAction s x = y
  iseqv :=
    { refl := fun x => ⟨0, B.circleAction_zero x⟩
      symm := fun {x _} ⟨s, hs⟩ =>
        ⟨-s, by rw [← hs, ← B.circleAction_add, neg_add_cancel, B.circleAction_zero]⟩
      trans := fun {x _ _} ⟨s, hs⟩ ⟨s', hs'⟩ =>
        ⟨s' + s, by rw [B.circleAction_add, hs, hs']⟩ }

/-- A point over the pants depends on the angle only. -/
theorem pants_arg_exp (φ : ℝ) {z : ℂ} (hz : z ∈ domain) :
    B.pants (Complex.arg (Circle.exp φ : ℂ), z) = B.pants (φ, z) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp φ))
  exact (B.pants_eq_iff _ _ _ _ hz hz).2 ⟨rfl, m, by linarith⟩

/-- The orbits in a solid torus. -/
theorem orbits_openTorus_iff {i : Fin 3} {q : ℕ} (hq : (q : ℤ) = β i) (c : ℂ × Circle) (x : M) :
    B.orbits (B.openTorus i c) x ↔ ∃ θ, x = B.openTorus i (tubeAct (-b i) q θ c) := by
  obtain ⟨w, u⟩ := c
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  have key : ∀ s : ℝ, B.circleAction s (B.openTorus i (w, Circle.exp t)) =
      B.openTorus i (tubeAct (-b i) q (Circle.exp (-s)) (w, Circle.exp t)) := fun s => by
    have hact : tubeAct (-b i) q (Circle.exp (-s)) (w, Circle.exp t) =
        (Complex.exp (((b i : ℝ) * s : ℝ) * Complex.I) * w, Circle.exp (t - β i * s)) := by
      refine Prod.ext ?_ ?_
      · simp only [tubeAct]
        rw [← Circle.exp_intCast_mul, Circle.coe_exp]
        push_cast
        ring_nf
      · simp only [tubeAct]
        rw [← Circle.exp_natCast_mul, ← Circle.exp_add, ← hq]
        push_cast
        ring_nf
    rw [hact, openTorus_exp, openTorus_exp, B.circleAction_torus]
    rfl
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨_, hs.symm.trans (key s)⟩
  · rintro ⟨θ, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective θ
    exact ⟨-s, by rw [key, neg_neg]⟩

/-- The orbits over a disc in the pants. -/
theorem orbits_openPants_iff {z₀ : ℂ} {r : ℝ} (hr : 0 < r) (hb : ball z₀ r ⊆ domain)
    (c : ℂ × Circle) (x : M) :
    B.orbits (B.openPants z₀ r c) x ↔ ∃ θ, x = B.openPants z₀ r (tubeAct 0 1 θ c) := by
  obtain ⟨ζ, u⟩ := c
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective u
  have hmem : discMap z₀ r ζ ∈ domain := hb (discMap_mem_ball z₀ hr ζ)
  have key : ∀ s : ℝ, B.circleAction s (B.openPants z₀ r (ζ, Circle.exp φ)) =
      B.openPants z₀ r (tubeAct 0 1 (Circle.exp s) (ζ, Circle.exp φ)) := fun s => by
    have hact : tubeAct 0 1 (Circle.exp s) (ζ, Circle.exp φ) = (ζ, Circle.exp (φ + s)) := by
      simp [tubeAct, Circle.exp_add, mul_comm]
    simp only [hact, openPants, B.pants_arg_exp _ hmem, B.circleAction_pants _ _ hmem]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨_, hs.symm.trans (key s)⟩
  · rintro ⟨θ, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective θ
    exact ⟨s, key s⟩

/-- A solid torus lies over its space of orbits. -/
theorem isTubeOver_orbits_openTorus {i : Fin 3} {q : ℕ} (hq : (q : ℤ) = β i) (hq0 : q ≠ 0) :
    IsTubeOver (Quotient.mk B.orbits) (-b i) q (B.openTorus i)
      fun ζ => Quotient.mk B.orbits (B.openTorus i (surjInv (tubeProj_surjective (p := -b i) hq0) ζ)) := by
  have hcop : IsCoprime (-b i) (q : ℤ) := ⟨-α i, -a i, by rw [hq]; linarith [B.det i]⟩
  refine ⟨B.isOpenEmbedding_openTorus i, hcop, hq0, fun ζ ζ' h => ?_, fun c => ?_,
    fun x ζ h => ?_⟩
  · obtain ⟨θ, hθ⟩ := (B.orbits_openTorus_iff hq _ _).1 (Quotient.exact h)
    rw [← surjInv_eq (tubeProj_surjective (p := -b i) hq0) ζ,
      ← surjInv_eq (tubeProj_surjective (p := -b i) hq0) ζ',
      (B.isOpenEmbedding_openTorus i).injective hθ, tubeProj_tubeAct]
  · refine Quotient.sound ((B.orbits_openTorus_iff hq _ _).2 ?_)
    obtain ⟨θ, hθ⟩ := (tubeProj_eq_iff hcop hq0).1
      (surjInv_eq (tubeProj_surjective hq0) (tubeProj (-b i) q c)).symm
    exact ⟨θ, by rw [← hθ]⟩
  · obtain ⟨θ, rfl⟩ := (B.orbits_openTorus_iff hq _ _).1 (Quotient.exact h.symm)
    exact mem_range_self _

/-- The circles over a disc in the pants lie over their space of orbits. -/
theorem isTubeOver_orbits_openPants {z₀ : ℂ} {r : ℝ} (hr : 0 < r) (hb : ball z₀ r ⊆ domain) :
    IsTubeOver (Quotient.mk B.orbits) 0 1 (B.openPants z₀ r)
      fun ζ => Quotient.mk B.orbits (B.openPants z₀ r (ζ, 1)) := by
  refine ⟨B.isOpenEmbedding_openPants hr hb, isCoprime_one_right, one_ne_zero, fun ζ ζ' h => ?_,
    fun c => ?_, fun x ζ h => ?_⟩
  · obtain ⟨θ, hθ⟩ := (B.orbits_openPants_iff hr hb _ _).1 (Quotient.exact h)
    have h1 := congrArg Prod.fst ((B.isOpenEmbedding_openPants hr hb).injective hθ)
    simpa [tubeAct] using h1.symm
  · refine Quotient.sound ((B.orbits_openPants_iff hr hb _ _).2 ⟨c.2⁻¹, congrArg _ ?_⟩)
    simp [tubeAct, tubeProj]
  · obtain ⟨θ, rfl⟩ := (B.orbits_openPants_iff hr hb _ _).1 (Quotient.exact h.symm)
    exact mem_range_self _

/-- Every point lies over the centre of a tube. -/
theorem exists_isTubeOver (hβ : ∀ i, 0 < β i) (x : M) :
    ∃ (k : ℤ) (n : ℕ) (φ : ℂ × Circle → M) (j : ℂ → Quotient B.orbits),
      IsTubeOver (Quotient.mk B.orbits) k n φ j ∧ Quotient.mk B.orbits x = j 0 := by
  rcases B.cover x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
  · obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 isOpen_domain z hz
    have hT := B.isTubeOver_orbits_openPants hr hb
    refine ⟨_, _, _, _, hT, Eq.trans ?_ (hT.apply_eq (0, Circle.exp φ) |>.trans ?_)⟩
    · rw [openPants, discMap_zero, B.pants_arg_exp φ hz]
    · simp [tubeProj]
  · have hq : ((β i).natAbs : ℤ) = β i := Int.natAbs_of_nonneg (hβ i).le
    have hq0 : (β i).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (hβ i).ne'
    refine ⟨_, _, _, _, B.isTubeOver_orbits_openTorus hq hq0, Eq.trans ?_
      ((B.isTubeOver_orbits_openTorus hq hq0).apply_eq (0, Circle.exp t) |>.trans ?_)⟩
    · rw [openTorus_exp]
    · simp [tubeProj, hq0]

/-- A compact manifold with an orientation is an orientable manifold. -/
theorem isOrientableManifold_of_orientation [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation (𝓡 3) M) : IsOrientableManifold M := by
  have hsc : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  let d := Manifold.OverHalfSpace.diffeomorph 3 M 1
  have : T2Space (Manifold.OverHalfSpace 3 M) := d.toHomeomorph.symm.isEmbedding.t2Space
  have : SecondCountableTopology (Manifold.OverHalfSpace 3 M) :=
    d.toHomeomorph.symm.isEmbedding.secondCountableTopology
  exact (IsOrientableManifold.of_isOrientable
    ⟨Manifold.OverHalfSpace.orientation 3 o⟩).of_homeomorph d.toHomeomorph.symm

variable [T2Space M] [CompactSpace M]

/-- The Seifert fibration by the orbits of the circle action. -/
def fibration (hβ : ∀ i, 0 < β i) : SeifertFibration M :=
  .ofLocalModels (isOrientableManifold_of_orientation o) (Setoid.ker (Quotient.mk B.orbits))
    fun x => by
      obtain ⟨k, n, φ, j, hφ, hx⟩ := B.exists_isTubeOver hβ x
      exact hφ.exists_nhds hx

/-- The fibres are the orbits. -/
theorem fibration_fibres_iff (hβ : ∀ i, 0 < β i) (x y : M) :
    (B.fibration hβ).fibres x y ↔ ∃ s, B.circleAction s x = y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- The fibred tube of radius one around the core of a solid torus. -/
def coreTube (hβ : ∀ i, 0 < β i) (i : Fin 3) : (B.fibration hβ).FibredTube :=
  ((B.isTubeOver_orbits_openTorus (Int.natAbs_of_nonneg (hβ i).le)
    (Int.natAbs_ne_zero.2 (hβ i).ne')).isTube (S := B.fibration hβ) rfl).toFibredTube one_pos

/-- The index of a core is `β i`. -/
theorem coreTube_α (hβ : ∀ i, 0 < β i) (i : Fin 3) : ((B.coreTube hβ i).α : ℤ) = β i :=
  Int.natAbs_of_nonneg (hβ i).le

/-- The core of the fibred tube is the core of the solid torus. -/
theorem core_coreTube (hβ : ∀ i, 0 < β i) (i : Fin 3) :
    (B.coreTube hβ i).core = range fun t => B.torus i (t, 0) := by
  ext x
  constructor
  · rintro ⟨⟨z, u⟩, hz, rfl⟩
    refine ⟨Complex.arg (u : ℂ), ?_⟩
    show _ = B.openTorus i ((1 : ℂ) * z, u)
    simp [openTorus, show (z : ℂ) = 0 from hz]
  · rintro ⟨t, rfl⟩
    refine ⟨(⟨0, mem_closedBall_self zero_le_one⟩, Circle.exp t), rfl, ?_⟩
    show B.openTorus i ((1 : ℂ) * 0, Circle.exp t) = _
    rw [mul_zero, openTorus_exp]

/-- The radius of a disc in the pants around one of their points. -/
def regularRadius {z : ℂ} (hz : z ∈ domain) : ℝ :=
  (Metric.isOpen_iff.1 isOpen_domain z hz).choose

/-- The fibred tube around the circle over a point of the pants. -/
def regularTube (hβ : ∀ i, 0 < β i) {z : ℂ} (hz : z ∈ domain) : (B.fibration hβ).FibredTube :=
  ((B.isTubeOver_orbits_openPants (r := regularRadius hz)
    (Metric.isOpen_iff.1 isOpen_domain z hz).choose_spec.1
    (Metric.isOpen_iff.1 isOpen_domain z hz).choose_spec.2).isTube
      (S := B.fibration hβ) rfl).toFibredTube one_pos

/-- A circle over a point of the pants is regular. -/
theorem regularTube_α (hβ : ∀ i, 0 < β i) {z : ℂ} (hz : z ∈ domain) :
    (B.regularTube hβ hz).α = 1 :=
  rfl

/-- The core of the fibred tube is the circle over the point. -/
theorem core_regularTube (hβ : ∀ i, 0 < β i) {z : ℂ} (hz : z ∈ domain) :
    (B.regularTube hβ hz).core = range fun φ => B.pants (φ, z) := by
  ext x
  constructor
  · rintro ⟨⟨ζ, u⟩, hζ, rfl⟩
    refine ⟨Complex.arg (u : ℂ), ?_⟩
    show _ = B.openPants z (regularRadius hz) ((1 : ℂ) * ζ, u)
    simp [openPants, show (ζ : ℂ) = 0 from hζ, discMap_zero]
  · rintro ⟨φ, rfl⟩
    refine ⟨(⟨0, mem_closedBall_self zero_le_one⟩, Circle.exp φ), rfl, ?_⟩
    show B.openPants z (regularRadius hz) ((1 : ℂ) * 0, Circle.exp φ) = _
    rw [mul_zero, openPants, discMap_zero, B.pants_arg_exp φ hz]

end Manifold3.SeifertBlocks

end
