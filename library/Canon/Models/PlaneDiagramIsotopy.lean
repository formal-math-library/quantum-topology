import Canon.Topology.Knot.Khovanov.Diagram
import Mathlib.Topology.TietzeExtension

open Set

noncomputable section

namespace PlaneDiagramIsotopy

open Khovanov

/-- The vertical shear of `(ℝ × ℝ) × ℝ` by `t f`: the point `(p, z)` goes to `(p, z + t f p)`.
It keeps every vertical fibre and the order of heights in it.

See more: none printed; plumbing for PlaneDiagram.Isotopic / IsotopicIn
Catalogue: none; auxiliary to qt-def-conway-coefficients. -/
def verticalShear (f : ℝ × ℝ → ℝ) (hf : Continuous f) (t : ℝ) :
    ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ) where
  toFun y := (y.1, y.2 + t * f y.1)
  invFun y := (y.1, y.2 - t * f y.1)
  left_inv y := by simp
  right_inv y := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The vertical shear moves the height by `t f p` and keeps the point of the plane.

See more: none printed; plumbing for PlaneDiagram.Isotopic / IsotopicIn
Catalogue: none; auxiliary to qt-def-conway-coefficients. -/
theorem verticalShear_apply (f : ℝ × ℝ → ℝ) (hf : Continuous f) (t : ℝ) (y : (ℝ × ℝ) × ℝ) :
    verticalShear f hf t y = (y.1, y.2 + t * f y.1) := rfl

/-- The time-`t` shear depends continuously on `t` and on the point.

See more: none printed; plumbing for PlaneDiagram.Isotopic / IsotopicIn
Catalogue: none; auxiliary to qt-def-conway-coefficients. -/
theorem continuous_verticalShear (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun p : unitInterval × ((ℝ × ℝ) × ℝ) =>
      verticalShear f hf (p.1 : ℝ) p.2) := by
  simp only [verticalShear_apply]
  exact (continuous_snd.fst).prodMk (continuous_snd.snd.add
    ((continuous_subtype_val.comp continuous_fst).mul (hf.comp continuous_snd.fst)))

/-- At time `0` the shear is the identity.

See more: none printed; plumbing for PlaneDiagram.Isotopic / IsotopicIn
Catalogue: none; auxiliary to qt-def-conway-coefficients. -/
theorem verticalShear_zero (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    verticalShear f hf ((0 : unitInterval) : ℝ) = Homeomorph.refl _ := by
  ext y <;> simp [verticalShear_apply]

/-- `IsotopicIn K` is transitive: follow the first isotopy and then, at the same time, the second.

See more: none printed; plumbing for PlaneDiagram.Isotopic / IsotopicIn
Catalogue: none; auxiliary to qt-def-conway-coefficients. -/
theorem isotopicIn_trans {K : Set (ℝ × ℝ)} {D D' D'' : PlaneDiagram}
    (h₁ : D.IsotopicIn K D') (h₂ : D'.IsotopicIn K D'') : D.IsotopicIn K D'' := by
  obtain ⟨h, hc, h0, hK, σ, hσ⟩ := h₁
  obtain ⟨h', hc', h0', hK', σ', hσ'⟩ := h₂
  refine ⟨fun t => (h t).trans (h' t), ?_, ?_, ?_, σ.trans σ', fun i => ?_⟩
  · exact hc'.comp (continuous_fst.prodMk hc)
  · ext y <;> simp [h0, h0']
  · intro t y hy
    show h' t (h t y) = y
    rw [hK t y hy, hK' t y hy]
  · obtain ⟨φ, hφm, hφp, hφ⟩ := hσ i
    obtain ⟨φ', hφm', hφp', hφ'⟩ := hσ' (σ i)
    refine ⟨φ.trans φ', hφm'.comp hφm, fun s => ?_, fun s => ?_⟩
    · show φ' (φ (s + 1)) = φ' (φ s) + 1
      rw [hφp, hφp']
    · show h' 1 (h 1 (D.toFun i s)) = D''.toFun (σ' (σ i)) (φ' (φ s))
      rw [hφ, hφ']

/-- Planar isotopy `Isotopic` is transitive: follow the first isotopy and then, at the same
time, the second; both keep fibres and the order of heights in a fibre, so their composite does.

See more: none printed; plumbing for PlaneDiagram.Isotopic / IsotopicIn
Catalogue: none; auxiliary to qt-def-conway-coefficients. -/
theorem isotopic_trans {D D' D'' : PlaneDiagram}
    (h₁ : D.Isotopic D') (h₂ : D'.Isotopic D'') : D.Isotopic D'' := by
  obtain ⟨h, hc, h0, hF, σ, hσ⟩ := h₁
  obtain ⟨h', hc', h0', hF', σ', hσ'⟩ := h₂
  refine ⟨fun t => (h t).trans (h' t), ?_, ?_, fun t y y' => ⟨?_, fun he hl => ?_⟩,
    σ.trans σ', fun i => ?_⟩
  · exact hc'.comp (continuous_fst.prodMk hc)
  · ext y <;> simp [h0, h0']
  · show (h' t (h t y)).1 = (h' t (h t y')).1 ↔ y.1 = y'.1
    rw [(hF' t (h t y) (h t y')).1, (hF t y y').1]
  · show (h' t (h t y)).2 < (h' t (h t y')).2
    exact (hF' t _ _).2 ((hF t y y').1.2 he) ((hF t y y').2 he hl)
  · obtain ⟨φ, hφm, hφp, hφ⟩ := hσ i
    obtain ⟨φ', hφm', hφp', hφ'⟩ := hσ' (σ i)
    refine ⟨φ.trans φ', hφm'.comp hφm, fun s => ?_, fun s => ?_⟩
    · show φ' (φ (s + 1)) = φ' (φ s) + 1
      rw [hφp, hφp']
    · show h' 1 (h 1 (D.toFun i s)) = D''.toFun (σ' (σ i)) (φ' (φ s))
      rw [hφ, hφ']

/-- Two diagrams with the same number of components, whose components have the same
projections to the plane and heights differing by `f` of the projected point (`f` continuous),
are planar isotopic, by the vertical shear.

See more: none printed; plumbing for PlaneDiagram.Isotopic / IsotopicIn
Catalogue: none; auxiliary to qt-def-conway-coefficients. -/
theorem isotopic_of_verticalShear {D D' : PlaneDiagram} (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (hn : D.n = D'.n) (h : ∀ i s, D'.toFun (finCongr hn i) s =
      ((D.toFun i s).1, (D.toFun i s).2 + f (D.toFun i s).1)) :
    D.Isotopic D' := by
  refine ⟨fun t => verticalShear f hf (t : ℝ), continuous_verticalShear f hf,
    verticalShear_zero f hf, fun t y y' => ⟨by simp [verticalShear_apply], fun he hl => ?_⟩,
    finCongr hn, fun i => ⟨Homeomorph.refl ℝ, strictMono_id, fun s => rfl, fun s => ?_⟩⟩
  · simp only [verticalShear_apply, he]
    linarith
  · rw [h]
    simp [verticalShear_apply]

/-- Two diagrams with the same number of components, whose components have the same
projections to the plane and heights differing by `f` of the projected point, `f` continuous and
zero off the interior of `K`, are isotopic by an isotopy fixed off the cylinder over the interior
of `K` (the vertical shear).

See more: none printed; plumbing for PlaneDiagram.Isotopic / IsotopicIn
Catalogue: none; auxiliary to qt-def-conway-coefficients. -/
theorem isotopicIn_of_verticalShear {K : Set (ℝ × ℝ)} {D D' : PlaneDiagram} (f : ℝ × ℝ → ℝ)
    (hf : Continuous f) (hK : ∀ p, p ∉ interior K → f p = 0) (hn : D.n = D'.n)
    (h : ∀ i s, D'.toFun (finCongr hn i) s =
      ((D.toFun i s).1, (D.toFun i s).2 + f (D.toFun i s).1)) :
    D.IsotopicIn K D' := by
  refine ⟨fun t => verticalShear f hf (t : ℝ), continuous_verticalShear f hf,
    verticalShear_zero f hf, fun t y hy => ?_, finCongr hn,
    fun i => ⟨Homeomorph.refl ℝ, strictMono_id, fun s => rfl, fun s => ?_⟩⟩
  · simp [verticalShear_apply, hK _ hy]
  · rw [h]
    simp [verticalShear_apply]

/-- A continuous `1`-periodic function `g i t` on the parameters of a diagram, which takes equal
values at parameters over the same point of the plane, is `f` of the projected point for a
continuous function `f` on the whole plane. (The projection of the compact parameter space onto
the picture is a quotient map; the descended function is extended off the closed picture by the
Tietze extension theorem.)

See more: none printed; plumbing for PlaneDiagram.Isotopic / IsotopicIn
Catalogue: none; auxiliary to qt-def-conway-coefficients. -/
theorem exists_continuous_comp_toFun (D : PlaneDiagram) (g : Fin D.n → ℝ → ℝ)
    (hg : ∀ i, Continuous (g i)) (hp : ∀ i, Function.Periodic (g i) 1)
    (hfac : ∀ i j s t, (D.toFun i s).1 = (D.toFun j t).1 → g i s = g j t) :
    ∃ f : ℝ × ℝ → ℝ, Continuous f ∧ ∀ i t, f (D.toFun i t).1 = g i t := by
  let P : Fin D.n × Icc (0 : ℝ) 1 → ℝ × ℝ := fun p => (D.toFun p.1 p.2).1
  have hPc : Continuous P := continuous_prod_of_discrete_left.2 fun i =>
    ((D.smooth i).continuous.fst).comp continuous_subtype_val
  have hS : IsClosed (range P) := (isCompact_range hPc).isClosed
  let P' : C(Fin D.n × Icc (0 : ℝ) 1, range P) := ⟨fun p => ⟨P p, p, rfl⟩,
    hPc.subtype_mk _⟩
  have hsurj : Function.Surjective P' := fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩
  have hq := Topology.IsQuotientMap.of_surjective_continuous hsurj P'.continuous
  let G : C(Fin D.n × Icc (0 : ℝ) 1, ℝ) := ⟨fun p => g p.1 p.2,
    continuous_prod_of_discrete_left.2 fun i => (hg i).comp continuous_subtype_val⟩
  have hG : Function.FactorsThrough G P' := fun a b hab =>
    hfac _ _ _ _ (congrArg Subtype.val hab)
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hS (hq.lift G hG)
  refine ⟨F, F.continuous, fun i t => ?_⟩
  have ht : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have e1 : D.toFun i t = D.toFun i (Int.fract t) := by
    rw [Int.fract, ← (D.periodic i).sub_int_mul_eq ⌊t⌋ (x := t), mul_one]
  have e2 : g i t = g i (Int.fract t) := by
    rw [Int.fract, ← (hp i).sub_int_mul_eq ⌊t⌋ (x := t), mul_one]
  have e3 : F (D.toFun i (Int.fract t)).1 = hq.lift G hG (P' (i, ⟨Int.fract t, ht⟩)) := by
    rw [← hF]
    rfl
  rw [e1, e2, e3]
  exact congrArg (fun h : C(Fin D.n × Icc (0 : ℝ) 1, ℝ) => h (i, ⟨Int.fract t, ht⟩))
    (hq.lift_comp G hG)

end PlaneDiagramIsotopy
