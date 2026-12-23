import Canon.Skein.Surface.SimpleDiagram

/-!
# Vertical framed links over annuli, and model links in the thickened cylinder

A family of pairwise disjoint annuli in a space `F`, together with a height function on each,
gives a framed link in the thickening `F × (-1, 1)`: over the core circle of each annulus stands
a vertical band centred at the given heights.  The model cases live over the open cylinder
`Circle × ℝ`: the core circle at level `0`, two parallel circles, a circle whose level varies,
and the core circle carrying a band that lies flat in the surface.
-/

noncomputable section

open Set unitInterval Topology

namespace SurfaceFramedLink

variable {F : Type*} [TopologicalSpace F] {ι : Type} [Fintype ι]

/-- The framed link in `F × (-1, 1)` standing over the annuli `A k : Circle × [0, 1] → F`: the
`k`-th component sends `(θ, s, u)` to the point `A k (θ, u)` of `F` at the height
`(s - 1/2) / 2 + h k θ`.  Its `k`-th core is the middle circle `θ ↦ A k (θ, 1/2)` at the heights
`h k θ`, and its bands are vertical. -/
def verticalLink (A : ι → C(Circle × I, F))
    (hA : Function.Injective fun p : ι × (Circle × I) => A p.1 p.2) (h : ι → C(Circle, ℝ))
    (hh : ∀ k θ, |h k θ| ≤ 1 / 4) : FramedLink (F × Ioo (-1 : ℝ) 1) where
  ι := ι
  toFun k := ⟨fun x => (A k (x.1, x.2.2), ⟨((x.2.1 : ℝ) - 1 / 2) / 2 + h k x.1, by
    have := abs_le.1 (hh k x.1)
    constructor <;> linarith [x.2.1.2.1, x.2.1.2.2]⟩), by fun_prop⟩
  injective := by
    rintro ⟨k, θ, s, u⟩ ⟨k', θ', s', u'⟩ e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    obtain ⟨rfl, e₃⟩ := Prod.mk.inj (@hA (k, θ, u) (k', θ', u') e₁)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₃
    obtain rfl : s = s' :=
      Subtype.ext (by have := congrArg Subtype.val e₂; dsimp only at this; linarith)
    rfl

variable (A : ι → C(Circle × I, F))
  (hA : Function.Injective fun p : ι × (Circle × I) => A p.1 p.2) (h : ι → C(Circle, ℝ))
  (hh : ∀ k θ, |h k θ| ≤ 1 / 4)

/-- The framed link `verticalLink A hA h hh` is vertical. -/
theorem isVertical_verticalLink : IsVertical (verticalLink A hA h hh) := fun _ _ _ => rfl

/-- The `k`-th core of `verticalLink A hA h hh` is the middle circle `θ ↦ A k (θ, 1/2)` of the
`k`-th annulus. -/
theorem core_verticalLink (k : ι) (θ : Circle) :
    core (verticalLink A hA h hh) k θ = A k (θ, ⟨1 / 2, by norm_num, by norm_num⟩) :=
  rfl

/-- The middle point over `θ` of the `k`-th band of `verticalLink A hA h hh` has height `h k θ`. -/
theorem height_verticalLink (k : ι) (θ : Circle) :
    ((verticalLink A hA h hh).toFun k
      (θ, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)).2 = h k θ := by
  change ((1 / 2 : ℝ) - 1 / 2) / 2 + h k θ = h k θ
  norm_num

/-- In a Hausdorff space, the image of each core of `verticalLink A hA h hh` is a simple closed
curve. -/
theorem isSimpleClosedCurve_range_core_verticalLink [T2Space F] (k : ι) :
    Surface.IsSimpleClosedCurve (range (core (verticalLink A hA h hh) k)) := by
  refine ⟨fun θ => A k (θ, ⟨1 / 2, by norm_num, by norm_num⟩), ?_, rfl⟩
  refine (Continuous.isClosedEmbedding (by fun_prop) fun θ θ' e => ?_).isEmbedding
  exact (Prod.mk.inj (Prod.mk.inj (@hA (k, θ, _) (k, θ', _) e)).2).1

/-- The annulus `Circle × [c - 1/2, c + 1/2]` in the open cylinder `Circle × ℝ`. -/
def cylinderAnnulus (c : ℝ) : C(Circle × I, Circle × ℝ) :=
  ⟨fun p => (p.1, c + ((p.2 : ℝ) - 1 / 2)), by fun_prop⟩

/-- The annulus `cylinderAnnulus c` is injective. -/
theorem cylinderAnnulus_injective (c : ℝ) : Function.Injective (cylinderAnnulus c) := by
  rintro ⟨θ, u⟩ ⟨θ', u'⟩ e
  obtain ⟨rfl, e'⟩ := Prod.mk.inj e
  obtain rfl : u = u' := Subtype.ext (by linarith)
  rfl

/-- The core circle `Circle × {0}` of the open cylinder, at level `0` of the thickening, with
its vertical band. -/
def cylinderKnot : FramedLink ((Circle × ℝ) × Ioo (-1 : ℝ) 1) :=
  verticalLink (fun _ : Unit => cylinderAnnulus 0)
    (fun p q e => Prod.ext rfl (cylinderAnnulus_injective 0 e)) (fun _ => .const _ 0)
    fun _ _ => by simp only [ContinuousMap.const_apply, abs_zero]; norm_num

/-- The two parallel circles `Circle × {0}` and `Circle × {2}` of the open cylinder, both at
level `0` of the thickening, with their vertical bands. -/
def cylinderPair : FramedLink ((Circle × ℝ) × Ioo (-1 : ℝ) 1) :=
  verticalLink (fun k : Fin 2 => cylinderAnnulus (2 * (k : ℕ)))
    (by
      rintro ⟨k, θ, u⟩ ⟨k', θ', u'⟩ e
      obtain ⟨rfl, e'⟩ := Prod.mk.inj e
      have hk : ((k : ℕ) : ℝ) = (k' : ℕ) ∨ ((k : ℕ) : ℝ) + 1 ≤ (k' : ℕ) ∨
          ((k' : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by
        rcases lt_trichotomy (k : ℕ) (k' : ℕ) with hlt | heq | hlt
        · exact Or.inr (Or.inl (by exact_mod_cast hlt))
        · exact Or.inl (by exact_mod_cast heq)
        · exact Or.inr (Or.inr (by exact_mod_cast hlt))
      have e'' : 2 * ((k : ℕ) : ℝ) + ((u : ℝ) - 1 / 2) = 2 * ((k' : ℕ) : ℝ) + ((u' : ℝ) - 1 / 2) :=
        e'
      rcases hk with hk | hk | hk
      · obtain rfl : k = k' := Fin.ext (by exact_mod_cast hk)
        obtain rfl : u = u' := Subtype.ext (by linarith)
        rfl
      · linarith [u.2.1, u.2.2, u'.2.1, u'.2.2]
      · linarith [u.2.1, u.2.2, u'.2.1, u'.2.2])
    (fun _ => .const _ 0)
    fun _ _ => by simp only [ContinuousMap.const_apply, abs_zero]; norm_num

/-- The core circle of the open cylinder with its vertical band, pushed to the varying height
`Im θ / 4` over the point `θ`: it passes through level `0` without staying at one level. -/
def tiltedCylinderKnot : FramedLink ((Circle × ℝ) × Ioo (-1 : ℝ) 1) :=
  verticalLink (fun _ : Unit => cylinderAnnulus 0)
    (fun p q e => Prod.ext rfl (cylinderAnnulus_injective 0 e))
    (fun _ => ⟨fun θ => (θ : ℂ).im / 4, by fun_prop⟩) fun _ θ => by
      have h₁ : |(θ : ℂ).im| ≤ ‖(θ : ℂ)‖ := Complex.abs_im_le_norm _
      rw [Circle.norm_coe] at h₁
      change |(θ : ℂ).im / 4| ≤ 1 / 4
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith

/-- The core circle of the open cylinder at level `0`, carrying the band
`Circle × [-1/4, 1/4] × {0}` that lies flat in the surface instead of standing vertically. -/
def flatCylinderKnot : FramedLink ((Circle × ℝ) × Ioo (-1 : ℝ) 1) where
  ι := Unit
  toFun _ := ⟨fun x => ((x.1, (x.2.1 : ℝ) - 1 / 2), ⟨(x.2.2 : ℝ) - 1 / 2, by
    constructor <;> linarith [x.2.2.2.1, x.2.2.2.2]⟩), by fun_prop⟩
  injective := by
    rintro ⟨⟨⟩, θ, s, u⟩ ⟨⟨⟩, θ', s', u'⟩ e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    obtain ⟨rfl, e₃⟩ := Prod.mk.inj e₁
    obtain rfl : s = s' := Subtype.ext (by linarith)
    obtain rfl : u = u' :=
      Subtype.ext (by have := congrArg Subtype.val e₂; dsimp only at this; linarith)
    rfl

/-- The core of `flatCylinderKnot` is the circle `θ ↦ (θ, 0)` of the open cylinder. -/
theorem core_flatCylinderKnot (k : flatCylinderKnot.ι) (θ : Circle) :
    core flatCylinderKnot k θ = (θ, 0) :=
  Prod.ext rfl (by change (1 / 2 : ℝ) - 1 / 2 = 0; norm_num)

/-- The middle points of the band of `flatCylinderKnot` lie at the height `0`. -/
theorem height_flatCylinderKnot (k : flatCylinderKnot.ι) (θ : Circle) :
    ((flatCylinderKnot.toFun k
      (θ, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)).2 : ℝ) = 0 := by
  change (1 / 2 : ℝ) - 1 / 2 = 0
  norm_num

/-- The image of the core of `flatCylinderKnot` is a simple closed curve. -/
theorem isSimpleClosedCurve_range_core_flatCylinderKnot (k : flatCylinderKnot.ι) :
    Surface.IsSimpleClosedCurve (range (core flatCylinderKnot k)) := by
  refine ⟨fun θ => (θ, (0 : ℝ)), ?_, ?_⟩
  · exact (Continuous.isClosedEmbedding (by fun_prop) fun a b e => (Prod.mk.inj e).1).isEmbedding
  · exact congrArg range (funext fun θ => (core_flatCylinderKnot k θ).symm)

/-- The framed link `flatCylinderKnot` is not vertical. -/
theorem not_isVertical_flatCylinderKnot : ¬IsVertical flatCylinderKnot := fun hv => by
  have e := congrArg Prod.snd (hv () 1 0)
  have e' : ((1 + 2 * ((0 : I) : ℝ)) / 4 : ℝ) - 1 / 2 = 1 / 2 - 1 / 2 := e
  norm_num at e'

end SurfaceFramedLink
