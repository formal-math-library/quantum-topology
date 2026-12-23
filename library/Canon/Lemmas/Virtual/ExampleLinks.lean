/-
Explicit links in the thickened sphere and in the thickened torus.  Support for the tests on
links in thickened surfaces.
-/
import Canon.Lemmas.Virtual.Curves
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Explicit links in thickened surfaces  It builds, as values of `Knot.Link` in a product `S × unitInterval`:

* `unknotS2`: the equator of the sphere at level one half;
* `stackedS2`: two copies of the equator at levels one third and two thirds (their shadows
  coincide, so the projection to the sphere is not generic);
* `splitS2`: two circles of latitude, in the northern and in the southern hemisphere, at level
  one half;
* `torusMeridianLink`, `torusLongitudeLink`: the two coordinate circles of the torus
  `Circle × Circle` at level one half;
* `virtualHopf`: the meridian at level two thirds and the longitude at level one third; their
  shadows meet in exactly one point;
* `sumEquators`: the equator of each of two disjoint spheres, at level one half.

Each comes with the proof that it lies in the interior of the thickened surface.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Virtual.Witnesses

attribute [local instance] fact_finrank_three finrank_real_complex_fact'

/-- The unit sphere of `ℝ³` is connected. -/
theorem connectedSpace_S2 : ConnectedSpace S2 := by
  have h : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact isConnected_iff_connectedSpace.1 (isConnected_sphere h 0 zero_le_one)

/-- A smooth function from the line to the real numbers with values in `[0, 1]` is smooth as a
map to the unit interval. -/
theorem contMDiff_unitInterval_mk {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ t, f t ∈ unitInterval) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (fun t => (⟨f t, h t⟩ : unitInterval)) := by
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  exact ⟨hf.continuous.subtype_mk h, hf.contMDiff⟩

/-- The point of the unit interval at one third, one half and two thirds. -/
def third : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩

def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

def twoThirds : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩

theorem third_ne_twoThirds : third ≠ twoThirds := by
  intro h
  have := congrArg Subtype.val h
  norm_num [third, twoThirds] at this

theorem third_mem_Ioo : 0 < (third : ℝ) ∧ (third : ℝ) < 1 := by
  constructor <;> norm_num [third]

theorem half_mem_Ioo : 0 < (half : ℝ) ∧ (half : ℝ) < 1 := by
  constructor <;> norm_num [half]

theorem twoThirds_mem_Ioo : 0 < (twoThirds : ℝ) ∧ (twoThirds : ℝ) < 1 := by
  constructor <;> norm_num [twoThirds]

/-- The equator `t ↦ (cos t, sin t, 0)` of the unit sphere. -/
def equator : ℝ → S2 := latitude 1 0 (by norm_num)

/-- The unknot in the thickened sphere: the equator at level one half. -/
def unknotS2 : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S2 × unitInterval) 1 :=
  shadowLink (fun _ => equator) (fun _ _ => half)
    (fun _ => contMDiff_latitude _ _ _) (fun _ => contMDiff_const)
    (fun _ => periodic_latitude _ _ _) (fun _ _ => rfl)
    (fun _ t => Or.inl (mfderiv_latitude_ne_zero _ _ _ one_ne_zero t))
    (fun i j _ _ h _ => ⟨Subsingleton.elim i j, latitude_inj _ _ _ one_ne_zero h⟩)

/-- Two copies of the equator, at levels one third and two thirds: a link whose shadows
coincide. -/
def stackedS2 : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S2 × unitInterval) 2 :=
  shadowLink (fun _ => equator) (fun i _ => if i = 0 then third else twoThirds)
    (fun _ => contMDiff_latitude _ _ _) (fun _ => contMDiff_const)
    (fun _ => periodic_latitude _ _ _) (fun _ _ => rfl)
    (fun _ t => Or.inl (mfderiv_latitude_ne_zero _ _ _ one_ne_zero t))
    (fun i j _ _ h hh => by
      refine ⟨?_, latitude_inj _ _ _ one_ne_zero h⟩
      fin_cases i <;> fin_cases j <;> simp_all [third_ne_twoThirds, third_ne_twoThirds.symm])

/-- The heights `3/5` and `-3/5` of the two circles of latitude of the split link. -/
def splitHeight (i : Fin 2) : ℝ := if i = 0 then 3 / 5 else -(3 / 5)

theorem splitHeight_sq (i : Fin 2) : (4 / 5 : ℝ) ^ 2 + splitHeight i ^ 2 = 1 := by
  fin_cases i <;> norm_num [splitHeight]

theorem splitHeight_injective : Function.Injective splitHeight := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [splitHeight] at h)

/-- The split link in the thickened sphere: the circles of latitude at heights `3/5` and `-3/5`,
both at level one half. -/
def splitS2 : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S2 × unitInterval) 2 :=
  shadowLink (fun i => latitude (4 / 5) (splitHeight i) (splitHeight_sq i)) (fun _ _ => half)
    (fun _ => contMDiff_latitude _ _ _) (fun _ => contMDiff_const)
    (fun _ => periodic_latitude _ _ _) (fun _ _ => rfl)
    (fun _ t => Or.inl (mfderiv_latitude_ne_zero _ _ _ (by norm_num) t))
    (fun i j s t h _ => by
      have hz : splitHeight i = splitHeight j := by
        have := congrArg (fun x : S2 => (x : EuclideanSpace ℝ (Fin 3)) 2) h
        simpa [latitude_coord_two] using this
      have hij : i = j := splitHeight_injective hz
      subst hij
      exact ⟨rfl, latitude_inj _ _ _ (by norm_num) h⟩)

/-- The meridian `t ↦ (e^{it}, 1)` of the torus `Circle × Circle`. -/
def torusMeridian (t : ℝ) : Circle × Circle := (Circle.exp t, 1)

/-- The longitude `t ↦ (1, e^{it})` of the torus `Circle × Circle`. -/
def torusLongitude (t : ℝ) : Circle × Circle := (1, Circle.exp t)

theorem contMDiff_torusMeridian :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ torusMeridian :=
  contMDiff_circleExp.prodMk contMDiff_const

theorem contMDiff_torusLongitude :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ torusLongitude :=
  contMDiff_const.prodMk contMDiff_circleExp

theorem periodic_torusMeridian : Function.Periodic torusMeridian (2 * Real.pi) := by
  intro t
  simp [torusMeridian]

theorem periodic_torusLongitude : Function.Periodic torusLongitude (2 * Real.pi) := by
  intro t
  simp [torusLongitude]

/-- The differential of the meridian of the torus vanishes nowhere. -/
theorem mfderiv_torusMeridian_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) torusMeridian t ≠ 0 := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine mfderiv_ne_zero_of_comp (g := Prod.fst) (I' := 𝓡 1)
    ((contMDiff_fst.mdifferentiable hn) _) ((contMDiff_torusMeridian.mdifferentiable hn) t) ?_
  exact Manifold.mfderiv_circleExp_ne_zero t

/-- The differential of the longitude of the torus vanishes nowhere. -/
theorem mfderiv_torusLongitude_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) torusLongitude t ≠ 0 := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine mfderiv_ne_zero_of_comp (g := Prod.snd) (I' := 𝓡 1)
    ((contMDiff_snd.mdifferentiable hn) _) ((contMDiff_torusLongitude.mdifferentiable hn) t) ?_
  exact Manifold.mfderiv_circleExp_ne_zero t

theorem torusMeridian_inj {s t : ℝ} (h : torusMeridian s = torusMeridian t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  circleExp_inj (congrArg Prod.fst h)

theorem torusLongitude_inj {s t : ℝ} (h : torusLongitude s = torusLongitude t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  circleExp_inj (congrArg Prod.snd h)

/-- The meridian of the torus at level one half of the thickened torus. -/
def torusMeridianLink :
    Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) 1 :=
  shadowLink (fun _ => torusMeridian) (fun _ _ => half)
    (fun _ => contMDiff_torusMeridian) (fun _ => contMDiff_const)
    (fun _ => periodic_torusMeridian) (fun _ _ => rfl)
    (fun _ t => Or.inl (mfderiv_torusMeridian_ne_zero t))
    (fun i j _ _ h _ => ⟨Subsingleton.elim i j, torusMeridian_inj h⟩)

/-- The longitude of the torus at level one half of the thickened torus. -/
def torusLongitudeLink :
    Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) 1 :=
  shadowLink (fun _ => torusLongitude) (fun _ _ => half)
    (fun _ => contMDiff_torusLongitude) (fun _ => contMDiff_const)
    (fun _ => periodic_torusLongitude) (fun _ _ => rfl)
    (fun _ t => Or.inl (mfderiv_torusLongitude_ne_zero t))
    (fun i j _ _ h _ => ⟨Subsingleton.elim i j, torusLongitude_inj h⟩)

/-- The two shadow curves of the virtual Hopf link: the meridian and the longitude. -/
def hopfShadow (i : Fin 2) : ℝ → Circle × Circle :=
  if i = 0 then torusMeridian else torusLongitude

/-- The two levels of the virtual Hopf link: the meridian lies above the longitude. -/
def hopfLevel (i : Fin 2) : unitInterval := if i = 0 then twoThirds else third

theorem hopfLevel_injective : Function.Injective hopfLevel := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd h third_ne_twoThirds | exact absurd h.symm third_ne_twoThirds

/-- The virtual Hopf link in the thickened torus: the meridian at level two thirds and the
longitude at level one third. -/
def virtualHopf :
    Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) 2 :=
  shadowLink hopfShadow (fun i _ => hopfLevel i)
    (fun i => by fin_cases i; exacts [contMDiff_torusMeridian, contMDiff_torusLongitude])
    (fun _ => contMDiff_const)
    (fun i => by fin_cases i; exacts [periodic_torusMeridian, periodic_torusLongitude])
    (fun _ _ => rfl)
    (fun i t => by
      fin_cases i
      exacts [Or.inl (mfderiv_torusMeridian_ne_zero t), Or.inl (mfderiv_torusLongitude_ne_zero t)])
    (fun i j s t h hh => by
      have hij : i = j := hopfLevel_injective hh
      subst hij
      refine ⟨rfl, ?_⟩
      fin_cases i
      exacts [torusMeridian_inj h, torusLongitude_inj h])

/-- The two shadow curves of the split pair of unknots: the equator of each of two spheres. -/
def sumShadow (i : Fin 2) (t : ℝ) : S2 ⊕ S2 :=
  if i = 0 then Sum.inl (equator t) else Sum.inr (equator t)

theorem contMDiff_sumShadow (i : Fin 2) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (sumShadow i) := by
  fin_cases i
  · exact ContMDiff.inl.comp (contMDiff_latitude _ _ _)
  · exact ContMDiff.inr.comp (contMDiff_latitude _ _ _)

theorem mfderiv_sumShadow_ne_zero (i : Fin 2) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (sumShadow i) t ≠ 0 := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) equator t :=
    (contMDiff_latitude _ _ _).mdifferentiable hn t
  fin_cases i
  · intro h0
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (Sum.inl ∘ equator) t = 0 at h0
    rw [mfderiv_comp t (ContMDiff.inl.mdifferentiable hn _) he,
      mfderiv_sumInl (p := Sum.inl (equator t))] at h0
    exact mfderiv_latitude_ne_zero _ _ _ one_ne_zero t h0
  · intro h0
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (Sum.inr ∘ equator) t = 0 at h0
    rw [mfderiv_comp t (ContMDiff.inr.mdifferentiable hn _) he, mfderiv_sumInr] at h0
    exact mfderiv_latitude_ne_zero _ _ _ one_ne_zero t h0

/-- The split pair of unknots: the equator of each of two disjoint spheres, at level one half. -/
def sumEquators : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) ((S2 ⊕ S2) × unitInterval) 2 :=
  shadowLink sumShadow (fun _ _ => half) contMDiff_sumShadow (fun _ => contMDiff_const)
    (fun i t => by
      fin_cases i <;> simp [sumShadow, equator, periodic_latitude _ _ _ t])
    (fun _ _ => rfl)
    (fun i t => Or.inl (mfderiv_sumShadow_ne_zero i t))
    (fun i j s t h _ => by
      fin_cases i <;> fin_cases j <;> simp [sumShadow] at h
      · exact ⟨rfl, latitude_inj _ _ _ one_ne_zero h⟩
      · exact ⟨rfl, latitude_inj _ _ _ one_ne_zero h⟩)

/-- In the thickening of a disjoint union of connected spaces, two points over the first summand
lie in one connected component. -/
theorem inl_mem_connectedComponent {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace X] (x x' : X) (z z' : unitInterval) :
    ((Sum.inl x' : X ⊕ Y), z') ∈ connectedComponent ((Sum.inl x : X ⊕ Y), z) := by
  have hc : IsPreconnected (Set.range fun p : X × unitInterval => ((Sum.inl p.1 : X ⊕ Y), p.2)) :=
    isPreconnected_range (by fun_prop)
  exact hc.subset_connectedComponent ⟨(x, z), rfl⟩ ⟨(x', z'), rfl⟩

/-- In the thickening of a disjoint union of connected spaces, two points over the second summand
lie in one connected component. -/
theorem inr_mem_connectedComponent {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace Y] (y y' : Y) (z z' : unitInterval) :
    ((Sum.inr y' : X ⊕ Y), z') ∈ connectedComponent ((Sum.inr y : X ⊕ Y), z) := by
  have hc : IsPreconnected (Set.range fun p : Y × unitInterval => ((Sum.inr p.1 : X ⊕ Y), p.2)) :=
    isPreconnected_range (by fun_prop)
  exact hc.subset_connectedComponent ⟨(y, z), rfl⟩ ⟨(y', z'), rfl⟩

/-! ### The example links lie in the interior of the thickened surface -/

theorem unknotS2_mem_interior (i : Fin 1) (t : ℝ) :
    0 < ((unknotS2 i t).2 : ℝ) ∧ ((unknotS2 i t).2 : ℝ) < 1 :=
  half_mem_Ioo

theorem stackedS2_mem_interior (i : Fin 2) (t : ℝ) :
    0 < ((stackedS2 i t).2 : ℝ) ∧ ((stackedS2 i t).2 : ℝ) < 1 := by
  fin_cases i
  exacts [third_mem_Ioo, twoThirds_mem_Ioo]

theorem splitS2_mem_interior (i : Fin 2) (t : ℝ) :
    0 < ((splitS2 i t).2 : ℝ) ∧ ((splitS2 i t).2 : ℝ) < 1 :=
  half_mem_Ioo

theorem virtualHopf_mem_interior (i : Fin 2) (t : ℝ) :
    0 < ((virtualHopf i t).2 : ℝ) ∧ ((virtualHopf i t).2 : ℝ) < 1 := by
  fin_cases i
  exacts [twoThirds_mem_Ioo, third_mem_Ioo]

theorem torusMeridianLink_mem_interior (i : Fin 1) (t : ℝ) :
    0 < ((torusMeridianLink i t).2 : ℝ) ∧ ((torusMeridianLink i t).2 : ℝ) < 1 :=
  half_mem_Ioo

theorem torusLongitudeLink_mem_interior (i : Fin 1) (t : ℝ) :
    0 < ((torusLongitudeLink i t).2 : ℝ) ∧ ((torusLongitudeLink i t).2 : ℝ) < 1 :=
  half_mem_Ioo

theorem sumEquators_mem_interior (i : Fin 2) (t : ℝ) :
    0 < ((sumEquators i t).2 : ℝ) ∧ ((sumEquators i t).2 : ℝ) < 1 :=
  half_mem_Ioo

end Virtual.Witnesses
