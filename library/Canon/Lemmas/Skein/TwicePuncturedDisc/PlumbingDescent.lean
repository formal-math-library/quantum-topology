/-
Maps from the thickened once-punctured torus to the thickened twice-punctured disc that are given
in the plane.
-/
import Canon.Lemmas.Skein.Punctured.CrossPeriod
import Canon.Lemmas.Skein.RibbonGridLink
import Canon.Lemmas.Skein.TorusChart
import Canon.Lemmas.Skein.TwicePuncturedDiscSpace
import Canon.Skein.TwicePuncturedDisc.Loops

/-!
# Maps of the thickened punctured torus given in the plane

The once-punctured torus is the quotient of the plane without the integer lattice by the
lattice.  A map `F` from the plane without the lattice to the interior of the twice-punctured
disc and a height function `g`, both invariant under the lattice, together with a change of
heights `φ`, give the map `(x, t) ↦ (F q, g q + φ t)` of thickened surfaces, where `q` is any
point of the plane over `x`.  This file proves that the map is smooth, injective and
orientation-preserving as soon as `F` and `g` are smooth, the Jacobian of `F` is positive, `φ` is
smooth with positive derivative, and two points of the plane with the same image under `F` that
do not differ by a lattice vector have heights that no change by `φ` can make equal.

## Main definitions

* `Skein.TwicePuncturedDisc.plumbingMap F g φ`: the map of thickened surfaces.
* `Skein.TwicePuncturedDisc.IsPlumbingData F g φ`: the conditions on `F`, `g` and `φ`.

## Main results

* `Skein.TwicePuncturedDisc.IsPlumbingData.plumbingMap_proj`,
  `Skein.TwicePuncturedDisc.IsPlumbingData.plumbingMap_verticalBand`: the value of the map at the
  point under a point of the plane, and on a vertical band.
* `Skein.TwicePuncturedDisc.IsPlumbingData.contMDiff`,
  `Skein.TwicePuncturedDisc.IsPlumbingData.injective`,
  `Skein.TwicePuncturedDisc.IsPlumbingData.preserves`: the map is smooth, injective and
  orientation-preserving.
* `Skein.TwicePuncturedDisc.IsPlumbingData.of_comp`: the conditions hold for `F ∘ r`, `g ∘ r` when
  `r` squeezes the plane without the lattice into a region on which `F` and `g` satisfy them.
-/

open scoped Manifold ContDiff Topology
open Set TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

open Skein.Punctured

/-- A point of the plane off the lattice over the point `x` of the punctured torus. -/
def planeLift (x : Surface.puncturedTorus) : ℝ × ℝ :=
  (exists_proj_eq x).choose

/-- The chosen point of the plane over a point of the punctured torus is off the lattice. -/
theorem planeLift_notMem (x : Surface.puncturedTorus) : planeLift x ∉ lattice :=
  (exists_proj_eq x).choose_spec.1

/-- The chosen point of the plane over a point of the punctured torus lies over it. -/
theorem proj_planeLift (x : Surface.puncturedTorus) : proj (planeLift x) = x :=
  (exists_proj_eq x).choose_spec.2

/-- The map from the thickened punctured torus to the thickened twice-punctured disc given in the
plane by `F`, `g` and `φ`: the point at the height `t` over the point `x` of the punctured torus
goes to the point at the height `g q + φ t` over `F q`, for the chosen point `q` of the plane
over `x`.  When `F` and `g` are invariant under the lattice this does not depend on the choice
of `q`. -/
def plumbingMap (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (g : ℝ × ℝ → ℝ) (φ : ℝ → ℝ)
    (x : Surface.puncturedTorus × ℝ) : Opens.interior twicePuncturedDisc × ℝ :=
  (toDisc (F (planeLift x.1)), g (planeLift x.1) + φ x.2)

/-- The conditions on a map `F` of the plane, a height function `g` and a change of heights `φ`
under which `(x, t) ↦ (F q, g q + φ t)` is an orientation-preserving embedding of the thickened
punctured torus in the thickened twice-punctured disc: off the lattice `F` and `g` are smooth
and invariant under translations by lattice vectors, `F` takes values in the interior of the
twice-punctured disc and has positive Jacobian; `φ` is smooth with positive derivative; and two
points off the lattice at which `F` takes the same value and the heights `g + φ t`, `g + φ t'`
agree differ by a lattice vector. -/
structure IsPlumbingData (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (g : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) :
    Prop where
  contDiffAt_fst : ∀ q, q ∉ lattice → ContDiffAt ℝ ∞ F q
  contDiffAt_snd : ∀ q, q ∉ lattice → ContDiffAt ℝ ∞ g q
  fst_add : ∀ q n, q ∉ lattice → n ∈ lattice → F (q + n) = F q
  snd_add : ∀ q n, q ∉ lattice → n ∈ lattice → g (q + n) = g q
  mem_interior : ∀ q, q ∉ lattice → F q ∈ Opens.interior twicePuncturedDisc
  det_pos : ∀ q, q ∉ lattice →
    0 < fderiv ℝ F q (1, 0) 0 * fderiv ℝ F q (0, 1) 1 -
      fderiv ℝ F q (1, 0) 1 * fderiv ℝ F q (0, 1) 0
  contDiff_height : ContDiff ℝ ∞ φ
  deriv_height_pos : ∀ t, 0 < deriv φ t
  separated : ∀ q q' t t', q ∉ lattice → q' ∉ lattice → F q = F q' →
    g q + φ t = g q' + φ t' → q - q' ∈ lattice

variable {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {g : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}

namespace IsPlumbingData

/-- The map `F` takes the same value at two points off the lattice that differ by a lattice
vector. -/
theorem fst_eq_of_sub_mem (h : IsPlumbingData F g φ) {q q' : ℝ × ℝ} (hq' : q' ∉ lattice)
    (hqq : q - q' ∈ lattice) : F q = F q' := by
  have := h.fst_add q' (q - q') hq' hqq
  rwa [add_sub_cancel] at this

/-- The height `g` takes the same value at two points off the lattice that differ by a lattice
vector. -/
theorem snd_eq_of_sub_mem (h : IsPlumbingData F g φ) {q q' : ℝ × ℝ} (hq' : q' ∉ lattice)
    (hqq : q - q' ∈ lattice) : g q = g q' := by
  have := h.snd_add q' (q - q') hq' hqq
  rwa [add_sub_cancel] at this

/-- The map of thickened surfaces does not depend on the choice of the points of the plane: for
every choice `σ` of a point off the lattice over each point of the punctured torus it is
`(x, t) ↦ (F (σ x), g (σ x) + φ t)`. -/
theorem plumbingMap_eq (h : IsPlumbingData F g φ) {σ : Surface.puncturedTorus → ℝ × ℝ}
    (hσ : ∀ x, σ x ∉ lattice ∧ proj (σ x) = x) :
    plumbingMap F g φ = fun x => (toDisc (F (σ x.1)), g (σ x.1) + φ x.2) := by
  funext x
  have hmem : planeLift x.1 - σ x.1 ∈ lattice :=
    (proj_eq_proj_iff (planeLift_notMem _) (hσ _).1).1 (by rw [proj_planeLift, (hσ _).2])
  simp only [plumbingMap, h.fst_eq_of_sub_mem (hσ _).1 hmem, h.snd_eq_of_sub_mem (hσ _).1 hmem]

/-- The value of the map of thickened surfaces at the point under a point `q` of the plane off
the lattice. -/
theorem plumbingMap_proj (h : IsPlumbingData F g φ) {q : ℝ × ℝ} (hq : q ∉ lattice) (t : ℝ) :
    plumbingMap F g φ (proj q, t) = (toDisc (F q), g q + φ t) := by
  have hmem : planeLift (proj q) - q ∈ lattice :=
    (proj_eq_proj_iff (planeLift_notMem _) hq).1 (proj_planeLift _)
  simp only [plumbingMap, h.fst_eq_of_sub_mem hq hmem, h.snd_eq_of_sub_mem hq hmem]

/-- The image of a point of the vertical band over the curve of the punctured torus under the
curve `c` of the plane, at the heights `z`: it lies over the point `F (c s)` of the disc, at the
height `g (c s) + φ (z s + r u)`. -/
theorem plumbingMap_verticalBand (h : IsPlumbingData F g φ) {c : ℝ → ℝ × ℝ}
    (hc : ∀ s, c s ∉ lattice) (z : ℝ → ℝ) (r : ℝ) (p : ℝ × ℝ) :
    plumbingMap F g φ (verticalBand (fun s => proj (c s)) z r p) =
      (toDisc (F (c p.1)), g (c p.1) + φ (z p.1 + r * p.2)) :=
  h.plumbingMap_proj (hc p.1) _

/-- The change of heights is strictly increasing. -/
theorem strictMono_height (h : IsPlumbingData F g φ) : StrictMono φ :=
  strictMono_of_deriv_pos h.deriv_height_pos

/-- The map of thickened surfaces is injective. -/
theorem injective (h : IsPlumbingData F g φ) : Function.Injective (plumbingMap F g φ) := by
  rintro ⟨x, t⟩ ⟨x', t'⟩ hxx
  have h1 : F (planeLift x) = F (planeLift x') := by
    have := congrArg (fun p : Opens.interior twicePuncturedDisc × ℝ =>
      (p.1 : EuclideanSpace ℝ (Fin 2))) hxx
    simpa only [plumbingMap, coe_toDisc (h.mem_interior _ (planeLift_notMem _))] using this
  have h2 : g (planeLift x) + φ t = g (planeLift x') + φ t' := congrArg Prod.snd hxx
  have hmem := h.separated _ _ t t' (planeLift_notMem x) (planeLift_notMem x') h1 h2
  have hx : x = x' := by
    rw [← proj_planeLift x, ← proj_planeLift x']
    exact (proj_eq_proj_iff (planeLift_notMem x) (planeLift_notMem x')).2 hmem
  subst hx
  have ht : φ t = φ t' := add_left_cancel h2
  rw [h.strictMono_height.injective ht]

end IsPlumbingData

/-! ### Sections of the covering -/

/-- The covering of the punctured torus by the plane without the lattice has a section, with
values off the lattice, which is smooth at a given point. -/
theorem exists_section_proj (x₀ : Surface.puncturedTorus) :
    ∃ σ : Surface.puncturedTorus → ℝ × ℝ, (∀ x, σ x ∉ lattice ∧ proj (σ x) = x) ∧
      ContMDiffAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℝ) ∞ σ x₀ := by
  obtain ⟨τ, hτ, hτ'⟩ := SmoothCover.hasSmoothSections_torus (n := ∞) (x₀ : Circle × Circle)
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨fun x => (2 * Real.pi)⁻¹ • τ (x : Circle × Circle), fun x => ?_, ?_⟩
  · have h1 : pexp ((2 * Real.pi)⁻¹ • τ (x : Circle × Circle)) = (x : Circle × Circle) := by
      rw [pexp, smul_smul, mul_inv_cancel₀ hpi, one_smul]
      exact hτ _
    have h2 : (2 * Real.pi)⁻¹ • τ (x : Circle × Circle) ∉ lattice :=
      Cover.pexp_mem_iff.1 (by rw [h1]; exact x.2)
    exact ⟨h2, Subtype.ext (by rw [coe_proj_of_notMem h2, h1])⟩
  · have h1 : ContMDiffAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun x : Surface.puncturedTorus => τ (x : Circle × Circle)) x₀ := by
      have h2 := hτ'.comp x₀ (contMDiff_subtype_val (n := ∞) x₀)
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact h2
    exact ((contDiff_const_smul (2 * Real.pi)⁻¹).contMDiff.contMDiffAt).comp x₀ h1

/-- The lift to `ℝ³` of a point of the thickened punctured torus along a choice `σ` of points of
the plane: the point at the height `t` over `x` goes to `(σ x, t)`. -/
def spaceLift (σ : Surface.puncturedTorus → ℝ × ℝ) (x : Surface.puncturedTorus × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(σ x.1).1, (σ x.1).2, x.2]

/-- The lift to `ℝ³` along a choice of points of the plane that is smooth at `x.1` is smooth at
`x`. -/
theorem contMDiffAt_spaceLift {σ : Surface.puncturedTorus → ℝ × ℝ}
    {x : Surface.puncturedTorus × ℝ}
    (hσ : ContMDiffAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℝ) ∞ σ x.1) :
    ContMDiffAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (spaceLift σ) x := by
  have h1 : ContMDiffAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun x : Surface.puncturedTorus × ℝ => σ x.1) x :=
    hσ.comp x contMDiffAt_fst
  have hpi : ContMDiffAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun x : Surface.puncturedTorus × ℝ => ![(σ x.1).1, (σ x.1).2, x.2]) x := by
    refine contMDiffAt_pi_space.2 fun i => ?_
    fin_cases i
    · exact (contDiff_fst.contMDiff.contMDiffAt).comp x h1
    · exact (contDiff_snd.contMDiff.contMDiffAt).comp x h1
    · exact contMDiffAt_snd
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff.contMDiffAt).comp x hpi

/-- The standard covering of the thickened torus sends the lift of a point of the thickened
punctured torus to that point. -/
theorem torusCover_spaceLift {σ : Surface.puncturedTorus → ℝ × ℝ}
    (hσ : ∀ x, σ x ∉ lattice ∧ proj (σ x) = x) (x : Surface.puncturedTorus × ℝ) :
    RibbonGrid.torusCover (spaceLift σ x) =
      Prod.map (Subtype.val : Surface.puncturedTorus → Circle × Circle) (id : ℝ → ℝ) x := by
  have h1 : pexp (σ x.1) = (x.1 : Circle × Circle) := by
    rw [← coe_proj_of_notMem (hσ x.1).1, (hσ x.1).2]
  rw [RibbonGrid.torusCover_apply, Prod.map_apply, id, ← h1, Cover.pexp_apply]
  simp [spaceLift]

/-- The lift to `ℝ³` of the thickened punctured torus, with the orientation restricted from the
standard orientation of the torus, preserves orientation at every point where it is smooth. -/
theorem preservesAt_spaceLift {σ : Surface.puncturedTorus → ℝ × ℝ}
    (hσ : ∀ x, σ x ∉ lattice ∧ proj (σ x) = x) {x : Surface.puncturedTorus × ℝ}
    (hσx : ContMDiffAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℝ) ∞ σ x.1) :
    (thickenedOrientation (Surface.torusOrientation.restrictOpens Surface.puncturedTorus)).PreservesAt
      (Manifold.Orientation.euclidean 3) (spaceLift σ) x := by
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := RibbonGrid.torusCover)
    (RibbonGrid.preserves_torusCover _) ?_
    (RibbonGrid.isLatticeCover_torusCover.1.mdifferentiableAt (by simp))
    ((contMDiffAt_spaceLift hσx).mdifferentiableAt (by simp))
  have he : RibbonGrid.torusCover ∘ spaceLift σ =
      Prod.map (Subtype.val : Surface.puncturedTorus → Circle × Circle) (id : ℝ → ℝ) :=
    funext (torusCover_spaceLift hσ)
  rw [he]
  exact preserves_prodMap_realLine
    (Surface.torusOrientation.restrictOpens_preserves Surface.puncturedTorus)
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero) x

/-! ### The map in the coordinates of `ℝ³` -/

/-- The map of thickened surfaces read through the covering of the thickened punctured torus by
`ℝ³`: the point `p` goes to the point at the height `g q + φ (p 2)` over `F q`, `q = (p 0, p 1)`. -/
def plumbingSpace (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (g : ℝ × ℝ → ℝ) (φ : ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : Opens.interior twicePuncturedDisc × ℝ :=
  (toDisc (F (p 0, p 1)), g (p 0, p 1) + φ (p 2))

/-- The map of thickened surfaces in the coordinates of `ℝ³` on both sides. -/
def plumbingCoord (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (g : ℝ × ℝ → ℝ) (φ : ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[F (p 0, p 1) 0, F (p 0, p 1) 1, g (p 0, p 1) + φ (p 2)]

/-- The first two coordinates of a point of `ℝ³`, as a point of the plane. -/
def planePart : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)

theorem planePart_apply (p : EuclideanSpace ℝ (Fin 3)) : planePart p = (p 0, p 1) := rfl

/-- The points of `ℝ³` near a point whose first two coordinates are off the lattice have their
first two coordinates off the lattice. -/
theorem eventually_planePart_notMem {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ((p 0, p 1) : ℝ × ℝ) ∉ lattice) :
    ∀ᶠ p' in 𝓝 p, ((p' 0, p' 1) : ℝ × ℝ) ∉ lattice :=
  planePart.continuous.continuousAt.eventually (StraightMove.isClosed_lattice.isOpen_compl.mem_nhds hp)

namespace IsPlumbingData

/-- The map of thickened surfaces is the map in the coordinates of `ℝ³` after the lift to `ℝ³`
along any choice of points of the plane. -/
theorem plumbingMap_eq_comp (h : IsPlumbingData F g φ) {σ : Surface.puncturedTorus → ℝ × ℝ}
    (hσ : ∀ x, σ x ∉ lattice ∧ proj (σ x) = x) :
    plumbingMap F g φ = plumbingSpace F g φ ∘ spaceLift σ := by
  rw [h.plumbingMap_eq hσ]
  funext x
  simp [plumbingSpace, spaceLift]

/-- In the coordinates of `ℝ³` on both sides the map of thickened surfaces is smooth at the points
whose first two coordinates are off the lattice. -/
theorem contDiffAt_plumbingCoord (h : IsPlumbingData F g φ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ((p 0, p 1) : ℝ × ℝ) ∉ lattice) : ContDiffAt ℝ ∞ (plumbingCoord F g φ) p := by
  have hF : ContDiffAt ℝ ∞ (fun p' : EuclideanSpace ℝ (Fin 3) => F (planePart p')) p :=
    (h.contDiffAt_fst _ hp).comp p planePart.contDiff.contDiffAt
  have hg : ContDiffAt ℝ ∞ (fun p' : EuclideanSpace ℝ (Fin 3) => g (planePart p')) p :=
    (h.contDiffAt_snd _ hp).comp p planePart.contDiff.contDiffAt
  have hφ : ContDiffAt ℝ ∞ (fun p' : EuclideanSpace ℝ (Fin 3) => φ (p' 2)) p :=
    h.contDiff_height.contDiffAt.comp p
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt
  have hpi : ContDiffAt ℝ ∞ (fun p' : EuclideanSpace ℝ (Fin 3) =>
      ![F (planePart p') 0, F (planePart p') 1, g (planePart p') + φ (p' 2)]) p := by
    refine contDiffAt_pi.2 fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 2)).contDiff.contDiffAt.comp p hF
    · exact (EuclideanSpace.proj (1 : Fin 2)).contDiff.contDiffAt.comp p hF
    · exact hg.add hφ
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp p hpi

/-- Through the inclusion of the thickened twice-punctured disc in `ℝ³`, the map of thickened
surfaces is given near a point whose first two coordinates are off the lattice by its formula in
coordinates. -/
theorem toSpace_comp_plumbingSpace_eventuallyEq (h : IsPlumbingData F g φ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ((p 0, p 1) : ℝ × ℝ) ∉ lattice) :
    toSpace ∘ plumbingSpace F g φ =ᶠ[𝓝 p] plumbingCoord F g φ := by
  filter_upwards [eventually_planePart_notMem hp] with p' hp'
  simp only [Function.comp_apply, toSpace, plumbingSpace, plumbingCoord, joinEuclidean,
    coe_toDisc (h.mem_interior _ hp')]

/-- The map of thickened surfaces read through the covering by `ℝ³` is smooth at the points whose
first two coordinates are off the lattice. -/
theorem contMDiffAt_plumbingSpace (h : IsPlumbingData F g φ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ((p 0, p 1) : ℝ × ℝ) ∉ lattice) :
    ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (plumbingSpace F g φ) p := by
  have hF : ContDiffAt ℝ ∞ (fun p' : EuclideanSpace ℝ (Fin 3) => F (planePart p')) p :=
    (h.contDiffAt_fst _ hp).comp p planePart.contDiff.contDiffAt
  have hg : ContDiffAt ℝ ∞ (fun p' : EuclideanSpace ℝ (Fin 3) => g (planePart p')) p :=
    (h.contDiffAt_snd _ hp).comp p planePart.contDiff.contDiffAt
  have hφ : ContDiffAt ℝ ∞ (fun p' : EuclideanSpace ℝ (Fin 3) => φ (p' 2)) p :=
    h.contDiff_height.contDiffAt.comp p
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt
  refine ContMDiffAt.prodMk ?_ (hg.add hφ).contMDiffAt
  refine (ContMDiffAt.subtypeVal_comp_iff (Opens.interior twicePuncturedDisc) _ p).1 ?_
  have hev : (fun p' : EuclideanSpace ℝ (Fin 3) => F (planePart p')) =ᶠ[𝓝 p]
      Subtype.val ∘ fun p' : EuclideanSpace ℝ (Fin 3) => toDisc (F (p' 0, p' 1)) := by
    filter_upwards [eventually_planePart_notMem hp] with p' hp'
    exact (coe_toDisc (h.mem_interior _ hp')).symm
  exact hF.contMDiffAt.congr_of_eventuallyEq hev.symm

/-- The derivative of the map in the coordinates of `ℝ³`, coordinate by coordinate. -/
theorem fderiv_plumbingCoord_apply (h : IsPlumbingData F g φ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ((p 0, p 1) : ℝ × ℝ) ∉ lattice) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (plumbingCoord F g φ) p v =
      !₂[fderiv ℝ F (p 0, p 1) (v 0, v 1) 0, fderiv ℝ F (p 0, p 1) (v 0, v 1) 1,
        fderiv ℝ g (p 0, p 1) (v 0, v 1) + deriv φ (p 2) * v 2] := by
  have hd : DifferentiableAt ℝ (plumbingCoord F g φ) p :=
    (h.contDiffAt_plumbingCoord hp).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => planePart (p + t • v)) (planePart v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    exact planePart.hasFDerivAt.comp_hasDerivAt 0 h1
  have hF : HasDerivAt (fun t : ℝ => F (planePart (p + t • v)))
      (fderiv ℝ F (p 0, p 1) (v 0, v 1)) 0 := by
    have h1 : HasFDerivAt F (fderiv ℝ F (p 0, p 1)) (planePart (p + (0 : ℝ) • v)) := by
      simpa [planePart_apply] using
        ((h.contDiffAt_fst _ hp).differentiableAt (by simp)).hasFDerivAt
    exact h1.comp_hasDerivAt 0 hline
  have hg : HasDerivAt (fun t : ℝ => g (planePart (p + t • v)))
      (fderiv ℝ g (p 0, p 1) (v 0, v 1)) 0 := by
    have h1 : HasFDerivAt g (fderiv ℝ g (p 0, p 1)) (planePart (p + (0 : ℝ) • v)) := by
      simpa [planePart_apply] using
        ((h.contDiffAt_snd _ hp).differentiableAt (by simp)).hasFDerivAt
    exact h1.comp_hasDerivAt 0 hline
  have hφ : HasDerivAt (fun t : ℝ => φ (p 2 + t * v 2)) (deriv φ (p 2) * v 2) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => p 2 + t * v 2) (v 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (p 2)
    have h2 : HasDerivAt φ (deriv φ (p 2)) (p 2 + 0 * v 2) := by
      simpa using (h.contDiff_height.differentiable (by simp) (p 2)).hasDerivAt
    exact h2.comp 0 h1
  ext k
  fin_cases k
  · have h1 := TorusChart.hasDerivAt_line_apply hd v 0
    have h2 : HasDerivAt (fun t : ℝ => F (planePart (p + t • v)) 0)
        (fderiv ℝ F (p 0, p 1) (v 0, v 1) 0) 0 :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        0 hF
    have e : (fun t : ℝ => plumbingCoord F g φ (p + t • v) 0) =
        fun t : ℝ => F (planePart (p + t • v)) 0 := by
      funext t
      simp [plumbingCoord, planePart_apply]
    rw [e] at h1
    simpa using h1.unique h2
  · have h1 := TorusChart.hasDerivAt_line_apply hd v 1
    have h2 : HasDerivAt (fun t : ℝ => F (planePart (p + t • v)) 1)
        (fderiv ℝ F (p 0, p 1) (v 0, v 1) 1) 0 :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        0 hF
    have e : (fun t : ℝ => plumbingCoord F g φ (p + t • v) 1) =
        fun t : ℝ => F (planePart (p + t • v)) 1 := by
      funext t
      simp [plumbingCoord, planePart_apply]
    rw [e] at h1
    simpa using h1.unique h2
  · have h1 := TorusChart.hasDerivAt_line_apply hd v 2
    have h2 := hg.add hφ
    have e : (fun t : ℝ => plumbingCoord F g φ (p + t • v) 2) =
        fun t : ℝ => g (planePart (p + t • v)) + φ (p 2 + t * v 2) := by
      funext t
      simp [plumbingCoord, planePart_apply]
    rw [e] at h1
    simpa using h1.unique h2

/-- The Jacobian determinant of the map in the coordinates of `ℝ³` is the derivative of the
change of heights times the Jacobian determinant of `F`. -/
theorem det_fderiv_plumbingCoord (h : IsPlumbingData F g φ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ((p 0, p 1) : ℝ × ℝ) ∉ lattice) :
    (fderiv ℝ (plumbingCoord F g φ) p).det =
      deriv φ (p 2) * (fderiv ℝ F (p 0, p 1) (1, 0) 0 * fderiv ℝ F (p 0, p 1) (0, 1) 1 -
        fderiv ℝ F (p 0, p 1) (1, 0) 1 * fderiv ℝ F (p 0, p 1) (0, 1) 0) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, h.fderiv_plumbingCoord_apply hp]
  simp [Prod.mk_zero_zero]
  ring

/-- The map of thickened surfaces read through the covering by `ℝ³` preserves orientation at the
points whose first two coordinates are off the lattice. -/
theorem preservesAt_plumbingSpace (h : IsPlumbingData F g φ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ((p 0, p 1) : ℝ × ℝ) ∉ lattice) :
    (Manifold.Orientation.euclidean 3).PreservesAt (thickenedOrientation orientation)
      (plumbingSpace F g φ) p := by
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := toSpace) (preserves_toSpace _) ?_
    (contMDiff_toSpace.mdifferentiableAt (by simp))
    ((h.contMDiffAt_plumbingSpace hp).mdifferentiableAt (by simp))
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_
    (h.toSpace_comp_plumbingSpace_eventuallyEq hp).symm
  refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl mfderiv_eq_fderiv ?_
  have hdet := h.det_fderiv_plumbingCoord hp
  rw [ContinuousLinearMap.det] at hdet
  rw [hdet]
  exact mul_pos (h.deriv_height_pos _) (h.det_pos _ hp)

/-- **The map of thickened surfaces is smooth.** -/
theorem contMDiff (h : IsPlumbingData F g φ) :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (plumbingMap F g φ) := by
  intro x
  obtain ⟨σ, hσ, hσx⟩ := exists_section_proj x.1
  have hp : ((spaceLift σ x 0, spaceLift σ x 1) : ℝ × ℝ) ∉ lattice := by
    simpa [spaceLift] using (hσ x.1).1
  rw [h.plumbingMap_eq_comp hσ]
  exact (h.contMDiffAt_plumbingSpace hp).comp x (contMDiffAt_spaceLift hσx)

/-- **The map of thickened surfaces preserves orientation**, from the thickened punctured torus
with the orientation restricted from the standard orientation of the torus to the thickened
twice-punctured disc with the orientation of the plane. -/
theorem preserves (h : IsPlumbingData F g φ) :
    (thickenedOrientation (Surface.torusOrientation.restrictOpens Surface.puncturedTorus)).Preserves
      (thickenedOrientation orientation) (plumbingMap F g φ) := by
  intro x
  obtain ⟨σ, hσ, hσx⟩ := exists_section_proj x.1
  have hp : ((spaceLift σ x 0, spaceLift σ x 1) : ℝ × ℝ) ∉ lattice := by
    simpa [spaceLift] using (hσ x.1).1
  rw [h.plumbingMap_eq_comp hσ]
  exact Manifold.Orientation.PreservesAt.comp (h.preservesAt_plumbingSpace hp)
    (preservesAt_spaceLift hσ hσx) ((h.contMDiffAt_plumbingSpace hp).mdifferentiableAt (by simp))
    ((contMDiffAt_spaceLift hσx).mdifferentiableAt (by simp))

end IsPlumbingData

/-! ### Plumbing data from a region of the plane -/

/-- The determinant of a linear map of the plane in the standard coordinates. -/
theorem det_plane (D : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
      (D (1, 0)).1 * (D (0, 1)).2 - (D (1, 0)).2 * (D (0, 1)).1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

/-- For a linear map `A` from the plane to the Euclidean plane and a linear map `D` of the plane,
the determinant of `A ∘ D` in the standard coordinates is the determinant of `A` times the
determinant of `D`. -/
theorem det_comp_plane (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (D : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    A (D (1, 0)) 0 * A (D (0, 1)) 1 - A (D (1, 0)) 1 * A (D (0, 1)) 0 =
      (A (1, 0) 0 * A (0, 1) 1 - A (1, 0) 1 * A (0, 1) 0) *
        LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
  rw [det_plane]
  have h : ∀ p : ℝ × ℝ, A p = p.1 • A (1, 0) + p.2 • A (0, 1) := by
    intro p
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [h (D (1, 0)), h (D (0, 1))]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The Jacobian of a composite `G ∘ c`, for a change of coordinates `c` of the plane and a map
`G` from the plane to the Euclidean plane: it is the Jacobian of `G` times the determinant of the
derivative of `c`. -/
theorem det_fderiv_comp {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ}
    {D : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hG : DifferentiableAt ℝ G (c q)) (hc : HasFDerivAt c D q) :
    fderiv ℝ (G ∘ c) q (1, 0) 0 * fderiv ℝ (G ∘ c) q (0, 1) 1 -
        fderiv ℝ (G ∘ c) q (1, 0) 1 * fderiv ℝ (G ∘ c) q (0, 1) 0 =
      (fderiv ℝ G (c q) (1, 0) 0 * fderiv ℝ G (c q) (0, 1) 1 -
        fderiv ℝ G (c q) (1, 0) 1 * fderiv ℝ G (c q) (0, 1) 0) *
        LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
  rw [(hG.hasFDerivAt.comp q hc).fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  exact det_comp_plane _ _

/-- **Plumbing data from a region of the plane.**  Let `r` be a map of the plane without the
lattice into a set `U` which is smooth, commutes with the translations by lattice vectors, is
injective modulo the lattice and has positive Jacobian.  If on `U` the maps `F` and `g` are smooth
and invariant under the lattice, `F` takes values in the interior of the twice-punctured disc and
has positive Jacobian, and two points of `U` with the same image under `F` whose heights agree
after changes by `φ` differ by a lattice vector, then `F ∘ r`, `g ∘ r` and `φ` are plumbing
data. -/
theorem IsPlumbingData.of_comp {U : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ × ℝ}
    (hr : ∀ q, q ∉ lattice → ContDiffAt ℝ ∞ r q)
    (hrU : ∀ q, q ∉ lattice → r q ∈ U)
    (hr_add : ∀ q n, q ∉ lattice → n ∈ lattice → r (q + n) = r q + n)
    (hr_det : ∀ q, q ∉ lattice → ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt r D q ∧
      0 < LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hr_inj : ∀ q q', q ∉ lattice → q' ∉ lattice → r q - r q' ∈ lattice → q - q' ∈ lattice)
    (hF : ∀ p ∈ U, ContDiffAt ℝ ∞ F p) (hg : ∀ p ∈ U, ContDiffAt ℝ ∞ g p)
    (hF_add : ∀ p n, p ∈ U → n ∈ lattice → F (p + n) = F p)
    (hg_add : ∀ p n, p ∈ U → n ∈ lattice → g (p + n) = g p)
    (hmem : ∀ p ∈ U, F p ∈ Opens.interior twicePuncturedDisc)
    (hdet : ∀ p ∈ U, 0 < fderiv ℝ F p (1, 0) 0 * fderiv ℝ F p (0, 1) 1 -
      fderiv ℝ F p (1, 0) 1 * fderiv ℝ F p (0, 1) 0)
    (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ t, 0 < deriv φ t)
    (hsep : ∀ p p' t t', p ∈ U → p' ∈ U → F p = F p' → g p + φ t = g p' + φ t' →
      p - p' ∈ lattice) :
    IsPlumbingData (F ∘ r) (g ∘ r) φ where
  contDiffAt_fst q hq := (hF _ (hrU q hq)).comp q (hr q hq)
  contDiffAt_snd q hq := (hg _ (hrU q hq)).comp q (hr q hq)
  fst_add q n hq hn := by
    rw [Function.comp_apply, hr_add q n hq hn, hF_add _ n (hrU q hq) hn, Function.comp_apply]
  snd_add q n hq hn := by
    rw [Function.comp_apply, hr_add q n hq hn, hg_add _ n (hrU q hq) hn, Function.comp_apply]
  mem_interior q hq := hmem _ (hrU q hq)
  det_pos q hq := by
    obtain ⟨D, hD, hDpos⟩ := hr_det q hq
    rw [det_fderiv_comp ((hF _ (hrU q hq)).differentiableAt (by simp)) hD]
    exact mul_pos (hdet _ (hrU q hq)) hDpos
  contDiff_height := hφ
  deriv_height_pos := hφ'
  separated q q' t t' hq hq' h1 h2 :=
    hr_inj q q' hq hq' (hsep _ _ t t' (hrU q hq) (hrU q' hq') h1 h2)

end Skein.TwicePuncturedDisc
