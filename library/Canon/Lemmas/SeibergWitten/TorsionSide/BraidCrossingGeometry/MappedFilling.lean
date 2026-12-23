/-
The meridional and twisted fillings of the circle of a crossing.
-/
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.LinkFilling
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.SlopeFilling
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Fillings by a twist

A bijection of the manifold which is a diffeomorphism off the last component of a link, fixes it
pointwise and turns its tube by a multiple of the meridian angle carries the complement of the
link onto that of the image of the other components together with this component.  The identity
gives the meridional filling, a twist along the circle of a crossing the twisted one.

## Main definitions

* `SeibergWitten.TorsionSide.TubeTurn`: such maps.
* `SeibergWitten.TorsionSide.TubeTurn.filling`: the filling.

## Main results

* `SeibergWitten.TorsionSide.TubeTurn.isSlopeStandard_filling`: it is along the sheared slope.
-/

open scoped Manifold ContDiff Topology
open Set Knot

noncomputable section

namespace SeibergWitten.TorsionSide

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M (n + 1)}

/-- A bijection of the manifold which turns the tube of the last component `q` times and is an
orientation preserving diffeomorphism off it. -/
structure TubeTurn (T : Tube L) (o : Manifold.Orientation (𝓡 3) M) (q : ℤ) (F : M → M) :
    Prop where
  bijective : Function.Bijective F
  apply_core : ∀ t, F (L (Fin.last n) t) = L (Fin.last n) t
  apply_tube : ∀ t w, w ≠ 0 →
    F (T (Fin.last n) (t, w)) = T (Fin.last n) (t - q * Complex.arg w, w)
  isLocalDiffeomorphAt :
    ∀ x ∉ range (L (Fin.last n)), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x
  preservesAt : ∀ x ∉ range (L (Fin.last n)), o.PreservesAt o F x

/-- The identity turns no tube. -/
theorem TubeTurn.id (T : Tube L) (o : Manifold.Orientation (𝓡 3) M) :
    TubeTurn T o 0 id where
  bijective := Function.bijective_id
  apply_core _ := rfl
  apply_tube t w _ := by simp
  isLocalDiffeomorphAt x _ := (Diffeomorph.refl (𝓡 3) M ∞).isLocalDiffeomorph x
  preservesAt x _ := o.preservesAt_id x

/-- Two turns made one after the other. -/
theorem TubeTurn.comp {T : Tube L} {o : Manifold.Orientation (𝓡 3) M} {q q' : ℤ} {F F' : M → M}
    (h : TubeTurn T o q F) (h' : TubeTurn T o q' F') : TubeTurn T o (q + q') (F ∘ F') where
  bijective := h.bijective.comp h'.bijective
  apply_core t := (congrArg F (h'.apply_core t)).trans (h.apply_core t)
  apply_tube t w hw := by
    rw [Function.comp_apply, h'.apply_tube t w hw, h.apply_tube _ w hw]
    push_cast
    ring_nf
  isLocalDiffeomorphAt x hx := (h'.isLocalDiffeomorphAt x hx).comp (𝓡 3) M
    (h.isLocalDiffeomorphAt _ fun ⟨t, e⟩ =>
      hx ⟨t, h'.bijective.1 ((h'.apply_core t).trans e)⟩)
  preservesAt x hx :=
    have hx' : F' x ∉ range (L (Fin.last n)) := fun ⟨t, e⟩ =>
      hx ⟨t, h'.bijective.1 ((h'.apply_core t).trans e)⟩
    Manifold.Orientation.PreservesAt.comp (g := F) (f := F')
      (h.preservesAt _ hx') (h'.preservesAt x hx)
      ((h.isLocalDiffeomorphAt _ hx').mdifferentiableAt (by simp))
      ((h'.isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp))

namespace TubeTurn

variable {T : Tube L} {o : Manifold.Orientation (𝓡 3) M} {q : ℤ} {F : M → M}
  (h : TubeTurn T o q F)

omit [IsManifold (𝓡 3) ∞ M] in
private theorem notMem_core (i : Fin n) (p : ℝ × ℂ) :
    T i.castSucc p ∉ range (L (Fin.last n)) := by
  rintro ⟨t, ht⟩
  rw [← T.core] at ht
  exact (Fin.castSucc_lt_last i).ne (T.injective ht).1.symm

include h

/-- The map preserves the last punctured solid torus. -/
theorem image_punctured :
    F '' (T (Fin.last n) '' {p | p.2 ≠ 0}) = T (Fin.last n) '' {p | p.2 ≠ 0} := by
  ext x
  constructor
  · rintro ⟨_, ⟨⟨t, w⟩, hw, rfl⟩, rfl⟩
    exact ⟨(t - q * Complex.arg w, w), hw, (h.apply_tube t w hw).symm⟩
  · rintro ⟨⟨t, w⟩, hw, rfl⟩
    refine ⟨_, ⟨(t + q * Complex.arg w, w), hw, rfl⟩, ?_⟩
    rw [h.apply_tube _ _ hw, add_sub_cancel_right]

/-- The map preserves the last solid torus. -/
theorem preimage_range : F ⁻¹' range (T (Fin.last n)) = range (T (Fin.last n)) := by
  refine Subset.antisymm (fun x hx => ?_) ?_
  · obtain ⟨⟨t, w⟩, hw⟩ := hx
    by_cases h0 : w = 0
    · subst h0
      rw [T.core, ← h.apply_core t] at hw
      exact ⟨(t, 0), (T.core _ t).trans (h.bijective.1 hw)⟩
    · obtain ⟨y, ⟨p, hp, rfl⟩, hy⟩ := h.image_punctured.ge ⟨(t, w), h0, rfl⟩
      exact ⟨p, h.bijective.1 (hy.trans hw)⟩
  · rintro _ ⟨⟨t, w⟩, rfl⟩
    by_cases h0 : w = 0
    · exact ⟨(t, 0), by rw [h0, T.core, h.apply_core]⟩
    · exact ⟨_, (h.apply_tube t w h0).symm⟩

/-- The image of the other components. -/
def link : Link (𝓡 3) M n where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun i t := F (L i.castSucc t)
  contMDiff' i t := by
    have hx : L i.castSucc t ∉ range (L (Fin.last n)) := by
      rw [← T.core]
      exact notMem_core i _
    exact (h.isLocalDiffeomorphAt _ hx).contMDiffAt.comp t (L.contMDiff _ t)
  periodic' i t := congrArg F (L.periodic _ t)
  mfderiv_ne_zero' i t e := by
    have hx : L i.castSucc t ∉ range (L (Fin.last n)) := by
      rw [← T.core]
      exact notMem_core i _
    have hd := h.isLocalDiffeomorphAt _ hx
    rw [show (fun s => F (L i.castSucc s)) = F ∘ L i.castSucc from rfl,
      mfderiv_comp t (hd.mdifferentiableAt (by simp))
        ((L.contMDiff _ t).mdifferentiableAt (by simp))] at e
    refine L.mfderiv_ne_zero _ t (ContinuousLinearMap.ext fun v =>
      (hd.mfderivToContinuousLinearEquiv (by simp)).injective ?_)
    exact (DFunLike.congr_fun e v).trans (map_zero (mfderiv (𝓡 3) (𝓡 3) F (L i.castSucc t))).symm
  injective' i j s t e := by
    obtain ⟨hij, hk⟩ := L.injective (h.bijective.1 e)
    exact ⟨Fin.castSucc_injective n hij, hk⟩

/-- The image of their tubes. -/
def tube : Tube h.link where
  toFun i p := F (T i.castSucc p)
  contMDiff' i p := (h.isLocalDiffeomorphAt _ (notMem_core i p)).contMDiffAt.comp p
    (T.contMDiff _ p)
  periodic' i t w := congrArg F (T.periodic _ t w)
  mfderiv_injective' i p := by
    have hd := h.isLocalDiffeomorphAt _ (notMem_core (T := T) i p)
    rw [show (fun x => F (T i.castSucc x)) = F ∘ T i.castSucc from rfl,
      mfderiv_comp p (hd.mdifferentiableAt (by simp))
        ((T.contMDiff _ p).mdifferentiableAt (by simp))]
    exact (hd.mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (T.mfderiv_injective _ p)
  injective' i j s t w w' e := by
    obtain ⟨hij, hk⟩ := T.injective (h.bijective.1 e)
    exact ⟨Fin.castSucc_injective n hij, hk⟩
  core' i t := congrArg F (T.core _ t)

theorem link_apply (i : Fin n) (t : ℝ) : h.link i t = F (L i.castSucc t) :=
  rfl

theorem tube_apply (i : Fin n) (p : ℝ × ℂ) : h.tube i p = F (T i.castSucc p) :=
  rfl

variable [T2Space M]

/-- The map carries the complement onto that of the image and the last component. -/
theorem image_complement :
    F '' L.complement =
      (h.link.complement : Set M) \ (L.component (Fin.last n)).carrier := by
  ext x
  obtain ⟨y, rfl⟩ := h.bijective.2 x
  rw [h.bijective.1.mem_set_image]
  simp only [SetLike.mem_coe, Link.mem_complement, mem_sdiff, Link.carrier, mem_iUnion, mem_range,
    not_exists, link_apply]
  constructor
  · intro hy
    exact ⟨fun i t e => hy _ t (h.bijective.1 e),
      fun _ t e => hy (Fin.last n) t (h.bijective.1 ((h.apply_core t).trans e))⟩
  · rintro ⟨h1, h2⟩ i t e
    cases i using Fin.lastCases with
    | last => exact h2 0 t ((h.apply_core t).symm.trans (congrArg F e))
    | cast i => exact h1 i t (congrArg F e)

variable [SecondCountableTopology M] [CompactSpace M]

/-- **The filling of the end at the last component by a turn of its tube.** -/
def filling : TorusFilling (linkPiece T o) (linkPiece h.tube o) :=
  linkFilling T o h.tube o (T.componentTube (Fin.last n)) F (Fin.last n)
    (finSuccAboveEquiv (Fin.last n)).symm
    h.bijective.1.injOn
    (fun x hx => h.isLocalDiffeomorphAt x fun ⟨t, ht⟩ => (L.mem_complement x).1 hx _ t ht)
    (fun x hx => h.preservesAt x fun ⟨t, ht⟩ => (L.mem_complement x).1 hx _ t ht)
    h.image_complement
    (by
      rintro _ ⟨p, rfl⟩
      refine (Link.mem_complement _ _).2 fun i t e => ?_
      have hmem : L i.castSucc t ∈ range (T (Fin.last n)) := by
        rw [← h.preimage_range]
        exact ⟨p, e.symm⟩
      obtain ⟨p', hp'⟩ := hmem
      rw [← T.core] at hp'
      exact (Fin.castSucc_lt_last i).ne' (T.injective hp').1)
    (fun i p _ => by
      show F (T i.1 p) = h.tube _ p
      rw [finSuccAboveEquiv_symm_apply_last, tube_apply, Fin.castSucc_castLT])
    h.image_punctured

theorem coe_filling_incl (x : L.complement) : (h.filling.incl x).1 = F x :=
  rfl

/-- The filling is along the slope sheared by the turn. -/
theorem isSlopeStandard_filling : h.filling.IsSlopeStandard := by
  refine ⟨1, q, 0, 1, by ring, fun x => Subtype.ext ?_⟩
  obtain ⟨⟨a, b⟩, s⟩ := x
  have hb : Complex.arg (Real.exp (-s) • (b : ℂ)) = Complex.arg (b : ℂ) := by
    rw [Complex.real_smul, Complex.arg_real_mul _ (Real.exp_pos _)]
  have hw : Real.exp (-s) • (b : ℂ) ≠ 0 := smul_ne_zero (Real.exp_ne_zero _) b.coe_ne_zero
  show F (punctMap T (Fin.last n) (slopeDiffeomorph 1 q 0 1 _ (a, b), s)) =
    T (Fin.last n) (Complex.arg (a : ℂ), Real.exp (-s) • (b : ℂ))
  rw [← Circle.exp_arg a, ← Circle.exp_arg b, slopeDiffeomorph_exp, punctMap]
  simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero, Circle.exp_arg]
  rw [h.apply_tube _ _ hw, hb]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp
    ((q : ℝ) * Complex.arg (b : ℂ) + Complex.arg (a : ℂ))))
  exact T.apply_eq_iff.2 ⟨rfl, rfl, ⟨m, by linarith⟩⟩

end TubeTurn

end SeibergWitten.TorsionSide

end
