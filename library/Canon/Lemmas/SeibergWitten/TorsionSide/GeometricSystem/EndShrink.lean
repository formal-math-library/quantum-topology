/-
Compressing an end of a manifold with torus ends.
-/
import Canon.Lemmas.Analysis.LineGluing
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Port.Manifold.Cylinder
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Compressed ends

An increasing diffeomorphism of the line onto a ray below some height, fixing the negative
numbers, compresses the positive half of an end of a manifold into a slab.  The self-map it gives
of the manifold is an open embedding, preserves the orientation and is homotopic to the identity.

## Main definitions

* `SeibergWitten.TorsionSide.EndProfile`: the changes of height.
* `SeibergWitten.TorsionSide.TorusManifold.shrinkEnd`: the self-map.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.mapH_shrinkEnd`: it is the identity on homology.
* `SeibergWitten.TorsionSide.TorusManifold.range_shrinkEnd`: what is left out.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

/-- A change of height: an increasing diffeomorphism of the line onto a ray, fixing the negative
numbers, below `log 2`. -/
structure EndProfile where
  /-- The change of height. -/
  toFun : ℝ → ℝ
  /-- The end of the ray. -/
  bound : ℝ
  bound_pos : 0 < bound
  bound_le : bound ≤ Real.log 2
  contDiff : ContDiff ℝ ∞ toFun
  deriv_pos : ∀ t, 0 < deriv toFun t
  apply_of_nonpos : ∀ t ≤ 0, toFun t = t
  range_eq : range toFun = Iio bound

namespace EndProfile

/-- There is such a change of height. -/
theorem nonempty : Nonempty EndProfile := by
  obtain ⟨f, c, h₀, hc, hf, hf', hid, hr⟩ :=
    Real.exists_contDiff_range_eq_Iio (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  exact ⟨⟨f, c, h₀, hc, hf, hf', hid, hr⟩⟩

variable (ρ : EndProfile)

/-- A change of height increases. -/
theorem strictMono : StrictMono ρ.toFun :=
  strictMono_of_deriv_pos ρ.deriv_pos

/-- A change of height stays below its bound. -/
theorem lt_bound (t : ℝ) : ρ.toFun t < ρ.bound :=
  ρ.range_eq.le (mem_range_self t)

/-- A change of height is a local diffeomorphism of the line. -/
theorem isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ρ.toFun := fun t => by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall ρ.contDiff.contMDiff) ?_
  rw [mfderiv_eq_fderiv, ((ρ.contDiff.differentiable (by simp) t).hasDerivAt.hasFDerivAt).fderiv]
  exact show Function.Bijective fun u : ℝ => u * deriv ρ.toFun t from
    ⟨fun u v h => mul_right_cancel₀ (ρ.deriv_pos t).ne' h,
      fun v => ⟨v / deriv ρ.toFun t, div_mul_cancel₀ v (ρ.deriv_pos t).ne'⟩⟩

end EndProfile

namespace TorusManifold

variable (E : TorusManifold) (i : Fin E.numEnds)

/-- The closed half of an end and its complement in a family of changes of height: the map which
changes the height on the end and fixes all other points is continuous in both variables. -/
private theorem continuous_heightChange {X : Type*} [TopologicalSpace X] (K : C(X × ℝ, ℝ))
    (hK : ∀ x, ∀ t ≤ 0, K (x, t) = t) :
    Continuous fun z : X × E.carrier => Function.extend (E.torusEnd i)
      (fun p => E.torusEnd i (p.1, K (z.1, p.2))) id z.2 := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z.2 ∈ range (E.torusEnd i)
  · obtain ⟨p, hp⟩ := hz
    have he : Topology.IsOpenEmbedding fun y : X × (Torus × ℝ) => (y.1, E.torusEnd i y.2) :=
      Topology.IsOpenEmbedding.id.prodMap (E.isOpenEmbedding_torusEnd i)
    rw [show z = (z.1, E.torusEnd i p) from Prod.ext rfl hp.symm]
    refine (he.continuousAt_iff (x := (z.1, p))).1 (Continuous.continuousAt ?_)
    refine Continuous.congr (f := fun y : X × (Torus × ℝ) =>
      E.torusEnd i (y.2.1, K (y.1, y.2.2))) (by fun_prop) fun y => ?_
    exact ((E.isOpenEmbedding_torusEnd i).injective.extend_apply
      (fun p => E.torusEnd i (p.1, K (y.1, p.2))) id y.2).symm
  · have ho : IsOpen {y : X × E.carrier | y.2 ∉ E.torusEnd i '' {p | 0 ≤ p.2}} :=
      (E.isClosed_image_torusEnd i).isOpen_compl.preimage continuous_snd
    refine continuousAt_snd.congr ?_
    filter_upwards [ho.mem_nhds (fun h => hz (image_subset_range _ _ h))] with y hy
    by_cases hy' : y.2 ∈ range (E.torusEnd i)
    · obtain ⟨p, hp⟩ := hy'
      rw [← hp, (E.isOpenEmbedding_torusEnd i).injective.extend_apply,
        hK _ _ (not_lt.1 fun h => hy ⟨p, le_of_lt h, hp⟩)]
    · exact (Function.extend_apply' (fun p => E.torusEnd i (p.1, K (y.1, p.2))) id _ hy').symm

variable (ρ : EndProfile)

/-- The self-map which compresses an end: the identity off the end, the change of height on it. -/
def shrinkEnd : C(E.carrier, E.carrier) :=
  ⟨Function.extend (E.torusEnd i) (fun p => E.torusEnd i (p.1, ρ.toFun p.2)) id, by
    have h := E.continuous_heightChange i (X := Unit)
      ⟨fun z => ρ.toFun z.2, ρ.contDiff.continuous.comp continuous_snd⟩
      fun _ => ρ.apply_of_nonpos
    exact h.comp (continuous_const.prodMk continuous_id : Continuous fun x => ((), x))⟩

/-- On the end the height is changed. -/
theorem shrinkEnd_torusEnd (p : Torus × ℝ) :
    E.shrinkEnd i ρ (E.torusEnd i p) = E.torusEnd i (p.1, ρ.toFun p.2) :=
  show Function.extend (E.torusEnd i) (fun p => E.torusEnd i (p.1, ρ.toFun p.2)) id _ = _ from
    (E.isOpenEmbedding_torusEnd i).injective.extend_apply _ _ p

/-- Off the closed half of the end nothing moves. -/
theorem shrinkEnd_of_notMem {x : E.carrier} (hx : x ∉ E.torusEnd i '' {p | 0 ≤ p.2}) :
    E.shrinkEnd i ρ x = x := by
  by_cases h : x ∈ range (E.torusEnd i)
  · obtain ⟨p, rfl⟩ := h
    rw [shrinkEnd_torusEnd, ρ.apply_of_nonpos _ (not_lt.1 fun h' => hx ⟨p, le_of_lt h', rfl⟩)]
  · show Function.extend (E.torusEnd i) (fun p => E.torusEnd i (p.1, ρ.toFun p.2)) id x = x
    exact Function.extend_apply' _ _ _ h

/-- The other ends do not move. -/
theorem shrinkEnd_torusEnd_of_ne {j : Fin E.numEnds} (h : j ≠ i) (p : Torus × ℝ) :
    E.shrinkEnd i ρ (E.torusEnd j p) = E.torusEnd j p :=
  E.shrinkEnd_of_notMem i ρ fun ⟨p', _, hp'⟩ =>
    disjoint_left.1 (E.disjoint_torusEnd h) ⟨p, rfl⟩ ⟨p', hp'⟩

/-- The image leaves out the heights of the end not below the bound. -/
theorem range_shrinkEnd :
    range (E.shrinkEnd i ρ) = (E.torusEnd i '' {p | ρ.bound ≤ p.2})ᶜ := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, rfl⟩ ⟨p, hp, hpx⟩
    by_cases h : x ∈ range (E.torusEnd i)
    · obtain ⟨p', rfl⟩ := h
      rw [shrinkEnd_torusEnd] at hpx
      obtain rfl := (E.isOpenEmbedding_torusEnd i).injective hpx
      exact (ρ.lt_bound p'.2).not_ge hp
    · rw [E.shrinkEnd_of_notMem i ρ fun h' => h (image_subset_range _ _ h')] at hpx
      exact h ⟨p, hpx⟩
  · by_cases h : x ∈ range (E.torusEnd i)
    · obtain ⟨p, rfl⟩ := h
      obtain ⟨t, ht⟩ := ρ.range_eq.ge (not_le.1 fun h' => hx ⟨p, h', rfl⟩ : p.2 < ρ.bound)
      exact ⟨E.torusEnd i (p.1, t), by rw [shrinkEnd_torusEnd, ht]⟩
    · exact ⟨x, E.shrinkEnd_of_notMem i ρ fun h' => h (image_subset_range _ _ h')⟩

/-- The compression is injective. -/
theorem shrinkEnd_injective : Function.Injective (E.shrinkEnd i ρ) := by
  have key : ∀ {x : E.carrier}, x ∉ range (E.torusEnd i) → ∀ p,
      E.shrinkEnd i ρ x ≠ E.shrinkEnd i ρ (E.torusEnd i p) := fun {x} hx p h => by
    rw [shrinkEnd_torusEnd, E.shrinkEnd_of_notMem i ρ fun h' => hx (image_subset_range _ _ h')]
      at h
    exact hx ⟨_, h.symm⟩
  intro x y h
  by_cases hx : x ∈ range (E.torusEnd i) <;> by_cases hy : y ∈ range (E.torusEnd i)
  · obtain ⟨⟨q, t⟩, rfl⟩ := hx
    obtain ⟨⟨q', t'⟩, rfl⟩ := hy
    rw [shrinkEnd_torusEnd, shrinkEnd_torusEnd] at h
    obtain ⟨rfl, ht⟩ := Prod.ext_iff.1 ((E.isOpenEmbedding_torusEnd i).injective h)
    rw [show t = t' from ρ.strictMono.injective ht]
  · obtain ⟨p, rfl⟩ := hx
    exact absurd h.symm (key hy p)
  · obtain ⟨p, rfl⟩ := hy
    exact absurd h (key hx p)
  · rwa [E.shrinkEnd_of_notMem i ρ fun h' => hx (image_subset_range _ _ h'),
      E.shrinkEnd_of_notMem i ρ fun h' => hy (image_subset_range _ _ h')] at h

/-- The compression is smooth, as is its inverse. -/
theorem isLocalDiffeomorph_shrinkEnd :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (E.shrinkEnd i ρ) := by
  intro x
  by_cases hx : x ∈ range (E.torusEnd i)
  · obtain ⟨p, rfl⟩ := hx
    refine Manifold.isLocalDiffeomorphAt_of_comp_right (E.isLocalDiffeomorph_torusEnd i p) ?_
    rw [show E.shrinkEnd i ρ ∘ E.torusEnd i = E.torusEnd i ∘ Prod.map id ρ.toFun from
      funext fun p => E.shrinkEnd_torusEnd i ρ p]
    exact IsLocalDiffeomorphAt.comp (𝓡 3) E.carrier
      (((Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) Torus ∞).isLocalDiffeomorph.prodMap
        ρ.isLocalDiffeomorph) p) (E.isLocalDiffeomorph_torusEnd i _)
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((Diffeomorph.refl (𝓡 3) E.carrier ∞).isLocalDiffeomorph x) ?_
    filter_upwards [(E.isClosed_image_torusEnd i).isOpen_compl.mem_nhds
      fun h => hx (image_subset_range _ _ h)] with y hy
    exact (E.shrinkEnd_of_notMem i ρ hy).symm

/-- The compression is an open embedding. -/
theorem isOpenEmbedding_shrinkEnd : Topology.IsOpenEmbedding (E.shrinkEnd i ρ) :=
  (E.isLocalDiffeomorph_shrinkEnd i ρ).isOpenEmbedding' (E.shrinkEnd_injective i ρ)

/-- The compression preserves the orientation. -/
theorem preserves_shrinkEnd :
    E.orientation.Preserves E.orientation (E.shrinkEnd i ρ) := by
  rw [Manifold.Orientation.preserves_iff_forall_preservesAt]
  intro x
  have hfix : ∀ {y}, y ∉ E.torusEnd i '' {p | 0 ≤ p.2} →
      E.orientation.PreservesAt E.orientation (E.shrinkEnd i ρ) y := fun {y} hy => by
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
      (Manifold.Orientation.preservesAt_id _ _) ?_
    filter_upwards [(E.isClosed_image_torusEnd i).isOpen_compl.mem_nhds hy] with z hz
    exact (E.shrinkEnd_of_notMem i ρ hz).symm
  by_cases hx : x ∈ range (E.torusEnd i)
  · let p₀ : Torus × ℝ := (1, -1)
    have hp₀ : E.torusEnd i p₀ ∉ E.torusEnd i '' {p | 0 ≤ p.2} := fun ⟨p, hp, h⟩ => by
      obtain rfl := (E.isOpenEmbedding_torusEnd i).injective h
      norm_num [p₀] at hp
    rcases Manifold.Orientation.forall_preservesAt_or_forall_neg E.orientation E.orientation
      (n := ∞) (by simp) (isPreconnected_range (E.torusEnd i).continuous)
      fun y _ => E.isLocalDiffeomorph_shrinkEnd i ρ y with h | h
    · exact h x hx
    · exact absurd (h _ (mem_range_self p₀)) (hfix hp₀).not_neg
  · exact hfix fun h => hx (image_subset_range _ _ h)

/-- The compression is homotopic to the identity, so the identity on homology. -/
theorem mapH_shrinkEnd : mapH (E.shrinkEnd i ρ) = AddMonoidHom.id E.H := by
  have hc : Continuous fun z : I × E.carrier => Function.extend (E.torusEnd i)
      (fun p => E.torusEnd i (p.1, (1 - (z.1 : ℝ)) * ρ.toFun p.2 + (z.1 : ℝ) * p.2)) id z.2 :=
    E.continuous_heightChange i ⟨fun z : I × ℝ => (1 - (z.1 : ℝ)) * ρ.toFun z.2 + (z.1 : ℝ) * z.2,
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (ρ.contDiff.continuous.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)⟩ fun x t ht => by
      show (1 - (x : ℝ)) * ρ.toFun t + (x : ℝ) * t = t
      rw [ρ.apply_of_nonpos t ht]
      ring
  have h : (E.shrinkEnd i ρ).Homotopic (ContinuousMap.id E.carrier) :=
    ⟨{ toFun := _
       continuous_toFun := hc
       map_zero_left := fun x => by simp [shrinkEnd]
       map_one_left := fun x => by
        show Function.extend (E.torusEnd i) _ id x = x
        by_cases hx : x ∈ range (E.torusEnd i)
        · obtain ⟨p, rfl⟩ := hx
          rw [(E.isOpenEmbedding_torusEnd i).injective.extend_apply]
          simp
        · exact Function.extend_apply' _ _ _ hx }⟩
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨c, rfl⟩ := E.surjective_classMap x
  rw [mapH_classMap, integralH1.map_eq_of_homotopic h, integralH1.map_id]
  rfl

end TorusManifold

end SeibergWitten.TorsionSide

end
