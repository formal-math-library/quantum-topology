import Canon.Topology.ManifoldGraph.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Stars of straight legs in the plane

The graph in the complex plane with one vertex at the origin and straight legs from it to given
points `d i`, whose rays from the origin are pairwise distinct; and the pleat `z ↦ z + c |Im z|`
of the plane, a homeomorphism which is linear on each of the two closed half planes and so carries
such a star onto another one, while it bends the plane along the real axis.
-/

open Set
open scoped Manifold ContDiff

namespace ManifoldGraph

/-- The rays from the origin through the points `d i` of the plane are pairwise distinct, and no
`d i` is the origin. -/
def DistinctRays {n : ℕ} (d : Fin n → ℂ) : Prop :=
  ∀ i j (s s' : ℝ), 0 < s → 0 < s' → s • d i = s' • d j → i = j ∧ s = s'

namespace DistinctRays

variable {n : ℕ} {d : Fin n → ℂ}

/-- Points of the plane any two of which are linearly independent over the reals, none of them the
origin, lie on pairwise distinct rays from the origin. -/
theorem of_cross_ne_zero (h0 : ∀ i, d i ≠ 0)
    (h : ∀ i j, i ≠ j → (d i).re * (d j).im - (d i).im * (d j).re ≠ 0) : DistinctRays d := by
  intro i j s s' hs hs' he
  by_cases hij : i = j
  · subst hij
    refine ⟨rfl, ?_⟩
    have h1 : (s - s') • d i = 0 := by rw [sub_smul, he, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right (h0 i))
  · exfalso
    have hre : s * (d i).re = s' * (d j).re := by simpa using congrArg Complex.re he
    have him : s * (d i).im = s' * (d j).im := by simpa using congrArg Complex.im he
    have key : s * s' * ((d i).re * (d j).im - (d i).im * (d j).re) = 0 := by
      have : s * s' * ((d i).re * (d j).im - (d i).im * (d j).re) =
          (s * (d i).re) * (s' * (d j).im) - (s * (d i).im) * (s' * (d j).re) := by ring
      rw [this, hre, him]
      ring
    exact h i j hij ((mul_eq_zero.1 key).resolve_left (mul_pos hs hs').ne')

variable (hd : DistinctRays d)
include hd

/-- None of the points is the origin. -/
theorem ne_zero (i : Fin n) : d i ≠ 0 := fun h =>
  absurd (hd i i 1 2 one_pos two_pos (by simp [h])).2 (by norm_num)

/-- A leg meets the origin only at its start. -/
theorem smul_eq_zero_iff (i : Fin n) (t : ℝ) : t • d i = 0 ↔ t = 0 := by
  rw [smul_eq_zero, or_iff_left (hd.ne_zero i)]

/-- The ends of the legs at the origin are their starts. -/
theorem end_eq_zero_iff (p : Fin n × Bool) :
    (if p.2 then (1 : ℝ) else 0) • d p.1 = 0 ↔ p.2 = false := by
  rw [hd.smul_eq_zero_iff]
  cases p.2 <;> simp

/-- The only end of a leg at the point `d j` is the far end of the leg to `d j`. -/
theorem end_eq_iff (p : Fin n × Bool) (j : Fin n) :
    (if p.2 then (1 : ℝ) else 0) • d p.1 = d j ↔ p = (j, true) := by
  obtain ⟨i, b⟩ := p
  cases b
  · simp only [Bool.false_eq_true, ite_false, zero_smul, Prod.mk.injEq, and_false, iff_false]
    exact fun h => hd.ne_zero j h.symm
  · simp only [ite_true, one_smul, Prod.mk.injEq, and_true]
    exact ⟨fun h => (hd i j 1 1 one_pos one_pos (by simpa using h)).1, fun h => h ▸ rfl⟩

end DistinctRays

/-- The derivative of a straight leg. -/
theorem hasDerivAt_smul_const (z : ℂ) (t : ℝ) : HasDerivAt (fun s : ℝ => s • z) z t := by
  simpa using HasDerivAt.smul_const (hasDerivAt_id' (x := t)) z

/-- The manifold derivative of a straight leg on `[0, 1]`. -/
theorem mfderivWithin_smul_const (z : ℂ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s : ℝ => s • z) (Icc 0 1) t (1 : ℝ) : ℂ) = z := by
  rw [mfderivWithin_eq_fderivWithin]
  exact ((hasDerivAt_smul_const z t).hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Icc zero_lt_one) t ht))

/-- The star in the plane with one vertex at the origin and straight legs from it to the points
`d i`, whose other ends are its remaining vertices. The number of legs is not two. -/
noncomputable def starGraph {n : ℕ} (d : Fin n → ℂ) (hd : DistinctRays d) (hn : n ≠ 2) :
    ManifoldGraph 𝓘(ℝ, ℂ) ℂ where
  V := insert 0 (range d)
  finite_V := (finite_range d).insert 0
  nE := n
  nC := 0
  edge i t := t • d i
  loop j := j.elim0
  contMDiffOn_edge i := contMDiffOn_iff_contDiffOn.2 (contDiff_id.smul contDiff_const).contDiffOn
  mfderivWithin_edge_ne_zero i t ht h := by
    have := mfderivWithin_smul_const (d i) t ht
    rw [h] at this
    exact hd.ne_zero i this.symm
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem i b := by cases b <;> simp
  cell_notMem c s hs := by
    rcases c with i | j
    · simp only [Sum.elim_inl, mem_Ioo] at hs ⊢
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty, union_empty]
      rintro (h | ⟨j, h⟩)
      · exact hs.1.ne' ((hd.smul_eq_zero_iff i s).1 h)
      · exact hs.2.ne (hd i j s 1 hs.1 one_pos (by simpa using h.symm)).2
    · exact j.elim0
  cell_inj c c' s s' hs hs' h := by
    rcases c with i | j
    · rcases c' with i' | j'
      · simp only [Sum.elim_inl, mem_Ioo] at hs hs' h
        obtain ⟨rfl, rfl⟩ := hd i i' s s' hs.1 hs'.1 h
        exact ⟨rfl, rfl⟩
      · exact j'.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    rcases hv with rfl | ⟨j, rfl⟩
    · rw [Nat.card_congr (Equiv.subtypeEquivRight fun p => hd.end_eq_zero_iff p),
        Nat.card_congr (⟨fun p => p.1.1, fun i => ⟨(i, false), rfl⟩,
          fun ⟨⟨i, b⟩, hb⟩ => by cases hb; rfl, fun i => rfl⟩ :
          {p : Fin n × Bool // p.2 = false} ≃ Fin n), Nat.card_fin]
      exact hn
    · rw [Nat.card_congr (Equiv.subtypeEquivRight fun p => hd.end_eq_iff p j)]
      simp
  valence_ext v _ hv := by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hv

variable {n : ℕ} {d : Fin n → ℂ} (hd : DistinctRays d) (hn : n ≠ 2)

/-- The origin of a star has as many ends of legs as the star has legs. -/
theorem valence_starGraph_zero : (starGraph d hd hn).valence 0 = n := by
  change Nat.card {p : Fin n × Bool // (if p.2 then (1 : ℝ) else 0) • d p.1 = 0} = n
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun p => hd.end_eq_zero_iff p),
    Nat.card_congr (⟨fun p => p.1.1, fun i => ⟨(i, false), rfl⟩,
      fun ⟨⟨i, b⟩, hb⟩ => by cases hb; rfl, fun i => rfl⟩ :
      {p : Fin n × Bool // p.2 = false} ≃ Fin n), Nat.card_fin]

/-- The points of a star: the origin and the points of the legs. -/
theorem mem_support_starGraph {x : ℂ} :
    x ∈ (starGraph d hd hn).support ↔ x = 0 ∨ ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, t • d i = x := by
  simp only [support, path, dom, mem_union, mem_iUnion, Sum.exists, Sum.elim_inl, mem_image]
  constructor
  · rintro ((rfl | ⟨i, rfl⟩) | h | ⟨j, -⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, 1, ⟨zero_le_one, le_rfl⟩, one_smul _ _⟩
    · exact Or.inr h
    · exact j.elim0
  · rintro (rfl | h)
    · exact Or.inl (mem_insert _ _)
    · exact Or.inr (Or.inl h)

end ManifoldGraph

namespace Complex

/-- The pleat of the plane with slope `c`: the map `z ↦ z + c |Im z|`, which shears the upper half
plane one way and the lower half plane the other way, and bends the plane along the real axis. -/
noncomputable def pleat (c : ℝ) (z : ℂ) : ℂ :=
  z + ((c * |z.im| : ℝ) : ℂ)

/-- A pleat keeps the imaginary part. -/
theorem pleat_im (c : ℝ) (z : ℂ) : (pleat c z).im = z.im := by
  simp [pleat]

/-- The pleat with slope `0` is the identity. -/
theorem pleat_zero (z : ℂ) : pleat 0 z = z := by
  simp [pleat]

/-- The pleats with opposite slopes are inverse to one another. -/
theorem pleat_neg_pleat (c : ℝ) (z : ℂ) : pleat (-c) (pleat c z) = z := by
  unfold pleat
  apply Complex.ext <;> simp

/-- A pleat is injective. -/
theorem pleat_injective (c : ℝ) : Function.Injective (pleat c) :=
  Function.LeftInverse.injective (pleat_neg_pleat c)

/-- A pleat commutes with the multiplication by a nonnegative real number: it is linear on each
ray from the origin. -/
theorem pleat_smul (c : ℝ) {s : ℝ} (hs : 0 ≤ s) (z : ℂ) : pleat c (s • z) = s • pleat c z := by
  unfold pleat
  apply Complex.ext
  · simp [abs_mul, abs_of_nonneg hs]
    ring
  · simp

/-- A pleat is continuous, jointly in its slope and its argument. -/
theorem continuous_pleat : Continuous fun p : ℝ × ℂ => pleat p.1 p.2 :=
  continuous_snd.add (continuous_ofReal.comp
    (continuous_fst.mul (continuous_abs.comp (continuous_im.comp continuous_snd))))

/-- The pleats with slopes `t * c`, taken together over all times `t`, as a homeomorphism of
`ℝ × ℂ` which keeps the time: an isotopy of the plane from the identity to the pleat with slope
`c`. -/
noncomputable def pleatIsotopy (c : ℝ) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) where
  toFun p := (p.1, pleat (p.1 * c) p.2)
  invFun p := (p.1, pleat (-(p.1 * c)) p.2)
  left_inv p := by simp [pleat_neg_pleat]
  right_inv p := by
    have := pleat_neg_pleat (-(p.1 * c)) p.2
    rw [neg_neg] at this
    simp [this]
  continuous_toFun := continuous_fst.prodMk
    (continuous_pleat.comp ((continuous_fst.mul continuous_const).prodMk continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    (continuous_pleat.comp ((continuous_fst.mul continuous_const).neg.prodMk continuous_snd))

/-- The value of the isotopy of pleats. -/
theorem pleatIsotopy_apply (c : ℝ) (p : ℝ × ℂ) :
    pleatIsotopy c p = (p.1, pleat (p.1 * c) p.2) :=
  rfl

end Complex

namespace ManifoldGraph

open Complex

variable {n : ℕ} {d : Fin n → ℂ}

/-- A pleat carries points on pairwise distinct rays from the origin to such points. -/
theorem DistinctRays.pleat (hd : DistinctRays d) (c : ℝ) : DistinctRays (pleat c ∘ d) := by
  intro i j s s' hs hs' h
  refine hd i j s s' hs hs' (pleat_injective c ?_)
  rw [pleat_smul c hs.le, pleat_smul c hs'.le]
  exact h

/-- A pleat carries a star onto the star whose legs end at the images of the ends of the legs. -/
theorem image_pleat_support_starGraph (hd : DistinctRays d) (hn : n ≠ 2) (c : ℝ) :
    pleat c '' (starGraph d hd hn).support = (starGraph (pleat c ∘ d) (hd.pleat c) hn).support := by
  ext y
  simp only [mem_image, mem_support_starGraph, Function.comp_apply]
  constructor
  · rintro ⟨x, rfl | ⟨i, t, ht, rfl⟩, rfl⟩
    · exact Or.inl (by simp [Complex.pleat])
    · exact Or.inr ⟨i, t, ht, (pleat_smul c ht.1 _).symm⟩
  · rintro (rfl | ⟨i, t, ht, rfl⟩)
    · exact ⟨0, Or.inl rfl, by simp [Complex.pleat]⟩
    · exact ⟨t • d i, Or.inr ⟨i, t, ht, rfl⟩, pleat_smul c ht.1 _⟩

/-- A pleat carries the vertices of a star onto those of the star whose legs end at the images of
the ends of the legs. -/
theorem image_pleat_V_starGraph (hd : DistinctRays d) (hn : n ≠ 2) (c : ℝ) :
    pleat c '' (starGraph d hd hn).V = (starGraph (pleat c ∘ d) (hd.pleat c) hn).V := by
  change pleat c '' insert 0 (range d) = insert 0 (range (pleat c ∘ d))
  rw [image_insert_eq, ← range_comp]
  simp [Complex.pleat]

end ManifoldGraph
