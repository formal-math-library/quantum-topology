import Canon.Lemmas.StatementNotions.PLFields.CollarFibres
import Canon.Lemmas.StatementNotions.PLManifold.MovedPoints
import Canon.Lemmas.StatementNotions.PLManifold.SquareInterior

/-!
# A homeomorphism that does not preserve the fibres of any bicollar

A collaring homeomorphism of the square is followed by a homeomorphism that fixes the boundary, so
that the result exchanges two points of the square.  Then it is not a collaring homeomorphism.

## Main results

* `FurtherNotions.CollarFibres.exists_forall_exists_ne`: the homeomorphism of the square.
-/

open Set Filter Topology PLBlob

noncomputable section

namespace FurtherNotions.CollarFibres

/-- A collaring homeomorphism carries interior points to interior points. -/
theorem proj_inl_notMem {k : ℕ} {M : Manifold (k + 1)} (C : CollaringHomeo M) {m : M}
    (hm : m ∉ range M.incl) : C.glue.proj (C.inl m) ∉ range M.incl := fun h =>
  hm (C.isSum.mem_rim_left.1 (C.glue.mem_range_incl_of_proj h))

/-- **The fibres of a bicollar have to be preserved**: a collaring homeomorphism of the square can
be followed by a homeomorphism that fixes the boundary so that the result exchanges two points, and
then it is not a collaring homeomorphism, for any choice of collars. -/
theorem exists_forall_exists_ne (C : CollaringHomeo square) :
    ∃ e : square.Homeo square, (∀ b, e (square.incl b) = square.incl b) ∧
      ∀ C' : CollaringHomeo square, ∃ m, C'.glue.proj (C'.inl m) ≠ e (C.glue.proj (C.inl m)) := by
  let ψ (m : square) : square := C.glue.proj (C.inl m)
  obtain ⟨ρ, hρ, -⟩ := C.exists_collapse
  have hψ : Function.Injective ψ := Function.LeftInverse.injective hρ
  let q := square.centre
  have hcl : IsOpen (range square.incl)ᶜ :=
    (isCompact_range square.isPL_incl.continuous).isClosed.isOpen_compl
  have hq : q ∈ (range square.incl)ᶜ :=
    square.notMem_range_incl_iff.2 (Metric.mem_ball_self (by norm_num))
  obtain ⟨p, hp, hpq⟩ : ∃ p ∈ (range square.incl)ᶜ, p ≠ q := by
    refine ⟨⟨fun _ => 4⁻¹, fun _ => by norm_num, fun _ => by norm_num⟩,
      square.notMem_range_incl_iff.2 ((dist_pi_lt_iff (by norm_num)).2 fun i => ?_), fun h => ?_⟩
    · show dist (4⁻¹ : ℝ) 2⁻¹ < 2⁻¹
      rw [Real.dist_eq, abs_lt]
      norm_num
    · have h : (4⁻¹ : ℝ) = 2⁻¹ := congrArg (fun x : square => x.1 0) h
      norm_num at h
  obtain ⟨h1, h2⟩ := square.isPreconnected_compl_range_incl
  obtain ⟨e, he, heU⟩ := exists_homeo_apply_eq hcl h1 disjoint_compl_left (proj_inl_notMem C hp) hq
  have hz : e (ψ q) ∈ (range square.incl)ᶜ \ {q} := by
    refine ⟨?_, fun h => hpq (hψ (EquivLike.injective e (he.trans (Eq.symm h))))⟩
    rintro ⟨b, hb⟩
    exact proj_inl_notMem C hq ⟨b, EquivLike.injective e ((heU _ fun h => h ⟨b, rfl⟩).trans hb)⟩
  obtain ⟨e', he', he'U⟩ := exists_homeo_apply_eq (hcl.sdiff isClosed_singleton) h2
    (disjoint_compl_left.mono_left sdiff_subset) hz ⟨hp, hpq⟩
  have h3 : e' (e (ψ p)) = q := (congrArg e' he).trans (he'U q fun h => h.2 rfl)
  refine ⟨e.trans e', fun b => ?_, fun C' => ?_⟩
  · exact (congrArg e' (heU _ fun h => h ⟨b, rfl⟩)).trans (he'U _ fun h => h.1 ⟨b, rfl⟩)
  · by_contra! h
    have h' (m) : C'.glue.proj (C'.inl m) = e' (e (ψ m)) := h m
    have h4 : C'.glue.proj (C'.inl (C'.glue.proj (C'.inl p))) = p := by rw [h', h', h3, he']
    exact hpq (((h' p).trans h3).symm.trans (apply_eq_of_apply_apply_eq C' h4)).symm

end FurtherNotions.CollarFibres
