import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Manifold.OrientedBoundary

/-!
# Oriented boundaries of manifolds modelled on a half-space

For a manifold `W` modelled on a closed half-space and a manifold `M` without boundary, the
boundary orientation can be checked on one frame at each point, it is determined by the
orientation of `W`, and a spin boundary is an oriented boundary.

## Main statements

* `Manifold.Orientation.IsBoundary.of_forall_exists_basis`: `M` is the oriented boundary of `W`
  as soon as every positive basis of `M` gives, with some outward vector in front, a positive
  basis of `W`.
* `Manifold.Orientation.IsBoundary.toFun_eq`: the boundary orientation is determined.
* `Manifold.SpinStructureB.IsBoundaryOf.isBoundary`: a spin boundary is an oriented boundary.
-/

open scoped Manifold ContDiff
open Module Set

namespace Manifold

variable {m : ℕ} [NeZero m] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace m) W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Boundary

variable [IsManifold I 1 M] [BoundarylessManifold I M] [FiniteDimensional ℝ E]
  [IsManifold (𝓡∂ m) 1 W] {oM : Orientation I M} {oW : Orientation (𝓡∂ m) W} {j : M → W}

/-- The boundary orientation is determined: two orientations of `M`, without boundary, that
make it the oriented boundary of `W`, modelled on a closed half-space, by the same map and for
the same orientation of `W` agree at every point. -/
theorem Orientation.IsBoundary.toFun_eq {oM' : Orientation I M} (hM : oM.IsBoundary j oW)
    (hM' : oM'.IsBoundary j oW) (x : M) : oM.toFun x = oM'.toFun x := by
  obtain ⟨hj, -, hrange, hinj, h, hor⟩ := hM
  obtain ⟨-, -, -, -, h', hor'⟩ := hM'
  have hbd : (𝓡∂ m).IsBoundaryPoint (j x) := by
    have hx : j x ∈ (𝓡∂ m).boundary W := hrange ▸ mem_range_self x
    exact hx
  let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := Module.finBasis ℝ E
  obtain ⟨c, hc0, hci⟩ := exists_basis_isOutwardPointing ((hj x).mdifferentiableAt one_ne_zero)
    BoundarylessManifold.isInteriorPoint hbd (hinj x) h b
  have h1 := hor x b c hc0 hci
  have h2 := hor' x b c hc0 hci
  by_cases hb : b.orientation = oM.toFun x
  · rw [← hb, h2.2 (h1.1 hb)]
  · have hb' : ¬ b.orientation = oM'.toFun x := fun hb' => hb (h1.2 (h2.1 hb'))
    rw [(b.orientation_ne_iff_eq_neg _).1 (Ne.symm hb),
      (b.orientation_ne_iff_eq_neg _).1 (Ne.symm hb')]

/-- A criterion for oriented boundaries, with one frame at each point.  Let `W` be modelled on
a closed half-space, `M` be without boundary, of one dimension less, and `j : M → W` be a
continuously differentiable embedding onto the boundary of `W`.  If every positive basis
`e_1, …, e_n` of a tangent space of `M` gives a positive basis `ν, dj e_1, …, dj e_n` of the
tangent space of `W`, for some outward vector `ν`, and, in dimension zero, a point of `M` is
positive as soon as the outward vectors at its image are, then `M` is the oriented boundary of
`W`: the condition then holds for every outward vector. -/
theorem Orientation.IsBoundary.of_forall_exists_basis (hj : ContMDiff I (𝓡∂ m) 1 j)
    (hemb : Topology.IsEmbedding j) (hrange : range j = (𝓡∂ m).boundary W)
    (h : finrank ℝ E + 1 = finrank ℝ (EuclideanSpace ℝ (Fin m)))
    (hpos : ∀ (x : M) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)),
      b.orientation = oM.toFun x →
        ∃ c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (TangentSpace (𝓡∂ m) (j x)),
          c.orientation = oW.toFun (j x) ∧ IsOutwardPointing (𝓡∂ m) (j x) (c (Fin.cast h 0)) ∧
            ∀ i : Fin (finrank ℝ E), c (Fin.cast h i.succ) = mfderiv I (𝓡∂ m) j x (b i))
    (hzero : finrank ℝ E = 0 → ∀ (x : M)
      (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (TangentSpace (𝓡∂ m) (j x))),
      c.orientation = oW.toFun (j x) → IsOutwardPointing (𝓡∂ m) (j x) (c (Fin.cast h 0)) →
        ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x), b.orientation = oM.toFun x) :
    oM.IsBoundary j oW := by
  have hbd : ∀ x, (𝓡∂ m).IsBoundaryPoint (j x) := fun x => by
    have hx : j x ∈ (𝓡∂ m).boundary W := hrange ▸ mem_range_self x
    exact hx
  let ℓ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin m)).toLinearMap
  have hℓ : ∀ (x : M) (v : TangentSpace I x), ℓ (mfderiv I (𝓡∂ m) j x v) = 0 := fun x v =>
    mfderiv_apply_zero_eq_zero ((hj x).mdifferentiableAt one_ne_zero)
      BoundarylessManifold.isInteriorPoint (hbd x) v
  have hout : ∀ (x : M) (v : EuclideanSpace ℝ (Fin m)),
      IsOutwardPointing (𝓡∂ m) (j x) v → ℓ v < 0 := fun x v hv =>
    ((isOutwardPointing_iff_apply_zero_neg _ _).1 hv).2
  have hsucc : ∀ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m))), i ≠ Fin.cast h 0 →
      ∃ i' : Fin (finrank ℝ E), i = Fin.cast h i'.succ := by
    intro i hi
    have hne : Fin.cast h.symm i ≠ 0 := fun h0 => hi (Fin.ext (by simpa using congrArg Fin.val h0))
    obtain ⟨i', hi'⟩ := Fin.exists_succ_eq.2 hne
    exact ⟨i', Fin.ext (by simpa using (congrArg Fin.val hi').symm)⟩
  have key : ∀ (x : M) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x))
      (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (TangentSpace (𝓡∂ m) (j x))),
      IsOutwardPointing (𝓡∂ m) (j x) (c (Fin.cast h 0)) →
      (∀ i : Fin (finrank ℝ E), c (Fin.cast h i.succ) = mfderiv I (𝓡∂ m) j x (b i)) →
      b.orientation = oM.toFun x → c.orientation = oW.toFun (j x) := by
    intro x b c hc0 hci hb
    obtain ⟨c', hc', hc'0, hc'i⟩ := hpos x b hb
    rw [← hc']
    refine Basis.orientation_eq_of_forall_ne c c' (Fin.cast h 0) (fun i hi => ?_) ℓ
      (fun i hi => ?_) (hout x _ hc0) (hout x _ hc'0)
    · obtain ⟨i', rfl⟩ := hsucc i hi
      rw [hci, hc'i]
    · obtain ⟨i', rfl⟩ := hsucc i hi
      rw [hc'i]
      exact hℓ x _
  refine ⟨hj, hemb, hrange, fun x => ?_, h, fun x b c hc0 hci => ⟨key x b c hc0 hci, fun hc => ?_⟩⟩
  · rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | hpos'
    · have : Subsingleton E := finrank_zero_iff.1 h0
      exact fun v w _ => Subsingleton.elim (α := E) v w
    · have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, hpos'⟩⟩
      let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) :=
        (Module.finBasis ℝ E).adjustToOrientation (oM.toFun x)
      obtain ⟨c, -, -, hci⟩ := hpos x b (Basis.orientation_adjustToOrientation _ _)
      have hli : LinearIndependent ℝ fun i => mfderiv I (𝓡∂ m) j x (b i) := by
        have hc := c.linearIndependent.comp (fun i : Fin (finrank ℝ E) => Fin.cast h i.succ)
          (fun a a' haa => Fin.succ_injective _ (Fin.cast_injective h haa))
        convert hc using 1
        funext i
        exact (hci i).symm
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hv' : ∑ i, b.repr v i • mfderiv I (𝓡∂ m) j x (b i) = 0 := by
        rw [← hv]
        conv_rhs => rw [← b.sum_repr v]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
      have hcoef := Fintype.linearIndependent_iff.1 hli _ hv'
      rw [← b.sum_repr v]
      exact Finset.sum_eq_zero fun i _ => by rw [hcoef i, zero_smul]
  · by_contra hb
    rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | hpos'
    · obtain ⟨b', hb'⟩ := hzero h0 x c hc hc0
      have : IsEmpty (Fin (finrank ℝ E)) := by
        rw [h0]
        infer_instance
      exact hb (by rw [Basis.orientation_isEmpty, ← hb', Basis.orientation_isEmpty])
    · let i₀ : Fin (finrank ℝ E) := ⟨0, hpos'⟩
      have hb' : (b.unitsSMul (Function.update 1 i₀ (-1))).orientation = oM.toFun x := by
        rw [Basis.orientation_neg_single]
        exact ((b.orientation_ne_iff_eq_neg _).1 (Ne.symm hb)).symm
      have hne : Fin.cast h 0 ≠ Fin.cast h i₀.succ := fun h0 =>
        (Fin.succ_ne_zero i₀).symm (Fin.cast_injective h h0)
      have hkey := key x (b.unitsSMul (Function.update 1 i₀ (-1)))
        (c.unitsSMul (Function.update 1 (Fin.cast h i₀.succ) (-1))) (by
          rw [Basis.unitsSMul_apply, Function.update_of_ne hne, Pi.one_apply, one_smul]
          exact hc0) (fun i => by
          rw [Basis.unitsSMul_apply, Basis.unitsSMul_apply]
          rcases eq_or_ne i i₀ with rfl | hi
          · rw [Function.update_self, Function.update_self, Units.smul_def, Units.smul_def,
              map_smul, hci]
          · rw [Function.update_of_ne hi, Function.update_of_ne (fun h0 =>
              hi (Fin.succ_injective _ (Fin.cast_injective h h0))), Pi.one_apply, Pi.one_apply,
              one_smul, one_smul, hci]) hb'
      rw [Basis.orientation_neg_single, hc] at hkey
      exact Module.Ray.ne_neg_self _ hkey.symm

/-- A spin boundary is an oriented boundary: if `M`, without boundary, with a spin structure
is the spin boundary of `W`, modelled on a closed half-space, then `M` with its orientation is
the oriented boundary of `W` with its orientation. -/
theorem SpinStructureB.IsBoundaryOf.isBoundary [ConnectedSpace M] [ConnectedSpace W]
    {p₀ : OrientedFrameBundle oM} {σ : SpinStructureB oM p₀}
    {F : C(OrientedFrameBundle oM, OrientedFrameBundle oW)} {τ : SpinStructureB oW (F p₀)}
    (hσ : σ.IsBoundaryOf j F τ) : oM.IsBoundary j oW := by
  obtain ⟨hj, hemb, hrange, ⟨h, hF, hex⟩, -⟩ := hσ
  refine Orientation.IsBoundary.of_forall_exists_basis hj hemb hrange h (fun x b hb => ?_)
    (fun _ x c hc hc0 => ?_)
  · obtain ⟨hbase, hout, hvec⟩ := hF ⟨(x, fun i => ⟨x, b i⟩), b, hb, fun _ => rfl⟩
    generalize F ⟨(x, fun i => ⟨x, b i⟩), b, hb, fun _ => rfl⟩ = q at hbase hout hvec
    obtain ⟨⟨w, fr⟩, c', hc', hfr⟩ := q
    change w = j x at hbase
    subst hbase
    have hval : ∀ k, @id (EuclideanSpace ℝ (Fin m)) (fr k).2 = c' k := fun k =>
      congrArg (fun v : TangentBundle (𝓡∂ m) W => @id (EuclideanSpace ℝ (Fin m)) v.2) (hfr k)
    refine ⟨c', hc', ?_, fun i => ?_⟩
    · rw [← hval]
      exact hout
    · rw [← hval]
      exact congrArg (fun v : TangentBundle (𝓡∂ m) W => @id (EuclideanSpace ℝ (Fin m)) v.2)
        (hvec i)
  · obtain ⟨p, rfl⟩ := hex x ⟨(j x, fun i => ⟨j x, c i⟩), c, hc, fun _ => rfl⟩ rfl hc0
    obtain ⟨b, hb, -⟩ := p.2
    exact ⟨b, hb⟩

end Boundary

end Manifold
