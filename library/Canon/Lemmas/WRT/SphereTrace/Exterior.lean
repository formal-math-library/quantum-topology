/-
The map of the exterior of a banded link that surgery on some of its components induces.
-/
import Canon.WRT.LinkTrace
import Canon.Lemmas.Kirby.Trace
import Canon.Lemmas.Knot.ExteriorRetraction

/-!
# The exterior of a banded link after surgery on some components

Let `T` be a tube of a link `L` with `n + k` components in the 3-sphere, and let surgery along the
first `n` solid tori give `M`, the other ones being carried to the tube `TK` of a link `K` of `M`.
Then the complement of `L` maps to the complement of `K`, and the parallels of the first `n`
components become null-homotopic there, since they bound discs in the new solid tori.

## Main results

* `WRT.SphereTrace.exists_exteriorMap`: this map.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace WRT.SphereTrace

variable {n k : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + k)}
  {T : Knot.Tube L} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {K : Knot.Link (𝓡 3) M k} {TK : Knot.Tube K}

/-- A point outside the open tube of the link is outside the open tube of the sublink. -/
theorem notMem_openTube_sublink {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∉ T.openTube) : x ∉ (T.sublink (Fin.castAddEmb k)).openTube := fun h => by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
  exact hx (Set.mem_iUnion.2 ⟨Fin.castAdd k i, hi⟩)

/-- The solid tori that are not surgered lie outside the closed tube of the sublink. -/
theorem apply_natAdd_notMem_closedTube (j : Fin k) (p : ℝ × ℂ) :
    T (Fin.natAdd n j) p ∉ (T.sublink (Fin.castAddEmb k)).closedTube := fun h => by
  obtain ⟨i, q, -, hq⟩ := Set.mem_iUnion.1 h
  have h1 := congrArg Fin.val (T.injective (i := Fin.castAdd k i) (j := Fin.natAdd n j)
    (s := q.1) (t := p.1) (w := q.2) (w' := p.2) hq).1
  have := i.isLt
  simp at h1
  omega

/-- **The map of the exterior.**  Surgery along some solid tori of a link carries the complement of
the link to the complement of the rest of the link in the surgered manifold, and the parallels of
the surgered components to null-homotopic curves there. -/
theorem exists_exteriorMap (hsur : IsSurgeryAlong (T.sublink (Fin.castAddEmb k)) o g)
    (hcarry : ∀ (j : Fin k) (s : ℝ), ∀ w ∈ closedBall (0 : ℂ) 1,
      g (T (Fin.natAdd n j) (s, w)) = TK j (s, w)) :
    ∃ F : C(L.complement, K.complement),
      (∀ y : L.complement, (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ T.openTube →
        (F y : M) = g y) ∧
      ∀ (i : Fin n) (γ : C(Circle, L.complement)),
        (∀ z : Circle, (γ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          T (Fin.castAdd k i) (Complex.arg (z : ℂ), 1)) → (F.comp γ).Nullhomotopic := by
  let t := Kirby.attachingMap (T.sublink (Fin.castAddEmb k))
  obtain ⟨e, he, -, -⟩ : ∃ e : M ≃ₜ Kirby.Trace.surgeredSphere t, _ := hsur
  -- the points of the other components in the surgered sphere
  have hK : ∀ (j : Fin k) (s : ℝ), (e (K j s) : Kirby.Trace t) =
      Kirby.Trace.ball t ⟨T (Fin.natAdd n j) (s, 0),
        sphere_subset_closedBall (T (Fin.natAdd n j) (s, 0)).2⟩ := fun j s => by
    rw [← TK.core, ← hcarry j s 0 (by simp)]
    exact he _ fun h => apply_natAdd_notMem_closedTube j _ (Set.iUnion_mono (fun i =>
      Set.image_mono (Set.prod_mono le_rfl ball_subset_closedBall)) h)
  have hmem : ∀ x : T.exterior, Kirby.Trace.ball t ⟨x.1, sphere_subset_closedBall x.1.2⟩ ∈
      Kirby.Trace.surgeredSphere t := fun x => Or.inl ⟨x.1, fun i a b hb hab =>
    notMem_openTube_sublink x.2 (Set.mem_iUnion.2 ⟨i, _, ⟨trivial, by simpa using hb⟩, hab⟩), rfl⟩
  let B : C(T.exterior, K.complement) := ⟨fun x => ⟨e.symm ⟨_, hmem x⟩,
      (K.mem_complement _).2 fun j s h => by
        have h1 := hK j s
        rw [h, e.apply_symm_apply] at h1
        have h2 := congrArg Subtype.val (Kirby.Trace.ball_injective t h1)
        have h3 : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T (Fin.natAdd n j) (s, 0) :=
          Subtype.ext h2
        exact x.2 (h3 ▸ Set.mem_iUnion.2 ⟨_, _, ⟨trivial, by simp⟩, rfl⟩)⟩,
    (e.symm.continuous.comp (((continuous_quot_mk.comp continuous_inl).comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _)).subtype_mk
        _⟩
  have hB : ∀ (y : L.complement)
      (hy : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.exterior),
      (B (T.exteriorRetraction y) : M) = e.symm ⟨_, hmem ⟨y.1, hy⟩⟩ := fun y hy =>
    congrArg (fun x => (B x : M)) (T.exteriorRetraction_exteriorInclusion ⟨y.1, hy⟩)
  refine ⟨B.comp T.exteriorRetraction, fun y hy => ?_, fun i γ hγ => ?_⟩
  · refine (hB y hy).trans ?_
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext (he y.1 (notMem_openTube_sublink hy)).symm
  · let w : C(unitInterval × Circle, closedBall (0 : ℂ) 1) :=
      ⟨fun p => ⟨((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ), mem_closedBall_zero_iff.2 (by
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
          constructor <;> linarith [p.1.2.1, p.1.2.2])⟩,
        Continuous.subtype_mk (by fun_prop) _⟩
    have hh : Continuous fun p => Kirby.Trace.handle t i
        (w p, ⟨(1 : ℂ), mem_closedBall_zero_iff.2 (by simp)⟩) :=
      (continuous_quot_mk.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))).comp
        (w.continuous.prodMk continuous_const)
    have hs : ∀ p, Kirby.Trace.handle t i
        (w p, ⟨(1 : ℂ), mem_closedBall_zero_iff.2 (by simp)⟩) ∈ Kirby.Trace.surgeredSphere t :=
      fun p => Or.inr (Set.mem_iUnion.2 ⟨i, _, by simp, rfl⟩)
    let d : C(unitInterval × Circle, K.complement) :=
      ⟨fun p => ⟨e.symm ⟨_, hs p⟩, (K.mem_complement _).2 fun j s h => by
          have h1 := hK j s
          rw [h, e.apply_symm_apply] at h1
          obtain ⟨h2, h3⟩ := (Kirby.Trace.ball_eq_handle_iff t).1 h1.symm
          rw [Kirby.Trace.attach_of_norm_eq_one t h2] at h3
          have h4 : T (Fin.castAdd k i) (Complex.arg (w p : ℂ), 1) = T (Fin.natAdd n j) (s, 0) :=
            Subtype.ext (congrArg Subtype.val h3).symm
          exact one_ne_zero (T.injective h4).2.1⟩,
        (e.symm.continuous.comp (hh.subtype_mk hs)).subtype_mk _⟩
    refine ⟨d (1, 1), ⟨⟨d, fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩⟩
    · have hy : (γ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.exterior := fun hm => by
        rw [hγ z] at hm
        simpa using (T.apply_mem_openTube_iff).1 hm
      refine Eq.trans ?_ (hB (γ z) hy).symm
      refine congrArg e.symm (Subtype.ext ?_)
      refine Eq.trans ?_ (congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        Kirby.Trace.ball t ⟨x.1, sphere_subset_closedBall x.2⟩) (hγ z)).symm
      symm
      refine Quot.sound ⟨i, z, ⟨1, mem_closedBall_zero_iff.2 (by simp)⟩, rfl, ?_⟩
      simp [w]
    · refine congrArg e.symm (Subtype.ext ?_)
      simp [w]

end WRT.SphereTrace
