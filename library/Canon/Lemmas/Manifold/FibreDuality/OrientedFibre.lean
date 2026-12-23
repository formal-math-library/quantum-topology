/-
Tubes around an oriented fibre of a map to the circle preserve the orientations.
-/
import Canon.Lemmas.Manifold.Integral.Frame
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Manifold.Period
import Canon.Surface.Torus

/-!
# Orientations of tubes around a fibre

A fibre of a map to the circle is oriented by the rule: a vector along which the map turns
anticlockwise, put before an oriented basis of the fibre, gives the orientation of the manifold.
A map from the product of the circle and the fibre which is a local diffeomorphism at a point of the
fibre and starts in such a direction then preserves the orientations there.

## Main result

* `Manifold.preservesAt_of_frameSign_fibre`
-/

open Module Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F]
  {o : Orientation I M} {oF : Orientation J F} {ι : F → M} {k : ℕ}
  {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}

/-- Bases with the same sign for two orientations define both of them or neither. -/
theorem orientation_eq_iff_of_frameSign_eq {V W α β : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype α] [DecidableEq α] [AddCommGroup W] [Module ℝ W] [Fintype β] [DecidableEq β]
    {o : _root_.Orientation ℝ V α} {o' : _root_.Orientation ℝ W β} {b : Basis α ℝ V}
    {c : Basis β ℝ W} (h : frameSign o b = frameSign o' c) :
    b.orientation = o ↔ c.orientation = o' := by
  by_cases hb : b.orientation = o <;> by_cases hc : c.orientation = o'
  · exact iff_of_true hb hc
  · rw [frameSign_basis_of_eq hb, frameSign_basis_of_ne hc] at h
    norm_num at h
  · rw [frameSign_basis_of_ne hb, frameSign_basis_of_eq hc] at h
    norm_num at h
  · exact iff_of_false hb hc

omit [FiniteDimensional ℝ E] in
/-- A tube around an oriented fibre which starts in the direction of the dual one-form preserves the
orientations. -/
theorem preservesAt_of_frameSign_fibre (hE : finrank ℝ E = k + 1) (hk : finrank ℝ E' = k)
    {f : Circle × F → M} {z : Circle} {p : F}
    (ho : ∀ (u : TangentSpace I (ι p)) (v : Fin k → TangentSpace J p), 0 < η (ι p) (fun _ => u) →
      frameSign (o.toFun (ι p)) (fun i => (Fin.cons u fun l => mfderiv J I ι p (v l) :
        Fin (k + 1) → TangentSpace I (ι p)) (Fin.cast hE i)) =
          frameSign (oF.toFun p) fun i => v (Fin.cast hk i))
    (hf : IsLocalDiffeomorphAt ((𝓡 1).prod J) I ∞ f (z, p)) (hfι : ∀ y, f (z, y) = ι y)
    (hpos : 0 < η (f (z, p))
      fun _ => mfderiv ((𝓡 1).prod J) I f (z, p) (Surface.circleTangent z, 0)) :
    (Surface.circleOrientation.prod oF).PreservesAt o f (z, p) := by
  have hd : MDifferentiableAt ((𝓡 1).prod J) I f (z, p) := hf.mdifferentiableAt (by simp)
  have hbij : Bijective (mfderiv ((𝓡 1).prod J) I f (z, p)) :=
    (hf.mfderivToContinuousLinearEquiv (by simp)).bijective
  refine (Orientation.preservesAt_or_neg (Surface.circleOrientation.prod oF) o hbij).resolve_right
    fun hneg => ?_
  let D : EuclideanSpace ℝ (Fin 1) × E' →L[ℝ] E := mfderiv ((𝓡 1).prod J) I f (z, p)
  have hDι : ∀ w : E', D (0, w) = mfderiv J I ι p w := fun w => by
    have h1 := mfderiv_comp (I := J) (I' := (𝓡 1).prod J) (I'' := I) p hd
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id :
        MDifferentiableAt J ((𝓡 1).prod J) (fun y : F => (z, y)) p)
    rw [show f ∘ (fun y => (z, y)) = ι from funext hfι, mfderiv_prod_right] at h1
    exact (congrArg (fun L => L w) h1).symm
  obtain ⟨A₀, hA₀, hAo⟩ := hneg
  let A : (EuclideanSpace ℝ (Fin 1) × E') ≃ₗ[ℝ] E := A₀
  have hA : ∀ v, A v = D v := hA₀
  let b : Basis (Fin (finrank ℝ E')) ℝ E' := finBasis ℝ E'
  let e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (Surface.circleFrame z).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)
  let B := (e.prod b).reindex
    (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1)) E')
  have hBe : B.orientation = _root_.Orientation.prod e.orientation b.orientation :=
    (_root_.Orientation.prod_basis_orientation e b).symm
  let c := (B.map A).reindex (finCongr A.finrank_eq)
  let u : _root_.Orientation ℝ E' (Fin (finrank ℝ E')) := oF.toFun p
  let w : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := o.toFun (f (z, p))
  have hc : ∀ v, b.orientation = v → c.orientation = _root_.Orientation.reindex ℝ E
      (finCongr A.finrank_eq)
        (_root_.Orientation.map _ A (_root_.Orientation.prod e.orientation v)) := fun v hv => by
    rw [Basis.orientation_reindex, Basis.orientation_map, hBe, hv]
  have h1 : b.orientation = u → c.orientation = -w := fun hb => (hc u hb).trans hAo
  have h2 : b.orientation = -u → c.orientation = w := fun hb => by
    rw [hc _ hb, _root_.Orientation.prod_neg_right, _root_.Orientation.map_neg,
      _root_.Orientation.reindex_neg]
    exact (congrArg Neg.neg hAo).trans (_root_.Orientation.neg_neg_eq _)
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  -- the frame of the tube
  let d : Fin (k + 1) → E := Fin.cons (D (Surface.circleTangent z, 0)) fun l =>
    mfderiv J I ι p (b (Fin.cast hk.symm l))
  have hcd : ∀ j, c (Fin.cast hE.symm j) = d j := by
    refine Fin.cases ?_ fun l => ?_
    · have hi : (finCongr A.finrank_eq).symm (Fin.cast hE.symm 0) =
          _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1)) E'
            (Sum.inl ⟨0, by omega⟩) := by
        apply Fin.ext
        simp [_root_.Orientation.finSumFinrankEquiv]
      simp only [c, B, Basis.reindex_apply, Basis.map_apply, hi, Equiv.symm_apply_apply]
      rw [hA, Basis.prod_apply]
      have he : ∀ i, e i = Surface.circleTangent z := fun i =>
        ((Surface.circleFrame z).reindex_apply _ i).trans (Surface.circleFrame_apply z _)
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) => D (v, 0)) (he _)
    · have hi : (finCongr A.finrank_eq).symm (Fin.cast hE.symm l.succ) =
          _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1)) E'
            (Sum.inr (Fin.cast hk.symm l)) := by
        apply Fin.ext
        simp [_root_.Orientation.finSumFinrankEquiv, hdim, Nat.add_comm]
      simp only [c, B, Basis.reindex_apply, Basis.map_apply, hi, Equiv.symm_apply_apply]
      rw [hA, Basis.prod_apply]
      exact hDι _
  have key : ∀ q : M, q = ι p → 0 < η q (fun _ => D (Surface.circleTangent z, 0)) →
      (b.orientation = u ↔ c.orientation = (o.toFun q : _root_.Orientation ℝ E _)) := by
    rintro q rfl hq
    have h := ho (D (Surface.circleTangent z, 0)) (fun l => b (Fin.cast hk.symm l)) hq
    let w' : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := o.toFun (ι p)
    have h' : frameSign w' c = frameSign u b :=
      (congrArg (frameSign w') (funext fun i => hcd (Fin.cast hE i))).trans h
    exact (orientation_eq_iff_of_frameSign_eq h').symm
  have h3 : b.orientation = u ↔ c.orientation = w := key _ (hfι p) hpos
  rcases Basis.orientation_eq_or_eq_neg b u with hb | hb
  · exact Module.Ray.ne_neg_self _ ((h3.1 hb.symm).symm.trans (h1 hb.symm))
  · have h4 : b.orientation = -u := (_root_.Orientation.neg_eq_iff.2 hb).symm
    exact Module.Ray.ne_neg_self _ ((h3.2 (h2 h4)).symm.trans h4)

end Manifold
