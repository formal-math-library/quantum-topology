import Canon.Other.Proofs.Lemmas.Manifold.BallsDiscTheorem
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Disc
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SumDefs
import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Canon.Other.Proofs.Lemmas.Manifold.TangentMapFamily
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveClasses

/-!
# Frames carried by isotopies and by maps along which spin structures agree

Two oriented discs in a connected manifold correspond on the closed unit ball under a map isotopic
to the identity, and such a map does not change the monodromy of a spin structure along curves of
frames. A map along which two spin structures agree carries curves of frames to ones of equal
monodromy.

## Main results

* `Canon.IsOrientedDisc.exists_isotopy_eqOn`
* `Canon.ManifoldSpinStructure.monodromy_eq_of_isotopic`
* `Canon.ManifoldSpinStructure.AgreesAlong.monodromy_eq`
-/

noncomputable section

open Set Function Filter Topology Metric Module TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

variable {n : ℕ} {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin n)) F]
  [IsManifold (𝓡 n) ∞ F] {o : ManifoldOrientation (𝓡 n) F}

/-- Two oriented discs in a connected manifold of dimension at least two correspond on the closed
unit ball under a diffeomorphism isotopic to the identity. -/
theorem IsOrientedDisc.exists_isotopy_eqOn [T2Space F] [ConnectedSpace F] (hn : 2 ≤ n)
    {i i' : EuclideanSpace ℝ (Fin n) → F} (hi : IsOrientedDisc o i) (hi' : IsOrientedDisc o i') :
    ∃ D : F ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ F, IsIsotopicToIdIn (𝓡 n) univ D ∧
      EqOn (D ∘ i) i' (closedBall 0 1) := by
  obtain ⟨h, hh, hgerm⟩ := exists_isCompactlyIsotopicToId_germs (o := o)
    (p := euclideanOrientation n) (j := fun _ : Unit => i) (j' := fun _ => i') hn
    (fun _ => hi.isLocalDiffeomorph 0) (fun _ => hi'.isLocalDiffeomorph 0)
    (fun _ => hi.preservesOrientationAt 0) (fun _ => hi'.preservesOrientationAt 0)
    (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨ε, hε, hεg⟩ := Metric.eventually_nhds_iff_ball.1 (hgerm ())
  have hd : Pairwise (Disjoint on fun _ : Unit => range i) := fun a b h =>
    (h (Subsingleton.elim a b)).elim
  have hd' : Pairwise (Disjoint on fun _ : Unit => range i') := fun a b h =>
    (h (Subsingleton.elim a b)).elim
  obtain ⟨H, hH, hHe⟩ := exists_isIsotopicToIdIn_shrink (fun _ => hi.isLocalDiffeomorph)
    (fun _ => hi.isOpenEmbedding.injective) hd (half_pos hε) 1
  obtain ⟨H', hH', hHe'⟩ := exists_isIsotopicToIdIn_shrink (fun _ => hi'.isLocalDiffeomorph)
    (fun _ => hi'.isOpenEmbedding.injective) hd' (half_pos hε) 1
  obtain ⟨G, hG, hGl, -⟩ := hH'.exists_inverse
  have hall := hG.comp (hh.isIsotopicToIdIn_univ.comp hH)
  obtain ⟨D, hD⟩ := hall.exists_diffeomorph
  refine ⟨D, hD ▸ hall, fun v hv => ?_⟩
  have hs : (ε / 2) • v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ε := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (half_pos hε).le]
    nlinarith [mem_closedBall_zero_iff.1 hv, norm_nonneg v]
  show D (i v) = i' v
  rw [hD, comp_apply, comp_apply, hHe () v hv, show h (i ((ε / 2) • v)) = i' ((ε / 2) • v) from
    hεg _ hs, ← hHe' () v hv, hGl]

variable [NeZero n]

/-- A map isotopic to the identity carries closed curves of frames to ones of the same
monodromy. -/
theorem ManifoldSpinStructure.monodromy_eq_of_isotopic (s : ManifoldSpinStructure o n) {h : F → F}
    {U : Set F} (hh : IsIsotopicToIdIn (𝓡 n) U h) (γ δ : C(Circle, PositiveFrames o n))
    (hδ : ∀ z i, (δ z).1 i = tangentMap (𝓡 n) (𝓡 n) h ((γ z).1 i)) :
    s.monodromy (closedCurveClass δ) = s.monodromy (closedCurveClass γ) := by
  obtain ⟨Φ, hΦ, hΦ', hΦ0, rfl, K, hK, -, hΦK⟩ := hh
  have hor : ∀ t, IsOrientationPreserving o o (Φ t) := fun t =>
    IsCompactlyIsotopicToId.isOrientationPreserving ⟨fun u => Φ (u * t),
      hΦ.comp ((contMDiff_fst.mul contMDiff_const).prodMk contMDiff_snd),
      hΦ'.comp ((contMDiff_fst.mul contMDiff_const).prodMk contMDiff_snd),
      fun x => by simp [hΦ0], by simp, K, hK, fun u x hx => hΦK _ x hx⟩
  have hpos : ∀ (t : ℝ) (e : PositiveFrames o n),
      IsPositiveTangentFrame o fun i => tangentMap (𝓡 n) (𝓡 n) (Φ t) (e.1 i) := fun t e => by
    obtain ⟨x, h3, hx, hp⟩ := e.2
    refine ⟨Φ t x, h3, fun i => congrArg (Φ t) (hx i), ?_⟩
    obtain ⟨hr, hv⟩ := hor t x
    refine (congrArg (IsPositiveFrame (o.orient (Φ t x))) (funext fun i => ?_)).mpr ((hv _).1 hp)
    show mfderiv (𝓡 n) (𝓡 n) (Φ t) (e.1 (Fin.cast h3 i)).proj (e.1 (Fin.cast h3 i)).2 = _
    rw [hx]
    rfl
  let W : C(ℝ × Circle, PositiveFrames o n) :=
    ⟨fun p => ⟨_, hpos p.1 (γ p.2)⟩, Continuous.subtype_mk (continuous_pi fun i =>
      (contMDiff_tangentMap_family (g := fun t x => Φ t x) hΦ).continuous.comp
        (continuous_fst.prodMk ((continuous_apply i).comp
          (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))))) _⟩
  let V : ∀ t : ℝ, C(Circle, PositiveFrames o n) := fun t => W.comp ⟨fun z => (t, z), by fun_prop⟩
  have h0 : V 0 = γ := ContinuousMap.ext fun z => Subtype.ext (funext fun i => by
    show tangentMap (𝓡 n) (𝓡 n) (Φ 0) ((γ z).1 i) = _
    rw [show ⇑(Φ 0) = id from funext hΦ0, tangentMap_id, id])
  have h1 : V 1 = δ := ContinuousMap.ext fun z => Subtype.ext (funext fun i => (hδ z i).symm)
  rw [← h0, ← h1]
  exact (congrArg s.monodromy (closedCurveClass_eq_of_homotopic
    ⟨{ toFun := fun q => W ((q.1 : ℝ), q.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun _ => rfl
       map_one_left := fun _ => rfl }⟩)).symm

/-- A map along which two spin structures agree carries curves of frames off the excepted set to
ones of the same monodromy, read with any map that extends it. -/
theorem ManifoldSpinStructure.AgreesAlong.monodromy_eq {P N : Type} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oP : ManifoldOrientation (𝓡 3) P} {o' : ManifoldOrientation (𝓡 3) N} {U : Opens P}
    {f : U → N} {g : P → N} {K : Set P} {s : ManifoldSpinStructure oP 3}
    {s' : ManifoldSpinStructure o' 3} (hs : s.AgreesAlong s' f K) (hg : ∀ a : U, g a = f a)
    (hd : ∀ x ∈ U, MDifferentiableAt (𝓡 3) (𝓡 3) g x)
    (γ : C(Circle, PositiveFrames oP 3)) (δ : C(Circle, PositiveFrames o' 3))
    (hU : ∀ z i, ((γ z).1 i).proj ∈ U) (hK : ∀ z i, ((γ z).1 i).proj ∉ K)
    (hδ : ∀ z i, (δ z).1 i = tangentMap (𝓡 3) (𝓡 3) g ((γ z).1 i)) :
    s'.monodromy (closedCurveClass δ) = s.monodromy (closedCurveClass γ) := by
  have hval : ∀ (x : U) (v : EuclideanSpace ℝ (Fin 3)),
      tangentMap (𝓡 3) (𝓡 3) (Subtype.val : U → P) ⟨x, v⟩ = ⟨(x : P), v⟩ := fun x v =>
    congrArg (Bundle.TotalSpace.mk (x : P))
      (DFunLike.congr_fun (mfderiv_subtypeVal_opens (I := 𝓡 3) U x) v)
  refine hs (fun z i => ⟨⟨_, hU z i⟩, ((γ z).1 i).2⟩) γ δ hK (fun z i => (hval ⟨_, hU z i⟩ ((γ z).1 i).2).symm)
    fun z i => ?_
  rw [hδ z i, show f = g ∘ (Subtype.val : U → P) from funext fun a => (hg a).symm,
    tangentMap_comp_at _ (hd _ (hU z i))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)]
  exact congrArg (tangentMap (𝓡 3) (𝓡 3) g) (hval ⟨_, hU z i⟩ ((γ z).1 i).2).symm

end Canon

end
