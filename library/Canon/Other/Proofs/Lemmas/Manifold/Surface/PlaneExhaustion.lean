import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Sum
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs

/-!
# An open set of a surface exhausted by planes is a plane

In an oriented surface an embedded plane whose range holds a closed disc of another one is changed,
with the same range, so that it agrees with that one on a smaller disc: by the disc theorem the
two agree near the centre after an isotopy, and squeezing the disc carries this to the whole disc.
So an open set in which every compact set lies in an embedded plane is one.

## Main results

* `exists_plane_range_eq_eqOn_closedBall`: changing a plane on a disc;
* `exists_plane_range_eq_of_forall_compact`: the union of planes.
-/

noncomputable section

open Set Function Filter Topology Metric Module OpenPartialHomeomorph
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {e ψ : EuclideanSpace ℝ (Fin 2) → M}

/-- The shrinking of the plane onto a disc about the origin is a local diffeomorphism. -/
theorem isLocalDiffeomorph_univBall {r : ℝ} (hr : 0 < r) :
    IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (univBall (0 : EuclideanSpace ℝ (Fin 2)) r) := fun q =>
  ⟨{ (univBall (0 : EuclideanSpace ℝ (Fin 2)) r).toPartialEquiv with
      open_source := (univBall (0 : EuclideanSpace ℝ (Fin 2)) r).open_source
      open_target := (univBall (0 : EuclideanSpace ℝ (Fin 2)) r).open_target
      contMDiffOn_toFun := (contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff.contMDiffOn
      contMDiffOn_invFun := by
        show ContMDiffOn (𝓡 2) (𝓡 2) ∞ (univBall (0 : EuclideanSpace ℝ (Fin 2)) r).symm
          (univBall (0 : EuclideanSpace ℝ (Fin 2)) r).target
        rw [univBall_target _ hr]
        exact contDiffOn_univBall_symm (n := (⊤ : ℕ∞)) |>.contMDiffOn },
    (univBall_source (0 : EuclideanSpace ℝ (Fin 2)) r).symm ▸ mem_univ q, fun _ _ => rfl⟩

omit [T2Space M] in
/-- An embedded plane can be composed with a motion of the plane so that it starts at a given
point of its range with a given sense of rotation there. -/
theorem exists_plane_comp_of_mem_range (o : ManifoldOrientation (𝓡 2) M)
    (hψ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ψ) {x : M} (hx : x ∈ range ψ)
    (p : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    ∃ T : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2), ψ (T 0) = x ∧
      PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) o (ψ ∘ T) 0 := by
  have : IsManifold (𝓡 2) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨v, rfl⟩ := hx
  let A : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
    { toEquiv := Equiv.addRight v
      contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
  let R : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
    (PuncturedSum.reflect 1).toContinuousLinearEquiv.toDiffeomorph
  have hA0 : A 0 = v := zero_add v
  have hAR : (R.trans A) 0 = v := by
    show A (PuncturedSum.reflect 1 0) = v
    rw [map_zero]
    exact hA0
  rcases preservesOrientationAt_or_neg (o := ManifoldOrientation.ofVectorSpace p) (o' := o)
    (bijective_differential ((A.isLocalDiffeomorph 0).comp (g := ψ) (hg := hψ _))
      (by simp)) with h | h
  · exact ⟨A, congrArg ψ hA0, h⟩
  refine ⟨R.trans A, congrArg ψ hAR, ?_⟩
  have hd : MDifferentiableAt (𝓡 2) (𝓡 2) (ψ ∘ A) 0 :=
    ((A.isLocalDiffeomorph 0).comp (g := ψ) (hg := hψ _)).mdifferentiableAt (by simp)
  refine (preservesOrientationAt_or_neg (o := ManifoldOrientation.ofVectorSpace p) (o' := o)
    (bijective_differential (((R.trans A).isLocalDiffeomorph 0).comp (g := ψ) (hg := hψ _))
      (by simp))).resolve_right fun hneg => ?_
  have hR0 : R 0 = 0 := map_zero (PuncturedSum.reflect 1)
  have hR : PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p)
      (ManifoldOrientation.ofVectorSpace p) R 0 := by
    refine PreservesOrientationAt.of_comp_left (g := ψ ∘ A) (o'' := -o) ?_ hneg ?_
      (R.mdifferentiable (by simp) 0)
    · rw [hR0]; exact h
    · rw [hR0]; exact hd
  unfold PreservesOrientationAt differential at hR
  rw [mfderiv_eq_fderiv] at hR
  have hpos := (preservesOrientation_self_iff_det_pos _ p).1 hR
  have hd : fderiv ℝ (R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 0 =
      ((PuncturedSum.reflect 1).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    (PuncturedSum.reflect 1).toContinuousLinearEquiv.fderiv
  rw [hd] at hpos
  have hdet : LinearMap.det ((PuncturedSum.reflect 1).toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap = -1 :=
    PuncturedSum.det_reflect 1
  linarith

/-- An embedded plane whose range holds a closed disc of a second one can be changed, keeping its
range, so as to agree with the second one on any smaller disc. -/
theorem exists_plane_range_eq_eqOn_closedBall (o : ManifoldOrientation (𝓡 2) M)
    (he : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e) (hei : Injective e)
    (hψ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ψ) (hψi : Injective ψ) {r R : ℝ} (hr : 0 < r)
    (hrR : r < R) (hsub : e '' closedBall 0 R ⊆ range ψ) :
    ∃ e' : EuclideanSpace ℝ (Fin 2) → M, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e' ∧ Injective e' ∧
      range e' = range ψ ∧ EqOn e' e (closedBall 0 r) := by
  have hR : 0 < R := hr.trans hrR
  have : IsManifold (𝓡 2) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q => univBall (0 : EuclideanSpace ℝ (Fin 2)) R q
  have hu : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ u := isLocalDiffeomorph_univBall hR
  have hus : (univBall (0 : EuclideanSpace ℝ (Fin 2)) R).source = univ := univBall_source _ _
  have hui : Injective u :=
    ((univBall (0 : EuclideanSpace ℝ (Fin 2)) R).isOpenEmbedding hus).injective
  have hu0 : u 0 = 0 := univBall_apply_zero _ _
  have hub : ∀ q, u q ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R := fun q => by
    rw [← univBall_target (0 : EuclideanSpace ℝ (Fin 2)) hR]
    exact OpenPartialHomeomorph.map_source _ (hus ▸ mem_univ q)
  set E : EuclideanSpace ℝ (Fin 2) → M := e ∘ u with hE
  have hEd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ E := fun q => (hu q).comp (g := e) (hg := he _)
  have hEi : Injective E := hei.comp hui
  have hEψ : range E ⊆ range ψ :=
    range_subset_iff.2 fun q => hsub ⟨u q, ball_subset_closedBall (hub q), rfl⟩
  -- the two planes centred at one point with one sense of rotation
  obtain ⟨p, hp⟩ : ∃ p : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))),
      PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) o e 0 := by
    let q₀ := (finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
    rcases preservesOrientationAt_or_neg (o := ManifoldOrientation.ofVectorSpace q₀) (o' := o)
      (bijective_differential (he 0) (by simp)) with h | h
    · exact ⟨q₀, h⟩
    · refine ⟨-q₀, ?_⟩
      rw [show ManifoldOrientation.ofVectorSpace (-q₀) = -ManifoldOrientation.ofVectorSpace q₀ by
        ext x; rfl]
      exact preservesOrientationAt_neg_left_iff.2 h
  obtain ⟨T, hT0, hTo⟩ := exists_plane_comp_of_mem_range o hψ
    (hsub ⟨0, mem_closedBall_self hR.le, rfl⟩) p
  have hTd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (ψ ∘ T) :=
    fun q => (T.isLocalDiffeomorph q).comp (g := ψ) (hg := hψ _)
  obtain ⟨h, hh, hgerm⟩ := exists_isIsotopicToIdIn_germ (hTd 0) (he 0) hTo hp hT0 hψ.isOpen_range
    (mem_range_self (T 0))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hgerm
  -- squeeze the disc into the part where they agree
  have huε : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      u y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ε :=
    hu.contMDiff.continuous.continuousAt.eventually_mem
      (by rw [hu0]; exact ball_mem_nhds 0 hε)
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff_ball.1 huε
  set u' := (univBall (0 : EuclideanSpace ℝ (Fin 2)) R).symm with hu'
  obtain ⟨C, hC⟩ : ∃ C, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, ‖u' x‖ ≤ C :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r).exists_bound_of_continuousOn
      ((continuousOn_univBall_symm _ _).mono (closedBall_subset_ball hrR))
  obtain ⟨G, hG, hGe⟩ := LocalDiffeotopy.mem_extendableMaps_of_det_pos
    (A := (δ / (|C| + 1)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (by
      rw [show ((δ / (|C| + 1)) • ContinuousLinearMap.id ℝ
        (EuclideanSpace ℝ (Fin 2))).toLinearMap = (δ / (|C| + 1)) • LinearMap.id from rfl,
        LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos (by positivity) _) C
  have hΦ : IsIsotopicToIdIn (𝓡 2) (range ψ) (extendById E G) :=
    isIsotopicToIdIn_extendById_of_supported hEd hEi hEψ hG
  obtain ⟨Φ', hΦ', hΦl, hΦr⟩ := hΦ.exists_inverse
  obtain ⟨φ, hφ⟩ := (hΦ'.comp hh).exists_diffeomorph
  have hc : IsIsotopicToIdIn (𝓡 2) univ (extendById u G) :=
    isIsotopicToIdIn_extendById_of_supported hu hui (subset_univ _) hG
  obtain ⟨c, hc'⟩ := hc.exists_diffeomorph
  refine ⟨φ ∘ (ψ ∘ (c.trans T)), fun q =>
    (((c.trans T).isLocalDiffeomorph q).comp (g := ψ) (hg := hψ _)).comp (g := φ)
      (hg := φ.isLocalDiffeomorph _),
    φ.injective.comp (hψi.comp (c.trans T).injective), ?_, fun x hx => ?_⟩
  · have himg : φ '' range ψ = range ψ := by
      rw [hφ]
      refine Subset.antisymm ((hΦ'.comp hh).mapsTo.image_subset) fun y hy => ?_
      obtain ⟨g, hg, -, hgr⟩ := (hΦ'.comp hh).exists_inverse
      exact ⟨g y, hg.mapsTo hy, hgr y⟩
    rw [range_comp, range_comp, EquivLike.range_eq_univ (c.trans T), image_univ, himg]
  · have hxu : x ∈ (univBall (0 : EuclideanSpace ℝ (Fin 2)) R).target := by
      rw [univBall_target _ hR]
      exact closedBall_subset_ball hrR hx
    have hy : u (u' x) = x := OpenPartialHomeomorph.right_inv _ hxu
    have hCx : u' x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) C :=
      mem_closedBall_zero_iff.2 (hC x hx)
    have hGy : ‖G (u' x)‖ < δ := by
      rw [hGe _ hCx]
      show ‖(δ / (|C| + 1)) • u' x‖ < δ
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]
      nlinarith [hC x hx, le_abs_self C]
    have hcx : c x = u (G (u' x)) := by
      rw [hc']
      conv_lhs => rw [← hy]
      exact extendById_apply hui _ _
    have hfix : h (ψ (T (c x))) = e (c x) := by
      rw [hcx]
      exact hball _ (hδball _ (mem_ball_zero_iff.2 hGy))
    show φ (ψ (T (c x))) = e x
    rw [hφ, comp_apply, hfix, hcx]
    show Φ' (E (G (u' x))) = e x
    rw [← extendById_apply hEi G, hΦl]
    show e (u (u' x)) = e x
    rw [hy]

/-- An open set of an oriented surface whose compact subsets lie in embedded planes inside it is
an embedded plane. -/
theorem exists_plane_range_eq_of_forall_compact [SecondCountableTopology M]
    (o : ManifoldOrientation (𝓡 2) M) {U : Set M} (hU : IsOpen U)
    (hcover : ∀ K ⊆ U, IsCompact K → ∃ ψ : EuclideanSpace ℝ (Fin 2) → M,
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ψ ∧ Injective ψ ∧ range ψ ⊆ U ∧ K ⊆ range ψ) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → M, Injective φ ∧ IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ ∧
      range φ = U := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) M
  have := hU.locallyCompactSpace
  obtain ⟨K, hK⟩ : ∃ K : CompactExhaustion U, True := ⟨default, trivial⟩
  let Good : (EuclideanSpace ℝ (Fin 2) → M) → Prop := fun e =>
    IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e ∧ Injective e ∧ range e ⊆ U
  -- a plane and a radius, the disc of that radius holding the compact sets passed so far
  have step : ∀ (k : ℕ) (p : (EuclideanSpace ℝ (Fin 2) → M) × ℝ), Good p.1 ∧ (k : ℝ) < p.2 →
      ∃ p' : (EuclideanSpace ℝ (Fin 2) → M) × ℝ, (Good p'.1 ∧ ((k + 1 : ℕ) : ℝ) < p'.2) ∧
        p.2 ≤ p'.2 ∧ EqOn p'.1 p.1 (closedBall 0 p.2) ∧
        Subtype.val '' K k ⊆ p'.1 '' closedBall 0 p'.2 := by
    rintro k ⟨e, r⟩ ⟨⟨he, hei, heU⟩, hkr⟩
    have hK' : IsCompact (Subtype.val '' K k) := (K.isCompact k).image continuous_subtype_val
    obtain ⟨ψ, hψ, hψi, hψU, hsub⟩ := hcover (Subtype.val '' K k ∪ e '' closedBall 0 (r + 1))
      (union_subset (Subtype.coe_image_subset _ _) ((image_subset_range _ _).trans heU))
      (hK'.union ((isCompact_closedBall _ _).image he.contMDiff.continuous))
    obtain ⟨e', he', hei', hr, heq⟩ := exists_plane_range_eq_eqOn_closedBall o he hei hψ hψi
      (r := r) (R := r + 1) ((Nat.cast_nonneg k).trans_lt hkr) (by linarith)
      (subset_union_right.trans hsub)
    obtain ⟨m, hm⟩ := hK'.elim_directed_cover (fun m : ℕ => e' '' ball 0 m)
      (fun m => he'.isOpenMap _ isOpen_ball) (fun y hy => by
        obtain ⟨x, rfl⟩ := hr.symm.subset (subset_union_left.trans hsub hy)
        obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
        exact mem_iUnion.2 ⟨m, x, mem_ball_zero_iff.2 hm, rfl⟩)
      (directed_of_isDirected_le fun i j hij =>
        image_mono (ball_subset_ball (Nat.cast_le.2 hij)))
    exact ⟨(e', max r m + 1), ⟨⟨he', hei', hr ▸ hψU⟩, by push_cast; linarith [le_max_left r m]⟩,
      by linarith [le_max_left r m], heq, hm.trans (image_mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith [le_max_right r m]))))⟩
  choose next hnext hnextR hnextEq hnextK using step
  obtain ⟨ψ₀, h₀, h₀i, h₀U, -⟩ := hcover ∅ (empty_subset U) isCompact_empty
  let seq : ∀ k : ℕ, {p : (EuclideanSpace ℝ (Fin 2) → M) × ℝ // Good p.1 ∧ (k : ℝ) < p.2} :=
    fun k => k.rec ⟨(ψ₀, 1), ⟨h₀, h₀i, h₀U⟩, by simp⟩
      fun j p => ⟨next j p.1 p.2, hnext j p.1 p.2⟩
  let a : ℕ → EuclideanSpace ℝ (Fin 2) → M := fun k => (seq k).1.1
  let r : ℕ → ℝ := fun k => (seq k).1.2
  have hr : ∀ k : ℕ, (k : ℝ) < r k := fun k => (seq k).2.2
  have hrm : Monotone r := monotone_nat_of_le_succ fun k => hnextR k _ (seq k).2
  have hmono : ∀ k l, k ≤ l → EqOn (a l) (a k) (closedBall 0 (r k)) := by
    intro k l hkl
    induction l, hkl using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ l hkl ih =>
      intro x hx
      rw [← ih hx]
      exact hnextEq l _ (seq l).2 (closedBall_subset_closedBall (hrm hkl) hx)
  let φ : EuclideanSpace ℝ (Fin 2) → M := fun x => a ⌈‖x‖⌉₊ x
  have hφ : ∀ k x, ‖x‖ ≤ r k → φ x = a k x := fun k x hx => by
    have hx' : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r ⌈‖x‖⌉₊) :=
      mem_closedBall_zero_iff.2 ((Nat.le_ceil ‖x‖).trans (hr _).le)
    rcases le_total k ⌈‖x‖⌉₊ with hk | hk
    · exact hmono k _ hk (mem_closedBall_zero_iff.2 hx)
    · exact (hmono _ k hk hx').symm
  refine ⟨φ, fun x y hxy => ?_, fun x => ?_, Subset.antisymm (range_subset_iff.2 fun x =>
    (seq _).2.1.2.2 (mem_range_self x)) fun y hy => ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_ge (max ‖x‖ ‖y‖)
    rw [hφ k x ((le_max_left _ _).trans (hk.trans (hr k).le)),
      hφ k y ((le_max_right _ _).trans (hk.trans (hr k).le))] at hxy
    exact (seq k).2.1.2.1 hxy
  · obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
    obtain ⟨P, hxP, hP⟩ := (seq k).2.1.1 x
    refine ⟨{ P.toOpenPartialHomeomorph.restrOpen (ball 0 (r k)) isOpen_ball with
        contMDiffOn_toFun := P.contMDiffOn_toFun.mono inter_subset_left
        contMDiffOn_invFun := P.contMDiffOn_invFun.mono inter_subset_left },
      ⟨hxP, mem_ball_zero_iff.2 (hk.trans_lt (hr k))⟩, fun y hy => ?_⟩
    exact (hφ k y (mem_ball_zero_iff.1 hy.2).le).trans (hP hy.1)
  · obtain ⟨k, hk⟩ := K.exists_mem ⟨y, hy⟩
    obtain ⟨x, hx, hxy⟩ := hnextK k _ (seq k).2 ⟨_, hk, rfl⟩
    exact ⟨x, (hφ (k + 1) x (mem_closedBall_zero_iff.1 hx)).trans hxy⟩

end Canon
