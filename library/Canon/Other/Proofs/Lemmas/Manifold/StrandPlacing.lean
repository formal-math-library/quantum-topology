import Canon.Other.Proofs.Lemmas.Manifold.Graph.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Graph.InteriorStrand
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Neighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Shift
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs

/-!
# Placing pieces of strands at given sites

In a compact oriented three-manifold, with or without boundary, let sites be given, that is
parametrisations of neighbourhoods of interior points off a ribbon graph with interior coupons,
and for each of them a strand in its component. An orientation preserving diffeomorphism,
supported in a compact set of the interior and fixing the coupons, then carries the graph to one
that meets each site, near its centre, in the middle axis alone, run by the given strand with its
framing along the first axis.

## Main results

* `Canon.EmbeddedRibbonGraph.exists_strandPlacement`
-/

noncomputable section

open Set Filter Function Module Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Boundaryless

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E3 X] [IsManifold (𝓡 3) ∞ X]
  {n : ℕ} {U : Set X}

/-- Finitely many points are pushed to as many others, each inside its own connected open set. -/
private lemma exists_pushPoints {q s : Fin n → X} (hq : Injective q) (hs : Injective s)
    (hqs : ∀ i j, q i ≠ s j)
    (hC : ∀ i, ∃ C, IsOpen C ∧ IsPreconnected C ∧ C ⊆ U ∧ q i ∈ C ∧ s i ∈ C) :
    ∃ g, IsIsotopicToIdIn (𝓡 3) U g ∧ ∀ i, g (q i) = s i := by
  classical
  have : IsManifold (𝓡 3) 1 X := IsManifold.of_le (n := ∞) (by simp)
  suffices h : ∀ A : Finset (Fin n),
      ∃ g, IsIsotopicToIdIn (𝓡 3) U g ∧ ∀ i, g (q i) = if i ∈ A then s i else q i by
    obtain ⟨g, hg, h⟩ := h Finset.univ
    exact ⟨g, hg, fun i => (h i).trans (by simp)⟩
  intro A
  induction A using Finset.induction with
  | empty => exact ⟨id, .id, fun i => by simp⟩
  | @insert a A ha ih =>
    obtain ⟨g, hg, hgA⟩ := ih
    obtain ⟨C, hCo, hCc, hCU, hqa, hsa⟩ := hC a
    set Z : Set X := q '' {a}ᶜ ∪ s '' {a}ᶜ
    have hZ : Z.Finite := (toFinite _).union (toFinite _)
    have : Finite Z := hZ.to_subtype
    have hZc : IsPreconnected (C \ Z) :=
      isPreconnected_diff_of_subset_curveImages (I := 𝓡 3) (γ := fun (z : Z) (_ : ℝ) => z.1)
        (s := fun _ => {0}) (by simp) hCo hCc (fun _ _ _ => contMDiffAt_const) hZ.isClosed
        fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, 0, rfl, rfl⟩
    obtain ⟨g', hg', hg'a⟩ := exists_isIsotopicToIdIn_apply_eq (n := 3)
      (hCo.sdiff hZ.isClosed) hZc (x := q a) (y := s a)
      ⟨hqa, by rintro (⟨j, hj, e⟩ | ⟨j, -, e⟩)
               exacts [hj (hq e), hqs a j e.symm]⟩
      ⟨hsa, by rintro (⟨j, -, e⟩ | ⟨j, hj, e⟩)
               exacts [hqs j a e, hj (hs e)]⟩
    refine ⟨g' ∘ g, (hg'.mono (sdiff_subset.trans hCU)).comp hg, fun i => ?_⟩
    rw [comp_apply, hgA]
    by_cases hia : i = a
    · subst hia
      simp [ha, hg'a]
    · simp only [Finset.mem_insert, hia, false_or]
      exact hg'.apply_of_notMem fun h => h.2 <| by
        split_ifs
        exacts [.inr ⟨i, hia, rfl⟩, .inl ⟨i, hia, rfl⟩]

variable {o : ManifoldOrientation (𝓡 3) X} {p : Orientation ℝ E3 (Fin (finrank ℝ E3))}

/-- Germs of parametrisations at finitely many points are changed into others by an isotopy
inside any open set holding the points. -/
private lemma exists_alignGerms {r : Fin n → Orientation ℝ E3 (Fin (finrank ℝ E3))}
    {j j' : Fin n → E3 → X}
    (hj : ∀ i, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (j i) 0)
    (hj' : ∀ i, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (j' i) 0)
    (hjo : ∀ i, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace (r i)) o (j i) 0)
    (hjo' : ∀ i, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace (r i)) o (j' i) 0)
    (h0 : ∀ i, j i 0 = j' i 0) (hinj : Injective fun i => j' i 0) (hU : IsOpen U)
    (hjU : ∀ i, j' i 0 ∈ U) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) U h ∧ ∀ i, h ∘ j i =ᶠ[𝓝 0] j' i := by
  classical
  obtain ⟨V, hV, hdis⟩ := (finite_range fun i => j' i 0).t2_separation
  set O : Fin n → Set X := fun i => V (j' i 0) ∩ U
  have hOo : ∀ i, IsOpen (O i) := fun i => (hV _).2.inter hU
  have hOm : ∀ i, j' i 0 ∈ O i := fun i => ⟨(hV _).1, hjU i⟩
  have hOd : ∀ i k, i ≠ k → ∀ x ∈ O i, x ∉ O k := fun i k hik x hx hx' =>
    (hdis (mem_range_self i) (mem_range_self k) (hinj.ne hik)).le_bot ⟨hx.1, hx'.1⟩
  suffices h : ∀ A : Finset (Fin n), ∃ h, IsIsotopicToIdIn (𝓡 3) (⋃ i ∈ A, O i) h ∧
      ∀ i ∈ A, h ∘ j i =ᶠ[𝓝 0] j' i by
    obtain ⟨h, hh, hj⟩ := h Finset.univ
    exact ⟨h, hh.mono (iUnion₂_subset fun i _ => inter_subset_right),
      fun i => hj i (Finset.mem_univ i)⟩
  intro A
  induction A using Finset.induction with
  | empty => exact ⟨id, .id, by simp⟩
  | @insert a A ha ih =>
    obtain ⟨h, hh, hhA⟩ := ih
    obtain ⟨g, hg, hga⟩ := exists_isIsotopicToIdIn_germ (hj a) (hj' a) (hjo a) (hjo' a) (h0 a)
      (hOo a) (by rw [h0 a]; exact hOm a)
    refine ⟨g ∘ h, (hg.mono (subset_iUnion₂_of_subset a (Finset.mem_insert_self a A)
      subset_rfl)).comp (hh.mono (biUnion_subset_biUnion_left fun i hi =>
        Finset.mem_insert_of_mem hi)), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hiA
    · filter_upwards [hga, (hj i).contMDiffAt.continuousAt.preimage_mem_nhds
        ((hOo i).mem_nhds (by rw [h0 i]; exact hOm i))] with x hx hxO
      rw [comp_apply, comp_apply, hh.apply_of_notMem]
      · exact hx
      · intro hx'
        obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx'
        exact hOd i k (fun e => ha (e ▸ hk)) _ hxO hxk
    · filter_upwards [hhA i hiA, (hj' i).contMDiffAt.continuousAt.preimage_mem_nhds
        ((hOo i).mem_nhds (hOm i))] with x hx hxO
      rw [comp_apply, comp_apply, show h (j i x) = j' i x from hx]
      exact hg.apply_of_notMem (hOd i a (fun e => ha (e ▸ hiA)) _ hxO)

/-- The linear change from the axes of a site to those of a strand box. -/
private def axes (ε : ℝ) : E3 →L[ℝ] E3 :=
  (Matrix.toEuclideanLin !![-1, 0, 0; 0, 0, ε; 0, 1, 0]).toContinuousLinearMap

private lemma axes_apply (ε : ℝ) (x : E3) : axes ε x = !₂[-x 0, ε * x 2, x 1] := by
  ext i
  fin_cases i <;> simp [axes, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma det_axes (ε : ℝ) : LinearMap.det (axes ε).toLinearMap = ε := by
  rw [show (axes ε).toLinearMap =
      Matrix.toLpLin 2 2 !![-1, 0, 0; 0, 0, ε; 0, 1, 0] from rfl,
    Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_fin_three]
  simp

omit [T2Space X] in
/-- A parametrisation can be precomposed with a change of axes so as to preserve orientations at
the origin. -/
private lemma exists_axes {f : E3 → X} (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f 0) :
    ∃ ε : ℝ, ε ≠ 0 ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (f ∘ axes ε) 0 ∧
      PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) o (f ∘ axes ε) 0 := by
  have : IsManifold (𝓡 3) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have key : ∀ (q : Orientation ℝ E3 (Fin (finrank ℝ E3))) (ε : ℝ), ε ≠ 0 →
      PreservesOrientationAt (ManifoldOrientation.ofVectorSpace q) o f 0 →
      PreservesOrientation (axes ε).toLinearMap p q →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (f ∘ axes ε) 0 ∧
        PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) o (f ∘ axes ε) 0 :=
    fun q ε hε hfq haxes => by
      let L := (axes ε).toContinuousLinearEquivOfDetNeZero
        (show LinearMap.det (axes ε).toLinearMap ≠ 0 by rwa [det_axes])
      have hL : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (axes ε) 0 :=
        L.toDiffeomorph.isLocalDiffeomorph 0
      refine ⟨hL.comp (g := f) (hg := by rw [map_zero]; exact hf),
        PreservesOrientationAt.comp (o' := ManifoldOrientation.ofVectorSpace q)
          (by rw [map_zero]; exact hfq) ?_
          (by rw [map_zero]; exact hf.mdifferentiableAt (by simp))
          (hL.mdifferentiableAt (by simp))⟩
      unfold PreservesOrientationAt differential
      rw [mfderiv_eq_fderiv, (axes ε).fderiv]
      exact haxes
  rcases preservesOrientationAt_or_neg (o := ManifoldOrientation.ofVectorSpace p) (o' := o)
    (bijective_differential hf (by simp)) with h | h
  · exact ⟨1, one_ne_zero, key p 1 one_ne_zero h
      ((preservesOrientation_self_iff_det_pos _ p).2 (by rw [det_axes]; norm_num))⟩
  · have hbij : Bijective (axes (-1)).toLinearMap :=
      ((axes (-1)).toContinuousLinearEquivOfDetNeZero
        (show LinearMap.det (axes (-1)).toLinearMap ≠ 0 by rw [det_axes]; norm_num)).bijective
    refine ⟨-1, by norm_num, key (-p) (-1) (by norm_num) ?_
      ((preservesOrientation_or_neg hbij p p).resolve_left fun hp => ?_)⟩
    · rw [show ManifoldOrientation.ofVectorSpace (-p) = -ManifoldOrientation.ofVectorSpace p from
        by ext x; rfl]
      exact preservesOrientationAt_neg_left_iff.2 h
    · have := (preservesOrientation_self_iff_det_pos _ p).1 hp
      rw [det_axes] at this
      linarith

end Boundaryless

namespace EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] (T : EmbeddedRibbonGraph κ Coupon I F)

omit [FiniteDimensional ℝ E] [CompactSpace F] [T2Space F] in
/-- Inner points of strands lie on no coupon. -/
lemma curve_notMem_coupon {e : T.Strand} {t : ℝ} (ht : t ∈ interior (T.domain e))
    (k : Fin T.numCoupons) : T.curve e t ∉ T.coupon k '' Icc (0 : ℝ × ℝ) 1 := by
  rcases e with i | i
  · exact T.loop_notMem_coupon i t k
  · exact T.edge_notMem_coupon i t
      (interior_Icc (a := (0 : ℝ)) ▸ (show t ∈ interior (Icc (0 : ℝ) 1) from ht)) k

/-- Strands are placed at given sites: an orientation preserving diffeomorphism supported in a
compact set of the interior and fixing the coupons carries the graph so that it meets each site,
near the centre, in the middle axis alone, run by the given strand with its framing along the
first axis. -/
theorem exists_strandPlacement (L : E ≃L[ℝ] E3) (o : ManifoldOrientation I F)
    (hcoupon : ∀ k, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.coupon k p ∈ I.interior F)
    (hstrand : ∀ e, ∀ t ∈ interior (T.domain e), T.curve e t ∈ I.interior F) {n : ℕ}
    (site : Fin n → E3 → F) (hsite : ∀ i, IsLocalDiffeomorphAt (𝓡 3) I ∞ (site i) 0)
    (hint : ∀ i, site i 0 ∈ I.interior F) (hinj : Injective fun i => site i 0)
    (hoff : ∀ i, site i 0 ∉ T.image) (strand : Fin n → T.Strand)
    (hcomp : ∀ i, T.curve (strand i) 0 ∈ connectedComponent (site i 0)) :
    ∃ (ψ : F ≃ₘ^∞⟮I, I⟯ F) (K : Set F), IsCompact K ∧ K ⊆ I.interior F ∧ (∀ x ∉ K, ψ x = x) ∧
      IsOrientationPreserving o o ψ ∧
      (∀ k, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ψ (T.coupon k p) = T.coupon k p) ∧
      ∀ i, ∀ᶠ x in 𝓝 (0 : E3), (site i x ∈ ψ '' T.image ↔ x 0 = 0 ∧ x 2 = 0) ∧
        ∀ e, ∀ t ∈ T.domain e, ψ (T.curve e t) = site i x →
          T.strandColour e = T.strandColour (strand i) ∧
          differential I I ψ (T.curve e t) (T.band e t).2 =
            differential (𝓡 3) I (site i) x (EuclideanSpace.single 0 1) ∧
          ∃ l : ℝ, 0 < l ∧ differential I I ψ (T.curve e t) (T.velocity e t) =
            l • differential (𝓡 3) I (site i) x (EuclideanSpace.single 1 1) := by
  classical
  have : IsManifold I 1 F := IsManifold.of_le (n := ∞) (by simp)
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology F := ChartedSpace.secondCountable_of_sigmaCompact H F
  obtain ⟨X, _, _, _, _, o₀, ι, hι, he, hr, hιo⟩ := exists_interiorModel_of_equiv L o
  have : SecondCountableTopology X := he.toIsEmbedding.secondCountableTopology
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E3 X
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace E3 X
  have : IsManifold (𝓡 3) 1 X := IsManifold.of_le (n := ∞) (by simp)
  choose s' hs' using fun i => (hr.symm ▸ hint i : site i 0 ∈ range ι)
  -- the coupons, as pieces of the copy of the interior
  have hsq : ∀ k, ∃ f : ℝ × ℝ → X, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ f ∧
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, (ι ∘ f) =ᶠ[𝓝 p] T.coupon k := fun k => by
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc (a := (0 : ℝ × ℝ))
        (b := 1)).exists_cthickening_subset_open
      ((I.isOpen_interior (n := ∞) (M := F) (by simp)).preimage (T.smooth_coupon k).continuous)
      (hcoupon k)
    set c : ℝ × ℝ := (1 / 2, 1 / 2)
    let χ : ContDiffBump c := ⟨1 / 2 + δ / 2, 1 / 2 + δ, by linarith, by linarith⟩
    set ρ : ℝ × ℝ → ℝ × ℝ := fun p => c + χ p • (p - c)
    have hρ : ∀ p, ρ p ∈ Metric.cthickening δ (Icc (0 : ℝ × ℝ) 1) := fun p => by
      have hn : ‖ρ p - c‖ ≤ 1 / 2 + δ := by
        rw [show ρ p - c = χ p • (p - c) from add_sub_cancel_left _ _, norm_smul,
          Real.norm_of_nonneg χ.nonneg]
        by_cases hp : p ∈ support χ
        · rw [χ.support_eq, mem_ball_iff_norm] at hp
          exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans hp.le
        · rw [show χ p = 0 from notMem_support.1 hp, zero_mul]
          linarith
      have hsq : Icc (0 : ℝ × ℝ) 1 = Metric.closedBall c (1 / 2) := by
        rw [show c = ((1 / 2 : ℝ), (1 / 2 : ℝ)) from rfl, ← closedBall_prod_same,
          Real.closedBall_eq_Icc, Icc_prod_Icc]
        norm_num
        rfl
      rw [hsq, cthickening_closedBall hδ.le (by norm_num), Metric.mem_closedBall, dist_eq_norm]
      linarith
    choose f hf using fun p => (hr.symm ▸ hsub (hρ p) : T.coupon k (ρ p) ∈ range ι)
    have hρs : ContDiff ℝ ∞ ρ :=
      contDiff_const.add (χ.contDiff.smul (contDiff_id.sub contDiff_const))
    have hfc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (ι ∘ f) :=
      ((T.smooth_coupon k).comp hρs.contMDiff).congr hf
    refine ⟨f, fun p => (hι _).contMDiffAt_of_comp_o
      (he.isEmbedding.isInducing.continuous_iff.2 hfc.continuous).continuousAt (hfc p),
      fun p hp => ?_⟩
    filter_upwards [Metric.ball_mem_nhds p (half_pos hδ)] with x hx
    have hp' : dist p c ≤ 1 / 2 := by
      simp only [dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
      simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one, Prod.fst_sub,
        Prod.snd_sub, c] at *
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    rw [comp_apply, hf]
    congr 1
    have : χ x = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall.2
      ((dist_triangle x p c).trans
        (by linarith [Metric.mem_ball.1 hx, show χ.rIn = 1 / 2 + δ / 2 from rfl])))
    simp [ρ, this]
  choose f hfs hfk using hsq
  have hconv : Convex ℝ (Icc (0 : ℝ × ℝ) 1) := by
    rw [Prod.zero_eq_mk, Prod.one_eq_mk, ← Icc_prod_Icc]
    exact (convex_Icc _ _).prod (convex_Icc _ _)
  have hfval : ∀ k, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ι (f k p) = T.coupon k p := fun k p hp =>
    (hfk k p hp).eq_of_nhds
  set P : Set X := ⋃ k, f k '' Icc (0 : ℝ × ℝ) 1
  have hPc : IsClosed P := isClosed_iUnion_of_finite fun k =>
    (isCompact_Icc.image (hfs k).continuous).isClosed
  have hPι : ∀ x ∈ P, ∃ k, ι x ∈ T.coupon k '' Icc (0 : ℝ × ℝ) 1 := fun x hx => by
    obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact ⟨k, p, hp, (hfval k p hp).symm⟩
  have himm : ∀ k, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (f k) p) := fun k p hp a b hab => by
    have h := T.immersed_coupon k p hp
    simp only [differential, ← (hfk k p hp).mfderiv_eq,
      mfderiv_comp p (hι.mdifferentiable (by simp) _) ((hfs k).mdifferentiableAt (by simp))] at h
    exact h (congrArg (mfderiv (𝓡 3) I ι (f k p)) hab)
  have hfinj : InjOn (fun p : Fin T.numCoupons × (ℝ × ℝ) => f p.1 p.2)
      {p | p.2 ∈ Icc (0 : ℝ × ℝ) 1} := fun a ha b hb h =>
    T.injOn_coupon ha hb <| show T.coupon a.1 a.2 = T.coupon b.1 b.2 by
      rw [← hfval _ _ ha, ← hfval _ _ hb]
      exact congrArg ι h
  -- chosen inner points of the strands
  set τ : Fin n → ℝ := fun i => ((i : ℕ) + 1 : ℝ) / (n + 1)
  have hτ : ∀ i, τ i ∈ Ioo (0 : ℝ) 1 := fun i => by
    have : (i : ℝ) < n := by exact_mod_cast i.2
    exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  have hIcc : ∀ e : T.Strand, Icc (0 : ℝ) 1 ⊆ T.domain e := fun e => by
    rcases e with i | i
    exacts [subset_univ _, subset_rfl]
  have hτd : ∀ i e, τ i ∈ interior (T.domain e) := fun i e =>
    interior_mono (hIcc e) (by rw [interior_Icc]; exact hτ i)
  choose q hq using fun i => (hr.symm ▸ hstrand _ _ (hτd i (strand i)) :
    T.curve (strand i) (τ i) ∈ range ι)
  have hqimage : ∀ i, ι (q i) ∈ T.image := fun i => Or.inl <|
    mem_iUnion.2 ⟨strand i, τ i, interior_subset (hτd i _), (hq i).symm⟩
  have hqinj : Injective q := fun i k h => by
    have h' : T.curve (strand i) (τ i) = T.curve (strand k) (τ k) := by rw [← hq i, ← hq k, h]
    obtain ⟨hek, -⟩ := T.band_velocity_eq_of_curve_eq (interior_subset (hτd i _))
      (interior_subset (hτd k _)) h'
    rw [hek] at h'
    have hu := T.curve_injOn_of_dist_lt (interior_subset (hτd i _)) (interior_subset (hτd k _))
      (abs_lt.2 ⟨by linarith [(hτ i).1, (hτ k).2], by linarith [(hτ i).2, (hτ k).1]⟩) h'
    have : ((i : ℕ) : ℝ) = k := by
      have h2 := (div_left_inj' (show ((n : ℝ) + 1) ≠ 0 by positivity)).1 hu
      linarith
    exact Fin.ext (by exact_mod_cast this)
  have hsinj : Injective s' := fun i k h => hinj (by simp only [← hs', h])
  have hqP : ∀ i, q i ∉ P := fun i hi => by
    obtain ⟨k, hk⟩ := hPι _ hi
    exact T.curve_notMem_coupon (hτd i _) k (hq i ▸ hk)
  have hsP : ∀ i, s' i ∉ P := fun i hi => by
    obtain ⟨k, hk⟩ := hPι _ hi
    exact hoff i (hs' i ▸ Or.inr (mem_iUnion.2 ⟨k, hk⟩))
  have hqC : ∀ i, q i ∈ connectedComponent (s' i) := fun i => by
    have h₁ : T.curve (strand i) (τ i) ∈ connectedComponent (site i 0) := by
      rw [connectedComponent_eq (hcomp i)]
      exact (isPreconnected_Icc.image _
        ((T.contMDiffOn_curve _).continuousOn.mono (hIcc _))).subset_connectedComponent
          ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ ⟨τ i, Ioo_subset_Icc_self (hτ i), rfl⟩
    have h₂ := mem_connectedComponentIn_interior (hint i) (hstrand _ _ (hτd i _)) h₁
    rw [← hq i, ← hs' i, ← hr] at h₂
    refine (IsPreconnected.subset_connectedComponent (s := ι ⁻¹' connectedComponentIn (range ι)
      (ι (s' i))) ?_ (mem_connectedComponentIn (mem_range_self _))) h₂
    rw [← he.isEmbedding.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset (connectedComponentIn_subset _ _)]
    exact isPreconnected_connectedComponentIn
  have hC : ∀ i, ∃ C, IsOpen C ∧ IsPreconnected C ∧ C ⊆ Pᶜ ∧ q i ∈ C ∧ s' i ∈ C := fun i => by
    set C := connectedComponent (s' i)
    refine ⟨C \ P, isOpen_connectedComponent.sdiff hPc, ?_, fun x hx => hx.2,
      ⟨hqC i, hqP i⟩, ⟨mem_connectedComponent, hsP i⟩⟩
    let J := {k // f k '' Icc (0 : ℝ × ℝ) 1 ⊆ C}
    rw [show C \ P = C \ ⋃ k : J, f k.1 '' Icc (0 : ℝ × ℝ) 1 from Set.ext fun x =>
      and_congr_right fun hx => not_congr ⟨fun h => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 h
        refine mem_iUnion.2 ⟨⟨k, ?_⟩, hk⟩
        rw [show C = connectedComponent x from connectedComponent_eq hx]
        exact (hconv.isPreconnected.image _ (hfs k).continuous.continuousOn)
          |>.subset_connectedComponent hk, fun h => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨k.1, hk⟩⟩]
    exact isPreconnected_diff_pieces (fun k : J => hfs k.1) (fun _ => isCompact_Icc)
      (fun _ => hconv) (c := fun _ => ((1 / 2 : ℝ), (1 / 2 : ℝ)))
      (fun _ => by
        rw [Prod.zero_eq_mk, Prod.one_eq_mk, Icc_prod_eq, interior_prod_eq, interior_Icc]
        norm_num)
      (fun k => himm k.1)
      (fun a ha b hb h => by
        have := hfinj (x₁ := (a.1.1, a.2)) (x₂ := (b.1.1, b.2)) ha hb h
        simp only [Prod.mk.injEq] at this
        exact Prod.ext (Subtype.ext this.1) this.2)
      isOpen_connectedComponent isPreconnected_connectedComponent fun k => k.2
  -- first the points, then the germs
  obtain ⟨g, hg, hgq⟩ := exists_pushPoints (U := Pᶜ) hqinj hsinj (fun i k h =>
    hoff k (hs' k ▸ h ▸ hqimage i)) hC
  choose φ σ hφ hφinj hφo hφimage _ _ hσ hφdata using fun i =>
    T.exists_strandBox_preimage hι he o₀ (hτd i (strand i)) ⟨q i, hq i⟩
  obtain ⟨gd, hgd⟩ := hg.exists_diffeomorph
  set c₀ : E3 := !₂[1, 0, 1]
  let shift : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 :=
    { toEquiv := Equiv.addLeft c₀
      contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
  have hbox : ∀ i, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (g ∘ φ i ∘ shift) 0 := fun i =>
    ((shift.isLocalDiffeomorph 0).comp (g := φ i) (hg := hφ i _)).comp (g := g)
      (hg := by rw [← hgd]; exact gd.isLocalDiffeomorph _)
  set j' : Fin n → E3 → X := fun i => (hι (s' i)).localInverse ∘ site i
  have hj'0 : ∀ i, j' i 0 = s' i := fun i => by
    show (hι (s' i)).localInverse (site i 0) = s' i
    rw [← hs' i]
    exact (hι (s' i)).localInverse_left_inv (hι (s' i)).localInverse_mem_target
  have hj' : ∀ i, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (j' i) 0 := fun i =>
    (hsite i).comp (g := (hι (s' i)).localInverse)
      (hg := by rw [← hs' i]; exact (hι (s' i)).localInverse_isLocalDiffeomorphAt)
  have hιj' : ∀ i, ι ∘ j' i =ᶠ[𝓝 0] site i := fun i => by
    filter_upwards [(hsite i).contMDiffAt.continuousAt.eventually
      (((hι (s' i)).localInverse_eventuallyEq_right).filter_mono (by rw [hs' i]))] with x hx
    exact hx
  have horient : ∀ i, ∃ (ε : ℝ) (d : Orientation ℝ E3 (Fin (finrank ℝ E3))), ε ≠ 0 ∧
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ((g ∘ φ i ∘ shift) ∘ axes ε) 0 ∧
      PreservesOrientationAt (ManifoldOrientation.ofVectorSpace d) o₀ (j' i) 0 ∧
      PreservesOrientationAt (ManifoldOrientation.ofVectorSpace d) o₀
        ((g ∘ φ i ∘ shift) ∘ axes ε) 0 := fun i => by
    set d₀ := (finBasis ℝ E3).orientation
    obtain ⟨d, hd⟩ : ∃ d, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace d) o₀
        (j' i) 0 := by
      rcases preservesOrientationAt_or_neg (o := ManifoldOrientation.ofVectorSpace d₀) (o' := o₀)
        (bijective_differential (hj' i) (by simp)) with h | h
      · exact ⟨d₀, h⟩
      · refine ⟨-d₀, ?_⟩
        rw [show ManifoldOrientation.ofVectorSpace (-d₀) = -ManifoldOrientation.ofVectorSpace d₀
          from by ext x; rfl]
        exact preservesOrientationAt_neg_left_iff.2 h
    obtain ⟨ε, hε, hl, ho⟩ := exists_axes (o := o₀) (p := d) (hbox i)
    exact ⟨ε, d, hε, hl, hd, ho⟩
  choose ε d hε hjl hjo' hjo using horient
  set A : Fin n → E3 → E3 := fun i x => c₀ + axes (ε i) x
  have hq₀ : ∀ i, φ i c₀ = q i := fun i => he.injective <| by
    rw [(hφdata i 1).2.1, hσ i, hq i]
  obtain ⟨h, hh, hhj⟩ := exists_alignGerms (j := fun i => (g ∘ φ i ∘ shift) ∘ axes (ε i))
    hjl hj' hjo hjo' (fun i => by
      rw [hj'0 i, ← hgq i, ← hq₀ i]
      show g (φ i (c₀ + axes (ε i) 0)) = g (φ i c₀)
      rw [map_zero, add_zero])
    (by simpa only [hj'0] using hsinj) hPc.isOpen_compl fun i => by rw [hj'0 i]; exact hsP i
  have hG := hh.comp hg
  obtain ⟨Φ, -, -, -, hΦ, K, hK, hKP, hKΦ⟩ := id hG
  set ψ := Manifold.extendDiffeomorph he.injective hι (Φ 1) hK (hKΦ 1)
  have hψι : ∀ x, ψ (ι x) = ι (h (g x)) := fun x => by
    rw [Manifold.extendDiffeomorph_apply, hΦ]
    rfl
  have hψout : ∀ x ∉ ι '' K, ψ x = x := fun x hx =>
    Manifold.extend_comp_id_of_notMem he.injective (hKΦ 1) hx
  refine ⟨ψ, ι '' K, hK.image hι.contMDiff.continuous, hr ▸ image_subset_range ι K, hψout,
    fun y => ?_, fun k p hp => ?_, fun i => ?_⟩
  · by_cases hy : y ∈ ι '' K
    · obtain ⟨x, -, rfl⟩ := hy
      refine PreservesOrientationAt.of_comp_right (hιo x) ?_
        (ψ.mdifferentiable (by simp) _) (hι.mdifferentiable (by simp) x)
      exact (PreservesOrientationAt.comp (g := ι) (f := h ∘ g) (hιo _)
        (hG.isCompactlyIsotopicToId.isOrientationPreserving x) (hι.mdifferentiable (by simp) _)
        (hG.contMDiff.mdifferentiable (by simp) x)).congr (Eventually.of_forall hψι)
    · refine (preservesOrientationAt_id y).congr ?_
      filter_upwards [((hK.image hι.contMDiff.continuous).isClosed.isOpen_compl).mem_nhds hy]
        with x hx using hψout x hx
  · rw [← hfval k p hp, hψι]
    exact congrArg ι (hG.apply_of_notMem fun h' => h' (mem_iUnion.2 ⟨k, p, hp, rfl⟩))
  have hgerm : (fun x => ψ (ι (φ i (A i x)))) =ᶠ[𝓝 0] site i := by
    filter_upwards [hhj i, hιj' i] with x hx hx'
    rw [hψι, ← hx']
    exact congrArg ι hx
  filter_upwards [eventually_eventually_nhds.2 hgerm] with x hx
  have hx0 : ψ (ι (φ i (A i x))) = site i x := hx.self_of_nhds
  have hA0 : A i x 0 = 1 - x 0 := by simp [A, c₀, axes_apply, sub_eq_add_neg]
  have hA1 : A i x 1 = ε i * x 2 := by simp [A, c₀, axes_apply]
  refine ⟨?_, fun e t ht het => ?_⟩
  · have hψinj : Injective (⇑ψ) := ψ.injective
    rw [← hx0, hψinj.mem_set_image, hφimage, hA0, hA1, sub_eq_self, mul_eq_zero]
    simp [hε i]
  have hcu : T.curve e t = ι (φ i (A i x)) := ψ.injective (het.trans hx0.symm)
  have hmem : T.curve e t ∈ T.image := Or.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)
  rw [hcu] at hmem
  obtain ⟨hl0, hl1⟩ := (hφimage i _).1 hmem
  obtain ⟨hzd, hzc, hzb, a, ha, hzv⟩ := hφdata i (A i x 2)
  have hAx : (!₂[1, 0, A i x 2] : E3) = A i x := by
    ext k
    fin_cases k <;> simp [hl0, hl1]
  rw [hAx] at hzc hzb hzv
  obtain ⟨hes, hband, hvel⟩ := T.band_velocity_eq_of_curve_eq ht (interior_subset hzd)
    (hcu.trans hzc)
  have hA : HasMFDerivAt (𝓡 3) (𝓡 3) (A i) x (axes (ε i)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((axes (ε i)).hasFDerivAt.const_add c₀)
  have hd : ∀ w, differential (𝓡 3) I (site i) x w = differential I I ψ (ι (φ i (A i x)))
      (differential (𝓡 3) I (ι ∘ φ i) (A i x) (axes (ε i) w)) := fun w => by
    have hf : MDifferentiableAt (𝓡 3) I (ι ∘ φ i) (A i x) :=
      (hι.mdifferentiable (by simp) _).comp _ ((hφ i _).mdifferentiableAt (by simp))
    have h' := ((ψ.mdifferentiable (by simp) _).hasMFDerivAt.comp x
      (hf.hasMFDerivAt.comp x hA)).mfderiv
    exact DFunLike.congr_fun ((EventuallyEq.mfderiv_eq (EventuallyEq.symm hx)).trans h') w
  refine ⟨congrArg T.strandColour hes.symm, ?_, a, ha, ?_⟩
  · rw [hd, hcu, axes_apply, show (T.band e t).2 = ((T.band (strand i) (σ i (A i x 2))).2 : E) from
      (congrArg (fun q : TangentBundle I F => (q.2 : E)) hband).symm, ← hzb]
    congr 2
    ext k
    fin_cases k <;> simp
  · rw [hd, hcu, axes_apply, ← hvel, hzv, map_smul]
    congr 3
    ext k
    fin_cases k <;> simp

end EmbeddedRibbonGraph

end Canon
