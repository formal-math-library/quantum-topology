import Canon.Other.Proofs.Lemmas.Manifold.OpenPush
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.CycleDisc
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.HandleCycle
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.PushedFace
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.SettingSurgery
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ZeroSurgeryFace

/-!
# No Scharlemann cycle against a surgery sphere

In the surgered manifold the surgery sphere is a wall, the core of the new solid torus between
two neighbouring marks is the axis of a handle on one side of it, and the plane of a disc face
bounded by a Scharlemann cycle is a face running along the handle on the rays through the corners.
Zero surgery holds no such cycle, as it would give torsion in first homology.

## Main results

* `Canon.PropertyR.SurgerySphere.isEmpty_cycleDisc`
-/

noncomputable section

open Set Metric Topology Filter Function
open scoped Manifold ContDiff

namespace Canon.PropertyR.SurgerySphere

variable {K : Knot} {S : SurgerySphere K}

variable (S) in
/-- The gluing map on the complement of the knot is an open embedding onto that of the new core. -/
private lemma isOpenEmbedding_map :
    IsOpen (coreCircle S.tube)ᶜ ∧ IsOpenEmbedding ((coreCircle S.tube)ᶜ.domRestrict S.map) ∧
      S.map '' (coreCircle S.tube)ᶜ = (coreCircle S.newTube)ᶜ := by
  obtain ⟨U, hU, h⟩ : ∃ U, U = (coreCircle S.tube)ᶜ ∧ IsOpen U ∧
      IsOpenEmbedding (U.domRestrict S.map) :=
    ⟨(⋃ _ : Unit, coreCircle S.tube)ᶜ, by rw [iUnion_const], S.gluing.isOpenPush.isOpen,
      S.gluing.isOpenPush.isOpenEmbedding⟩
  subst hU
  exact ⟨h.1, h.2, by simpa only [iUnion_const] using S.gluing.image_compl⟩

/-- A point of the twisted chart without twist. -/
private lemma twistedChart_zero {X : Type*} [TopologicalSpace X] (σ : Circle × ℂ → X) (θ : ℝ)
    (g : ℂ) : twistedChart σ 0 (θ, g) = σ (Circle.exp θ, g) := by
  simp [twistedChart]

/-- **No cycle.** A surgery sphere meets no disc face bounded by a Scharlemann cycle. -/
theorem isEmpty_cycleDisc (S : SurgerySphere K) {c : TwoSphere × ℝ → SphereThree}
    (hc : IsOpenEmbedding c) : IsEmpty (S.CycleDisc c) := by
  refine ⟨fun D => ?_⟩
  have hf := S.seifert.1.isOpenEmbedding
  obtain ⟨hU, hψ, himg⟩ := isOpenEmbedding_map S
  have hσ := S.gluing.newTube_isOpenEmbedding ()
  obtain ⟨p, hp, hP⟩ := D.face.exists_plane hf hc
  have hsec : ∀ {w : ℂ}, w ∈ sectors {(D.lo, D.hi)} ↔ w ∈ sector D.lo D.hi := by simp [sectors]
  have hoff : ∀ x, p (x, 0) ∉ coreCircle S.tube := by
    rintro x ⟨z, hz⟩
    obtain ⟨⟨r, θ⟩, ⟨hr : 0 < r, -⟩, h⟩ := hsec.1 (hP.plane_tube x z 0 (by simp) hz.symm).2
    exact mul_ne_zero (mod_cast hr.ne') (Circle.coe_ne_zero _) h
  obtain ⟨F, hF, hFcore, hF0, hFq, hFcl⟩ :=
    exists_pushed_face hU hψ himg hp hoff hP.closure_plane
  have hinj : InjOn S.map (coreCircle S.tube)ᶜ := injOn_iff_injective.2 hψ.injective
  have hnew : ∀ u : Circle, ∀ g : ℂ, g ≠ 0 →
      S.newTube (u, g) = S.map (S.tube (Circle.exp g.arg, (‖g‖ : ℂ) * u)) ∧
        S.tube (Circle.exp g.arg, (‖g‖ : ℂ) * u) ∉ coreCircle S.tube := fun u g hg => by
    refine ⟨?_, fun ⟨z, hz⟩ => mul_ne_zero (mod_cast norm_ne_zero_iff.2 hg) (Circle.coe_ne_zero _)
      (congrArg Prod.snd (hf.injective hz)).symm⟩
    rw [S.map_tube _ _ (norm_pos_iff.2 hg), Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  -- a point of the face in the new solid torus, read in the tube
  have hread : ∀ q u g, F q = S.newTube (u, g) → g ≠ 0 ∧ ∃ q', (0 ≤ q.2 ↔ 0 ≤ q'.2) ∧
      (q.2 = 0 ↔ q'.2 = 0) ∧ p q' = S.tube (Circle.exp g.arg, (‖g‖ : ℂ) * u) := by
    intro q u g h
    have hg : g ≠ 0 := by
      rintro rfl
      exact disjoint_left.1 hFcore ⟨q, rfl⟩ ⟨u, h.symm⟩
    obtain ⟨q', hq', he, h₁, h₂⟩ := hFq q
    exact ⟨hg, q', h₁, h₂, hinj hq' (hnew u g hg).2 ((he.symm.trans h).trans (hnew u g hg).1)⟩
  have hread0 : ∀ x u g, ‖g‖ < 1 → F (x, 0) = S.newTube (u, g) →
      g ≠ 0 ∧ Circle.exp g.arg ∈ D.corners ∧ (‖g‖ : ℂ) * u ∈ sector D.lo D.hi ∧
        ∃ x', p (x', 0) = S.tube (Circle.exp g.arg, (‖g‖ : ℂ) * u) := by
    intro x u g hn h
    obtain ⟨hg, ⟨x', t⟩, -, h₂, hp'⟩ := hread _ u g h
    obtain rfl : t = 0 := h₂.1 rfl
    obtain ⟨h₁, h₂⟩ := hP.plane_tube x' _ _ (by simpa [Circle.norm_coe] using hn) hp'
    exact ⟨hg, h₁, hsec.1 h₂, x', hp'⟩
  have hwall : ∀ u w, S.newTube (u, w) ∈ S.collar '' (univ ×ˢ {0}) ↔ u ∈ S.marks := fun u w =>
    ⟨fun ⟨⟨y, t⟩, ⟨_, (ht : t = 0)⟩, e⟩ => (S.newTube_mem_iff u w).1 ⟨y, ht ▸ e⟩, fun h =>
      let ⟨y, hy⟩ := (S.newTube_mem_iff u w).2 h; ⟨(y, 0), ⟨mem_univ _, rfl⟩, hy⟩⟩
  have hedge : ∀ z ∈ D.corners, ∀ ε > 0, ∃ θ ∈ Ioo (D.hi - ε) D.hi,
      ∃ θ' ∈ Ioo D.lo (D.lo + ε), ∃ r ∈ Ioo (0 : ℝ) 1, ∃ r' ∈ Ioo (0 : ℝ) 1,
        JoinedIn (F '' (univ ×ˢ {0}) ∩ S.collar '' (univ ×ˢ {0}ᶜ))
          (twistedChart S.newTube 0 (θ, (r : ℂ) * (z : ℂ)))
          (twistedChart S.newTube 0 (θ', (r' : ℂ) * (D.next z : ℂ))) := by
    intro z hz ε hε
    obtain ⟨a, b, ha, hb, hab⟩ := D.edge z hz
    obtain ⟨θ, hθ, θ', hθ', r, hr, r', hr', γ, hγ⟩ := D.face.exists_edge_path hf hc
      (U := (coreCircle S.tube)ᶜ ∩ S.map ⁻¹' range S.collar)
      ((S.gluing.contMDiffOn.continuousOn.mono (by rw [iUnion_const])).isOpen_inter_preimage hU
        S.collar_isOpenEmbedding.isOpen_range)
      (fun t ht => ⟨(hab t ht).1, let ⟨y, hy⟩ := (hab t ht).2; ⟨(y, 0), hy⟩⟩)
      hz (Finset.mem_singleton_self _) rfl (D.next_mem z hz) (Finset.mem_singleton_self _) rfl
      D.lo_lt_hi D.lo_lt_hi ha hb hε
    refine ⟨θ, hθ, θ', hθ', r, hr, r', hr', ?_⟩
    rw [twistedChart_zero, twistedChart_zero, ← S.map_tube _ _ hr.1, ← S.map_tube _ _ hr'.1]
    have hcont : ContinuousOn S.map (range γ) :=
      (continuousOn_iff_continuous_domRestrict.2 hψ.continuous).mono
        (range_subset_iff.2 fun t => (hγ t).2.1.1)
    refine ⟨γ.map' hcont, fun t => ⟨?_, ?_⟩⟩
    · obtain ⟨⟨x, s⟩, ⟨-, rfl : s = 0⟩, e⟩ := hP.disc_subset (hγ t).1
      exact ⟨(x, 0), ⟨mem_univ _, rfl⟩, (hF0 x).trans (congrArg S.map e)⟩
    · obtain ⟨⟨hγU, ⟨y, s⟩, hys⟩, hA⟩ := (hγ t).2
      refine ⟨(y, s), ⟨mem_univ _, fun hs : s = 0 => hA ⟨hγU, y, ?_⟩⟩, hys⟩
      subst hs
      exact hys
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere (by simp)
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : LocallyPathConnectedSpace S.surgered.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have : PathConnectedSpace S.surgered.carrier := by
    have := S.connectedSpace
    exact pathConnectedSpace_iff_connectedSpace.2 this
  have : NeZero D.corners.card := ⟨by have := D.one_lt_card; omega⟩
  let H : HandleCycle S.newTube 0 D.lo D.hi D.corners
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    { isOpenEmbedding_tube := hσ
      lo_lt_hi := D.lo_lt_hi
      hi_lt := D.hi_lt
      one_lt_card := D.one_lt_card
      wall := S.collar
      isOpenEmbedding_wall := S.collar_isOpenEmbedding
      isClosed_wall := ((isCompact_univ.prod isCompact_singleton).image
        S.collar_isOpenEmbedding.continuous).isClosed
      lo_mem := fun w _ => (hwall _ w).2 D.lo_mem
      hi_mem := fun w _ => (hwall _ w).2 D.hi_mem
      gap := fun θ hθ w _ h => D.gap θ hθ ((hwall _ w).1 h)
      face := F
      isOpenEmbedding_face := hF
      disjoint_core := hFcore
      face_gap := fun x u g hn h => by
        obtain ⟨hg, -, ⟨⟨r, θ⟩, ⟨hr : 0 < r, hθ⟩, hrθ⟩, -⟩ := hread0 x u g hn h
        refine ⟨θ, hθ, Circle.coe_injective ?_⟩
        have hn' : r = ‖g‖ := by
          simpa [abs_of_pos hr, Circle.norm_coe] using congrArg (fun x : ℂ => ‖x‖) hrθ
        subst hn'
        exact mul_left_cancel₀ (mod_cast norm_ne_zero_iff.2 hg) hrθ
      face_ray := fun x θ g _ hn h => (hread0 x _ g hn (h.trans (twistedChart_zero _ _ _))).2.1
      ray_face := fun z hz θ hθ r hr => by
        obtain ⟨⟨x, t⟩, ⟨-, rfl : t = 0⟩, e⟩ := hP.tube_plane z hz _
          (hsec.2 ⟨(r, θ), ⟨hr.1, hθ⟩, rfl⟩)
          (by simpa [abs_of_pos hr.1, Circle.norm_coe] using hr.2)
        refine ⟨(x, 0), ⟨mem_univ _, rfl⟩, ?_⟩
        rw [twistedChart_zero, hF0, e, S.map_tube _ _ hr.1]
      face_side := fun x θ g _ hn h => by
        rw [twistedChart_zero] at h
        obtain ⟨hg, -, -, x', hx'⟩ := hread0 x _ g hn h
        have hlim : ContinuousAt (fun v : ℝ × ℂ => ((Circle.exp v.2.arg,
            (‖v.2‖ : ℂ) * Circle.exp v.1) : Circle × ℂ)) (θ, g) :=
          (continuousAt_expArg hg).prodMk (by fun_prop)
        filter_upwards [hlim.eventually (hP.plane_side x' _ _ (by simpa [Circle.norm_coe] using hn)
          hx')] with v hv q hq
        rw [twistedChart_zero] at hq
        obtain ⟨hg', q', h₁, -, hq'⟩ := hread q _ _ hq
        rw [h₁, (hv q' hq').1, arg_div_exp_arg hg' hg]
      closure_face := hFcl.trans (union_subset_union_right _ (by
        rintro _ ⟨y, ⟨⟨-, hy⟩, -⟩, rfl⟩
        obtain ⟨a, ha⟩ := hy
        exact ⟨(a, 0), ⟨mem_univ _, rfl⟩, ha⟩))
      next := D.next
      next_mem := D.next_mem
      next_ne := D.next_ne
      edge := hedge }
  obtain ⟨T⟩ := H.nonempty_scharlemannFace
  exact (IsZeroSurgery.isEmpty_scharlemannFace S.isZeroSurgery).false T

end Canon.PropertyR.SurgerySphere
