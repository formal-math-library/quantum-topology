/-
Surgery on the 3-sphere along the solid tori of a tube, with the rest of the link in it.
-/
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Links2.DehnFilling.GluedSpace
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.WRT.SphereTrace.Exterior
import Canon.Topology.Knot.RibbonTangle.Surgery

/-!
# Surgery along a tube

Surgery on the 3-sphere along some solid tori of a link gives a closed oriented smooth 3-manifold.
The other components of the link go to a link in it, with the solid tori around them.  As a space
the manifold is glued from the exterior of the surgered solid tori and as many new ones, attached
along the parallels.

## Main results

* `WRT.exists_isSurgeryAlong`: the manifold exists, whichever way the solid tori are parametrised.
* `WRT.IsSurgeryAlong.exists_tube`: the link and the solid tori that are carried over.
* `WRT.IsSurgeryAlong.exists_homeomorph_dehnFilling`: the glued space.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Manifold3

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Knot.Link (𝓡 3) M n} {T T' : Knot.Tube L}

/-- Two tubes with the same solid tori and the same parallels have the same surgeries. -/
theorem IsDehnSurgeryVia.of_eq {p q : Fin n → ℤ} (hE : T.exterior = T'.exterior)
    (hB : ∀ i, T.boundaryTorus i = T'.boundaryTorus i)
    (hc : ∀ i u, tubeCurve T i (p i) (q i) u = tubeCurve T' i (p i) (q i) u) {W : Type*}
    [TopologicalSpace W] {j : T.exterior → W} {g : Fin n → closedBall (0 : ℂ) 1 × Circle → W}
    (h : IsDehnSurgeryVia T p q j g) :
    IsDehnSurgeryVia T' p q (fun x => j ⟨x, hE.superset x.2⟩) g := by
  obtain ⟨c, hc', hG⟩ := h
  refine ⟨fun i u => ⟨c i u, hE.subset (c i u).2⟩, fun i u => (hc' i u).trans (hc i u), ?_⟩
  have hG' := hG.of_homeomorph (Homeomorph.setCongr hE)
  rwa [show (fun i => Homeomorph.setCongr hE '' (Subtype.val ⁻¹' T.boundaryTorus i)) =
    fun i => Subtype.val ⁻¹' T'.boundaryTorus i from funext fun i => Set.ext fun y => by
      rw [mem_preimage, ← hB]
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hy => ⟨⟨y, hE.superset y.2⟩, hy, rfl⟩⟩] at hG'

end Manifold3

namespace WRT

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **Surgery along the solid tori of a tube** gives a closed oriented 3-manifold. -/
theorem exists_isSurgeryAlong (T : Knot.Tube L) : ∃ (M : BordismB.ClosedOrientedManifold 3)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M.carrier),
    IsSurgeryAlong T M.orientation g := by
  obtain ⟨c, hc⟩ := T.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  obtain ⟨M, hM⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩ (T.conjOn c) hc
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨h, g, hg, hs, ho⟩ := Kirby.Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery hM
  have hO : (T.conjOn c).openTube = T.openTube := iUnion_congr fun i =>
    T.conjOn_image c i fun w w' hw h => by rwa [mem_ball_zero_iff, ← hw, ← mem_ball_zero_iff]
  have hB i : (T.conjOn c).boundaryTorus i = T.boundaryTorus i := T.conjOn_image c i
    fun w w' hw h => by rwa [mem_sphere_zero_iff_norm, ← hw, ← mem_sphere_zero_iff_norm]
  obtain ⟨e, he⟩ := Kirby.Trace.exists_homeomorph_boundary_tube T
    ((Kirby.Trace.isDehnSurgeryVia_boundary_tube (T.conjOn c)).of_eq (congrArg compl hO) hB
      fun i u => by simpa [Manifold3.tubeCurve] using T.conjOn_apply_one c i _)
  refine ⟨M, g, h.trans e, fun x hx => ?_, ?_, ?_⟩
  · refine (congrArg Subtype.val (congrArg e (Subtype.ext (hg x ?_)))).trans (he ⟨x, hx⟩)
    rwa [hO]
  · rwa [← T.closedTube_conjOn c]
  · rwa [← T.closedTube_conjOn c]

/-- **The manifold is glued from the exterior of the solid tori and new ones**, attached along the
parallels. -/
theorem IsSurgeryAlong.exists_homeomorph_dehnFilling {T : Knot.Tube L} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (h : IsSurgeryAlong T o g) {ι : Type*} [TopologicalSpace ι]
    {N : C(ι × Circle × closedBall (0 : ℂ) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hN : Function.Injective N) (i : ι ≃ Fin n)
    (hT : ∀ a (z : Circle) w, N (a, z, w) = T (i a) (Complex.arg z, w)) :
    ∃ F : M ≃ₜ DehnFilling (LinkTubularNeighborhood.surgeryGluing N hN fun _ => 1),
      ∀ x : LinkTubularNeighborhood.exterior N, F (g x) = DehnFilling.ofSpace _ x := by
  have : Finite ι := .of_equiv _ i.symm
  have hr {p : ℂ → Prop} (hp : ∀ w, p w → ‖w‖ ≤ 1) (k x) :
      (∃ z, ∃ w : closedBall (0 : ℂ) 1, p w ∧ N (i.symm k, z, w) = x) ↔
        ∃ s w, p w ∧ T k (s, w) = x := by
    simp only [hT, i.apply_symm_apply]
    constructor
    · rintro ⟨z, w, h⟩
      exact ⟨_, _, h⟩
    · rintro ⟨s, w, hw, rfl⟩
      exact ⟨Circle.exp s, ⟨w, mem_closedBall_zero_iff.2 (hp w hw)⟩, hw, T.apply_arg_exp k s w⟩
  have hE : LinkTubularNeighborhood.exterior N = T.exterior := congrArg compl <| by
    ext x
    have h := (i.symm.surjective.exists (p := fun a => ∃ z, ∃ w : closedBall (0 : ℂ) 1,
      ‖(w : ℂ)‖ < 1 ∧ N (a, z, w) = x)).trans (exists_congr fun k =>
        hr (p := fun w => ‖w‖ < 1) (fun _ h => h.le) k x)
    simpa [Knot.Tube.openTube] using h
  have hb : Function.Injective fun p : Σ _ : ι, Circle × Circle =>
      LinkTubularNeighborhood.surgeryGluing N hN (fun _ => 1) p.1 p.2 := by
    rintro ⟨a, z, u⟩ ⟨b, v, t⟩ h
    have h' := hN (congrArg Subtype.val h)
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h'
    obtain ⟨rfl, rfl, h'⟩ := h'
    simpa [Circle.ext_iff] using h'
  have hG := ((Published2.DehnFilling.isDehnFillingGluing_ofSpace hb).of_homeomorph
    (Homeomorph.setCongr hE)).reindex i.symm
  have hB : (fun k => Homeomorph.setCongr hE ''
      range (LinkTubularNeighborhood.surgeryGluing N hN (fun _ => 1) (i.symm k))) =
        fun k => Subtype.val ⁻¹' T.boundaryTorus k := by
    funext k
    ext x
    refine Iff.trans ?_ ((hr (p := fun w => ‖w‖ = 1) (fun _ h => h.le) k x).trans
      (by simp [Knot.Tube.boundaryTorus]))
    constructor
    · rintro ⟨_, ⟨⟨z, u⟩, rfl⟩, rfl⟩
      exact ⟨u, _, Circle.norm_coe _, rfl⟩
    · rintro ⟨z, w, hw, h⟩
      exact ⟨_, ⟨(⟨w, mem_sphere_zero_iff_norm.2 hw⟩, z), rfl⟩, Subtype.ext
        ((congrArg (fun w => N (i.symm k, z, w)) (Subtype.ext (mul_one _))).trans h)⟩
  rw [hB] at hG
  obtain ⟨e, he, -⟩ := h
  obtain ⟨e', he'⟩ := Kirby.Trace.exists_homeomorph_boundary_tube T ⟨_, fun k u => by
    refine (hT _ _ _).trans ?_
    simp [Manifold3.tubeCurve], hG⟩
  refine ⟨e.trans e'.symm, fun x => e'.symm_apply_eq.2 (Subtype.ext ?_)⟩
  exact (he x (hE.subset x.2)).trans (he' ⟨x, hE.subset x.2⟩).symm

section Carry

variable {k : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + k)}
  {T : Knot.Tube L} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- **The rest of the link after surgery on some components**: it goes to a link in the new
manifold, and the solid tori around it to solid tori. -/
theorem IsSurgeryAlong.exists_tube (h : IsSurgeryAlong (T.sublink (Fin.castAddEmb k)) o g) :
    ∃ (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K), ∀ j p, TK j p = g (T (Fin.natAdd n j) p) := by
  obtain ⟨e, he, hs, ho⟩ := h
  have hmem (j : Fin k) p := SphereTrace.apply_natAdd_notMem_closedTube (n := n) (T := T) j p
  have hopen (j : Fin k) p := fun h => hmem j p (iUnion_mono (fun i =>
    image_mono (prod_mono le_rfl ball_subset_closedBall)) h)
  have hat j p : ContMDiffAt (𝓡 3) (𝓡 3) ∞ g (T (Fin.natAdd n j) p) :=
    hs.contMDiffAt ((Knot.Tube.isClosed_closedTube _).isOpen_compl.mem_nhds (hmem j p))
  have hτ j : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (g ∘ T (Fin.natAdd n j)) := fun p =>
    (hat j p).comp p (T.contMDiff _ p)
  have hd j p : Function.Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (g ∘ T (Fin.natAdd n j)) p) := by
    rw [mfderiv_comp p ((hat j p).mdifferentiableAt (by simp))
      ((T.contMDiff _).mdifferentiable (by simp) p)]
    exact (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (ho _ (hmem j p))).injective.comp
      (T.mfderiv_injective _ p)
  have hi (i j : Fin k) (s t : ℝ) (w w' : ℂ)
      (h : g (T (Fin.natAdd n i) (s, w)) = g (T (Fin.natAdd n j) (t, w'))) :
      i = j ∧ w = w' ∧ ∃ l : ℤ, s - t = l * (2 * Real.pi) := by
    have h' := he _ (hopen i (s, w))
    rw [h, he _ (hopen j (t, w'))] at h'
    have h'' := congrArg Subtype.val (Kirby.Trace.ball_injective _ h')
    obtain ⟨h1, h2⟩ := T.injective (Subtype.ext h''.symm)
    exact ⟨by simpa using h1, h2⟩
  exact ⟨{  toFun j s := g (T (Fin.natAdd n j) (s, 0))
            contMDiff' j := Knot.Tube.contMDiff_comp_curve (hτ j) contDiff_id contDiff_const
            periodic' j s := congrArg g (T.periodic _ s 0)
            mfderiv_ne_zero' j s := Knot.Tube.mfderiv_comp_ne_zero (hτ j) (hasDerivAt_id s)
              (hasDerivAt_const s (0 : ℂ)) (Or.inl one_ne_zero) (hd j _)
            injective' i j s t h := ⟨(hi i j s t 0 0 h).1, (hi i j s t 0 0 h).2.2⟩ },
    { toFun j := g ∘ T (Fin.natAdd n j)
      contMDiff' := hτ
      periodic' j s w := congrArg g (T.periodic _ s w)
      mfderiv_injective' := hd
      injective' := hi
      core' _ _ := rfl }, fun _ _ => rfl⟩

end Carry

end WRT
