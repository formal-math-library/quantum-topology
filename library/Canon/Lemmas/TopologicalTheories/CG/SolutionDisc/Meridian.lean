/-
The complement of the knot carries the first homology of the complement of a slice disc.
-/
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.PlaneBranching
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.InteriorData
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.InteriorPush
import Canon.Lemmas.Knot.Solvable.CapTube
import Canon.Lemmas.Knot.Solvable.MeridianClass

/-!
# The meridian in the complement of a slice disc

Let the sphere bound a compact 4-manifold `Q` without first homology in which a knot bounds a
slice disc `D`.  The punctured tubes of `D` carry `H₁(int Q ∖ D)`, one of them lies in a boundary
chart of `D`, and there the complement of `D` deforms into the sphere.  So the meridian of the
knot generates `H₁(Q ∖ D)`.

Route: no Alexander duality and no linking numbers.

## Main results

* `FarTopology.CG.exists_boundaryBox`: the deformation in a boundary chart.
* `FarTopology.CG.surjective_map_meridian_compl`: the meridian generates.
-/

open CategoryTheory AlgebraicTopology Set Metric Topology Function TopManifold SingularHomology
    CassonGordon
open scoped Manifold unitInterval

noncomputable section

namespace FarTopology.CG

/-- Surjectivity on first homology with integral coefficients in either form. -/
theorem surjective_integralH1_map_iff {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : Surjective (integralH1.map f) ↔
      Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom f)).hom := by
  let α := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso
    (ULift.moduleEquiv.toModuleIso : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ)
  let eA := (α.app (TopCat.of A)).toLinearEquiv
  let eB := (α.app (TopCat.of B)).toLinearEquiv
  have h : ∀ x, eB (integralH1.map f x) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom f)).hom (eA x) := fun x =>
    congrArg (fun φ => ModuleCat.Hom.hom φ x) (α.hom.naturality (TopCat.ofHom f))
  constructor
  · intro hs y
    obtain ⟨x, hx⟩ := hs (eB.symm y)
    exact ⟨eA x, by rw [← h, hx, eB.apply_symm_apply]⟩
  · intro hs y
    obtain ⟨x, hx⟩ := hs (eB y)
    exact ⟨eA.symm x, eB.injective (by rw [h, eA.apply_symm_apply, hx])⟩

variable {Q : Type} [TopologicalSpace Q] {D : Set Q}

/-- **A box at a boundary point of the disc.**  Its part off the disc deforms, in the complement
of the disc, into the boundary, and it meets the disc off the boundary. -/
theorem exists_boundaryBox {y : Q} (hy : y ∈ D) (hb : HasBoundaryChartAt 4 2 D y) :
    ∃ V : Set Q, IsOpen V ∧ y ∈ V ∧ (∃ p ∈ V, p ∈ D ∧ p ∉ boundary 4 Q) ∧
      ∃ ρ : C(↥(V \ D), ↥Dᶜ), (∀ x, (ρ x : Q) ∈ boundary 4 Q) ∧
        (⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩ :
          C(↥(V \ D), ↥Dᶜ)).Homotopic ρ := by
  obtain ⟨-, Φ, hys, hy0, hΦ⟩ := hb
  have hmem : ∀ x ∈ Φ.source, (x ∈ D ↔ (Φ x).1 ∈ coordPlane 4 2) := fun x hx =>
    mem_iff_of_image_source_inter_eq Φ hΦ hx
  set c := (Φ y).1 with hc
  obtain ⟨O, hO, hOt⟩ := isOpen_induced_iff.1 Φ.open_target
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO c
    ((Set.ext_iff.1 hOt (Φ y)).2 (Φ.map_source hys))
  set B : Set (EuclideanHalfSpace 4) := Subtype.val ⁻¹' ball c r
  have hrt : B ⊆ Φ.target := fun w hw => (Set.ext_iff.1 hOt w).1 (hrO hw)
  let u : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  have hu0 : u 0 = 1 := by simp [u]
  have hu : ∀ i : Fin 4, i ≠ 0 → u i = 0 := fun i hi => by simp [u, hi]
  let V := Φ.source ∩ Φ ⁻¹' B
  have hVo : IsOpen V :=
    Φ.isOpen_inter_preimage (isOpen_ball.preimage continuous_subtype_val)
  -- a point of the disc off the boundary
  have hpz : (0 : ℝ) ≤ (c + (r / 2) • u) 0 := by simpa [hy0, c, hu0] using (half_pos hr).le
  let z : EuclideanHalfSpace 4 := ⟨c + (r / 2) • u, hpz⟩
  have hzb : z ∈ B := by
    show c + (r / 2) • u ∈ ball c r
    rw [mem_ball, dist_eq_norm]
    rw [add_sub_cancel_left, norm_smul, PiLp.norm_single]
    simp [abs_of_pos hr, half_lt_self hr]
  have hzs : Φ.symm z ∈ Φ.source := Φ.map_target (hrt hzb)
  have hΦz : Φ (Φ.symm z) = z := Φ.right_inv (hrt hzb)
  refine ⟨V, hVo, ⟨hys, (mem_ball_self hr : c ∈ ball c r)⟩, ⟨Φ.symm z, ⟨hzs, ?_⟩, ?_, ?_⟩, ?_⟩
  · show Φ (Φ.symm z) ∈ B
    rwa [hΦz]
  · rw [hmem _ hzs, hΦz]
    intro i hi
    have h0 : i ≠ 0 := fun h => by simp [h] at hi
    show (c + (r / 2) • u) i = 0
    simp [hu i h0, (hmem y hys).1 hy i hi, c]
  · rw [mem_boundary_iff_of_mem_source Φ hzs, hΦz]
    show (c + (r / 2) • u) 0 ≠ 0
    simp [c, hy0, hu0, hr.ne']
  -- the deformation
  let flat : EuclideanHalfSpace 4 → ℝ → EuclideanSpace ℝ (Fin 4) := fun w t => w.1 - (t * w.1 0) • u
  have hflat : ∀ (w : EuclideanHalfSpace 4) (t : I), 0 ≤ flat w t 0 := fun w t => by
    simp only [flat, PiLp.sub_apply, PiLp.smul_apply, hu0, smul_eq_mul, mul_one, sub_nonneg]
    exact mul_le_of_le_one_left w.2 t.2.2
  have hball : ∀ w ∈ B, ∀ t : I, (⟨_, hflat w t⟩ : EuclideanHalfSpace 4) ∈ B := by
    intro w hw t
    simp only [B, mem_preimage, mem_ball, dist_eq_norm] at hw ⊢
    refine lt_of_le_of_lt ?_ hw
    show ‖flat w t - c‖ ≤ ‖w.1 - c‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    by_cases hi : i = 0
    · subst hi
      simp only [flat, c, PiLp.sub_apply, PiLp.smul_apply, hu0, smul_eq_mul, mul_one, hy0,
        sub_zero, Real.norm_eq_abs, sq_abs]
      nlinarith [t.2.1, t.2.2, w.2, mul_nonneg t.2.1 (sq_nonneg (w.1 0))]
    · simp [flat, hu i hi]
  have hin : ∀ x : ↥(V \ D), ∀ t : I,
      Φ.symm ⟨_, hflat (Φ x) t⟩ ∉ D := fun x t hD => by
    have hb' := hball _ x.2.1.2 t
    rw [hmem _ (Φ.map_target (hrt hb')), Φ.right_inv (hrt hb')] at hD
    refine x.2.2 ((hmem _ x.2.1.1).2 fun i hi => ?_)
    have h0 : i ≠ 0 := fun h => by simp [h] at hi
    simpa [flat, hu i h0] using hD i hi
  let H : C(I × ↥(V \ D), ↥Dᶜ) :=
    ⟨fun p => ⟨_, hin p.2 p.1⟩, (Φ.continuousOn_symm.comp_continuous
      ((((continuous_subtype_val.comp (Φ.continuousOn.comp_continuous
          (continuous_subtype_val.comp continuous_snd) fun p => p.2.2.1.1))).sub
        (((continuous_subtype_val.comp continuous_fst).mul
          ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp
            (continuous_subtype_val.comp (Φ.continuousOn.comp_continuous
              (continuous_subtype_val.comp continuous_snd) fun p => p.2.2.1.1))))).smul
          continuous_const)).subtype_mk _)
      fun p => hrt (hball _ p.2.2.1.2 p.1)).subtype_mk _⟩
  refine ⟨⟨fun x => H (1, x), by fun_prop⟩, fun x => ?_,
    ⟨{ toContinuousMap := H, map_zero_left := fun x => ?_, map_one_left := fun x => rfl }⟩⟩
  · have hb' := hball _ x.2.1.2 1
    show Φ.symm _ ∈ boundary 4 Q
    rw [mem_boundary_iff_of_mem_source Φ (Φ.map_target (hrt hb')), Φ.right_inv (hrt hb')]
    show flat (Φ x) ((1 : I) : ℝ) 0 = 0
    simp [flat, hu0]
  · refine Subtype.ext ?_
    show Φ.symm _ = (x : Q)
    rw [show (⟨_, hflat (Φ x) 0⟩ : EuclideanHalfSpace 4) = Φ x from Subtype.ext (by simp [flat])]
    exact Φ.left_inv x.2.1.1

open Knot
open Knot.CappedTube (Sphere₃)

/-- The interior has no first homology if the manifold has none. -/
theorem subsingleton_homologyOne_interior [CompactSpace Q] {n : ℕ} [NeZero n] {Y : Type}
    [MetricSpace Y] (hQ : IsTopologicalManifold n Q) {e : C(Y, Q)} (he : IsEmbedding e)
    (heb : range e = boundary n Q) (h1 : Subsingleton (integralH1 Q)) :
    Subsingleton (integralH1 ↥(boundary n Q)ᶜ) := by
  obtain ⟨h, -⟩ := exists_homotopyEquiv_interior_compl hQ he heb isClosed_empty
  let u : C(↥(boundary n Q)ᶜ, ↥((Subtype.val ⁻¹' ∅ : Set ↥(boundary n Q)ᶜ)ᶜ)) :=
    ⟨fun x => ⟨x, id⟩, continuous_id.subtype_mk _⟩
  let v : C(↥((Subtype.val ⁻¹' ∅ : Set ↥(boundary n Q)ᶜ)ᶜ), ↥(boundary n Q)ᶜ) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let w : C(↥(∅ : Set Q)ᶜ, Q) := ⟨Subtype.val, continuous_subtype_val⟩
  let w' : C(Q, ↥(∅ : Set Q)ᶜ) := ⟨fun x => ⟨x, id⟩, continuous_id.subtype_mk _⟩
  have hkey : ∀ a, integralH1.map v (integralH1.map (h.invFun.comp (w'.comp (w.comp h.toFun)))
      (integralH1.map u a)) = a := fun a => by
    rw [← ContinuousMap.comp_assoc w', show w'.comp w = ContinuousMap.id _ from rfl,
      ContinuousMap.id_comp, integralH1.map_eq_of_homotopic h.left_inv, integralH1.map_id,
      LinearMap.id_apply, ← integralH1.map_comp_apply,
      show v.comp u = ContinuousMap.id _ from rfl, integralH1.map_id, LinearMap.id_apply]
  refine ⟨fun a b => ?_⟩
  rw [← hkey a, ← hkey b, integralH1.map_comp_apply, integralH1.map_comp_apply,
    integralH1.map_comp_apply, h1.elim (integralH1.map w (integralH1.map h.toFun _))
      (integralH1.map w (integralH1.map h.toFun (integralH1.map u b)))]
  simp only [integralH1.map_comp_apply]

/-- **The meridian generates.** -/
theorem surjective_map_meridian_compl [CompactSpace Q] (hQ : IsTopologicalManifold 4 Q)
    {e : C(Sphere₃, Q)} (he : IsEmbedding e) (heb : range e = boundary 4 Q)
    {L : Link (𝓡 3) Sphere₃ 1} (T : Tube L) (hD : IsSliceDisc D (e '' L.carrier))
    (h1 : Subsingleton (integralH1 Q)) {μ : C(Circle, T.exterior)}
    (hμ : ∀ u, (μ u : Sphere₃) = T 0 (0, (u : ℂ))) {m : C(Circle, ↥Dᶜ)}
    (hm : ∀ u, (m u : Q) = e (μ u)) : Surjective (integralH1.map m) := by
  have := hQ.t2Space
  have := subsingleton_homologyOne_interior hQ he heb h1
  have hK := hD.boundary_eq_inter_boundary
  have hpre : ∀ x, e x ∈ D ↔ x ∈ L.carrier := fun x =>
    ⟨fun h => by
      obtain ⟨a, ha, hae⟩ := hK.superset ⟨h, heb.subset (mem_range_self x)⟩
      exact he.injective hae ▸ ha,
    fun h => hD.subset ⟨x, h, rfl⟩⟩
  -- the box
  obtain ⟨y, hy⟩ := hD.nonempty_boundary
  obtain ⟨V, hVo, -, ⟨p, hpV, hpD, hpb⟩, ρ, hρb, hρ⟩ := exists_boundaryBox (hD.subset hy)
    ((hD.isProperSubmanifold.hasBoundaryChartAt_iff_mem_boundary (hD.subset hy)).2
      (hK.subset hy).2)
  have hopen : IsOpen (boundary 4 Q)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart hQ.exists_halfSpace_chart).isOpen_compl
  obtain ⟨f, hf, hfr, hflat⟩ := exists_interiorPlane hD
  obtain ⟨q₀, hq₀⟩ : (⟨p, hpb⟩ : ↥(boundary 4 Q)ᶜ) ∈ range f := hfr.superset hpD
  let f' : ℝ × ℝ → ↥(boundary 4 Q)ᶜ := f ∘ Homeomorph.addRight q₀
  have hf' : IsClosedEmbedding f' := hf.comp (Homeomorph.addRight q₀).isClosedEmbedding
  have hfr' : range f' = Subtype.val ⁻¹' D := by
    rw [range_comp, (Homeomorph.addRight q₀).surjective.range_eq, image_univ, hfr]
  have hflat' : ∀ q, HasFlatChartAt 4 2 (range f') (f' q) := fun q => by
    have := hflat hopen (Homeomorph.addRight q₀ q)
    rwa [hfr, ← hfr'] at this
  obtain ⟨t, r₀, hr₀, hsub₀, ht⟩ := exists_tube_square hf' hflat' (0 : ℝ × ℝ)
  have h00 : ((0 : ℝ × ℝ), (0 : EuclideanSpace ℝ (Fin 2))) ∈ t.source :=
    hsub₀ ⟨mem_ball_self hr₀, mem_ball_self hr₀⟩
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (t.open_source.mem_nhds h00) ((t.continuousAt h00).preimage_mem_nhds
      (show Subtype.val ⁻¹' V ∈ 𝓝 (t ((0 : ℝ × ℝ), (0 : EuclideanSpace ℝ (Fin 2)))) from
        (hVo.preimage continuous_subtype_val).mem_nhds (by
          rw [(ht _ h00).2 rfl]
          show (f ((Homeomorph.addRight q₀) 0) : Q) ∈ V
          simpa [hq₀] using hpV))))
  rw [← ball_prod_same] at hrW
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(boundary 4 Q)ᶜ)) :=
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso
      (ULift.moduleEquiv.toModuleIso : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ)).app
        (TopCat.of ↥(boundary 4 Q)ᶜ)).toLinearEquiv.symm.injective.subsingleton
  set B := t '' (ball (0 : ℝ × ℝ) r ×ˢ ball 0 r)
  let ι₁ : C(↥(B \ range f'), ↥(range f')ᶜ) :=
    ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hι₁ : Surjective (integralH1.map ι₁) :=
    (surjective_integralH1_map_iff ι₁).2
      (surjective_homology_puncturedTube hf' hflat' ht hr fun z hz => (hrW hz).1)
  -- into the complement of the disc
  obtain ⟨h, hh⟩ := exists_homotopyEquiv_interior_compl hQ he heb hD.isProperSubmanifold.2.1
  have hj : Surjective (integralH1.map (interiorComplIncl 4 D)) := by
    rw [← hh]
    exact integralH1.surjective_map_of_comp_homotopic_id h.right_inv
  have hmapsV : ∀ x : ↥(B \ range f'), (x.1.1 : Q) ∈ V \ D := fun x => by
    obtain ⟨z, hz, hzx⟩ := x.2.1
    refine ⟨hzx ▸ (hrW hz).2, fun hxD => x.2.2 (hfr'.superset hxD)⟩
  let toV : C(↥(B \ range f'), ↥(V \ D)) :=
    ⟨fun x => ⟨x.1.1, hmapsV x⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let inV : C(↥(V \ D), ↥Dᶜ) := ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  let sphereIn : C(↥L.complement, ↥Dᶜ) :=
    ⟨fun x => ⟨e x.1, fun hx => x.2 ((hpre _).1 hx)⟩,
      (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hback : ∀ x : ↥(V \ D), he.toHomeomorph.symm ⟨ρ x, heb.superset (hρb x)⟩ ∈ L.complement :=
    fun x hx => (ρ x).2 (by
      have h := congrArg Subtype.val
        (he.toHomeomorph.apply_symm_apply ⟨(ρ x : Q), heb.superset (hρb x)⟩)
      rw [← h]
      exact (hpre _).2 hx)
  let toK : C(↥(V \ D), ↥L.complement) :=
    ⟨fun x => ⟨_, hback x⟩, (he.toHomeomorph.symm.continuous.comp
      ((continuous_subtype_val.comp ρ.continuous).subtype_mk _)).subtype_mk _⟩
  have htoK : ρ = sphereIn.comp toK := ContinuousMap.ext fun x => Subtype.ext
    (congrArg Subtype.val
      (he.toHomeomorph.apply_symm_apply ⟨(ρ x : Q), heb.superset (hρb x)⟩)).symm
  -- the meridian
  have hμs := T.surjective_map_meridian_exterior μ hμ
  have := L.pathConnectedSpace_complement_knot
  have hμK : Surjective (integralH1.map (T.exteriorInclusion.comp μ)) := by
    rw [integralH1.map_comp, LinearMap.coe_comp]
    exact (integralH1.surjective_map_of_comp_homotopic_id T.exteriorHomotopyEquiv.right_inv).comp
        hμs
  intro w
  let E := Homeomorph.setCongr (congrArg compl hfr')
  obtain ⟨a, rfl⟩ := hj w
  let η : C(↥(range f')ᶜ, ↥((Subtype.val ⁻¹' D : Set ↥(boundary 4 Q)ᶜ)ᶜ)) := E
  have hη : Surjective (integralH1.map η) :=
    integralH1.surjective_map_of_comp_homotopic_id (f := η) (g := (E.symm : C(_, _))) (by
      rw [show η.comp (E.symm : C(_, _)) = ContinuousMap.id _ from
        ContinuousMap.ext E.apply_symm_apply])
  obtain ⟨a, rfl⟩ := hη a
  obtain ⟨a, rfl⟩ := hι₁ a
  obtain ⟨b, hb⟩ := hμK (integralH1.map toK (integralH1.map toV a))
  refine ⟨b, ?_⟩
  rw [show m = sphereIn.comp (T.exteriorInclusion.comp μ) from
      ContinuousMap.ext fun u => Subtype.ext (hm u),
    integralH1.map_comp_apply, hb, ← integralH1.map_comp_apply, ← htoK,
    ← integralH1.map_eq_of_homotopic hρ, ← integralH1.map_comp_apply, ← integralH1.map_comp_apply,
    ← integralH1.map_comp_apply]
  rfl

end FarTopology.CG
