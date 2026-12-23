import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.Basic
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Straighten
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Level discs moved to another level

A homeomorphism of the three-sphere that keeps a knot and takes a level to another one takes a
disc at the first level to one at the second, as soon as it takes the arc in the level to an arc
that is smooth up to its ends.

## Main results

* `Canon.ThinPosition.LevelDisc.exists_moved`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.ThinPosition.LevelDisc

/-- A homeomorphism keeping the knot moves a disc at one level to another level, if it takes the
arc in the level to one that is smooth near each of its points. -/
theorem exists_moved {K : Knot} {r r' : ℝ} (D : LevelDisc K r)
    (h : SphereThree ≃ₜ SphereThree) (hK : ∀ x, h x ∈ K.1.sphereImage ↔ x ∈ K.1.sphereImage)
    (hlevel : ∀ x, x.1 3 = r → (h x).1 3 = r') (hr' : r' ≠ 1)
    (hsmooth : ∀ x ∈ Icc (-1 : ℝ) 1, ∃ U ∈ 𝓝 x, ∃ F : ℝ → SphereThree,
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ F U ∧
      ∀ y ∈ U ∩ Icc (-1) 1, F y = h (toSphereThree (D.arc y))) :
    ∃ D' : LevelDisc K r', D'.thick = h ∘ D.thick ∧ D'.disc = h '' D.disc ∧
      D'.ends = h '' D.ends := by
  classical
  have hT : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ toSphereThree := fun x =>
    CircleSurgery.isLocalDiffeomorphAt_toSphereThree x
  set g : ℝ → SphereThree := fun x => h (toSphereThree (D.arc x))
  have hend : toSphereThree (D.arc (-1)) = D.thick (-1, 0) ∧
      toSphereThree (D.arc 1) = D.thick (1, 0) := ⟨D.arc_neg_one, D.arc_one⟩
  have hrange : ∀ x ∈ Icc (-1 : ℝ) 1, g x ∈ range toSphereThree := fun x hx => by
    rw [range_toSphereThree]
    obtain ⟨y, hy, e⟩ := D.image_arc.subset (mem_image_of_mem _ (mem_image_of_mem D.arc hx))
    have := hlevel _ ((congrArg (fun q : SphereThree => q.1 3) e.symm).trans
      (D.height_diameter y hy))
    intro (hn : g x = _)
    exact hr' (this.symm.trans ((SphereThree.eq_northPole_iff _).1 hn))
  let t : ℝ → Set (EuclideanSpace ℝ (Fin 3)) := fun x =>
    if x ∈ Icc (-1 : ℝ) 1 then {invFun toSphereThree (g x)} else univ
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, ℝ) (n := (⊤ : ℕ∞))
    (t := t) (fun x => by simp only [t]; split_ifs; exacts [convex_singleton _, convex_univ])
    fun x => by
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · obtain ⟨U, hU, F, hF, hFeq⟩ := hsmooth x hx
      have hxU := mem_of_mem_nhds hU
      have hV : U ∩ F ⁻¹' range toSphereThree ∈ 𝓝 x :=
        inter_mem hU (((hF x hxU).contMDiffAt hU).continuousAt.preimage_mem_nhds
          (hT.isOpen_range.mem_nhds (by rw [hFeq x ⟨hxU, hx⟩]; exact hrange x hx)))
      refine ⟨_, hV, invFun toSphereThree ∘ F,
        (PropertyR.contMDiffOn_invFun_range hT toSphereThree_injective).comp
          (hF.mono inter_subset_left) fun y hy => hy.2, fun y hy => ?_⟩
      simp only [t]
      split_ifs with hyI
      · exact mem_singleton_iff.2 (congrArg _ (hFeq y ⟨hy.1, hyI⟩))
      · trivial
    · exact ⟨_, isClosed_Icc.isOpen_compl.mem_nhds hx, fun _ => 0, contMDiffOn_const,
        fun y (hy : y ∉ Icc (-1 : ℝ) 1) => by simp only [t, if_neg hy, mem_univ]⟩
  have hfg : ∀ x ∈ Icc (-1 : ℝ) 1, toSphereThree (f x) = g x := fun x hx => by
    have := hf x
    simp only [t, if_pos hx, mem_singleton_iff] at this
    rw [this, invFun_eq (hrange x hx)]
  refine ⟨
    { thick := h ∘ D.thick
      arc := f
      isOpenEmbedding := h.isOpenEmbedding.comp D.isOpenEmbedding
      inter_knot := ?_
      height_diameter := fun x hx => hlevel _ (D.height_diameter x hx)
      contDiff_arc := f.contMDiff.contDiff
      injOn_arc := fun x hx y hy e => D.injOn_arc hx hy (toSphereThree_injective (h.injective
        ((hfg x hx).symm.trans ((congrArg toSphereThree e).trans (hfg y hy)))))
      image_arc := ?_
      arc_neg_one := (hfg _ ⟨le_rfl, by norm_num⟩).trans (congrArg h hend.1)
      arc_one := (hfg _ ⟨by norm_num, le_rfl⟩).trans (congrArg h hend.2) },
    rfl, image_comp h _ _, (image_pair h _ _).symm⟩
  · have hK' : h '' K.1.sphereImage = K.1.sphereImage := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (hK y).2 hy
      · exact fun hx => ⟨h.symm x, (hK _).1 (by rwa [h.apply_symm_apply]), h.apply_symm_apply x⟩
    rw [show (fun z => (h ∘ D.thick) (z, 0)) = h ∘ fun z => D.thick (z, 0) from rfl, image_comp,
      image_comp]
    conv_lhs => rw [← hK', ← image_inter h.injective, D.inter_knot]
  · calc toSphereThree '' (f '' Icc (-1) 1) = (fun x => toSphereThree (f x)) '' Icc (-1) 1 :=
          image_image _ _ _
      _ = g '' Icc (-1) 1 := image_congr hfg
      _ = h '' (toSphereThree '' (D.arc '' Icc (-1) 1)) := by rw [image_image, image_image]
      _ = _ := by rw [D.image_arc, image_image]; rfl

end Canon.ThinPosition.LevelDisc

end
