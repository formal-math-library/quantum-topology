/-
An isotopy of a face carrying one layout of arcs onto another, with the natural values on the sides.
-/
import Canon.Lemmas.NormalSurface.Skeleton.FaceFamily

/-!
# Isotopies of a face

Two sets that meet a face in layouts with equally many arcs at each corner are carried onto one
another there by an isotopy of the face which moves the sides by the natural isotopy of the edges.

## Main results

* `NormalSurface.exists_faceIsotopy`: the isotopy.
-/

open Set Metric Topology

namespace NormalSurface

variable {a : Fin 4}

/-- A bijection of a face with keeping values on the sides is a face map. -/
theorem isFaceMap_of_bijective {ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}
    (hc : ContinuousOn ψ (faceSet a)) (hb : BijOn ψ (faceSet a) (faceSet a))
    (hbd : SurjOn ψ (faceBoundary a) (faceBoundary a))
    (hz : ∀ x ∈ faceBoundary a, ∀ i, (ψ x : Fin 4 → ℝ) i = 0 ↔ (x : Fin 4 → ℝ) i = 0) :
    IsFaceMap a ψ := by
  refine ⟨hc, hb, fun x hx i => ?_⟩
  by_cases hxb : x ∈ faceBoundary a
  · exact hz x hxb i
  by_cases hia : i = a
  · subst hia
    exact iff_of_true (hb.mapsTo hx) hx
  refine ⟨fun h0 => absurd ?_ hxb, fun h0 => absurd ⟨hx, i, hia, h0⟩ hxb⟩
  obtain ⟨z, hz', hzx⟩ := hbd (show ψ x ∈ faceBoundary a from ⟨hb.mapsTo hx, i, hia, h0⟩)
  exact hb.injOn hz'.1 hx hzx ▸ hz'

variable {Z Z' : Set (stdSimplex ℝ (Fin 4))} {n : Fin 4 → ℕ}
  {L L' : Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))}

/-- The natural map of the sides carries the points of one layout onto those of the other. -/
theorem image_skeletonMap_layout (hL : IsArcLayout a n L) (hL' : IsArcLayout a n L')
    (hu : layoutUnion n L = Z ∩ faceSet a) (hu' : layoutUnion n L' = Z' ∩ faceSet a)
    (hZ : ∀ v, cornerPoint v ∉ Z) (hZ' : ∀ v, cornerPoint v ∉ Z') {b c : Fin 4} (hba : b ≠ a)
    (hca : c ≠ a) (hcb : c ≠ b) :
    skeletonMap Z Z' 1 '' (layoutUnion n L ∩ edgeOf b c) = layoutUnion n L' ∩ edgeOf b c := by
  have h1 := hL.encard_inter_edgeOf hba hca hcb
  have h2 := hL'.encard_inter_edgeOf hba hca hcb
  have hsub : ∀ W : Set (stdSimplex ℝ (Fin 4)), W ∩ faceSet a ∩ edgeOf b c = W ∩ edgeOf b c :=
    fun W => by rw [inter_assoc, inter_eq_self_of_subset_right (edgeOf_subset_faceSet hba hca)]
  rw [hu, hsub] at h1 ⊢
  rw [hu', hsub] at h2 ⊢
  exact image_skeletonMap_one Z Z' hcb.symm hZ hZ' (finite_of_encard_eq_coe h1)
    (h1.trans h2.symm)

/-- **The isotopy of a face.** -/
theorem exists_faceIsotopy (hL : IsArcLayout a n L) (hL' : IsArcLayout a n L')
    (hu : layoutUnion n L = Z ∩ faceSet a) (hu' : layoutUnion n L' = Z' ∩ faceSet a)
    (hZ : ∀ v, cornerPoint v ∉ Z) (hZ' : ∀ v, cornerPoint v ∉ Z') :
    ∃ Φ : unitInterval → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4),
      IsFaceFamily a (fun s : unitInterval => skeletonMap Z Z' (s : ℝ)) Φ ∧
        (∀ x ∈ faceSet a, Φ 0 x = x) ∧
        Φ 1 '' (Z ∩ faceSet a) = Z' ∩ faceSet a := by
  classical
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hzero : ∀ (s : unitInterval), ∀ x ∈ faceBoundary a, ∀ i,
      (skeletonMap Z Z' (s : ℝ) x : Fin 4 → ℝ) i = 0 ↔ (x : Fin 4 → ℝ) i = 0 := fun s x hx i => by
    obtain ⟨b, c, -, -, hbc, hxe⟩ := exists_edge_of_mem_faceBoundary hx
    exact skeletonMap_eq_zero_iff Z Z' hbc s.2 hxe i
  have hbd := fun s : unitInterval => bijOn_skeletonMap_faceBoundary Z Z' s.2 a
  have hcont := continuousOn_skeletonMap Z Z' a
  obtain ⟨ψ, hψ, hψe, hψL⟩ := hL.exists_isFaceMap hL' (e := skeletonMap Z Z' 1)
    (hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨hone, hx⟩)
    (bijOn_skeletonMap_faceBoundary Z Z' hone a) (fun x hx => hzero 1 x hx)
    fun b i hi => hL.image_eq_of_boundary hL'
      (fun b c hba hca hcb => image_skeletonMap_layout hL hL' hu hu' hZ hZ' hba hca hcb)
      (fun b c _ _ hcb x hx y hy => skeletonMap_lt Z Z' hcb.symm hone hx hy) hi
  obtain ⟨k, hk, -⟩ := hψ.exists_homeomorph
  obtain ⟨α, hα⟩ := isBallPair_face a
  let Θ : faceSet a ≃ₜ closedBall (0 : ℂ) 1 := (Homeomorph.Set.univ _).symm.trans α
  have hS : {x : faceSet a | ‖(Θ x : ℂ)‖ = 1} = Subtype.val ⁻¹' faceBoundary a :=
    Set.ext fun x => (hα ⟨x, trivial⟩).symm
  have : TietzeExtension (faceSet a) := TietzeExtension.of_homeo Θ
  have hcl : IsClosed {x : faceSet a | ‖(Θ x : ℂ)‖ = 1} :=
    isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp Θ.continuous)) continuous_const
  have : CompactSpace (faceSet a) := Θ.symm.compactSpace
  let T₀ : Set (unitInterval × faceSet a) := univ ×ˢ {x : faceSet a | ‖(Θ x : ℂ)‖ = 1}
  let B : C(T₀, faceSet a) :=
    ⟨fun p => ⟨skeletonMap Z Z' (p.1.1 : ℝ) p.1.2,
      ((hbd p.1.1).mapsTo (hS.subset p.2.2)).1⟩, (hcont.comp_continuous
        (f := fun p : T₀ => ((p.1.1 : ℝ), (p.1.2 : stdSimplex ℝ (Fin 4)))) (by fun_prop)
        fun p => ⟨p.1.1.2, hS.subset p.2.2⟩).subtype_mk _⟩
  obtain ⟨b, hb⟩ := ContinuousMap.exists_restrict_eq (isClosed_univ.prod hcl) B
  have hbval : ∀ (s : unitInterval) (x : faceSet a), ‖(Θ x : ℂ)‖ = 1 →
      (b (s, x) : stdSimplex ℝ (Fin 4)) = skeletonMap Z Z' (s : ℝ) x := fun s x hx =>
    congrArg Subtype.val (congrArg (fun g : C(_, faceSet a) =>
      g ⟨(s, x), mem_univ s, hx⟩) hb)
  obtain ⟨G, hG0, hG1, hGh, hGb⟩ := Homeomorph.exists_isotopy_of_boundary_family Θ k b
    (fun s => by
      refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
      · refine hS.superset ?_
        show (b (s, x) : stdSimplex ℝ (Fin 4)) ∈ faceBoundary a
        rw [hbval s x hx]
        exact (hbd s).mapsTo (hS.subset hx)
      · refine Subtype.ext ((hbd s).injOn (hS.subset hx) (hS.subset hy) ?_)
        rw [← hbval s x hx, ← hbval s y hy]
        exact congrArg Subtype.val hxy
      · obtain ⟨x, hx, hxy⟩ := (hbd s).surjOn (hS.subset hy)
        exact ⟨⟨x, hx.1⟩, hS.superset hx, Subtype.ext ((hbval s _ (hS.superset hx)).trans hxy)⟩)
    (fun x hx => Subtype.ext ((hbval 0 x hx).trans (by simp [skeletonMap_zero])))
    fun x hx => Subtype.ext ((hbval 1 x hx).trans ((hψe (hS.subset hx)).symm.trans (hk x).symm))
  let Φ : unitInterval → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) := fun s x =>
    if hx : x ∈ faceSet a then G (s, ⟨x, hx⟩) else x
  have hΦ : ∀ s (x : faceSet a), Φ s x = G (s, x) := fun s x => dif_pos x.2
  have hΦb : ∀ s, EqOn (Φ s) (skeletonMap Z Z' (s : ℝ)) (faceBoundary a) := fun s x hx => by
    rw [← hbval s ⟨x, hx.1⟩ (hS.superset hx), ← hGb s ⟨x, hx.1⟩ (hS.superset hx)]
    exact hΦ s ⟨x, hx.1⟩
  have hΦc : ContinuousOn (fun p : unitInterval × stdSimplex ℝ (Fin 4) => Φ p.1 p.2)
      (univ ×ˢ faceSet a) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (G.continuous.comp
      (continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk
        fun p => p.2.2)))).congr fun p => (hΦ p.1.1 ⟨p.1.2, p.2.2⟩).symm
  refine ⟨Φ, ⟨fun s => isFaceMap_of_bijective ?_ ⟨fun x hx => ?_, fun x hx y hy hxy => ?_,
    fun y hy => ?_⟩ (fun y hy => ?_) (fun x hx i => ?_), hΦc, hΦb⟩, fun x hx => ?_, ?_⟩
  · exact hΦc.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx =>
      ⟨mem_univ _, hx⟩
  · rw [hΦ s ⟨x, hx⟩]
    exact (G _).2
  · rw [hΦ s ⟨x, hx⟩, hΦ s ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val ((hGh s).injective (Subtype.ext hxy))
  · obtain ⟨x, hx⟩ := (hGh s).surjective ⟨y, hy⟩
    exact ⟨x, x.2, (hΦ s x).trans (congrArg Subtype.val hx)⟩
  · obtain ⟨x, hx, hxy⟩ := (hbd s).surjOn hy
    exact ⟨x, hx, (hΦb s hx).trans hxy⟩
  · rw [hΦb s hx]
    exact hzero s x hx i
  · rw [hΦ 0 ⟨x, hx⟩, hG0]
  · rw [← hu, ← hu', layoutUnion, layoutUnion]
    simp only [image_iUnion]
    refine iUnion_congr fun b => iUnion_congr fun i => iUnion_congr fun hi => ?_
    rw [← hψL b i hi]
    refine image_congr fun x hx => ?_
    rw [hΦ 1 ⟨x, (hL.isCornerArc b i hi).subset_faceSet hx⟩, hG1]
    exact hk _

end NormalSurface
