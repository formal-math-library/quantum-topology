/-
The data of the generators of the category of words.
-/
import Canon.Lemmas.OpenClosedTFT.Marked.GeneratorEuler
import Canon.Lemmas.OpenClosedTFT.Marked.GeneratorModels
import Canon.Lemmas.OpenClosedTFT.Marked.PlanarShape
import Canon.Lemmas.OpenClosedTFT.Marked.WordReverse
import Canon.Lemmas.OpenClosedBordism.PlanarBoundary
import Canon.Lemmas.OpenClosedTFT.Relations.Generators
import Mathlib.Data.Fintype.Perm

/-!
# The forward generators are planar

The disc, the pair of pants, the half disc, the merging strip and the zipper are connected and
their Euler characteristics force genus zero, no windows and a single boundary cycle through the
intervals; for the merging strip the order on this cycle is read off one free side of the hexagon.

## Main results

* `OpenClosedWord.isPlanar_discHom`, `OpenClosedWord.isPlanar_pantsHom`,
  `OpenClosedWord.isPlanar_halfDiscHom`, `OpenClosedWord.isPlanar_mergeHom`,
  `OpenClosedWord.isPlanar_zipperHom`.
-/

open CategoryTheory MonoidalCategory OpenClosedTFT OpenClosedTFT.SurfaceDatum Set
open OpenClosedBordism (Hom)

attribute [local instance] Circles.listFintype Intervals.listFintype Intervals.decEq

noncomputable section

namespace OpenClosedWord

variable {l m : OpenClosedWord}

/-- A morphism with a connected representative of the Euler characteristic of a planar surface is
planar, with a successor whose number of cycles is `c`. -/
theorem exists_isPlanar {f : l ⟶ m} (W : OpenClosedBordism l.toCurve m.toCurve)
    (hW : forget.map f = Hom.mk W) (hconn : ConnectedSpace W.carrier) {c : ℕ}
    (hc : c = 0 ∨ c = 1 ∧ Nonempty (HomIntervals l m))
    (hχ : AlgebraicTopology.eulerCharacteristic W.carrier =
      2 - ((Fintype.card (HomCircles l m) + c : ℕ) : ℤ)) :
    ∃ σ, IsPlanar f σ ∧ numCycles σ = c ∧
      (wordSurface W).HasDatum (connected (HomCircles l m) σ 0 0) := by
  have : ConnectedSpace (wordSurface W).carrier := hconn
  obtain ⟨σ, hσ, hcount⟩ := (wordSurface W).exists_hasDatum_connected hc
    (by rw [Nat.card_eq_fintype_card]; exact hχ)
  exact ⟨σ, ⟨W, hW, hσ⟩, (cycleCount_univ σ).symm.trans hcount, hσ⟩

/-- A generator with at most one interval is planar with trivial successor. -/
theorem isPlanar_one_of_subsingleton [Subsingleton (HomIntervals l m)] {f : l ⟶ m}
    (W : OpenClosedBordism l.toCurve m.toCurve) (hW : forget.map f = Hom.mk W)
    (hconn : ConnectedSpace W.carrier) {c : ℕ}
    (hc : c = 0 ∨ c = 1 ∧ Nonempty (HomIntervals l m))
    (hχ : AlgebraicTopology.eulerCharacteristic W.carrier =
      2 - ((Fintype.card (HomCircles l m) + c : ℕ) : ℤ)) :
    IsPlanar f 1 := by
  obtain ⟨σ, hσ, -⟩ := exists_isPlanar W hW hconn hc hχ
  rwa [show (1 : Equiv.Perm (HomIntervals l m)) = σ from Equiv.ext fun _ => Subsingleton.elim _ _]

/-- The disc is planar. -/
theorem isPlanar_discHom : IsPlanar discHom 1 := by
  have : Subsingleton (HomIntervals (𝟙_ OpenClosedWord) circle) := ⟨by decide⟩
  obtain ⟨hconn, hχ⟩ := OpenClosedBordism.connected_euler_disc
  refine isPlanar_one_of_subsingleton (OpenClosedBordism.disc.relabelOut circleDiffeo.symm
    preserves_circleDiffeo.diffeomorph_symm) ?_ hconn (Or.inl rfl) (hχ.trans (by decide))
  exact (fullyFaithfulForget.map_preimage _).trans (Hom.mk_comp_ofDiffeo _ _ _)

/-- The pair of pants is planar. -/
theorem isPlanar_pantsHom : IsPlanar pantsHom 1 := by
  have : Subsingleton (HomIntervals (circle ⊗ circle) circle) := ⟨by decide⟩
  obtain ⟨hconn, hχ⟩ := OpenClosedBordism.connected_euler_pants
  obtain ⟨φ, hφ, he⟩ := exists_tensorIso_trans_eq (v := circle) exists_circleIso_eq
  refine isPlanar_one_of_subsingleton ((OpenClosedBordism.pants.relabelOut circleDiffeo.symm
    preserves_circleDiffeo.diffeomorph_symm).relabelIn φ hφ) ?_ hconn (Or.inl rfl)
    (hχ.trans (by decide))
  refine (fullyFaithfulForget.map_preimage _).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) (congrArg Iso.hom he)).trans ?_
  exact (congrArg (Hom.comp (Hom.ofDiffeo φ hφ)) (Hom.mk_comp_ofDiffeo _ _ _)).trans
    (Hom.ofDiffeo_comp_mk _ _ _)

/-- The half disc is planar. -/
theorem isPlanar_halfDiscHom : IsPlanar halfDiscHom 1 := by
  have : Subsingleton (HomIntervals (𝟙_ OpenClosedWord) interval) := ⟨by decide⟩
  obtain ⟨hconn, hχ⟩ := OpenClosedBordism.connected_euler_halfDisc
  refine isPlanar_one_of_subsingleton (OpenClosedBordism.halfDisc.relabelOut intervalDiffeo.symm
    preserves_intervalDiffeo.diffeomorph_symm) ?_ hconn
    (Or.inr ⟨rfl, ⟨Sum.inr firstInterval⟩⟩) (hχ.trans (by decide))
  exact (fullyFaithfulForget.map_preimage _).trans (Hom.mk_comp_ofDiffeo _ _ _)

/-- The zipper is planar. -/
theorem isPlanar_zipperHom : IsPlanar zipperHom 1 := by
  have : Subsingleton (HomIntervals circle interval) := ⟨by decide⟩
  obtain ⟨hconn, hχ⟩ := OpenClosedBordism.connected_euler_zipper
  refine isPlanar_one_of_subsingleton ((OpenClosedBordism.zipper.relabelOut intervalDiffeo.symm
    preserves_intervalDiffeo.diffeomorph_symm).relabelIn circleDiffeo preserves_circleDiffeo)
    ?_ hconn (Or.inr ⟨rfl, ⟨Sum.inr firstInterval⟩⟩) (hχ.trans (by decide))
  exact (fullyFaithfulForget.map_preimage _).trans
    ((congrArg (Hom.comp (Hom.ofDiffeo circleDiffeo preserves_circleDiffeo))
      (Hom.mk_comp_ofDiffeo _ _ _)).trans (Hom.ofDiffeo_comp_mk _ _ _))

/-- A point from which a direction leads out of a set is not inner. -/
theorem notMem_interior_of_forall {K : Set ℂ} {z v : ℂ}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, z + t • v ∉ K) : z ∉ interior K := by
  intro hz
  have hcont : Continuous fun t : ℝ => z + t • v := by fun_prop
  have h1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), z + t • v ∈ K :=
    (hcont.tendsto 0).eventually (by simpa using mem_interior_iff_mem_nhds.1 hz)
      |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, ht'⟩ := (h1.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  exact h t ht' ht

/-- A straight side of a planar model without marks makes an interval follow another. -/
theorem succ_eq_of_segment [IsEmpty (HomCircles l m)]
    {W : OpenClosedBordism l.toCurve m.toCurve}
    {d : SurfaceDatum.{0, 0, 0} (HomCircles l m) (HomIntervals l m)}
    (hd : (wordSurface W).HasDatum d) {ι : W.carrier → ℂ} (hι : Topology.IsEmbedding ι)
    (hb : ∀ w, ι w ∉ interior (range ι) → w ∈ Manifold.quarterPlane.boundary W.carrier)
    {a b : HomIntervals l m} {v : ℂ}
    (hseg : segment ℝ (ι ((wordSurface W).intervalEnd a 1))
      (ι ((wordSurface W).intervalEnd b 0)) ⊆ range ι)
    (hv : ∀ z ∈ segment ℝ (ι ((wordSurface W).intervalEnd a 1))
      (ι ((wordSurface W).intervalEnd b 0)), ∀ t ∈ Ioo (0 : ℝ) 1, z + t • v ∉ range ι)
    (hmark : ∀ c, ∀ s : Icc (0 : ℝ) 1, (s : ℝ) ∈ Ioo (0 : ℝ) 1 →
      ι ((wordSurface W).intervalEnd c s) ∉ segment ℝ (ι ((wordSurface W).intervalEnd a 1))
        (ι ((wordSurface W).intervalEnd b 0))) :
    d.succ a = b := by
  refine hd.succ_eq_of_isPreconnected (S := ι ⁻¹' segment ℝ (ι ((wordSurface W).intervalEnd a 1))
    (ι ((wordSurface W).intervalEnd b 0))) ?_ ?_ (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  · exact hι.isInducing.isPreconnected_image.1
      ((image_preimage_eq_of_subset hseg).symm ▸ (convex_segment _ _).isPreconnected)
  · intro w hw
    refine ⟨hb w (notMem_interior_of_forall (hv (ι w) hw)), ?_⟩
    rintro (h | h)
    · obtain ⟨c, -⟩ := mem_iUnion.1 h
      exact isEmptyElim c
    · obtain ⟨c, s, hs, rfl⟩ := mem_iUnion.1 h
      exact hmark c s hs hw

/-- The first incoming interval of the merging strip. -/
def mergeFst : HomIntervals (interval ⊗ interval) interval := Sum.inl firstInterval

/-- The second incoming interval of the merging strip. -/
def mergeSnd : HomIntervals (interval ⊗ interval) interval := Sum.inl secondInterval

/-- **The merging strip** is planar, the free arcs leading from the first incoming interval to
the second, on to the outgoing one and back. -/
theorem isPlanar_mergeHom : IsPlanar mergeHom mulSucc := by
  obtain ⟨hconn, hχ⟩ := OpenClosedBordism.connected_euler_merge
  obtain ⟨ι, hι, hr, hl, hrt, hout⟩ :
      ∃ ι, OpenClosedBordism.IsStandardMerge OpenClosedBordism.merge ι :=
    Classical.choose_spec OpenClosedBordism.exists_isStandardMerge
  obtain ⟨φ, hφ, he, hfst, hsnd⟩ := exists_intervalsDiffeo
  let W := (OpenClosedBordism.merge.relabelOut intervalDiffeo.symm
    preserves_intervalDiffeo.diffeomorph_symm).relabelIn φ hφ
  have hW : forget.map mergeHom = Hom.mk W := by
    refine (fullyFaithfulForget.map_preimage _).trans ?_
    rw [← Category.assoc, he]
    exact (congrArg (Hom.comp (Hom.ofDiffeo φ hφ)) (Hom.mk_comp_ofDiffeo _ _ _)).trans
      (Hom.ofDiffeo_comp_mk _ _ _)
  obtain ⟨σ, hσ, hone, hd⟩ := exists_isPlanar W hW hconn
    (Or.inr ⟨rfl, ⟨Sum.inr firstInterval⟩⟩) (hχ.trans (by decide))
  have : IsEmpty (HomCircles (interval ⊗ interval) interval) :=
    Fintype.card_eq_zero_iff.1 (by decide)
  have e₁ : ∀ s, ι ((wordSurface W).intervalEnd (Sum.inl firstInterval) s) =
      (s : ℝ) + (1 + (s : ℝ)) * Complex.I := fun s =>
    (congrArg ι (MarkedSurface.intervalEnd_ofBordism_inl W _ _ _ _)).trans
      ((congrArg (fun x => ι (OpenClosedBordism.merge.inEnd x)) (hfst s)).trans (hl s))
  have e₂ : ∀ s, ι ((wordSurface W).intervalEnd (Sum.inl secondInterval) s) =
      2 + (s : ℝ) + (2 - (s : ℝ)) * Complex.I := fun s =>
    (congrArg ι (MarkedSurface.intervalEnd_ofBordism_inl W _ _ _ _)).trans
      ((congrArg (fun x => ι (OpenClosedBordism.merge.inEnd x)) (hsnd s)).trans (hrt s))
  have e₃ : ∀ s, ι ((wordSurface W).intervalEnd (Sum.inr firstInterval) s) =
      1 + ((1 - (s : ℝ) : ℝ) : ℂ) := fun s =>
    (congrArg ι (MarkedSurface.intervalEnd_ofBordism_inr W _ _ _ _)).trans
      (hout (BordismB.intervalFlip s))
  have hab : σ (Sum.inl firstInterval) = Sum.inl secondInterval := by
    have hp : ι ((wordSurface W).intervalEnd (Sum.inl firstInterval) 1) = 1 + 2 * Complex.I := by
      rw [e₁]
      norm_num
    have hq : ι ((wordSurface W).intervalEnd (Sum.inl secondInterval) 0) = 2 + 2 * Complex.I := by
      rw [e₂]
      norm_num
    have hpq := (congrArg₂ (segment ℝ) hp hq).subset
    have hz : ∀ z ∈ segment ℝ (1 + 2 * Complex.I) (2 + 2 * Complex.I : ℂ),
        z.im = 2 ∧ 1 ≤ z.re ∧ z.re ≤ 2 := by
      rw [segment_eq_image]
      rintro _ ⟨θ, ⟨h0, h1⟩, rfl⟩
      simp
      refine ⟨by ring, ?_, ?_⟩ <;> linarith
    refine succ_eq_of_segment (W := W) (v := Complex.I) hd hι.isEmbedding
      (fun w => (OpenClosedBordism.mem_boundary_iff_notMem_interior_range hι.isSmoothDomain hι.2
        w).2)
      ?_ ?_ ?_
    · intro z hz'
      replace hz' := hpq hz'
      obtain ⟨h1, h2, h3⟩ := hz z hz'
      refine hr.ge ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · intro z hz' t ht hmem
      replace hz' := hpq hz'
      have h := (hr.le hmem).2.1
      simp [(hz z hz').1] at h
      linarith [ht.1]
    · intro c s hs hmem
      replace hmem := hpq hmem
      have h := (hz _ hmem).1
      rcases c with (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) | (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
      · replace h := (congrArg Complex.im (e₁ s)).symm.trans h
        simp at h
        linarith [hs.2]
      · replace h := (congrArg Complex.im (e₂ s)).symm.trans h
        simp at h
        simp [h] at hs
      · replace h := (congrArg Complex.im (e₃ s)).symm.trans h
        simp at h
  have key : ∀ τ : Equiv.Perm (HomIntervals (interval ⊗ interval) interval),
      numCycles τ = 1 → τ mergeFst = mergeSnd → τ = mulSucc := by
    decide
  exact key σ hone hab ▸ hσ

end OpenClosedWord
