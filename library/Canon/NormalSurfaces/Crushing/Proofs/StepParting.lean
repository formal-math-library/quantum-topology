/-
The parts of the filling of a crushing step.
-/
import Canon.Lemmas.Jordan.Arc
import Canon.NormalSurfaces.Crushing.Proofs.StepParts

/-!
# Partitions of a core

A finite partition of a part of a space into closed pieces, carried onto the core of a filling by a
map continuous and injective there, splits the filling.  The strips of the part over one piece are
the strips which meet it, and so the union of the strips and the horizontal part there are the
images of the corresponding points of the piece.

## Main results

* `NormalSurfaces.Filling.coreSplit_image`.
* `NormalSurfaces.Filling.CoreSplit.exists_map_part`.
-/

open Set Function Topology

namespace NormalSurfaces

namespace Filling

variable {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X] [T2Space X] {ι κ : Type*}
  (F : Filling X ι κ) {μ : Type*} {A : μ → Set Z} {C : Set Z} {j : Z → X}

/-- **A partition carried onto the core splits a filling.** -/
theorem coreSplit_image [Finite μ] (hA : ∀ m, IsCompact (A m))
    (hd : Pairwise fun m n => Disjoint (A m) (A n)) (hU : ⋃ m, A m = C) (hj : ContinuousOn j C)
    (hji : InjOn j C) (hcore : F.core = j '' C) : F.CoreSplit fun m => j '' A m := by
  have hsub : ∀ m, A m ⊆ C := fun m => hU ▸ subset_iUnion A m
  have hclosed : ∀ m, IsClosed (j '' A m) := fun m =>
    ((hA m).image_of_continuousOn (hj.mono (hsub m))).isClosed
  have hdisj : Pairwise fun m n => Disjoint (j '' A m) (j '' A n) := fun m n hmn =>
    (hd hmn).image hji (hsub m) (hsub n)
  have hunion : ⋃ m, j '' A m = F.core := by rw [hcore, ← hU, image_iUnion]
  exact ⟨hclosed, hdisj, hunion, fun i =>
    exists_subset_of_isClosed (F.isConnected_strip i) hclosed hdisj
      (hunion.symm ▸ F.strip_subset_core i)⟩

variable {F}

/-- The strips of a piece are the strips that meet it. -/
theorem CoreSplit.iUnion_strip_piece [Finite ι] [Finite μ] [Finite κ] {K : μ → Set X}
    (hK : F.CoreSplit K) (m : μ) :
    ⋃ i, (hK.piece m).strip i = (↑) ⁻¹' ((⋃ i, F.strip i) ∩ K m) := by
  ext z
  simp only [mem_iUnion, mem_preimage, mem_inter_iff]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨⟨i, hi⟩, i.2 hi⟩
  · rintro ⟨⟨i, hi⟩, hz⟩
    exact ⟨⟨i, hK.strip_subset_of_mem m hz (F.strip_subset_handle i hi)⟩, hi⟩

/-- **The filling over one piece, read in another space.**  A map continuous on a piece and
one-to-one onto `Y₀` gives such a map of the core of that part of the filling, under which the
strips and the horizontal part correspond to the images of their points in the piece. -/
theorem CoreSplit.exists_map_part [Nonempty Z] [Finite ι] [Finite μ] [Finite κ] {K : μ → Set X}
    (hK : F.CoreSplit K) (hj : ContinuousOn j C) (hji : InjOn j C) (hC : IsCompact C) {m : μ}
    {Am : Set Z} (hAm : Am ⊆ C) (hKm : K m = j '' Am) {B S : Set Z}
    (hhor : F.horizontal = j '' (C ∩ B)) (hstrips : (⋃ i, F.strip i) ∩ K m = j '' S) (hS : S ⊆ Am)
    {Y : Type*} [TopologicalSpace Y] {Y₀ : Set Y} {f : Z → Y} (hf : ContinuousOn f Am)
    (hfb : BijOn f Am Y₀) :
    ∃ h : hK.partSet m → Y, ContinuousOn h (hK.piece m).core ∧
      BijOn h (hK.piece m).core Y₀ ∧
      h '' (⋃ i, (hK.piece m).strip i) = f '' S ∧
      h '' (hK.piece m).horizontal = f '' (Am ∩ B) := by
  set r := invFunOn j C
  have hr : ∀ a ∈ Am, r (j a) = a := fun a ha => hji.leftInvOn_invFunOn (hAm ha)
  have hval : ∀ T ⊆ Am, ((↑) '' ((↑) ⁻¹' (j '' T) : Set (hK.partSet m))) = j '' T := fun T hT =>
    image_preimage_eq_of_subset (Subtype.range_coe.symm ▸
      ((image_mono hT).trans_eq hKm.symm).trans (hK.subset_partSet m))
  let h : hK.partSet m → Y := fun z => f (r z)
  have himg : ∀ T ⊆ Am, h '' ((↑) ⁻¹' (j '' T)) = f '' T := fun T hT => by
    show (fun z : hK.partSet m => f (r z)) '' _ = _
    rw [← image_image (fun w : X => f (r w)), hval T hT, image_image]
    exact image_congr fun a ha => congrArg f (hr a (hT ha))
  have hcore : (hK.piece m).core = (↑) ⁻¹' (j '' Am) := by
    show Subtype.val ⁻¹' K m = _
    rw [hKm]
  have hmem : MapsTo (fun z : hK.partSet m => r z) ((↑) ⁻¹' (j '' Am)) Am := by
    rintro z ⟨a, ha, e⟩
    show r z ∈ Am
    rw [← e, hr a ha]
    exact ha
  refine ⟨h, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hcore]
    exact hf.comp (((Jordan.continuousOn_invFunOn hC hj hji).mono (image_mono hAm)).comp
      continuous_subtype_val.continuousOn fun z hz => hz) hmem
  · rw [hcore]
    exact fun z hz => hfb.mapsTo (hmem hz)
  · rw [hcore]
    rintro z ⟨a, ha, e⟩ z' ⟨a', ha', e'⟩ he
    replace he : f (r z) = f (r z') := he
    rw [← e, ← e', hr a ha, hr a' ha'] at he
    exact Subtype.ext (e.symm.trans ((congrArg j (hfb.injOn ha ha' he)).trans e'))
  · rw [hcore, SurjOn, himg Am Subset.rfl]
    exact hfb.surjOn
  · rw [hK.iUnion_strip_piece, hstrips, himg S hS]
  · rw [hK.horizontal_piece, hhor, hKm, ← hji.image_inter hAm inter_subset_left,
      ← inter_assoc, inter_eq_left.2 hAm, himg _ inter_subset_left]

end Filling

end NormalSurfaces
