/-
The cells that the two ends of a relative complex share.
-/
import Canon.TuraevViro.Extended.RelativeComplex

/-!
# The common cells of the ends of a relative complex

The two ends of a relative complex share the simplices of the circles only.  So a simplex of one
end lies in the other exactly when it lies on a side of a disc, a condition on that end alone.

## Main results

* `TuraevViro.RelativeComplex.exists_source_iff_subset_side`: for a simplex of the target.
* `TuraevViro.RelativeComplex.exists_target_iff_subset_side`: for a simplex of the source.
* `TuraevViro.DiscClosure.singleton_mem_faces`: every point is a vertex.
-/

noncomputable section

namespace TuraevViro

open PreAbstractSimplicialComplex

variable {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}

/-- Every point of a triangulated surface is a vertex of it. -/
theorem DiscClosure.singleton_mem_faces (S : DiscClosure K P v) (x : Fin n) : {x} ∈ K.faces := by
  obtain ⟨d, rfl⟩ := S.vert_surjective x
  exact mem_faces_of_subset d.2.2 (by simp) (Finset.singleton_nonempty _)

/-- A simplex lies on a side of a disc. -/
def DiscClosure.SubsetSide (S : DiscClosure K P v) (a : Finset (Fin n)) : Prop :=
  ∃ j : ι, ∃ d ∈ StringNet.walk S.toMap (S.base.1 (Sum.inr j)), a ⊆ {d.1.1, d.1.2}

namespace RelativeComplex

variable {S : DiscClosure K P v} {S' : DiscClosure K' P' v'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  (W : RelativeComplex S S' L Q)

/-- A side of a disc of the target is the image of one of the source. -/
theorem exists_side_source {j : ι} {d' : K'.Dart}
    (hd : d' ∈ StringNet.walk S'.toMap (S'.base.1 (Sum.inr j))) :
    ∃ d ∈ StringNet.walk S.toMap (S.base.1 (Sum.inr j)),
      W.source d.1.1 = W.target d'.1.1 ∧ W.source d.1.2 = W.target d'.1.2 := by
  have h : (W.target d'.1.1, W.target d'.1.2) ∈ (StringNet.walk S'.toMap
      (S'.base.1 (Sum.inr j))).map fun d => (W.target d.1.1, W.target d.1.2) :=
    List.mem_map.2 ⟨d', hd, rfl⟩
  rw [← W.disc_sides j] at h
  obtain ⟨d, hd', he⟩ := List.mem_map.1 h
  exact ⟨d, hd', (Prod.ext_iff.1 he).1, (Prod.ext_iff.1 he).2⟩

/-- A side of a disc of the source is the image of one of the target. -/
theorem exists_side_target {j : ι} {d : K.Dart}
    (hd : d ∈ StringNet.walk S.toMap (S.base.1 (Sum.inr j))) :
    ∃ d' ∈ StringNet.walk S'.toMap (S'.base.1 (Sum.inr j)),
      W.target d'.1.1 = W.source d.1.1 ∧ W.target d'.1.2 = W.source d.1.2 := by
  have h : (W.source d.1.1, W.source d.1.2) ∈ (StringNet.walk S.toMap
      (S.base.1 (Sum.inr j))).map fun d => (W.source d.1.1, W.source d.1.2) :=
    List.mem_map.2 ⟨d, hd, rfl⟩
  rw [W.disc_sides j] at h
  obtain ⟨d', hd', he⟩ := List.mem_map.1 h
  exact ⟨d', hd', (Prod.ext_iff.1 he).1, (Prod.ext_iff.1 he).2⟩

/-- A simplex of the target is one of the source exactly when it lies on a side of a disc. -/
theorem exists_source_iff_subset_side {a' : Finset (Fin n')} (ha' : a' ∈ K'.faces) :
    (∃ a ∈ K.faces, a.image W.source = a'.image W.target) ↔ S'.SubsetSide a' := by
  constructor
  · rintro ⟨a, ha, he⟩
    obtain ⟨j, d, hd, had⟩ := W.common_faces a ha a' ha' he
    obtain ⟨d', hd', h₁, h₂⟩ := W.exists_side_target hd
    refine ⟨j, d', hd', fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1
      (he ▸ Finset.mem_image_of_mem W.target hx : W.target x ∈ a.image W.source)
    rcases Finset.mem_insert.1 (had hy) with h | h
    · exact Finset.mem_insert.2 (Or.inl (W.target_strictMono.injective
        ((hxy.symm.trans (congrArg W.source h)).trans h₁.symm)))
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (W.target_strictMono.injective
        ((hxy.symm.trans (congrArg W.source (Finset.mem_singleton.1 h))).trans h₂.symm)))
  · rintro ⟨j, d', hd', hsub⟩
    obtain ⟨d, -, h₁, h₂⟩ := W.exists_side_source hd'
    have he : (({d.1.1, d.1.2} : Finset (Fin n)).filter fun y => W.source y ∈ a'.image W.target
        ).image W.source = a'.image W.target := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨-, hy⟩, rfl⟩
        exact hy
      · rintro ⟨z, hz, rfl⟩
        rcases Finset.mem_insert.1 (hsub hz) with h | h
        · rw [← h] at h₁
          exact ⟨d.1.1, ⟨by simp, z, hz, h₁.symm⟩, h₁⟩
        · rw [← Finset.mem_singleton.1 h] at h₂
          exact ⟨d.1.2, ⟨by simp, z, hz, h₂.symm⟩, h₂⟩
    refine ⟨_, mem_faces_of_subset d.2.2 (Finset.filter_subset _ _) ?_, he⟩
    exact (Finset.image_nonempty (f := W.source)).1
      (by rw [he]; exact (K'.isRelLowerSet_faces ha').1.image _)

/-- A simplex of the source is one of the target exactly when it lies on a side of a disc. -/
theorem exists_target_iff_subset_side {a : Finset (Fin n)} (ha : a ∈ K.faces) :
    (∃ a' ∈ K'.faces, a'.image W.target = a.image W.source) ↔ S.SubsetSide a := by
  constructor
  · rintro ⟨a', ha', he⟩
    exact W.common_faces a ha a' ha' he.symm
  · rintro ⟨j, d, hd, hsub⟩
    obtain ⟨d', -, h₁, h₂⟩ := W.exists_side_target hd
    have he : (({d'.1.1, d'.1.2} : Finset (Fin n')).filter fun y => W.target y ∈ a.image W.source
        ).image W.target = a.image W.source := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨-, hy⟩, rfl⟩
        exact hy
      · rintro ⟨z, hz, rfl⟩
        rcases Finset.mem_insert.1 (hsub hz) with h | h
        · rw [← h] at h₁
          exact ⟨d'.1.1, ⟨by simp, z, hz, h₁.symm⟩, h₁⟩
        · rw [← Finset.mem_singleton.1 h] at h₂
          exact ⟨d'.1.2, ⟨by simp, z, hz, h₂.symm⟩, h₂⟩
    refine ⟨_, mem_faces_of_subset d'.2.2 (Finset.filter_subset _ _) ?_, he⟩
    exact (Finset.image_nonempty (f := W.target)).1
      (by rw [he]; exact (K.isRelLowerSet_faces ha).1.image _)

end RelativeComplex

end TuraevViro
