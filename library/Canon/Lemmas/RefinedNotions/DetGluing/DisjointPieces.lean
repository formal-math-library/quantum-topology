/-
The cohomology of a space that consists of two disjoint pieces.
-/
import Canon.Lemmas.RefinedNotions.DetGluing.Renumbering
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.AbsoluteLine
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.GluedBases

/-!
# Disjoint pieces

The cohomology of a pair of spaces that consists of two disjoint pieces is the product of those of
the pieces.  Bases that are adapted to the exact sequences of the pieces give such bases for the
whole.

## Main definitions

* `RefinedNotions.DetGluing.DisjointPieces.unionEquiv`: the cohomology of the whole as a product.
* `RefinedNotions.DetGluing.DisjointPieces.unionBases`: adapted bases for the whole.
-/

open AlgebraicTopology hiding restrictPair
open Equiv Function Module Set StatementNotions.OpenModuli

universe u

noncomputable section

namespace RefinedNotions.DetGluing.DisjointPieces

variable {S T Z : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z]
  {A : Set S} {B : Set T} {C : Set Z} {f : C(S, Z)} {g : C(T, Z)}

section Cohomology

variable {n : ℕ} (h : IsPairGluing A B C f g) (hd : ∀ x y, f x ≠ g y) (hn : n < 2)

include h in
/-- The extensions by zero of classes of the first piece vanish on the second one. -/
theorem map_map_id_eq_zero (hid : MapsTo (ContinuousMap.id Z) C (C ∪ range g))
    (w : relativeCohomology ℤ Z ℤ (C ∪ range g) n) :
    relativeCohomology.map ℤ ℤ n g h.mapsTo_right (relativeCohomology.map ℤ ℤ n (.id Z) hid w) =
      0 :=
  (h.map_toUnion_map n _).symm.trans ((congrArg _ (relativeCohomology.map_restrict_map_id ℤ ℤ n hid
    (mapsTo_preimage _ _) w)).trans (map_zero _))

include hn in
theorem bijective_restrict : Bijective ((relativeCohomology.map ℤ ℤ n g h.mapsTo_right).prod
    (relativeCohomology.map ℤ ℤ n f (h.symm hd).mapsTo_right)) := by
  have hid : MapsTo (ContinuousMap.id Z) C (C ∪ range g) := fun _ hz => .inl hz
  have hid' : MapsTo (ContinuousMap.id Z) C (C ∪ range f) := fun _ hz => .inl hz
  have hf (w : relativeCohomology ℤ Z ℤ (C ∪ range g) n) :
      relativeCohomology.map ℤ ℤ n f (h.symm hd).mapsTo_right
        (relativeCohomology.map ℤ ℤ n (.id Z) hid w) =
          relativeCohomology.map ℤ ℤ n f h.mapsTo_left w :=
    relativeCohomology.map_map ℤ ℤ n (.id Z) f hid _ w h.mapsTo_left
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hz
    obtain ⟨w, rfl⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero ℤ ℤ n hid
      (mapsTo_preimage _ _) z ((h.bijective_map_toUnion n hn).1
        ((h.map_toUnion_map n z).trans (h₁.trans (map_zero _).symm)))
    rw [hf] at h₂
    rw [(h.bijective_map_left n hn).1 (h₂.trans (map_zero _).symm), map_zero]
  · rintro ⟨y, x⟩
    obtain ⟨w, rfl⟩ := (h.bijective_map_left n hn).2 x
    obtain ⟨w', rfl⟩ := ((h.symm hd).bijective_map_left n hn).2 y
    refine ⟨relativeCohomology.map ℤ ℤ n (.id Z) hid w +
      relativeCohomology.map ℤ ℤ n (.id Z) hid' w', Prod.ext ?_ ?_⟩
    · change relativeCohomology.map ℤ ℤ n g _ _ = _
      rw [map_add, map_map_id_eq_zero h, zero_add]
      exact relativeCohomology.map_map ℤ ℤ n (.id Z) g hid' _ w' (h.symm hd).mapsTo_left
    · change relativeCohomology.map ℤ ℤ n f _ _ = _
      rw [map_add, hf, map_map_id_eq_zero (h.symm hd), add_zero]

/-- The class that restricts to given classes of the two pieces. -/
def unionEquiv : (relativeCohomology ℤ T ℤ B n × relativeCohomology ℤ S ℤ A n) ≃ₗ[ℤ]
    relativeCohomology ℤ Z ℤ C n :=
  (LinearEquiv.ofBijective _ (bijective_restrict h hd hn)).symm

theorem eq_unionEquiv_iff (hg : MapsTo g B C) (hf : MapsTo f A C) {z v} :
    z = unionEquiv h hd hn v ↔
      relativeCohomology.map ℤ ℤ n g hg z = v.1 ∧ relativeCohomology.map ℤ ℤ n f hf z = v.2 :=
  (LinearEquiv.eq_symm_apply _).trans Prod.ext_iff

theorem isExtension_unionEquiv (x : relativeCohomology ℤ S ℤ A n) :
    IsExtension f g x (unionEquiv h hd hn (0, x)) := by
  obtain ⟨w, rfl⟩ := (h.bijective_map_left n hn).2 x
  exact ⟨h.mapsTo_left, w, rfl, (eq_unionEquiv_iff h hd hn h.mapsTo_right
    (h.symm hd).mapsTo_right).2 ⟨map_map_id_eq_zero h _ w, relativeCohomology.map_map ℤ ℤ n (.id Z)
      f _ _ w h.mapsTo_left⟩⟩

theorem isRestriction_unionEquiv (v) : IsRestriction g (unionEquiv h hd hn v) v.1 :=
  ⟨h.mapsTo_right, ((eq_unionEquiv_iff h hd hn h.mapsTo_right (h.symm hd).mapsTo_right).1 rfl).1⟩

/-- The basis of the cohomology of the whole that bases for the pieces give. -/
def unionBasis {k l : ℕ} (y : Basis (Fin k) ℤ (relativeCohomology ℤ T ℤ B n))
    (x : Basis (Fin l) ℤ (relativeCohomology ℤ S ℤ A n)) :
    Basis (Fin (k + l)) ℤ (relativeCohomology ℤ Z ℤ C n) :=
  ((y.prod x).reindex finSumFinEquiv).map (unionEquiv h hd hn)

variable {k l : ℕ} (y : Basis (Fin k) ℤ (relativeCohomology ℤ T ℤ B n))
  (x : Basis (Fin l) ℤ (relativeCohomology ℤ S ℤ A n))

theorem map_unionBasis (i) : (relativeCohomology.map ℤ ℤ n g h.mapsTo_right
    (unionBasis h hd hn y x i), relativeCohomology.map ℤ ℤ n f (h.symm hd).mapsTo_right
      (unionBasis h hd hn y x i)) = (y.prod x).reindex finSumFinEquiv i := by
  rw [unionBasis, Basis.map_apply]
  exact Prod.ext_iff.2 ((eq_unionEquiv_iff h hd hn _ _).1 rfl)

theorem eq_unionBasis (hg : MapsTo g B C) (hf : MapsTo f A C)
    {z : Basis (Fin (k + l)) ℤ (relativeCohomology ℤ Z ℤ C n)}
    (hz : ∀ i, (relativeCohomology.map ℤ ℤ n g hg (z i), relativeCohomology.map ℤ ℤ n f hf (z i)) =
      (y.prod x).reindex finSumFinEquiv i) : z = unionBasis h hd hn y x :=
  Basis.eq_of_apply_eq fun i => by
    rw [unionBasis, Basis.map_apply]
    exact (eq_unionEquiv_iff h hd hn hg hf).2 (Prod.ext_iff.1 (hz i))

theorem unit_det_unionBasis (y' : Basis (Fin k) ℤ (relativeCohomology ℤ T ℤ B n))
    (x' : Basis (Fin l) ℤ (relativeCohomology ℤ S ℤ A n)) :
    ((unionBasis h hd hn y x).isUnit_det (unionBasis h hd hn y' x')).unit =
      (y.isUnit_det y').unit * (x.isUnit_det x').unit :=
  (unit_det_map _ _ _).trans (unit_det_prod _ _ _ _)

end Cohomology

/-- Maps that commute with the restrictions to both pieces respect pairs of classes. -/
theorem map_unionEquiv {S' T' Z' : Type u} [TopologicalSpace S'] [TopologicalSpace T']
    [TopologicalSpace Z'] {A' : Set S'} {B' : Set T'} {C' : Set Z'} {f' : C(S', Z')}
    {g' : C(T', Z')} {n n' : ℕ} (h : IsPairGluing A B C f g) (hd : ∀ x y, f x ≠ g y) (hn : n < 2)
    (h' : IsPairGluing A' B' C' f' g') (hd' : ∀ x y, f' x ≠ g' y) (hn' : n' < 2)
    {α : relativeCohomology ℤ Z ℤ C n →ₗ[ℤ] relativeCohomology ℤ Z' ℤ C' n'}
    {β : relativeCohomology ℤ T ℤ B n →ₗ[ℤ] relativeCohomology ℤ T' ℤ B' n'}
    {γ : relativeCohomology ℤ S ℤ A n →ₗ[ℤ] relativeCohomology ℤ S' ℤ A' n'}
    (hβ : ∀ z, relativeCohomology.map ℤ ℤ n' g' h'.mapsTo_right (α z) =
      β (relativeCohomology.map ℤ ℤ n g h.mapsTo_right z))
    (hγ : ∀ z, relativeCohomology.map ℤ ℤ n' f' (h'.symm hd').mapsTo_right (α z) =
      γ (relativeCohomology.map ℤ ℤ n f (h.symm hd).mapsTo_right z)) (v) :
    α (unionEquiv h hd hn v) = unionEquiv h' hd' hn' (β v.1, γ v.2) := by
  obtain ⟨h₁, h₂⟩ := (eq_unionEquiv_iff h hd hn h.mapsTo_right (h.symm hd).mapsTo_right).1
    (rfl : unionEquiv h hd hn v = _)
  rw [eq_unionEquiv_iff h' hd' hn' h'.mapsTo_right (h'.symm hd').mapsTo_right, hβ, hγ, h₁, h₂]
  exact ⟨rfl, rfl⟩

section Sequence

variable (h : IsPairGluing A B C f g) (hd : ∀ x y, f x ≠ g y)

include h hd in
theorem isPairGluing_empty : IsPairGluing (∅ : Set S) (∅ : Set T) (∅ : Set Z) f g where
  left := h.left
  right := h.right
  mem_range := h.mem_range
  isOpen := isOpen_empty
  mem_left x := iff_of_false id (not_or.2 ⟨id, fun ⟨y, hy⟩ => hd x y hy.symm⟩)
  mem_right _ := Iff.rfl
  exists_cocycle _ := ⟨0, fun _ _ hpq => (hd _ _ (hpq 0)).elim⟩

theorem isOpenEmbedding_restrictPair (hf : Topology.IsOpenEmbedding f) (hC : IsOpen C)
    (hA : ∀ x, x ∈ A ↔ f x ∈ C) :
    Topology.IsOpenEmbedding (restrictPair f fun _ hx => (hA _).1 hx : C(A, C)) := by
  obtain rfl : A = f ⁻¹' C := ext hA
  exact .of_comp _ hC.isOpenEmbedding_subtypeVal
    (hf.comp (hC.preimage f.continuous).isOpenEmbedding_subtypeVal)

theorem restrictPair_ne (x : A) (y : B) :
    restrictPair f (h.symm hd).mapsTo_right x ≠ restrictPair g h.mapsTo_right y := fun e =>
  hd x y (congrArg Subtype.val e)

/-- The subspaces of the pieces are disjoint pieces of the subspace of the whole. -/
theorem isPairGluing_part : IsPairGluing (∅ : Set A) (∅ : Set B) (∅ : Set C)
    (restrictPair f (h.symm hd).mapsTo_right) (restrictPair g h.mapsTo_right) where
  left := isOpenEmbedding_restrictPair h.left h.isOpen (h.symm hd).mem_right
  right := isOpenEmbedding_restrictPair h.right h.isOpen h.mem_right
  mem_range := by
    rintro ⟨z, hz⟩
    rcases h.mem_range z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact .inl ⟨⟨x, ((h.symm hd).mem_right x).2 hz⟩, rfl⟩
    · exact .inr ⟨⟨y, (h.mem_right y).2 hz⟩, rfl⟩
  isOpen := isOpen_empty
  mem_left x := iff_of_false id (not_or.2 ⟨id, fun ⟨y, hy⟩ => restrictPair_ne h hd x y hy.symm⟩)
  mem_right _ := Iff.rfl
  exists_cocycle _ := ⟨0, fun _ _ hpq => (restrictPair_ne h hd _ _ (hpq 0)).elim⟩

theorem map_id_unionEquiv {n : ℕ} (hn : n < 2) (v) :
    relativeCohomology.map ℤ ℤ n (.id Z) (mapsTo_empty _ C) (unionEquiv h hd hn v) =
      unionEquiv (isPairGluing_empty h hd) hd hn
        (relativeCohomology.map ℤ ℤ n (.id T) (mapsTo_empty _ B) v.1,
          relativeCohomology.map ℤ ℤ n (.id S) (mapsTo_empty _ A) v.2) :=
  map_unionEquiv h hd hn (isPairGluing_empty h hd) hd hn
    (map_map_eq (i := g) (f := .id Z) (f' := .id T) (j := g) (mapsTo_empty _ _) (mapsTo_empty _ _)
      (mapsTo_empty _ _) h.mapsTo_right rfl)
    (map_map_eq (i := f) (f := .id Z) (f' := .id S) (j := f) (mapsTo_empty _ _) (mapsTo_empty _ _)
      (mapsTo_empty _ _) (h.symm hd).mapsTo_right rfl) v

theorem map_restrict_unionEquiv (v) :
    relativeCohomology.map ℤ ℤ 0 ((ContinuousMap.id Z).restrict C) (mapsTo_empty _ ∅)
      (unionEquiv (isPairGluing_empty h hd) hd two_pos v) =
      unionEquiv (isPairGluing_part h hd) (restrictPair_ne h hd) two_pos
        (relativeCohomology.map ℤ ℤ 0 ((ContinuousMap.id T).restrict B) (mapsTo_empty _ ∅) v.1,
          relativeCohomology.map ℤ ℤ 0 ((ContinuousMap.id S).restrict A) (mapsTo_empty _ ∅) v.2) :=
  map_unionEquiv (isPairGluing_empty h hd) hd two_pos (isPairGluing_part h hd)
    (restrictPair_ne h hd) two_pos
    (map_map_eq (i := restrictPair g h.mapsTo_right) (f := (ContinuousMap.id Z).restrict C)
      (f' := (ContinuousMap.id T).restrict B) (j := g) (mapsTo_empty _ _) (mapsTo_empty _ _)
      (mapsTo_empty _ _) (mapsTo_empty _ _) rfl)
    (map_map_eq (i := restrictPair f (h.symm hd).mapsTo_right)
      (f := (ContinuousMap.id Z).restrict C) (f' := (ContinuousMap.id S).restrict A) (j := f)
      (mapsTo_empty _ _) (mapsTo_empty _ _) (mapsTo_empty _ _) (mapsTo_empty _ _) rfl) v

theorem connecting_unionEquiv (v) : relativeCohomology.connecting ℤ ℤ C ∅ 0
    (unionEquiv (isPairGluing_part h hd) (restrictPair_ne h hd) two_pos v) =
      unionEquiv h hd one_lt_two (relativeCohomology.connecting ℤ ℤ B ∅ 0 v.1,
        relativeCohomology.connecting ℤ ℤ A ∅ 0 v.2) :=
  map_unionEquiv (isPairGluing_part h hd) (restrictPair_ne h hd) two_pos h hd one_lt_two
    (fun z => relativeCohomology.map_connecting ℤ ℤ g h.mapsTo_right
      (restrictPair g h.mapsTo_right) (fun _ => rfl) (mapsTo_empty _ _) 0 z)
    (fun z => relativeCohomology.map_connecting ℤ ℤ f (h.symm hd).mapsTo_right
      (restrictPair f (h.symm hd).mapsTo_right) (fun _ => rfl) (mapsTo_empty _ _) 0 z) v

variable {p q r u p' q' r' u' : ℕ}

/-- The adapted bases for the whole that adapted bases for the pieces give. -/
def unionBases (b : AdaptedBases B p q r u) (b' : AdaptedBases A p' q' r' u') :
    AdaptedBases C (p + p') (q + q') (r + r') (u + u') where
  relZero := ((b.relZero.prod b'.relZero).reindex finSumFinEquiv).map (unionEquiv h hd two_pos)
  relOne := ((b.relOne.prod b'.relOne).reindex (columns r u r' u')).map
    (unionEquiv h hd one_lt_two)
  part := ((b.part.prod b'.part).reindex (columns r q r' q')).map
    (unionEquiv (isPairGluing_part h hd) (restrictPair_ne h hd) two_pos)
  zero := ((b.zero.prod b'.zero).reindex (columns p q p' q')).map
    (unionEquiv (isPairGluing_empty h hd) hd two_pos)
  one := ((b.one.prod b'.one).reindex finSumFinEquiv).map
    (unionEquiv (isPairGluing_empty h hd) hd one_lt_two)
  map_relZero i := by
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    rw [Basis.map_apply, Basis.map_apply, map_id_unionEquiv, Basis.reindex_apply,
      Basis.reindex_apply, Equiv.symm_apply_apply, columns_symm_castAdd]
    exact congrArg _ (by cases i <;> simp [b.map_relZero, b'.map_relZero])
  map_zero i := by
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    rw [Basis.map_apply, Basis.map_apply, map_restrict_unionEquiv h hd, Basis.reindex_apply,
      Basis.reindex_apply, columns_symm_natAdd, columns_symm_natAdd]
    exact congrArg _ (by cases i <;> simp [b.map_zero, b'.map_zero])
  connecting_part i := by
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    rw [Basis.map_apply, Basis.map_apply, connecting_unionEquiv h hd, Basis.reindex_apply,
      Basis.reindex_apply, columns_symm_castAdd, columns_symm_castAdd]
    exact congrArg _ (by cases i <;> simp [b.connecting_part, b'.connecting_part])
  map_relOne i := by
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    rw [Basis.map_apply, Basis.map_apply, map_id_unionEquiv, Basis.reindex_apply,
      Basis.reindex_apply, Equiv.symm_apply_apply, columns_symm_natAdd]
    exact congrArg _ (by cases i <;> simp [b.map_relOne, b'.map_relOne])

/-- Bases for the pieces are adapted to the exact sequence of the glued pair. -/
theorem isAdapted_union {k l m n : ℕ} (x₀ : Basis (Fin k) ℤ (relativeCohomology ℤ S ℤ A 0))
    (x₁ : Basis (Fin l) ℤ (relativeCohomology ℤ S ℤ A 1))
    (y₀ : Basis (Fin m) ℤ (relativeCohomology ℤ T ℤ B 0))
    (y₁ : Basis (Fin n) ℤ (relativeCohomology ℤ T ℤ B 1)) :
    IsAdapted f g k m 0 l n x₀ (x₁.reindex (finCongr (zero_add l).symm))
      (y₀.reindex (finCongr (zero_add m).symm)) y₁
      (((y₀.prod x₀).reindex ((sumComm _ _).trans finSumFinEquiv)).map (unionEquiv h hd two_pos))
      (((y₁.prod x₁).reindex ((sumComm _ _).trans finSumFinEquiv)).map
        (unionEquiv h hd one_lt_two)) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => i.elim0, fun i => ?_, fun i => ?_⟩
  · convert isExtension_unionEquiv h hd two_pos (x₀ i) using 1
    simp
  · convert isRestriction_unionEquiv h hd two_pos (y₀ i, 0) using 1 <;> simp
  · convert isExtension_unionEquiv h hd one_lt_two (x₁ i) using 1 <;> simp
  · convert isRestriction_unionEquiv h hd one_lt_two (y₁ i, 0) using 1
    simp

end Sequence

end RefinedNotions.DetGluing.DisjointPieces

end
