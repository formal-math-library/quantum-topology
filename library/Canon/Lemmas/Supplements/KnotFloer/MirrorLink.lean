/-
The hat knot Floer homology of the mirror image of a link.
-/
import Canon.Lemmas.Checks.KnotFloer.LinkSymmetry
import Canon.Lemmas.Grid.ComponentEquiv
import Canon.Lemmas.Grid.EulerCharacteristic
import Canon.Lemmas.Grid.SignedTensorV
import Canon.Lemmas.GridConcordance.Mirror.SignedTildeDual
import Canon.Lemmas.Supplements.KnotFloer.RationalRank
import Canon.Lemmas.KnotFloer.EulerCharacteristic
import Canon.Lemmas.KnotFloer.HatInvariance

/-!
# The hat knot Floer homology of the mirror image of a link

Reflecting a grid diagram in a vertical line transposes the differential of the complex in which
all variables are set to zero.  So the homology of this complex has, over a field, the same
dimensions in dual bidegrees.  It determines the hat homology, which is therefore dual as well: the
group of the reflected diagram in Maslov grading `-d - (l - 1)` and Alexander multi-grading `-s` has
the rank of that of the diagram in the bidegree `(d, s)`, for a link with `l` components.

With the normalisation of the Maslov grading of `KnotFloer.hatHomology` this is the symmetry of
hat knot Floer homology under mirror images, for links with any positive number of components.

## Main results

* `Supplements.KnotFloer.finrank_gridHomology_image_reflectCols`: the duality of the hat homology
  of one diagram, with the Alexander multi-grading.
* `Supplements.KnotFloer.finrank_hatHomology_reflectCols`: the duality of the hat knot Floer
  homology of one diagram.
* `Supplements.KnotFloer.finrank_hatHomology_sphereMirror`: the hat knot Floer homology of a link
  and of its mirror image.
-/

open scoped Manifold

namespace Supplements.KnotFloer

open Finset Grid GridConcordance Module

/-- Two functions of a degree and a multi-degree that vanish in high degrees are equal if their
sums along the sets of shifts by `(1, w x)` are. -/
theorem eq_of_sum_finset_eq {F A : Type*} [Fintype F] [DecidableEq F] [AddCommMonoid A]
    (w : F → A) {H H' : ℤ → A → ℕ} {N : ℤ} (hN : ∀ d s, N < d → H d s = 0)
    (hN' : ∀ d s, N < d → H' d s = 0)
    (h : ∀ d s, ∑ T : Finset F, H (d + T.card) (s + ∑ x ∈ T, w x) =
      ∑ T : Finset F, H' (d + T.card) (s + ∑ x ∈ T, w x)) (d : ℤ) (s : A) :
    H d s = H' d s := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, N < d + k := ⟨(N + 1 - d).toNat, by omega⟩
  induction k using Nat.strong_induction_on generalizing d s with
  | _ k ih =>
  by_cases hd : N < d
  · rw [hN d s hd, hN' d s hd]
  have hs := h d s
  rw [← add_sum_erase univ _ (mem_univ ∅), ← add_sum_erase univ _ (mem_univ ∅),
    sum_congr rfl fun T hT => ih (k - T.card)
      (by have := card_pos.2 (nonempty_iff_ne_empty.2 (ne_of_mem_erase hT)); omega) _ _
      (by have := card_pos.2 (nonempty_iff_ne_empty.2 (ne_of_mem_erase hT)); omega),
    Nat.add_right_cancel_iff] at hs
  simpa using hs

section Tilde

variable {m : ℕ} {G : Diagram (m + 1)} {ε : G.Component ≃ (reflectCols G).Component}

/-- Corresponding components of a diagram and of its reflection have equally many columns. -/
theorem numO_reflectCols (hε : ∀ i, ε (G.comp i) = (reflectCols G).comp (Fin.rev i))
    (c : G.Component) : (reflectCols G).numO (ε c) = G.numO c := by
  obtain ⟨i, rfl⟩ := G.comp_surjective c
  rw [hε, Diagram.numO, Diagram.columns_of_mul_revPerm rfl rfl, card_map, Fin.rev_rev]
  rfl

/-- The bidegree of a reflected grid state. -/
theorem generatorDegree_reflectState_iff
    (hε : ∀ i, ε (G.comp i) = (reflectCols G).comp (Fin.rev i)) (x : Equiv.Perm (Fin (m + 1)))
    (d : ℤ) (s : G.Component → ℚ) :
    (reflectCols G).generatorDegree (reflectState m x, 0) =
        (-d - m, fun c => -s (ε.symm c) - ((reflectCols G).numO c - 1)) ↔
      G.generatorDegree (x, 0) = (d, s) := by
  have hA : ∀ c, (reflectCols G).alexander (reflectState m x) (ε c) =
      -G.alexander x c - (G.numO c - 1) := fun c => by
    obtain ⟨i, rfl⟩ := G.comp_surjective c
    have h := G.alexander_mul_neg (reflectCols G) rfl rfl x (Fin.rev i)
    rwa [Fin.rev_rev, ← hε] at h
  simp only [Diagram.generatorDegree_zero, Prod.mk.injEq]
  rw [maslov_reflectState G (reflectCols G) rfl x]
  refine and_congr ⟨fun h => by omega, fun h => by omega⟩ ⟨fun h => funext fun c => ?_,
    fun h => funext fun c => ?_⟩
  · have := congrFun h (ε c)
    rw [hA, numO_reflectCols hε, Equiv.symm_apply_apply] at this
    linarith
  · obtain ⟨c, rfl⟩ := ε.surjective c
    rw [hA, numO_reflectCols hε, Equiv.symm_apply_apply, h]

/-- The generators of the complexes with all variables set to zero, of a bidegree and of the dual
one after the reflection, correspond under the reflection of the grid states. -/
theorem exists_tildeGenerators_equiv (hε : ∀ i, ε (G.comp i) = (reflectCols G).comp (Fin.rev i))
    (d : ℤ) (s : G.Component → ℚ) :
    ∃ e : tildeGenerators G d s ≃ tildeGenerators (reflectCols G) (-d - m)
        (fun c => -s (ε.symm c) - ((reflectCols G).numO c - 1)),
      ∀ g, (e g).1 = (reflectState m g.1.1, 0) := by
  have h0 : ∀ g : Equiv.Perm (Fin (m + 1)) × (Fin (m + 1) → ℕ),
      (∀ i ∈ (univ : Finset (Fin (m + 1))), g.2 i = 0) → g.2 = 0 :=
    fun g hg => funext fun i => hg i (mem_univ i)
  refine ⟨((reflectState m).prodCongr (Equiv.refl (Fin (m + 1) → ℕ))).subtypeEquiv fun g =>
    and_congr_right fun hg => ?_, fun g => Prod.ext rfl (h0 _ g.2.1)⟩
  obtain ⟨x, e⟩ := g
  obtain rfl : e = 0 := h0 _ hg
  exact (generatorDegree_reflectState_iff hε x d s).symm

variable (k : Type*) [Field k]

/-- The rank of the differential out of a bidegree is that of the differential of the reflected
diagram into the dual bidegree. -/
theorem finrank_map_blockedBoundary_reflectCols
    (hε : ∀ i, ε (G.comp i) = (reflectCols G).comp (Fin.rev i)) (S : EmptyRectB (m + 1) → ℤˣ)
    (d : ℤ) (s : G.Component → ℚ) :
    finrank k ((G.gradedPiece k univ (d + 1) s).map (G.blockedBoundary k S univ)) =
      finrank k (((reflectCols G).gradedPiece k univ (-d - m)
        fun c => -s (ε.symm c) - ((reflectCols G).numO c - 1)).map
          ((reflectCols G).blockedBoundary k (fun r => S (reflectRect r)) univ)) := by
  classical
  have hfin : ∀ (H : Diagram (m + 1)) d s, Finite (tildeGenerators H d s) := fun H d s =>
    ((H.finite_setOf_generatorDegree_eq d s).subset fun g hg => hg.2).to_subtype
  have : ∀ (H : Diagram (m + 1)) d s, Fintype (tildeGenerators H d s) := fun H d s =>
    Fintype.ofFinite _
  obtain ⟨e, he⟩ := exists_tildeGenerators_equiv hε d s
  obtain ⟨f, hf⟩ := exists_tildeGenerators_equiv hε (d + 1) s
  have h₁ := finrank_map_supported_eq_rank (G.blockedBoundary k S univ)
    (tildeGenerators G (d + 1) s) (tildeGenerators G d s)
    (Submodule.map_le_iff_le_comap.2 fun v hv => G.blockedBoundary_mem_gradedPiece k _ _ hv)
  have h₂ := finrank_map_supported_eq_rank
    ((reflectCols G).blockedBoundary k (fun r => S (reflectRect r)) univ)
    (tildeGenerators (reflectCols G) (-d - m)
      fun c => -s (ε.symm c) - ((reflectCols G).numO c - 1))
    (tildeGenerators (reflectCols G) (-(d + 1) - m)
      fun c => -s (ε.symm c) - ((reflectCols G).numO c - 1))
    (Submodule.map_le_iff_le_comap.2 fun v hv => by
      rw [show -d - (m : ℤ) = -(d + 1) - m + 1 by ring] at hv
      exact (reflectCols G).blockedBoundary_mem_gradedPiece k _ _ hv)
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  rw [← Matrix.rank_transpose, ← Matrix.rank_reindex e f]
  congr 1
  ext x' y'
  obtain ⟨x, rfl⟩ := e.surjective x'
  obtain ⟨y, rfl⟩ := f.surjective y'
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.transpose_apply, Matrix.of_apply]
  have hx : x.1 = (x.1.1, 0) := Prod.ext rfl (funext fun i => x.2.1 i (mem_univ i))
  have hy : y.1 = (y.1.1, 0) := Prod.ext rfl (funext fun i => y.2.1 i (mem_univ i))
  rw [he, hf, hx, hy]
  exact (blockedBoundary_univ_reflect G k S y.1.1 x.1.1).symm

/-- **Duality of the homology with all variables set to zero**: over a field, the homology of the
reflected diagram in the bidegree dual to `(d, s)` has the dimension of that of the diagram in
`(d, s)`. -/
theorem finrank_gridHomology_univ_reflectCols
    (hε : ∀ i, ε (G.comp i) = (reflectCols G).comp (Fin.rev i)) (S S' : SignAssignment (m + 1))
    (d : ℤ) (s : G.Component → ℚ) :
    finrank k ((reflectCols G).gridHomology k S'.sign univ (-d - m)
        fun c => -s (ε.symm c) - ((reflectCols G).numO c - 1)) =
      finrank k (G.gridHomology k S.sign univ d s) := by
  obtain ⟨e⟩ := (reflectCols G).nonempty_gridHomology_linearEquiv_of_signAssignment (k := k) S'
    (reflectSignAssignment S) univ (-d - m)
    fun c => -s (ε.symm c) - ((reflectCols G).numO c - 1)
  rw [e.finrank_eq]
  have h₁ := finrank_gridHomology_add_rank_add_rank G k (S.isSignFunction k) univ d s
  have h₂ := finrank_gridHomology_add_rank_add_rank (reflectCols G) k
    ((reflectSignAssignment S).isSignFunction k) univ (-d - m)
    fun c => -s (ε.symm c) - ((reflectCols G).numO c - 1)
  have hr₁ := finrank_map_blockedBoundary_reflectCols k hε S.sign d s
  have hr₂ := finrank_map_blockedBoundary_reflectCols k hε S.sign (d - 1) s
  rw [show -(d - 1) - (m : ℤ) = -d - m + 1 by ring, sub_add_cancel] at hr₂
  obtain ⟨g, -⟩ := exists_tildeGenerators_equiv hε d s
  have hp : finrank k ((reflectCols G).gradedPiece k univ (-d - m)
      fun c => -s (ε.symm c) - ((reflectCols G).numO c - 1)) =
      finrank k (G.gradedPiece k univ d s) :=
    ((Finsupp.supportedEquivFinsupp _).trans <| (Finsupp.domLCongr g.symm).trans
      (Finsupp.supportedEquivFinsupp _).symm).finrank_eq
  change _ + finrank k (Submodule.map
    ((reflectCols G).blockedBoundary k (fun r => S.sign (reflectRect r)) univ) _) +
    finrank k (Submodule.map
    ((reflectCols G).blockedBoundary k (fun r => S.sign (reflectRect r)) univ) _) = _ at h₂
  omega

/-- The rank of the homology with all variables set to zero is a sum of ranks of the homology with
one variable of every component set to zero. -/
theorem finrank_gridHomology_univ_eq_sum {n : ℕ} (G : Diagram n) (S : SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (d : ℤ) (s : G.Component → ℚ) :
    finrank k (G.gridHomology k S.sign univ d s) =
      ∑ T : Finset (Σ c : G.Component, Fin (G.numO c - 1)),
        finrank k (G.gridHomology k S.sign (univ.image u.1) (d + T.card)
          (s + ∑ x ∈ T, Pi.single x.1 1)) := by
  obtain ⟨e⟩ := G.nonempty_gridHomology_univ_equiv_tensorV_of_isSignFunction k
    (S.isSignFunction k) u.1 u.2 d s
  have := fun T : Finset (Σ c : G.Component, Fin (G.numO c - 1)) =>
    G.finite_gridHomology k S.sign (univ.image u.1) (d + T.card) (s + ∑ x ∈ T, Pi.single x.1 1)
  exact e.finrank_eq.trans (finrank_pi_fintype k)

/-- **Duality of the hat homology**: over a field, the homology of the reflected diagram in Maslov
grading `-d - (l - 1)` and Alexander multi-grading `-s` has the dimension of that of the diagram in
the bidegree `(d, s)`, for `l` components, all sign assignments and all choices of one column on
each component. -/
theorem finrank_gridHomology_image_reflectCols
    (hε : ∀ i, ε (G.comp i) = (reflectCols G).comp (Fin.rev i)) (S S' : SignAssignment (m + 1))
    (u : {u : G.Component → Fin (m + 1) // ∀ c, G.comp (u c) = c})
    (u' : {u : (reflectCols G).Component → Fin (m + 1) // ∀ c, (reflectCols G).comp (u c) = c})
    (d : ℤ) (s : G.Component → ℚ) :
    finrank k ((reflectCols G).gridHomology k S'.sign (univ.image u'.1)
        (-d - (Fintype.card G.Component - 1)) fun c => -s (ε.symm c)) =
      finrank k (G.gridHomology k S.sign (univ.image u.1) d s) := by
  classical
  have hstate : ∀ {n : ℕ} (H : Diagram n) (T : SignAssignment n)
      (v : {v : H.Component → Fin n // ∀ c, H.comp (v c) = c}) (d : ℤ) (s : H.Component → ℚ),
      finrank k (H.gridHomology k T.sign (univ.image v.1) d s) ≠ 0 →
        ∃ x : Equiv.Perm (Fin n), H.maslov x = d := fun H T v d s h => by
    have : Nontrivial (H.gridHomology k T.sign (univ.image v.1) d s) := by
      by_contra h'
      rw [not_nontrivial_iff_subsingleton] at h'
      exact h finrank_zero_of_subsingleton
    obtain ⟨x, hx, -⟩ := H.exists_state_of_nontrivial_gridHomology k (T.isSignFunction k)
      (univ.image v.1) (fun c => ⟨v.1 c, mem_image_of_mem _ (mem_univ c), v.2 c⟩) d s this
    exact ⟨x, hx⟩
  obtain ⟨N, hN⟩ := (Set.finite_range fun x : Equiv.Perm (Fin (m + 1)) => G.maslov x).bddAbove
  obtain ⟨N', hN'⟩ := (Set.finite_range fun x : Equiv.Perm (Fin (m + 1)) =>
    -(reflectCols G).maslov x - (Fintype.card G.Component - 1 : ℤ)).bddAbove
  let φ : (Σ c : G.Component, Fin (G.numO c - 1)) ≃
      Σ c : (reflectCols G).Component, Fin ((reflectCols G).numO c - 1) :=
    Equiv.sigmaCongr ε fun c => finCongr (by rw [numO_reflectCols hε])
  refine eq_of_sum_finset_eq (fun x : Σ c : G.Component, Fin (G.numO c - 1) =>
      (Pi.single x.1 1 : G.Component → ℚ)) (N := max N N')
    (H := fun d s => finrank k ((reflectCols G).gridHomology k S'.sign (univ.image u'.1)
      (-d - (Fintype.card G.Component - 1)) fun c => -s (ε.symm c)))
    (H' := fun d s => finrank k (G.gridHomology k S.sign (univ.image u.1) d s))
    (fun d s hd => by_contra fun h => ?_) (fun d s hd => by_contra fun h => ?_)
    (fun d s => ?_) d s
  · obtain ⟨x, hx⟩ := hstate _ _ _ _ _ h
    have := hN' ⟨x, rfl⟩
    simp only [hx] at this
    omega
  · obtain ⟨x, hx⟩ := hstate _ _ _ _ _ h
    have := hN ⟨x, rfl⟩
    simp only [hx] at this
    omega
  · refine Eq.trans ?_ ((finrank_gridHomology_univ_reflectCols k hε S S' d s).trans
      (finrank_gridHomology_univ_eq_sum k G S u d s))
    rw [finrank_gridHomology_univ_eq_sum k (reflectCols G) S' u']
    refine Fintype.sum_equiv (φ.finsetCongr.trans (compl_involutive.toPerm _)) _ _ fun T => ?_
    have hK : ∀ (d₁ d₂ : ℤ) (t₁ t₂ : (reflectCols G).Component → ℚ), d₁ = d₂ → t₁ = t₂ →
        finrank k ((reflectCols G).gridHomology k S'.sign (univ.image u'.1) d₁ t₁) =
          finrank k ((reflectCols G).gridHomology k S'.sign (univ.image u'.1) d₂ t₂) := by
      rintro d _ t _ rfl rfl
      rfl
    refine hK _ _ _ _ ?_ (funext fun c => ?_)
    · change _ = _ + (((T.map φ.toEmbedding)ᶜ.card : ℕ) : ℤ)
      rw [card_compl, card_map, Nat.cast_sub ((card_map φ.toEmbedding (s := T)) ▸ card_le_univ _),
        ← Fintype.card_congr φ, Checks.LinkFloer.card_factor]
      push_cast
      ring
    · obtain ⟨c, rfl⟩ := ε.surjective c
      have h₁ := Checks.LinkFloer.sum_single_factor (reflectCols G) (ε c)
      rw [← sum_compl_add_sum (T.map φ.toEmbedding), Pi.add_apply] at h₁
      have h₂ : (∑ x ∈ T.map φ.toEmbedding,
          (Pi.single x.1 1 : (reflectCols G).Component → ℚ)) (ε c) =
          (∑ x ∈ T, (Pi.single x.1 1 : G.Component → ℚ)) c := by
        rw [sum_map, Finset.sum_apply, Finset.sum_apply]
        refine sum_congr rfl fun x _ => ?_
        simp [Pi.single_apply, φ, Equiv.sigmaCongr]
      rw [h₂] at h₁
      change -(s + ∑ x ∈ T, Pi.single x.1 1 : G.Component → ℚ) (ε.symm (ε c)) = -s (ε.symm (ε c)) -
        ((reflectCols G).numO (ε c) - 1) +
        (∑ x ∈ (T.map φ.toEmbedding)ᶜ, (Pi.single x.1 1 : (reflectCols G).Component → ℚ)) (ε c)
      rw [Equiv.symm_apply_apply, Pi.add_apply]
      linarith

end Tilde


section Link

variable {m n n' l : ℕ}

/-- **The hat knot Floer homology of the reflected diagram** in Maslov grading `d` and Alexander
grading `i` has the rank of that of the diagram in the gradings `-d` and `-i`. -/
theorem finrank_hatHomology_reflectCols (G : Diagram (m + 1)) (S S' : SignAssignment (m + 1))
    (u : {u : G.Component → Fin (m + 1) // ∀ c, G.comp (u c) = c})
    (u' : {u : (reflectCols G).Component → Fin (m + 1) // ∀ c, (reflectCols G).comp (u c) = c})
    (d : ℚ) (i : ℤ) :
    finrank ℤ (KnotFloer.hatHomology (reflectCols G) S' u' d i) =
      finrank ℤ (KnotFloer.hatHomology G S u (-d) (-i)) := by
  classical
  obtain ⟨ε, hε⟩ := Diagram.exists_equiv_component_of_comp_iff (G := G) (G' := reflectCols G)
    Fin.rev_surjective fun i j => by
      rw [reflectCols_comp_eq_iff, Fin.rev_rev, Fin.rev_rev]
  let τ : ℤ × (G.Component → ℚ) ≃ ℤ × ((reflectCols G).Component → ℚ) :=
    { toFun := fun p => (-p.1 - (Fintype.card G.Component - 1), fun c => -p.2 (ε.symm c))
      invFun := fun p => (-p.1 - (Fintype.card G.Component - 1), fun c => -p.2 (ε c))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hN := G.finite_setOf_nontrivial_gridHomology ℤ (S.isSignFunction ℤ) (univ.image u.1)
    (KnotFloer.exists_mem_image_comp_eq G u)
  have hN' := (reflectCols G).finite_setOf_nontrivial_gridHomology ℤ (S'.isSignFunction ℤ)
    (univ.image u'.1) (KnotFloer.exists_mem_image_comp_eq (reflectCols G) u')
  let F := hN.toFinset ∪ hN'.toFinset.map τ.symm.toEmbedding
  rw [KnotFloer.finrank_hatHomology G S u F fun p hp => mem_union_left _ (hN.mem_toFinset.2 hp),
    KnotFloer.finrank_hatHomology (reflectCols G) S' u' (F.map τ.toEmbedding) fun p hp =>
      mem_map_equiv.2 (mem_union_right _ (mem_map_equiv.2 (hN'.mem_toFinset.2
        (by simpa using hp)))),
    filter_map, sum_map]
  refine sum_congr (filter_congr fun p _ => ?_) fun p _ => ?_
  · have hsum : ∑ c, -p.2 (ε.symm c) = -∑ c, p.2 c := by
      rw [sum_neg_distrib, ε.symm.sum_comp p.2]
    change ((-p.1 - (Fintype.card G.Component - 1) : ℤ) : ℚ) +
        ((Fintype.card (reflectCols G).Component : ℚ) - 1) / 2 = d ∧ ∑ c, -p.2 (ε.symm c) = i ↔ _
    rw [← Fintype.card_congr ε, hsum]
    push_cast
    exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  · exact (finrank_gridHomology_int (reflectCols G) S' _ _ _).trans
      ((finrank_gridHomology_image_reflectCols ℚ hε S S' u u' p.1 p.2).trans
        (finrank_gridHomology_int G S _ _ _).symm)

/-- **The hat knot Floer homology of the mirror image.**  For grid diagrams of a link with at least
one component and of its mirror image, the group of the mirror image in Maslov grading `d` and
Alexander grading `i` has the rank of that of the link in the gradings `-d` and `-i`. -/
theorem finrank_hatHomology_sphereMirror
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} (hl : 0 < l)
    {G : Diagram n} {G' : Diagram n'} (h : G.Presents L) (h' : G'.Presents L.sphereMirror)
    (S : SignAssignment n) (S' : SignAssignment n')
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})
    (u' : {u : G'.Component → Fin n' // ∀ c, G'.comp (u c) = c}) (d : ℚ) (i : ℤ) :
    finrank ℤ (KnotFloer.hatHomology G' S' u' d i) =
      finrank ℤ (KnotFloer.hatHomology G S u (-d) (-i)) := by
  obtain ⟨start, -⟩ := Diagram.presents_iff_exists_presentsAt.1 h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := (start ⟨0, hl⟩).isLt; omega⟩
  let u₁ : {u : (reflectCols G).Component → Fin (m + 1) // ∀ c, (reflectCols G).comp (u c) = c} :=
    ⟨fun c => c.out, fun c => c.out_eq⟩
  obtain ⟨e⟩ := KnotFloer.nonempty_hatHomology_addEquiv_of_presents L.sphereMirror G'
    (reflectCols G) h' (presents_reflectCols h) S' (reflectSignAssignment S) u' u₁ d i
  rw [e.toIntLinearEquiv.finrank_eq]
  exact finrank_hatHomology_reflectCols G S _ u u₁ d i

end Link

end Supplements.KnotFloer
