/-
Paths from the base point adapted to the collar of the seam of a double.
-/
import Canon.Lemmas.FundamentalGroup.CocycleUnion
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Reflection

/-!
# Potentials adapted to the seam

Path classes from the base point to the points of a space make every path a loop, and so give a
cocycle with values in the fundamental group.  For a double whose seam has a collar they can be
chosen so that paths in the folded collar get values in the groups of the seam, conjugated by one
element.

## Main definitions

* `LowDimensionalTopology.conjValue`: the cocycle of a family of path classes from the base point.
* `LowDimensionalTopology.Doubling.side`: a copy that contains a point.
* `LowDimensionalTopology.Doubling.IsFlipCut.seamMap`, `LowDimensionalTopology.Doubling.IsFlipCut.foldPath`.
* `LowDimensionalTopology.Doubling.IsFlipCut.SeamPaths`: adapted path classes.

## Main results

* `LowDimensionalTopology.Doubling.IsFlipCut.copy_fold_collar_mul`: a fibre of the collar stays in a copy.
* `LowDimensionalTopology.Doubling.IsFlipCut.exists_seamPaths`: the adapted paths.
* `LowDimensionalTopology.Doubling.crossing_map_seam`: crossings do not see paths in the seam.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology

section

variable {Z : Type*} [TopologicalSpace Z] {z₀ : Z}

/-- The value of a path: the inverse of the class of the loop that a family of path classes from
the base point makes of it. -/
def conjValue (Q : ∀ z, Quotient z₀ z) :
    ∀ a b : Z, Path a b → FundamentalGroup Z z₀ := fun a b p =>
  (FundamentalGroup.fromPath ((Q a).trans ((qmk p).trans (Q b).symm)))⁻¹

/-- The values form a cocycle. -/
theorem isCocycleOn_conjValue (Q : ∀ z, Quotient z₀ z) (s : Set Z) :
    VanKampen.IsCocycleOn s (conjValue Q) := by
  refine ⟨fun {a b c} p q _ _ => ?_, fun {a b} p q _ _ h => ?_⟩
  · refine Eq.trans ?_ (mul_inv_rev _ _)
    refine congrArg (·⁻¹) ?_
    show _ = FundamentalGroup.fromPath (((Q a).trans ((qmk p).trans (Q b).symm)).trans
      ((Q b).trans ((qmk q).trans (Q c).symm)))
    congr 1
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Q b).symm, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  · have hpq : p.Homotopic q := Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl)
      (h.map ⟨Subtype.val, continuous_subtype_val⟩)
    simp only [conjValue, Path.Homotopic.Quotient.eq.2 hpq]

/-- The reversed path has the inverse value. -/
theorem conjValue_symm (Q : ∀ z, Quotient z₀ z) {a b : Z} (p : Path a b) :
    conjValue Q b a p.symm = (conjValue Q a b p)⁻¹ := by
  rw [conjValue, conjValue, inv_inv]
  refine inv_eq_of_mul_eq_one_right ?_
  show FundamentalGroup.fromPath (((Q a).trans ((qmk p).trans (Q b).symm)).trans
      ((Q b).trans ((qmk p.symm).trans (Q a).symm))) =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.refl _)
  refine congrArg FundamentalGroup.fromPath ?_
  simp only [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Q b).symm, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc (qmk p),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_symm]

/-- With the constant path at the base point a loop there has the inverse of its class. -/
theorem conjValue_loop (Q : ∀ z, Quotient z₀ z)
    (h : Q z₀ = Path.Homotopic.Quotient.refl _) (l : Path z₀ z₀) :
    conjValue Q z₀ z₀ l = (FundamentalGroup.fromPath (qmk l))⁻¹ := by
  rw [conjValue, h, show (Path.Homotopic.Quotient.refl z₀).symm = Path.Homotopic.Quotient.refl z₀
    from congrArg qmk Path.refl_symm, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.refl_trans]

/-- The composite with a homomorphism is a cocycle. -/
theorem IsCocycleOn.map_hom {H H' : Type*} [Group H] [Group H'] {s : Set Z}
    {Φ : ∀ a b : Z, Path a b → H} (h : VanKampen.IsCocycleOn s Φ) (f : H →* H') :
    VanKampen.IsCocycleOn s fun a b p => f (Φ a b p) :=
  ⟨fun p q hp hq => (congrArg f (h.1 p q hp hq)).trans (map_mul f _ _),
    fun p q hp hq hpq => congrArg f (h.2 p q hp hq hpq)⟩

end

namespace Doubling

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] (D : Doubling X M) {a₀ : D.seam}

open Classical in
/-- A copy that contains a point, the first one on the seam. -/
def side (z : M) : Bool :=
  if D.copy false (D.fold z) = z then false else true

/-- The point lies in that copy. -/
theorem copy_side (z : M) : D.copy (D.side z) (D.fold z) = z := by
  unfold side
  split
  · assumption
  · next h =>
    obtain ⟨b, x, rfl⟩ := D.exists_copy z
    cases b
    · exact absurd (by rw [D.fold_copy]) h
    · rw [D.fold_copy]

/-- The flip of a point lies over the same point. -/
theorem eq_or_eq_flip_of_fold_eq {z z' : M} (h : D.fold z = D.fold z') :
    z' = z ∨ z' = D.flip z := by
  obtain ⟨b, x, rfl⟩ := D.exists_copy z
  obtain ⟨b', x', rfl⟩ := D.exists_copy z'
  rw [D.fold_copy, D.fold_copy] at h
  subst h
  rw [D.flip_copy]
  cases b <;> cases b' <;> simp

/-- A path in the seam at the end does not change a crossing. -/
theorem crossing_map_seam {a b : D.seam} (P : Quotient (a₀ : X) (a : X))
    (d : Path a b) :
    D.crossing a₀ (a := b) ((P.trans (qmk (d.map continuous_subtype_val))).map (D.copy false)) =
      D.crossing a₀ (a := a) (P.map (D.copy false)) := by
  induction P using Path.Homotopic.Quotient.ind with | mk P => ?_
  have hflip : D.flipTo a₀ (a := b)
      ((qmk (P.trans (d.map continuous_subtype_val))).map (D.copy false)) =
      (D.flipTo a₀ (a := a) ((qmk P).map (D.copy false))).trans
        (qmk ((d.map continuous_subtype_val).map (D.copy false).continuous)) := by
    simp only [flipTo, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
      ← Path.Homotopic.Quotient.mk_trans]
    refine congrArg qmk (Path.ext (funext fun t => ?_))
    simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply]
    split_ifs
    · rfl
    · exact D.flip_seam _
  rw [← Path.Homotopic.Quotient.mk_trans, crossing, hflip, crossing]
  refine congrArg FundamentalGroup.fromPath ?_
  simp only [← Path.Homotopic.Quotient.mk_map]
  rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans,
    Canon.quotient_trans_symm, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (qmk _) (Quotient.symm _),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

variable {D} {C : Canon.TwoSidedCut M} (hC : D.IsFlipCut a₀ C)

include hC

/-- A point of the collared set folds into the seam. -/
theorem IsFlipCut.fold_mem_seam (s : C.surface) : D.fold s ∈ D.seam := by
  obtain ⟨x, hx, he⟩ : (s : M) ∈ D.copy false '' D.seam := hC.surface_eq ▸ s.2
  rw [← he, D.fold_copy]
  exact hx

/-- The seam point of a point of the collared set. -/
def IsFlipCut.seamMap : C(C.surface, D.seam) :=
  ⟨fun s => ⟨D.fold s, hC.fold_mem_seam s⟩, by fun_prop⟩

/-- A point of the collared set is the copy of its seam point. -/
theorem IsFlipCut.copy_seamMap (s : C.surface) (b : Bool) : D.copy b (hC.seamMap s) = s := by
  obtain ⟨x, hx, he⟩ : (s : M) ∈ D.copy false '' D.seam := hC.surface_eq ▸ s.2
  show D.copy b (D.fold s) = s
  rw [← he, D.fold_copy, D.copy_seam hx]

/-- The fold of a fibre of the collar, from the seam. -/
def IsFlipCut.foldPath (s : C.surface) (u : ℝ) :
    Path (hC.seamMap s : X) (D.fold (C.collar (s, u))) :=
  ((C.fibrePath s 0 u).map D.fold.continuous).cast
    (congrArg D.fold (C.collar_zero s)).symm rfl

/-- Opposite fibres fold to one path. -/
theorem IsFlipCut.foldPath_neg (s : C.surface) (u : ℝ) :
    hC.foldPath s (-u) =
      (hC.foldPath s u).cast rfl (by rw [← hC.flip_collar, D.fold_flip]) := by
  refine Path.ext (funext fun t => ?_)
  show D.fold (C.collar (s, AffineMap.lineMap 0 (-u) (t : ℝ))) =
    D.fold (C.collar (s, AffineMap.lineMap 0 u (t : ℝ)))
  rw [show AffineMap.lineMap 0 (-u) (t : ℝ) = -AffineMap.lineMap 0 u (t : ℝ) by
    simp [AffineMap.lineMap_apply_ring'], ← hC.flip_collar, D.fold_flip]

variable [T2Space M]

/-- The fibre from the set to a point of a copy stays in that copy. -/
theorem IsFlipCut.copy_fold_collar_mul {s : C.surface} {u : ℝ} {b : Bool}
    (hu : D.copy b (D.fold (C.collar (s, u))) = C.collar (s, u)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    D.copy b (D.fold (C.collar (s, t * u))) = C.collar (s, t * u) := by
  have hon : ∀ w : ℝ, w = 0 → D.copy b (D.fold (C.collar (s, w))) = C.collar (s, w) := fun w h => by
    rw [h, C.collar_zero]
    exact hC.copy_seamMap s b
  rcases eq_or_ne u 0 with h0 | h0
  · exact hon _ (by rw [h0, mul_zero])
  rcases eq_or_lt_of_le ht.1 with h | hpos
  · exact hon _ (by rw [← h, zero_mul])
  by_contra hne
  let f : ℝ → M := fun τ => C.collar (s, τ * u)
  have hf : Continuous f := C.isOpenEmbedding.continuous.comp (by fun_prop)
  have hclosed : ∀ b', IsClosed {τ | D.copy b' (D.fold (f τ)) = f τ} := fun b' =>
    isClosed_eq ((D.copy b').continuous.comp (D.fold.continuous.comp hf)) hf
  have hcover : Icc t 1 ⊆
      {τ | D.copy b (D.fold (f τ)) = f τ} ∪ {τ | D.copy (!b) (D.fold (f τ)) = f τ} := by
    intro τ _
    obtain ⟨b', x, hx⟩ := D.exists_copy (f τ)
    have : D.copy b' (D.fold (f τ)) = f τ := by rw [← hx, D.fold_copy]
    cases b <;> cases b' <;> first | exact .inl this | exact .inr this
  obtain ⟨τ, hτ, h1, h2⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc _ _ (hclosed b)
    (hclosed (!b)) hcover ⟨1, right_mem_Icc.2 ht.2, by simpa [f] using hu⟩
    ⟨t, left_mem_Icc.2 ht.2, by
      rcases hcover (left_mem_Icc.2 ht.2) with h | h
      exacts [absurd h hne, h]⟩
  -- a point of both copies lies on the seam
  have hmem : f τ ∈ C.surface := by
    rw [hC.surface_eq]
    refine ⟨D.fold (f τ), (D.copy_eq_iff _).1 ?_, ?_⟩
    · change D.copy b (D.fold (f τ)) = f τ at h1
      change D.copy (!b) (D.fold (f τ)) = f τ at h2
      cases b
      exacts [h1.trans h2.symm, h2.trans h1.symm]
    · cases b
      exacts [h1, h2]
  exact mul_ne_zero (hpos.trans_le hτ.1).ne' h0 (C.collar_mem_surface_iff.1 hmem)

/-- The fibre to a point of a copy is the copy of its fold. -/
theorem IsFlipCut.map_copy_foldPath {s : C.surface} {u : ℝ} {b : Bool}
    (hu : D.copy b (D.fold (C.collar (s, u))) = C.collar (s, u)) :
    ((qmk (hC.foldPath s u)).map (D.copy b)).cast (hC.copy_seamMap s b).symm hu.symm =
      C.out s u := by
  rw [C.out_eq, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  refine congrArg qmk (Path.ext (funext fun t => ?_))
  show D.copy b (D.fold (C.collar (s, AffineMap.lineMap 0 u (t : ℝ)))) =
    C.collar (s, AffineMap.lineMap 0 u (t : ℝ))
  rw [show AffineMap.lineMap 0 u (t : ℝ) = (t : ℝ) * u by simp [AffineMap.lineMap_apply_ring']]
  exact hC.copy_fold_collar_mul hu t.2

omit [T2Space M] in
/-- A path in the folded collar is carried by the seam. -/
theorem IsFlipCut.foldPath_trans {s s' : C.surface} {u u' : ℝ} (Γ : Path (s, u) (s', u')) :
    (qmk (hC.foldPath s u)).trans
        (qmk ((Γ.map C.isOpenEmbedding.continuous).map D.fold.continuous)) =
      (qmk (((Γ.map continuous_fst).map hC.seamMap.continuous).map
        continuous_subtype_val)).trans (qmk (hC.foldPath s' u')) := by
  have h := congrArg (fun q => q.map D.fold) (C.out_trans_collar Γ)
  simp only [C.out_eq, Canon.quotient_map_trans, ← Path.Homotopic.Quotient.mk_map] at h
  exact h

variable {ι : Type*} (a : ι → D.seam) (γ : ∀ j, Path (a j : X) (a₀ : X))

/-- Path classes from the base point that are adapted to the collar. -/
structure IsFlipCut.SeamPaths where
  /-- The class to a point. -/
  path : ∀ x : X, Quotient (a₀ : X) x
  /-- The loop by which all classes start. -/
  conj : Quotient (a₀ : X) (a₀ : X)
  /-- The chosen point of a point of the folded collar. -/
  index : X → ι
  /-- The class to the base point is constant. -/
  path_base : path a₀ = Path.Homotopic.Quotient.refl _
  /-- A class into the folded collar runs through the chosen point of its component. -/
  path_fold : ∀ (s : C.surface) (u : ℝ) (j : ι), Joined (a j) (hC.seamMap s) →
    index (D.fold (C.collar (s, u))) = j ∧
      ∃ d : Path (a j) (hC.seamMap s),
        path (D.fold (C.collar (s, u))) =
          (conj.trans ((qmk (γ j)).symm.trans (qmk (d.map continuous_subtype_val)))).trans
            (qmk (hC.foldPath s u))

omit [T2Space M] in
/-- **Adapted paths exist.** -/
theorem IsFlipCut.exists_seamPaths [PathConnectedSpace X]
    (ha : ∀ s : D.seam, ∃! j, Joined (a j) s) : Nonempty (hC.SeamPaths a γ) := by
  classical
  choose idx hidx huniq using ha
  let q : ∀ s : C.surface, Quotient (a₀ : X) (hC.seamMap s : X) := fun s =>
    (qmk (γ (idx (hC.seamMap s)))).symm.trans
      (qmk ((hidx (hC.seamMap s)).somePath.map continuous_subtype_val))
  let Q₀ : ∀ x : X, Quotient (a₀ : X) x := fun x =>
    if h : ∃ p : C.surface × ℝ, D.fold (C.collar p) = x then
      ((q h.choose.1).trans (qmk (hC.foldPath h.choose.1 h.choose.2))).cast rfl h.choose_spec.symm
    else qmk (PathConnectedSpace.somePath _ _)
  have hQ₀ : ∀ s u, Q₀ (D.fold (C.collar (s, u))) = (q s).trans (qmk (hC.foldPath s u)) := by
    intro s u
    have h : ∃ p : C.surface × ℝ, D.fold (C.collar p) = D.fold (C.collar (s, u)) := ⟨_, rfl⟩
    simp only [Q₀, dif_pos h]
    have key : ∀ (p : C.surface × ℝ) (hp : D.fold (C.collar p) = D.fold (C.collar (s, u))),
        ((q p.1).trans (qmk (hC.foldPath p.1 p.2))).cast rfl hp.symm =
          (q s).trans (qmk (hC.foldPath s u)) := by
      rintro ⟨s', u'⟩ hp
      rcases D.eq_or_eq_flip_of_fold_eq hp.symm with he | he
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (C.isOpenEmbedding.injective he)
        exact Path.Homotopic.Quotient.cast_rfl_rfl _
      · rw [hC.flip_collar] at he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (C.isOpenEmbedding.injective he)
        rw [trans_cast rfl rfl hp.symm, hC.foldPath_neg, Path.Homotopic.Quotient.cast_rfl_rfl,
          Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.cast_cast,
          Path.Homotopic.Quotient.cast_rfl_rfl]
    exact key h.choose h.choose_spec
  let J : X → ι := fun x =>
    if h : ∃ p : C.surface × ℝ, D.fold (C.collar p) = x then idx (hC.seamMap h.choose.1)
    else idx a₀
  refine ⟨⟨fun x => (Q₀ a₀).symm.trans (Q₀ x), (Q₀ a₀).symm, J,
    Path.Homotopic.Quotient.symm_trans _, fun s u j hj => ?_⟩⟩
  obtain rfl := huniq _ _ hj
  refine ⟨?_, (hidx (hC.seamMap s)).somePath, ?_⟩
  · have h : ∃ p : C.surface × ℝ, D.fold (C.collar p) = D.fold (C.collar (s, u)) := ⟨_, rfl⟩
    simp only [J, dif_pos h]
    rcases D.eq_or_eq_flip_of_fold_eq h.choose_spec.symm with he | he
    · rw [C.isOpenEmbedding.injective he]
    · rw [hC.flip_collar] at he
      rw [C.isOpenEmbedding.injective he]
  simp only [hQ₀, q, Path.Homotopic.Quotient.trans_assoc]

end Doubling

end LowDimensionalTopology

end
