/-
An isotopy of finitely many pieces made into one family of maps of the plane.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.PointPaths
import Canon.Lemmas.RibbonGraph.Surface.FigureEq

/-!
# Isotopies of pieces

Finitely many families of maps of the plane, each an isotopy of the open unit square, with
pairwise disjoint images of the square at every time, make one isotopy of a row of shifted open
squares, one for each family.

## Main definitions

* `RibbonGraphB.pieceDomain`: the shifted squares.
* `RibbonGraphB.piecesMap`: the one family.

## Main statements

* `RibbonGraphB.injOn_piecesMap_iff`: it embeds the row exactly when the pieces are embedded and
  disjoint.
* `RibbonGraphB.isEmbeddingIsotopy_piecesMap`: it is an isotopy.
-/

open Set Bundle TopologicalSpace Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace RibbonGraphB

/-- The plane shifted back by `3 * i` along the first coordinate. -/
def pieceShift (i : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - 3 * i, p.2)

/-- The plane shifted by `3 * i` along the first coordinate. -/
def pieceUnshift (i : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + 3 * i, p.2)

@[simp]
theorem pieceShift_pieceUnshift (i : ℕ) (p : ℝ × ℝ) : pieceShift i (pieceUnshift i p) = p :=
  Prod.ext (add_sub_cancel_right _ _) rfl

theorem hasFDerivAt_pieceShift (i : ℕ) (p : ℝ × ℝ) :
    HasFDerivAt (pieceShift i) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
  ((hasFDerivAt_id p).sub_const ((3 * (i : ℝ), 0) : ℝ × ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => Prod.ext rfl (sub_zero _).symm)

/-- The square of the `i`th piece. -/
def pieceOpens (i : ℕ) : Opens (ℝ × ℝ) :=
  ⟨pieceShift i ⁻¹' openSquare, isOpen_openSquare.preimage
    (Differentiable.continuous fun p => (hasFDerivAt_pieceShift i p).differentiableAt)⟩

/-- The squares of `n` pieces. -/
def pieceDomain (n : ℕ) : Opens (ℝ × ℝ) :=
  ⟨⋃ i : Fin n, (pieceOpens i : Set (ℝ × ℝ)), isOpen_iUnion fun i : Fin n => (pieceOpens i).2⟩

theorem pieceOpens_le_domain {n : ℕ} (i : Fin n) : pieceOpens i ≤ pieceDomain n := fun p hp =>
  show p ∈ ⋃ i : Fin n, (pieceOpens i : Set (ℝ × ℝ)) from mem_iUnion.2 ⟨i, hp⟩

theorem exists_mem_pieceOpens {n : ℕ} {p : ℝ × ℝ} (hp : p ∈ pieceDomain n) :
    ∃ i : Fin n, p ∈ pieceOpens i :=
  mem_iUnion.1 (show p ∈ ⋃ i : Fin n, (pieceOpens i : Set (ℝ × ℝ)) from hp)

theorem pieceUnshift_mem (i : ℕ) {p : ℝ × ℝ} (hp : p ∈ openSquareOpens) :
    pieceUnshift i p ∈ pieceOpens i :=
  show pieceShift i (pieceUnshift i p) ∈ openSquare from (pieceShift_pieceUnshift i p).symm ▸ hp

/-- Different pieces are disjoint. -/
theorem pairwise_disjoint_pieceOpens (n : ℕ) : Pairwise fun i j : Fin n =>
    Disjoint (pieceOpens i : Set (ℝ × ℝ)) (pieceOpens j) := by
  refine fun i j hij => disjoint_left.2 fun p hi hj => hij (Fin.ext ?_)
  obtain ⟨hi', -⟩ : pieceShift i p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := hi
  obtain ⟨hj', -⟩ : pieceShift j p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := hj
  simp only [pieceShift, mem_Ioo] at hi' hj'
  have h1 : ((i : ℕ) : ℝ) < (j : ℕ) + 1 := by linarith
  have h2 : ((j : ℕ) : ℝ) < (i : ℕ) + 1 := by linarith
  have h1' : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast h1
  have h2' : (j : ℕ) < (i : ℕ) + 1 := by exact_mod_cast h2
  omega

variable {n : ℕ} (η : Fin n → ℝ → ℝ × ℝ → ℝ × ℝ)

/-- The families `η i` of maps of the plane as one family, on the row of the shifted squares: on the
square of the piece `i` it is `η i t`, read at the point shifted back to the unit square.  The
values are not shifted: all pieces lie in one plane, each where its own family takes the unit
square, and two pieces with the same family lie on each other
(`RibbonGraphB.injOn_piecesMap_iff`). -/
def piecesMap (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ∑ i : Fin n, boxCutoff (p.1 - 3 * ((i : ℕ) : ℝ) - 1 / 2) • η i t (pieceShift i p)

variable {η}

/-- On the square of a piece the family is that of the piece. -/
theorem piecesMap_eq (t : ℝ) {p : ℝ × ℝ} {i : Fin n} (hp : p ∈ pieceOpens i) :
    piecesMap η t p = η i t (pieceShift i p) := by
  obtain ⟨⟨h0, h1⟩, -⟩ : pieceShift i p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := hp
  simp only [pieceShift] at h0 h1
  simp only [piecesMap]
  rw [Finset.sum_eq_single i (fun j _ hji => ?_) (by simp),
    boxCutoff_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩), one_smul]
  rw [boxCutoff_of_le_abs, zero_smul]
  rcases Nat.lt_or_gt_of_ne fun h => hji (Fin.ext h) with h | h
  · have h' : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)
  · have h' : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
    exact le_trans (by linarith) (neg_le_abs _)

/-- At the time `t` the row of squares is embedded exactly when each piece is and different pieces
are disjoint. -/
theorem injOn_piecesMap_iff {t : ℝ} : InjOn (piecesMap η t) (pieceDomain n) ↔
    (∀ i, InjOn (η i t) openSquare) ∧
      Pairwise fun i j => Disjoint (η i t '' openSquare) (η j t '' openSquare) := by
  have hval (i : Fin n) {q : ℝ × ℝ} (hq : q ∈ openSquare) :
      piecesMap η t (pieceUnshift i q) = η i t q := by
    rw [piecesMap_eq t (pieceUnshift_mem i hq), pieceShift_pieceUnshift]
  constructor
  · refine fun h => ⟨fun i q hq q' hq' e => ?_, fun i j hij => disjoint_left.2 ?_⟩
    · have := h (pieceOpens_le_domain i (pieceUnshift_mem i hq))
        (pieceOpens_le_domain i (pieceUnshift_mem i hq'))
        ((hval i hq).trans (e.trans (hval i hq').symm))
      rw [← pieceShift_pieceUnshift i q, this, pieceShift_pieceUnshift]
    · rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
      have := h (pieceOpens_le_domain i (pieceUnshift_mem i hq))
        (pieceOpens_le_domain j (pieceUnshift_mem j hq'))
        ((hval i hq).trans (e.symm.trans (hval j hq').symm))
      exact disjoint_left.1 (pairwise_disjoint_pieceOpens n hij) (pieceUnshift_mem i hq)
        (this ▸ pieceUnshift_mem j hq')
  · rintro ⟨hinj, hdisj⟩ p hp q hq h
    obtain ⟨i, hi⟩ := exists_mem_pieceOpens hp
    obtain ⟨j, hj⟩ := exists_mem_pieceOpens hq
    rw [piecesMap_eq t hi, piecesMap_eq t hj] at h
    by_cases hij : i = j
    · subst hij
      have h' : pieceShift i p = pieceShift i q := hinj i hi hj h
      simp only [pieceShift, Prod.mk.injEq, sub_left_inj] at h'
      exact Prod.ext h'.1 h'.2
    · exact absurd h fun e => disjoint_left.1 (hdisj hij) (mem_image_of_mem _ hi)
        (e ▸ mem_image_of_mem _ hj)

theorem piecesMap_eventuallyEq (t : ℝ) {p : ℝ × ℝ} {i : Fin n} (hp : p ∈ pieceOpens i) :
    piecesMap η t =ᶠ[𝓝 p] η i t ∘ pieceShift i :=
  Filter.eventually_of_mem ((pieceOpens i).2.mem_nhds hp) fun _ hq => piecesMap_eq t hq

/-- The differential on the square of a piece. -/
theorem mfderiv_piecesMap (hη : ∀ i, ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => η i z.1 z.2) (t : ℝ)
    {p : ℝ × ℝ} {i : Fin n} (hp : p ∈ pieceOpens i) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (piecesMap η t) p : ℝ × ℝ →L[ℝ] ℝ × ℝ) =
      fderiv ℝ (η i t) (pieceShift i p) := by
  rw [(piecesMap_eventuallyEq t hp).mfderiv_eq, mfderiv_eq_fderiv]
  refine HasFDerivAt.fderiv ?_
  have hd : DifferentiableAt ℝ (η i t) (pieceShift i p) :=
    ((hη i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
  exact (hd.hasFDerivAt.comp p (hasFDerivAt_pieceShift i p)).congr_fderiv
    (ContinuousLinearMap.comp_id _)

/-- **The pieces move by one isotopy.** -/
theorem isEmbeddingIsotopy_piecesMap {V : Opens (ℝ × ℝ)}
    (hη : ∀ i, ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => η i z.1 z.2)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, MapsTo (η i t) openSquare V)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, InjOn (η i t) openSquare)
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ q ∈ openSquare, 0 < (fderiv ℝ (η i t) q).det)
    (hdisj : ∀ t ∈ Icc (0 : ℝ) 1, Pairwise fun i j =>
      Disjoint (η i t '' openSquare) (η j t '' openSquare)) :
    IsEmbeddingIsotopy (piecesMap η) (pieceDomain n) V where
  contMDiff := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine (ContDiff.sum fun i _ => ?_).contMDiff
    refine (contDiff_boxCutoff.comp (by fun_prop)).smul ?_
    exact (hη i).comp (f := fun y : ℝ × ℝ × ℝ => (y.1, (y.2.1 - 3 * ((i : ℕ) : ℝ), y.2.2)))
      (by fun_prop)
  mapsTo t ht p hp := by
    obtain ⟨i, hi⟩ := exists_mem_pieceOpens hp
    rw [piecesMap_eq t hi]
    exact hV t ht i hi
  injOn t ht := injOn_piecesMap_iff.2 ⟨hinj t ht, hdisj t ht⟩
  det_pos t ht p hp := by
    obtain ⟨i, hi⟩ := exists_mem_pieceOpens hp
    exact lt_of_lt_of_eq (hdet t ht i _ hi)
      (congrArg ContinuousLinearMap.det (mfderiv_piecesMap hη t hi)).symm

end RibbonGraphB

end
