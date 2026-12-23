/-
The orientations of the five tetrahedra of the boundary of the 4-simplex.
-/
import Canon.Lemmas.SpineCalculus.Pentachoron.Sphere
import Canon.Lemmas.SpineCalculus.DoubledSphereOrientation
import Canon.Lemmas.SingularHomology.AffineRelative

/-!
# The signs of the tetrahedra of the boundary of the 4-simplex

The affine 4-simplex on the four vertices and the barycentre of a tetrahedron has as boundary the
alternating sum of the tetrahedron and the four small ones, so at the barycentre of the small
tetrahedron `i` the class of the big one is `(-1) ^ (i + 1)` times that of the small one.  Hence
for either orientation of the sphere the five tetrahedra, with their vertices in increasing
order, are positive on one parity of the omitted vertex and negative on the other.

## Main results

* `SpineCalculus.Pentachoron.ofSimplex_tetSimplex`: the class of a tetrahedron at its centre.
* `SpineCalculus.Pentachoron.tetSimplex_eq_iff`: its sign for an orientation.
-/

noncomputable section

open AlgebraicTopology Set TuraevViro QuantumHyperbolic Finsupp
open TupleComplex (Chain bdry bdry_single)

namespace SpineCalculus.Pentachoron

open DoubledSphere (S3 cell south fundamentalFamily AgreesAtSouth barycenter_val)

/-- A tetrahedron of the boundary of the 4-simplex as a singular simplex. -/
def tetSimplex (i : Fin 5) : C(stdSimplex ℝ (Fin 4), S3) := ⟨toSphere i, continuous_toSphere i⟩

/-- The centre of the tetrahedron `i` in the sphere. -/
def centre (i : Fin 5) : S3 := toSphere i stdSimplex.barycenter

/-- A tetrahedron meets the centre of no other. -/
theorem toSphere_ne_centre {i j : Fin 5} (h : j ≠ i) (x : stdSimplex ℝ (Fin 4)) :
    toSphere j x ≠ centre i := fun e => by
  have hw := congrFun (toSphere_eq_iff.1 e) j
  rw [weights_self, ← apply_place i _ h, barycenter_val] at hw
  norm_num at hw

/-- The tetrahedron `4` is not coned. -/
theorem coned_last (x : stdSimplex ℝ (Fin 4)) : coned 4 x = x :=
  Subtype.ext (funext fun a : Fin 4 => by
    rw [coned_apply, weights_self, show a.castSucc = (4 : Fin 5).succAbove a from
      (Fin.succAbove_last_apply a).symm, weights_succAbove]
    norm_num)

/-- The tetrahedron `4` is the first of the doubled tetrahedron. -/
theorem toSphere_last (x : stdSimplex ℝ (Fin 4)) :
    toSphere 4 x = DoubledSphere.toSphere false x := by
  rw [toSphere, coned_last]
  rfl

/-- The four vertices of a tetrahedron and its barycentre. -/
def verts : Fin 5 → stdSimplex ℝ (Fin 4) :=
  Fin.lastCases stdSimplex.barycenter fun a => ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩

/-- The fifth point is the barycentre. -/
theorem verts_four : verts 4 = stdSimplex.barycenter := Fin.lastCases_last (n := 4) ..

/-- The affine simplex on four of the five points is the coned tetrahedron. -/
theorem affineSimplex_verts (i : Fin 5) (x : stdSimplex ℝ (Fin 4)) :
    affineSimplex (convex_stdSimplex ℝ (Fin 4)) (verts ∘ i.succAbove) x = coned i x := by
  refine Subtype.ext (funext fun a => ?_)
  rw [affineSimplex_apply_coe, Finset.sum_apply, coned_apply]
  have h : ∑ k, x.1 k * (verts (i.succAbove k)).1 a = ∑ v, weights i x v * (verts v).1 a := by
    rw [Fin.sum_univ_succAbove _ i, weights_self, zero_mul, zero_add]
    simp only [weights_succAbove]
  refine h.trans ?_
  rw [Fin.sum_univ_castSucc, show (Fin.last 4) = (4 : Fin 5) from rfl, verts_four, barycenter_val,
    Finset.sum_eq_single a (fun b _ hb => by simp [verts, hb.symm]) (by simp),
    mul_one_div]
  simp [verts]

/-- A small tetrahedron as an affine simplex in the coned one. -/
theorem cell_comp_affineSimplex {i : Fin 5} (hi : i ≠ 4) :
    (cell true).comp (affineSimplex (convex_stdSimplex ℝ (Fin 4)) (verts ∘ i.succAbove)) =
      tetSimplex i :=
  ContinuousMap.ext fun x =>
    congrArg₂ DoubledSphere.toSphere (decide_eq_true hi).symm (affineSimplex_verts i x)

/-- The coned tetrahedron as the affine simplex on its four vertices. -/
theorem cell_comp_affineSimplex_four :
    (cell true).comp (affineSimplex (convex_stdSimplex ℝ (Fin 4)) (verts ∘ Fin.succAbove 4)) =
      cell true :=
  ContinuousMap.ext fun x =>
    congrArg (DoubledSphere.toSphere true) ((affineSimplex_verts 4 x).trans (coned_last x))

/-- Off the centre of the tetrahedron `4` the fundamental class is that of the coned
tetrahedron. -/
theorem fundamentalFamily_centre {i : Fin 5} (hi : i ≠ 4) :
    fundamentalFamily (centre i) =
      relativeHomology.ofSimplex ℤ univ ({centre i}ᶜ : Set S3) (subset_univ _) 3 (cell true) := by
  rw [DoubledSphere.fundamentalFamily_eq, DoubledSphere.doubledChain, map_sub,
    DoubledSphere.toRelative_cell_eq_zero _ false
      fun x => toSphere_last x ▸ toSphere_ne_centre hi.symm x,
    sub_zero, relativeHomology.ofSimplex_of_mem ℤ univ _ (subset_univ _) 3 (cell true)
      fun _ => mem_univ _]

/-- The class at its centre of a small tetrahedron is, up to the parity, that of the big one. -/
theorem ofSimplex_cell_true_centre {i : Fin 5} (hi : i ≠ 4) :
    relativeHomology.ofSimplex ℤ univ ({centre i}ᶜ : Set S3) (subset_univ _) 3 (cell true) =
      if Even i.1 then
        -relativeHomology.ofSimplex ℤ univ ({centre i}ᶜ : Set S3) (subset_univ _) 3 (tetSimplex i)
      else
        relativeHomology.ofSimplex ℤ univ ({centre i}ᶜ : Set S3) (subset_univ _) 3
          (tetSimplex i) := by
  set hQ := convex_stdSimplex ℝ (Fin 4)
  let w : Fin 5 → Fin 4 → stdSimplex ℝ (Fin 4) := fun j => verts ∘ j.succAbove
  have hclass : ∀ (j : Fin 5) (s : C(stdSimplex ℝ (Fin 4), S3)),
      (cell true).comp (affineSimplex hQ (w j)) = s →
      relativeHomology.ofAffineChain ℤ hQ univ ({centre i}ᶜ : Set S3) (subset_univ _) (cell true) 3
          (single (w j) 1) =
        relativeHomology.ofSimplex ℤ univ ({centre i}ᶜ : Set S3) (subset_univ _) 3 s := by
    rintro j s rfl
    exact relativeHomology.ofAffineChain_single ℤ hQ (subset_univ _) (fun _ => mem_univ _) (w j)
  rw [← hclass 4 _ cell_comp_affineSimplex_four, ← hclass i _ (cell_comp_affineSimplex hi)]
  set n : ℤ := (-1) ^ i.1 with hn
  have hmem : single (w 4) 1 + single (w i) n ∈
      relAffineBoundaries hQ (cell true) ({centre i}ᶜ : Set S3) 2 := by
    have hb := bdry_mem_relAffineBoundaries (hQ := hQ) (Φ := cell true)
      (B := ({centre i}ᶜ : Set S3)) (k := 2) (single verts 1)
    rw [bdry_single, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _
        (show (4 : Fin 5) ∈ Finset.univ.erase i by simpa using hi.symm)] at hb
    have hthin : ∑ j ∈ ((Finset.univ : Finset (Fin 5)).erase i).erase 4,
        (-1 : ℤ) ^ j.1 • single (w j) (1 : ℤ) ∈
          relAffineBoundaries hQ (cell true) ({centre i}ᶜ : Set S3) 2 := by
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
        (single_mem_relAffineBoundaries (fun x => ?_) 1)
      obtain ⟨hj4, hji⟩ : j ≠ 4 ∧ j ≠ i := by simpa using hj
      exact fun e => toSphere_ne_centre hji x
        ((DFunLike.congr_fun (cell_comp_affineSimplex hj4) x).symm.trans e)
    have h := Submodule.sub_mem _ hb hthin
    rw [← add_assoc, add_sub_cancel_right] at h
    convert h using 1
    simp [w, n, Finsupp.smul_single, add_comm]
  split_ifs with he
  · rw [hn, Even.neg_one_pow he] at hmem
    exact relativeHomology.ofAffineChain_eq_neg_of_add_mem ℤ hQ _ hmem
  · rw [hn, (Nat.not_even_iff_odd.1 he).neg_one_pow, Finsupp.single_neg, ← sub_eq_add_neg] at hmem
    exact relativeHomology.ofAffineChain_eq_of_sub_mem ℤ hQ _ hmem

/-- The class of a tetrahedron at its centre is the fundamental class with the sign
`(-1) ^ (i + 1)`. -/
theorem ofSimplex_tetSimplex (i : Fin 5) :
    relativeHomology.ofSimplex ℤ univ ({centre i}ᶜ : Set S3) (subset_univ _) 3 (tetSimplex i) =
      if Even i.1 then -fundamentalFamily (centre i) else fundamentalFamily (centre i) := by
  rcases eq_or_ne i 4 with rfl | hi
  · rw [if_pos (show Even ((4 : Fin 5) : ℕ) from ⟨2, rfl⟩)]
    have key : ∀ (s : C(stdSimplex ℝ (Fin 4), S3)), s = cell false →
        relativeHomology.ofSimplex ℤ univ ({s stdSimplex.barycenter}ᶜ : Set S3) (subset_univ _) 3
            s = -fundamentalFamily (s stdSimplex.barycenter) := by
      rintro s rfl
      exact (neg_eq_iff_eq_neg.2 DoubledSphere.fundamentalFamily_north).symm
    exact key _ (ContinuousMap.ext fun x => toSphere_last x)
  · rw [fundamentalFamily_centre hi, ofSimplex_cell_true_centre hi]
    split_ifs
    · exact (neg_neg _).symm
    · rfl

/-- For the orientations that do not agree with the frame at the south pole the even tetrahedra
are the positive ones, for the others the odd. -/
theorem tetSimplex_eq_iff (μ : TopManifold.ROrientation ℤ 3 S3) (i : Fin 5) :
    relativeHomology.ofSimplex ℤ univ ({centre i}ᶜ : Set S3) (subset_univ _) 3 (tetSimplex i) =
        (μ.toFun (centre i)).val ↔ (Even i.1 ↔ ¬ AgreesAtSouth μ) := by
  have : PreconnectedSpace S3 := Subtype.preconnectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one).isPreconnected
  have hμ : IsLocallyConsistent ℤ 3 fun x => (μ.toFun x).val := μ.isLocallyConsistent
  have hne := DoubledSphere.neg_val_ne μ (centre i)
  rw [ofSimplex_tetSimplex]
  by_cases hA : AgreesAtSouth μ
  · have e : (μ.toFun (centre i)).val = fundamentalFamily (centre i) :=
      IsLocallyConsistent.eq_of_eq DoubledSphere.exists_chart hμ
        DoubledSphere.isLocallyConsistent_fundamentalFamily (x₀ := south)
        (hA.symm.trans DoubledSphere.fundamentalFamily_south.symm) _
    by_cases he : Even i.1 <;> simp [hA, he, ← e, hne]
  · have e : -(μ.toFun (centre i)).val = fundamentalFamily (centre i) :=
      IsLocallyConsistent.eq_of_eq DoubledSphere.exists_chart hμ.neg
        DoubledSphere.isLocallyConsistent_fundamentalFamily (x₀ := south)
        (((DoubledSphere.not_agrees_iff μ).1 hA).symm.trans
          DoubledSphere.fundamentalFamily_south.symm) _
    by_cases he : Even i.1 <;> simp [hA, he, ← e, hne]

end SpineCalculus.Pentachoron

end
