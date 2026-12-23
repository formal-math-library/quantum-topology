/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.BaryGerm
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Skein.Wall.Ends
import Canon.Lemmas.Surface.IdealTriangulation.SmoothInverse

/-!
# Germs of tangles and germs in barycentric coordinates

A surface with triangle coordinates (`Skein.IsTrianglePlane par pl`) is the plane triangle
without its vertices, and a point of the thickened surface is given by its barycentric
coordinates and its height (`Skein.baryCo pl`, with inverse `Skein.baryUnco par` over the ideal
triangle).  This file is the dictionary between the germs of the arcs of a tangle of such a
surface (`Skein.KRel.IsTangleGerm`) and germs of arcs in barycentric coordinates
(`Skein.IsBaryGerm`).

## Main definitions

* `Skein.baryCores pl c`: the cores of the closed bands `c i`, in barycentric coordinates.

## Main results

* `Skein.baryUnco_baryCo`, `Skein.baryCo_baryUnco`: the two coordinate maps are inverse to each
  other, the second over the ideal triangle.
* `Skein.isClosed_baryCores`: the cores of germs of closed bands form a closed set.
* `Skein.KRel.IsTangleGerm.exists_isBaryGerm`: the arcs of a germ of a tangle are, on the strip
  over `[0, 1]`, given by a germ of arcs in barycentric coordinates.
* `Skein.IsBaryGerm.isTangleGerm`: a germ of arcs in barycentric coordinates off the cores of
  germs of closed bands gives, with these bands, a germ of a tangle.
* `Skein.IsBaryGermFamily.isTangleGermFamily`: a smooth family of germs in barycentric
  coordinates gives a smooth family of germs of tangles, the time being slowed down by the
  smooth step so that the family is defined for all times.
-/

open scoped Manifold ContDiff
open Set

universe u

noncomputable section

namespace Surface

/-- The affine parametrisation of the plane of barycentric coordinates is smooth. -/
theorem contDiff_planeToTriangle : ContDiff ℝ ∞ planeToTriangle := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · change ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => 1 - p 0 - p 1
    fun_prop
  · change ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => p 0
    fun_prop
  · change ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => p 1
    fun_prop

/-- The plane coordinates of a point given by barycentric coordinates are smooth. -/
theorem contDiff_triangleToPlane : ContDiff ℝ ∞ triangleToPlane := by
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ fun x : Fin 3 → ℝ => x 1
    fun_prop
  · change ContDiff ℝ ∞ fun x : Fin 3 → ℝ => x 2
    fun_prop

end Surface

namespace Skein

open KRel Surface

variable {n m : ℕ} {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {par : EuclideanSpace ℝ (Fin 2) → S} {pl : S → EuclideanSpace ℝ (Fin 2)}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-! ### The two coordinate maps -/

/-- The point with the barycentric coordinates and the height of a point of the thickened
surface is this point. -/
theorem baryUnco_baryCo (hP : IsTrianglePlane par pl) (q : S × ℝ) :
    baryUnco par (baryCo pl q) = q := by
  simp only [baryUnco, baryCo]
  rw [triangleToPlane_planeToTriangle, hP.coords.par_pl]

/-- The barycentric coordinates of a point of the thickened surface lie in the ideal triangle. -/
theorem baryCo_fst_mem (hP : IsTrianglePlane par pl) (q : S × ℝ) :
    (baryCo pl q).1 ∈ idealTriangle :=
  hP.coords.pl_mem q.1

/-- Over the ideal triangle, the barycentric coordinates and the height of the point with given
coordinates and height are the given ones. -/
theorem baryCo_baryUnco (hP : IsTrianglePlane par pl) {y : (Fin 3 → ℝ) × ℝ}
    (hy : y.1 ∈ idealTriangle) : baryCo pl (baryUnco par y) = y := by
  have hD : triangleToPlane y.1 ∈ planeToTriangle ⁻¹' idealTriangle := by
    rw [mem_preimage, planeToTriangle_triangleToPlane hy]
    exact hy
  simp only [baryUnco, baryCo]
  rw [hP.coords.pl_par _ hD, planeToTriangle_triangleToPlane hy]

/-- A point of the thickened surface is a boundary point exactly when one of its barycentric
coordinates is not positive. -/
theorem baryCo_pos_iff (hP : IsTrianglePlane par pl) (q : S × ℝ) :
    (∀ i, 0 < (baryCo pl q).1 i) ↔ q ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
  rw [mem_boundary_prod_iff, hP.coords.mem_boundary_iff, not_not]
  rfl

/-- The barycentric coordinates and the height are smooth functions on the thickened surface. -/
theorem contMDiff_baryCo (hP : IsTrianglePlane par pl) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) ∞ (baryCo pl) := by
  have h1 : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun q : S × ℝ => planeToTriangle (pl q.1) :=
    contDiff_planeToTriangle.contMDiff.comp (hP.coords.contMDiff_pl.comp contMDiff_fst)
  have h2 : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun q : S × ℝ => q.2 := contMDiff_snd
  exact h1.prodMk_space h2

/-- The barycentric coordinates and the height are continuous on the thickened surface. -/
theorem continuous_baryCo (hP : IsTrianglePlane par pl) : Continuous (baryCo pl) :=
  (continuous_planeToTriangle.comp (hP.coords.contMDiff_pl.continuous.comp continuous_fst)).prodMk
    continuous_snd

/-- The differential of the barycentric coordinates and the height is injective at every point
of the thickened surface. -/
theorem injective_mfderiv_baryCo [IsManifold (𝓡∂ 2) ∞ S] (hP : IsTrianglePlane par pl)
    (q : S × ℝ) :
    Function.Injective
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) (baryCo pl) q) := by
  have hco : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) (baryCo pl) q :=
    (contMDiff_baryCo hP q).mdifferentiableAt (by simp)
  have hg₁ : MDifferentiableAt 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y : (Fin 3 → ℝ) × ℝ => triangleToPlane y.1) (baryCo pl q) :=
    ((contDiff_triangleToPlane.comp contDiff_fst).contMDiff _).mdifferentiableAt (by simp)
  have hg₂ : MDifferentiableAt 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, ℝ)
      (fun y : (Fin 3 → ℝ) × ℝ => y.2) (baryCo pl q) :=
    ((contDiff_snd (n := ∞)).contMDiff _).mdifferentiableAt (by simp)
  have e₁ : (fun y : (Fin 3 → ℝ) × ℝ => triangleToPlane y.1) ∘ baryCo pl = pl ∘ Prod.fst := by
    funext q'
    simp [baryCo, triangleToPlane_planeToTriangle]
  have e₂ : (fun y : (Fin 3 → ℝ) × ℝ => y.2) ∘ baryCo pl = Prod.snd := rfl
  have hpl : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) pl q.1 :=
    (hP.coords.contMDiff_pl q.1).mdifferentiableAt (by simp)
  have hfst : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) (Prod.fst : S × ℝ → S) q :=
    mdifferentiableAt_fst
  have k₁ := mfderiv_comp q hg₁ hco
  have k₂ := mfderiv_comp q hg₂ hco
  rw [e₁, mfderiv_comp q hpl hfst, mfderiv_fst] at k₁
  rw [e₂, mfderiv_snd] at k₂
  intro v w hvw
  have a₁ : mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) pl q.1
        (v : EuclideanSpace ℝ (Fin 2) × ℝ).1 =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) pl q.1
        (w : EuclideanSpace ℝ (Fin 2) × ℝ).1 :=
    (DFunLike.congr_fun k₁ v).trans ((congrArg _ hvw).trans (DFunLike.congr_fun k₁ w).symm)
  have a₂ : (v : EuclideanSpace ℝ (Fin 2) × ℝ).2 = (w : EuclideanSpace ℝ (Fin 2) × ℝ).2 :=
    (DFunLike.congr_fun k₂ v).trans ((congrArg _ hvw).trans (DFunLike.congr_fun k₂ w).symm)
  exact Prod.ext (hP.coords.injective_mfderiv_pl q.1 a₁) a₂

/-! ### The cores of the closed bands -/

/-- The cores of the closed bands `c i`, in barycentric coordinates. -/
def baryCores (pl : S → EuclideanSpace ℝ (Fin 2)) (c : Fin n → ℝ × ℝ → S × ℝ) :
    Set ((Fin 3 → ℝ) × ℝ) :=
  baryCo pl '' ⋃ i, range fun s => c i (s, 0)

/-- The cores of germs of closed bands form a closed set of the coordinate space. -/
theorem isClosed_baryCores (hP : IsTrianglePlane par pl)
    (hc : IsBandGerm ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c) : IsClosed (baryCores pl c) := by
  have hper : ∀ i, Function.Periodic (fun s : ℝ => c i (s, 0)) 1 := fun i s => hc.2.1 i s 0
  have hcont : ∀ i, Continuous fun s : ℝ => c i (s, 0) := fun i =>
    (hc.1 i).continuous.comp (by fun_prop)
  have hcomp : IsCompact (⋃ i, range fun s => c i (s, 0)) := by
    refine isCompact_iUnion fun i => ?_
    rw [← (hper i).image_Icc zero_lt_one 0]
    exact isCompact_Icc.image (hcont i)
  exact (hcomp.image (continuous_baryCo hP)).isClosed

/-! ### From germs of tangles to germs in barycentric coordinates -/

/-- **A germ of a tangle in barycentric coordinates.**  The arcs of a germ of a tangle of a
surface with triangle coordinates are, on the strip over `[0, 1]`, given by a germ of arcs in
barycentric coordinates, off the cores of the closed bands. -/
theorem KRel.IsTangleGerm.exists_isBaryGerm [IsManifold (𝓡∂ 2) ∞ S]
    (hP : IsTrianglePlane par pl) (hg : IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) :
    ∃ β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ, IsBaryGerm (baryCores pl c) β ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, a j (t, s) = baryUnco par (β j (t, s)) := by
  set strip : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hstrip
  have hud : UniqueDiffOn ℝ strip := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  -- in coordinates the arcs are smooth on the strip, and Seeley's theorem extends them
  have hsm : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => baryCo pl (a j p)) strip := fun j =>
    contMDiffOn_iff_contDiffOn.1 ((contMDiff_baryCo hP).comp_contMDiffOn (hg.contMDiffOn j))
  have hex : ∀ j, ∃ β : ℝ × ℝ → (Fin 3 → ℝ) × ℝ, ContDiff ℝ ∞ β ∧
      ∀ p ∈ strip, β p = baryCo pl (a j p) := by
    intro j
    have hswap : ContDiff ℝ ∞ (fun x : ℝ × ℝ => (x.2, x.1)) := by fun_prop
    obtain ⟨g, hg', hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
      (P := ℝ) (S := univ) convex_univ (by rw [interior_univ]; exact univ_nonempty)
      isClosed_univ (a := 0) (b := 1) zero_lt_one
      (f := fun x : ℝ × ℝ => baryCo pl (a j (x.2, x.1)))
      ((hsm j).comp hswap.contDiffOn fun x hx => ⟨hx.2, mem_univ _⟩)
    rw [univ_prod_univ, contDiffOn_univ] at hg'
    exact ⟨fun p => g (p.2, p.1), hg'.comp hswap, fun p hp => hgf p.2 (mem_univ _) p.1 hp.1⟩
  choose β hβsm hβ using hex
  have hβ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, β j (t, s) = baryCo pl (a j (t, s)) :=
    fun j t ht s => hβ j (t, s) ⟨ht, mem_univ _⟩
  have hend : ∀ b : Bool, endParam b ∈ Icc (0 : ℝ) 1 := fun b => by
    cases b <;> simp [endParam]
  have hinj : Function.Injective (baryCo pl) := fun q q' h => by
    rw [← baryUnco_baryCo hP q, ← baryUnco_baryCo hP q', h]
  refine ⟨β, ⟨hβsm, fun j t ht s => ?_, fun j t ht s => ?_, fun j t ht => ?_,
    fun j j' t ht t' ht' h => ?_, fun j t ht hmem => ?_, fun j b s => ?_, fun j b => ?_,
    fun j b j' b' k hk hk' hh => ?_⟩, fun j t ht s => ?_⟩
  · rw [hβ' j t ht s]
    exact baryCo_fst_mem hP _
  · rw [hβ' j t ht s, baryCo_pos_iff hP, hg.mem_boundary_iff j t ht s, not_or]
  · have hp : (t, (0 : ℝ)) ∈ strip := ⟨ht, mem_univ _⟩
    have hu : UniqueDiffWithinAt ℝ strip (t, 0) := hud _ hp
    have h1 : fderiv ℝ (β j) (t, 0) =
        fderivWithin ℝ (fun p => baryCo pl (a j p)) strip (t, 0) := by
      rw [← ((hβsm j).differentiable (by simp)).differentiableAt.fderivWithin hu]
      exact fderivWithin_congr (fun p hp' => hβ j p hp') (hβ j _ hp)
    have hda : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a j) strip (t, 0) :=
      (hg.contMDiffOn j _ hp).mdifferentiableWithinAt (by simp)
    have hco : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) (baryCo pl)
        (a j (t, 0)) := (contMDiff_baryCo hP _).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp_mfderivWithin (t, (0 : ℝ)) hco hda
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu)
    rw [mfderivWithin_eq_fderivWithin] at h2
    rw [h1]
    change Function.Injective (fderivWithin ℝ (baryCo pl ∘ a j) strip (t, 0))
    rw [h2]
    exact (injective_mfderiv_baryCo hP _).comp (hg.injective_mfderivWithin j t ht)
  · rw [hβ' j t ht 0, hβ' j' t' ht' 0] at h
    exact hg.arc_injective j j' t ht t' ht' (hinj h)
  · rw [hβ' j t ht 0] at hmem
    obtain ⟨q, hq, hqe⟩ := hmem
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hq
    exact hg.closed_ne_arc i s j t ht (hinj hqe)
  · rw [hβ' j _ (hend b) s, hβ' j _ (hend b) 0]
    simp only [baryCo]
    rw [(hg.end_vertical j _ (endParam_mem b) s).1]
  · have h := hg.end_upward j _ (endParam_mem b)
    have e : (fun s => (β j (endParam b, s)).2) = fun s => (a j (endParam b, s)).2 :=
      funext fun s => by rw [hβ' j _ (hend b) s]; rfl
    rw [e]
    exact h
  · rw [hβ' j _ (hend b) 0] at hk hh
    rw [hβ' j' _ (hend b') 0] at hk' hh
    have hb := (hg.end_vertical j _ (endParam_mem b) 0).2
    have hb' := (hg.end_vertical j' _ (endParam_mem b') 0).2
    obtain ⟨rfl, he⟩ := hg.end_height j j' _ (endParam_mem b) _ (endParam_mem b')
      ((hP.component_eq_iff _ hb _ hb').2 ⟨k, hk, hk'⟩) hh
    exact ⟨rfl, endParam_injective he⟩
  · rw [hβ' j t ht s, baryUnco_baryCo hP]

/-! ### From germs in barycentric coordinates to germs of tangles -/

/-- A smooth map into the coordinate space which, on a set, takes its values over the ideal
triangle gives a map into the thickened surface which is smooth on this set. -/
theorem contMDiffOn_baryUnco_comp (hP : IsTrianglePlane par pl) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → (Fin 3 → ℝ) × ℝ} {s : Set V}
    (hf : ContDiffOn ℝ ∞ f s) (hmem : ∀ x ∈ s, (f x).1 ∈ idealTriangle) :
    ContMDiffOn 𝓘(ℝ, V) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (baryUnco par ∘ f) s := by
  have h1 : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun x => triangleToPlane (f x).1) s :=
    contMDiffOn_iff_contDiffOn.2
      (contDiff_triangleToPlane.comp_contDiffOn (contDiff_fst.comp_contDiffOn hf))
  have h2 : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (fun x => (f x).2) s :=
    contMDiffOn_iff_contDiffOn.2 (contDiff_snd.comp_contDiffOn hf)
  refine ContMDiffOn.prodMk (hP.coords.contMDiffOn_par.comp h1 fun x hx => ?_) h2
  change planeToTriangle (triangleToPlane (f x).1) ∈ idealTriangle
  rw [planeToTriangle_triangleToPlane (hmem x hx)]
  exact hmem x hx

/-- **A germ in barycentric coordinates is a germ of a tangle.**  Germs of arcs in barycentric
coordinates, off the cores of germs of closed bands of a surface with triangle coordinates, give
with these bands a germ of a tangle of the surface. -/
theorem IsBaryGerm.isTangleGerm [IsManifold (𝓡∂ 2) ∞ S] (hP : IsTrianglePlane par pl)
    (hc : IsBandGerm ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c) {β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ}
    (hβ : IsBaryGerm (baryCores pl c) β) :
    IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary S) c fun j => baryUnco par ∘ β j := by
  set strip : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hstrip
  have hud : UniqueDiffOn ℝ strip := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  have hsm : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (baryUnco par ∘ β j) strip :=
    fun j => contMDiffOn_baryUnco_comp hP (hβ.contDiff j).contDiffOn
      fun p hp => hβ.mem j p.1 hp.1 p.2
  have hco : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s,
      baryCo pl (baryUnco par (β j (t, s))) = β j (t, s) :=
    fun j t ht s => baryCo_baryUnco hP (hβ.mem j t ht s)
  have hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s,
      (baryUnco par (β j (t, s)) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ t = 0 ∨ t = 1) := by
    intro j t ht s
    have h := baryCo_pos_iff hP (baryUnco par (β j (t, s)))
    rw [hco j t ht s, hβ.pos_iff j t ht s] at h
    rw [← not_iff_not, ← h, not_or]
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), ∃ b : Bool, t = endParam b := by
    rintro t (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  have hendI : ∀ b : Bool, endParam b ∈ Icc (0 : ℝ) 1 := fun b => by
    cases b <;> simp [endParam]
  have hendb : ∀ j b, (baryUnco par (β j (endParam b, 0))).1 ∈ (𝓡∂ 2).boundary S := fun j b =>
    (mem_boundary_prod_iff _).1 ((hbd j _ (hendI b) 0).2 (endParam_mem b))
  refine ⟨hc, hsm, fun j t ht => ?_, fun j j' t ht t' ht' h => ?_, fun i s j t ht h => ?_,
    hbd, fun j t ht s => ?_, fun j t ht => ?_, fun j j' t ht t' ht' hcomp hh => ?_⟩
  · have hp : (t, (0 : ℝ)) ∈ strip := ⟨ht, mem_univ _⟩
    have hu : UniqueDiffWithinAt ℝ strip (t, 0) := hud _ hp
    have hda : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (baryUnco par ∘ β j) strip (t, 0) := (hsm j _ hp).mdifferentiableWithinAt (by simp)
    have hcd : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) (baryCo pl)
        ((baryUnco par ∘ β j) (t, 0)) := (contMDiff_baryCo hP _).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp_mfderivWithin (t, (0 : ℝ)) hcd hda
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu)
    rw [mfderivWithin_eq_fderivWithin] at h2
    have h1 : fderivWithin ℝ (baryCo pl ∘ (baryUnco par ∘ β j)) strip (t, 0) =
        fderiv ℝ (β j) (t, 0) := by
      rw [← ((hβ.contDiff j).differentiable (by simp)).differentiableAt.fderivWithin hu]
      exact fderivWithin_congr (fun p hp' => hco j p.1 hp'.1 p.2) (hco j t ht 0)
    have h3 := hβ.injective_fderiv j t ht
    rw [← h1, h2] at h3
    exact Function.Injective.of_comp h3
  · have h' := congrArg (baryCo pl) h
    simp only [Function.comp_apply] at h'
    rw [hco j t ht 0, hco j' t' ht' 0] at h'
    exact hβ.injective j j' t ht t' ht' h'
  · refine hβ.notMem j t ht ⟨c i (s, 0), mem_iUnion.2 ⟨i, s, rfl⟩, ?_⟩
    rw [h]
    exact hco j t ht 0
  · obtain ⟨b, rfl⟩ := hend t ht
    refine ⟨?_, hendb j b⟩
    simp only [Function.comp_apply, baryUnco]
    rw [hβ.end_vertical j b s]
  · obtain ⟨b, rfl⟩ := hend t ht
    exact hβ.end_upward j b
  · obtain ⟨b, rfl⟩ := hend t ht
    obtain ⟨b', rfl⟩ := hend t' ht'
    obtain ⟨k, hk, hk'⟩ := (hP.component_eq_iff _ (hendb j b) _ (hendb j' b')).1 hcomp
    have e : ∀ j b, planeToTriangle (pl (baryUnco par (β j (endParam b, 0))).1) =
        (β j (endParam b, 0)).1 := fun j b => congrArg Prod.fst (hco j _ (hendI b) 0)
    rw [e] at hk hk'
    obtain ⟨rfl, rfl⟩ := hβ.end_height j b j' b' k hk hk' hh
    exact ⟨rfl, rfl⟩

/-- **A family of germs in barycentric coordinates is a family of germs of tangles**, with the
given closed bands.  A family of germs of tangles is asked to be smooth for all real times,
whereas the germs in barycentric coordinates lie over the triangle for the times in `[0, 1]`
only; so the time is slowed down by the smooth step `Real.smoothTransition`, which is `0` up to
the time `0` and `1` from the time `1` on. -/
theorem IsBaryGermFamily.isTangleGermFamily [IsManifold (𝓡∂ 2) ∞ S]
    (hP : IsTrianglePlane par pl) (hc : IsBandGerm ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c)
    {B : ℝ → Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ} (hB : IsBaryGermFamily (baryCores pl c) B) :
    IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun _ => c)
      fun u j => baryUnco par ∘ B (Real.smoothTransition u) j := by
  have hτ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : ℝ × ℝ × ℝ => q.2) :=
    contMDiff_iff_contDiff.2 contDiff_snd
  refine ⟨fun i => (hc.1 i).comp hsnd, fun j => ?_,
    fun u _ => (hB.2 _ (hτ u)).isTangleGerm hP hc⟩
  have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => B (Real.smoothTransition q.1) j q.2 :=
    (hB.1 j).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  exact contMDiffOn_baryUnco_comp hP hf.contDiffOn
    fun q hq => (hB.2 _ (hτ q.1)).mem j q.2.1 hq.2.1 q.2.2

end Skein
