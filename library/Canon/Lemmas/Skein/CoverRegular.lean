/-
General position of bands modulo a horizontal lattice.
-/
import Canon.Lemmas.Diagram.ExistsRegular
import Canon.Lemmas.Skein.CoverBand

/-!
# General position modulo a horizontal lattice

A family of bands of `ℝ³` modulo an additive subgroup `Γ` of horizontal vectors (the bands of a
thickened torus, cylinder or plane in the coordinates of the universal cover) can be moved by a
shear into general position with respect to the vertical projection: the shadows of the cores
are immersed, they meet, modulo `Γ`, only in transversal double points, and there are no triple
points.  The shears of `ℝ³` along a horizontal vector commute with the translations of `Γ`, so
the move is a family of families of bands modulo `Γ`.

## Main definitions and results

* `Knot.RegularProjection.dense_regular_directions_of_countable`: the regular directions of a
  countable family of curves are dense.
* `Skein.IsBandFamilyMod.horizontalShear`: a horizontal shear of a family of bands modulo a
  subgroup of horizontal vectors is such a family.
* `Skein.IsRegularMod Γ c`: the curves `c i` are in general position modulo `Γ` with respect to
  the vertical projection.
* `Skein.IsBandFamilyMod.exists_isRegularMod_shear`: some horizontal shear puts the cores of a
  family of bands modulo `Γ` in general position modulo `Γ`.
* `Skein.IsLatticeCover.exists_bandIsotopic_isRegularMod`: every framed link given by bands
  modulo `Γ` is joined by an isotopy of bands to one with cores in general position.
-/

open scoped Manifold ContDiff
open Set MeasureTheory

namespace Knot.RegularProjection

/-- **Regular directions of countably many curves.**  For a countable family of `C²` curves in
Euclidean 3-space, the directions `v` with the following three properties form a dense set:

* `v` is parallel to no nonzero velocity of a curve;
* whenever two points of the curves differ by a nonzero multiple of `v`, the two velocities
  there and `v` are linearly independent;
* no three points of the curves differ pairwise by nonzero multiples of `v`. -/
theorem dense_regular_directions_of_countable {ι : Type*} [Countable ι]
    {γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ i, ContDiff ℝ 2 (γ i)) :
    Dense {v : EuclideanSpace ℝ (Fin 3) |
      (∀ i t, deriv (γ i) t ≠ 0 → deriv (γ i) t ∉ Submodule.span ℝ {v}) ∧
      (∀ i j s t, ∀ r : ℝ, r ≠ 0 → γ i s - γ j t = r • v →
        LinearIndependent ℝ ![deriv (γ i) s, deriv (γ j) t, v]) ∧
      ∀ i j k s t u, ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → γ i s - γ j t = a • v →
        γ j t - γ k u ≠ b • v} := by
  have h1 : ∀ i, ContDiff ℝ 1 (γ i) := fun i => (hγ i).of_le (by norm_num)
  have h2 : ∀ i, ContDiff ℝ 1 (deriv (γ i)) := fun i => by
    have h3 : ContDiff ℝ (1 + 1) (γ i) := by
      rw [one_add_one_eq_two]
      exact hγ i
    exact h3.deriv'
  have hnull : volume (((⋃ i, Set.range (tangentCone (deriv (γ i)))) ∪
      ⋃ i, ⋃ j, secantCritical (γ i) (γ j)) ∪
      ⋃ i, ⋃ j, ⋃ k, tripleDirections (γ i) (γ j) (γ k)) = 0 := by
    refine measure_union_null (measure_union_null ?_ ?_) ?_
    · exact measure_iUnion_null fun i => volume_range_tangentCone (h2 i)
    · exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
        volume_secantCritical (h1 i) (h1 j)
    · exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
        measure_iUnion_null fun k => volume_tripleDirections (h1 i) (h1 j) (h1 k)
  have hd := interior_eq_empty_iff_dense_compl.1 (Measure.interior_eq_empty_of_null hnull)
  refine hd.mono fun v hv => ?_
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hv
  obtain ⟨⟨hv1, hv2⟩, hv3⟩ := hv
  refine ⟨fun i t ht => notMem_span_of_notMem_range_tangentCone (hv1 i) ht,
    fun i j s t r hr h => linearIndependent_of_notMem_secantCritical (hv2 i j) hr h,
    fun i j k s t u a b ha hb hab h₁₂ h₂₃ => ?_⟩
  exact not_collinear_of_notMem (hv2 i k) (hv3 i j k) ha hb hab h₁₂ h₂₃

/-- A shear fixes the horizontal vectors. -/
theorem shear_apply_of_apply_two_eq_zero (w : EuclideanSpace ℝ (Fin 3)) (u : ℝ)
    {g : EuclideanSpace ℝ (Fin 3)} (hg : g 2 = 0) : shear w u g = g := by
  rw [shear_apply, hg, zero_smul, smul_zero, sub_zero]

end Knot.RegularProjection

noncomputable section

namespace Skein

open Knot.RegularProjection Diagram

variable {Γ : AddSubgroup (EuclideanSpace ℝ (Fin 3))} {n : ℕ}
  {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A shear along a horizontal vector of a family of bands modulo a subgroup of horizontal
vectors is a family of bands modulo the subgroup. -/
theorem IsBandFamilyMod.horizontalShear (hb : IsBandFamilyMod Γ b) (hΓ : ∀ g ∈ Γ, g 2 = 0)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w 2 = 0) (u : ℝ) :
    IsBandFamilyMod Γ fun i p => shear w u (b i p) := by
  obtain ⟨h1, h2, h3, h4⟩ := hb
  have hmem : ∀ x : EuclideanSpace ℝ (Fin 3), shear w u x ∈ Γ → x ∈ Γ := by
    intro x hx
    have h5 : shear w u x = shear w u (shear w u x) :=
      (shear_apply_of_apply_two_eq_zero w u (hΓ _ hx)).symm
    rw [shear_injective hw u h5]
    exact hx
  refine ⟨fun i => (shear w u).contDiff.comp (h1 i), fun i s t => ?_, fun i s t ht => ?_,
    fun i j s t s' t' ht ht' h => ?_⟩
  · rw [← map_sub, shear_apply_of_apply_two_eq_zero w u (hΓ _ (h2 i s t))]
    exact h2 i s t
  · have hd : DifferentiableAt ℝ (b i) (s, t) := (h1 i).differentiable (by simp) _
    have h5 : fderiv ℝ (fun p => shear w u (b i p)) (s, t) =
        (shear w u).comp (fderiv ℝ (b i) (s, t)) :=
      ((shear w u).hasFDerivAt.comp (s, t) hd.hasFDerivAt).fderiv
    rw [h5]
    exact (shear_injective hw u).comp (h3 i s t ht)
  · refine h4 i j s t s' t' ht ht' (hmem _ ?_)
    rw [map_sub]
    exact h

/-- The shears of a smooth family of bands along a fixed vector depend smoothly on the ratio
and the parameters of the band. -/
theorem contDiff_shear_band (hb : ∀ i, ContDiff ℝ ∞ (b i)) (w : EuclideanSpace ℝ (Fin 3))
    (i : Fin n) : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => shear w p.1 (b i p.2) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => b i p.2 := (hb i).comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => coord 2 (b i p.2) := (coord 2).contDiff.comp h1
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => b i p.2 - p.1 • (coord 2 (b i p.2) • w) :=
    h1.sub (contDiff_fst.smul (h2.smul contDiff_const))
  have h4 : (fun p : ℝ × ℝ × ℝ => shear w p.1 (b i p.2)) =
      fun p : ℝ × ℝ × ℝ => b i p.2 - p.1 • (coord 2 (b i p.2) • w) := by
    funext p
    rw [shear_apply]
    rfl
  rw [h4]
  exact h3

/-- The curves `c i` of `ℝ³` are in general position modulo the subgroup `Γ` with respect to
the vertical projection: the horizontal part of the velocity vanishes nowhere; two points of the
curves that are distinct modulo `Γ` and have the same vertical projection modulo `Γ` have
linearly independent horizontal velocities; and of three points with the same vertical
projection modulo `Γ` two are equal modulo `Γ`. -/
def IsRegularMod (Γ : AddSubgroup (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (c : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ i s, vertProj (deriv (c i) s) ≠ 0) ∧
  (∀ i j s t, ∀ g ∈ Γ, vertProj (c i s) = vertProj (c j t + g) → c i s ≠ c j t + g →
    LinearIndependent ℝ ![vertProj (deriv (c i) s), vertProj (deriv (c j) t)]) ∧
  ∀ i j k s t u, ∀ g ∈ Γ, ∀ g' ∈ Γ, vertProj (c i s) = vertProj (c j t + g) →
    vertProj (c j t) = vertProj (c k u + g') →
    c i s = c j t + g ∨ c j t = c k u + g' ∨ c i s = c k u + (g' + g)

/-- **General position modulo a horizontal lattice.**  For a family of bands modulo a countable
subgroup `Γ` of horizontal vectors of `ℝ³` there is a horizontal vector `w` such that the shear
of ratio one along `w` puts the cores of the bands in general position modulo `Γ` with respect
to the vertical projection. -/
theorem IsBandFamilyMod.exists_isRegularMod_shear (hb : IsBandFamilyMod Γ b)
    (hΓc : (Γ : Set (EuclideanSpace ℝ (Fin 3))).Countable) (hΓ : ∀ g ∈ Γ, g 2 = 0) :
    ∃ w : EuclideanSpace ℝ (Fin 3), w 2 = 0 ∧
      IsRegularMod Γ fun i s => shear w 1 (b i (s, 0)) := by
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hb
  have : Countable Γ := hΓc.to_subtype
  -- the cores and their translates
  set c : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun i s => b i (s, 0) with hc
  have hcs : ∀ i, ContDiff ℝ ∞ (c i) := fun i =>
    (hb1 i).comp (contDiff_id.prodMk contDiff_const)
  have hdiff : ∀ i t, DifferentiableAt ℝ (c i) t := fun i t =>
    (hcs i).differentiable (by simp) t
  have hcd : ∀ i s, deriv (c i) s ≠ 0 := by
    intro i s h0
    have hd : DifferentiableAt ℝ (b i) (s, 0) := (hb1 i).differentiable (by simp) _
    have h5 : HasDerivAt (c i) (fderiv ℝ (b i) (s, 0) (1, 0)) s := by
      have h6 : HasDerivAt (fun x : ℝ => (x, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s 0)
      exact hd.hasFDerivAt.comp_hasDerivAt s h6
    rw [h5.deriv] at h0
    have h7 := hb3 i s 0 (by simp) (h0.trans (map_zero _).symm)
    simp at h7
  set γ : Fin n × Γ → ℝ → EuclideanSpace ℝ (Fin 3) := fun x s => c x.1 s + (x.2 : _) with hγdef
  have hγ : ∀ x, ContDiff ℝ 2 (γ x) := fun x =>
    ((hcs x.1).add contDiff_const).of_le (WithTop.coe_le_coe.2 le_top)
  have hγd : ∀ x s, deriv (γ x) s = deriv (c x.1) s := fun x s => deriv_add_const _
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | v 2 ≠ 0} :=
    isOpen_ne_fun (coord 2).continuous continuous_const
  have hne : {v : EuclideanSpace ℝ (Fin 3) | v 2 ≠ 0}.Nonempty :=
    ⟨EuclideanSpace.single 2 1, by simp⟩
  obtain ⟨v, hv, hv1, hv2, hv3⟩ :=
    (dense_regular_directions_of_countable hγ).inter_open_nonempty _ hopen hne
  have hv : v 2 ≠ 0 := hv
  set w : EuclideanSpace ℝ (Fin 3) := !₂[v 0 / v 2, v 1 / v 2, 0] with hw
  have hw2 : w 2 = 0 := by simp [hw]
  have hzero : ∀ p : EuclideanSpace ℝ (Fin 3), vertProj (shear w 1 p) = 0 →
      p = (p 2 / v 2) • v := by
    intro p hp
    have h := sub_eq_smul_of_vertProj_shear_eq hv (p := p) (q := 0) (by
      rw [← hw, hp, map_zero]
      ext k
      fin_cases k <;> simp [vertProj])
    simpa using h
  have hderiv : ∀ i t, deriv (fun x => shear w 1 (c i x)) t = shear w 1 (deriv (c i) t) :=
    fun i t => deriv_shear_comp w 1 (hdiff i t)
  have hadd : ∀ (p : EuclideanSpace ℝ (Fin 3)) (g : Γ),
      shear w 1 p + (g : EuclideanSpace ℝ (Fin 3)) = shear w 1 (p + g) := by
    intro p g
    rw [map_add, shear_apply_of_apply_two_eq_zero w 1 (hΓ _ g.2)]
  have hpair : ∀ i j s t, ∀ g : Γ,
      vertProj (shear w 1 (c i s)) = vertProj (shear w 1 (c j t) + g) →
      shear w 1 (c i s) ≠ shear w 1 (c j t) + g →
      ∃ r : ℝ, r ≠ 0 ∧ γ (i, 0) s - γ (j, g) t = r • v := by
    intro i j s t g h hne
    rw [hadd] at h hne
    have h1 := sub_eq_smul_of_vertProj_shear_eq hv h
    refine ⟨(c i s 2 - (c j t + (g : EuclideanSpace ℝ (Fin 3))) 2) / v 2, ?_, ?_⟩
    · intro h0
      rw [h0, zero_smul, sub_eq_zero] at h1
      exact hne (congrArg _ h1)
    · change c i s + ((0 : Γ) : EuclideanSpace ℝ (Fin 3)) - (c j t + g) = _
      rw [ZeroMemClass.coe_zero, add_zero]
      exact h1
  refine ⟨w, hw2, ?_, ?_, ?_⟩
  · intro i t h0
    simp only at h0
    rw [hderiv] at h0
    have h1 := hzero _ h0
    refine hv1 (i, 0) t ?_ (Submodule.mem_span_singleton.2 ⟨deriv (c i) t 2 / v 2, ?_⟩)
    · rw [hγd]
      exact hcd i t
    · rw [hγd]
      exact h1.symm
  · intro i j s t g hg h hne
    obtain ⟨r, hr, hrv⟩ := hpair i j s t ⟨g, hg⟩ h hne
    have hli := hv2 (i, 0) (j, ⟨g, hg⟩) s t r hr hrv
    rw [hγd, hγd] at hli
    simp only
    rw [hderiv, hderiv, LinearIndependent.pair_iff]
    intro x y hxy
    have h1 : vertProj (shear w 1 (x • deriv (c i) s + y • deriv (c j) t)) = 0 := by
      rw [map_add, map_smul, map_smul]
      rw [← hxy]
      ext k
      fin_cases k <;> simp [vertProj]
    have h2 := hzero _ h1
    rw [Fintype.linearIndependent_iff] at hli
    have h3 := hli ![x, y, -((x • deriv (c i) s + y • deriv (c j) t) 2 / v 2)] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_smul]
      rw [← h2]
      abel)
    exact ⟨by simpa using h3 0, by simpa using h3 1⟩
  · intro i j k s t u g hg g' hg' h h'
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    obtain ⟨x, hx, hxv⟩ := hpair i j s t ⟨g, hg⟩ h h1
    obtain ⟨y, hy, hyv⟩ := hpair j k t u ⟨g', hg'⟩ h' h2
    have hyv' : γ (j, ⟨g, hg⟩) t - γ (k, ⟨g' + g, Γ.add_mem hg' hg⟩) u = y • v := by
      rw [← hyv]
      simp only [hγdef, ZeroMemClass.coe_zero, add_zero]
      abel
    have hxy : x + y ≠ 0 := by
      intro h0
      have h4 : γ (i, 0) s - γ (k, ⟨g' + g, Γ.add_mem hg' hg⟩) u = (x + y) • v := by
        rw [add_smul, ← hxv, ← hyv']
        abel
      rw [h0, zero_smul, sub_eq_zero] at h4
      apply h3
      simp only [hγdef, ZeroMemClass.coe_zero, add_zero] at h4
      change shear w 1 (c i s) = shear w 1 (c k u) + (g' + g)
      rw [h4, map_add, shear_apply_of_apply_two_eq_zero w 1 (hΓ _ (Γ.add_mem hg' hg))]
    exact hv3 (i, 0) (j, ⟨g, hg⟩) (k, ⟨g' + g, Γ.add_mem hg' hg⟩) s t u x y hx hy hxy hxv hyv'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **General position of the framed links of a manifold covered by `ℝ³`.**  Let `π` be a map
from `ℝ³` to a manifold whose fibres are the cosets of a countable subgroup `Γ` of horizontal
vectors.  The framed link swept out by a family of bands modulo `Γ` is joined by an isotopy of
bands to the framed link of a family of bands modulo `Γ` whose cores are in general position
modulo `Γ` with respect to the vertical projection. -/
theorem IsLatticeCover.exists_bandIsotopic_isRegularMod [T2Space M] [IsManifold I ∞ M]
    {π : EuclideanSpace ℝ (Fin 3) → M} (hπ : IsLatticeCover I π Γ)
    (hΓc : (Γ : Set (EuclideanSpace ℝ (Fin 3))).Countable) (hΓ : ∀ g ∈ Γ, g 2 = 0)
    (hb : IsBandFamilyMod Γ b) :
    ∃ (b' : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (hb' : IsBandFamilyMod Γ b'),
      (hπ.link hb).BandIsotopic (hπ.link hb') ∧ IsRegularMod Γ fun i s => b' i (s, 0) := by
  obtain ⟨w, hw, hreg⟩ := hb.exists_isRegularMod_shear hΓc hΓ
  refine ⟨fun i p => shear w 1 (b i p), hb.horizontalShear hΓ hw 1, ?_, hreg⟩
  refine hπ.bandIsotopic (F := fun u i p => shear w u (b i p)) (contDiff_shear_band hb.1 w)
    (fun u _ => hb.horizontalShear hΓ hw u) ?_ (hπ.coe_link _)
  rw [hπ.coe_link]
  congr 2
  funext i p
  simp [shear_apply]

end Skein
