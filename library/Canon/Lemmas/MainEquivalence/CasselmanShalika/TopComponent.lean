import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Image
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.SemiInfiniteClauses
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Schubert
import Canon.Lemmas.LanglandsStatement.OrthogonalCoweight
import Canon.Lemmas.MainEquivalence.CasselmanShalika.ArcLines
import Canon.Lemmas.MainEquivalence.CasselmanShalika.SimpleCoordinates
import Canon.Lemmas.MainEquivalence.CasselmanShalika.SimpleMoves

/-!
# Components on which the character of `N` is constant

Let `y` and `μ` be dominant coweights and `Z` an irreducible component of the intersection of the
semi-infinite orbit of `y` with the orbit of `μ` in the affine Grassmannian.  If the sum of the
residues of the simple coordinates is constant on `Z` then the coordinates have no polar part there,
the closure of `Z` is stable under all arcs, and it contains `t^μ`; so `y = μ`.

## Main results

* `HopfAlgebra.CellDatum.coordinate_mem_degreeGE`: no polar part.
* `HopfAlgebra.CellDatum.tpow_mem_closure`: the closure contains `t^μ`.
* `HopfAlgebra.CellDatum.eq_of_constant_residue`: then `y = μ`.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup loopQuotient loopQuotientPoint zariskiTopologyPoints
  loopQuotientPoint_ground_eq_iff loopQuotientPoint_ground_surjective translate_mem_closure)
open LaurentSeries CategoryTheory

universe u v w

namespace HopfAlgebra.CellDatum

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι : Type v} {X : Type u} {Y : Type w} [AddCommGroup X] [AddCommGroup Y]
  (D : CellDatum k H ι X Y) (b : D.P.Base) (y μ : Y)

/-- The classes of the loops in the semi-infinite orbit of `y` and the orbit of `μ`. -/
def orbitIntersection : Set ((loopQuotient k H).obj (CommAlgCat.of k k)) :=
  loopQuotientPoint k H (CommAlgCat.of k k) '' (D.semiOrbit b y ∩ D.arcCell μ)

variable {y μ}

/-- A loop has its class in the intersection when it lies in both orbits. -/
theorem mem_orbitIntersection_iff {g : LoopGroup k H k} :
    loopQuotientPoint k H (CommAlgCat.of k k) g ∈ D.orbitIntersection b y μ ↔
      g ∈ D.semiOrbit b y ∧ g ∈ D.arcCell μ :=
  WeightRep.mem_image_loopQuotientPoint_iff (Z := D.semiOrbit b y ∩ D.arcCell μ)
    fun _ hg _ hc => ⟨D.mul_mem_semiOrbit b hg.1 hc, D.mul_mem_arcCell hg.2 hc⟩

/-- Integral torus points keep the intersection. -/
theorem torusArcs_mul_mem_orbitIntersection {t g : LoopGroup k H k} (ht : t ∈ D.torusArcs)
    (hg : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ D.orbitIntersection b y μ) :
    loopQuotientPoint k H (CommAlgCat.of k k) (t * g) ∈ D.orbitIntersection b y μ := by
  rw [mem_orbitIntersection_iff] at hg ⊢
  obtain ⟨h, hh, c, hc, he⟩ := hg.2
  exact ⟨D.torusArcs_mul_mem_semiOrbit b ht hg.1,
    ⟨t * h, mul_mem (D.torusArcs_le_range ht) hh, c, hc, by rw [he]; group⟩⟩

omit [IsAlgClosed k] in
/-- The loop of a coweight at an invertible power series is an integral torus point. -/
theorem coweightArc_mem_torusArcs (x : Y) (v : (PowerSeries k)ˣ) :
    D.coweightArc x v ∈ D.torusArcs := by
  refine ⟨_, fun z => ?_, rfl⟩
  change ((Units.map (ofPowerSeriesAlgHom k k : PowerSeries k →* LaurentSeries k) v ^
    D.P.toLinearMap.flip x z.toAdd : (LaurentSeries k)ˣ) : LaurentSeries k) ∈ _
  rw [← map_zpow]
  exact mem_degreeGE_zero_iff.2 ⟨_, rfl⟩

variable [CharZero k] [Finite ι] [D.P.IsReduced]
  {Z : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
  (hZ : Maximal (fun W => W ⊆ D.orbitIntersection b y μ ∧ IsIrreducible W) Z)
  {a : ι → LoopGroup k H k → LaurentSeries k} (ha : D.IsSimpleCoordinates b a)
  (hconst : ∀ n ∈ D.loopUnipotent b, ∀ n' ∈ D.loopUnipotent b,
    loopQuotientPoint k H (CommAlgCat.of k k) (n * D.tpow (ofAdd y)) ∈ Z →
      loopQuotientPoint k H (CommAlgCat.of k k) (n' * D.tpow (ofAdd y)) ∈ Z →
        ∑ j ∈ b.support, (a j n).coeff (-1) = ∑ j ∈ b.support, (a j n').coeff (-1))
include hZ ha hconst

/-- **Where the sum of the residues of the simple coordinates is constant on a component, the
coordinates have no polar part.** -/
theorem coordinate_mem_degreeGE {n : LoopGroup k H k} (hn : n ∈ D.loopUnipotent b)
    (hnZ : loopQuotientPoint k H (CommAlgCat.of k k) (n * D.tpow (ofAdd y)) ∈ Z) {j : ι}
    (hj : j ∈ b.support) : a j n ∈ degreeGE (k := k) 0 := by
  classical
  have := Fintype.ofFinite ι
  have : Infinite k := inferInstance
  obtain ⟨x, -, hpos, horth⟩ := b.exists_coweight_pairing_pos_and_eq_zero hj
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hpos.le
  refine mem_degreeGE_zero_of_residue (N := N) (by rintro rfl; simp [hN] at hpos)
    fun v hv => ?_
  set t := D.coweightArc x v with ht
  have htT : t ∈ D.torusArcs := D.coweightArc_mem_torusArcs x v
  have hmem := D.coweightArc_mul_mem hZ x (fun w g => D.torusArcs_mul_mem_orbitIntersection b
    (D.coweightArc_mem_torusArcs x w)) hv hnZ
  have hcls : loopQuotientPoint k H (CommAlgCat.of k k) (t * (n * D.tpow (ofAdd y))) =
      loopQuotientPoint k H (CommAlgCat.of k k) (t * n * t⁻¹ * D.tpow (ofAdd y)) := by
    refine loopQuotientPoint_ground_eq_iff.2 ?_
    have h := D.tpow_torusArcs (-y) (inv_mem htT)
    rw [ofAdd_neg, map_inv, inv_inv] at h
    rw [show (t * (n * D.tpow (ofAdd y)))⁻¹ * (t * n * t⁻¹ * D.tpow (ofAdd y)) =
      (D.tpow (ofAdd y))⁻¹ * t⁻¹ * D.tpow (ofAdd y) by group, h]
    exact inv_mem (D.torusArcs_le_range htT)
  rw [hcls] at hmem
  have hsum := hconst (t * n * t⁻¹) (D.torusLoops_loopUnipotent b ⟨_, rfl⟩ hn) n hn hmem hnZ
  have hval : ∀ i ∈ b.support, a i (t * n * t⁻¹) = ofPowerSeriesAlgHom k k
      ((v ^ D.P.toLinearMap (D.P.root i) x : (PowerSeries k)ˣ) : PowerSeries k) * a i n := by
    intro i hi
    refine (ha.conj hi _ hn).trans (congrArg (· * _) ?_)
    change ((Units.map (ofPowerSeriesAlgHom k k : PowerSeries k →* LaurentSeries k) v ^
      D.P.toLinearMap (D.P.root i) x : (LaurentSeries k)ˣ) : LaurentSeries k) = _
    rw [← map_zpow]
    rfl
  rw [← Finset.add_sum_erase _ _ hj, ← Finset.add_sum_erase _ _ hj, Finset.sum_congr rfl
    fun i hi => by
      rw [hval i (Finset.mem_of_mem_erase hi), horth i (Finset.mem_of_mem_erase hi)
        (Finset.ne_of_mem_erase hi), zpow_zero, Units.val_one, map_one, one_mul],
    add_left_inj, hval j hj, hN] at hsum
  simpa using hsum

/-- Root points without polar part of the positive roots and of the opposites of the simple roots
keep the closure of such a component. -/
theorem x_mul_mem_closure_component (hy : b.IsDominantCoweight y) {i : ι}
    (hi : b.IsPos i ∨ ∃ j ∈ b.support, i = D.opp j) {r : LaurentSeries k}
    (hr : r ∈ degreeGE (k := k) 0) {g : LoopGroup k H k}
    (hg : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ closure Z) :
    loopQuotientPoint k H (CommAlgCat.of k k) (D.x i r * g) ∈ closure Z := by
  have : Infinite k := inferInstance
  have hcr : ∀ c : k, c • r ∈ degreeGE (k := k) 0 := fun c m hm => by
    rw [HahnSeries.coeff_smul, hr m hm, smul_zero]
  have hcell : ∀ (c : k) g, g ∈ D.arcCell μ → D.x i (c • r) * g ∈ D.arcCell μ := by
    rintro c _ ⟨h, hh, e, he, rfl⟩
    exact ⟨D.x i (c • r) * h, mul_mem (D.loopRoot_le_range le_rfl (D.x_mem_loopRoot (hcr c))) hh,
      e, he, by group⟩
  obtain ⟨f, hf, hf'⟩ := AlgebraicGeometry.exists_homeomorph_loopQuotient_translation k H (D.x i r)
  rw [← hf', ← closure_closure (s := Z)]
  refine map_mem_closure hf.continuous hg fun z hz => ?_
  obtain ⟨g, rfl⟩ := loopQuotientPoint_ground_surjective z
  rw [hf']
  refine D.x_mul_mem_closure hZ (fun g hg => ?_) hz
  have hgA := (D.mem_orbitIntersection_iff b).1 (hZ.prop.1 hg)
  simp only [mem_orbitIntersection_iff]
  obtain hi | ⟨j, hj, rfl⟩ := hi
  · convert Set.finite_empty
    exact Set.eq_empty_of_forall_notMem fun c hc =>
      hc ⟨D.mul_mem_semiOrbit_left b (D.x_mem_loopUnipotent b hi _) hgA.1, hcell c g hgA.2⟩
  obtain ⟨n, hn, c, hc, rfl⟩ := hgA.1
  have hnZ : loopQuotientPoint k H (CommAlgCat.of k k) (n * D.tpow (ofAdd y)) ∈ Z := by
    convert hg using 1
    exact loopQuotientPoint_ground_eq_iff.2 (by rwa [inv_mul_cancel_left])
  have hs := D.coordinate_mem_degreeGE b hZ ha hconst hn hnZ hj
  obtain ⟨u, hu, s, rfl⟩ := D.exists_mul_x_of_mem_loopUnipotent b hj hn
  obtain ⟨e, he, hes⟩ := ha.exists_map_mul_x hj
  rw [hes u hu] at hs
  replace hs : s ∈ degreeGE (k := k) 0 := by
    have h := algebraMap_mul_mem_degreeGE e⁻¹ hs
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ he, map_one, one_mul] at h
  refine Set.Finite.subset (s := {d | 1 + d * (r.coeff 0 * s.coeff 0) = 0})
    (Set.Subsingleton.finite fun d hd d' hd' => ?_) fun d hd => by_contra fun h0 => hd ⟨?_, ?_⟩
  · have hq : r.coeff 0 * s.coeff 0 ≠ 0 := fun hq => by
      rw [Set.mem_ofPred_eq, hq, mul_zero, add_zero] at hd
      exact one_ne_zero hd
    exact mul_right_cancel₀ hq (add_left_cancel (Eq.trans hd hd'.symm))
  · have h := D.x_opp_mul_mem_semiOrbit b hj hy (hcr d) hs hu (by
      rwa [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc])
    have h' := D.mul_mem_semiOrbit b h hc
    rwa [mul_assoc] at h'
  · exact hcell d _ hgA.2

omit [CharZero k] hZ ha hconst in
/-- An arc is a product of such root points and an integral torus point. -/
theorem exists_eq_mul_torusArcs {g : LoopGroup k H k}
    (hg : g ∈ (ArcGroup.toLoopGroup k H k).range) :
    ∃ e ∈ Subgroup.closure {g | ∃ i, (b.IsPos i ∨ ∃ j ∈ b.support, i = D.opp j) ∧
      ∃ r ∈ degreeGE (k := k) 0, D.x i r = g}, ∃ t ∈ D.torusArcs, g = e * t := by
  set E := Subgroup.closure {g | ∃ i, (b.IsPos i ∨ ∃ j ∈ b.support, i = D.opp j) ∧
      ∃ r ∈ degreeGE (k := k) 0, D.x i r = g} with hE
  have : Infinite k := inferInstance
  have hT : ∀ t ∈ D.torusArcs, ∀ e ∈ E, t * e * t⁻¹ ∈ E := by
    intro t ht e he
    refine (Subgroup.closure_le (E.comap (MulAut.conj t).toMonoidHom)).2 ?_ he
    rintro _ ⟨i, hi, r, hr, rfl⟩
    obtain ⟨v, hv, hx⟩ := D.torusArcs_x ht i
    change t * D.x i r * t⁻¹ ∈ E
    rw [hx]
    exact Subgroup.subset_closure ⟨i, hi, _, by simpa using mul_mem_degreeGE hv hr, rfl⟩
  suffices h : ∀ z, (∃ e ∈ E, ∃ t ∈ D.torusArcs, z = e * t) →
      ∃ e ∈ E, ∃ t ∈ D.torusArcs, g * z = e * t by
    simpa using h 1 ⟨1, one_mem _, 1, one_mem _, (one_mul _).symm⟩
  have step : ∀ s, s ∈ D.torusArcs ∨ s ∈ E → ∀ z, (∃ e ∈ E, ∃ t ∈ D.torusArcs, z = e * t) →
      ∃ e ∈ E, ∃ t ∈ D.torusArcs, s * z = e * t := by
    rintro s (hs | hs) _ ⟨e, he, t, ht, rfl⟩
    · exact ⟨_, hT s hs e he, _, mul_mem hs ht, by group⟩
    · exact ⟨_, mul_mem hs he, t, ht, (mul_assoc _ _ _).symm⟩
  rw [D.range_eq_closure b] at hg
  induction hg using Subgroup.closure_induction'' with
  | mem s hs => exact step s (hs.imp_right fun h => Subgroup.subset_closure h)
  | inv_mem s hs =>
    exact step s⁻¹ (hs.imp inv_mem fun h => inv_mem (Subgroup.subset_closure h))
  | one => exact fun z hz => by rwa [one_mul]
  | mul s s' _ _ h h' => exact fun z hz => by rw [mul_assoc]; exact h _ (h' z hz)

/-- **The closure of a component on which the character is constant contains `t^μ`.** -/
theorem tpow_mem_closure (hy : b.IsDominantCoweight y) :
    loopQuotientPoint k H (CommAlgCat.of k k) (D.tpow (ofAdd μ)) ∈ closure Z := by
  have hE : ∀ e ∈ Subgroup.closure {g | ∃ i, (b.IsPos i ∨ ∃ j ∈ b.support, i = D.opp j) ∧
      ∃ r ∈ degreeGE (k := k) 0, D.x i r = g}, ∀ g,
      loopQuotientPoint k H (CommAlgCat.of k k) g ∈ closure Z →
        loopQuotientPoint k H (CommAlgCat.of k k) (e * g) ∈ closure Z := by
    intro e he
    induction he using Subgroup.closure_induction'' with
    | mem s hs =>
      obtain ⟨i, hi, r, hr, rfl⟩ := hs
      exact fun g hg => D.x_mul_mem_closure_component b hZ ha hconst hy hi hr hg
    | inv_mem s hs =>
      obtain ⟨i, hi, r, hr, rfl⟩ := hs
      rw [D.x_inv]
      exact fun g hg => D.x_mul_mem_closure_component b hZ ha hconst hy hi (neg_mem hr) hg
    | one => exact fun g hg => by rwa [one_mul]
    | mul s s' _ _ h h' => exact fun g hg => by rw [mul_assoc]; exact h _ (h' g hg)
  obtain ⟨z, hz⟩ := hZ.prop.2.nonempty
  obtain ⟨g, rfl⟩ := loopQuotientPoint_ground_surjective z
  obtain ⟨h, hh, c, hc, rfl⟩ := ((D.mem_orbitIntersection_iff b).1 (hZ.prop.1 hz)).2
  obtain ⟨e, he, t, ht, rfl⟩ := D.exists_eq_mul_torusArcs b hh
  have h := hE e⁻¹ (inv_mem he) _ (subset_closure hz)
  convert h using 1
  refine loopQuotientPoint_ground_eq_iff.2 ?_
  have h1 := D.tpow_torusArcs (-μ) ht
  rw [ofAdd_neg, map_inv, inv_inv] at h1
  rw [show (D.tpow (ofAdd μ))⁻¹ * (e⁻¹ * (e * t * D.tpow (ofAdd μ) * c)) =
    (D.tpow (ofAdd μ))⁻¹ * t * D.tpow (ofAdd μ) * c by group, h1]
  exact mul_mem (D.torusArcs_le_range ht) hc

/-- **If the sum of the residues of the simple coordinates is constant on an irreducible component
of the intersection of the semi-infinite orbit of `y` with the orbit of `μ`, both dominant, then
`y = μ`.** -/
theorem eq_of_constant_residue [Module.Finite ℤ X] [Algebra.Smooth k H]
    (hsurj : Function.Surjective D.torus) {n : ℕ} [NeZero n] (V : WeightRep D.torus n)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {ν : H →ₗ[k] k} (hν : RightComodule.IsNormalizedIntegral ν) (hy : b.IsDominantCoweight y)
    (hμ : b.IsDominantCoweight μ) : y = μ := by
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  have : Infinite k := inferInstance
  have h0 : ∀ x : Y, x - x ∈ b.corootCone := fun x => by rw [sub_self]; exact zero_mem _
  have hμ' : D.tpow (ofAdd μ) ∈ D.semiOrbit b μ :=
    ⟨1, one_mem _, 1, one_mem _, by rw [one_mul, mul_one]⟩
  have hle : y - μ ∈ b.corootCone := by
    have hsub : closure Z ⊆ loopQuotientPoint k H (CommAlgCat.of k k) '' D.semiOrbitLE b y := by
      refine closure_minimal (fun z hz => ?_) (V.isClosed_image_semiOrbitLE b hsurj hgen hν y)
      obtain ⟨g, hg, rfl⟩ := hZ.prop.1 hz
      exact ⟨g, ⟨y, h0 y, hg.1⟩, rfl⟩
    obtain ⟨η, hη, hηt⟩ := (WeightRep.mem_image_loopQuotientPoint_iff
      (V.isIndClosed_semiOrbitLE b hsurj y).1).1 (hsub (D.tpow_mem_closure b hZ ha hconst hy))
    rwa [D.semiOrbit_unique b hsurj hηt hμ'] at hη
  have hge : μ - y ∈ b.corootCone := by
    obtain ⟨z, hz⟩ := hZ.prop.2.nonempty
    obtain ⟨g, hg, rfl⟩ := hZ.prop.1 hz
    obtain ⟨η, hη, hle, hηy⟩ := V.tpow_mem_schubertUnion b hsurj hμ hg.1 ⟨μ, hμ, h0 μ, hg.2⟩
    rwa [← D.arcCell_unique b hsurj hy hη (D.tpow_mem_arcCell y) hηy] at hle
  exact sub_eq_zero.1 (b.eq_zero_of_mem_corootCone hle (by rwa [neg_sub]))

end HopfAlgebra.CellDatum
