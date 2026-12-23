/-
Chart ratios of coherent modules on projective varieties.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Pushforward
import Canon.AlgebraicGeometry.EquivariantSheaf.SmoothVariety
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CechSystemModule
import Canon.Lemmas.ClassicalLanglands.Coherent.GradedCech.ChartSystem

/-!
# Chart ratios of coherent modules on projective varieties

The charts of a projective variety `X` are the loci where a coordinate is not zero, and the
functions on a chart are finite over the ratios of the coordinates.  So over each open of `Y` the
sections of a coherent module on `X × Y` over the intersections of the charts carry projective
chart ratios.

## Main results

* `exists_generators_of_finite_adjoin`: generation under the ratios alone.
* `FurtherTheory.EquivariantSheaf.nonempty_chartRatios`: the chart ratios.
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram

noncomputable section

/-- A module that is finitely generated under two commuting rings is so under the first ring and
elements over whose algebra the second ring is finite. -/
theorem exists_generators_of_finite_adjoin {k B R M κ : Type*} [CommRing k] [CommRing B] [CommRing R]
    [Algebra k B] [Algebra k R] [AddCommGroup M] [Module B M] [Module R M] [SMulCommClass R B M]
    (hk : ∀ (a : k) (x : M), algebraMap k R a • x = algebraMap k B a • x) (r : κ → R)
    [Module.Finite (Algebra.adjoin k (Set.range r)) R] {s : ℕ} (y : Fin s → M)
    (hy : ∀ p : Submodule B M, (∀ i, y i ∈ p) → (∀ (a : R), ∀ z ∈ p, a • z ∈ p) → p = ⊤) :
    ∃ (t : ℕ) (x : Fin t → M), ∀ p : Submodule B M, (∀ i, x i ∈ p) →
      (∀ i, ∀ z ∈ p, r i • z ∈ p) → p = ⊤ := by
  obtain ⟨t, c, hc⟩ := Module.Finite.exists_fin (R := Algebra.adjoin k (Set.range r)) (M := R)
  refine ⟨t * s, fun i => c (finProdFinEquiv.symm i).1 • y (finProdFinEquiv.symm i).2,
    fun p hp hr => ?_⟩
  have hadjoin : ∀ a ∈ Algebra.adjoin k (Set.range r), ∀ z ∈ p, a • z ∈ p := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem a ha => obtain ⟨i, rfl⟩ := ha; exact hr i
    | algebraMap a => exact fun z hz => hk a z ▸ p.smul_mem _ hz
    | add a b _ _ ha hb => exact fun z hz => add_smul a b z ▸ p.add_mem (ha z hz) (hb z hz)
    | mul a b _ _ ha hb => exact fun z hz => mul_smul a b z ▸ ha _ (hb z hz)
  let q : Submodule B M :=
    { carrier := {z | ∀ a : R, a • z ∈ p}
      add_mem' := fun {u v} hu hv a => (smul_add a u v).symm ▸ p.add_mem (hu a) (hv a)
      zero_mem' := fun a => (smul_zero (A := M) a).symm ▸ p.zero_mem
      smul_mem' := fun b z hz a => (smul_comm a b z).symm ▸ p.smul_mem b (hz a) }
  have hq : q = ⊤ := hy q (fun i a => ?_) fun a z hz b => mul_smul b a z ▸ hz (b * a)
  · exact top_unique fun z _ => one_smul R z ▸ (hq ▸ Submodule.mem_top : z ∈ q) 1
  · have ha : a ∈ Submodule.span (Algebra.adjoin k (Set.range r)) (Set.range c) := hc ▸ trivial
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨m, rfl⟩ := ha; simpa using hp (finProdFinEquiv (m, i))
    | zero => exact (zero_smul R (y i)).symm ▸ p.zero_mem
    | add a b _ _ ha hb => exact add_smul a b (y i) ▸ p.add_mem ha hb
    | smul a b _ hb => exact mul_smul (a : R) b (y i) ▸ hadjoin a a.2 _ hb

namespace FurtherTheory.EquivariantSheaf

variable {ι : Type} [Fintype ι] [Nonempty ι] {X : GradedRingDiagram {s : Finset ι // s.Nonempty}}
  {Q : Type} [Preorder Q] {Y : GradedRingDiagram Q}

/-- An intersection of charts lies in each of them. -/
theorem chart_le_chartPos {S : Finset ι} {j : ι} (hj : j ∈ S) : chart j ≤ chartPos S := by
  rw [chartPos_of_nonempty ⟨j, hj⟩]
  exact Finset.singleton_subset_iff.2 hj

attribute [local instance] cechModule

/-- **A coherent module on `X × Y` carries the chart ratios**, if `X` is projective. -/
theorem nonempty_chartRatios [hX : IsSmoothProjective X] (V : Q) (M : (X.prod Y).Modules)
    (hM : IsCoherent M) :
    Nonempty (GradedCech.ChartRatios ((cechSystem (X := X) (Y := Y) chartPos
      (fun hS h => chartPos_mono hS h) V).obj M)) := by
  classical
  obtain ⟨r, r_self, r_mul, r_away, r_finite⟩ := hX.exists_ratio
  let : ∀ S, Module (X.ring (chartPos S)) (((cechSystem (X := X) (Y := Y) chartPos
      (fun hS h => chartPos_mono hS h) V).obj M).obj S) := fun S =>
    cechModule (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) V M S
  have : ∀ S, SMulCommClass (X.ring (chartPos S)) (Y.ring V) (((cechSystem (X := X) (Y := Y)
      chartPos (fun hS h => chartPos_mono hS h) V).obj M).obj S) := fun S => smulCommClass_cechObj
    (X := X) (Y := Y) (pos := chartPos) (fun hS h => chartPos_mono hS h) V M S
  let ρ (S : Finset ι) (j k : ι) : X.ring (chartPos S) :=
    if hj : j ∈ S then X.res (chart_le_chartPos hj) (r j k) else 1
  have hρ {S : Finset ι} {j : ι} (hj : j ∈ S) (k : ι) :
      ρ S j k = X.res (chart_le_chartPos hj) (r j k) := dif_pos hj
  have res_ρ {S T : Finset ι} (h : S ⊆ T) {j : ι} (hj : j ∈ S) (k : ι) :
      X.res (chartPos_mono ⟨j, hj⟩ h) (ρ S j k) = ρ T j k := by
    rw [hρ hj, hρ (h hj), X.res_trans]
  have hone (j : ι) : chartPos {j} = chart j := chartPos_of_nonempty _
  have haway {S : Finset ι} {j : ι} (hj : j ∈ S) :
      letI := (X.res (chartPos_mono (Finset.singleton_nonempty j)
        (Finset.singleton_subset_iff.2 hj))).toRingHom.toAlgebra
      IsLocalization.Away (∏ l ∈ S, ρ {j} j l) (X.ring (chartPos S)) := by
    have key : ∀ (U : {s : Finset ι // s.Nonempty}) (hU : chart j ≤ U), U = chart j →
        ∀ (T : {s : Finset ι // s.Nonempty}) (h : U ≤ T),
          letI := (X.res h).toRingHom.toAlgebra
          IsLocalization.Away (∏ l ∈ T.1, X.res hU (r j l)) (X.ring T) := by
      rintro _ hU rfl T h
      simpa only [X.res_self] using r_away j T h
    have hS : (chartPos S).1 = S := congrArg Subtype.val (chartPos_of_nonempty ⟨j, hj⟩)
    rw [Finset.prod_congr hS.symm fun l _ => hρ (Finset.mem_singleton_self j) l]
    exact key _ _ (hone j) _ _
  refine ⟨{ ring := fun S => X.ring (chartPos S)
            ratio := ρ
            ratio_self := fun hj => by rw [hρ hj, r_self, map_one]
            ratio_mul := fun k hj hl => by
              rw [hρ hj, hρ hl, hρ hj]
              exact r_mul _ _ _ _ _ _
            res_smul := fun {S T} h {j} hj k x => ?_
            exists_res_eq := fun {S j} hj x => ?_
            exists_smul_eq_zero := fun {S j} hj y hy => ?_
            exists_generators := fun j => ?_ }⟩
  · refine (res_smul_cechObj (X := X) (Y := Y) (pos := chartPos)
      (hpos := fun hS h => chartPos_mono hS h) (V := V) (M := M) h ⟨j, hj⟩ (ρ S j k) x).trans ?_
    rw [res_ρ h hj]
  · obtain ⟨n, y, hy⟩ := IsCoherent.exists_cechRes_eq (X := X) (Y := Y)
      (pos := chartPos) (hpos := fun hS h => chartPos_mono hS h) (V := V) (M := M) hM
      (Finset.singleton_subset_iff.2 hj) (Finset.singleton_nonempty j) _ (haway hj) x
    refine ⟨n, y, hy.trans (congrArg (fun c : X.ring (chartPos S) => c ^ n • x) ?_)⟩
    rw [map_prod]
    exact Finset.prod_congr rfl fun l _ =>
      res_ρ (Finset.singleton_subset_iff.2 hj) (Finset.mem_singleton_self j) l
  · exact IsCoherent.exists_pow_smul_eq_zero (X := X) (Y := Y)
      (pos := chartPos) (hpos := fun hS h => chartPos_mono hS h) (V := V) (M := M) hM
      (Finset.singleton_subset_iff.2 hj) (Finset.singleton_nonempty j) _ (haway hj) y hy
  · obtain ⟨s, y, hy⟩ := IsCoherent.exists_cech_generators (X := X) (Y := Y)
      (pos := chartPos) (hpos := fun hS h => chartPos_mono hS h) (V := V) (M := M) hM j
    have : Module.Finite (Algebra.adjoin ℂ (Set.range (ρ {j} j))) (X.ring (chartPos {j})) := by
      have key : ∀ (U : {s : Finset ι // s.Nonempty}) (hU : chart j ≤ U), U = chart j →
          Module.Finite (Algebra.adjoin ℂ (Set.range fun k => X.res hU (r j k))) (X.ring U) := by
        rintro _ hU rfl
        exact (funext fun k => (X.res_self _ (r j k)).symm : r j = _) ▸ r_finite j
      rw [show ρ {j} j = _ from funext (hρ (Finset.mem_singleton_self j))]
      exact key _ _ (hone j)
    exact exists_generators_of_finite_adjoin (algebraMap_smul_cechObj (X := X) (Y := Y)
      (fun hS h => chartPos_mono hS h) V M {j}) (ρ {j} j) y hy

end FurtherTheory.EquivariantSheaf
