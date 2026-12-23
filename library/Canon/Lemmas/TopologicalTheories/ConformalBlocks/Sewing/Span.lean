/-
Finitely many tensors span the coinvariants of a family of tuples, uniformly in the parameter.
-/
import Canon.Lemmas.ConformalBlock.Finiteness.OrderedMonomials
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.Curves
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.RingTheory.Nakayama

/-!
# Spanning the coinvariants of a family

Let `E` be a set of families of tuples of Laurent series with coefficients in an algebra `R` of
functions of a parameter, reaching every monomial up to poles of bounded order.  Then finitely
many tensors span the tensor product modulo the relations of the families, with coefficients in
`R`.  If some tensors span at one value `p₀` of the parameter, they span, with coefficients in `R`,
after multiplication by one function with value one at `p₀`.

## Main definitions

* `FarTopology.ConformalBlocks.familyRelations`: the relations at a value of the parameter.
* `FarTopology.ConformalBlocks.relationCurves`: the relations with coefficients in `R`.

## Main results

* `FarTopology.ConformalBlocks.exists_span_modulo_relationCurves`.
* `FarTopology.ConformalBlocks.exists_smul_mem_of_span_at`.
-/

noncomputable section

open scoped TensorProduct
open CFT LieAlgebra LieAlgebra.AffineLaurent Submodule

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FarTopology.ConformalBlocks.parameterCommRing

namespace FarTopology.ConformalBlocks

variable {P : Type*} {R : Subalgebra ℂ (P → ℂ)}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {κ : LinearMap.BilinForm ℂ g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ}
  {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]

section Relations

variable (ρ : ∀ i, LevelModule hκ hκs ℓ (H i)) (E : Set (seriesFamilies R ι))

/-- The relations of the families of `E` at one value of the parameter. -/
def familyRelations (t : P) : Submodule ℂ (⨂[ℂ] i, H i) :=
  span ℂ {w | ∃ c ∈ E, ∃ x v, w = tupleAction ρ (c.1 t) x v}

variable {ρ} (hsm : ∀ i, IsSmoothModule (ρ i))

/-- The relations of the families of `E` with coefficients in `R`. -/
def relationCurves : Submodule R (parameterCurves R (⨂[ℂ] i, H i)) :=
  span R {F | ∃ c ∈ E, ∃ x v, F = familyAction hsm x c (constCurve R v)}

variable {E}

/-- A family of `E` takes every curve into the relations. -/
theorem familyAction_mem_relationCurves {c : seriesFamilies R ι} (hc : c ∈ E) (x : g)
    (F : parameterCurves R (⨂[ℂ] i, H i)) : familyAction hsm x c F ∈ relationCurves E hsm := by
  induction F using curve_induction with
  | const v => exact subset_span ⟨c, hc, x, v, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add F G hF hG => rw [map_add]; exact add_mem hF hG
  | smul r F hF => rw [map_smul]; exact smul_mem _ r hF

/-- A relation with coefficients in `R` is a relation at each value of the parameter. -/
theorem apply_mem_familyRelations {F : parameterCurves R (⨂[ℂ] i, H i)}
    (hF : F ∈ relationCurves E hsm) (t : P) : F.1 t ∈ familyRelations ρ E t := by
  induction hF using span_induction with
  | mem F hF =>
    obtain ⟨c, hc, x, v, rfl⟩ := hF
    exact subset_span ⟨c, hc, x, v, rfl⟩
  | zero => exact zero_mem _
  | add F G _ _ hF hG => exact add_mem hF hG
  | smul r F _ hF => exact smul_mem _ (r.1 t) hF

/-- A relation at one value extends to a relation with coefficients in `R`. -/
theorem exists_relationCurve {t : P} {w : ⨂[ℂ] i, H i} (hw : w ∈ familyRelations ρ E t) :
    ∃ F ∈ relationCurves E hsm, F.1 t = w := by
  induction hw using span_induction with
  | mem w hw =>
    obtain ⟨c, hc, x, v, rfl⟩ := hw
    exact ⟨_, subset_span ⟨c, hc, x, v, rfl⟩, rfl⟩
  | zero => exact ⟨0, zero_mem _, rfl⟩
  | add w w' _ _ hw hw' =>
    obtain ⟨F, hF, rfl⟩ := hw
    obtain ⟨G, hG, rfl⟩ := hw'
    exact ⟨F + G, add_mem hF hG, rfl⟩
  | smul a w _ hw =>
    obtain ⟨F, hF, rfl⟩ := hw
    exact ⟨algebraMap ℂ R a • F, smul_mem _ _ hF, rfl⟩

end Relations

variable {ρ : ∀ i, LevelModule hκ hκs ℓ (H i)} (hsm : ∀ i, IsSmoothModule (ρ i))

/-- A subspace holding the tensors of generating subspaces and stable under all loops at single
points is everything. -/
theorem eq_top_of_loopMap_mem {V : ∀ i, Submodule ℂ (H i)}
    (hgen : ∀ i, ∀ N : Submodule ℂ (H i), V i ≤ N → (∀ (c : LaurentSeries ℂ) (x : g), ∀ v ∈ N,
      (ρ i).toLieHom (loop hκ hκs (c ⊗ₜ x)) v ∈ N) → N = ⊤)
    {N : Submodule ℂ (⨂[ℂ] i, H i)}
    (hVN : ∀ v : ∀ i, H i, (∀ i, v i ∈ V i) → PiTensorProduct.tprod ℂ v ∈ N)
    (hN : ∀ i c x, ∀ w ∈ N, loopMap ρ i c x w ∈ N) : N = ⊤ := by
  rw [← top_le_iff, ← PiTensorProduct.span_tprod_eq_top, span_le]
  rintro _ ⟨v, rfl⟩
  suffices h : ∀ (s : Finset ι) (v : ∀ i, H i), (∀ i ∉ s, v i ∈ V i) →
      PiTensorProduct.tprod ℂ v ∈ N from
    h Finset.univ v fun i hi => (hi (Finset.mem_univ i)).elim
  intro s
  induction s using Finset.induction with
  | empty => exact fun v hv => hVN v fun i => hv i (Finset.notMem_empty i)
  | insert a s _ ih =>
    intro v hv
    have h := hgen a (N.comap ((PiTensorProduct.tprod ℂ).toLinearMap v a)) (fun y hy => ih _
      fun i hi => ?_) fun c x y hy => ?_
    · simpa using (h ▸ mem_top : v a ∈ N.comap ((PiTensorProduct.tprod ℂ).toLinearMap v a))
    · rcases eq_or_ne i a with rfl | h
      · simpa using hy
      · simpa [Function.update_of_ne h] using hv i (by simp [h, hi])
    · simpa [loopMap_apply, factorMap_tprod] using hN a c x _ hy

/-- The operators of the families of loops and the identity, with coefficients in `R`. -/
def familySpan : Submodule R (Module.End R (parameterCurves R (⨂[ℂ] i, H i))) :=
  span R (insert 1 {T | ∃ x c, T = familyAction hsm x c})

/-- A family acts in `familySpan`. -/
theorem familyAction_mem_familySpan (x : g) (c : seriesFamilies R ι) :
    familyAction hsm x c ∈ familySpan (R := R) hsm :=
  subset_span (Or.inr ⟨x, c, rfl⟩)

/-- The operators are closed under commutators. -/
theorem familySpan_commutator {a b : Module.End R (parameterCurves R (⨂[ℂ] i, H i))}
    (ha : a ∈ familySpan hsm) (hb : b ∈ familySpan hsm) : a * b - b * a ∈ familySpan hsm := by
  refine span_induction₂ (p := fun a b _ _ => a * b - b * a ∈ familySpan hsm)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
  · rintro _ _ (rfl | ⟨x, c, rfl⟩) hy
    · simp
    rcases hy with rfl | ⟨y, d, rfl⟩
    · simp
    rw [familyAction_commutator]
    exact add_mem (familyAction_mem_familySpan hsm _ _)
      (smul_mem _ _ (subset_span (Or.inl rfl)))
  · intro y _; simp
  · intro x _; simp
  · intro x y z _ _ _ hxz hyz
    rw [add_mul, mul_add, add_sub_add_comm]; exact add_mem hxz hyz
  · intro x y z _ _ _ hxy hxz
    rw [add_mul, mul_add, add_sub_add_comm]; exact add_mem hxy hxz
  · intro r x y _ _ h
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact smul_mem _ r h
  · intro r x y _ _ h
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact smul_mem _ r h

/-- The operators of the families without poles and the identity. -/
def powerSpan : Submodule R (Module.End R (parameterCurves R (⨂[ℂ] i, H i))) :=
  span R (insert 1 {T | ∃ x c, (∀ t i, ∀ k < 0, (c.1 t i).coeff k = 0) ∧
    T = familyAction hsm x c})

/-- A family with poles of bounded order acts by powers and finitely many monomials, with
coefficients in `R`. -/
theorem familyAction_mem_sup {n : ℤ} {c : seriesFamilies R ι}
    (hc : ∀ t i, ∀ k < n, (c.1 t i).coeff k = 0) (x : g) :
    familyAction hsm x c ∈ powerSpan hsm ⊔ span R {T | ∃ (i : ι) (k : ℤ), n ≤ k ∧ k < 0 ∧
      T = familyAction hsm x (constSeriesFamily R (monomialAt i k))} := by
  set polar : seriesFamilies R ι := ∑ i, ∑ k ∈ Finset.Icc n (-1),
    (⟨_, c.2.2 i k⟩ : R) • constSeriesFamily R (monomialAt i k)
  have hpolar : ∀ t, polar.1 t = ∑ i, ∑ k ∈ Finset.Icc n (-1),
      (c.1 t i).coeff k • monomialAt i k := fun t => by
    simp only [polar, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    rfl
  rw [← sub_add_cancel c polar, map_add]
  refine add_mem (mem_sup_left (subset_span (Or.inr ⟨x, _, fun t j k hk => ?_, rfl⟩)))
    (mem_sup_right ?_)
  · change (c.1 t j - polar.1 t j).coeff k = 0
    rw [HahnSeries.coeff_sub, hpolar, coeff_sum_smul_monomialAt (fun i => (c.1 t i).coeff)]
    split_ifs with h
    · exact sub_self _
    · rw [sub_zero]
      exact hc t j k (by simp only [Finset.mem_Icc] at h; omega)
  · simp only [polar, map_sum, map_smul]
    refine sum_mem fun i _ => sum_mem fun k hk => smul_mem _ _ (subset_span ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
    exact ⟨i, k, h1, by omega, rfl⟩

/-- Powers preserve the constant curves at tensors of stable subspaces. -/
theorem powerSpan_le_compatibleMaps {V : ∀ i, Submodule ℂ (H i)}
    (hstab : ∀ i, ∀ c : LaurentSeries ℂ, (∀ n < 0, c.coeff n = 0) → ∀ x : g, ∀ v ∈ V i,
      (ρ i).toLieHom (loop hκ hκs (c ⊗ₜ x)) v ∈ V i) :
    let W := LinearMap.range (PiTensorProduct.map fun i => (V i).subtype)
    ∀ b ∈ powerSpan (R := R) hsm, ∀ F ∈ span R (constCurve R '' W),
      b F ∈ span R (constCurve R '' W) := by
  intro W b hb
  induction hb using span_induction with
  | mem T hT =>
    intro F hF
    rcases hT with rfl | ⟨x, c, hc, rfl⟩
    · exact hF
    induction hF using span_induction with
    | mem F hF =>
      obtain ⟨w, hw, rfl⟩ := hF
      obtain ⟨M, hM⟩ := exists_tupleAction_eq_sum hsm w
      have hF : familyAction hsm x c (constCurve R w) = ∑ i, ∑ k ∈ Finset.Icc 0 M,
          (⟨_, c.2.2 i k⟩ : R) • constCurve R (tupleAction ρ (monomialAt i k) x w) :=
        Subtype.ext <| funext fun t => by
          simp only [familyAction_apply, constCurve_apply, hM 0 M le_rfl (c.1 t) x (hc t),
            AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
          rfl
      rw [hF]
      refine sum_mem fun i _ => sum_mem fun k hk => smul_mem _ _ (subset_span ⟨_, ?_, rfl⟩)
      have hmono : ∀ n < 0, (HahnSeries.single k (1 : ℂ) : LaurentSeries ℂ).coeff n = 0 :=
        fun n hn => HahnSeries.coeff_single_of_ne (by have := (Finset.mem_Icc.1 hk).1; omega)
      obtain ⟨u, rfl⟩ := hw
      suffices h : (LinearMap.range (PiTensorProduct.map fun i => (V i).subtype)).comap
          (tupleAction ρ (monomialAt i k) x ∘ₗ
            PiTensorProduct.map fun i => (V i).subtype) = ⊤ from
        (h ▸ mem_top : u ∈ _)
      rw [← top_le_iff, ← PiTensorProduct.span_tprod_eq_top, span_le]
      rintro _ ⟨v, rfl⟩
      refine ⟨PiTensorProduct.tprod ℂ (Function.update v i
        ⟨_, hstab i _ hmono x _ (v i).2⟩), ?_⟩
      simp only [LinearMap.comp_apply, PiTensorProduct.map_tprod, monomialAt, tupleAction_single,
        loopMap_apply, factorMap_tprod, subtype_apply]
      exact congrArg (PiTensorProduct.tprod ℂ) (funext fun j => by
        rcases eq_or_ne j i with rfl | h <;> simp [*])
    | zero => rw [map_zero]; exact zero_mem _
    | add F G _ _ hF hG => rw [map_add]; exact add_mem hF hG
    | smul r F _ hF => rw [map_smul]; exact smul_mem _ r hF
  | zero => intro F _; exact zero_mem _
  | add a b _ _ ha hb => intro F hF; exact add_mem (ha F hF) (hb F hF)
  | smul r a _ ha => intro F hF; exact smul_mem _ r (ha F hF)

/-- The constant curves of a finitely generated subspace form a finitely generated submodule. -/
theorem fg_span_image_constCurve {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Submodule ℂ V}
    (hW : W.FG) : (span R (constCurve R '' (W : Set V))).FG := by
  classical
  obtain ⟨s, rfl⟩ := hW
  refine ⟨s.image (constCurve R), le_antisymm (span_mono ?_) (span_le.2 ?_)⟩
  · rw [Finset.coe_image]
    exact Set.image_mono subset_span
  · rintro _ ⟨w, hw, rfl⟩
    induction hw using span_induction with
    | mem w hw => exact subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hw))
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha => exact smul_mem _ (algebraMap ℂ R r) ha

/-- A finitely generated submodule of curves lies in the span of finitely many constant ones. -/
theorem exists_finset_le_span_constCurve {V : Type*} [AddCommGroup V] [Module ℂ V]
    {U : Submodule R (parameterCurves R V)} (hU : U.FG) :
    ∃ u : Finset V, U ≤ span R (constCurve R '' (u : Set V)) := by
  classical
  obtain ⟨G, rfl⟩ := hU
  have h : ∀ F : parameterCurves R V,
      ∃ u : Finset V, F ∈ span R (constCurve R '' (u : Set V)) := by
    intro F
    induction F using curve_induction with
    | const v => exact ⟨{v}, subset_span ⟨v, Finset.mem_singleton_self v, rfl⟩⟩
    | zero => exact ⟨∅, zero_mem _⟩
    | add F F' hF hF' =>
      obtain ⟨u, hu⟩ := hF
      obtain ⟨u', hu'⟩ := hF'
      exact ⟨u ∪ u', add_mem (span_mono (Set.image_mono (Finset.coe_subset.2
        Finset.subset_union_left)) hu) (span_mono (Set.image_mono (Finset.coe_subset.2
        Finset.subset_union_right)) hu')⟩
    | smul r F hF => exact ⟨_, smul_mem _ r hF.choose_spec⟩
  choose u hu using h
  exact ⟨G.biUnion u, span_le.2 fun F hF => span_mono (Set.image_mono (Finset.coe_subset.2
    (Finset.subset_biUnion_of_mem u hF))) (hu F)⟩

/-- A spanning set of a finite-dimensional space holds a finite spanning set. -/
theorem exists_finset_span_eq_top {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {s : Set V} (hs : span ℂ s = ⊤) : ∃ T : Finset V, ↑T ⊆ s ∧ span ℂ (T : Set V) = ⊤ := by
  classical
  obtain ⟨b, hb⟩ := (Module.finite_def.1 inferInstance : (⊤ : Submodule ℂ V).FG)
  choose T hTs hT using fun y : b =>
    mem_span_finite_of_mem_span (hs ▸ mem_top : (y : V) ∈ span ℂ s)
  refine ⟨b.attach.biUnion T, by simpa using hTs, top_unique (hb.ge.trans (span_le.2 ?_))⟩
  exact fun y hy => span_mono (Finset.coe_subset.2
    (Finset.subset_biUnion_of_mem T (Finset.mem_attach b ⟨y, hy⟩))) (hT ⟨y, hy⟩)

/-- The monomials with poles of order at most `-n₀`, for elements of a finite set. -/
def monomialFamilies (n₀ : ℤ) (T : Set g) :
    Set (Module.End R (parameterCurves R (⨂[ℂ] i, H i))) :=
  {a | ∃ (i : ι) (k : ℤ) (x : g), n₀ ≤ k ∧ k < 0 ∧ x ∈ T ∧
    a = familyAction hsm x (constSeriesFamily R (monomialAt i k))}

/-- The monomials of bounded order for a finite set are finitely many. -/
theorem finite_monomialFamilies (n₀ : ℤ) {T : Set g} (hT : T.Finite) :
    (monomialFamilies (R := R) hsm n₀ T).Finite :=
  (((Set.finite_univ (α := ι)).prod ((Set.finite_Icc n₀ 0).prod hT)).image fun p =>
    familyAction hsm p.2.2 (constSeriesFamily R (monomialAt p.1 p.2.1))).subset
      fun _ ⟨i, k, x, h1, h2, hx, ha⟩ => ⟨(i, k, x), ⟨trivial, ⟨h1, h2.le⟩, hx⟩, ha.symm⟩

/-- The monomials of bounded order at every element are combinations of those at a spanning
set. -/
theorem monomial_mem_span {n₀ : ℤ} {T : Set g} (hT : span ℂ T = ⊤) (x : g) (i : ι) {k : ℤ}
    (hk : n₀ ≤ k) (hk0 : k < 0) : familyAction hsm x (constSeriesFamily R (monomialAt i k)) ∈
      span R (monomialFamilies (R := R) hsm n₀ T) := by
  have hx : x ∈ span ℂ T := hT ▸ mem_top
  induction hx using span_induction with
  | mem x hx => exact subset_span ⟨i, k, x, hk, hk0, hx, rfl⟩
  | zero => rw [familyAction_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [familyAction_add]; exact add_mem ha hb
  | smul r a _ ha => rw [familyAction_smul]; exact smul_mem _ _ ha

/-- Every operator is one of the families of `E`, a power and monomials of bounded order. -/
theorem familySpan_le_sup {n₀ : ℤ} {T : Set g} (hT : span ℂ T = ⊤)
    {E : Set (seriesFamilies R ι)}
    (hE : ∀ i, ∀ k < 0, ∃ c ∈ E, ∀ t j, ∀ n < n₀, (monomialAt i k j - c.1 t j).coeff n = 0) :
    familySpan hsm ≤ span R {a | ∃ x, ∃ c ∈ E, a = familyAction hsm x c} ⊔ powerSpan hsm ⊔
      span R (monomialFamilies (R := R) hsm n₀ T) := by
  refine span_le.2 ?_
  rintro _ (rfl | ⟨x, c, rfl⟩)
  · exact mem_sup_left (mem_sup_right (subset_span (Or.inl rfl)))
  obtain ⟨N, hN⟩ := c.2.1
  refine SetLike.le_def.1 (sup_le (le_sup_right.trans le_sup_left) (span_le.2 ?_))
    (familyAction_mem_sup hsm hN x)
  rintro _ ⟨i, k, -, hk, rfl⟩
  obtain ⟨e, he, hen⟩ := hE i k hk
  rw [SetLike.mem_coe, ← add_sub_cancel e (constSeriesFamily R (monomialAt i k)), map_add]
  refine add_mem (mem_sup_left (mem_sup_left (subset_span ⟨x, e, he, rfl⟩))) ?_
  refine SetLike.le_def.1 (sup_le (le_sup_right.trans le_sup_left) (span_le.2 ?_))
    (familyAction_mem_sup hsm (c := constSeriesFamily R (monomialAt i k) - e) hen x)
  rintro _ ⟨j, l, hl, hl0, rfl⟩
  exact mem_sup_right (monomial_mem_span hsm hT x j hl hl0)

/-- Locally nilpotent monomials act locally nilpotently on curves. -/
theorem exists_monomial_pow_eq_zero {i : ι} {n : ℕ} {x : g}
    (hnil : ∀ v : H i, ∃ k,
      ((ρ i).toLieHom (loop hκ hκs (HahnSeries.single (-(n + 1 : ℤ)) (1 : ℂ) ⊗ₜ x)) ^ k) v = 0)
    (F : parameterCurves R (⨂[ℂ] i, H i)) :
    ∃ m, (familyAction hsm x (constSeriesFamily R (monomialAt i (-(n + 1 : ℤ)))) ^ m) F = 0 := by
  induction F using curve_induction with
  | const v =>
    obtain ⟨m, hm⟩ := exists_factorMap_pow_eq_zero (H := H) hnil v
    refine ⟨m, ?_⟩
    have h : ∀ m, (familyAction hsm x (constSeriesFamily R (monomialAt i (-(n + 1 : ℤ)))) ^ m)
        (constCurve R v) = constCurve R ((factorMap H i ((ρ i).toLieHom
          (loop hκ hκs (HahnSeries.single (-(n + 1 : ℤ)) (1 : ℂ) ⊗ₜ x))) ^ m) v) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        refine Subtype.ext (funext fun t => ?_)
        rw [pow_succ', Module.End.mul_apply, ih, familyAction_apply, constSeriesFamily_apply,
          constCurve_apply, constCurve_apply, pow_succ', Module.End.mul_apply, monomialAt,
          tupleAction_single, loopMap_apply]
    rw [h, hm, constCurve_zero]
  | zero => exact ⟨0, rfl⟩
  | add F G hF hG =>
    obtain ⟨p, hp⟩ := hF
    obtain ⟨q, hq⟩ := hG
    refine ⟨p + q, ?_⟩
    rw [map_add]
    nth_rw 1 [add_comm p q]
    rw [pow_add, pow_add, Module.End.mul_apply, Module.End.mul_apply, hp, hq, map_zero, map_zero,
      add_zero]
  | smul r F hF =>
    obtain ⟨p, hp⟩ := hF
    exact ⟨p, by rw [map_smul, hp, smul_zero]⟩

/-- Constant curves of generating tensors generate all curves under the families. -/
theorem eq_top_of_familySpan_mem {V : ∀ i, Submodule ℂ (H i)}
    (hgen : ∀ i, ∀ N : Submodule ℂ (H i), V i ≤ N → (∀ (c : LaurentSeries ℂ) (x : g), ∀ v ∈ N,
      (ρ i).toLieHom (loop hκ hκs (c ⊗ₜ x)) v ∈ N) → N = ⊤)
    {N : Submodule R (parameterCurves R (⨂[ℂ] i, H i))}
    (hWN : span R (constCurve R ''
      (LinearMap.range (PiTensorProduct.map fun i => (V i).subtype) : Set (⨂[ℂ] i, H i))) ≤ N)
    (hN : ∀ a ∈ familySpan hsm, ∀ F ∈ N, a F ∈ N) : N = ⊤ := by
  let N₀ : Submodule ℂ (⨂[ℂ] i, H i) :=
    { carrier := {h | constCurve R h ∈ N}
      zero_mem' := N.zero_mem
      add_mem' := fun ha hb => N.add_mem ha hb
      smul_mem' := fun a _ hb => N.smul_mem (algebraMap ℂ R a) hb }
  have h₀ : N₀ = ⊤ := eq_top_of_loopMap_mem hgen
    (fun v hv => hWN (subset_span ⟨_, ⟨PiTensorProduct.tprod ℂ fun i => (⟨v i, hv i⟩ : V i),
      PiTensorProduct.map_tprod _ _⟩, rfl⟩)) fun i c x w hw => by
    have h := hN _ (familyAction_mem_familySpan hsm x (constSeriesFamily R (Pi.single i c))) _ hw
    have e : familyAction hsm x (constSeriesFamily R (Pi.single i c)) (constCurve R w) =
        constCurve R (loopMap ρ i c x w) := Subtype.ext <| funext fun t => by
      rw [familyAction_apply, constSeriesFamily_apply, constCurve_apply, tupleAction_single,
        constCurve_apply]
    exact (e ▸ h : constCurve R (loopMap ρ i c x w) ∈ N)
  refine top_unique (span_range_constCurve (R := R).ge.trans (span_le.2 ?_))
  rintro _ ⟨v, rfl⟩
  exact (h₀ ▸ mem_top : v ∈ N₀)

include hsm in
/-- **Finitely many tensors span modulo the relations of a family**, with coefficients in the
algebra of parameter functions. -/
theorem exists_span_modulo_relationCurves [Module.Finite ℂ g]
    {V : ∀ i, Submodule ℂ (H i)} (hV : ∀ i, (V i).FG)
    (hstab : ∀ i, ∀ c : LaurentSeries ℂ, (∀ n < 0, c.coeff n = 0) → ∀ x : g, ∀ v ∈ V i,
      (ρ i).toLieHom (loop hκ hκs (c ⊗ₜ x)) v ∈ V i)
    (hgen : ∀ i, ∀ N : Submodule ℂ (H i), V i ≤ N → (∀ (c : LaurentSeries ℂ) (x : g), ∀ v ∈ N,
      (ρ i).toLieHom (loop hκ hκs (c ⊗ₜ x)) v ∈ N) → N = ⊤)
    {Nil : Set g} (hspan : span ℂ Nil = ⊤)
    (hnil : ∀ i, ∀ x ∈ Nil, ∀ (n : ℕ) (v : H i), ∃ k,
      ((ρ i).toLieHom (loop hκ hκs (HahnSeries.single (-(n + 1 : ℤ)) (1 : ℂ) ⊗ₜ x)) ^ k) v = 0)
    {E : Set (seriesFamilies R ι)} {n₀ : ℤ}
    (hE : ∀ i, ∀ k < 0, ∃ c ∈ E, ∀ t j, ∀ n < n₀, (monomialAt i k j - c.1 t j).coeff n = 0) :
    ∃ u : Finset (⨂[ℂ] i, H i),
      relationCurves E hsm ⊔ span R (constCurve R '' (u : Set (⨂[ℂ] i, H i))) = ⊤ := by
  have : ∀ i, Module.Finite ℂ (V i) := fun i => Module.Finite.iff_fg.2 (hV i)
  obtain ⟨T, hTN, hT⟩ := exists_finset_span_eq_top hspan
  have hW : (LinearMap.range (PiTensorProduct.map fun i => (V i).subtype)).FG :=
    Module.Finite.iff_fg.1 inferInstance
  have hA : span R {a | ∃ x, ∃ c ∈ E, a = familyAction hsm x c} ≤ familySpan hsm :=
    span_le.2 fun a ⟨x, c, _, ha⟩ => ha ▸ familyAction_mem_familySpan hsm x c
  have hB : powerSpan (R := R) hsm ≤ familySpan hsm :=
    span_mono <| Set.insert_subset_insert fun a ⟨x, c, _, ha⟩ => ⟨x, c, ha⟩
  have hS : monomialFamilies (R := R) hsm n₀ T ⊆ familySpan (R := R) hsm := by
    rintro _ ⟨i, k, x, -, -, -, rfl⟩
    exact familyAction_mem_familySpan hsm x _
  have hnilS : ∀ f ∈ monomialFamilies (R := R) hsm n₀ (T : Set g),
      ∀ F, ∃ n, (f ^ n) F = 0 := by
    rintro _ ⟨i, k, x, -, hk, hx, rfl⟩ F
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n + 1 : ℤ) := ⟨(-k - 1).toNat, by omega⟩
    exact exists_monomial_pow_eq_zero hsm (hnil i x (hTN hx) n) F
  obtain ⟨U, hU, htop⟩ := Module.End.exists_fg_sup_map₂_eq_top
    (𝓛 := familySpan (R := R) hsm) (fun a ha b hb => familySpan_commutator hsm ha hb) hA hB hS
    hnilS (fg_span (finite_monomialFamilies hsm n₀ T.finite_toSet)) le_rfl
    (familySpan_le_sup hsm hT hE) (fg_span_image_constCurve hW)
    (powerSpan_le_compatibleMaps hsm hstab)
    (fun N hWN hN => eq_top_of_familySpan_mem hsm hgen hWN hN)
  obtain ⟨u, hu⟩ := exists_finset_le_span_constCurve hU
  refine ⟨u, top_unique (htop.ge.trans (sup_le_sup (map₂_le.2 ?_) hu))⟩
  intro a ha F _
  induction ha using span_induction with
  | mem a ha => obtain ⟨x, c, hc, rfl⟩ := ha; exact familyAction_mem_relationCurves hsm hc x F
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha => exact smul_mem _ r ha

/-- The value at a point, as a map of rings. -/
def evalParameter (p₀ : P) : R →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) p₀).comp R.val.toRingHom

/-- A curve minus its value at a point has coefficients vanishing there. -/
theorem sub_constCurve_mem (p₀ : P) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : parameterCurves R V) :
    F - constCurve R (F.1 p₀) ∈ RingHom.ker (evalParameter (R := R) p₀) •
      (⊤ : Submodule R (parameterCurves R V)) := by
  induction F using curve_induction with
  | const v => rw [constCurve_apply, sub_self]; exact zero_mem _
  | zero => exact (sub_zero (0 : parameterCurves R V)).symm ▸ zero_mem _
  | add F G hF hG =>
    have h : F + G - constCurve R ((F + G).1 p₀) =
        (F - constCurve R (F.1 p₀)) + (G - constCurve R (G.1 p₀)) :=
      Subtype.ext <| funext fun t => add_sub_add_comm (F.1 t) (G.1 t) (F.1 p₀) (G.1 p₀)
    rw [h]
    exact add_mem hF hG
  | smul r F hF =>
    have h : r • F - constCurve R ((r • F).1 p₀) = r • (F - constCurve R (F.1 p₀)) +
        (r - algebraMap ℂ R (r.1 p₀)) • constCurve R (F.1 p₀) := by
      rw [smul_sub, sub_smul, sub_add_sub_cancel]
      rfl
    rw [h]
    refine add_mem (smul_mem _ r hF) (smul_mem_smul ?_ mem_top)
    exact sub_self (r.1 p₀)

/-- **Tensors spanning at one value of the parameter span near it**: after multiplication by one
function with value one there, with coefficients in `R`. -/
theorem exists_smul_mem_of_span_at {E : Set (seriesFamilies R ι)} {u : Finset (⨂[ℂ] i, H i)}
    (hu : relationCurves E hsm ⊔ span R (constCurve R '' (u : Set (⨂[ℂ] i, H i))) = ⊤)
    {p₀ : P} {s : Set (⨂[ℂ] i, H i)} (hs : familyRelations ρ E p₀ ⊔ span ℂ s = ⊤) :
    ∃ δ : R, δ.1 p₀ = 1 ∧
      ∀ F, δ • F ∈ relationCurves E hsm ⊔ span R (constCurve R '' s) := by
  classical
  set S := relationCurves E hsm ⊔ span R (constCurve R '' s)
  have hfg : (⊤ : Submodule R (parameterCurves R (⨂[ℂ] i, H i) ⧸ S)).FG := by
    refine ⟨(u.image (constCurve R)).image S.mkQ, top_unique ?_⟩
    rw [Finset.coe_image, ← map_span, Finset.coe_image]
    have h := congrArg (Submodule.map S.mkQ) hu
    rw [Submodule.map_sup, Submodule.map_top, range_mkQ] at h
    rw [← h]
    refine sup_le ?_ le_rfl
    exact ((LinearMap.le_ker_iff_map).1 (by rw [ker_mkQ]; exact le_sup_left)).le.trans bot_le
  have hle : (⊤ : Submodule R (parameterCurves R (⨂[ℂ] i, H i) ⧸ S)) ≤
      RingHom.ker (evalParameter (R := R) p₀) • ⊤ := by
    intro y _
    obtain ⟨F, rfl⟩ := S.mkQ_surjective y
    obtain ⟨w, hw, z, hz, hwz⟩ := mem_sup.1 (hs ▸ mem_top : F.1 p₀ ∈ _)
    obtain ⟨G, hG, rfl⟩ := exists_relationCurve hsm hw
    have hz' : constCurve R z ∈ span R (constCurve R '' s) := by
      clear hwz
      induction hz using span_induction with
      | mem z hz => exact subset_span ⟨z, hz, rfl⟩
      | zero => exact zero_mem _
      | add a b _ _ ha hb => exact add_mem ha hb
      | smul r a _ ha => exact smul_mem _ (algebraMap ℂ R r) ha
    have h0 : (F - G - constCurve R z).1 p₀ = 0 := by
      change F.1 p₀ - G.1 p₀ - z = 0
      rw [← hwz]
      abel
    have hmem := sub_constCurve_mem (R := R) p₀ (F - G - constCurve R z)
    rw [h0, constCurve_zero, sub_zero] at hmem
    have hcong : S.mkQ F = S.mkQ (F - G - constCurve R z) := (Submodule.Quotient.eq S).2 <| by
      rw [show F - (F - G - constCurve R z) = G + constCurve R z by abel]
      exact add_mem (mem_sup_left hG) (mem_sup_right hz')
    rw [hcong, ← range_mkQ S, ← Submodule.map_top, ← Submodule.map_smul'']
    exact mem_map_of_mem hmem
  obtain ⟨r, hr, hann⟩ :=
    exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ _ hfg hle
  refine ⟨r, ?_, fun F => ?_⟩
  · exact sub_eq_zero.1 hr
  · rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact hann _ mem_top

/-- Where the function does not vanish the tensors span modulo the relations. -/
theorem familyRelations_sup_span_eq_top {E : Set (seriesFamilies R ι)}
    {s : Set (⨂[ℂ] i, H i)} {δ : R}
    (hδ : ∀ F, δ • F ∈ relationCurves E hsm ⊔ span R (constCurve R '' s)) {t : P}
    (ht : δ.1 t ≠ 0) : familyRelations ρ E t ⊔ span ℂ s = ⊤ := by
  refine top_unique fun v _ => ?_
  obtain ⟨F, hF, G, hG, hFG⟩ := mem_sup.1 (hδ (constCurve R v))
  have hG' : G.1 t ∈ span ℂ s := by
    clear hFG
    induction hG using span_induction with
    | mem G hG => obtain ⟨w, hw, rfl⟩ := hG; exact subset_span hw
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha => exact smul_mem _ (r.1 t) ha
  have h : δ.1 t • v ∈ familyRelations ρ E t ⊔ span ℂ s := by
    rw [show δ.1 t • v = F.1 t + G.1 t from (congrArg (fun X => X.1 t) hFG).symm]
    exact add_mem (mem_sup_left (apply_mem_familyRelations hsm hF t)) (mem_sup_right hG')
  simpa [smul_smul, inv_mul_cancel₀ ht] using smul_mem _ (δ.1 t)⁻¹ h

end FarTopology.ConformalBlocks
