/-
Vector bundles of degree zero that are sums of stable bundles.
-/
import Canon.Lemmas.FurtherNotions.Semistable.Orthogonal
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Action

/-!
# Polystable bundles

A semistable vector bundle of degree zero on a curve is polystable if its subbundles of degree zero
are direct summands.  Stable bundles are polystable, and so are sums and duals of polystable
bundles.  A space of sections of a twist of a polystable bundle that has as many members as its rank
allows is the image of an endomorphism of the bundle.

## Main definitions

* `CurveField.IsPolystableFamily`.

## Main results

* `CurveField.IsLatticeFamily.mem_of_apply_mem`: an injective map of bundles of the same rank and
  degree is an isomorphism.
* `CurveField.IsPolystableFamily.of_isCompl`: sums.
* `CurveField.IsPolystableFamily.of_isOrtho`: duals.
* `CurveField.IsPolystableFamily.exists_end`: spaces of sections.
-/

open AlgebraicSet Module FurtherNotions.Semistable
open LinearMap (BilinForm)

universe u

namespace CurveField

variable {k K V : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] [FiniteDimensional K V]
  {L : Place k K → Submodule k V}

/-- A bundle in a bundle with the same generic fibre and of the same degree is the whole bundle. -/
theorem IsLatticeFamily.eq_of_le {L' : Place k K → Submodule k V} (hL : IsLatticeFamily L)
    (hL' : IsLatticeFamily L') (h : ∀ x, L x ≤ L' x) (hdeg : bundleDegree L' ≤ bundleDegree L) :
    L = L' := by
  have hfin := (hL.finite_setOf_ne (finBasis K V)).union (hL'.finite_setOf_ne (finBasis K V))
  have hc (x : Place k K) : IsCommensurable (L' x) (L x) := by
    obtain ⟨b, hb⟩ := hL.exists_basis x
    obtain ⟨b', hb'⟩ := hL'.exists_basis x
    rw [hb, hb']
    exact (relIndex_basisLattice b b' x).1
  have heq : ∀ x ∉ hfin.toFinset, L x = L' x := fun x hx => by
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hx
    rw [hx.1, hx.2]
  have h1 (x : Place k K) : relIndex (L' x) (L x) = quotDim (L' x) (L x) := by
    rw [relIndex, (isFiniteOver_of_le (h x)).2, Nat.cast_zero, sub_zero]
  have h2 := (chi_eq_add_sum hfin.toFinset heq (fun x _ => hc x) hL.isFiniteFamily).2
  rw [bundleDegree, bundleDegree, h2, Finset.sum_congr rfl fun x _ => h1 x, ← Nat.cast_sum] at hdeg
  have h3 := Finset.sum_eq_zero_iff.1 (show ∑ x ∈ hfin.toFinset, quotDim (L' x) (L x) = 0 by omega)
  refine funext fun x => ?_
  by_cases hx : x ∈ hfin.toFinset
  · have : FiniteDimensional k (L' x ⧸ (L x).comap (L' x).subtype) := (hc x).1
    have h4 := Submodule.Quotient.subsingleton_iff.1 ((finrank_zero_iff (R := k)).1 (h3 x hx))
    exact le_antisymm (h x) (Submodule.comap_subtype_eq_top.1 h4)
  · exact heq x hx

/-- **An injective map of bundles of the same rank and degree** is an isomorphism. -/
theorem IsLatticeFamily.mem_of_apply_mem {V' : Type*} [AddCommGroup V'] [Module k V'] [Module K V']
    [IsScalarTower k K V'] {L' : Place k K → Submodule k V'} (hL : IsLatticeFamily L)
    (hL' : IsLatticeFamily L') {e : V ≃ₗ[K] V'} (h : ∀ x, ∀ v ∈ L x, e v ∈ L' x)
    (hdeg : bundleDegree L' ≤ bundleDegree L) {x : Place k K} {v : V} (hv : e v ∈ L' x) :
    v ∈ L x := by
  let M (x : Place k K) : Submodule k V := (L' x).comap (e.toLinearMap.restrictScalars k)
  have hM : IsLatticeFamily M := hL'.of_equiv e.symm fun x v => by
    rw [Submodule.mem_comap, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      e.apply_symm_apply]
  have := Module.Finite.equiv e
  have h1 : chi L' = chi M :=
    chi_congr hM.isFiniteFamily (e.restrictScalars k) fun _ _ => Iff.rfl
  rw [hL.eq_of_le hM h (by rwa [bundleDegree, ← h1, e.finrank_eq])]
  exact hv

/-- **The projection to a direct summand** of a bundle. -/
theorem IsLatticeFamily.projection_mem (hL : IsLatticeFamily L) {W W' : Submodule K V}
    (h : IsCompl W W')
    (hdeg : bundleDegree L ≤
      bundleDegree (CurveField.restrict L W) + bundleDegree (CurveField.restrict L W'))
    {x : Place k K} {v : V} (hv : v ∈ L x) : W.projection W' h v ∈ L x := by
  have h1 := bundleDegree_restrict_add_quotient hL W'
  refine (hL.restrict W).mem_of_apply_mem (hL.quotient W')
    (e := (Submodule.quotientEquivOfIsCompl W' W h.symm).symm) (fun x w hw => ⟨w, hw, rfl⟩)
    (by linarith) (v := W.projectionOnto W' h v) ⟨v, hv, ?_⟩
  exact (Submodule.Quotient.eq W').2 (Submodule.sub_projection_mem h v)

/-- The intersection and the sum of subbundles of degree zero of a semistable bundle. -/
theorem IsSemistableFamily.bundleDegree_inf_sup (hL : IsSemistableFamily L) {W W' : Submodule K V}
    (h : bundleDegree (CurveField.restrict L W) = 0)
    (h' : bundleDegree (CurveField.restrict L W') = 0) :
    bundleDegree (CurveField.restrict L (W ⊓ W')) = 0 ∧
      bundleDegree (CurveField.restrict L (W ⊔ W')) = 0 := by
  have h1 := bundleDegree_add_le hL.toIsLatticeFamily W W'
  have h2 := hL.bundleDegree_restrict_le (W ⊓ W')
  have h3 := hL.bundleDegree_restrict_le (W ⊔ W')
  omega

variable (L) in
/-- The bundle is semistable of degree zero and its subbundles of degree zero are direct
summands. -/
structure IsPolystableFamily : Prop extends IsSemistableFamily L where
  /-- Subbundles of degree zero have complements of degree zero. -/
  exists_isCompl (W : Submodule K V) : bundleDegree (CurveField.restrict L W) = 0 →
    ∃ W', IsCompl W W' ∧ bundleDegree (CurveField.restrict L W') = 0

/-- The degrees of subbundles of isomorphic bundles. -/
theorem IsLatticeFamily.bundleDegree_restrict_map {V' : Type*} [AddCommGroup V'] [Module k V']
    [Module K V'] [IsScalarTower k K V'] {L' : Place k K → Submodule k V'} (hL : IsLatticeFamily L)
    (e : V ≃ₗ[K] V') (he : ∀ x v, e v ∈ L' x ↔ v ∈ L x) (W : Submodule K V) :
    bundleDegree (CurveField.restrict L' (W.map e.toLinearMap)) =
      bundleDegree (CurveField.restrict L W) := by
  rw [bundleDegree, bundleDegree, ← (e.submoduleMap W).finrank_eq]
  exact congrArg (· - _) (chi_congr (hL.restrict W).isFiniteFamily
    ((e.submoduleMap W).restrictScalars k) fun x v => he x v)

/-- Bundles isomorphic to a semistable bundle of degree zero are semistable of degree zero. -/
theorem IsSemistableFamily.of_equiv {V' : Type*} [AddCommGroup V'] [Module k V'] [Module K V']
    [IsScalarTower k K V'] {L' : Place k K → Submodule k V'} (h : IsSemistableFamily L)
    (e : V ≃ₗ[K] V') (he : ∀ x v, e v ∈ L' x ↔ v ∈ L x) : IsSemistableFamily L' where
  toIsLatticeFamily := have := Module.Finite.equiv e; h.toIsLatticeFamily.of_equiv e he
  chi_eq := by
    rw [chi_congr h.isFiniteFamily (e.restrictScalars k) he, h.chi_eq, e.finrank_eq]
  chi_restrict_le W := by
    obtain ⟨W, rfl⟩ := (Submodule.orderIsoMapComap e).surjective W
    exact sub_nonpos.1 <| (h.bundleDegree_restrict_map e he W).trans_le
      (h.bundleDegree_restrict_le W)

/-- Bundles isomorphic to a polystable bundle are polystable. -/
theorem IsPolystableFamily.of_equiv {V' : Type u} [AddCommGroup V'] [Module k V'] [Module K V']
    [IsScalarTower k K V'] {L' : Place k K → Submodule k V'} (h : IsPolystableFamily L)
    (e : V ≃ₗ[K] V') (he : ∀ x v, e v ∈ L' x ↔ v ∈ L x) : IsPolystableFamily L' where
  toIsSemistableFamily := h.toIsSemistableFamily.of_equiv e he
  exists_isCompl W hW := by
    obtain ⟨W, rfl⟩ := (Submodule.orderIsoMapComap e).surjective W
    have h1 := h.bundleDegree_restrict_map e he
    obtain ⟨U, hU, hU0⟩ := h.exists_isCompl W ((h1 W).symm.trans hW)
    exact ⟨_, (Submodule.orderIsoMapComap e).isCompl hU, (h1 U).trans hU0⟩

/-- Subbundles of a polystable subbundle have complements in it. -/
theorem IsPolystableFamily.exists_disjoint_sup_eq (hL : IsLatticeFamily L) {W : Submodule K V}
    (h : IsPolystableFamily (restrict L W)) {U : Submodule K V} (hU : U ≤ W)
    (h0 : bundleDegree (restrict L U) = 0) :
    ∃ U', Disjoint U U' ∧ U ⊔ U' = W ∧ bundleDegree (restrict L U') = 0 := by
  have h1 (X : Submodule K W) := bundleDegree_restrict_restrict hL W X
  have h2 : (U.comap W.subtype).map W.subtype = U := by
    rw [Submodule.map_comap_subtype, inf_eq_right.2 hU]
  obtain ⟨X, hX, hX0⟩ := h.exists_isCompl (U.comap W.subtype) (by rw [h1, h2, h0])
  refine ⟨X.map W.subtype, ?_, ?_, (h1 X).symm.trans hX0⟩
  · rw [← h2]
    exact Submodule.disjoint_map W.subtype_injective hX.disjoint
  · conv_lhs => rw [← h2]
    rw [← Submodule.map_sup, hX.sup_eq_top, Submodule.map_top, Submodule.range_subtype]

/-- **Sums of polystable bundles** are polystable. -/
theorem IsPolystableFamily.of_isCompl (hL : IsSemistableFamily L) {W W' : Submodule K V}
    (hW : IsCompl W W') (h : IsPolystableFamily (restrict L W))
    (h' : IsPolystableFamily (restrict L W')) : IsPolystableFamily L where
  toIsSemistableFamily := hL
  exists_isCompl U hU := by
    have hd : bundleDegree (restrict L W) = 0 := sub_eq_zero.2 h.chi_eq
    have hd' : bundleDegree (restrict L W') = 0 := sub_eq_zero.2 h'.chi_eq
    obtain ⟨h1, h2⟩ := hL.bundleDegree_inf_sup hU hd
    obtain ⟨X, hX, hXW, hX0⟩ := h.exists_disjoint_sup_eq hL.toIsLatticeFamily
      (inf_le_right : U ⊓ W ≤ W) h1
    obtain ⟨Y, hY, hYW, hY0⟩ := h'.exists_disjoint_sup_eq hL.toIsLatticeFamily
      (inf_le_right : (U ⊔ W) ⊓ W' ≤ W') (hL.bundleDegree_inf_sup h2 hd').1
    have hXW' : X ≤ W := hXW ▸ le_sup_right
    have hYW' : Y ≤ W' := hYW ▸ le_sup_right
    refine ⟨X ⊔ Y, ⟨Submodule.disjoint_def.2 fun u hu hu' => ?_, codisjoint_iff.2 ?_⟩,
      (hL.bundleDegree_inf_sup hX0 hY0).2⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hu'
      have h3 : y = 0 := Submodule.disjoint_def.1 hY y ⟨by
        rw [← add_sub_cancel_left x y]
        exact sub_mem (Submodule.mem_sup_left hu) (Submodule.mem_sup_right (hXW' hx)),
          hYW' hy⟩ hy
      rw [h3, add_zero] at hu ⊢
      exact Submodule.disjoint_def.1 hX x ⟨hu, hXW' hx⟩ hx
    · have h3 : W ≤ U ⊔ (X ⊔ Y) := by
        conv_lhs => rw [← hXW]
        exact sup_le_sup inf_le_left le_sup_left
      have h4 : W' ≤ U ⊔ (X ⊔ Y) := by
        conv_lhs => rw [← hYW]
        exact sup_le (inf_le_left.trans (sup_le le_sup_left h3)) (le_sup_right.trans le_sup_right)
      exact top_unique (hW.sup_eq_top ▸ sup_le h3 h4)

/-- **Duals of polystable bundles** are polystable: a bundle with a nondegenerate form is the sum of
two isotropic subbundles, which are dual to each other. -/
theorem IsPolystableFamily.of_isOrtho (hL : IsSemistableFamily L) {B : BilinForm K V}
    (hB : B.Nondegenerate) (hB' : B.IsRefl)
    (hBL : ∀ x, ∀ v ∈ L x, ∀ w ∈ L x, B v w ∈ x.ring) {W W' : Submodule K V} (hW : IsCompl W W')
    (hWB : W' ≤ B.orthogonal W') (hW' : bundleDegree (restrict L W') = 0)
    (h : IsPolystableFamily (restrict L W)) : IsPolystableFamily (restrict L W') where
  toIsSemistableFamily := hL.restrict (sub_eq_zero.1 hW')
  exists_isCompl U hU := by
    have hL' := hL.toIsLatticeFamily
    have hd (X : Submodule K V) (hX : bundleDegree (restrict L X) = 0) :
        bundleDegree (restrict L (B.orthogonal X)) = 0 :=
      le_antisymm (hL.bundleDegree_restrict_le _)
        (hX.ge.trans (bundleDegree_le_orthogonal hL' (sub_eq_zero.2 hL.chi_eq) hB hBL X))
    have hf (X : Submodule K V) := BilinForm.finrank_orthogonal hB X
    rw [bundleDegree_restrict_restrict hL'] at hU
    set U₀ := U.map W'.subtype
    obtain ⟨X, hX, hXW, hX0⟩ := h.exists_disjoint_sup_eq hL'
      (inf_le_right : B.orthogonal U₀ ⊓ W ≤ W)
      (hL.bundleDegree_inf_sup (hd _ hU) (sub_eq_zero.2 h.chi_eq)).1
    let Y := (B.orthogonal X).comap W'.subtype
    have hY : Y.map W'.subtype = B.orthogonal X ⊓ W' := by
      rw [Submodule.map_comap_subtype, inf_comm]
    have hUY : Disjoint U Y := Submodule.disjoint_def.2 fun u hu hu' => Subtype.ext <|
      hB.2 _ fun v => by
        have h1 : v ∈ B.orthogonal U₀ ⊓ W ⊔ X ⊔ W' := by
          rw [hXW, hW.sup_eq_top]
          trivial
        obtain ⟨w, hw, w', hw', rfl⟩ := Submodule.mem_sup.1 h1
        obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hw
        have h2 : B x u = 0 := hB' _ _ (hx.1 _ ⟨u, hu, rfl⟩)
        have h3 : B y u = 0 := hu' y hy
        have h4 : B w' u = 0 := hWB u.2 w' hw'
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h2, h3, h4, add_zero,
          add_zero]
    refine ⟨Y, ⟨hUY, codisjoint_iff.2 (Submodule.eq_top_of_disjoint _ _ ?_ hUY)⟩, ?_⟩
    · have h1 := Submodule.finrank_sup_add_finrank_inf_eq (B.orthogonal U₀) W
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq (B.orthogonal X) W'
      have h3 := Submodule.finrank_sup_add_finrank_inf_eq (B.orthogonal U₀ ⊓ W) X
      rw [hXW, hX.eq_bot, finrank_bot] at h3
      have h4 := (B.orthogonal U₀ ⊔ W).finrank_le
      have h5 := (B.orthogonal X ⊔ W').finrank_le
      have h6 : finrank K U₀ = finrank K U := Submodule.finrank_map_subtype_eq W' U
      have h7 : finrank K ↥(B.orthogonal X ⊓ W') = finrank K Y :=
        hY ▸ Submodule.finrank_map_subtype_eq W' Y
      have h8 := hf U₀
      have h9 := hf X
      have h10 := U₀.finrank_le
      have h11 := X.finrank_le
      omega
    · rw [bundleDegree_restrict_restrict hL', hY]
      exact (hL.bundleDegree_inf_sup (hd _ hX0) hW').1

/-- **Spaces of sections** of a twist of a polystable bundle that have as many members as their rank
allows are images of endomorphisms. -/
theorem IsPolystableFamily.exists_end [CharZero k] (h : IsPolystableFamily L) {D : Place k K →₀ ℤ}
    {e : ℕ} (he : degree D + 1 - genus k K = e) (hg : genus k K < e) {S : Submodule k V}
    (hS : S ≤ H0 (twist L D)) (hS' : finrank K (Submodule.span K (S : Set V)) * e ≤ finrank k S) :
    ∃ P : Module.End K V, (∀ v ∈ H0 (twist L D), P v ∈ S) ∧ ∀ v ∈ S, P v = v := by
  have hL := h.toIsLatticeFamily
  set W := Submodule.span K (S : Set V) with hW
  have hSW {v : V} (hv : v ∈ S) : v ∈ W := Submodule.subset_span hv
  have := ((hL.restrict W).twist D).isFiniteFamily.1
  let f : S →ₗ[k] H0 (twist (restrict L W) D) :=
    { toFun := fun v => ⟨⟨v, hSW v.2⟩, mem_H0.2 fun x => mem_H0.1 (hS v.2) x⟩
      map_add' := fun v w => rfl
      map_smul' := fun c v => rfl }
  have hf : Function.Injective f := fun v w hvw =>
    Subtype.ext (congrArg (fun u => (u.1 : V)) hvw)
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  have h2 := finrank_H0_twist_le (hL.restrict W) (fun U => by
    rw [chi_restrict_restrict hL, ← Submodule.finrank_map_subtype_eq]
    exact h.chi_restrict_le _) he hg
  have h3 : bundleDegree (restrict L W) = 0 := by
    refine le_antisymm (h.bundleDegree_restrict_le W) (not_lt.1 fun h4 => ?_)
    have := h2.2 (sub_neg.1 h4)
    omega
  have hf' : Function.Surjective f := by
    have := Module.Finite.of_injective f hf
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).1 hf
  obtain ⟨W', hWW', hW'⟩ := h.exists_isCompl W h3
  refine ⟨W.projection W' hWW', fun v hv => ?_, fun v hv =>
    Submodule.projection_apply_of_mem_left hWW' (hSW hv)⟩
  obtain ⟨w, hw⟩ := hf' ⟨⟨_, W.projection_apply_mem hWW' v⟩, mem_H0.2 fun x g hg' => by
    have h4 := hL.projection_mem hWW' (by
      rw [h3, hW', add_zero]
      exact (sub_eq_zero.2 h.chi_eq).le) (mem_H0.1 hv x g hg')
    rwa [map_smul] at h4⟩
  have h4 : (w : V) = W.projection W' hWW' v := congrArg (fun u => (u.1 : V)) hw
  exact h4 ▸ w.2

end CurveField
