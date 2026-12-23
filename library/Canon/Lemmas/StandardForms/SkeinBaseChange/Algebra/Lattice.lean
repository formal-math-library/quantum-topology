/-
Free lattices in the objects at generic parameter.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.Grading
import Canon.Lemmas.QuantumGroup.RestrictedBaseChange
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.StandardForms.SkeinBaseChange.Algebra.StableLattice

/-!
# Free lattices

In a finite-dimensional object of `Rep_q(G)` over the field of fractions of `ℤ[T, T⁻¹]` the
saturation of a finitely generated stable submodule which spans it is finitely generated, stable
and free; a submodule over a subring that is stable under the integral form and the projections
is an object of `Rep_q(G)` over the subring.

## Main results

* `StandardForms.SkeinBaseChange.exists_free_stable_span`: a free stable lattice.
* `StandardForms.SkeinBaseChange.latticeObj`: a stable submodule as an object over the subring.
-/

universe u

open QuantumGroup QuantumGroup.RestrictedUq Submodule TensorProduct
open scoped LaurentPolynomial

noncomputable section

namespace StandardForms.SkeinBaseChange

section Restrict

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}
  {k : Type*} [CommRing k] {q : kˣ} {L : Type*} [CommRing L] [Algebra k L]
  {V : Type*} [AddCommGroup V] [Module k V] [Module L V] [IsScalarTower k L V]

variable (k L V) in
/-- An endomorphism over `L` is one over `k`. -/
def restrictEnd : Module.End L V →+* Module.End k V where
  toFun f := f.restrictScalars k
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A representation at the image of `q` in `L`, read over `k`: an element of the integral form
acts as before. -/
def restrictRep (ρ : RestrictedUq R L (Units.map (algebraMap k L : k →* L) q) →ₐ[L]
    Module.End L V) : RestrictedUq R k q →ₐ[k] Module.End k V :=
  letI := specializationAlgebra k q
  letI : Algebra (laurentSubalgebra ℤ ℚ) (Module.End k V) :=
    Algebra.compHom _ (algebraMap (laurentSubalgebra ℤ ℚ) k)
  haveI : IsScalarTower (laurentSubalgebra ℤ ℚ) k (Module.End k V) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  (Algebra.TensorProduct.lift (Algebra.ofId k (Module.End k V))
    ({ toRingHom := ((restrictEnd k L V).comp ρ.toRingHom).comp (ofLusztigForm R L _)
       commutes' := fun a => LinearMap.ext fun v => by
        show ρ (ofLusztigForm R L _ (algebraMap _ _ a)) v =
          specializationHom k q a • v
        rw [Algebra.algebraMap_eq_smul_one, ofLusztigForm_smul, map_one, map_smul, map_one,
          LinearMap.smul_apply, Module.End.one_apply, ← comp_specializationHom (algebraMap k L) q]
        exact algebraMap_smul L _ v } :
      Uq.lusztigForm ℤ ℚ R →ₐ[laurentSubalgebra ℤ ℚ] Module.End k V)
    fun b _ => Algebra.commute_algebraMap_left b _ :
    k ⊗[laurentSubalgebra ℤ ℚ] Uq.lusztigForm ℤ ℚ R →ₐ[k] Module.End k V)

/-- The image of an element of the integral form acts as over `L`. -/
theorem restrictRep_ofLusztigForm
    (ρ : RestrictedUq R L (Units.map (algebraMap k L : k →* L) q) →ₐ[L] Module.End L V)
    (u : Uq.lusztigForm ℤ ℚ R) (v : V) :
    restrictRep ρ (ofLusztigForm R k q u) v = ρ (ofLusztigForm R L _ u) v := by
  let _ := specializationAlgebra k q
  change (Algebra.ofId k (Module.End k V) (1 : k) *
    restrictEnd k L V (ρ (ofLusztigForm R L _ u))) v = _
  rw [map_one, one_mul]
  rfl

end Restrict

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

/-- A finite-dimensional module at generic parameter has a free submodule of finite rank over
`ℤ[T, T⁻¹]` which spans it and is stable under the divided powers and the projections on the
weight spaces. -/
theorem exists_free_stable_span {q : ℤ[T;T⁻¹]ˣ} {qF : (FractionRing ℤ[T;T⁻¹])ˣ}
    (hq : Units.map (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) :
      ℤ[T;T⁻¹] →* FractionRing ℤ[T;T⁻¹]) q = qF)
    (Y : LusztigRep G (FractionRing ℤ[T;T⁻¹]) qF) [Module ℤ[T;T⁻¹] Y.V]
    [IsScalarTower ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) Y.V]
    [Module.Finite (FractionRing ℤ[T;T⁻¹]) Y.V] :
    ∃ H : Submodule ℤ[T;T⁻¹] Y.V, Module.Finite ℤ[T;T⁻¹] H ∧ Module.Free ℤ[T;T⁻¹] H ∧
      span (FractionRing ℤ[T;T⁻¹]) (H : Set Y.V) = ⊤ ∧
      (∀ x, ∀ v ∈ H, Y.proj x v ∈ H) ∧
      (∀ i r, ∀ v ∈ H,
        Y.ρ (RestrictedUq.E G.latticeDatum (FractionRing ℤ[T;T⁻¹]) qF i r) v ∈ H) ∧
      ∀ i r, ∀ v ∈ H,
        Y.ρ (RestrictedUq.F G.latticeDatum (FractionRing ℤ[T;T⁻¹]) qF i r) v ∈ H := by
  classical
  let K := FractionRing ℤ[T;T⁻¹]
  have : UniqueFactorizationMonoid ℤ[T;T⁻¹] :=
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (Polynomial.X : Polynomial ℤ)) _
  have : IsNoetherianRing ℤ[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial ℤ)) _ inferInstance
  have : Module.IsTorsionFree ℤ[T;T⁻¹] Y.V :=
    Module.IsTorsionFree.trans_faithfulSMul _ K _
  obtain ⟨M, hfg, hspan, hproj, hE, hF⟩ := exists_stable_span hq Y
  have hstable : ∀ f : Y.V →ₗ[K] Y.V, (∀ v ∈ M, f v ∈ M) →
      ∀ v ∈ saturation M, f v ∈ saturation M := fun f hf v hv =>
    map_saturation_le (f.restrictScalars ℤ[T;T⁻¹]) (M' := M)
      (by rintro _ ⟨w, hw, rfl⟩; exact hf w hw) ⟨v, hv, rfl⟩
  obtain ⟨s, hs⟩ := hfg
  let b := Module.finBasis K Y.V
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors ℤ[T;T⁻¹]) ((s ×ˢ Finset.univ).image fun p : Y.V × _ => b.repr p.1 p.2)
  have hc0 : algebraMap ℤ[T;T⁻¹] K c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (nonZeroDivisors.ne_zero c.2)
  let b' := fun j => (algebraMap ℤ[T;T⁻¹] K c)⁻¹ • b j
  have hli : LinearIndependent ℤ[T;T⁻¹] b' := by
    refine LinearIndependent.restrict_scalars
      (fun a a' h => IsFractionRing.injective ℤ[T;T⁻¹] K ((Algebra.algebraMap_eq_smul_one a).trans
        (h.trans (Algebra.algebraMap_eq_smul_one a').symm))) ?_
    exact b.linearIndependent.units_smul fun _ => Units.mk0 _ (inv_ne_zero hc0)
  have hM : M ≤ span ℤ[T;T⁻¹] (Set.range b') := by
    rw [← hs, span_le]
    intro m hm
    rw [SetLike.mem_coe, ← b.sum_repr m]
    refine sum_mem fun j _ => ?_
    obtain ⟨a, ha⟩ := hc (b.repr m j) (Finset.mem_image.2
      ⟨(m, j), Finset.mem_product.2 ⟨hm, Finset.mem_univ _⟩, rfl⟩)
    have he : b.repr m j • b j = a • b' j := by
      rw [← algebraMap_smul K a (b' j), smul_smul, ha, Algebra.smul_def, mul_comm,
        ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
    rw [he]
    exact smul_mem _ _ (subset_span ⟨j, rfl⟩)
  have hHle : saturation M ≤ span ℤ[T;T⁻¹] (Set.range b') := fun x hx => by
    obtain ⟨a, ha, hax⟩ := hx _ (prime_natCast Nat.prime_two)
    refine mem_span_range_of_mem_saturation hli ?_ (fun h0 => ha (by rw [h0]; exact dvd_zero _))
      (hM hax)
    exact fun π hπ => (hx π hπ).imp fun a ha => ⟨ha.1, hM ha.2⟩
  have hHfg : (saturation M).FG := (fg_span (Set.finite_range b')).of_le hHle
  refine ⟨saturation M, Module.Finite.iff_fg.2 hHfg,
    free_of_saturated _ hHfg (saturation_saturation M).le,
    eq_top_iff.2 (hspan.ge.trans (span_mono (le_saturation M))),
    fun x => hstable _ (hproj x), fun i r => hstable _ (hE i r), fun i r => hstable _ (hF i r)⟩

variable {k : Type u} [CommRing k] {q : kˣ} {L : Type u} [Field L] [Algebra k L]

variable (Y : LusztigRep G L (Units.map (algebraMap k L : k →* L) q))
  [Module k Y.V] [IsScalarTower k L Y.V] (H : Submodule k Y.V)

/-- A submodule stable under the divided powers and the projections on the weight spaces is
stable under the whole integral form. -/
theorem restrictRep_mem [Module.Finite L Y.V] (hproj : ∀ x, ∀ v ∈ H, Y.proj x v ∈ H)
    (hE : ∀ i r, ∀ v ∈ H, Y.ρ (RestrictedUq.E G.latticeDatum L _ i r) v ∈ H)
    (hF : ∀ i r, ∀ v ∈ H, Y.ρ (RestrictedUq.F G.latticeDatum L _ i r) v ∈ H)
    (u : RestrictedUq G.latticeDatum k q) {v : Y.V} (hv : v ∈ H) :
    restrictRep Y.ρ u v ∈ H := by
  classical
  obtain ⟨S, hS⟩ := Y.exists_finset_weight
  have hsum : ∀ v, ∑ x ∈ S, Y.proj x v = v := fun v => by
    rw [← LinearMap.sum_apply, Y.sum_proj hS, LinearMap.id_apply]
  refine RestrictedUq.map_mem_of_generators _ _ _ (restrictRep Y.ρ) H ?_ ?_ ?_ u hv
  · exact fun i r w hw => (restrictRep_ofLusztigForm Y.ρ _ w).symm ▸ hE i r w hw
  · exact fun i r w hw => (restrictRep_ofLusztigForm Y.ρ _ w).symm ▸ hF i r w hw
  · intro μ w hw
    have hμ : restrictRep Y.ρ (RestrictedUq.K G.latticeDatum k q μ) w =
        Y.ρ (RestrictedUq.K G.latticeDatum L _ μ) w := restrictRep_ofLusztigForm Y.ρ _ w
    rw [hμ, ← hsum w, map_sum]
    refine sum_mem fun x _ => ?_
    rw [Y.K_apply μ x _ (Y.proj_mem x w), ← map_zpow]
    exact (algebraMap_smul L ((q ^ μ x : kˣ) : k) (Y.proj x w)).symm ▸ H.smul_mem _ (hproj x w hw)

variable (hH : ∀ u, ∀ v ∈ H, restrictRep Y.ρ u v ∈ H)

/-- The action on a stable submodule. -/
def latticeRep : RestrictedUq G.latticeDatum k q →ₐ[k] Module.End k H where
  toFun u := (restrictRep Y.ρ u).restrict (hH u)
  map_one' := LinearMap.ext fun v => Subtype.ext (by simp)
  map_mul' a b := LinearMap.ext fun v => Subtype.ext (by simp)
  map_zero' := LinearMap.ext fun v => Subtype.ext (by simp)
  map_add' a b := LinearMap.ext fun v => Subtype.ext (by simp)
  commutes' c := LinearMap.ext fun v => Subtype.ext (by simp [Module.algebraMap_end_apply])

/-- An element of the integral form acts on a stable submodule as on the whole module. -/
theorem latticeRep_ofLusztigForm (u : Uq.lusztigForm ℤ ℚ G.latticeDatum) (v : H) :
    (latticeRep Y H hH (ofLusztigForm G.latticeDatum k q u) v : Y.V) =
      Y.ρ (ofLusztigForm G.latticeDatum L _ u) v :=
  restrictRep_ofLusztigForm Y.ρ u v

/-- A stable submodule graded by the weights, as an object of `Rep_q(G)` over the subring. -/
def latticeObj [Module.Finite L Y.V] (hproj : ∀ x, ∀ v ∈ H, Y.proj x v ∈ H) :
    LusztigRep G k q where
  V := H
  ρ := latticeRep Y H hH
  weight x := ((Y.weight x).restrictScalars k).comap H.subtype
  iSupIndep_weight := by
    rw [iSupIndep_def]
    intro x
    rw [disjoint_def]
    intro v hv hv'
    refine Subtype.ext (disjoint_def.1 (iSupIndep_def.1 Y.iSupIndep_weight x) _ hv ?_)
    have h : map H.subtype (⨆ y, ⨆ (_ : y ≠ x),
        ((Y.weight y).restrictScalars k).comap H.subtype) ≤
        (⨆ y, ⨆ (_ : y ≠ x), Y.weight y).restrictScalars k := by
      simp only [Submodule.map_iSup]
      refine iSup₂_le fun y hy => (map_comap_le _ _).trans fun w hw => ?_
      exact mem_iSup_of_mem y (mem_iSup_of_mem hy hw)
    exact h ⟨v, hv', rfl⟩
  iSup_weight := eq_top_iff.2 fun v _ => by
    obtain ⟨S, hS⟩ := Y.exists_finset_weight
    have he : v = ∑ x ∈ S, ⟨Y.proj x v.1, hproj x _ v.2⟩ := Subtype.ext <| by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact (LinearMap.congr_fun (Y.sum_proj hS) v.1).symm.trans (LinearMap.sum_apply _ _ _)
    rw [he]
    exact sum_mem fun x _ => mem_iSup_of_mem x (Y.proj_mem x v.1)
  K_apply μ x v hv := Subtype.ext <| (latticeRep_ofLusztigForm Y H hH _ v).trans <| by
    refine (Y.K_apply μ x _ hv).trans ?_
    rw [← map_zpow]
    exact algebraMap_smul L _ _
  kBinomial_apply i c t x v hv := Subtype.ext <| (latticeRep_ofLusztigForm Y H hH _ v).trans <| by
    refine (Y.kBinomial_apply i c t x _ hv).trans ?_
    rw [← map_pow, ← map_qBinomialInt]
    exact algebraMap_smul L _ _
  E_mem i r x v hv := (congrArg (· ∈ Y.weight _) (latticeRep_ofLusztigForm Y H hH _ v)).mpr
    (Y.E_mem i r x _ hv)
  F_mem i r x v hv := (congrArg (· ∈ Y.weight _) (latticeRep_ofLusztigForm Y H hH _ v)).mpr
    (Y.F_mem i r x _ hv)
  finite_E i v := (Y.finite_E i v.1).subset fun r hr h0 =>
    hr (Subtype.ext ((latticeRep_ofLusztigForm Y H hH _ v).trans h0))
  finite_F i v := (Y.finite_F i v.1).subset fun r hr h0 =>
    hr (Subtype.ext ((latticeRep_ofLusztigForm Y H hH _ v).trans h0))

end StandardForms.SkeinBaseChange
