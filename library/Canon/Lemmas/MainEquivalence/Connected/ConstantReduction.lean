import Canon.Lemmas.LanglandsSpectral.LS.CurveChart
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.CompatibleDerivations
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.FirstOrder.PointCharts
import Canon.Lemmas.MainEquivalence.Connected.HorizontalLineReduction
import Canon.MainEquivalence.IrreducibleLocalSystem

/-!
# Reductions over the field of constants

A bundle with connection over an algebraically closed field that has a horizontal reduction to a
proper parabolic subgroup over a larger field has one over the field: the reductions are horizontal
lines in finitely many associated bundles, and those are the zeros of equations over the field.

## Main results

* `MainEquivalence.exists_isHorizontalLine_of_isCompatible`: the horizontal line of a reduction.
* `MainEquivalence.exists_isHorizontalLine_of_tensorProduct`: horizontal lines over the constants.
* `MainEquivalence.exists_reduction_of_not_isIrreducible`: reductions over the constants.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsSpectral MvPolynomial
  TensorProduct
open LanglandsStatement.ProjectiveLine (baseDerivation)

namespace MainEquivalence

section Constants

variable {k A σ : Type*} [CommRing k] [CommRing A] [Algebra k A] {a : σ → A} {E K M : Type u}
  [Field E] [IsAlgClosed E] [Algebra k E] [Field K] [Algebra E K] [Algebra k K]
  [IsScalarTower k E K] [CommRing M] [Algebra E M] [Algebra k M] [IsScalarTower k E M]
  {δ : M →ₗ[E] M} {V : Type*} [AddCommGroup V] [Module E V] {ι : V →ₗ[E] σ → M}

/-- **A horizontal line over larger constants specialises to one over the constants.** -/
theorem exists_isHorizontalLine_of_tensorProduct {z : K ⊗[E] V} (hz : z ≠ 0)
    (h : IsHorizontalLine k a (δ.lTensor K) fun i ↦ ((LinearMap.proj i).comp ι).lTensor K z) :
    ∃ v : V, v ≠ 0 ∧ IsHorizontalLine k a δ (ι v) := by
  classical
  let b := Module.Basis.ofVectorSpace E V
  let c := TensorProduct.equivFinsuppOfBasisRight (M := K) b z
  have hc : ∑ i ∈ c.support, c i ⊗ₜ[E] b i = z :=
    (TensorProduct.equivFinsuppOfBasisRight_symm_apply b c).symm.trans
      ((TensorProduct.equivFinsuppOfBasisRight b).symm_apply_apply z)
  obtain ⟨l, hl⟩ : ∃ l, c l ≠ 0 := by
    by_contra! h0
    exact hz (hc.symm.trans (Finset.sum_eq_zero fun i _ ↦ by rw [h0, zero_tmul]))
  let R := Algebra.adjoin E (insert (c l)⁻¹ (Set.range c))
  have : Algebra.FiniteType E R :=
    R.fg_iff_finiteType.1 (Subalgebra.fg_def.2 ⟨_, c.finite_range.insert _, rfl⟩)
  obtain ⟨θ⟩ := Algebra.nonempty_algHom_of_finiteType E R
  let t (i) : R := ⟨c i, Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩
  have ht : t l * ⟨(c l)⁻¹, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ = 1 :=
    Subtype.ext (mul_inv_cancel₀ hl)
  let φ : R ⊗[E] M →ₐ[E] K ⊗[E] M := Algebra.TensorProduct.map R.val (AlgHom.id E M)
  let ψ : R ⊗[E] M →ₐ[E] M :=
    (Algebra.TensorProduct.lid E M).toAlgHom.comp (Algebra.TensorProduct.map θ (AlgHom.id E M))
  let w (j) : R ⊗[E] M := ∑ i ∈ c.support, t i ⊗ₜ ι (b i) j
  have hφ : Function.Injective φ :=
    Module.Flat.rTensor_preserves_injective_linearMap R.val.toLinearMap Subtype.val_injective
  have h1 : IsHorizontalLine k a (δ.lTensor R) w := by
    refine IsHorizontalLine.of_comp (φ := φ.restrictScalars k) (δ' := δ.lTensor K) (e := 1) ?_ hφ
      (fun _ _ h ↦ by simpa using h) fun x ↦ ?_
    · convert h using 2 with j
      rw [← hc]
      simp [w, φ, t]
    · rw [one_mul]
      induction x with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x m => rfl
  have h2 := h1.comp (φ := ψ.restrictScalars k) (δ' := δ) (e := 1) fun x ↦ by
    rw [one_mul]
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x m => simp [ψ]
  refine ⟨∑ i ∈ c.support, θ (t i) • b i, fun h0 ↦ ?_, ?_⟩
  · have h3 := congrArg (b.repr · l) h0
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finsupp.mem_support_iff, map_zero, Finsupp.zero_apply] at h3
    rw [if_pos hl] at h3
    have h4 := congrArg θ ht
    rw [map_mul, h3, zero_mul, map_one] at h4
    exact zero_ne_one h4
  · convert h2 using 2 with j
    simp [w, ψ]

end Constants

section Torsor

variable {k H E K A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field E] [IsAlgClosed E]
  [Algebra k E] [Field K] [Algebra k K] [CommRing A] [Algebra k A] {m : E →ₐ[k] K}
  {T : AffineTorsor k H (E ⊗[k] A)} {T' : AffineTorsor k H (K ⊗[k] A)}

/-- **A horizontal line over larger constants gives one** in a torsor over the constants. -/
theorem exists_isHorizontalLine_of_hom {D : Derivation k A A} {δ : Derivation k T.A T.A}
    (hδ : T.IsConnectionOver (baseDerivation E D) δ) {δ' : Derivation k T'.A T'.A}
    (hδ' : T'.IsConnectionOver (baseDerivation K D) δ')
    {f : AffineTorsor.Hom (Algebra.TensorProduct.map m (AlgHom.id k A)) T T'}
    (hf : f.IsRestriction 1 δ δ') {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) {B : Type*} [CommRing B] [Algebra k B]
    {a : Fin n → B} {u : Fin n → T'.A} (hu : u ∈ T'.rows c) (hu0 : u ≠ 0)
    (h : IsHorizontalLine k a δ' u) : ∃ u ∈ T.rows c, u ≠ 0 ∧ IsHorizontalLine k a δ u := by
  let _ : Algebra E K := m.toAlgebra
  have : IsScalarTower k E K := .of_algebraMap_eq fun x ↦ (m.commutes x).symm
  let _ := T.rowsModule (c := c)
  let _ := T'.rowsModule (c := c)
  obtain ⟨e, he⟩ := AffineTorsor.Hom.exists_rowsEquiv (k := k) (R := E) (R' := K) f hc
  let _ : Algebra E T.A := ((algebraMap (E ⊗[k] A) T.A).comp (algebraMap E (E ⊗[k] A))).toAlgebra
  have hE (x : E) : algebraMap E T.A x = algebraMap (E ⊗[k] A) T.A (x ⊗ₜ 1) := rfl
  have : IsScalarTower k E T.A := .of_algebraMap_eq fun x ↦ by
    rw [hE, IsScalarTower.algebraMap_apply k (E ⊗[k] A) T.A]
    rfl
  let _ : Algebra K T'.A :=
    ((algebraMap (K ⊗[k] A) T'.A).comp (algebraMap K (K ⊗[k] A))).toAlgebra
  have hK (x : K) : algebraMap K T'.A x = algebraMap (K ⊗[k] A) T'.A (x ⊗ₜ 1) := rfl
  have : IsScalarTower k K T'.A := .of_algebraMap_eq fun x ↦ by
    rw [hK, IsScalarTower.algebraMap_apply k (K ⊗[k] A) T'.A]
    rfl
  let _ : Algebra E T'.A := ((algebraMap K T'.A).comp (algebraMap E K)).toAlgebra
  have : IsScalarTower E K T'.A := .of_algebraMap_eq fun _ ↦ rfl
  let fE : T.A →ₐ[E] T'.A :=
    { f.toAlgHom.toRingHom with commutes' := fun x ↦ f.map_algebraMap (x ⊗ₜ 1) }
  let L : K ⊗[E] T.A →ₐ[K] T'.A :=
    Algebra.TensorProduct.lift (Algebra.ofId K T'.A) fE fun _ _ ↦ .all _ _
  have hL : Function.Injective L := by
    let _ := Picard.chartAlgebra (k := k) (R := E) K A
    have : IsScalarTower E (E ⊗[k] A) T.A := .of_algebraMap_eq fun _ ↦ rfl
    obtain ⟨p, hp⟩ := f.exists_equiv_tmul
    let q : K ⊗[E] T.A ≃+ T'.A := (Picard.chartEquiv (A := A) K).toAddEquiv.trans p
    have key (z) : L z = q z := by
      induction z with
      | zero => rw [map_zero, map_zero]
      | add x y hx hy => rw [map_add, hx, hy, map_add]
      | tmul x a => exact (hp _ a).symm.trans (congrArg p (Picard.chartEquiv_tmul K x a).symm)
    exact fun x y h ↦ q.injective ((key x).symm.trans (h.trans (key y)))
  let δE : T.A →ₗ[E] T.A :=
    { δ with map_smul' := fun x a ↦ by simp [Algebra.smul_def, hE, hδ.apply_algebraMap] }
  have hLδ (z) : δ' (L z) = L (δE.lTensor K z) := by
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x a =>
      have h1 : δ' (algebraMap K T'.A x * f.toAlgHom a) =
          algebraMap K T'.A x * f.toAlgHom (δ a) := by
        rw [Derivation.leibniz, hK, hδ'.apply_algebraMap, hf]
        simp
      exact h1
  let ι : T.rows c →ₗ[E] Fin n → T.A :=
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun x v ↦ funext fun j ↦ Algebra.smul_def (x ⊗ₜ[k] (1 : A)) (v.1 j) }
  have hι (z) (j) : (e z).1 j = L (((LinearMap.proj j).comp ι).lTensor K z) := by
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, ← hx, ← hy]; rfl
    | tmul x v =>
      rw [he]
      exact Algebra.smul_def (x ⊗ₜ[k] (1 : A)) (f.toAlgHom (v.1 j))
  obtain ⟨z, hz⟩ := e.surjective ⟨u, hu⟩
  have hz0 : z ≠ 0 := fun h0 ↦ hu0 (congrArg Subtype.val (hz.symm.trans (h0 ▸ map_zero e)))
  have hzu : (fun j ↦ L (((LinearMap.proj j).comp ι).lTensor K z)) = u :=
    funext fun j ↦ (hι z j).symm.trans (congrFun (congrArg Subtype.val hz) j)
  obtain ⟨v, hv, h'⟩ := exists_isHorizontalLine_of_tensorProduct (k := k) (a := a) (δ := δE) hz0
    (IsHorizontalLine.of_comp (φ := L.restrictScalars k) (e := 1) (hzu.symm ▸ h) hL
      (fun _ _ h ↦ by simpa using h) fun x ↦ (hLδ x).trans (one_mul _).symm)
  exact ⟨v.1, v.2, fun h0 ↦ hv (Subtype.ext h0), h'⟩

end Torsor

section Reduction

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  {B : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {A : Type u} [CommRing A]
  [Algebra k A] {ι : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X}
  [Nontrivial (B.toBunPoint.algebra ⊗[k] A)]
  {r : AffineRestriction B.toBunPoint.torsor (prodChart ι B.toBunPoint.algebra)}
  {D : Derivation k A A} {δ : Derivation k r.torsor.A r.torsor.A}

/-- **The horizontal line of a reduction.**  A reduction of a bundle with connection to a subgroup
that keeps the line of a point in the orbit of the row `o` gives a horizontal row of functions on
each chart, with values in the cone of the row. -/
theorem exists_isHorizontalLine_of_isCompatible
    (hδ : r.torsor.IsConnectionOver (baseDerivation B.toBunPoint.algebra D) δ)
    (hd : B.connection.HasDerivation r δ) {π : H →ₐc[k] H'}
    {Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
      (X ⊗ (algSpec (.of k)).obj (op B.toBunPoint.algebra))}
    {c' : Q.ConnectionAlongFst} {w : TorsorMapAlong π Q B.toBunPoint.torsor}
    (hw : w.IsCompatible c' B.connection) {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) {o : Fin n} {g : H →ₐ[k] k} {χ : H'}
    (h : ∀ j, ∑ i, g (c o i) • π (c i j) = g (c o j) • χ) :
    ∃ u ∈ r.torsor.rows c, u ≠ 0 ∧ IsHorizontalLine k (c o) δ u := by
  obtain ⟨r'⟩ := Q.exists_affineRestriction (prodChart ι B.toBunPoint.algebra)
  obtain ⟨δ', ⟨h₁, h₂, hd'⟩, -⟩ := ConnectionAlongFst.existsUnique_chartDerivation
    (C := c') (r := r') (d := baseDerivation B.toBunPoint.algebra D) fun s ↦ by simp
  obtain ⟨f, -, hf⟩ := exists_homAlong_of_isCompatible hδ ⟨h₁, h₂⟩ hd hd' hw
  exact exists_isHorizontalLine_of_homAlong hc f hδ.isEquivariant δ'.map_smul hf h

end Reduction

section Irreducible

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {B : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

/-- **A local system over an algebraically closed field that is not irreducible has a horizontal
reduction** to a proper parabolic subgroup. -/
theorem exists_reduction_of_not_isIrreducible (hH : IsReductive k H)
    (hB : Function.Bijective (algebraMap k B.toBunPoint.algebra)) (h : ¬ B.IsIrreducible) :
    ∃ (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H') (π : H →ₐc[k] H'),
      IsParabolic π ∧ ¬ Function.Injective π ∧
        ∃ (Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
            (X ⊗ (algSpec (.of k)).obj (op B.toBunPoint.algebra)))
          (c' : Q.ConnectionAlongFst) (w : TorsorMapAlong π Q B.toBunPoint.torsor),
          w.IsCompatible c' B.connection := by
  let e := RingEquiv.ofBijective (algebraMap k B.toBunPoint.algebra) hB
  have hf : IsField B.toBunPoint.algebra := e.symm.toMulEquiv.isField (Field.toIsField k)
  let _ := hf.toField
  have : IsAlgClosed B.toBunPoint.algebra := IsAlgClosed.of_ringEquiv k _ e
  simp only [LocalSystemPoint.IsIrreducible, not_forall] at h
  obtain ⟨B', hB', m, H₁, _, _, π, hπ, Q, c', w, hw, hinj⟩ := h
  let _ := hB'.toField
  obtain ⟨C, h₀, -, -⟩ := LanglandsStatement.exists_coordinateChartCover (X := X)
  have := h₀.1
  have := C.toTwoChartCurve.finiteType₀
  obtain ⟨φ, hφ⟩ := h₀.2
  obtain ⟨D, hD⟩ := exists_derivation_ne_zero B.toBunPoint.algebra φ hφ
  obtain ⟨r, δ, hδ, hd⟩ := LocalSystemPoint.exists_chartConnection C.ι₀ D B
  obtain ⟨r', δ', hδ', hd'⟩ := LocalSystemPoint.exists_chartConnection C.ι₀ D B'
  have := C.toTwoChartCurve.isDomain₀ (K := B.toBunPoint.algebra)
  have := C.toTwoChartCurve.isDomain₀ (K := B'.toBunPoint.algebra)
  obtain ⟨f, -, hf'⟩ := LocalSystemPoint.exists_hom_isRestriction m hδ hd hδ' hd'
  obtain ⟨S, -, n, c, o, h₁, h₂, h₃, h₄⟩ := hH.exists_row_of_isParabolic
  obtain ⟨s, g, χ, hg⟩ := h₄ H₁ π hπ hinj
  obtain ⟨u', hu', hu0', hl'⟩ := exists_isHorizontalLine_of_isCompatible hδ' hd' hw (h₁ s) hg
  obtain ⟨u, hu, hu0, hl⟩ := exists_isHorizontalLine_of_hom hδ hδ' hf' (h₁ s) hu' hu0' hl'
  have hD₀ : D ≠ 0 := by
    rintro rfl
    let S := B.toBunPoint.algebra ⊗[k] C.toTwoChartCurve.A₀
    obtain ⟨p, hp⟩ := Ideal.exists_maximal S
    obtain ⟨t, -, ht⟩ := hD p hp
    exact ht ((LinearMap.congr_fun (LinearMap.lTensor_zero _) t : _ = (0 : S)) ▸ p.zero_mem)
  have := isHopfIdeal_rowIdeal (h₁ s) (o s)
  let q := Bialgebra.Quotient.mkBialgHom (R := k) (rowIdeal (c s) (o s))
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (q : H →ₐ[k] H ⧸ rowIdeal (c s) (o s)) = rowIdeal (c s) (o s) :=
    Ideal.ext fun a ↦ Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨J, hJ, hle⟩ := (h₃ s).2
  refine ⟨H ⧸ rowIdeal (c s) (o s), inferInstance, inferInstance, q, ⟨hq, J, hJ, hker.trans_le hle⟩,
    fun hinj ↦ (h₃ s).1 (hker.symm.trans ?_),
    exists_reduction_of_isHorizontalLine hf hD₀ hδ hd (h₁ s) (h₂ s) hu hu0 hl hq hker⟩
  exact (RingHom.injective_iff_ker_eq_bot _).1 hinj

end Irreducible

end MainEquivalence
