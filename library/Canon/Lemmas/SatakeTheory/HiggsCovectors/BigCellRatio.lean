import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelRetraction
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.ClassicalLanglands.Representation.WeightFunctions
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Dominance
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure

/-!
# Regular points of the big cell

The big cell of a reductive group is the locus where a function of regular dominant weight is
invertible.  A point of the group with values in a ring may lie in the product of two opposite Borel
subgroups after a map of rings.  Then the value of the sum of the positive roots at the torus part
is in the first ring, and the point lies in the product over it if this value is a unit.

## Main results

* `HopfAlgebra.IsWeightFunction.exists_cellPt_eq`: the big cell.
* `HopfAlgebra.IsReductive.exists_mul_eq_of_isUnit`: points after a map of rings.
* `HopfAlgebra.IsReductive.exists_isUnit_iff`: the big cell is the locus of one function.
-/

noncomputable section

universe u v

open RootPairing

namespace HopfAlgebra

section BigCell

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X ι Y : Type u} [AddCommGroup X] [Module.Free ℤ X] [Finite ι] [AddCommGroup Y]
  (D : CellDatum k H ι X Y) (F : RootDecomposition D.torus D.P) {b b' : D.P.Base}
  (hb : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i) {μ : X} {d : H}

/-- A product of positive root points lies in the subgroup of the positive root lines. -/
theorem CellDatum.prod_x_apply_eq_zero {A : Type*} [CommRing A] [Algebra k A] (b : D.P.Base)
    {l : List ι} (hl : ∀ i ∈ l, b.IsPos i) (r : ι → A) {a : H} (ha : a ∈ F.radicalIdeal b) :
    (l.map fun i ↦ D.x i (r i)).prod.val.ofConv a = 0 := by
  have := isHopfIdeal_generatedIdeal (F.rootSpan {i | b.IsPos i})
  refine List.prod_induction (fun p : Points k H A ↦ ∀ a ∈ F.radicalIdeal b, p.val.ofConv a = 0)
    (fun p q hp hq a ha ↦ HopfPoint.mul_apply_eq_zero _ hp hq ha) (fun a ha ↦ ?_)
    (fun p hp a ha ↦ ?_) a ha
  · change algebraMap k A (Coalgebra.counit a) = 0
    rw [show Coalgebra.counit (R := k) a = 0 from generatedIdeal_le_ker_counit _ ha, map_zero]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    exact D.x_apply_eq_zero F rfl b (hl i hi) _ ha

include hb hb' in
/-- The restriction of a function of weight `μ` to the big cell. -/
theorem IsWeightFunction.bigCellMap_eq
    (hd : IsWeightFunction D.torus (F.radicalIdeal b') (F.radicalIdeal b) μ d) :
    bigCellMap (D.torus : H →ₐ[k] AddMonoidAlgebra k X) D.root D.lneg D.lpos d =
      MvPolynomial.C (AddMonoidAlgebra.single μ 1) := by
  let t : Multiplicative X →* MvPolynomial ι (AddMonoidAlgebra k X) :=
    (MvPolynomial.C : AddMonoidAlgebra k X →+* _).toMonoidHom.comp (AddMonoidAlgebra.of k X)
  have hC : AddMonoidAlgebra.lift k (MvPolynomial ι (AddMonoidAlgebra k X)) X t =
      IsScalarTower.toAlgHom k (AddMonoidAlgebra k X) _ :=
    algHom_ext_single fun x ↦ by simp [t, MvPolynomial.algebraMap_eq]
  have ht : cellEval (k := k) t MvPolynomial.X = AlgHom.id k _ := AlgHom.ext fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C a => rw [cellEval_C, hC]; rfl
    | add p q hp hq => rw [map_add, hp, hq, map_add]
    | mul_X p i hp => rw [map_mul, hp, cellEval_X, map_mul]; rfl
  have h := AlgHom.congr_fun (toAlgHom_cellPoint (torus := D.torus) (u := D.root) D.lneg D.lpos t
    MvPolynomial.X) d
  rw [ht] at h
  have h₁ := hd.1 _ fun a ha ↦ D.prod_x_apply_eq_zero F b' (l := D.lneg)
    (fun i hi ↦ (hb' i).2 fun h ↦ (D.mem_lneg_iff i).1 hi ((hb i).2 h))
    (MvPolynomial.X (R := AddMonoidAlgebra k X)) ha
  exact h.symm.trans (((hd.2 _ _ t fun a ha ↦ D.prod_x_apply_eq_zero F b
    (fun i hi ↦ (hb i).1 hi) _ ha).trans (congrArg (· * _) h₁)).trans (one_mul _))

variable [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [D.P.IsReduced]

include hb hb' in
/-- **The big cell is the locus of a function of regular dominant weight.** -/
theorem IsWeightFunction.exists_cellPt_eq (hμ : ∀ i ∈ b.support, 0 < D.P.coroot' i μ)
    (hd : IsWeightFunction D.torus (F.radicalIdeal b') (F.radicalIdeal b) μ d)
    {A : Type u} [CommRing A] [Algebra k A] {g : Points k H A} (hg : IsUnit (g.val.ofConv d)) :
    ∃ t a, D.cellPt t a = g := by
  obtain ⟨hinj, f, hf, hall⟩ := D.cell
  set m := bigCellMap (D.torus : H →ₐ[k] AddMonoidAlgebra k X) D.root D.lneg D.lpos with hm
  have hmd : m d = MvPolynomial.C (AddMonoidAlgebra.single μ 1) := hd.bigCellMap_eq D F hb hb'
  -- the functions on the torus are fractions
  have hchar (ν : X) : MvPolynomial.C (AddMonoidAlgebra.single ν 1) ∈ m.fractionSubalgebra d := by
    let N := ∑ i ∈ b.support, (D.P.coroot' i ν).natAbs
    obtain ⟨e, he⟩ := F.exists_isWeightFunction hb' (μ := ν + N • μ) fun i hi ↦ by
      have h₁ : (D.P.coroot' i ν).natAbs ≤ N :=
        Finset.single_le_sum (f := fun i ↦ (D.P.coroot' i ν).natAbs) (fun _ _ ↦ Nat.zero_le _) hi
      have h₂ := hμ i hi
      rw [map_add, map_nsmul, nsmul_eq_mul]
      nlinarith [neg_abs_le (D.P.coroot' i ν), Int.natCast_natAbs (D.P.coroot' i ν)]
    refine ⟨e, N, ?_⟩
    rw [hmd, he.bigCellMap_eq D F hb hb', ← MvPolynomial.C_pow, ← MvPolynomial.C_mul]
    simp [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
  have hC (y : AddMonoidAlgebra k X) : MvPolynomial.C y ∈ m.fractionSubalgebra d := by
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | single ν c =>
      have h := (m.fractionSubalgebra d).smul_mem (hchar ν) c
      rwa [← MvPolynomial.algebraMap_eq, ← IsScalarTower.coe_toAlgHom' k, ← map_smul,
        AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one] at h
  refine exists_cellPoint_eq (f := d) hinj ?_ (fun p ↦ ?_) g hg
  · rw [← hm, hmd]
    refine .of_mul_eq_one (MvPolynomial.C (AddMonoidAlgebra.single (-μ) 1)) ?_
    rw [← MvPolynomial.C_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
      ← AddMonoidAlgebra.one_def, map_one]
  · have : UniqueSums X :=
      (Module.Free.chooseBasis ℤ X).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
    have : IsDomain (AddMonoidAlgebra k X) := NoZeroDivisors.to_isDomain _
    obtain ⟨r, hr, hfr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hf
    obtain ⟨s, hs⟩ := hr.exists_right_inv
    obtain ⟨h, n, hn⟩ := hall p
    change p ∈ m.fractionSubalgebra d
    have hp : p = m h * MvPolynomial.C s ^ n := by
      rw [← hn, hfr, mul_assoc, ← mul_pow, ← MvPolynomial.C_mul, hs, map_one, one_pow, mul_one]
    rw [hp]
    exact mul_mem (AlgHom.apply_mem_fractionSubalgebra d h) (pow_mem (hC s) n)

end BigCell

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- A Borel subgroup and its radical in a root decomposition of the torus. -/
theorem RootDecomposition.exists_base_radical_eq {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {ι : Type v}
    [Finite ι] {Y : Type u} [AddCommGroup Y] {R : RootDatum ι Λ Y} [R.IsReduced]
    (F : RootDecomposition φ R) (P : BorelTorus k H Λ) (hP : P.torus = φ) :
    ∃ b : R.Base, P.borel = F.borelIdeal b ∧ P.radical = F.radicalIdeal b ∧
      P.positiveRoots = R.root '' {i | b.IsPos i} := by
  subst hP
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq (P := P)
  exact ⟨b, hb, P.isUnipotentRadical.unique (hb ▸ F.isUnipotentRadical b), F.positiveRoots_eq hb⟩

variable {P Q : BorelTorus k H Λ} (hQ : Q.torus = P.torus)
  (hQ' : ∀ α, α ∈ Q.positiveRoots ↔ -α ∈ P.positiveRoots)

include hQ' in
/-- The sums of the positive roots of two opposite Borel subgroups. -/
theorem BorelTorus.twoRho_eq_neg : Q.twoRho = -P.twoRho := by
  have h : Q.positiveRoots = Neg.neg '' P.positiveRoots := by
    ext α
    rw [hQ', Set.image_neg_eq_neg, Set.mem_neg]
  rw [twoRho, twoRho, h, finsum_mem_image neg_injective.injOn,
    finsum_mem_neg_distrib _ P.finite_positiveRoots]

variable [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH hQ hQ' in
/-- **A function whose locus of invertibility is the big cell**, with its values at products of
points of the torus and of the unipotent radicals. -/
theorem IsReductive.exists_cellFunction : ∃ d : H, ∀ {A : Type u} [CommRing A] [Algebra k A],
    (∀ {g n n' : Points k H A} {t t' : Multiplicative Λ →* A},
      (∀ a ∈ P.radical, n.val.ofConv a = 0) → (∀ a ∈ Q.radical, n'.val.ofConv a = 0) →
      g * (torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) t' * n') =
        torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) t * n →
      g.val.ofConv d * t (.ofAdd P.twoRho) = t' (.ofAdd P.twoRho)) ∧
    ∀ {g : Points k H A}, IsUnit (g.val.ofConv d) → ∃ b u : Points k H A,
      (∀ a ∈ P.borel, b.val.ofConv a = 0) ∧ (∀ a ∈ Q.borel, u.val.ofConv a = 0) ∧ g = b * u := by
  obtain ⟨ι, _, D, b, F₀, htor, -, -, _, hev, hlpos, -, -, -, hpos⟩ := Q.exists_cellDatum hH
  have hP : P.torus = D.torus := hQ.symm.trans htor.symm
  let F : RootDecomposition D.torus D.P := htor ▸ F₀
  obtain ⟨bQ, -, hQr, hQp⟩ := F.exists_base_radical_eq Q htor.symm
  obtain ⟨bP, -, hPr, hPp⟩ := F.exists_base_radical_eq P hP
  have hbQ (i) : i ∈ D.lpos ↔ bQ.IsPos i := by
    simpa [hlpos] using congrArg (D.P.root i ∈ ·) (hpos.symm.trans hQp)
  have hbP (i) : bP.IsPos i ↔ ¬ bQ.IsPos i := by
    have h₁ := D.P.root.injective.mem_set_image (s := {i | bP.IsPos i}) (a := i)
    have h₂ := D.P.root.injective.mem_set_image (s := {i | bQ.IsPos i})
      (a := D.P.reflectionPerm i i)
    rw [← hPp, ← neg_neg (D.P.root i), ← hQ', ← D.P.reflection_apply_self,
      ← D.P.root_reflectionPerm, hQp, h₂] at h₁
    exact h₁.symm.trans (Base.IsPos.neg_iff_not bQ i)
  have hμ (i) (hi : i ∈ bQ.support) : 0 < D.P.coroot' i Q.twoRho :=
    ((hev _ _).trans (BorelTorus.coroot_twoRho hev hQp hi)).ge.trans_lt' two_pos
  obtain ⟨d, hd⟩ := F.exists_isWeightFunction hbP (μ := Q.twoRho) fun i hi ↦ (hμ i hi).le
  refine ⟨d, fun {A _ _} ↦ ⟨fun {g n n' t t'} hn hn' h ↦ ?_, fun {g} hg ↦ ?_⟩⟩
  · have htP (a) (ha : a ∈ P.borel) :
        (torusPoint (D.torus : H →ₐ[k] AddMonoidAlgebra k Λ) t).val.ofConv a = 0 := by
      rw [torusPoint, Points.val_ofAlgHom]
      change AddMonoidAlgebra.lift k A Λ t (D.torus a) = 0
      rw [← hP, show P.torus a = 0 from P.borel_le_ker_torus ha, map_zero]
    rw [hP, ← mul_assoc] at h
    have h₁ := hd.2 g n' t' (hQr ▸ hn')
    have h₂ := hd.2 (torusPoint (D.torus : H →ₐ[k] AddMonoidAlgebra k Λ) t * n *
      (torusPoint (D.torus : H →ₐ[k] AddMonoidAlgebra k Λ) t)⁻¹) 1 t fun a ha ↦ by
        change algebraMap k A (Coalgebra.counit a) = 0
        rw [show Coalgebra.counit (R := k) a = 0 from generatedIdeal_le_ker_counit _ ha, map_zero]
    have h₃ := hd.1 _ (hPr ▸ P.isUnipotentRadical.1.2.2.1 A _ n htP hn)
    rw [h₃, one_mul, mul_one, inv_mul_cancel_right, ← h, h₁, BorelTorus.twoRho_eq_neg hQ'] at h₂
    have hinv (t : Multiplicative Λ →* A) : t (.ofAdd (-P.twoRho)) * t (.ofAdd P.twoRho) = 1 := by
      rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
    linear_combination t' (.ofAdd P.twoRho) * t (.ofAdd P.twoRho) * h₂ -
      g.val.ofConv d * t (.ofAdd P.twoRho) * hinv t' + t' (.ofAdd P.twoRho) * hinv t
  · obtain ⟨s, r, hg⟩ := hd.exists_cellPt_eq D F hbQ hbP hμ hg
    refine ⟨_, _, fun a ha ↦ ?_, fun a ha ↦ ?_, hg.symm.trans (mul_assoc _ _ _)⟩
    · exact D.prod_x_apply_eq_zero F bP (fun i hi ↦ (hbP i).2 fun h ↦
        (D.mem_lneg_iff i).1 hi ((hbQ i).2 h)) _ (hPr ▸ P.isUnipotentRadical.1.1 ha)
    · have := Q.isBorel.1.1.1
      refine HopfPoint.mul_apply_eq_zero Q.borel (fun a ha ↦ ?_) (fun a ha ↦ ?_) ha
      · rw [torusPoint, Points.val_ofAlgHom]
        change AddMonoidAlgebra.lift k A Λ s (D.torus a) = 0
        rw [htor, show Q.torus a = 0 from Q.borel_le_ker_torus ha, map_zero]
      · exact D.prod_x_apply_eq_zero F bQ (fun i hi ↦ (hbQ i).1 hi) _
          (hQr ▸ Q.isUnipotentRadical.1.1 ha)

include hH hQ hQ' in
/-- **Points of the big cell after a map of rings.** -/
theorem IsReductive.exists_mul_eq_of_isUnit {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] {j : A →ₐ[k] B} {g : Points k H A} {t t' : Multiplicative Λ →* B}
    {n n' : Points k H B} (hn : ∀ a ∈ P.radical, n.val.ofConv a = 0)
    (hn' : ∀ a ∈ Q.radical, n'.val.ofConv a = 0)
    (h : pointsMap k H j g * (torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) t' * n') =
      torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) t * n) :
    ∃ δ : A, j δ * t (.ofAdd (∑ᶠ β ∈ P.positiveRoots, β)) =
        t' (.ofAdd (∑ᶠ β ∈ P.positiveRoots, β)) ∧
      (IsUnit δ → ∃ b u : Points k H A, (∀ a ∈ P.borel, b.val.ofConv a = 0) ∧
        (∀ a ∈ Q.borel, u.val.ofConv a = 0) ∧ g = b * u) := by
  obtain ⟨d, hd⟩ := hH.exists_cellFunction hQ hQ'
  exact ⟨g.val.ofConv d, hd.1 hn hn' h, hd.2⟩

include hH in
/-- A point of a Borel subgroup is the product of a point of the torus and one of the radical. -/
theorem IsReductive.exists_torusPoint_mul_eq (P : BorelTorus k H Λ) {A : Type u} [CommRing A]
    [Algebra k A] {g : Points k H A} (hg : ∀ a ∈ P.borel, g.val.ofConv a = 0) :
    ∃ (t : Multiplicative Λ →* A) (n : Points k H A), (∀ a ∈ P.radical, n.val.ofConv a = 0) ∧
      g = torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) t * n := by
  classical
  have : P.borel.IsHopfIdeal k := P.isBorel.prop.1.1
  have : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hH
  have hinj := P.productHom_injective (P.injective_torus_radical hH)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hA
  obtain ⟨g, rfl⟩ := exists_subgroupPoints_eq P.borel hg
  obtain ⟨n, hn⟩ := P.exists_subgroupPoints_mul_eq hinj (r := (r : _ →ₐ[k] H ⧸ P.borel)) hr g
  exact ⟨_, _, fun a ha ↦ subgroupPoints_vanish P.radical n ha, hn⟩

include hH hQ hQ' in
/-- **The big cell is the locus where a function is invertible**, for points in all rings. -/
theorem IsReductive.exists_isUnit_iff : ∃ d : H, ∀ {A : Type u} [CommRing A] [Algebra k A]
    (g : Points k H A), IsUnit (g.val.ofConv d) ↔ ∃ b u : Points k H A,
      (∀ a ∈ P.borel, b.val.ofConv a = 0) ∧ (∀ a ∈ Q.borel, u.val.ofConv a = 0) ∧ g = b * u := by
  obtain ⟨d, hd⟩ := hH.exists_cellFunction hQ hQ'
  refine ⟨d, fun {A _ _} g ↦ ⟨hd.2, ?_⟩⟩
  rintro ⟨b, u, hb, hu, rfl⟩
  have := Q.isBorel.prop.1.1
  obtain ⟨t, n, hn, rfl⟩ := hH.exists_torusPoint_mul_eq P hb
  obtain ⟨t', n', hn', h⟩ := hH.exists_torusPoint_mul_eq Q (g := u⁻¹)
    fun a ha ↦ HopfPoint.inv_apply_eq_zero Q.borel hu ha
  have h₁ := hd.1 (g := torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) t * n * u) hn hn'
    (by rw [← hQ, ← h, mul_inv_cancel_right])
  have hu' (t : Multiplicative Λ →* A) : IsUnit (t (.ofAdd P.twoRho)) :=
    (Group.isUnit _).map t
  exact isUnit_of_mul_isUnit_left (h₁ ▸ hu' t')

end HopfAlgebra
