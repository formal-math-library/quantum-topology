import Canon.Lemmas.MainEquivalence.ParabolicComodules.CellCharacters
import Canon.Lemmas.MainEquivalence.Parabolic.UnipotentFunctions

/-!
# Points of a parabolic subgroup with a large highest coefficient

Let `ξ` be the coordinate of the highest part of a representation for a one-parameter group `l`, a
line whose weight is not orthogonal to the roots of the unipotent part `N` of the attractor `P` of
`l`.  If the matrix coefficients `ξ (p w)` of a point `p` of `P` are multiples of the highest one,
then `p` is the product of a point of the Levi subgroup and an integral point of `N`.

## Main results

* `MainEquivalence.exists_pointsMap_eq_of_adjoin`: integral points of a closed subgroup.
* `MainEquivalence.exists_highestCoordinate`: the coordinate of the highest part.
* `MainEquivalence.exists_levi_mul_integral`: the decomposition.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic CategoryTheory RootPairing
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

namespace MainEquivalence

section Points

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {I : Ideal H}
  {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra k K] {j : A →ₐ[k] K}

/-- A point of a closed subgroup is integral if its values at generators of the functions are. -/
theorem exists_pointsMap_eq_of_adjoin {S : Set (H ⧸ I)} (hS : Algebra.adjoin k S = ⊤)
    (hj : Function.Injective j) {u : Points k H K} (hu : ∀ a ∈ I, pointHom u a = 0)
    (h : ∀ s ∈ S, Ideal.Quotient.liftₐ I (pointHom u) hu s ∈ j.range) :
    ∃ n : Points k H A, (∀ a ∈ I, pointHom n a = 0) ∧ pointsMap k H j n = u := by
  have htop : (⊤ : Subalgebra k (H ⧸ I)) ≤
      j.range.comap (Ideal.Quotient.liftₐ _ (pointHom u) hu) := hS ▸ Algebra.adjoin_le h
  have hu' (a : H) : pointHom u a ∈ j.range := htop (Algebra.mem_top (x := Ideal.Quotient.mk _ a))
  let n : H →ₐ[k] A := (AlgEquiv.ofInjective j hj).symm.toAlgHom.comp
    ((pointHom u).codRestrict j.range hu')
  have hn (a : H) : j (n a) = pointHom u a :=
    congrArg Subtype.val ((AlgEquiv.ofInjective j hj).apply_symm_apply ⟨_, hu' a⟩)
  exact ⟨Points.ofAlgHom k H n, fun a ha => hj ((hn a).trans ((hu a ha).trans (map_zero j).symm)),
    Units.ext (WithConv.ext (AlgHom.ext hn))⟩

end Points

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ} {V : FDComod k H} {χ : X}
  {v : V}

section Coefficients

variable {ξ : V →ₗ[k] k} (hv : FDComod.weightSpace φ V χ = k ∙ v) (hξv : ξ v = 1)
  (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ FDComod.weightSpace φ V ν, ξ x = 0)
  (hl : ∀ ν, ν ≠ χ → FDComod.weightSpace φ V ν ≠ ⊥ → l ν < l χ)
  {K : Type u} [CommRing K] [Algebra k K]

include hv hξv hξ hl

/-- The Levi subgroup multiplies the coordinate of the highest part by a character. -/
theorem pointHom_levi_mul_coeffMap {m : Points k H K}
    (hm : ∀ a ∈ fixedIdeal (innerAction φ) l, pointHom m a = 0) (u : Points k H K) (w : V) :
    pointHom (m * u) (FDComod.coeffMap V ξ w) =
      pointHom m (FDComod.coeffMap V ξ v) * pointHom u (FDComod.coeffMap V ξ w) := by
  have key (x : V) : pointHom m (FDComod.coeffMap V ξ x) =
      ξ x • pointHom m (FDComod.coeffMap V ξ v) := by
    obtain ⟨f, hf, rfl⟩ := FDComod.exists_finsupp_weight φ V x
    simp only [Finsupp.sum, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases hν : ν = χ
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hv ▸ hν ▸ hf ν : f ν ∈ k ∙ v)
      rw [← hc, map_smul, map_smul, map_smul, hξv, smul_eq_mul, mul_one]
    · rw [hξ ν hν _ (hf ν), zero_smul]
      by_cases h0 : f ν = 0
      · rw [h0, map_zero, map_zero]
      · refine hm _ (Ideal.subset_span ⟨χ - ν, ?_, FDComod.coeffMap_mem_grading V hξ (hf ν)⟩)
        have h := hl ν hν fun h => h0 (by simpa [h] using hf ν)
        rw [map_sub]
        omega
  have h (s : V.carrier ⊗[k] H) : Algebra.TensorProduct.lift (pointHom m) (pointHom u)
      (fun _ _ => Commute.all _ _) ((FDComod.coeffMap V ξ).rTensor H s) =
        pointHom m (FDComod.coeffMap V ξ v) *
          pointHom u (TensorProduct.lid k H (ξ.rTensor H s)) := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
    | tmul x a => simp [key x]
  rw [pointHom_mul, FDComod.comul_coeffMap, h, FDComod.coeffMap_apply V ξ w]

/-- A point of the attractor whose matrix coefficients along the highest part are multiples of the
highest one is the product of a point of the Levi subgroup and an integral point of the unipotent
part. -/
theorem exists_levi_mul_of_highestPart [CharZero k] [Algebra.FiniteType k H] [Module.Free ℤ X]
    {ι Y : Type*} [Finite ι] [AddCommGroup Y] {R : RootDatum ι X Y} (D : RootDecomposition φ R)
    (hχ : ∀ i, 0 < l (R.root i) → R.coroot' i χ ≠ 0) {A : Type u} [CommRing A] [Algebra k A]
    {j : A →ₐ[k] K} (hj : Function.Injective j) {p : Points k H K}
    (hp : ∀ a ∈ attractorIdeal (innerAction φ) l, pointHom p a = 0)
    (h : ∀ w, ∃ a, pointHom p (FDComod.coeffMap V ξ w) =
      pointHom p (FDComod.coeffMap V ξ v) * j a) :
    ∃ (m : Points k H K) (n : Points k H A),
      (∀ a ∈ fixedIdeal (innerAction φ) l, pointHom m a = 0) ∧
        (∀ a ∈ unipotentIdeal (innerAction φ) l, pointHom n a = 0) ∧
          m * pointsMap k H j n = p := by
  obtain ⟨m, u, hm, hu, rfl⟩ := exists_levi_mul_unipotent (innerAction φ) l hp
  have hvχ : v ∈ FDComod.weightSpace φ V χ := hv ▸ Submodule.mem_span_singleton_self v
  have h1 : Coalgebra.counit (R := k) (FDComod.coeffMap V ξ v) = 1 := by
    rw [FDComod.counit_coeffMap, hξv]
  have huv : pointHom u (FDComod.coeffMap V ξ v) = 1 := by
    have h2 := hu _ (sub_algebraMap_counit_mem (innerAction φ) l
      (FDComod.coeffMap_mem_grading V hξ hvχ) (by simp))
    rwa [h1, map_one, map_sub, map_one, sub_eq_zero] at h2
  have hunit : IsUnit (pointHom m (FDComod.coeffMap V ξ v)) := by
    refine IsUnit.of_mul_eq_one (pointHom m⁻¹ (FDComod.coeffMap V ξ v)) ?_
    rw [← pointHom_levi_mul_coeffMap hv hξv hξ hl hm, mul_inv_cancel, pointHom_one, h1, map_one]
  have hr (w : V) : pointHom u (FDComod.coeffMap V ξ w) ∈ j.range := by
    obtain ⟨a, ha⟩ := h w
    rw [pointHom_levi_mul_coeffMap hv hξv hξ hl hm, pointHom_levi_mul_coeffMap hv hξv hξ hl hm, huv,
      mul_one] at ha
    exact ⟨a, (hunit.mul_left_cancel ha).symm⟩
  obtain ⟨n, hn, rfl⟩ := exists_pointsMap_eq_of_adjoin (adjoin_coeffMap_eq_top D l V hvχ
    (by rw [hξv]; exact one_ne_zero) hξ (fun i hi => by
      have h2 := lieAction_rootVec_mem D hvχ i
      by_contra h0
      have h3 := hl (χ + R.root i) (by simpa using R.ne_zero i) fun h => h0 (by simpa [h] using h2)
      rw [map_add] at h3
      omega) hχ) hj hu (Set.forall_mem_range.2 hr)
  exact ⟨m, n, hm, hn, rfl⟩

end Coefficients

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Free ℤ X] [Simple V]

/-- **The highest part of an irreducible representation** for a dominant one-parameter group is a
line, if the highest weight is orthogonal to the simple roots that the group kills. -/
theorem apply_lt_of_isSingular {ι Y : Type*} [AddCommGroup Y] {R : RootDatum ι X Y} {b : R.Base}
    {T : TriangularFrame φ b} (hv : (T.weightRep V).IsSingular χ v) (h0 : v ≠ 0)
    (hl : ∀ i : b.support, 0 ≤ l (R.root i))
    (hχ : ∀ i : b.support, l (R.root i) = 0 → (T.weightRep V).f i v = 0) {μ : X} (hμ : μ ≠ χ)
    (hne : FDComod.weightSpace φ V μ ≠ ⊥) : l μ < l χ := by
  set ρ := T.weightRep V
  have key (w) (hw : ρ.lowerVec v w ≠ 0) :
      0 ≤ l (b.rootSum w) ∧ (w ≠ [] → 0 < l (b.rootSum w)) := by
    induction w with
    | nil => simp
    | cons i w ih =>
      have h1 := ih fun h => hw (by rw [Base.WeightRep.lowerVec, h, map_zero])
      have h2 := hl i
      have h3 : 0 < l (b.rootSum (i :: w)) := by
        rw [Base.rootSum_cons, map_add]
        by_cases hw' : w = []
        · subst hw'
          have h4 := mt (hχ i) hw
          rw [Base.rootSum_nil, map_zero]
          omega
        · have := h1.2 hw'
          omega
      exact ⟨h3.le, fun _ => h3⟩
  by_contra hcon
  refine hne (eq_bot_iff.2 fun x hx => ?_)
  have hle : ρ.lowerSpan v ≤ LinearMap.ker (ρ.component μ) := Submodule.span_le.2 (by
    rintro _ ⟨w, rfl⟩
    by_cases hw : ρ.lowerVec v w = 0
    · rw [hw]
      exact zero_mem _
    · refine (ρ.component_apply_of_mem μ (ρ.lowerVec_mem hv.mem w)).trans (if_neg fun h => ?_)
      have h1 := (key w hw).2 fun h' => hμ (by rw [← h, h', Base.rootSum_nil, sub_zero])
      rw [← h, map_sub] at hcon
      omega)
  rw [(TriangularFrame.simple_iff_isSimple.1 ‹Simple V›).lowerSpan_eq_top hv h0] at hle
  have h := ρ.component_apply_of_mem μ hx
  rw [if_pos rfl] at h
  exact h.symm.trans (hle trivial)

variable [Module.Finite ℤ X] (hH : IsReductive k H) (B : BorelTorus k H X) (hl : B.IsDominant l)
  (hχ : ∀ α ∈ B.positiveRoots, ∀ c, B.IsCoroot α c → (l α = 0 ↔ c χ = 0))

include hH hl hχ

/-- **The coordinate of the highest part** of an irreducible representation whose highest weight is
orthogonal exactly to the positive roots that the one-parameter group kills. -/
theorem exists_highestCoordinate (hV : B.IsHighestWeight V χ) : ∃ (v : V) (ξ : V →ₗ[k] k),
    FDComod.weightSpace B.torus V χ = k ∙ v ∧ ξ v = 1 ∧
      (∀ ν, ν ≠ χ → ∀ x ∈ FDComod.weightSpace B.torus V ν, ξ x = 0) ∧
        ∀ ν, ν ≠ χ → FDComod.weightSpace B.torus V ν ≠ ⊥ → l ν < l χ := by
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus hH
  obtain ⟨b, T, hb, hpos, hT⟩ := D.exists_triangularFrame_borelLie
  have := Fintype.ofFinite ι
  obtain ⟨v, hv, h0⟩ := (BorelTorus.isHighestWeight_iff hT).1 hV
  have hpos' (i : b.support) : R.root i ∈ B.positiveRoots :=
    hpos ▸ Set.mem_image_of_mem _ (b.isPos_of_mem_support i.2)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k h0
  refine ⟨v, f ∘ₗ (T.weightRep V).component χ, ?_, ?_, fun ν hν x hx => ?_, fun ν hν hne =>
    apply_lt_of_isSingular hv h0 (fun i => hl _ (hpos' i)) (fun i hi => ?_) hν hne⟩
  · refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hv.mem)
    rcases Base.WeightRep.lowerSpan_component hv.mem le_rfl ((TriangularFrame.simple_iff_isSimple
      (F := T).1 ‹Simple V›).lowerSpan_eq_top hv h0 ▸ Submodule.mem_top) hx with h | ⟨-, h⟩
    · exact h ▸ zero_mem _
    · exact h
  · rw [LinearMap.comp_apply, (T.weightRep V).component_apply_of_mem χ hv.mem, if_pos rfl, hf]
  · rw [LinearMap.comp_apply, (T.weightRep V).component_apply_of_mem χ hx, if_neg hν, map_zero]
  · obtain ⟨p, hp⟩ := (T.weightRep V).opposite.exists_e_pow_eq_zero i v
    obtain ⟨m, hm, hfm⟩ :=
      (T.weightRep V).exists_nat_of_singular i hv.mem h0 (hv.e_eq_zero i) hp
    have h : R.coroot' i χ = 0 := (hχ _ (hpos' i) _ (hb.isCoroot i)).1 hi
    obtain rfl : m = 0 := by omega
    simpa using hfm

omit [Simple V]

omit hH [ConnectedSpace (PrimeSpectrum H)] in
/-- The highest weight is not orthogonal to the roots of the unipotent part. -/
theorem coroot'_ne_zero_of_pos {ι Y : Type u} [Finite ι] [AddCommGroup Y] {R : RootDatum ι X Y}
    [R.IsReduced] (D : RootDecomposition B.torus R) {i : ι} (hi : 0 < l (R.root i)) :
    R.coroot' i χ ≠ 0 := by
  obtain ⟨b, hb, hR⟩ := D.exists_hasBasedRootDatum
  let := R.indexNeg
  by_cases h : b.IsPos i
  · exact fun h0 => hi.ne'
      ((hχ _ (D.positiveRoots_eq hb ▸ Set.mem_image_of_mem _ h) _ (hR.isCoroot i)).2 h0)
  · have h0 : R.root (-i) ∈ B.positiveRoots :=
      D.positiveRoots_eq hb ▸ Set.mem_image_of_mem _ ((Base.IsPos.neg_iff_not b i).2 h)
    have h1 := hl _ h0
    simp at h1
    omega

/-- **A point of a parabolic subgroup whose matrix coefficients along the highest part are multiples
of the highest one** is the product of a point of the Levi subgroup and an integral point of the
unipotent part. -/
theorem exists_levi_mul_integral {ξ : V →ₗ[k] k} (hv : FDComod.weightSpace B.torus V χ = k ∙ v)
    (hξv : ξ v = 1) (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ FDComod.weightSpace B.torus V ν, ξ x = 0)
    (hlt : ∀ ν, ν ≠ χ → FDComod.weightSpace B.torus V ν ≠ ⊥ → l ν < l χ)
    {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra k K] {j : A →ₐ[k] K}
    (hj : Function.Injective j) {p : Points k H K}
    (hp : ∀ a ∈ attractorIdeal (innerAction B.torus) l, pointHom p a = 0)
    (h : ∀ w, ∃ a, pointHom p (FDComod.coeffMap V ξ w) =
      pointHom p (FDComod.coeffMap V ξ v) * j a) :
    ∃ (m : Points k H K) (n : Points k H A),
      (∀ a ∈ fixedIdeal (innerAction B.torus) l, pointHom m a = 0) ∧
        (∀ a ∈ unipotentIdeal (innerAction B.torus) l, pointHom n a = 0) ∧
          m * pointsMap k H j n = p := by
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus hH
  exact exists_levi_mul_of_highestPart hv hξv hξ hlt D
    (fun i hi => coroot'_ne_zero_of_pos B hl hχ D hi) hj hp h

end MainEquivalence
