import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Radical
import Canon.Lemmas.MainEquivalence.Atlas.SectionAtlas
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalPresented
import Canon.Lemmas.MainEquivalence.Chart.RootDerivations
import Canon.Lemmas.MainEquivalence.Nilpotency.TorusPart

/-!
# Root elements of positive roots in coordinates

The root subgroup of a positive root lies in the unipotent radical of the Borel subgroup. There the
coordinates of lower degree are zero and that of the root is linear. So a product of root elements,
in any order and with repetitions, is triangular: it is an atlas of the double cosets of the radical
for two charts if its functions span the cohomology of the lines of the positive roots.

## Main results

* `HopfAlgebra.IsRootHom.apply_eq_zero_of_mem_radical`: positive root subgroups lie in the radical.
* `HopfAlgebra.BorelTorus.exists_isAtlas_radicalCospan`: products of root elements are atlases.
* `HopfAlgebra.CellDatum.exists_root_eq`: the roots of a cell datum are all roots.
-/

noncomputable section

universe u v w

open CategoryTheory TensorProduct BunUnipotent PositiveGradedBialgebra

namespace PositiveGradedBialgebra.Generators

open HopfAlgebra

variable {k : Type*} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ} {𝒜 : X → Submodule k H} [GradedAlgebra 𝒜]
  {I : Type*} (G : Generators (k := k) 𝒜 I) {B : Type*} [CommRing B] [Algebra k B]

/-- Changes of the factors change a coordinate of a product by the sum, if the coordinates of lower
level stay the same. -/
theorem coord_prod_ofFn_sub (hA : IsPositiveGrading deg 𝒜) {i : I} {n : ℕ}
    {g g' : Fin n → Points k H B} (h : ∀ l, G.Agree (deg := deg) (deg (G.degree i)) (g l) (g' l)) :
    G.Agree (deg := deg) (deg (G.degree i)) (List.ofFn g).prod (List.ofFn g').prod ∧
      G.coord (List.ofFn g).prod i - G.coord (List.ofFn g').prod i =
        ∑ l, (G.coord (g l) i - G.coord (g' l) i) := by
  induction n with
  | zero => exact ⟨fun _ _ ↦ rfl, by simp⟩
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := ih fun l ↦ h l.succ
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.sum_univ_succ, ← h₂]
    exact ⟨G.agree_mul hA (h 0) h₁, G.coord_mul_sub hA (h 0) h₁⟩

end PositiveGradedBialgebra.Generators

namespace HopfAlgebra

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {α : X} {u : H →ₐ[k] Polynomial k}

/-- The root subgroups of the positive roots lie in the unipotent radical. -/
theorem IsRootHom.apply_eq_zero_of_mem_radical [ConnectedSpace (PrimeSpectrum H)]
    (hu : IsRootHom (P.torus : H →ₐ[k] AddMonoidAlgebra k X) α u) (hG : IsReductive k H)
    (hα : α ∈ P.positiveRoots) {a : H} (ha : a ∈ P.radical) : u a = 0 := by
  obtain ⟨ι, _, D, b, F, -, -, -, -, -, -, -, hrad, -, hpos⟩ := P.exists_cellDatum hG
  rw [hpos] at hα
  obtain ⟨i, hi, rfl⟩ := hα
  obtain ⟨ξ, hξ, hker⟩ := hu.exists_tangent
  have hle : k ∙ ξ ≤ F.rootSpan {i | b.IsPos i} :=
    (Submodule.span_singleton_le_iff_mem _ _).2 ((Submodule.span_singleton_le_iff_mem _ _).2
      (F.rootVec_mem_rootSpan (S := {i | b.IsPos i}) hi) (F.mem_span_rootVec hξ))
  exact RingHom.mem_ker.1 (hker (generatedIdeal_anti hle (hrad ▸ ha : a ∈ F.radicalIdeal b)))

omit [CharZero k] in
/-- A root homomorphism takes functions of a degree on the radical to monomials. -/
theorem IsRootHom.eq_nsmul_of_coeff_ne_zero
    (hu : IsRootHom (P.torus : H →ₐ[k] AddMonoidAlgebra k X) α u) [P.radical.IsHopfIdeal k]
    {v : H ⧸ P.radical →ₐ[k] Polynomial k} (hv : v.comp (Ideal.Quotient.mkₐ k P.radical) = u)
    {x : X} {a : H ⧸ P.radical}
    (ha : a ∈ (CharacterAction.conjugation P.isNormalised_radical).grading x) {n : ℕ}
    (hn : (v a).coeff n ≠ 0) : x = n • α := by
  let T := CharacterAction.conjugation P.isNormalised_radical
  let t := universalTorusPoint k X
  let g (r : Polynomial (AddMonoidAlgebra k X)) : Points k (H ⧸ P.radical) _ :=
    Points.ofAlgHom k _ ((Polynomial.aeval r).comp v)
  have hg (r) : subgroupPoints P.radical (g r) = rootPoint u r := by
    rw [← hv]
    rfl
  have h : T.act t (g .X) = g (t (Multiplicative.ofAdd α) * .X) :=
    subgroupPoints_injective P.radical (by
      rw [CharacterAction.subgroupPoints_act, hg, hg, hu.conj_rootPoint])
  have h' := congrArg (fun p ↦ (pointHom p a).coeff n) h
  rw [T.pointHom_act_apply, T.mem_grading.mp ha, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)] at h'
  have hc (c : AddMonoidAlgebra k X) (p : Polynomial k) :
      (Polynomial.aeval (.C c * .X : Polynomial (AddMonoidAlgebra k X)) p).coeff n =
        p.coeff n • c ^ n := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq, add_smul]
    | monomial m b =>
      rw [Polynomial.aeval_monomial, ← Algebra.smul_def, Polynomial.coeff_smul, mul_pow,
        ← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
      split_ifs with h₁ h₂ h₂
      · rw [h₁]
      · exact absurd h₁.symm h₂
      · exact absurd h₂.symm h₁
      · simp
  have h₁ : (Polynomial.aeval (.X : Polynomial (AddMonoidAlgebra k X)) (v a)).coeff n =
      (v a).coeff n • 1 := by
    simpa using hc 1 (v a)
  have h₂ : (v a).coeff n • AddMonoidAlgebra.of k X (Multiplicative.ofAdd x) =
      (v a).coeff n • AddMonoidAlgebra.of k X (Multiplicative.ofAdd α) ^ n := by
    refine Eq.trans ?_ (h'.trans (hc _ _))
    change _ = (Polynomial.aeval (.X : Polynomial (AddMonoidAlgebra k X)) (v a) *
      .C (AddMonoidAlgebra.of k X (Multiplicative.ofAdd x))).coeff n
    rw [Polynomial.coeff_mul_C, h₁, smul_mul_assoc, one_mul]
  have h₃ := smul_right_injective _ hn h₂
  rw [← map_pow] at h₃
  exact Multiplicative.ofAdd.injective (AddMonoidAlgebra.of_injective h₃)

variable [DecidableEq X] {deg : X →+ ℤ} [P.radical.IsHopfIdeal k] {I : Type v}
  (G : Generators (k := k) (CharacterAction.conjugation P.isNormalised_radical).grading I)
  (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)

omit [CharZero k] [DecidableEq X] in
include hA in
/-- A generator of degree at most that of the root is linear on its root subgroup, and zero if the
degrees are different. -/
theorem IsRootHom.apply_elem_eq (hu : IsRootHom (P.torus : H →ₐ[k] AddMonoidAlgebra k X) α u)
    {v : H ⧸ P.radical →ₐ[k] Polynomial k} (hv : v.comp (Ideal.Quotient.mkₐ k P.radical) = u)
    {i : I} (hi : deg (G.degree i) ≤ deg α) :
    v (G.elem i) = .C ((v (G.elem i)).coeff 1) * .X ∧
      (G.degree i ≠ α → (v (G.elem i)).coeff 1 = 0) := by
  have h (n) (hn : (v (G.elem i)).coeff n ≠ 0) := hu.eq_nsmul_of_coeff_ne_zero hv (G.elem_mem i) hn
  refine ⟨Polynomial.ext fun n ↦ ?_, fun hne ↦ not_not.mp fun h1 ↦ hne (by simpa using h 1 h1)⟩
  rw [Polynomial.coeff_C_mul_X]
  split_ifs with h1
  · rw [h1]
  by_contra hn
  have hpos := G.zero_lt_deg_degree hA i
  rw [h n hn, map_nsmul, nsmul_eq_mul] at hi hpos
  rcases Nat.lt_or_ge n 1 with h0 | h2
  · obtain rfl : n = 0 := by omega
    simp at hpos
  have h2' : (2 : ℤ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  nlinarith

include hA in
/-- Some generator of the degree of the root is not zero on the root subgroup. -/
theorem IsRootHom.exists_elem_coeff_ne_zero
    (hu : IsRootHom (P.torus : H →ₐ[k] AddMonoidAlgebra k X) α u)
    {v : H ⧸ P.radical →ₐ[k] Polynomial k} (hv : v.comp (Ideal.Quotient.mkₐ k P.radical) = u) :
    ∃ i, G.degree i = α ∧ (v (G.elem i)).coeff 1 ≠ 0 := by
  by_contra! h
  have h1 (i) : (v (G.elem i)).coeff 1 = 0 := by
    by_contra hi
    exact hi (h i (by simpa using hu.eq_nsmul_of_coeff_ne_zero hv (G.elem_mem i) hi))
  have h0 (i) : (v (G.elem i)).coeff 0 = 0 := by
    by_contra hi
    exact G.degree_ne_zero i (by simpa using hu.eq_nsmul_of_coeff_ne_zero hv (G.elem_mem i) hi)
  have key (q : MvPolynomial I k) : (v (MvPolynomial.aeval G.elem q)).coeff 1 = 0 := by
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => rw [map_add, map_add, Polynomial.coeff_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, map_mul, Polynomial.mul_coeff_one, hp, MvPolynomial.aeval_X, h0, h1]
      simp
  obtain ⟨a, ha⟩ := hu.1 .X
  obtain ⟨q, hq⟩ := G.aeval_surjective hA (Ideal.Quotient.mkₐ k P.radical a)
  have := key q
  rw [hq, ← AlgHom.comp_apply, hv, ha, Polynomial.coeff_X_one] at this
  exact one_ne_zero this

variable {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R} {t : Multiplicative X →* R}

omit [DecidableEq X] in
/-- **Products of root elements are atlases** of the double cosets of the radical if the functions
span the cohomology of the lines of the positive roots. -/
theorem BorelTorus.exists_isAtlas_radicalCospan [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
    (hker : ∀ α ∈ P.positiveRoots,
      FiniteDimensional k (LinearMap.ker (lineDifference a₀ a₁ (t (Multiplicative.ofAdd α)))))
    {n : ℕ} {α : Fin n → X} (hα : ∀ l, α l ∈ P.positiveRoots) {u : Fin n → (H →ₐ[k] Polynomial k)}
    (hu : ∀ l, IsRootHom (P.torus : H →ₐ[k] AddMonoidAlgebra k X) (α l) (u l)) {f : Fin n → R}
    (hf : ∀ β ∈ P.positiveRoots, Submodule.span k (f '' {l | α l = β}) ⊔
      LinearMap.range (lineDifference a₀ a₁ (t (Multiplicative.ofAdd β))) = ⊤)
    {s : ∀ C : CommAlgCat.{u} k, (Fin n → C) → Points k (H ⧸ P.radical) (R ⊗[k] C)}
    (hs : ∀ C v, subgroupPoints P.radical (s C v) =
      (List.ofFn fun l ↦ rootPoint (u l) (f l ⊗ₜ[k] v l)).prod) :
    ∃ N, ∀ {A₀ : CommAlgCat.{u} k} {v₀ : Fin n → A₀},
      Function.Bijective (MvPolynomial.aeval (R := k) v₀) →
        (P.radicalCospan a₀ a₁ t).IsAtlasObject (s A₀ v₀) N := by
  classical
  obtain ⟨deg, I, _, G, hA, hmem⟩ := P.exists_generators_radical hG
  have hcard : ∀ β ∈ P.positiveRoots, Nat.card {i : I // G.degree i = β} = 1 := fun β hβ ↦ by
    obtain ⟨-, -, -, h1, -⟩ := P.exists_isPositiveGrading_radical hG
    rw [← G.finrank_degreeDerivations hA β, h1 β hβ]
  have hinj (i j : I) (h : G.degree i = G.degree j) : i = j := by
    have := (Nat.card_eq_one_iff_unique.mp (hcard _ (hmem j))).1
    exact congrArg Subtype.val (Subsingleton.elim (α := {i : I // G.degree i = G.degree j})
      ⟨i, h⟩ ⟨j, rfl⟩)
  let v (l : Fin n) : H ⧸ P.radical →ₐ[k] Polynomial k := Ideal.Quotient.liftₐ P.radical (u l)
    fun a ha ↦ (hu l).apply_eq_zero_of_mem_radical hG (hα l) ha
  have hv (l) : (v l).comp (Ideal.Quotient.mkₐ k P.radical) = u l := AlgHom.ext fun _ ↦ rfl
  choose β hβ hc using fun l ↦ (hu l).exists_elem_coeff_ne_zero G hA (hv l)
  let c (l : Fin n) : k := (v l (G.elem (β l))).coeff 1
  have := fun i ↦ hker _ (hmem i)
  let g (C : CommAlgCat.{u} k) (l : Fin n) (r : C) : Points k (H ⧸ P.radical) (R ⊗[k] C) :=
    Points.ofAlgHom k _ ((Polynomial.aeval (f l ⊗ₜ[k] r)).comp (v l))
  have hg (C l r) : subgroupPoints P.radical (g C l r) = rootPoint (u l) (f l ⊗ₜ[k] r) := rfl
  have hsg (C w) : s C w = (List.ofFn fun l ↦ g C l (w l)).prod := subgroupPoints_injective _ (by
    rw [hs, map_list_prod, List.map_ofFn]
    rfl)
  have hcoord (C l r i) : G.coord (g C l r) i = Polynomial.aeval (f l ⊗ₜ[k] r) (v l (G.elem i)) :=
    rfl
  refine G.exists_isAtlas hA (t := fun i ↦ t (Multiplicative.ofAdd (G.degree i))) (β := β)
    (f := fun l ↦ c l • f l) (fun C g i ↦ ?_) (fun {A B} h w ↦ ?_) (fun C w w' i hw ↦ ?_)
    fun i ↦ ?_
  · refine (congrArg (fun g ↦ G.coord g i) ((CharacterAction.conjugation
      P.isNormalised_radical).act_eq_scale G hA (chartCharacter t C) g)).trans ?_
    exact G.coord_scale hA _ g i
  · refine subgroupPoints_injective _ ?_
    rw [← pointsMap_subgroupPoints, hs, hs, map_list_prod, List.map_ofFn]
    congr 2
    funext l
    exact (pointsMap_rootPoint _ _ _).trans (congrArg _ (by simp [chartFunctor]))
  · have hle (l) (hl : ¬ deg (G.degree (β l)) < deg (G.degree i)) (j)
        (hj : deg (G.degree j) ≤ deg (G.degree i)) := (hu l).apply_elem_eq G hA (hv l) (i := j)
      (hj.trans (by rw [← hβ l]; exact not_lt.mp hl))
    have hagree (l) : G.Agree (deg := deg) (deg (G.degree i)) (g C l (w l)) (g C l (w' l)) := by
      intro j hj
      by_cases hl : deg (G.degree (β l)) < deg (G.degree i)
      · rw [hw l hl]
      · obtain ⟨h₁, h₂⟩ := hle l hl j hj.le
        rw [hcoord, hcoord, h₁, h₂ fun h ↦ hl (by rwa [hβ l, ← h])]
        simp
    rw [hsg, hsg, (G.coord_prod_ofFn_sub hA hagree).2, ← Finset.subtype_univ,
      Finset.sum_subtype_eq_sum_filter (f := fun l ↦ (c l • f l) ⊗ₜ[k] (w l - w' l)),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : deg (G.degree (β l)) < deg (G.degree i)
    · rw [if_neg (by rintro rfl; exact hl.false), hw l hl, sub_self]
    obtain ⟨h₁, h₂⟩ := hle l hl i le_rfl
    rw [hcoord, hcoord, h₁]
    split_ifs with h
    · subst h
      simp [c, tmul_sub, Algebra.smul_def]
    · rw [h₂ fun h' ↦ h (hinj _ _ (by rw [hβ l, h']))]
      simp
  · refine Eq.trans (congrArg₂ (· ⊔ ·) ?_ rfl) (hf _ (hmem i))
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨⟨l, rfl⟩, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, (hβ l).symm, rfl⟩)
    · rintro _ ⟨l, hl, rfl⟩
      refine (Submodule.smul_mem_iff _ (hc l)).mp (Submodule.subset_span ⟨⟨l, hinj _ _ ?_⟩, rfl⟩)
      rw [hβ l]
      exact hl

end HopfAlgebra

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {ι Y : Type u} [AddCommGroup Y]
  (D : CellDatum k H ι Λ Y)

/-- Every root of the torus of a cell datum is one of its roots. -/
theorem exists_root_eq (hD : D.torus = P.torus) {α : Λ} (hα : α ∈ P.roots) :
    ∃ i, D.P.root i = α := by
  classical
  have : Finite ι := Set.finite_univ_iff.1 ((D.lneg.finite_toSet.union D.lpos.finite_toSet).subset
    fun i _ ↦ (em _).symm.imp (D.mem_lneg_iff i).2 id)
  have := Fintype.ofFinite ι
  obtain ⟨h₀, hne⟩ := hα
  obtain ⟨ξ, hξ, hξ₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [P.mem_weightSpace_iff_forall_lie] at hξ
  obtain ⟨⟨c, a⟩, hca⟩ := (D.tangent k).surjective ⟨PointDerivation.toForm k H ξ,
    fun a b ↦ PointDerivation.toForm_mul ξ a b⟩
  have key (l : Λ →+ k) : (0, fun i ↦ l (D.P.root i) * a i) = l α • (c, a) := by
    refine (D.tangent k).injective (Subtype.ext (WithConv.toConv_injective ?_))
    have ht : (D.tangent k (l, 0)).1 = PointDerivation.toForm k H (torusLie P.torus l) := by
      rw [D.tangent_apply, ← hD, ← coe_torusTangent]
      simp
    rw [← D.toConv_tangent_mul_sub l c a, map_smul, hca, ht]
    refine WithConv.ext (LinearMap.ext fun b ↦ ?_)
    refine (PointDerivation.toForm_lie _ _ b).symm.trans ?_
    rw [hξ]
    rfl
  have hsep (x : Λ) (h : ∀ l : Λ →+ k, l x = 0) : x = 0 :=
    (Module.forall_dual_apply_eq_zero_iff ℤ x).1 fun φ ↦ Int.cast_eq_zero.1
      (h ((Int.castAddHom k).comp φ.toAddMonoidHom))
  have hc : c = 0 := by
    by_contra hc
    exact h₀ (hsep α fun l ↦ (smul_eq_zero.1 (congrArg Prod.fst (key l)).symm).resolve_right hc)
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    refine hξ₀ (PointDerivation.ext fun b ↦ ?_)
    have h' := congrArg (fun v : tangentSpace k H k ↦ v.1 b) hca
    rw [show (c, a) = 0 from Prod.ext hc (funext h), map_zero] at h'
    exact h'.symm.trans (by simp)
  refine ⟨i, ?_⟩
  refine sub_eq_zero.1 (hsep _ fun l ↦ ?_)
  rw [map_sub, sub_eq_zero]
  exact mul_right_cancel₀ hi (congrFun (congrArg Prod.snd (key l)) i)

variable [ConnectedSpace (PrimeSpectrum H)] [P.radical.IsHopfIdeal k] {D} {n : ℕ} {i : Fin n → ι}

omit [Algebra.FiniteType k H] in
/-- Products of root elements of positive roots are points of the unipotent radical. -/
theorem exists_subgroupPoints_radical_eq (hG : IsReductive k H) (hD : D.torus = P.torus)
    (hi : ∀ t, D.P.root (i t) ∈ P.positiveRoots) {R : Type u} [CommRing R] [Algebra k R]
    (x : Fin n → R) : ∃ g : Points k (H ⧸ P.radical) R,
      subgroupPoints P.radical g = (List.ofFn fun t ↦ D.x (i t) (x t)).prod := by
  refine (subgroupPoints P.radical).mem_range.1 (Subgroup.list_prod_mem _ fun y hy ↦ ?_)
  obtain ⟨t, rfl⟩ := (List.mem_ofFn' _ _).1 hy
  exact exists_subgroupPoints_eq P.radical fun a ha ↦ (congrArg (Polynomial.aeval (x t))
    ((hD ▸ D.isRootHom (i t)).apply_eq_zero_of_mem_radical hG (hi t) ha)).trans (map_zero _)

end HopfAlgebra.CellDatum
