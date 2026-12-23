import Canon.ClassicalLanglands.DModule.IntermediateExtension
import Canon.Lemmas.LanglandsStatement.Semipurity.MixedExt
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.OperatorRing
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.DeRhamCount

/-!
# Semipurity on the open stratum of a delta module

Let `U` be an affine open with coordinates, `Y` the zero locus of those in `S` and `Z ⊆ Y` that of
`m` coordinates containing `S`. If the sections of `M` on `U` form the delta module of `Y`, then
`Ext^q(M_Z, O)` vanishes for `q + |S| < 2 m`, and for `Z` integral over an algebraically closed
field it is a line for `q + |S| = 2 m`: with `e = m - |S|` the codimension of `Z` in `Y`, this is
the degree `|S| + 2 e`.

## Main results

* `Semipurity.subsingleton_ext_deltaModule`: the vanishing.
* `Semipurity.nonempty_linearEquiv_deltaModule`: the fundamental class.
* `Semipurity.deltaRelations_eq_of_coord_eq`: any coordinates completing those of `Y` will do, so
  the two results apply to every piece of `Y` that is a coordinate subspace in such coordinates.
-/

universe t u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement CochainComplex

open scoped ModuleCat

noncomputable section

namespace SatakePackage.Semipurity

open _root_.Semipurity

section Frame

variable {A D : Type u} [CommRing A] [Ring D] {n : ℕ} {Φ : DifferentialFrame A D n} {z : Fin n → A}
  (hder : ∀ l i, Φ.der l (z i) = if l = i then 1 else 0)
  {S : Set (Fin n)} {N : ModuleCat.{u} D} {η : N} (hη : ∀ y, ∃ P : D, P • η = y)
  (hann : ∀ P : D, P • η = 0 ↔
    P ∈ Submodule.span D ((fun i => Φ.coeff (z i)) '' S ∪ Φ.op '' Sᶜ))
  (hreg : ∀ (T : Set (Fin n)) (j : Fin n), j ∉ T →
    IsSMulRegular (A ⧸ Ideal.span (z '' T)) (z j))

open Classical in
include hder hη hann hreg in
/-- The presentation of a module with the generator and relations of a delta module by a regular
family, in any order. -/
theorem exists_mixedPresentation :
    ∃ a : ModuleCat.of D D ⟶ N, ∀ σ : Equiv.Perm (Fin n),
      IsRegularFamily (fun i => mixedMul Φ (C := S.toFinset) (z := z) (σ i)) a.hom := by
  refine ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton D N η), fun σ => ⟨hη, ?_, fun j P hP => ?_⟩⟩
  · ext P
    rw [LinearMap.mem_ker]
    refine (hann P).trans ?_
    simp only [mixedMul, LinearMap.range_toSpanSingleton]
    rw [← Submodule.span_range_eq_iSup]
    refine iff_of_eq (congrArg (P ∈ Submodule.span D ·) (Set.ext fun P => ⟨?_, ?_⟩))
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨σ.symm i, by simp [mixedOp, hi]⟩
      · exact ⟨σ.symm i, by simp [mixedOp, show i ∉ S from hi]⟩
    · rintro ⟨i, rfl⟩
      by_cases hi : σ i ∈ S
      · exact .inl ⟨σ i, hi, by simp [mixedOp, hi]⟩
      · exact .inr ⟨σ i, hi, by simp [mixedOp, hi]⟩
  · exact mem_of_mixedMul_mem Φ (C := S.toFinset) (z := z)
      (fun i hi l hl => by
        rw [hder, if_neg]
        rintro rfl
        exact hl hi)
      (fun T l _ _ hl => hreg T l hl) (fun i : {i // i < j} => σ i.1)
      (j := σ j) (fun ⟨i, hi⟩ => i.2.ne (σ.injective hi)) (P := P) hP

variable {k : Type t} [Field k] [CharZero k] [Algebra k A] [Algebra k D]
  [HasExt.{u} (ModuleCat.{u} D)] {φ : A →+* D} (hφ : Φ.coeff = φ)
  (hk : ∀ r : k, φ (algebraMap k A r) = algebraMap k D r) {m : ℕ} (e : Fin m ↪ Fin n)
  (hS : S ⊆ Set.range e) {L : ModuleCat.{u} D}
  (hL : HasSocle φ (fun j => z (e j)) (Φ.op '' (Set.range e)ᶜ) L)

include hder hη hann hreg hφ hk hS hL in
/-- The extensions of a module with the generator and relations of a delta module by a module whose
socle has one horizontal generator. -/
theorem ext_of_hasSocle :
    ∃ r, r + S.ncard = m ∧ (∀ i, i < r → Subsingleton (Ext.{u} N L i)) ∧
      (Ideal.span (Set.range fun j => z (e j)) ≠ ⊤ →
        (∀ b, (∀ i, i ∉ Set.range e → Φ.der i b ∈ Ideal.span (Set.range fun j => z (e j))) →
          ∃ r : k, algebraMap k A r - b ∈ Ideal.span (Set.range fun j => z (e j))) →
        Nonempty (Ext.{u} N L r ≃ₗ[k] k)) := by
  classical
  subst hφ
  obtain ⟨ε, hnil, hε, hker, hor⟩ := hL
  obtain ⟨a, ha⟩ := exists_mixedPresentation hder hη hann hreg
  obtain ⟨r, hr, hlt, τ, hτ, hτr⟩ := exists_injective_ext_mixedQuotient (k := k) Φ hder e
    (fun i hi => hS (Set.mem_toFinset.1 hi)) a ha (L := L) fun j ℓ => hnil _ ⟨j, rfl⟩ ℓ
  refine ⟨r, by rwa [Set.ncard_eq_toFinset_card'], hlt, fun hI hconst => ?_⟩
  have hor' (i) (hi : i ∉ Set.range e) : Φ.op i • ε = 0 := hor _ ⟨i, hi, rfl⟩
  have hε0 : ε ≠ 0 := fun h => hI
    ((Ideal.eq_top_iff_one _).2 ((hε 1).1 (by rw [h, smul_zero])))
  have hscalar (t : k) : t • ε = Φ.coeff (algebraMap k A t) • ε := by
    rw [hk]
    rfl
  have hrange : LinearMap.range τ = k ∙ ε := by
    ext ℓ
    rw [hτr, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨hz0, hop0⟩
      obtain ⟨b, rfl⟩ := hker ℓ (by rintro _ ⟨j, rfl⟩; exact hz0 j)
      obtain ⟨t, ht⟩ := hconst b fun i hi => by
        have h := hop0 i hi
        rw [smul_smul, Φ.op_coeff, add_smul, mul_smul, hor' i hi, smul_zero, zero_add] at h
        exact (hε _).1 h
      refine ⟨t, ?_⟩
      have h := (hε _).2 ht
      rw [map_sub, sub_smul, sub_eq_zero] at h
      rw [hscalar, h]
    · rintro ⟨t, rfl⟩
      rw [hscalar]
      refine ⟨fun j => ?_, fun i hi => ?_⟩
      · rw [smul_smul, ← map_mul]
        exact (hε _).2 (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩))
      · rw [smul_smul, hk, ← Algebra.commutes, mul_smul, hor' i hi, smul_zero]
  exact ⟨(LinearEquiv.ofInjective τ hτ).trans ((LinearEquiv.ofEq _ _ hrange).trans
    (LinearEquiv.toSpanNonzeroSingleton k _ _ hε0).symm)⟩

end Frame

section Span

theorem mem_span_of_eq {D : Type u} {r' r : Semiring D} (h : r' = r) {s : Set D} {x : D} :
    x ∈ @Submodule.span D D r' (@NonUnitalNonAssocSemiring.toAddCommMonoid D
      (@NonAssocSemiring.toNonUnitalNonAssocSemiring D (@Semiring.toNonAssocSemiring D r')))
      (@Semiring.toModule D r') s ↔ x ∈ Submodule.span D s := by
  subst h
  rfl

theorem span_image_union_le {D : Type u} [Semiring D] {n : ℕ} {S : Set (Fin n)}
    {x x' y y' : Fin n → D} (h : ∀ i ∈ S, x' i = x i) {a : Fin n → Fin n → D}
    (ha : ∀ t ∉ S, ∀ l ∈ S, a t l = 0) (hy : ∀ t, y' t = ∑ l, a t l * y l) :
    Submodule.span D (x' '' S ∪ y' '' Sᶜ) ≤ Submodule.span D (x '' S ∪ y '' Sᶜ) := by
  refine Submodule.span_le.2 ?_
  rintro _ (⟨i, hi, rfl⟩ | ⟨t, ht, rfl⟩)
  · exact Submodule.subset_span (.inl ⟨i, hi, (h i hi).symm⟩)
  · rw [hy]
    refine Submodule.sum_mem _ fun l _ => ?_
    by_cases hl : l ∈ S
    · rw [ha t ht l hl, zero_mul]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨l, hl, rfl⟩))

end Span

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))

section

attribute [local instance] ClassicalLanglands.opRing

attribute [local instance 2000] ClassicalLanglands.opModule

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

/-- A coordinate is regular modulo any others. -/
theorem isSMulRegular_coord_quotient [IsNoetherianRing Γ(X.left, U)] (T : Set (Fin n)) {j : Fin n}
    (hj : j ∉ T) :
    IsSMulRegular (Γ(X.left, U) ⧸ Ideal.span (c.coord '' T)) (c.coord j) := by
  classical
  obtain ⟨p, g, rfl⟩ : ∃ (p : ℕ) (g : Fin p ↪ Fin n), Set.range g = T :=
    ⟨T.toFinset.card, T.toFinset.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _),
      Set.ext fun i => ⟨fun ⟨l, hl⟩ => hl ▸ Set.mem_toFinset.1 (T.toFinset.equivFin.symm l).2,
        fun hi => ⟨T.toFinset.equivFin ⟨i, Set.mem_toFinset.2 hi⟩, by simp⟩⟩⟩
  let h : Fin (p + 1) → Fin n := Fin.snoc g j
  have hinj : Function.Injective h := Fin.snoc_injective_iff.2 ⟨g.injective, hj⟩
  have hreg := isSMulRegular_quotient_span (x := fun i => c.coord (h i)) (fun i => c.deriv (h i))
    (fun i => by simp) (fun i l hil => by simp [hinj.ne hil]) (Fin.last p)
  have hset : (fun i => c.coord (h i)) '' Set.Iio (Fin.last p) = c.coord '' Set.range g := by
    ext y
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi.ne
      exact ⟨_, ⟨i, rfl⟩, by simp [h]⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i.castSucc, Fin.castSucc_lt_last i, by simp [h]⟩
  rw [hset] at hreg
  simpa [h] using hreg

/-- The coordinate derivatives of other coordinates are combinations of those of the first. -/
theorem differentialFrameOn_op_eq_sum (c' : CoordinateSystem k Γ(X.left, U) (Fin n)) (t : Fin n) :
    (differentialFrameOn X hU c').op t = ∑ l, (differentialFrameOn X hU c).coeff
      (c'.deriv t (c.coord l)) * (differentialFrameOn X hU c).op l := by
  refine evalOperators_injective X hU ?_
  have hop : ∀ (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (l : Fin n),
      evalOperators X hU.isCompact ((differentialFrameOn X hU c).op l) = c.derivOperator l :=
    fun c l => (AlgEquiv.ofBijective _ (evalOperators_bijective X hU c)).apply_symm_apply _
  rw [hop, map_sum]
  simp only [map_mul, hop]
  refine Subtype.ext (LinearMap.ext fun f => ?_)
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  refine ((congrArg (fun d : Derivation k _ _ => d f) (c.derivation_eq_sum (c'.deriv t))).trans
    ((congrFun (map_sum Derivation.coeFnAddMonoidHom
      (fun l => c'.deriv t (c.coord l) • c.deriv l) Finset.univ) f).trans
        (Finset.sum_apply _ _ _))).trans (Finset.sum_congr rfl fun l _ => ?_)
  rw [coe_differentialFrameOn_coeff]
  change c'.deriv t (c.coord l) * c.deriv l f =
    restrictSections X le_rfl (c'.deriv t (c.coord l)) * c.deriv l f
  rw [restrictSections_self]

/-- The delta relations of `Y` in the sections of the sheaf of operators. -/
theorem mem_deltaRelations (S : Set (Fin n)) (P : differentialOperatorsOn X U) :
    P ∈ deltaRelations hU c S ↔ (show (differentialOperatorSheaf X).obj.obj (op U) from P) ∈
      Submodule.span ((differentialOperatorSheaf X).obj.obj (op U))
        ((fun i => (coordinateFrame X hU c).coeff (c.coord i)) '' S ∪
          (coordinateFrame X hU c).op '' Sᶜ) :=
  mem_span_of_eq (sections_semiring_eq X U)

/-- The delta relations of `Y` do not depend on the coordinates completing those cutting out `Y`. -/
theorem deltaRelations_eq_of_coord_eq (c' : CoordinateSystem k Γ(X.left, U) (Fin n))
    {S : Set (Fin n)} (h : ∀ i ∈ S, c'.coord i = c.coord i) :
    deltaRelations hU c S = deltaRelations hU c' S := by
  have H (c c' : CoordinateSystem k Γ(X.left, U) (Fin n)) (h : ∀ i ∈ S, c'.coord i = c.coord i) :
      deltaRelations hU c' S ≤ deltaRelations hU c S :=
    span_image_union_le
      (fun i hi => (coe_differentialFrameOn_coeff X hU c' _).trans
        ((congrArg (mulOn X U) (h i hi)).trans (coe_differentialFrameOn_coeff X hU c _).symm))
      (fun t ht l hl => (coe_differentialFrameOn_coeff X hU c _).trans
        ((congrArg (mulOn X U) (by
          rw [← h l hl, CoordinateSystem.deriv_coord, if_neg]
          rintro rfl
          exact ht hl)).trans (map_zero (mulOn X U))))
      (differentialFrameOn_op_eq_sum hU c c')
  exact le_antisymm (H c' c fun i hi => (h i hi).symm) (H c c' h)

/-- The isomorphisms of the sections of `M` on `U` with the delta module of `Y`. -/
def DeltaEquiv (S : Set (Fin n)) (M : SheafOfModules.{u} (differentialOperatorSheaf X)) : Type u :=
  (differentialOperatorsOn X U ⧸ deltaRelations hU c S)
    ≃ₗ[differentialOperatorsOn X U] dSections M U

theorem exists_deltaMap {S : Set (Fin n)} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (E : DeltaEquiv hU c S M) :
    ∃ f : (differentialOperatorSheaf X).obj.obj (op U) → (sectionsAt U).obj M,
      Function.Surjective f ∧
        (∀ P Q : (differentialOperatorSheaf X).obj.obj (op U), f (P * Q) = P • f Q) ∧
        ∀ P : differentialOperatorsOn X U, f P = 0 ↔ P ∈ deltaRelations hU c S :=
  ⟨fun P => E.toFun (Submodule.Quotient.mk P),
    E.surjective.comp (Submodule.Quotient.mk_surjective (deltaRelations hU c S)),
    fun P Q => E.map_smul P (Submodule.Quotient.mk Q),
    fun _ => E.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero _)⟩

end

variable (S : Set (Fin n)) {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

omit [CharZero k] in
theorem functionOperators_eq_algebraMap (r : k) :
    functionOperators X U (algebraMap k Γ(X.left, U) r) =
      algebraMap k ((differentialOperatorSheaf X).obj.obj (op U)) r :=
  functionOperators_algebraMap r

/-- The sections of a delta module have one generator, with the delta relations. -/
theorem exists_deltaGenerator (E : DeltaEquiv hU c S M) :
    ∃ η : (sectionsAt U).obj M,
      (∀ y, ∃ P : (differentialOperatorSheaf X).obj.obj (op U), P • η = y) ∧
        ∀ P : (differentialOperatorSheaf X).obj.obj (op U), P • η = 0 ↔
          P ∈ Submodule.span ((differentialOperatorSheaf X).obj.obj (op U))
            ((fun i => (coordinateFrame X hU c).coeff (c.coord i)) '' S ∪
              (coordinateFrame X hU c).op '' Sᶜ) := by
  obtain ⟨f, hf, hmul, hker⟩ := exists_deltaMap hU c E
  have h (P : (differentialOperatorSheaf X).obj.obj (op U)) : P • f 1 = f P :=
    (hmul P 1).symm.trans (congrArg f (mul_one P))
  exact ⟨f 1, fun y => (hf y).imp fun P hP => (h P).trans hP, fun P =>
    (Eq.congr_left (h P)).trans ((hker P).trans (mem_deltaRelations hU c S P))⟩

variable [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
  [IsNoetherianRing Γ(X.left, U)] {m : ℕ} (e : Fin m ↪ Fin n) (hS : S ⊆ Set.range e)

include hU hS in
/-- The extensions of the sections of a delta module by the top local cohomology along `Z`: zero
below the codimension `r` of `Z` in `Y`, and in degree `r` the horizontal functions on `Z`. -/
theorem ext_deltaModule (E : DeltaEquiv hU c S M) {Z : Set X.left}
    (hZ : IsLocallyClosed Z)
    (hZeq : Z = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j)))) :
    ∃ r, r + S.ncard = m ∧
      (∀ i, i < r → Subsingleton (Ext.{u} ((sectionsAt U).obj M)
        (localModule U hZ (structureModule X) m) i)) ∧
      (IsAlgClosed k → (Ideal.span (Set.range fun j => c.coord (e j))).IsPrime →
        Nonempty (Ext.{u} ((sectionsAt U).obj M)
          (localModule U hZ (structureModule X) m) r ≃ₗ[k] k)) := by
  obtain ⟨η, hη, hann⟩ := exists_deltaGenerator hU c S E
  obtain ⟨r, hr, hlt, hline⟩ := ext_of_hasSocle (k := k) (z := c.coord)
    (fun l i => CoordinateSystem.deriv_coord c l i) hη hann
    (fun T j hj => isSMulRegular_coord_quotient c T hj) (coordinateFrame_coeff X hU c)
    functionOperators_eq_algebraMap e hS (hasSocle_structureModule X hU c e hZ hZeq).2
  refine ⟨r, hr, hlt, fun hk hI => hline hI.ne_top fun b hb => ?_⟩
  obtain ⟨t, ht⟩ := exists_algebraMap_eq_of_D_eq_zero (kaehler_mk_eq_zero c e hb)
  exact ⟨t, Ideal.Quotient.eq.1 ht⟩

variable [Smooth X.hom] (hM : IsChartModule U M) (E : DeltaEquiv hU c S M) {Z : Set X.left}
  (hZ : IsLocallyClosed Z)
  (hZeq : Z = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j))))

include hU hS hM E hZeq in
/-- The extensions by `O` of the delta module of `Y` with supports in `Z` vanish below the degree
`2 m - |S|`. -/
theorem subsingleton_ext_deltaModule {q : ℕ} (hq : q + S.ncard < 2 * m) :
    Subsingleton (Ext.{u} ((extendByZero hZ).obj M) (structureModule X) q) := by
  obtain ⟨hlt, hExt⟩ := ext_structureModule hU c e hZ hZeq hM
  by_cases h : q < m
  · exact hlt q h
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    obtain ⟨F⟩ := hExt i
    obtain ⟨r, hr, hlt, -⟩ := ext_deltaModule hU c S e hS E hZ hZeq
    have := hlt i (by omega)
    exact F.toEquiv.subsingleton

include hU hS hM E hZeq in
/-- For an integral `Z` over an algebraically closed field the extensions by `O` of the delta
module of `Y` with supports in `Z` are a line in degree `2 m - |S|`. -/
theorem nonempty_linearEquiv_deltaModule [IsAlgClosed k]
    (hI : (Ideal.span (Set.range fun j => c.coord (e j))).IsPrime) {q : ℕ}
    (hq : q + S.ncard = 2 * m) :
    Nonempty (Ext.{u} ((extendByZero hZ).obj M) (structureModule X) q ≃ₗ[k] k) := by
  obtain ⟨r, hr, -, hline⟩ := ext_deltaModule hU c S e hS E hZ hZeq
  obtain rfl : q = m + r := by omega
  obtain ⟨F⟩ := (ext_structureModule hU c e hZ hZeq hM).2 r
  obtain ⟨F'⟩ := hline inferInstance hI
  exact ⟨F.trans F'⟩

end SatakePackage.Semipurity
