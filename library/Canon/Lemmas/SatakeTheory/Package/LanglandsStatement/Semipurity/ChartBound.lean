import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.LanglandsStatement.Semipurity.DualFields
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.StructureSheafChart

/-!
# The upper bound on a coordinate subspace

Let `U` be an affine chart with `n` coordinates, `Y` the zero locus of `m` of them and `v` a
family of `d` vector fields closed under brackets, independent at every point of `U`. A D-module
whose sections on `U` are the union of finite lattices stable under `v`, as for a module
equivariant along orbits of dimension `d`, has no extensions by `O` with supports in `Y` in degrees
`q` with `q + n < 2 m + d`: its compactly supported cohomology on `Y` lives in degrees at most
`2 dim Y - d`.

## Main results

* `Semipurity.exists_adaptedFields`: commuting dual fields with lattices and bases.
* `Semipurity.subsingleton_ext_of_vectorFields`: the bound.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement

open scoped ModuleCat

noncomputable section

namespace SatakePackage.Semipurity

open _root_.Semipurity

open SatakePackage

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
  [IsNoetherianRing Γ(X.left, U)]
  {d : ℕ} {v : Fin d → (differentialOperatorSheaf X).obj.obj (op U)}
  {θ : Fin d → Derivation ℤ Γ(X.left, U) Γ(X.left, U)}

/-- Enough of the chosen coordinates are among those cutting out the subspace. -/
theorem exists_embedding_range {m : ℕ} (e : Fin m ↪ Fin n) (S : Fin d ↪ Fin n) :
    ∃ (r : ℕ) (f : Fin r ↪ Fin d) (g : Fin r → Fin m),
      m + d ≤ n + r ∧ ∀ i, e (g i) = S (f i) := by
  classical
  let A := Finset.univ.filter fun j => S j ∈ Set.range e
  have hA : ∀ i, S (A.equivFin.symm i).1 ∈ Set.range e := fun i =>
    (Finset.mem_filter.1 (A.equivFin.symm i).2).2
  refine ⟨A.card, A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _),
    fun i => (hA i).choose, ?_, fun i => (hA i).choose_spec⟩
  have h := Finset.card_union_add_card_inter (Finset.univ.map e) (Finset.univ.map S)
  have hinter : (Finset.univ.map e) ∩ (Finset.univ.map S) = A.map S := by
    ext l
    simp only [A, Finset.mem_inter, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_range]
    constructor
    · rintro ⟨⟨i, rfl⟩, j, hj⟩
      exact ⟨j, ⟨i, hj.symm⟩, hj⟩
    · rintro ⟨j, ⟨i, hi⟩, rfl⟩
      exact ⟨⟨i, hi⟩, j, rfl⟩
  rw [hinter, Finset.card_map, Finset.card_map, Finset.card_map, Finset.card_univ,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h
  have := Finset.card_le_univ (Finset.univ.map e ∪ Finset.univ.map S)
  rw [Fintype.card_fin] at this
  omega

variable (hv : ∀ a f, v a * functionOperators X U f =
    functionOperators X U f * v a + functionOperators X U (θ a f))
  (hord : ∀ a, v a ∈ (differentialFrameOn X hU c).orderLT 2)
  (hbr : ∀ a b, v a * v b - v b * v a ∈ (combination (functionOperators X U) v).range)
  (S : Fin d ↪ Fin n) (hdet : IsUnit (Matrix.of fun a i => θ a (c.coord (S i))).det)

/-- Stability of lattices passes to combinations of the fields. -/
theorem IsLatticeModule.of_mem_range {R D : Type*} [CommRing R] [Ring D] {ψ : R →+* D}
    {d e : ℕ} {v : Fin d → D} {w : Fin e → D} (hw : ∀ j, w j ∈ (combination ψ v).range)
    {N : Type*} [AddCommGroup N] [Module D N] (hN : IsLatticeModule ψ v N) :
    IsLatticeModule ψ w N := by
  refine ⟨hN.1, fun s => ?_⟩
  obtain ⟨p, mm, hs, hmm⟩ := hN.2 s
  refine ⟨p, mm, hs, fun j a => ?_⟩
  obtain ⟨cw, hcw⟩ := hw j
  rw [← hcw, combination_apply, Finset.sum_smul]
  refine sum_mem fun l _ => ?_
  rw [smul_eq_mul, mul_smul]
  exact smul_mem_range_combination ψ _ (hmm l a)

/-- The commuting fields dual to some of the coordinates of a frame, with stable lattices of
operators and bases of operators adapted to every subfamily. -/
theorem exists_adaptedFields_of_frame {R D : Type u} [CommRing R] [Ring D] {ψ : R →+* D} {n d : ℕ}
    (Φ : DifferentialFrame R D n) (hψ : Φ.coeff = ψ) {x : Fin n → R}
    (hx : ∀ l l', Φ.der l (x l') = if l' = l then 1 else 0) {v : Fin d → D}
    {θ : Fin d → Derivation ℤ R R} (hv : ∀ a f, v a * ψ f = ψ f * v a + ψ (θ a f))
    (hord : ∀ a, v a ∈ Φ.orderLT 2) (hbr : ∀ a b, v a * v b - v b * v a ∈ (combination ψ v).range)
    (S : Fin d ↪ Fin n) (hdet : IsUnit (Matrix.of fun a i => θ a (x (S i))).det) :
    ∃ (w : Fin d → D) (δ : Fin d → Derivation ℤ R R), (∀ i, w i ∈ (combination ψ v).range) ∧
      (∀ i a, w i * ψ a = ψ a * w i + ψ (δ i a)) ∧ (∀ i j, Commute (w i) (w j)) ∧
      (∀ i j, δ j (x (S i)) = if i = j then 1 else 0) ∧
      ∀ {r : ℕ} (f : Fin r ↪ Fin d),
        (∀ s : Finset D, ∃ (q : ℕ) (T : Fin q → D), (∀ P ∈ s, P ∈ (combination ψ T).range) ∧
            (∀ j a, w (f j) * T a - T a * w (f j) ∈ (combination ψ T).range) ∧
            ∀ a x, T a * ψ x ∈ (combination ψ T).range) ∧
        ∀ [Module R D], (∀ (a : R) (P : D), a • P = P * ψ a) →
          ∃ (B : Type) (b : Module.Basis (B × (Fin r →₀ ℕ)) R D),
            ∀ β α j, b (β, α + Finsupp.single j 1) = b (β, α) * w (f j) := by
  classical
  subst hψ
  obtain ⟨w, δ, hspan, hw, hwc, hdual, hlead⟩ := exists_dualFields Φ hx hv hord hbr S hdet
  refine ⟨w, δ, hspan, hw, hwc, hdual, fun {r} f => ?_⟩
  let ι : Fin r ↪ Fin n := f.trans S
  let ℓ : Fin r → MvPolynomial (Fin n) R := fun i => MvPolynomial.X (ι i) +
    ∑ l, MvPolynomial.C ((hlead (f i)).choose l) * MvPolynomial.X l
  have hℓ : ∀ i, ∃ b : Fin n → R, (∀ i', b (ι i') = 0) ∧
      ℓ i = MvPolynomial.X (ι i) + ∑ l, MvPolynomial.C (b l) * MvPolynomial.X l :=
    fun i => ⟨_, fun i' => (hlead (f i)).choose_spec.1 (f i'), rfl⟩
  have hlead' : ∀ i, w (f i) - Φ.nf (ℓ i) ∈ Φ.orderLT 1 := fun i => (hlead (f i)).choose_spec.2
  have hwc' : ∀ i j, Commute (w (f i)) (w (f j)) := fun i j => hwc _ _
  have hw2 : ∀ i, w (f i) ∈ Φ.orderLT 2 := fun i => by
    obtain ⟨a, ha⟩ := hspan (f i)
    rw [← ha, combination_apply]
    exact sum_mem fun l _ => Φ.coeff_mul_mem_orderLT (hord l) _
  exact ⟨exists_stable_orderLT Φ hw2,
    fun {_} hright => exists_adaptedBasis Φ ι hwc' hℓ hlead' hright⟩

omit [Smooth X.hom] [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
  [IsNoetherianRing Γ(X.left, U)] in
include hU hv hord hbr hdet in
/-- The commuting fields dual to the chosen coordinates, with stable lattices of operators and
bases of operators adapted to every subfamily. -/
theorem exists_adaptedFields :
    ∃ (w : Fin d → (differentialOperatorSheaf X).obj.obj (op U))
      (δ : Fin d → Derivation ℤ Γ(X.left, U) Γ(X.left, U)),
      (∀ i, w i ∈ (combination (functionOperators X U) v).range) ∧
      (∀ i a, w i * functionOperators X U a =
        functionOperators X U a * w i + functionOperators X U (δ i a)) ∧
      (∀ i j, Commute (w i) (w j)) ∧
      (∀ i j, δ j (c.coord (S i)) = if i = j then 1 else 0) ∧
      ∀ {r : ℕ} (f : Fin r ↪ Fin d),
        (∀ s : Finset ((differentialOperatorSheaf X).obj.obj (op U)),
          ∃ (q : ℕ) (T : Fin q → (differentialOperatorSheaf X).obj.obj (op U)),
            (∀ P ∈ s, P ∈ (combination (functionOperators X U) T).range) ∧
            (∀ j a, w (f j) * T a - T a * w (f j) ∈
              (combination (functionOperators X U) T).range) ∧
            ∀ a x, T a * functionOperators X U x ∈
              (combination (functionOperators X U) T).range) ∧
        ∀ [Module Γ(X.left, U) ((differentialOperatorSheaf X).obj.obj (op U))],
          (∀ (a : Γ(X.left, U)) (P : (differentialOperatorSheaf X).obj.obj (op U)),
            a • P = P * functionOperators X U a) →
          ∃ (B : Type) (b : Module.Basis (B × (Fin r →₀ ℕ)) Γ(X.left, U)
              ((differentialOperatorSheaf X).obj.obj (op U))),
            ∀ β α j, b (β, α + Finsupp.single j 1) = b (β, α) * w (f j) :=
  exists_adaptedFields_of_frame (coordinateFrame X hU c) (coordinateFrame_coeff X hU c)
    (fun l l' => (c.deriv_coord l l').trans (by split_ifs <;> simp_all)) hv
    (fun a => mem_orderLT_frameOfEq _ (hord a)) hbr S hdet

section

variable {R D : Type u} [CommRing R] [Ring D] [IsNoetherianRing R] [IsNoetherianRing D]
  [HasExt.{u} (ModuleCat.{u} D)] {ψ : R →+* D} {d : ℕ} {v w : Fin d → D}
  {δ : Fin d → Derivation ℤ R R} {z : Fin d → R}

/-- A module with lattices stable under commuting fields dual to functions has no extensions by a
module torsion along `r` of the functions below degree `r`. -/
theorem subsingleton_ext_of_dualFields (k : Type u) [Field k] [CharZero k] [Algebra k D] {r : ℕ}
    {f : Fin r ↪ Fin d}
    (hspan : ∀ i, w i ∈ (combination ψ v).range)
    (hw : ∀ i a, w i * ψ a = ψ a * w i + ψ (δ i a)) (hwc : ∀ i j, Commute (w i) (w j))
    (hdual : ∀ i j, δ j (z i) = if i = j then 1 else 0)
    (hfields : (∀ s : Finset D, ∃ (q : ℕ) (T : Fin q → D), (∀ P ∈ s, P ∈ (combination ψ T).range) ∧
        (∀ j a, w (f j) * T a - T a * w (f j) ∈ (combination ψ T).range) ∧
        ∀ a x, T a * ψ x ∈ (combination ψ T).range) ∧
      ∀ [Module R D], (∀ (a : R) (P : D), a • P = P * ψ a) →
        ∃ (B : Type) (b : Module.Basis (B × (Fin r →₀ ℕ)) R D),
          ∀ β α j, b (β, α + Finsupp.single j 1) = b (β, α) * w (f j))
    {M L : ModuleCat.{u} D} (hM : IsLatticeModule ψ v M)
    (hL : ∀ j (ℓ : L), ∃ a : ℕ, ψ (z (f j) ^ a) • ℓ = 0) {i : ℕ} (hi : i < r) :
    Subsingleton (Ext.{u} M L i) := by
  let := Module.compHom D (ψ.toOpposite fun a b => (Commute.all a b).map ψ)
  have : SMulCommClass R D D := ⟨fun a P Q => mul_assoc P Q (ψ a)⟩
  have hright : ∀ (a : R) (P : D), a • P = P * ψ a := fun _ _ => rfl
  obtain ⟨B, b, hb⟩ := hfields.2 hright
  exact subsingleton_ext_of_isLatticeModule k hright (w := fun j => w (f j))
    (fun j a => hw (f j) a) (fun _ _ => hwc _ _) hfields.1 b hb
    (fun i j => (hdual (f i) (f j)).trans (if_congr f.injective.eq_iff rfl rfl)) hL i
    (hM.of_mem_range fun j => hspan (f j)) hi

end

include hU hv hord hbr hdet in
/-- A D-module with lattices stable under `d` independent vector fields closed under brackets has
no extensions by `O` with supports in a coordinate subspace of codimension `m` below degree
`2 m + d - n`. -/
theorem subsingleton_ext_of_vectorFields
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsChartModule U M)
    (hlat : IsLatticeModule (functionOperators X U) v ((sectionsAt U).obj M))
    {m : ℕ} (e : Fin m ↪ Fin n) {Y : Set X.left} (hY : IsLocallyClosed Y)
    (hYeq : Y = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j))))
    {q : ℕ} (hq : q + n < 2 * m + d) :
    Subsingleton (Ext.{u} ((extendByZero hY).obj M) (structureModule X) q) := by
  have := isNoetherianRing_sheafSections hU c
  obtain ⟨hlt, hE⟩ := ext_structureModule hU c e hY hYeq hM
  by_cases hqm : q < m
  · exact hlt q hqm
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hqm)
  obtain ⟨e'⟩ := hE i
  obtain ⟨-, ε, hε, -⟩ := hasSocle_structureModule X hU c e hY hYeq
  obtain ⟨w, δ, hspan, hw, hwc, hdual, hfields⟩ := exists_adaptedFields hU c hv hord hbr S hdet
  obtain ⟨r, f, g, hr, hfg⟩ := exists_embedding_range e S
  have := subsingleton_ext_of_dualFields k hspan hw hwc hdual (hfields f) hlat
    (fun j ℓ => hε _ ⟨g j, congrArg c.coord (hfg j)⟩ ℓ) (show i < r by omega)
  exact e'.toEquiv.subsingleton

end SatakePackage.Semipurity
