/-
Classes of the first cohomology given by their values on loops: the classes of the torus with
two periods, and the class of order two of real projective three-space.
-/
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Manifold3.ProjectiveSpace
import Canon.Topology.ThreeManifold.NonSemisimple.Invariant

/-!
# Examples of classes given by their values on loops

A class of the first cohomology of a space with coefficients in a commutative group `A` is
carried by `FirstCohomologyClass` as its values on loops.

* Two maps `ℓ`, `ℓ'` to the circle and two elements `a`, `b` of `A` give the class whose value
  on a loop is `m • a + n • b`, for the winding numbers `m` and `n` of the loop along `ℓ` and
  `ℓ'`.  On the torus `S¹ × S¹`, with the two projections, this is the class with the periods
  `a` and `b`; a loop of the torus is null-homologous exactly when its two winding numbers
  vanish.
* On real projective three-space, whose fundamental group has two elements, the class of order
  two takes the value `1` of `ℂ / 2ℤ` on the loops that are not null-homotopic; such a loop is
  not null-homologous.

Three auxiliary facts come first: in a group with two elements the product of two non-trivial
elements is trivial; a homomorphism from a cyclic group onto the infinite cyclic group is
injective; the class of `1` in `ℂ / 2ℤ` is not zero.
-/

noncomputable section

/-- In a group with two elements the product of two non-trivial elements is trivial. -/
theorem Group.mul_eq_one_of_natCard_eq_two {G : Type*} [Group G] (h : Nat.card G = 2) {a b : G}
    (ha : a ≠ 1) (hb : b ≠ 1) : a * b = 1 := by
  obtain ⟨y, -, huniq⟩ := (Nat.card_eq_two_iff' (1 : G)).1 h
  by_contra hab
  have h1 : a * b = a := (huniq _ hab).trans (huniq a ha).symm
  exact hb (mul_eq_left.1 h1)

/-- A homomorphism from a cyclic group onto the infinite cyclic group is injective. -/
theorem MonoidHom.injective_of_surjective_of_isCyclic {C : Type*} [CommGroup C] [IsCyclic C]
    (F : C →* Multiplicative ℤ) (hF : Function.Surjective F) : Function.Injective F := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  refine (injective_iff_map_eq_one F).2 fun u hu => ?_
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg u)
  rw [map_zpow] at hu
  have h1 : n * Multiplicative.toAdd (F g) = 0 := by
    have := congrArg Multiplicative.toAdd hu
    rwa [toAdd_zpow, toAdd_one, smul_eq_mul] at this
  rcases mul_eq_zero.1 h1 with h0 | h0
  · rw [h0, zpow_zero]
  · exfalso
    obtain ⟨v, hv⟩ := hF (Multiplicative.ofAdd 1)
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg v)
    rw [map_zpow] at hv
    have h2 := congrArg Multiplicative.toAdd hv
    rw [toAdd_zpow, h0, smul_zero, toAdd_ofAdd] at h2
    exact zero_ne_one h2

/-- The class of `1` in `ℂ / 2ℤ` is not zero. -/
theorem Complex.mk_one_ne_zero_mod_two :
    ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠ 0 := by
  rw [Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  rintro ⟨k, hk⟩
  have h := congrArg Complex.re hk
  simp at h
  have h3 : ((k * 2 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    exact h
  have h4 : k * 2 = 1 := Int.cast_injective h3
  omega

namespace FirstCohomologyClass

variable {X : Type*} [TopologicalSpace X] {A : Type*} [AddCommGroup A]

/-- The winding number of a loop `γ` of `X` along a map `ℓ` to the circle: the class of the
loop `ℓ ∘ γ` in the fundamental group of the circle, an integer. -/
def windingNumber (ℓ : C(X, Circle)) {x : X} (γ : Path x x) : ℤ :=
  Multiplicative.toAdd (Circle.fundamentalGroupEquiv (ℓ x)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map ℓ.continuous))))

/-- Homotopic loops have the same winding number. -/
theorem windingNumber_eq_of_homotopic (ℓ : C(X, Circle)) {x : X} {γ γ' : Path x x}
    (h : γ.Homotopic γ') : windingNumber ℓ γ = windingNumber ℓ γ' := by
  unfold windingNumber
  rw [Path.Homotopic.Quotient.eq.2 (h.map ℓ)]

/-- The winding number of a concatenation of loops is the sum of the winding numbers. -/
theorem windingNumber_trans (ℓ : C(X, Circle)) {x : X} (γ γ' : Path x x) :
    windingNumber ℓ (γ.trans γ') = windingNumber ℓ γ + windingNumber ℓ γ' := by
  unfold windingNumber
  have e : FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((γ.trans γ').map ℓ.continuous)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ'.map ℓ.continuous)) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map ℓ.continuous)) := by
    rw [Path.map_trans]
    rfl
  rw [e, map_mul, toAdd_mul, add_comm]

/-- The winding number of a loop does not change when the loop is carried along a path. -/
theorem windingNumber_conj (ℓ : C(X, Circle)) {x y : X} (p : Path x y) (γ : Path x x) :
    windingNumber ℓ ((p.symm.trans γ).trans p) = windingNumber ℓ γ := by
  unfold windingNumber
  have e : FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (((p.symm.trans γ).trans p).map ℓ.continuous)) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map ℓ.continuous)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map ℓ.continuous))) := by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_mk, Path.map_trans, Path.map_trans,
      Path.map_symm]
    exact congrArg FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.trans_assoc _ _ _))
  rw [e, Circle.fundamentalGroupEquiv_mulEquivOfPath]

/-- The class given by two maps `ℓ`, `ℓ'` to the circle and two coefficients `a`, `b`: its value
on a loop is `m • a + n • b`, for the winding numbers `m` and `n` of the loop along `ℓ` and
`ℓ'`. -/
def windingClass (ℓ ℓ' : C(X, Circle)) (a b : A) : FirstCohomologyClass X A where
  toFun γ := windingNumber ℓ γ • a + windingNumber ℓ' γ • b
  homotopic h := by
    rw [windingNumber_eq_of_homotopic ℓ h, windingNumber_eq_of_homotopic ℓ' h]
  trans γ γ' := by
    rw [windingNumber_trans, windingNumber_trans, add_zsmul, add_zsmul]
    abel
  conj p γ := by rw [windingNumber_conj, windingNumber_conj]

section Torus

/-- The class of the torus `S¹ × S¹` with the periods `a` and `b`: its value on a loop is
`m • a + n • b`, for the winding numbers `m` and `n` of the two coordinates of the loop. -/
def torusClass (a b : A) : FirstCohomologyClass (Circle × Circle) A :=
  windingClass ContinuousMap.fst ContinuousMap.snd a b

/-- The value of the class of the torus with the periods `a` and `b` on a loop, through the
isomorphism of the fundamental group of the torus with `ℤ × ℤ`. -/
theorem torusClass_toFun (a b : A) {z w : Circle} (γ : Path (z, w) (z, w)) :
    (torusClass a b).toFun γ =
      Multiplicative.toAdd (FundamentalGroup.torusEquiv z w
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).1 • a +
      Multiplicative.toAdd (FundamentalGroup.torusEquiv z w
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).2 • b :=
  rfl

/-- The value of the class of the torus with the periods `a` and `b` on the loop that winds `m`
times around the first circle and `n` times around the second is `m • a + n • b`. -/
theorem torusClass_toFun_torusLoop (a b : A) (s t : ℝ) (m n : ℤ) :
    (torusClass a b).toFun (FundamentalGroup.torusLoop s t m n) = m • a + n • b := by
  rw [torusClass_toFun, FundamentalGroup.torusEquiv_torusLoop]
  rfl

/-- A loop of the torus is null-homologous exactly when its class in the fundamental group,
which is `ℤ × ℤ`, is trivial. -/
theorem abelianization_of_eq_one_iff_torus {z w : Circle} (γ : Path (z, w) (z, w)) :
    Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 ↔
      FundamentalGroup.torusEquiv z w
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
  constructor
  · intro h
    have h' := congrArg (Abelianization.lift (FundamentalGroup.torusEquiv z w).toMonoidHom) h
    rwa [Abelianization.lift_apply_of, map_one] at h'
  · intro h
    rw [(FundamentalGroup.torusEquiv z w).injective (h.trans (map_one _).symm), map_one]

end Torus

section Projective

open Manifold3

open scoped Classical in
/-- The **class of order two of real projective three-space**, with coefficients in `ℂ / 2ℤ`:
its value is `0` on the null-homotopic loops and `1` on the others.  The fundamental group of
real projective three-space has two elements, so this is additive. -/
def projectiveClass : FirstCohomologyClass (SphereQuotient Quaternion.signSubgroup)
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) where
  toFun γ := if FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = 1 then 0
    else ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  homotopic h := by rw [Path.Homotopic.Quotient.eq.2 h]
  trans {P} γ γ' := by
    have e : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans γ')) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ') *
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := rfl
    rw [e]
    by_cases h1 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = 1 <;>
      by_cases h2 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ') = 1
    · rw [h1, h2, mul_one, if_pos rfl, add_zero]
    · rw [h1, mul_one, if_pos rfl, zero_add]
    · rw [h2, one_mul, if_pos rfl, add_zero]
    · rw [if_neg h1, if_neg h2,
        if_pos (Group.mul_eq_one_of_natCard_eq_two
          (SphereQuotient.card_fundamentalGroup_signSubgroup P) h2 h1),
        ← QuotientAddGroup.mk_add, eq_comm, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_zmultiples_iff]
      exact ⟨1, by norm_num⟩
  conj p γ := by
    have e : FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((p.symm.trans γ).trans p)) =
        FundamentalGroup.fundamentalGroupMulEquivOfPath p
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_mk]
      exact congrArg FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.trans_assoc _ _ _))
    rw [e, EmbeddingLike.map_eq_one_iff]

open scoped Classical in
/-- The class of order two of real projective three-space vanishes exactly on the
null-homotopic loops. -/
theorem projectiveClass_toFun_eq_zero_iff {P : SphereQuotient Quaternion.signSubgroup}
    (γ : Path P P) :
    projectiveClass.toFun γ = 0 ↔
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = 1 := by
  change (if FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = 1 then 0
    else ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) = 0 ↔ _
  constructor
  · intro h
    by_contra hne
    rw [if_neg hne] at h
    exact Complex.mk_one_ne_zero_mod_two h
  · intro h
    rw [if_pos h]

/-- Real projective three-space has, at every base point, a loop which is not null-homologous
and on which the class of order two takes the value `1`. -/
theorem exists_projectiveClass_toFun_eq_one (P : SphereQuotient Quaternion.signSubgroup) :
    ∃ γ : Path P P, projectiveClass.toFun γ = ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∧
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ≠ 1 := by
  obtain ⟨g, hg, huniq⟩ := (Nat.card_eq_two_iff'
    (1 : FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P)).1
    (SphereQuotient.card_fundamentalGroup_signSubgroup P)
  induction g using Path.Homotopic.Quotient.ind with | mk γ =>
  refine ⟨γ, if_neg hg, fun hab => ?_⟩
  refine SphereQuotient.not_subsingleton_abelianization_signSubgroup P ⟨fun u v => ?_⟩
  have key : ∀ u : Abelianization (FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P),
      u = 1 := by
    intro u
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective u
    by_cases h1 : h = 1
    · rw [h1]
      rfl
    · rw [huniq h h1]
      exact hab
  rw [key u, key v]

end Projective

end FirstCohomologyClass
