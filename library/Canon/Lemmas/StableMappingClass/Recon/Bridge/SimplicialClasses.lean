/-
The classes of a space as classes of a group, along a simplicial model of the group.
-/
import Canon.AlgebraicGeometry.Moduli.IntersectionData
import Canon.Lemmas.AlgebraicTopology.CohomologyRing
import Canon.Lemmas.StableMappingClass.Classifying.Nerve
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.VertexIntegrals
import Canon.Lemmas.StableMappingClass.Recon.Bridge.ComplexClasses

/-!
# Singular classes as group classes

A cohomology class of a space is one of its singular simplicial set.  If a simplicial set maps to
the classifying space of a group by an isomorphism in cohomology and to the singular simplices of
a space, the classes of the space become classes of the group.  The passage respects powers of
classes of degree two, as the cup product of cochains on both sides is the value on the front
face times the value on the back face.

## Main definitions and results

* `StableMappingClass.Recon.simplicialClass`: the class on the singular simplicial set.
* `StableMappingClass.Recon.groupClass`: the class of the group, natural by
  `StableMappingClass.Recon.map_groupClass`.
* `StableMappingClass.Recon.groupClass_pow`: it respects powers.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology DirectSum
open StableMappingClass.Classifying
open groupCohomology.TrivialCup (mulAt)

noncomputable section

namespace StableMappingClass.Recon

section Cup

variable {k : Type} [CommRing k] {S T : SSet.{0}}

/-- The product of cochains is natural. -/
theorem cochainMap_cochainCupAux (f : S ⟶ T) (p q N : ℕ) (φ : T _⦋p⦌ → k) (ψ : T _⦋q⦌ → k) :
    cochainMap k f N (cochainCupAux (LinearMap.mul k k) p q N φ ψ) =
      cochainCupAux (LinearMap.mul k k) p q N (cochainMap k f p φ) (cochainMap k f q ψ) := by
  funext s
  simp only [cochainMap, LinearMap.funLeft_apply, cochainCupAux_apply, NatTrans.naturality_apply]

/-- The coboundary of a product with a cocycle on the right. -/
theorem dCochain_cup_cocycle_right {p q N : ℕ} (hN : p + q = N) (χ : S _⦋p⦌ → k)
    {ψ : S _⦋q⦌ → k} (hψ : dCochain k S q ψ = 0) :
    dCochain k S N (cochainCupAux (LinearMap.mul k k) p q N χ ψ) =
      cochainCupAux (LinearMap.mul k k) (p + 1) q (N + 1) (dCochain k S p χ) ψ := by
  subst hN
  funext s
  refine (cochainCupAux_leibniz (LinearMap.mul k k) p q χ ψ s).trans ?_
  have h : (fun t => ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) • ψ (S.δ j t)) = 0 := hψ
  rw [h, map_zero, Pi.zero_apply, smul_zero, add_zero]
  rfl

/-- The coboundary of a product with a cocycle of even degree on the left. -/
theorem dCochain_cup_cocycle_left {p q N : ℕ} (hN : p + q = N) (hp : Even p)
    {φ : S _⦋p⦌ → k} (hφ : dCochain k S p φ = 0) (χ : S _⦋q⦌ → k) :
    dCochain k S N (cochainCupAux (LinearMap.mul k k) p q N φ χ) =
      cochainCupAux (LinearMap.mul k k) p (q + 1) (N + 1) φ (dCochain k S q χ) := by
  subst hN
  funext s
  refine (cochainCupAux_leibniz (LinearMap.mul k k) p q φ χ s).trans ?_
  have h : (fun t => ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • φ (S.δ i t)) = 0 := hφ
  rw [h, map_zero, LinearMap.zero_apply, Pi.zero_apply, zero_add, hp.neg_one_pow, one_smul]
  rfl

variable {G : Type} [Group G]

/-- On the classifying space the product of inhomogeneous cochains is the product of cochains. -/
theorem barCochain_mulAt {p q N : ℕ} (h : p + q = N) (a : (Fin p → G) → k)
    (b : (Fin q → G) → k) :
    barCochain k N (mulAt h a b) =
      cochainCupAux (LinearMap.mul k k) p q N (barCochain k p a) (barCochain k q b) := by
  funext s
  refine congrArg₂ (· * ·) (congrArg a (funext fun i => ?_)) (congrArg b (funext fun i => ?_))
  · have hi := i.isLt
    exact label_congr s (by show _ = min (i : ℕ) N; simp; omega)
      (by show _ = min ((i : ℕ) + 1) N; simp; omega)
  · have hi := i.isLt
    exact label_congr s (by show _ = N - (q - (i : ℕ)); simp; omega)
      (by show _ = N - (q - ((i : ℕ) + 1)); simp; omega)

/-- The comparison with group cohomology is natural in the group. -/
theorem cohomologyMap_barClass {H : Type} [Group H] (φ : H →* G) (n : ℕ)
    (a : groupCohomology (Rep.trivial k G k) n) :
    cohomologyMap k (barMap φ) n (barClass G k n a) =
      barClass H k n (groupCohomology.map (A := Rep.trivial k G k) (B := Rep.trivial k H k) φ
        (𝟙 _) n a) := by
  induction a using groupCohomology_induction_on with
  | h z =>
    obtain ⟨w, hw, hwx⟩ := map_π φ z
    refine Eq.trans ?_ (congrArg (barClass H k n) hw).symm
    rw [barClass_π, barClass_π]
    exact congrArg classOf (Subtype.ext (funext fun s => (hwx (edges s)).symm))

end Cup

section Simplicial

variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']

/-- A singular cocycle as a cocycle of the singular simplicial set. -/
def simplicialCocycle (n : ℕ) :
    singularCocyclesB ℂ Y ℂ n →ₗ[ℂ] cocycles ℂ (TopCat.toSSet.obj (TopCat.of Y)) n :=
  (singularCocyclesB ℂ Y ℂ n).subtype.codRestrict _ fun φ => φ.2

/-- A singular class of one degree as a class of the singular simplicial set. -/
def simplicialClassOfDegree (n : ℕ) :
    singularCohomologyB ℂ Y ℂ n →ₗ[ℂ] cohomology ℂ (TopCat.toSSet.obj (TopCat.of Y)) n :=
  Submodule.mapQ _ _ (simplicialCocycle n) fun φ hφ => by
    cases n with
    | zero => exact hφ
    | succ m => exact hφ

/-- **The class on the singular simplicial set** of the part of degree `n` of a class. -/
def simplicialClass (n : ℕ) :
    ComplexCohomology Y →ₗ[ℂ] cohomology ℂ (TopCat.toSSet.obj (TopCat.of Y)) n :=
  simplicialClassOfDegree n ∘ₗ DirectSum.component ℂ ℕ (fun i => singularCohomologyB ℂ Y ℂ i) n

/-- The class of a cocycle. -/
theorem simplicialClass_of_mk {n : ℕ} (φ : singularCocyclesB ℂ Y ℂ n) :
    simplicialClass n (ComplexCohomology.of n (Submodule.Quotient.mk φ)) =
      classOf (simplicialCocycle n φ) :=
  congrArg (simplicialClassOfDegree n) (DirectSum.component.lof_self ℂ n _)

/-- The class is natural in the space. -/
theorem cohomologyMap_simplicialClass (F : C(Y, Y')) (n : ℕ) (ω : ComplexCohomology Y') :
    cohomologyMap ℂ (TopCat.toSSet.map (TopCat.ofHom F)) n (simplicialClass n ω) =
      simplicialClass n (ComplexCohomology.pullback F ω) := by
  induction ω using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of m a =>
    refine Eq.trans ?_ (congrArg (simplicialClass n) (singularCohomologyRingMap_of ℂ F m a)).symm
    by_cases hm : m = n
    · subst hm
      obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
      exact (congrArg _ (simplicialClass_of_mk φ)).trans
        (simplicialClass_of_mk (singularCocycleMap ℂ ℂ m F φ)).symm
    · simp only [simplicialClass, LinearMap.comp_apply, ← DirectSum.lof_eq_of ℂ,
        DirectSum.component.of, dif_neg hm, map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]

end Simplicial

variable {G G' : Type} [Group G] [Group G'] {X X' : SSet.{0}} {f : X ⟶ barSSet G}
  {f' : X' ⟶ barSSet G'} {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']

/-- Along a map to the classifying space that is an isomorphism in cohomology, the cohomology of
the group is that of the simplicial set. -/
def modelEquiv (hf : ∀ n, Function.Bijective (cohomologyMap ℂ f n)) (n : ℕ) :
    groupCohomology (Rep.trivial ℂ G ℂ) n ≃ₗ[ℂ] cohomology ℂ X n :=
  LinearEquiv.ofBijective (cohomologyMap ℂ f n ∘ₗ barClass G ℂ n)
    ((hf n).comp (bijective_barClass n))

/-- **The class of the group** of a class of the space. -/
def groupClass (hf : ∀ n, Function.Bijective (cohomologyMap ℂ f n))
    (g : X ⟶ TopCat.toSSet.obj (TopCat.of Y)) (n : ℕ) :
    ComplexCohomology Y →ₗ[ℂ] groupCohomology (Rep.trivial ℂ G ℂ) n :=
  (modelEquiv hf n).symm.toLinearMap ∘ₗ cohomologyMap ℂ g n ∘ₗ simplicialClass n

/-- The class of the group is the one with the same class on the simplicial set. -/
theorem groupClass_eq_iff (hf : ∀ n, Function.Bijective (cohomologyMap ℂ f n))
    (g : X ⟶ TopCat.toSSet.obj (TopCat.of Y)) {n : ℕ} {ω : ComplexCohomology Y}
    {a : groupCohomology (Rep.trivial ℂ G ℂ) n} :
    groupClass hf g n ω = a ↔
      cohomologyMap ℂ g n (simplicialClass n ω) = cohomologyMap ℂ f n (barClass G ℂ n a) :=
  LinearEquiv.symm_apply_eq _

/-- The class on the simplicial set of the class of the group. -/
theorem cohomologyMap_groupClass (hf : ∀ n, Function.Bijective (cohomologyMap ℂ f n))
    (g : X ⟶ TopCat.toSSet.obj (TopCat.of Y)) (n : ℕ) (ω : ComplexCohomology Y) :
    cohomologyMap ℂ f n (barClass G ℂ n (groupClass hf g n ω)) =
      cohomologyMap ℂ g n (simplicialClass n ω) :=
  ((groupClass_eq_iff hf g).1 rfl).symm

/-- The class of the group of a pull-back. -/
theorem groupClass_pullback (hf : ∀ n, Function.Bijective (cohomologyMap ℂ f n))
    (g : X ⟶ TopCat.toSSet.obj (TopCat.of Y)) (F : C(Y, Y')) (n : ℕ) (ω : ComplexCohomology Y') :
    groupClass hf g n (ComplexCohomology.pullback F ω) =
      groupClass hf (g ≫ TopCat.toSSet.map (TopCat.ofHom F)) n ω := by
  rw [groupClass_eq_iff, cohomologyMap_groupClass, cohomologyMap_comp,
    cohomologyMap_simplicialClass]

/-- **Naturality in the group.** -/
theorem map_groupClass (hf : ∀ n, Function.Bijective (cohomologyMap ℂ f n))
    (hf' : ∀ n, Function.Bijective (cohomologyMap ℂ f' n)) (φ : G' →* G) (h : X' ⟶ X) {n : ℕ}
    (hh : ∀ a, cohomologyMap ℂ (h ≫ f) n a = cohomologyMap ℂ (f' ≫ barMap φ) n a)
    (g : X ⟶ TopCat.toSSet.obj (TopCat.of Y)) (ω : ComplexCohomology Y) :
    groupCohomology.map (A := Rep.trivial ℂ G ℂ) (B := Rep.trivial ℂ G' ℂ) φ (𝟙 _) n
        (groupClass hf g n ω) =
      groupClass hf' (h ≫ g) n ω := by
  refine ((groupClass_eq_iff hf' _).2 ?_).symm
  rw [← cohomologyMap_barClass, ← cohomologyMap_comp, ← hh, cohomologyMap_comp,
    cohomologyMap_comp, cohomologyMap_groupClass]

/-- **The classes of the group respect powers**: if a class of degree two is a multiple of the
complex class of a rational class, its powers are multiples of the powers. -/
theorem groupClass_pow (hf : ∀ n, Function.Bijective (cohomologyMap ℂ f n))
    (g : X ⟶ TopCat.toSSet.obj (TopCat.of Y)) {ω : ComplexCohomology Y}
    (hω : Moduli.IsPureDegree 2 ω) {x : groupCohomology (Rep.trivial ℚ G ℚ) 2} {r : ℂ}
    (hx : groupClass hf g 2 ω = r • complexClass x) (j : ℕ) :
    groupClass hf g (2 * j + 2) (ω ^ (j + 1)) = r ^ (j + 1) • complexClass (cupPow x j) := by
  obtain ⟨a, rfl⟩ := hω
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨z, rfl⟩ := exists_π_eq x
  rw [complexClass_π, groupClass_eq_iff, simplicialClass_of_mk, map_smul, map_smul, barClass_π]
    at hx
  set c := groupCohomology.iCocycles (Rep.trivial ℂ G ℂ) 2 (complexCocycle z) with hc
  obtain ⟨h, hh⟩ : ∃ h, dCochain ℂ X 1 h = cochainMap ℂ g 2 φ.1 -
      r • cochainMap ℂ f 2 (barCochain ℂ 2 c) :=
    mem_coboundaries_succ.1
      ((classOf_eq_iff (a := cocycleMap g 2 (simplicialCocycle 2 φ))
        (b := r • cocycleMap f 2 (barCocycle 2 (complexCocycle z)))).1 hx)
  have hA : dCochain ℂ X 2 (cochainMap ℂ g 2 φ.1) = 0 :=
    mem_cocycles.1 (cocycleMap g 2 (simplicialCocycle 2 φ)).2
  have key : ∀ i, ∃ (ψ : singularCocyclesB ℂ Y ℂ (2 * i + 2)) (H : X _⦋2 * i + 1⦌ → ℂ),
      (ComplexCohomology.of 2 (Submodule.Quotient.mk φ)) ^ (i + 1) =
          ComplexCohomology.of (2 * i + 2) (Submodule.Quotient.mk ψ) ∧
        dCochain ℂ X (2 * i + 1) H = cochainMap ℂ g (2 * i + 2) ψ.1 -
          r ^ (i + 1) • cochainMap ℂ f (2 * i + 2) (barCochain ℂ (2 * i + 2) (powCochain c i)) := by
    intro i
    induction i with
    | zero => exact ⟨φ, h, pow_one _, by rw [pow_one]; exact hh⟩
    | succ i ih =>
      obtain ⟨ψ, H, hψ, hH⟩ := ih
      obtain ⟨w, -, hw⟩ := exists_powCocycle (complexCocycle z) i
      have hB : dCochain ℂ X (2 * i + 2)
          (cochainMap ℂ f (2 * i + 2) (barCochain ℂ (2 * i + 2) (powCochain c i))) = 0 := by
        rw [hc, ← hw]
        exact mem_cocycles.1 (cocycleMap f _ (barCocycle _ w)).2
      refine ⟨⟨cochainCup (LinearMap.mul ℂ ℂ) (2 * i + 2) 2 ψ.1 φ.1,
          cochainCup_mem_singularCocycles _ ψ.2 φ.2⟩,
        cochainCupAux (LinearMap.mul ℂ ℂ) (2 * i + 1) 2 (2 * i + 3) H (cochainMap ℂ g 2 φ.1) +
          r ^ (i + 1) • cochainCupAux (LinearMap.mul ℂ ℂ) (2 * i + 2) 1 (2 * i + 3)
            (cochainMap ℂ f (2 * i + 2) (barCochain ℂ (2 * i + 2) (powCochain c i))) h, ?_, ?_⟩
      · rw [pow_succ, hψ]
        exact (DirectSum.of_mul_of _ _).trans (congrArg _ (cupProductB_mk_mk _ ψ φ))
      · have e₁ := dCochain_cup_cocycle_right (N := 2 * i + 3) (by omega) H hA
        have e₂ := dCochain_cup_cocycle_left (N := 2 * i + 3) (by omega) ⟨i + 1, by omega⟩ hB h
        rw [hH] at e₁
        rw [hh] at e₂
        refine ((map_add _ _ _).trans (congrArg₂ (· + ·) e₁
          ((map_smul _ _ _).trans (congrArg (r ^ (i + 1) • ·) e₂)))).trans ?_
        show _ = cochainMap ℂ g _ (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * i + 2) 2 _ ψ.1 φ.1) -
          r ^ (i + 2) • cochainMap ℂ f _ (barCochain ℂ _ (mulAt rfl (powCochain c i) c))
        rw [barCochain_mulAt, cochainMap_cochainCupAux, cochainMap_cochainCupAux, pow_succ]
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub,
          smul_smul]
        abel
  obtain ⟨ψ, H, hψ, hH⟩ := key j
  obtain ⟨w, hw, hwi⟩ := exists_powCocycle (complexCocycle z) j
  rw [groupClass_eq_iff, hψ, simplicialClass_of_mk, ← cupPow_complexClass, complexClass_π, ← hw,
    map_smul, map_smul, barClass_π]
  refine (classOf_eq_iff (a := cocycleMap g _ (simplicialCocycle _ ψ))
    (b := r ^ (j + 1) • cocycleMap f _ (barCocycle _ w))).2 (mem_coboundaries_succ.2 ⟨H, ?_⟩)
  rw [hH, ← hwi]
  rfl

end StableMappingClass.Recon
