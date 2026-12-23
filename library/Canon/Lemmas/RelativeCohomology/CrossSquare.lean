/-
Steenrod squares of the relative classes of degree four of a product.
-/
import Canon.Lemmas.AlgebraicTopology.CupI.Cartan
import Canon.Lemmas.AlgebraicTopology.IntegralSquare
import Canon.Lemmas.AlgebraicTopology.RelativeCup
import Canon.Lemmas.AlgebraicTopology.SteenrodSquare
import Canon.Lemmas.RelativeCohomology.CrossEvaluation
import Canon.Lemmas.RelativeCohomology.CupCover
import Canon.Lemmas.RelativeCohomology.ProductKunneth
import Canon.Lemmas.RelativeCohomology.TriadCup

/-!
# Steenrod squares on a product

Let `c` be a cycle of `X` of degree `2` and `z` a relative cycle of `(Y, B)` of degree `4`.  The
Steenrod square `Sq² u` of a relative class `u` of `(X × Y, X × B)` of degree `4` has a value on the
product of `c` and `z`.  By the theorem of Künneth `u` is a sum of products of classes of `X` and of
`(Y, B)`, and by the formula of Cartan only the summands of degree `(2, 2)` count.

## Main result

* `AlgebraicTopology.CrossSquare.exists_crossEvaluation`: the values of `φ ∪ u`, `u ∪ y` and `Sq² u`
  on the product of `c` and `z`, for a class `u` with the value one on every slice `{x} × z`.
-/

open Set StableMappingClass.Moduli

noncomputable section

namespace AlgebraicTopology.CrossSquare

/-- The cup product of cochains modulo two. -/
abbrev cup {X : Type} [TopologicalSpace X] (p q : ℕ) :
    singularCochain X (ZMod 2) p →ₗ[ZMod 2] singularCochain X (ZMod 2) q →ₗ[ZMod 2]
      singularCochain X (ZMod 2) (p + q) :=
  cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) p q

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable (X Y) in
/-- The pull-back of cochains modulo two along the first projection. -/
abbrev pullFst (k : ℕ) :
    singularCochain X (ZMod 2) k →ₗ[ZMod 2] singularCochain (X × Y) (ZMod 2) k :=
  singularCochainMap (ZMod 2) (ZMod 2) k ⟨Prod.fst, continuous_fst⟩

variable (X Y) in
/-- The pull-back of cochains modulo two along the second projection. -/
abbrev pullSnd (k : ℕ) :
    singularCochain Y (ZMod 2) k →ₗ[ZMod 2] singularCochain (X × Y) (ZMod 2) k :=
  singularCochainMap (ZMod 2) (ZMod 2) k ⟨Prod.snd, continuous_snd⟩

variable {B : Set Y} {c : singularChain X 2} {z : singularChain Y 4}

/-- The pull-back of a cocycle along the first projection is a cocycle. -/
theorem pullFst_mem {k : ℕ} {a : singularCochain X (ZMod 2) k}
    (ha : a ∈ singularCocyclesB (ZMod 2) X (ZMod 2) k) :
    pullFst X Y k a ∈ singularCocyclesB (ZMod 2) (X × Y) (ZMod 2) k :=
  (singularCocycleMap (ZMod 2) (ZMod 2) k ⟨Prod.fst, continuous_fst⟩ ⟨a, ha⟩).2

/-- The pull-back of a relative cocycle along the second projection is a relative cocycle. -/
theorem pullSnd_mem {k : ℕ} {b : singularCochain Y (ZMod 2) k}
    (hb : b ∈ relativeCocycles (ZMod 2) Y (ZMod 2) B k) :
    pullSnd X Y k b ∈ relativeCocycles (ZMod 2) (X × Y) (ZMod 2) (Prod.snd ⁻¹' B) k :=
  (relativeCocycleMap (ZMod 2) (ZMod 2) k ⟨Prod.snd, continuous_snd⟩ (mapsTo_preimage _ _)
    ⟨b, hb⟩).2

/-- The product of a cocycle of `X` and a relative cocycle of `(Y, B)` is a relative cocycle. -/
theorem cross_mem {p q n : ℕ} (h : p + q = n) {a : singularCochain X (ZMod 2) p}
    {b : singularCochain Y (ZMod 2) q} (ha : a ∈ singularCocyclesB (ZMod 2) X (ZMod 2) p)
    (hb : b ∈ relativeCocycles (ZMod 2) Y (ZMod 2) B q) :
    cochainCupAux (LinearMap.mul (ZMod 2) (ZMod 2)) p q n (pullFst X Y p a) (pullSnd X Y q b) ∈
      relativeCocycles (ZMod 2) (X × Y) (ZMod 2) (Prod.snd ⁻¹' B) n := by
  subst h
  exact ⟨cochainCup_mem_relativeCochains_right _ p _ (pullSnd_mem hb).1,
    cochainCup_mem_singularCocycles _ (pullFst_mem ha) (pullSnd_mem hb).2⟩

/-- The cup-`i` square of a cocycle is a cocycle. -/
theorem cochainCupI_self_mem (i : ℕ) {n : ℕ} (m : ℕ) {a : singularCochain X (ZMod 2) n}
    (ha : a ∈ singularCocyclesB (ZMod 2) X (ZMod 2) n) :
    cochainCupI i n n m a a ∈ singularCocyclesB (ZMod 2) X (ZMod 2) m :=
  (cochainCupI_self_mem_relativeCocycles (S := ∅) i m ⟨mem_relativeCochains_empty a, ha⟩).2

/-- A linear functional that vanishes on relative coboundaries takes an additive value on the
Steenrod squares of relative cocycles. -/
theorem apply_sq_eq_sum {S : Set X} {n m : ℕ} (h : n + 2 = m)
    (E : singularCochain X (ZMod 2) m →ₗ[ZMod 2] ZMod 2)
    (hE : ∀ v ∈ relativeCoboundaries (ZMod 2) X (ZMod 2) S m, E v = 0) {ι : Type*} (s : Finset ι)
    {v : ι → singularCochain X (ZMod 2) n} {u : singularCochain X (ZMod 2) n}
    (hv : ∀ i ∈ s, v i ∈ relativeCocycles (ZMod 2) X (ZMod 2) S n)
    (hu : u ∈ relativeCocycles (ZMod 2) X (ZMod 2) S n)
    (huv : u - ∑ i ∈ s, v i ∈ relativeCoboundaries (ZMod 2) X (ZMod 2) S n) :
    E (cochainCupI (n - 2) n n m u u) = ∑ i ∈ s, E (cochainCupI (n - 2) n n m (v i) (v i)) := by
  classical
  let E' : relativeCohomology (ZMod 2) X (ZMod 2) S m →ₗ[ZMod 2] ZMod 2 :=
    Submodule.liftQ _ (E ∘ₗ Submodule.subtype _) fun x hx => hE _ hx
  let q : relativeCocycles (ZMod 2) X (ZMod 2) S n →ₗ[ZMod 2] ZMod 2 :=
    E' ∘ₗ steenrodSq 2 S h ∘ₗ Submodule.mkQ _
  have hq : ∀ x : relativeCocycles (ZMod 2) X (ZMod 2) S n,
      q x = E (cochainCupI (n - 2) n n m x.1 x.1) := fun x => rfl
  let v' : ι → relativeCocycles (ZMod 2) X (ZMod 2) S n := fun i =>
    if hi : i ∈ s then ⟨v i, hv i hi⟩ else 0
  have hv' : ∀ i ∈ s, (v' i).1 = v i := fun i hi => by simp [v', hi]
  have h1 : q ⟨u, hu⟩ = q (∑ i ∈ s, v' i) := by
    refine congrArg (E' ∘ₗ steenrodSq 2 S h) ((Submodule.Quotient.eq _).2 ?_)
    change u - (∑ i ∈ s, v' i).1 ∈ relativeCoboundaries (ZMod 2) X (ZMod 2) S n
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_congr rfl hv']
    exact huv
  rw [map_sum] at h1
  exact h1.trans (Finset.sum_congr rfl fun i hi => by rw [hq, hv' i hi])

/-- The functional `E` on the cochains of `X × Y` of degree `6` is the **evaluation on the product**
of `c` and `z`: it vanishes on relative coboundaries, and on a product of cocycles it is the product
of the values, or zero if the degrees do not agree. -/
structure IsCrossEvaluation (B : Set Y) (c : singularChain X 2) (z : singularChain Y 4)
    (E : singularCochain (X × Y) (ZMod 2) 6 →ₗ[ZMod 2] ZMod 2) : Prop where
  coboundary : ∀ v ∈ relativeCoboundaries (ZMod 2) (X × Y) (ZMod 2) (Prod.snd ⁻¹' B) 6, E v = 0
  eq_mul : ∀ a ∈ singularCocyclesB (ZMod 2) X (ZMod 2) 2,
    ∀ b ∈ relativeCocycles (ZMod 2) Y (ZMod 2) B 4,
      E (cup 2 4 (pullFst X Y 2 a) (pullSnd X Y 4 b)) =
        Finsupp.linearCombination ℤ a c * Finsupp.linearCombination ℤ b z
  eq_zero : ∀ p q, p + q = 6 → p ≠ 2 → ∀ a ∈ singularCocyclesB (ZMod 2) X (ZMod 2) p,
    ∀ b ∈ relativeCocycles (ZMod 2) Y (ZMod 2) B q,
      E (cochainCupAux (LinearMap.mul (ZMod 2) (ZMod 2)) p q 6 (pullFst X Y p a)
        (pullSnd X Y q b)) = 0

/-- The value on the cross product of a cycle modulo two and a relative cycle is an evaluation on
their product. -/
theorem isCrossEvaluation_cochainEval
    (hc : ∀ θ : singularCochain X (ZMod 2) 1,
      Finsupp.linearCombination ℤ θ (singularChainBoundary X 2 c) = 0)
    (hz : singularChainBoundary Y 4 z ∈ singularChainsIn Y B 3) :
    IsCrossEvaluation B c z (cochainEval (ZMod 2) (ZMod 2) (crossChain 6 c z)) :=
  ⟨fun _ hv => linearCombination_crossChain_eq_zero (m := 2) (n := 4) hc hz rfl hv,
    fun _ ha _ hb => linearCombination_cochainCup_crossChain (m := 2) (n := 4) hc hz rfl ha hb,
    fun _ _ h hp _ ha _ hb =>
      linearCombination_cochainCup_crossChain_of_ne (m := 2) (n := 4) hc hz rfl h hp ha hb⟩

namespace IsCrossEvaluation

variable {E : singularCochain (X × Y) (ZMod 2) 6 →ₗ[ZMod 2] ZMod 2}
  (hE : IsCrossEvaluation B c z E)

include hE

/-- The value of the Steenrod square of a product of two cocycles of degree `2`. -/
theorem apply_sq_two_two {a : singularCochain X (ZMod 2) 2} {b : singularCochain Y (ZMod 2) 2}
    (ha : a ∈ singularCocyclesB (ZMod 2) X (ZMod 2) 2)
    (hb : b ∈ relativeCocycles (ZMod 2) Y (ZMod 2) B 2) :
    E (cochainCupI 2 4 4 6 (cup 2 2 (pullFst X Y 2 a) (pullSnd X Y 2 b))
      (cup 2 2 (pullFst X Y 2 a) (pullSnd X Y 2 b))) =
      Finsupp.linearCombination ℤ a c * Finsupp.linearCombination ℤ (cup 2 2 b b) z := by
  have h := hE.coboundary _ (cartan_two_two (pullFst_mem (Y := Y) ha) (pullSnd_mem (X := X) hb))
  rw [map_add, map_add, map_add, ← singularCochainMap_cochainCupI,
    ← singularCochainMap_cochainCupI, ← singularCochainMap_cochainCupI,
    ← singularCochainMap_cochainCupI,
    hE.eq_mul a ha _ (cochainCupI_self_mem_relativeCocycles 0 4 hb)] at h
  have h2 : E (cup 3 3 (pullFst X Y 3 (cochainCupI 1 2 2 3 a a))
      (pullSnd X Y 3 (cochainCupI 1 2 2 3 b b))) = 0 :=
    hE.eq_zero 3 3 rfl (by decide) _ (cochainCupI_self_mem 1 3 ha) _
      (cochainCupI_self_mem_relativeCocycles 1 3 hb)
  have h3 : E (cup 4 2 (pullFst X Y 4 (cochainCupI 0 2 2 4 a a)) (pullSnd X Y 2 b)) = 0 :=
    hE.eq_zero 4 2 rfl (by decide) _ (cochainCupI_self_mem 0 4 ha) b hb
  rw [h2, h3, add_zero, add_zero, cochainCupI_zero_eq_cochainCup 2 2 b b] at h
  exact CharTwo.add_eq_zero.1 h

/-- The Steenrod square of a product of cocycles of degrees `1` and `3` has the value zero. -/
theorem apply_sq_one_three (hz : singularChainBoundary Y 4 z ∈ singularChainsIn Y B 3)
    {a : singularCochain X (ZMod 2) 1} {b : singularCochain Y (ZMod 2) 3}
    (ha : a ∈ singularCocyclesB (ZMod 2) X (ZMod 2) 1)
    (hb : b ∈ relativeCocycles (ZMod 2) Y (ZMod 2) B 3) :
    E (cochainCupI 2 4 4 6 (cup 1 3 (pullFst X Y 1 a) (pullSnd X Y 3 b))
      (cup 1 3 (pullFst X Y 1 a) (pullSnd X Y 3 b))) = 0 := by
  have h := hE.coboundary _ (cartan_one_three (pullFst_mem (Y := Y) ha) (pullSnd_mem (X := X) hb))
  rw [map_add, map_add, ← singularCochainMap_cochainCupI,
    ← singularCochainMap_cochainCupI, ← singularCochainMap_cochainCupI,
    hE.eq_mul _ (cochainCupI_self_mem 0 2 ha) _ (cochainCupI_self_mem_relativeCocycles 2 4 hb),
    linearCombination_cochainCupI_self_eq_zero hb hz, mul_zero, add_zero] at h
  have h2 : E (cup 1 5 (pullFst X Y 1 a) (pullSnd X Y 5 (cochainCupI 1 3 3 5 b b))) = 0 :=
    hE.eq_zero 1 5 rfl (by decide) a ha _ (cochainCupI_self_mem_relativeCocycles 1 5 hb)
  rw [h2, add_zero] at h
  exact h

/-- The Steenrod square of a product of cocycles of degrees `3` and `1` has the value zero. -/
theorem apply_sq_three_one {a : singularCochain X (ZMod 2) 3} {b : singularCochain Y (ZMod 2) 1}
    (ha : a ∈ singularCocyclesB (ZMod 2) X (ZMod 2) 3)
    (hb : b ∈ relativeCocycles (ZMod 2) Y (ZMod 2) B 1) :
    E (cochainCupI 2 4 4 6 (cup 3 1 (pullFst X Y 3 a) (pullSnd X Y 1 b))
      (cup 3 1 (pullFst X Y 3 a) (pullSnd X Y 1 b))) = 0 := by
  have h := hE.coboundary _ (cartan_three_one (pullFst_mem (Y := Y) ha) (pullSnd_mem (X := X) hb))
  rw [map_add, map_add, ← singularCochainMap_cochainCupI,
    ← singularCochainMap_cochainCupI, ← singularCochainMap_cochainCupI] at h
  have h2 : E (cup 4 2 (pullFst X Y 4 (cochainCupI 2 3 3 4 a a))
      (pullSnd X Y 2 (cochainCupI 0 1 1 2 b b))) = 0 :=
    hE.eq_zero 4 2 rfl (by decide) _ (cochainCupI_self_mem 2 4 ha) _
      (cochainCupI_self_mem_relativeCocycles 0 2 hb)
  have h3 : E (cup 5 1 (pullFst X Y 5 (cochainCupI 1 3 3 5 a a)) (pullSnd X Y 1 b)) = 0 :=
    hE.eq_zero 5 1 rfl (by decide) _ (cochainCupI_self_mem 1 5 ha) b hb
  rw [h2, h3, add_zero, add_zero] at h
  exact h

/-- The Steenrod square of a product of cocycles of degrees `0` and `4` has the value zero. -/
theorem apply_sq_zero_four {a : singularCochain X (ZMod 2) 0} {b : singularCochain Y (ZMod 2) 4}
    (ha : a ∈ singularCocyclesB (ZMod 2) X (ZMod 2) 0)
    (hb : b ∈ relativeCocycles (ZMod 2) Y (ZMod 2) B 4) :
    E (cochainCupI 2 4 4 6 (cup 0 4 (pullFst X Y 0 a) (pullSnd X Y 4 b))
      (cup 0 4 (pullFst X Y 0 a) (pullSnd X Y 4 b))) = 0 := by
  have h := hE.eq_zero 0 6 rfl (by decide) a ha _ (cochainCupI_self_mem_relativeCocycles 2 6 hb)
  rw [singularCochainMap_cochainCupI] at h
  exact (congrArg E (cartan_zero_four (pullFst_mem (Y := Y) ha) (pullSnd X Y 4 b))).trans h

/-- The Steenrod square of a product of cocycles of degrees `4` and `0` has the value zero. -/
theorem apply_sq_four_zero {a : singularCochain X (ZMod 2) 4} {b : singularCochain Y (ZMod 2) 0}
    (ha : a ∈ singularCocyclesB (ZMod 2) X (ZMod 2) 4)
    (hb : b ∈ relativeCocycles (ZMod 2) Y (ZMod 2) B 0) :
    E (cochainCupI 2 4 4 6 (cup 4 0 (pullFst X Y 4 a) (pullSnd X Y 0 b))
      (cup 4 0 (pullFst X Y 4 a) (pullSnd X Y 0 b))) = 0 := by
  have h := hE.eq_zero 6 0 rfl (by decide) _ (cochainCupI_self_mem 2 6 ha) b hb
  rw [singularCochainMap_cochainCupI] at h
  exact (congrArg E (cartan_four_zero (pullFst X Y 4 a) (pullSnd_mem (X := X) hb).2)).trans h

/-- The value of a product of three cocycles of degree `2`, one of `X` and two of `(Y, B)`. -/
theorem apply_cup_two_two {a : singularCochain X (ZMod 2) 2} {b y : singularCochain Y (ZMod 2) 2}
    (ha : a ∈ singularCocyclesB (ZMod 2) X (ZMod 2) 2)
    (hb : b ∈ relativeCocycles (ZMod 2) Y (ZMod 2) B 2)
    (hy : y ∈ relativeCocycles (ZMod 2) Y (ZMod 2) B 2) :
    E (cup 4 2 (cup 2 2 (pullFst X Y 2 a) (pullSnd X Y 2 b)) (pullSnd X Y 2 y)) =
      Finsupp.linearCombination ℤ a c * Finsupp.linearCombination ℤ (cup 2 2 b y) z := by
  have h := hE.eq_mul a ha (cup 2 2 b y)
    (cochainCup_mem_relativeCocycles (p := 2) (q := 2) (LinearMap.mul (ZMod 2) (ZMod 2)) hb hy)
  rw [← h]
  refine congrArg E ((cochainCupAux_mul_assoc (p := 2) (q := 2) (l := 4) rfl rfl rfl _ _ _).trans
    (congrArg (cochainCupAux (LinearMap.mul (ZMod 2) (ZMod 2)) 2 4 6 (pullFst X Y 2 a)) ?_))
  exact (singularCochainMap_cochainCup ⟨Prod.snd, continuous_snd⟩
    (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 b y).symm

/-- The value of a product of three cocycles is zero if the degree on `X` is not `2`. -/
theorem apply_cup_of_ne {p q : ℕ} (h : p + q = 4) (hp : p ≠ 2) {a : singularCochain X (ZMod 2) p}
    {b : singularCochain Y (ZMod 2) q} {y : singularCochain Y (ZMod 2) 2}
    (ha : a ∈ singularCocyclesB (ZMod 2) X (ZMod 2) p)
    (hb : b ∈ relativeCocycles (ZMod 2) Y (ZMod 2) B q)
    (hy : y ∈ relativeCocycles (ZMod 2) Y (ZMod 2) B 2) :
    E (cup 4 2 (cochainCupAux (LinearMap.mul (ZMod 2) (ZMod 2)) p q 4 (pullFst X Y p a)
      (pullSnd X Y q b)) (pullSnd X Y 2 y)) = 0 := by
  rw [← hE.eq_zero p (q + 2) (by omega) hp a ha _ (cochainCup_mem_relativeCocycles
    (LinearMap.mul (ZMod 2) (ZMod 2)) hb hy), singularCochainMap_cochainCup]
  exact congrArg E (cochainCupAux_mul_assoc h rfl (by omega) _ _ _)

end IsCrossEvaluation

/-- **The values of a class of degree `4` on a product.**  Let `u` have the value one on every slice
`{x} × z`.  The values of `φ ∪ u`, `u ∪ y` and `Sq² u` on the product of a cycle `c` and the relative
cycle `z` are given by finitely many classes `a i` of `X` and `b i` of `(Y, B)` of degree `2`. -/
theorem exists_crossEvaluation {N : ℕ} (h : IsHomologyFinite X N)
    (hz : singularChainBoundary Y 4 z ∈ singularChainsIn Y B 3)
    {u : singularCochain (X × Y) (ZMod 2) 4}
    (hu : u ∈ relativeCocycles (ZMod 2) (X × Y) (ZMod 2) (Prod.snd ⁻¹' B) 4)
    (h1 : ∀ x : X, Finsupp.linearCombination ℤ (singularCochainMap (ZMod 2) (ZMod 2) 4
      (⟨fun y => (x, y), by fun_prop⟩ : C(Y, X × Y)) u) z = 1) :
    ∃ (d : ℕ) (a : Fin d → singularCocyclesB (ZMod 2) X (ZMod 2) 2)
      (b : Fin d → relativeCocycles (ZMod 2) Y (ZMod 2) B 2),
      ∀ c : singularChain X 2, (∀ θ : singularCochain X (ZMod 2) 1,
          Finsupp.linearCombination ℤ θ (singularChainBoundary X 2 c) = 0) →
        ∃ E : singularCochain (X × Y) (ZMod 2) 6 →ₗ[ZMod 2] ZMod 2,
          (∀ v ∈ relativeCoboundaries (ZMod 2) (X × Y) (ZMod 2) (Prod.snd ⁻¹' B) 6, E v = 0) ∧
          (∀ φ ∈ singularCocyclesB (ZMod 2) X (ZMod 2) 2,
            E (cup 2 4 (pullFst X Y 2 φ) u) = Finsupp.linearCombination ℤ φ c) ∧
          (∀ y ∈ relativeCocycles (ZMod 2) Y (ZMod 2) B 2, E (cup 4 2 u (pullSnd X Y 2 y)) =
            ∑ i, Finsupp.linearCombination ℤ (a i).1 c *
              Finsupp.linearCombination ℤ (cup 2 2 (b i).1 y) z) ∧
          E (cochainCupI 2 4 4 6 u u) = ∑ i, Finsupp.linearCombination ℤ (a i).1 c *
            Finsupp.linearCombination ℤ (cup 2 2 (b i).1 (b i).1) z := by
  obtain ⟨d, a, b, ha, hb, hab⟩ := ProductKunneth.exists_sum_cross_modTwo (n := 3) h hu
  refine ⟨d 2, fun i => ⟨a 2 i, ha 2 i⟩, fun i => ⟨b 2 i, hb 2 (by decide) i⟩, fun c hc => ?_⟩
  have hE := isCrossEvaluation_cochainEval hc hz
  refine ⟨_, hE.coboundary, fun φ hφ => linearCombination_cochainCup_crossChain_of_sum
    (m := 2) (n := 4) hc hz ha hb hab h1 hφ, fun y hy => ?_, ?_⟩
  · have hy' : pullSnd X Y 2 y ∈ singularCocyclesB (ZMod 2) (X × Y) (ZMod 2) 2 :=
      (pullSnd_mem hy).2
    have h0 := hE.coboundary _ (cochainCup_mem_relativeCoboundaries_left
      (LinearMap.mul (ZMod 2) (ZMod 2)) (p := 4) (q := 2) hab hy')
    rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at h0
    refine h0.trans ?_
    simp only [map_sum, LinearMap.sum_apply]
    refine (Finset.sum_eq_single 2 (fun p hp hp2 => Finset.sum_eq_zero fun i _ => ?_)
      (fun h2 => absurd (by decide) h2)).trans
      (Finset.sum_congr rfl fun i _ => hE.apply_cup_two_two (ha 2 i) (hb 2 (by decide) i) hy)
    have hp' := Finset.mem_range.1 hp
    exact hE.apply_cup_of_ne (by omega) hp2 (ha p i) (hb p (by omega) i) hy
  · rw [Finset.sum_sigma'] at hab
    refine (apply_sq_eq_sum (n := 4) (m := 6) rfl _ hE.coboundary _ ?_ hu hab).trans ?_
    · rintro ⟨p, i⟩ hp
      have hp' : p < 3 + 2 := Finset.mem_range.1 (Finset.mem_sigma.1 hp).1
      have h4 : p + (3 + 1 - p) = 4 := by omega
      exact cross_mem h4 (ha p i) (hb p (by omega) i)
    · rw [Finset.sum_sigma]
      refine (Finset.sum_eq_single 2 (fun p hp hp2 => Finset.sum_eq_zero fun i _ => ?_)
        (fun h2 => absurd (by decide) h2)).trans
        (Finset.sum_congr rfl fun i _ => hE.apply_sq_two_two (ha 2 i) (hb 2 (by decide) i))
      have hp' : p = 0 ∨ p = 1 ∨ p = 3 ∨ p = 4 := by
        have := Finset.mem_range.1 hp
        omega
      rcases hp' with rfl | rfl | rfl | rfl
      · exact hE.apply_sq_zero_four (ha 0 i) (hb 0 (by decide) i)
      · exact hE.apply_sq_one_three hz (ha 1 i) (hb 1 (by decide) i)
      · exact hE.apply_sq_three_one (ha 3 i) (hb 3 (by decide) i)
      · exact hE.apply_sq_four_zero (ha 4 i) (hb 4 (by decide) i)

end AlgebraicTopology.CrossSquare
