import Canon.Models.SingularCohomologyAgreement


universe u

noncomputable section

open CategoryTheory Opposite AlgebraicTopology Simplicial SingularExcision

namespace SingularCup

variable (R : Type u) [CommRing R]


def cupCochain (X : TopCat.{u}) (p q : ℕ) :
    ((TopCat.toSSet.obj X) _⦋p⦌ → R) →ₗ[R] ((TopCat.toSSet.obj X) _⦋q⦌ → R) →ₗ[R]
      ((TopCat.toSSet.obj X) _⦋p + q⦌ → R) :=
  { toFun := fun a =>
      { toFun := fun b => singularCupProduct X a b
        map_add' := fun b b' => funext fun _ => mul_add (a _) (b _) (b' _)
        map_smul' := fun c b => funext fun _ => mul_smul_comm c (a _) (b _) }
    map_add' := fun a a' => LinearMap.ext fun b => funext fun _ => add_mul (a _) (a' _) (b _)
    map_smul' := fun c a => LinearMap.ext fun b => funext fun _ => smul_mul_assoc c (a _) (b _) }

theorem cupCochain_apply (X : TopCat.{u}) (p q : ℕ) (a : (TopCat.toSSet.obj X) _⦋p⦌ → R)
    (b : (TopCat.toSSet.obj X) _⦋q⦌ → R) : cupCochain R X p q a b = singularCupProduct X a b :=
  rfl

theorem subinterval_val {n : ℕ} (j l : ℕ) (hjl : j + l ≤ n) (i : Fin (l + 1)) :
    (((SimplexCategory.subinterval j l hjl).toOrderHom i : Fin (n + 1)) : ℕ) = i + j :=
  rfl


namespace CupFaces

open SimplexCategory

theorem val_δ {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 1)) :
    ((δ i).toOrderHom k : ℕ) = if (k : ℕ) < i then (k : ℕ) else (k : ℕ) + 1 := by
  simp only [δ, mkHom, Hom.toOrderHom_mk,
    OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply, Fin.succAbove, Fin.lt_def,
    Fin.val_castSucc]
  split_ifs <;> simp

theorem front_δ_low (p q : ℕ) (i : Fin (p + q + 2)) (j : Fin (p + 1)) (hi : (i : ℕ) = j) :
    subinterval (n := p + q) 0 p (by omega) ≫ δ i =
      δ j.castSucc ≫ subinterval (n := p + q + 1) 0 (p + 1) (by omega) := by
  ext k
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    subinterval_val, val_δ]
  grind

theorem back_δ_low (p q : ℕ) (i : Fin (p + q + 2)) (j : Fin (p + 1)) (hi : (i : ℕ) = j) :
    subinterval (n := p + q) p q (by omega) ≫ δ i =
      subinterval (n := p + q + 1) (p + 1) q (by omega) := by
  ext k
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    subinterval_val, val_δ]
  grind

theorem front_δ_high (p q : ℕ) (i : Fin (p + q + 2)) (j : Fin (q + 1))
    (hi : (i : ℕ) = p + 1 + j) :
    subinterval (n := p + q) 0 p (by omega) ≫ δ i =
      subinterval (n := p + q + 1) 0 p (by omega) := by
  ext k
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    subinterval_val, val_δ]
  grind

theorem back_δ_high (p q : ℕ) (i : Fin (p + q + 2)) (j : Fin (q + 1))
    (hi : (i : ℕ) = p + 1 + j) :
    subinterval (n := p + q) p q (by omega) ≫ δ i =
      δ j.succ ≫ subinterval (n := p + q + 1) p (q + 1) (by omega) := by
  ext k
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    subinterval_val, val_δ]
  grind

theorem front_δ_last (p q : ℕ) :
    δ (Fin.last (p + 1)) ≫ subinterval (n := p + q + 1) 0 (p + 1) (by omega) =
      subinterval (n := p + q + 1) 0 p (by omega) := by
  ext k
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    subinterval_val, val_δ]
  grind

theorem back_δ_zero (p q : ℕ) :
    δ (0 : Fin (q + 2)) ≫ subinterval (n := p + q + 1) p (q + 1) (by omega) =
      subinterval (n := p + q + 1) (p + 1) q (by omega) := by
  ext k
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    subinterval_val, val_δ]
  grind

theorem map_map (S : SSet.{u}) {l m n : ℕ} (f : ⦋l⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) (σ : S _⦋n⦌) :
    S.map f.op (S.map g.op σ) = S.map (f ≫ g).op σ := by
  rw [op_comp, Functor.map_comp]
  rfl

theorem sum_split {M : Type*} [AddCommMonoid M] (p q : ℕ) (f : Fin (p + q + 2) → M) :
    ∑ i, f i = ∑ j : Fin (p + 1), f (Fin.cast (by omega) (Fin.castAdd (q + 1) j)) +
      ∑ j : Fin (q + 1), f (Fin.cast (by omega) (Fin.natAdd (p + 1) j)) := by
  rw [← Fin.sum_univ_add (f := fun k : Fin ((p + 1) + (q + 1)) =>
    f (Fin.cast (show (p + 1) + (q + 1) = p + q + 2 by omega) k))]
  exact (Fintype.sum_equiv (finCongr (show (p + 1) + (q + 1) = p + q + 2 by omega))
    (fun k => f (Fin.cast (by omega) k)) f fun _ => rfl).symm

end CupFaces


section Leibniz

open SimplexCategory CupFaces

theorem coboundary_cup (X : TopCat.{u}) (p q : ℕ) (a : (TopCat.toSSet.obj X) _⦋p⦌ → R)
    (b : (TopCat.toSSet.obj X) _⦋q⦌ → R) (σ : (TopCat.toSSet.obj X) _⦋p + q + 1⦌) :
    singularCochainCoboundary R R X (p + q) (singularCupProduct X a b) σ =
      (-1 : R) ^ q * (singularCochainCoboundary R R X p a
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 (p + 1) (by omega)).op σ) *
        b ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval (p + 1) q (by omega)).op σ)) +
      singularCupProduct X a (singularCochainCoboundary R R X q b) σ := by
  set F := (TopCat.toSSet.obj X).map (subinterval 0 (p + 1) (by omega)).op σ
  set G := (TopCat.toSSet.obj X).map (subinterval p (q + 1) (by omega)).op σ
  set A0 := a ((TopCat.toSSet.obj X).map (subinterval 0 p (by omega)).op σ)
  set B0 := b ((TopCat.toSSet.obj X).map (subinterval (p + 1) q (by omega)).op σ)
  set fa : Fin (p + 1) → R := fun j => (-1 : R) ^ (j : ℕ) * a ((TopCat.toSSet.obj X).map (δ
    j.castSucc).op F)
  set fb : Fin (q + 1) → R := fun j => (-1 : R) ^ (j : ℕ) * b ((TopCat.toSSet.obj X).map (δ
    j.succ).op G)
  have hlow : ∀ j : Fin (p + 1), singularCupProduct X a b ((TopCat.toSSet.obj X).map (δ
      (Fin.cast (by omega) (Fin.castAdd (q + 1) j) : Fin (p + q + 2))).op σ) =
        a ((TopCat.toSSet.obj X).map (δ j.castSucc).op F) * B0 := by
    intro j
    simp only [singularCupProduct, F, B0, map_map]
    rw [front_δ_low p q _ j (by simp), back_δ_low p q _ j (by simp)]
  have hhigh : ∀ j : Fin (q + 1), singularCupProduct X a b ((TopCat.toSSet.obj X).map (δ
      (Fin.cast (by omega) (Fin.natAdd (p + 1) j) : Fin (p + q + 2))).op σ) =
        A0 * b ((TopCat.toSSet.obj X).map (δ j.succ).op G) := by
    intro j
    simp only [singularCupProduct, G, A0, map_map]
    rw [front_δ_high p q _ j (by simp), back_δ_high p q _ j (by simp)]
  have hlast : a ((TopCat.toSSet.obj X).map (δ (Fin.last (p + 1))).op F) = A0 := by
    simp only [F, A0, map_map, front_δ_last]
  have hzero : b ((TopCat.toSSet.obj X).map (δ 0).op G) = B0 := by
    simp only [G, B0, map_map, back_δ_zero]
  have hp : ((-1 : R) ^ p) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  have hL : singularCochainCoboundary R R X (p + q) (singularCupProduct X a b) σ =
      (-1) ^ (p + q) * ((∑ j, fa j) * B0 + (-1) ^ (p + 1) * (A0 * ∑ j, fb j)) := by
    simp only [singularCochainCoboundary, LinearMap.smul_apply, LinearMap.sum_apply,
      Finset.sum_apply, LinearMap.funLeft_apply, Pi.smul_apply]
    rw [sum_split p q]
    simp only [hlow, hhigh, fa, fb, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, Finset.sum_mul, Finset.mul_sum, mul_add]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> ring
  have hR : (-1 : R) ^ q * (singularCochainCoboundary R R X p a F * B0) +
      singularCupProduct X a (singularCochainCoboundary R R X q b) σ =
      (-1) ^ q * ((-1) ^ p * (∑ j, fa j + (-1) ^ (p + 1) * A0) * B0) +
        A0 * ((-1) ^ q * (B0 - ∑ j, fb j)) := by
    rw [show singularCupProduct X a (singularCochainCoboundary R R X q b) σ =
      A0 * singularCochainCoboundary R R X q b G from rfl]
    simp only [singularCochainCoboundary, LinearMap.smul_apply, LinearMap.sum_apply,
      Finset.sum_apply, LinearMap.funLeft_apply, Pi.smul_apply]
    rw [Fin.sum_univ_castSucc (n := p + 1), Fin.sum_univ_succ (n := q + 1)]
    simp only [hlast, hzero, fa, fb, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Fin.val_castSucc, Fin.val_last, Fin.val_succ, Fin.val_zero, pow_succ, sub_eq_add_neg,
      ← Finset.sum_neg_distrib, pow_zero, one_mul, mul_neg_one,
      neg_mul]
  rw [hL, hR]
  linear_combination (-((-1 : R) ^ q * A0 * (∑ j, fb j - B0))) * hp

end Leibniz


variable {R}

theorem range_map_subset (X : TopCat.{u}) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    Set.range (X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).map f.op σ)) ⊆
      Set.range (X.toSSetObjEquiv _ σ) := by
  rintro _ ⟨t, rfl⟩
  exact ⟨_, rfl⟩

theorem cup_mem_relativeSingularCochains (X : TopCat.{u}) (A : Set X) {p q : ℕ}
    (a : (TopCat.toSSet.obj X) _⦋p⦌ → R) {w : (TopCat.toSSet.obj X) _⦋q⦌ → R}
    (hw : w ∈ relativeSingularCochains R R X {A} q) :
    singularCupProduct X a w ∈ relativeSingularCochains R R X {A} (p + q) := by
  simp only [relativeSingularCochains, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.proj_apply, Set.mem_singleton_iff, exists_eq_left] at hw ⊢
  intro σ hσ
  simp only [singularCupProduct]
  rw [hw _ ((range_map_subset X _ σ).trans hσ), mul_zero]

def cupAt (X : TopCat.{u}) {p q : ℕ} (n : ℕ) (h : p + q = n)
    (a : (TopCat.toSSet.obj X) _⦋p⦌ → R) (b : (TopCat.toSSet.obj X) _⦋q⦌ → R) :
    (TopCat.toSSet.obj X) _⦋n⦌ → R := fun σ =>
  a ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op σ) *
    b ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op σ)

theorem cupAt_mem (X : TopCat.{u}) (A : Set X) {p q : ℕ}
    (a : (TopCat.toSSet.obj X) _⦋p + 1⦌ → R) (b : (TopCat.toSSet.obj X) _⦋q⦌ → R) (n : ℕ)
    (h₁ : p + q + 1 = n) (h₂ : p + 1 + q = n)
    (h : cupAt X (p + q + 1) (by omega) a b ∈
      relativeSingularCoboundaries R R X {A} (p + q + 1)) :
    cupAt X n h₂ a b ∈ relativeSingularCoboundaries R R X {A} n := by
  subst h₁
  exact h

theorem coboundary_cup_mem (X : TopCat.{u}) (A : Set X) {p q : ℕ}
    (u : (TopCat.toSSet.obj X) _⦋p⦌ → R) (w : (TopCat.toSSet.obj X) _⦋q⦌ → R)
    (hw : w ∈ relativeSingularCocycles R R X {A} q) :
    singularCupProduct X (singularCochainCoboundary R R X p u) w ∈
      relativeSingularCoboundaries R R X {A} (p + 1 + q) := by
  refine cupAt_mem X A _ w _ (by omega) rfl ?_
  refine ⟨(-1 : R) ^ q • singularCupProduct X u w,
    Submodule.smul_mem _ _ (cup_mem_relativeSingularCochains X A u hw.1), ?_⟩
  funext σ
  have hδ : singularCochainCoboundary R R X q w = 0 := hw.2
  rw [LinearMap.map_smul, Pi.smul_apply, coboundary_cup R X p q u w σ, hδ, smul_eq_mul, mul_add,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  simp only [singularCupProduct, Pi.zero_apply, mul_zero, add_zero]
  rfl

theorem cup_coboundary_mem (X : TopCat.{u}) (A : Set X) {p q : ℕ}
    (z : (TopCat.toSSet.obj X) _⦋p⦌ → R) (hz : z ∈ singularCocycles R R X p)
    (v : (TopCat.toSSet.obj X) _⦋q⦌ → R) (hv : v ∈ relativeSingularCochains R R X {A} q) :
    singularCupProduct X z (singularCochainCoboundary R R X q v) ∈
      relativeSingularCoboundaries R R X {A} (p + (q + 1)) := by
  refine ⟨singularCupProduct X z v, cup_mem_relativeSingularCochains X A z hv, ?_⟩
  funext σ
  have hδ : singularCochainCoboundary R R X p z = 0 := hz
  refine (coboundary_cup R X p q z v σ).trans ?_
  rw [hδ]
  simp only [Pi.zero_apply, zero_mul, mul_zero, zero_add]

variable (R)

theorem cup_mem_cocycles (X : TopCat.{u}) (B A : Set X) (p q : ℕ)
    (z : (TopCat.toSSet.obj X) _⦋p⦌ → R) (hz : z ∈ relativeSingularCocycles R R X {B} p)
    (w : (TopCat.toSSet.obj X) _⦋q⦌ → R) (hw : w ∈ relativeSingularCocycles R R X {A} q) :
    singularCupProduct X z w ∈ relativeSingularCocycles R R X {A} (p + q) := by
  refine ⟨cup_mem_relativeSingularCochains X A z hw.1, ?_⟩
  show singularCochainCoboundary R R X (p + q) (singularCupProduct X z w) = 0
  have hz' : singularCochainCoboundary R R X p z = 0 := hz.2
  have hw' : singularCochainCoboundary R R X q w = 0 := hw.2
  funext σ
  rw [coboundary_cup R X p q z w σ, hz', hw']
  simp only [singularCupProduct, Pi.zero_apply, zero_mul, mul_zero, add_zero]

theorem cup_mem_coboundaries_of_left (X : TopCat.{u}) (B A : Set X) (p q : ℕ)
    (z : (TopCat.toSSet.obj X) _⦋p⦌ → R)
    (hzB : z ∈ relativeSingularCoboundaries R R X {B} p)
    (w : (TopCat.toSSet.obj X) _⦋q⦌ → R) (hw : w ∈ relativeSingularCocycles R R X {A} q) :
    singularCupProduct X z w ∈ relativeSingularCoboundaries R R X {A} (p + q) := by
  cases p with
  | zero =>
    have hz0 : z = 0 := (Submodule.mem_bot R).1 hzB
    subst hz0
    have h0 : singularCupProduct X (0 : (TopCat.toSSet.obj X) _⦋0⦌ → R) w = 0 := by
      funext σ
      simp only [singularCupProduct, Pi.zero_apply, zero_mul]
    rw [h0]
    exact Submodule.zero_mem _
  | succ p =>
    obtain ⟨u, -, rfl⟩ := hzB
    exact coboundary_cup_mem X A u w hw

theorem cup_mem_coboundaries_of_right (X : TopCat.{u}) (B A : Set X) (p q : ℕ)
    (z : (TopCat.toSSet.obj X) _⦋p⦌ → R) (hz : z ∈ relativeSingularCocycles R R X {B} p)
    (w : (TopCat.toSSet.obj X) _⦋q⦌ → R)
    (hwA : w ∈ relativeSingularCoboundaries R R X {A} q) :
    singularCupProduct X z w ∈ relativeSingularCoboundaries R R X {A} (p + q) := by
  cases q with
  | zero =>
    have hw0 : w = 0 := (Submodule.mem_bot R).1 hwA
    subst hw0
    have h0 : singularCupProduct X z (0 : (TopCat.toSSet.obj X) _⦋0⦌ → R) = 0 := by
      funext σ
      simp only [singularCupProduct, Pi.zero_apply, mul_zero]
    rw [h0]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨v, hv, rfl⟩ := hwA
    exact cup_coboundary_mem X A z hz.2 v hv


def cupRight (X : TopCat.{u}) (B A : Set X) (p q : ℕ)
    (z : relativeSingularCocycles R R X {B} p) :
    relativeSingularCohomology R R X {A} q →ₗ[R] relativeSingularCohomology R R X {A} (p + q) :=
  Submodule.mapQ _ _
    ((cupCochain R X p q z.1).restrict (p := relativeSingularCocycles R R X {A} q)
      (q := relativeSingularCocycles R R X {A} (p + q))
      fun w hw => cup_mem_cocycles R X B A p q z.1 z.2 w hw)
    fun w hw => by
      simp only [Submodule.mem_comap, Submodule.subtype_apply] at hw ⊢
      exact cup_mem_coboundaries_of_right R X B A p q z.1 z.2 w.1 hw

def cupLeft (X : TopCat.{u}) (B A : Set X) (p q : ℕ) :
    relativeSingularCocycles R R X {B} p →ₗ[R]
      relativeSingularCohomology R R X {A} q →ₗ[R] relativeSingularCohomology R R X {A} (p + q)
    where
  toFun z := cupRight R X B A p q z
  map_add' z z' := Submodule.linearMap_qext _ <| LinearMap.ext fun w => by
    simp only [cupRight, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.mapQ_apply, LinearMap.add_apply, ← Submodule.Quotient.mk_add]
    congr 1
    exact Subtype.ext (LinearMap.map_add₂ (cupCochain R X p q) z.1 z'.1 w.1)
  map_smul' c z := Submodule.linearMap_qext _ <| LinearMap.ext fun w => by
    simp only [cupRight, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.mapQ_apply, LinearMap.smul_apply, RingHom.id_apply,
      ← Submodule.Quotient.mk_smul]
    congr 1
    exact Subtype.ext (LinearMap.map_smul₂ (cupCochain R X p q) c z.1 w.1)

def cupRel (X : TopCat.{u}) (B A : Set X) (p q : ℕ) :
    relativeSingularCohomology R R X {B} p →ₗ[R]
      relativeSingularCohomology R R X {A} q →ₗ[R] relativeSingularCohomology R R X {A} (p + q) :=
  Submodule.liftQ _ (cupLeft R X B A p q) fun z hz => LinearMap.mem_ker.2 <|
    Submodule.linearMap_qext _ <| LinearMap.ext fun w => by
      simp only [cupLeft, LinearMap.coe_mk, AddHom.coe_mk, cupRight, LinearMap.coe_comp,
        Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.zero_comp,
        LinearMap.zero_apply]
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      simp only [Submodule.mem_comap, Submodule.subtype_apply]
      exact cup_mem_coboundaries_of_left R X B A p q z.1 hz w.1 w.2

theorem cupRel_mk (X : TopCat.{u}) (B A : Set X) (p q : ℕ)
    (z : relativeSingularCocycles R R X {B} p) (w : relativeSingularCocycles R R X {A} q) :
    cupRel R X B A p q (Submodule.Quotient.mk z) (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk
        ⟨singularCupProduct X z.1 w.1, cup_mem_cocycles R X B A p q z.1 z.2 w.1 w.2⟩ :=
  rfl


theorem funLeft_cup {X Y : TopCat.{u}} (f : X ⟶ Y) (p q : ℕ)
    (a : (TopCat.toSSet.obj Y) _⦋p⦌ → R) (b : (TopCat.toSSet.obj Y) _⦋q⦌ → R) :
    LinearMap.funLeft R R ((TopCat.toSSet.map f).app (op ⦋p + q⦌)) (singularCupProduct Y a b) =
      singularCupProduct X (LinearMap.funLeft R R ((TopCat.toSSet.map f).app (op ⦋p⦌)) a)
        (LinearMap.funLeft R R ((TopCat.toSSet.map f).app (op ⦋q⦌)) b) := by
  funext σ
  simp only [LinearMap.funLeft_apply, singularCupProduct, NatTrans.naturality_apply]

theorem cupRel_natural {X Y : TopCat.{u}} (f : X ⟶ Y) {B A : Set X}
    {B' A' : Set Y} (hB : Set.MapsTo f B B') (hA : Set.MapsTo f A A') (p q : ℕ)
    (x : relativeSingularCohomology R R Y {B'} p) (y : relativeSingularCohomology R R Y {A'} q) :
    relativeSingularCohomologyMap R R f hA (p + q) (cupRel R Y B' A' p q x y) =
      cupRel R X B A p q (relativeSingularCohomologyMap R R f hB p x)
        (relativeSingularCohomologyMap R R f hA q y) := by
  induction x using Submodule.Quotient.induction_on with | _ z => ?_
  induction y using Submodule.Quotient.induction_on with | _ w => ?_
  simp only [cupRel, cupLeft, cupRight, relativeSingularCohomologyMap, Submodule.liftQ_apply,
    Submodule.mapQ_apply, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1


theorem hom_ext_val {l n : ℕ} {f g : ⦋l⦌ ⟶ ⦋n⦌}
    (h : ∀ i, ((f.toOrderHom i : Fin (n + 1)) : ℕ) = g.toOrderHom i) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext (h i)))

theorem eqToHom_val {x y : SimplexCategory} (e : x = y) (i : Fin (x.len + 1)) :
    (((eqToHom e).toOrderHom i : Fin (y.len + 1)) : ℕ) = i := by
  subst e
  rfl

theorem map_apply_eq (X : TopCat.{u}) {l n : ℕ} {f g : ⦋l⦌ ⟶ ⦋n⦌}
    (h : ∀ i, ((f.toOrderHom i : Fin (n + 1)) : ℕ) = g.toOrderHom i)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).map f.op σ = (TopCat.toSSet.obj X).map g.op σ := by
  rw [hom_ext_val h]

theorem cup_assoc_apply (X : TopCat.{u}) (p q r : ℕ) (a : (TopCat.toSSet.obj X) _⦋p⦌ → R)
    (b : (TopCat.toSSet.obj X) _⦋q⦌ → R) (c : (TopCat.toSSet.obj X) _⦋r⦌ → R)
    (e : p + (q + r) = p + q + r) (σ : (TopCat.toSSet.obj X) _⦋p + q + r⦌) :
    singularCupProduct X a (singularCupProduct X b c)
        ((TopCat.toSSet.obj X).map (eqToHom (congrArg (fun k => ⦋k⦌) e)).op σ) =
      singularCupProduct X (singularCupProduct X a b) c σ := by
  simp only [singularCupProduct, ← Functor.map_comp_apply, ← op_comp]
  rw [mul_assoc]
  refine congrArg₂ (· * ·) (congrArg a ?_) (congrArg₂ (· * ·) (congrArg b ?_) (congrArg c ?_))
  all_goals
    apply map_apply_eq
    intro i
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      subinterval_val, eqToHom_val]
  all_goals omega

theorem heq_mk {X : TopCat.{u}} {A : Set X} {n n' : ℕ} (e : n = n')
    (z : relativeSingularCocycles R R X {A} n) (z' : relativeSingularCocycles R R X {A} n')
    (h : ∀ σ, z.1 ((TopCat.toSSet.obj X).map (eqToHom (congrArg (fun k => ⦋k⦌) e)).op σ) =
      z'.1 σ) :
    HEq (Submodule.Quotient.mk z : relativeSingularCohomology R R X {A} n)
      (Submodule.Quotient.mk z' : relativeSingularCohomology R R X {A} n') := by
  subst e
  obtain rfl : z = z' := Subtype.ext (funext fun σ => by simpa using h σ)
  rfl

theorem cupRel_assoc (X : TopCat.{u}) (B A : Set X) (p q r : ℕ)
    (u : relativeSingularCohomology R R X {B} p) (v : relativeSingularCohomology R R X {B} q)
    (w : relativeSingularCohomology R R X {A} r) :
    HEq (cupRel R X B A p (q + r) u (cupRel R X B A q r v w))
      (cupRel R X B A (p + q) r (cupRel R X B B p q u v) w) := by
  induction u using Submodule.Quotient.induction_on with | _ u => ?_
  induction v using Submodule.Quotient.induction_on with | _ v => ?_
  induction w using Submodule.Quotient.induction_on with | _ w => ?_
  rw [cupRel_mk, cupRel_mk, cupRel_mk, cupRel_mk]
  exact heq_mk R (Nat.add_assoc p q r).symm _ _ fun σ =>
    cup_assoc_apply R X p q r u.1 v.1 w.1 (Nat.add_assoc p q r).symm σ


theorem cup_one (X : TopCat.{u}) (p : ℕ) (a : (TopCat.toSSet.obj X) _⦋p⦌ → R) :
    singularCupProduct (q := 0) X a (fun _ => (1 : R)) = a := by
  have h : SimplexCategory.subinterval (n := p + 0) 0 p (by omega) = 𝟙 ⦋p⦌ := by
    ext i; simp [SimplexCategory.subinterval]
  funext σ
  simp [singularCupProduct, h]

end SingularCup
