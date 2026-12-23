import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.KoszulFactorization
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Elimination
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.PairMap
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.CategoryTheory.EqToHom
import Mathlib.Data.Int.Order.Units

/-!
# Reordering the rows of a Koszul factorization

A bijection of the rows and a renaming of the internal variables give an isomorphism of Koszul
factorizations: the basis vector of a set of rows goes to that of its image, with the sign by
which the bijection reorders the odd generators of the set. The same sign carries the maps at
pairs of rows into each other when the bijection keeps the pairs.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky

namespace MatrixFactorization

open GradedFreeModule

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ}

/-- A linear map that sends each basis vector to an integer multiple of a basis vector of the same
parity and degree is homogeneous of degree zero. -/
lemma isHomogeneousMap_of_basis {M N : GradedFreeModule σ}
    (f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) (π : M.Index → N.Index) (c : M.Index → ℤ)
    (hf : ∀ i, f (M.basis i) = c i • N.basis (π i))
    (hp : ∀ i, N.parity (π i) = M.parity i) (hd : ∀ i, N.degree (π i) = M.degree i) :
    IsHomogeneousMap f 0 0 := fun i j m h => by
  classical
  rw [hf, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply] at h
  split at h
  · next hij =>
    subst hij
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_one] at h
    split at h
    · next hm => simp [← hm, hp, hd]
    · exact absurd (smul_zero _) h
  · exact absurd (by simp) h

/-- A linear equivalence that commutes with the differentials and permutes the homogeneous bases
up to sign is an isomorphism of factorizations. -/
def isoOfBasis {M N : MatrixFactorization n w} (f : M.Carrier ≃ₗ[MvPolynomial σ ℚ] N.Carrier)
    (π : M.Index ≃ N.Index) (c : M.Index → ℤˣ)
    (hf : ∀ i, f (M.basis i) = (c i : ℤ) • N.basis (π i))
    (hp : ∀ i, N.parity (π i) = M.parity i) (hd : ∀ i, N.degree (π i) = M.degree i)
    (hc : N.differential ∘ₗ f.toLinearMap = f.toLinearMap ∘ₗ M.differential) : M ≅ N where
  hom := ⟨f.toLinearMap, isHomogeneousMap_of_basis _ π (fun i => c i) hf hp hd, hc⟩
  inv := ⟨f.symm.toLinearMap, isHomogeneousMap_of_basis _ π.symm (fun j => c (π.symm j))
    (fun j => f.injective <| by
      simp [hf, smul_smul, ← Units.val_mul, Int.units_mul_self])
    (fun j => by simpa using (hp (π.symm j)).symm) (fun j => by simpa using (hd (π.symm j)).symm),
    LinearMap.ext fun v => f.injective <| by
      simpa using (LinearMap.congr_fun hc (f.symm v)).symm⟩
  hom_inv_id := hom_ext (LinearMap.ext fun v => f.symm_apply_apply v)
  inv_hom_id := hom_ext (LinearMap.ext fun v => f.apply_symm_apply v)

/-- An isomorphism multiplied by a sign. -/
def signedIso {C : Type*} [Category C] [Preadditive C] {X Y : C} (u : ℤˣ) (g : X ≅ Y) :
    X ≅ Y where
  hom := (u : ℤ) • g.hom
  inv := (u : ℤ) • g.inv
  hom_inv_id := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, g.hom_inv_id, smul_smul,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  inv_hom_id := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, g.inv_hom_id, smul_smul,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

variable {ι ι' : Type} [Fintype ι] [Fintype ι']

/-- The projection of a finite sum of factorizations to one summand. -/
def piProj (M : ι → MatrixFactorization n w) (i : ι) : pi M ⟶ M i :=
  ⟨LinearMap.proj i, fun ⟨j, a⟩ c m h => by
    classical
    change ((M i).basis.repr ((Pi.basis fun i => (M i).basis) ⟨j, a⟩ i) c).coeff m ≠ 0 at h
    rw [Pi.basis_apply] at h
    by_cases hij : i = j
    · subst hij
      rw [Pi.single_eq_same] at h
      exact isHomogeneousMap_id (M := (M i).toGradedFreeModule) a c m h
    · simp [Pi.single_eq_of_ne hij] at h,
    rfl⟩

/-- The map into a finite sum of factorizations with given components. -/
def piLift {X : MatrixFactorization n w} (M : ι → MatrixFactorization n w)
    (g : ∀ i, X ⟶ M i) : X ⟶ pi M :=
  ⟨LinearMap.pi fun i => (g i).1, fun a ⟨i, c⟩ m h => (g i).2.1 a c m h,
    LinearMap.ext fun v => funext fun i => LinearMap.congr_fun (g i).2.2 v⟩

lemma piLift_piProj {X : MatrixFactorization n w} (M : ι → MatrixFactorization n w)
    (g : ∀ i, X ⟶ M i) (i : ι) : piLift M g ≫ piProj M i = g i :=
  hom_ext rfl

lemma hom_pi_ext {X : MatrixFactorization n w} {M : ι → MatrixFactorization n w}
    {f g : X ⟶ pi M} (h : ∀ i, f ≫ piProj M i = g ≫ piProj M i) : f = g :=
  hom_ext (LinearMap.ext fun v => funext fun i =>
    LinearMap.congr_fun (congrArg Subtype.val (h i)) v)

lemma piProj_eqToHom (M : ι → MatrixFactorization n w) {i j : ι} (h : i = j) :
    piProj M i ≫ eqToHom (congrArg M h) = piProj M j := by
  subst h
  simp

/-- Reindexing a finite sum and changing each summand by an isomorphism. -/
def piReindex (M : ι → MatrixFactorization n w) (N : ι' → MatrixFactorization n w)
    (e : ι ≃ ι') (g : ∀ y, M (e.symm y) ≅ N y) : pi M ≅ pi N where
  hom := piLift N fun y => piProj M (e.symm y) ≫ (g y).hom
  inv := piLift M fun x =>
    piProj N (e x) ≫ (g (e x)).inv ≫ eqToHom (congrArg M (e.symm_apply_apply x))
  hom_inv_id := hom_pi_ext fun x => by
    rw [Category.assoc, piLift_piProj, ← Category.assoc, piLift_piProj, Category.assoc,
      Iso.hom_inv_id_assoc, piProj_eqToHom M (e.symm_apply_apply x), Category.id_comp]
  inv_hom_id := hom_pi_ext fun y => by
    rw [Category.assoc, piLift_piProj, ← Category.assoc, piLift_piProj, Category.assoc,
      Category.assoc, Category.id_comp]
    have key : ∀ (z : ι') (h : e.symm z = e.symm y) (_ : z = y),
        piProj N z ≫ (g z).inv ≫ eqToHom (congrArg M h) ≫ (g y).hom = piProj N y := by
      rintro z h rfl
      simp
    exact key _ (congrArg e.symm (e.apply_symm_apply y)) (e.apply_symm_apply y)

end MatrixFactorization

/-! ### The sign of a reordering -/

section Sign

variable {R : Type*} [CommRing R] {m m' : ℕ}

/-- The Koszul sign as a product over the members of the set. -/
lemma koszulSign_eq_prod (S : Finset (Fin m)) (i : Fin m) :
    (koszulSign S i : R) = ∏ j ∈ S, if i < j then -1 else 1 := by
  rw [koszulSign, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

lemma map_koszulSign {R' : Type*} [CommRing R'] (φ : R →+* R') (S : Finset (Fin m)) (i : Fin m) :
    φ (koszulSign S i) = koszulSign S i := by
  simp [koszulSign]

/-- The sign by which an embedding reorders the members of a set: `-1` to the number of pairs
whose order it reverses. -/
def embeddingSign (e : Fin m ↪ Fin m') (S : Finset (Fin m)) : R :=
  ∏ i ∈ S, ∏ j ∈ S, if i < j ∧ e j < e i then -1 else 1

/-- The sign by which a bijection reorders the members of a set. -/
abbrev orderSign (e : Fin m ≃ Fin m') (S : Finset (Fin m)) : R :=
  embeddingSign e.toEmbedding S

lemma embeddingSign_empty (e : Fin m ↪ Fin m') : (embeddingSign e ∅ : R) = 1 :=
  rfl

lemma embeddingSign_insert (e : Fin m ↪ Fin m') {S : Finset (Fin m)} {i : Fin m} (hi : i ∉ S) :
    (embeddingSign e (insert i S) : R) =
      embeddingSign e S * (koszulSign S i * koszulSign (S.map e) (e i)) := by
  have key : (∏ j ∈ S, if i < j ∧ e j < e i then (-1 : R) else 1) *
      (∏ j ∈ S, if j < i ∧ e i < e j then -1 else 1) =
        koszulSign S i * koszulSign (S.map e) (e i) := by
    rw [koszulSign_eq_prod, koszulSign_eq_prod, Finset.prod_map, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : i ≠ j := fun h => hi (h ▸ hj)
    have hne' : e i ≠ e j := fun h => hne (e.injective h)
    rcases lt_or_gt_of_ne hne with h | h <;> rcases lt_or_gt_of_ne hne' with h' | h' <;>
      simp [h, h', asymm h, asymm h']
  simp only [embeddingSign, Finset.prod_insert hi, lt_self_iff_false, false_and, if_false, one_mul,
    Finset.prod_mul_distrib]
  linear_combination (∏ a ∈ S, ∏ j ∈ S, if a < j ∧ e j < e a then (-1 : R) else 1) * key

lemma map_embeddingSign {R' : Type*} [CommRing R'] (φ : R →+* R') (e : Fin m ↪ Fin m')
    (S : Finset (Fin m)) : φ (embeddingSign e S) = embeddingSign e S := by
  simp [embeddingSign, map_prod, apply_ite φ]

lemma embeddingSign_mul_self (e : Fin m ↪ Fin m') (S : Finset (Fin m)) :
    embeddingSign e S * embeddingSign e S = (1 : R) := by
  simp only [embeddingSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
  split <;> simp

lemma symmDiff_map_embedding (e : Fin m ↪ Fin m') (S : Finset (Fin m)) (i : Fin m) :
    symmDiff (S.map e) {e i} = (symmDiff S {i}).map e := by
  ext r
  simp only [Finset.mem_symmDiff, Finset.mem_map, Finset.mem_singleton]
  constructor
  · rintro (⟨⟨a, ha, rfl⟩, hne⟩ | ⟨rfl, hn⟩)
    · exact ⟨a, .inl ⟨ha, fun h => hne (congrArg e h)⟩, rfl⟩
    · exact ⟨i, .inr ⟨rfl, fun h => hn ⟨i, h, rfl⟩⟩, rfl⟩
  · rintro ⟨a, (⟨ha, hne⟩ | ⟨rfl, hn⟩), rfl⟩
    · exact .inl ⟨⟨a, ha, rfl⟩, fun h => hne (e.injective h)⟩
    · exact .inr ⟨rfl, fun ⟨c, hc, h⟩ => hn (e.injective h ▸ hc)⟩

/-- Flipping one member changes the sign of the reordering by the two Koszul signs. -/
lemma embeddingSign_symmDiff (e : Fin m ↪ Fin m') (S : Finset (Fin m)) (i : Fin m) :
    koszulSign (S.map e) (e i) * embeddingSign e (symmDiff S {i}) =
      (embeddingSign e S * koszulSign S i : R) := by
  by_cases hi : i ∈ S
  · obtain ⟨T, hT, rfl⟩ : ∃ T, i ∉ T ∧ S = insert i T :=
      ⟨S.erase i, Finset.notMem_erase i S, (Finset.insert_erase hi).symm⟩
    have h : symmDiff (insert i T) {i} = T := by
      ext r
      by_cases hr : r = i <;> simp [Finset.mem_symmDiff, hr, hT]
    have hs := koszulSign_symmDiff (R := R) (insert i T) i i
    have hs' := koszulSign_symmDiff (R := R) ((insert i T).map e) (e i) (e i)
    rw [if_neg (lt_irrefl _), one_mul, h] at hs
    rw [if_neg (lt_irrefl _), one_mul, symmDiff_map_embedding, h] at hs'
    rw [h, embeddingSign_insert e hT, ← hs, ← hs']
    linear_combination -(embeddingSign e T * koszulSign (T.map e) (e i)) *
      koszulSign_mul_self (R := R) T i
  · have h : symmDiff S {i} = insert i S := by
      ext r
      by_cases hr : r = i <;> simp [Finset.mem_symmDiff, hr, hi]
    rw [h, embeddingSign_insert e hi]
    linear_combination (embeddingSign e S * koszulSign S i) *
      koszulSign_mul_self (R := R) (S.map e) (e i)

lemma orderSign_insert (e : Fin m ≃ Fin m') {S : Finset (Fin m)} {i : Fin m} (hi : i ∉ S) :
    (orderSign e (insert i S) : R) =
      orderSign e S * (koszulSign S i * koszulSign (S.map e.toEmbedding) (e i)) :=
  embeddingSign_insert e.toEmbedding hi

lemma map_orderSign {R' : Type*} [CommRing R'] (φ : R →+* R') (e : Fin m ≃ Fin m')
    (S : Finset (Fin m)) : φ (orderSign e S) = orderSign e S :=
  map_embeddingSign φ e.toEmbedding S

lemma intCast_orderSign (e : Fin m ≃ Fin m') (S : Finset (Fin m)) :
    ((orderSign e S : ℤ) : R) = orderSign e S :=
  map_orderSign (Int.castRingHom R) e S

lemma isUnit_orderSign (e : Fin m ≃ Fin m') (S : Finset (Fin m)) :
    IsUnit (orderSign e S : R) :=
  IsUnit.prod_iff.2 fun i _ => IsUnit.prod_iff.2 fun j _ => by
    by_cases h : i < j ∧ e j < e i
    · simp [if_pos h]
    · simp [if_neg h]

lemma orderSign_mul_self (e : Fin m ≃ Fin m') (S : Finset (Fin m)) :
    orderSign e S * orderSign e S = (1 : R) :=
  embeddingSign_mul_self e.toEmbedding S

lemma symmDiff_map (e : Fin m ≃ Fin m') (S : Finset (Fin m)) (i : Fin m) :
    symmDiff (S.map e.toEmbedding) {e i} = (symmDiff S {i}).map e.toEmbedding :=
  symmDiff_map_embedding e.toEmbedding S i

/-- Flipping one member changes the sign of the reordering by the two Koszul signs. -/
lemma orderSign_symmDiff (e : Fin m ≃ Fin m') (S : Finset (Fin m)) (i : Fin m) :
    koszulSign (S.map e.toEmbedding) (e i) * orderSign e (symmDiff S {i}) =
      (orderSign e S * koszulSign S i : R) :=
  embeddingSign_symmDiff e.toEmbedding S i

end Sign

/-! ### Relabelling -/

section Relabel

variable {A R R' : Type*} [CommRing A] [CommRing R] [CommRing R'] [Algebra A R] [Algebra A R']
  {m m' : ℕ}

/-- Relabelling the chains of a Koszul factorization: the value at a set of rows goes to its image
with the sign of the reordering. -/
def relabel (φ : R ≃ₐ[A] R') (e : Fin m ≃ Fin m') :
    (Finset (Fin m) → R) ≃ₗ[A] (Finset (Fin m') → R') where
  toFun v T := orderSign e (T.map e.symm.toEmbedding) * φ (v (T.map e.symm.toEmbedding))
  map_add' u v := funext fun T => by simp [mul_add]
  map_smul' a v := funext fun T => by simp
  invFun u S := orderSign e S * φ.symm (u (S.map e.toEmbedding))
  left_inv v := funext fun S => by
    have h : (S.map e.toEmbedding).map e.symm.toEmbedding = S := by
      ext r; simp
    simp only [h, map_mul, AlgEquiv.symm_apply_apply]
    rw [show φ.symm (orderSign e S) = orderSign e S from map_orderSign φ.symm.toRingHom e S,
      ← mul_assoc, orderSign_mul_self, one_mul]
  right_inv u := funext fun T => by
    have h : (T.map e.symm.toEmbedding).map e.toEmbedding = T := by
      ext r; simp
    simp only [h, map_mul, AlgEquiv.apply_symm_apply]
    rw [show φ (orderSign e (T.map e.symm.toEmbedding)) = _ from map_orderSign φ.toRingHom e _,
      ← mul_assoc, orderSign_mul_self, one_mul]

lemma relabel_apply (φ : R ≃ₐ[A] R') (e : Fin m ≃ Fin m') (v : Finset (Fin m) → R)
    (S : Finset (Fin m)) :
    relabel φ e v (S.map e.toEmbedding) = orderSign e S * φ (v S) := by
  have h : (S.map e.toEmbedding).map e.symm.toEmbedding = S := by
    ext r; simp
  show orderSign e ((S.map e.toEmbedding).map e.symm.toEmbedding) * φ (v _) = _
  rw [h]

lemma relabel_single (φ : R ≃ₐ[A] R') (e : Fin m ≃ Fin m') (S : Finset (Fin m)) (x : R) :
    relabel φ e (Pi.single S x) =
      (orderSign e S : ℤ) • (Pi.single (S.map e.toEmbedding) (φ x) : Finset (Fin m') → R') := by
  funext T
  obtain ⟨T, rfl⟩ : ∃ S' : Finset (Fin m), T = S'.map e.toEmbedding :=
    ⟨T.map e.symm.toEmbedding, by ext r; simp⟩
  rw [relabel_apply, Pi.smul_apply, zsmul_eq_mul, intCast_orderSign]
  by_cases h : T = S
  · subst h
    simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (Finset.map_injective _ h')]
    simp

lemma koszulTerm_relabel (φ : R ≃ₐ[A] R') (e : Fin m ≃ Fin m') {a b : Fin m → R}
    {a' b' : Fin m' → R'} (ha : ∀ i, a' (e i) = φ (a i)) (hb : ∀ i, b' (e i) = φ (b i))
    (i : Fin m) (v : Finset (Fin m) → R) :
    koszulTerm a' b' (e i) (relabel φ e v) = relabel φ e (koszulTerm a b i v) := by
  funext T
  obtain ⟨S, rfl⟩ : ∃ S : Finset (Fin m), T = S.map e.toEmbedding :=
    ⟨T.map e.symm.toEmbedding, by ext r; simp⟩
  simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, relabel_apply, symmDiff_map,
    Finset.mem_map_equiv, Equiv.symm_apply_apply, map_mul, apply_ite φ, ha, hb]
  rw [show φ (koszulSign S i) = _ from map_koszulSign φ.toRingHom S i]
  linear_combination ((if i ∈ S then φ (a i) else φ (b i)) * φ (v (symmDiff S {i}))) *
    orderSign_symmDiff (R := R') e S i

/-- Relabelling carries the differential of one Koszul factorization to that of the other. -/
lemma koszulDifferential_relabel (φ : R ≃ₐ[A] R') (e : Fin m ≃ Fin m') {a b : Fin m → R}
    {a' b' : Fin m' → R'} (ha : ∀ i, a' (e i) = φ (a i)) (hb : ∀ i, b' (e i) = φ (b i))
    (v : Finset (Fin m) → R) :
    koszulDifferential a' b' (relabel φ e v) = relabel φ e (koszulDifferential a b v) := by
  rw [koszulDifferential_eq_sum, koszulDifferential_eq_sum, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum]
  exact (e.sum_comp fun r => koszulTerm a' b' r (relabel φ e v)).symm.trans
    (Finset.sum_congr rfl fun i _ => koszulTerm_relabel φ e ha hb i v)

end Relabel

/-! ### Pairs of rows -/

namespace PairMap

variable {N N' K K' : ℕ} {R : Type*} [CommRing R]

lemma localSet_map {e : Fin (N * 2 + K) ≃ Fin (N' * 2 + K')} {σ : Fin N ≃ Fin N'}
    (he : ∀ c t, e (row c t) = row (σ c) t) (c : Fin N) (S : Finset (Fin (N * 2 + K))) :
    localSet (σ c) (S.map e.toEmbedding) = localSet c S := by
  ext t
  simp [mem_localSet, ← he]

lemma replaceSet_map {e : Fin (N * 2 + K) ≃ Fin (N' * 2 + K')} {σ : Fin N ≃ Fin N'}
    (he : ∀ c t, e (row c t) = row (σ c) t) (c : Fin N) (S : Finset (Fin (N * 2 + K)))
    (T : Finset (Fin 2)) :
    replaceSet (σ c) (S.map e.toEmbedding) T = (replaceSet c S T).map e.toEmbedding := by
  ext r
  obtain ⟨r, rfl⟩ := e.surjective r
  simp [mem_replaceSet, ← he]

/-- The sign of a reordering that keeps the pairs depends on one pair only through the number of
its rows in the set. -/
lemma orderSign_replaceSet {e : Fin (N * 2 + K) ≃ Fin (N' * 2 + K')} {σ : Fin N ≃ Fin N'}
    (he : ∀ c t, e (row c t) = row (σ c) t) (c : Fin N) (S : Finset (Fin (N * 2 + K)))
    (T : Finset (Fin 2)) :
    (orderSign e (replaceSet c S T) : R) = orderSign e (outerSet c S) *
      (laterSign (R := R) c S * laterSign (R := R) (σ c) (S.map e.toEmbedding)) ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp [outerSet]
  | @insert t T ht ih =>
    have h : replaceSet c S (insert t T) = insert (row c t) (replaceSet c S T) := by
      ext r
      simp only [Finset.mem_insert, mem_replaceSet, exists_eq_or_imp]
      tauto
    have hn : row c t ∉ replaceSet c S T := by simp [mem_replaceSet, row_inj, ht]
    rw [h, orderSign_insert e hn, koszulSign_row, he, koszulSign_row, localSet_map he,
      localSet_replaceSet, laterSign_replaceSet, ← replaceSet_map he, laterSign_replaceSet,
      Finset.card_insert_of_notMem ht, pow_succ, ih]
    linear_combination (orderSign e (outerSet c S) *
      (laterSign (R := R) c S * laterSign (R := R) (σ c) (S.map e.toEmbedding)) ^ T.card *
      laterSign (R := R) c S * laterSign (R := R) (σ c) (S.map e.toEmbedding)) *
      koszulSign_mul_self (R := R) T t

/-- A relabelling that keeps the pairs of rows carries the map at a pair to the map at its
image. -/
lemma map_relabel {A R' : Type*} [CommRing A] [CommRing R'] [Algebra A R] [Algebra A R']
    (φ : R ≃ₐ[A] R') {e : Fin (N * 2 + K) ≃ Fin (N' * 2 + K')} {σ : Fin N ≃ Fin N'}
    (he : ∀ c t, e (row c t) = row (σ c) t) (c : Fin N)
    {U : Fin 2 → Matrix (Fin 2) (Fin 2) R} {U' : Fin 2 → Matrix (Fin 2) (Fin 2) R'}
    (hU : ∀ p, U' p = (U p).map φ) (v : Finset (Fin (N * 2 + K)) → R) :
    map (σ c) U' (relabel φ e v) = relabel φ e (map c U v) := by
  funext T
  obtain ⟨S, rfl⟩ : ∃ S : Finset (Fin (N * 2 + K)), T = S.map e.toEmbedding :=
    ⟨T.map e.symm.toEmbedding, by ext r; simp⟩
  rw [relabel_apply, map_apply, map_apply, map_sum, Finset.mul_sum, localSet_map he]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [replaceSet_map he, relabel_apply, map_mul]
  by_cases hpar : (localIndex (localSet c S)).1 = (localIndex T).1
  · have hsign : (orderSign e (replaceSet c S T) : R') = orderSign e S := by
      conv_rhs => rw [← replaceSet_localSet c S]
      rw [orderSign_replaceSet he, orderSign_replaceSet he]
      congr 1
      have key : ∀ A B : Finset (Fin 2), (localIndex A).1 = (localIndex B).1 →
          A.card % 2 = B.card % 2 := by decide
      obtain ⟨x, hx⟩ : ∃ x : R', laterSign (R := R') c S *
          laterSign (R := R') (σ c) (S.map e.toEmbedding) = x := ⟨_, rfl⟩
      have hxx : x * x = 1 := by
        rw [← hx, laterSign, laterSign, mul_mul_mul_comm, ← mul_pow, ← mul_pow]
        simp
      rw [hx, pow_eq_pow_mod T.card (by rw [sq, hxx] : x ^ 2 = 1),
        pow_eq_pow_mod (localSet c S).card (by rw [sq, hxx] : x ^ 2 = 1), key _ _ hpar]
    have hentry : localEntry U' (localSet c S) T = φ (localEntry U (localSet c S) T) := by
      simp [localEntry, hpar, hU]
    rw [hsign, hentry]
    ring
  · simp [localEntry, hpar]

end PairMap

/-! ### The isomorphism of factorizations -/

section Factorization

open MvPolynomial

variable {ι ι' σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ} {m m' : ℕ}

/-- The basis vectors of two Koszul factorizations that relabelling matches. -/
def relabelIndex (f : ι ≃ ι') (e : Fin m ≃ Fin m') :
    (Σ _ : Finset (Fin m), ι →₀ ℕ) ≃ (Σ _ : Finset (Fin m'), ι' →₀ ℕ) :=
  Equiv.sigmaCongr e.finsetCongr fun _ => (Finsupp.domCongr f).toEquiv

/-- The sign of the reordering as a unit. -/
def orderUnit (e : Fin m ≃ Fin m') (S : Finset (Fin m)) : ℤˣ :=
  (isUnit_orderSign (R := ℤ) e S).unit

lemma relabel_basis (f : ι ≃ ι') (e : Fin m ≃ Fin m') (x : Σ _ : Finset (Fin m), ι →₀ ℕ) :
    relabel (renameEquiv (MvPolynomial σ ℚ) f) e
        ((Pi.basis fun _ => basisMonomials ι (MvPolynomial σ ℚ)) x) =
      (orderUnit e x.1 : ℤ) •
        (Pi.basis fun _ => basisMonomials ι' (MvPolynomial σ ℚ)) (relabelIndex f e x) := by
  obtain ⟨S, a⟩ := x
  rw [Pi.basis_apply, Pi.basis_apply, coe_basisMonomials, coe_basisMonomials, relabel_single,
    orderUnit, IsUnit.unit_spec]
  simp [relabelIndex, rename_monomial, Equiv.sigmaCongr, Equiv.sigmaCongrLeft,
    Finsupp.equivMapDomain_eq_mapDomain]

/-- A bijection of the rows and a renaming of the internal variables that carry the columns and
the degrees of one Koszul factorization to those of another give an isomorphism between their
shifts. -/
def koszulRelabelIso (f : ι ≃ ι') (e : Fin m ≃ Fin m')
    {a b : Fin m → MvPolynomial ι (MvPolynomial σ ℚ)}
    {a' b' : Fin m' → MvPolynomial ι' (MvPolynomial σ ℚ)} {deg : Fin m → ℤ} {deg' : Fin m' → ℤ}
    {offset offset' : ℤ} {hw : ∑ i, a i * b i = C w} {hw' : ∑ i, a' i * b' i = C w}
    {ha : ∀ i, HasTotalDegree (a i) (n + 1 - deg i)}
    {hb : ∀ i, HasTotalDegree (b i) (n + 1 + deg i)}
    {ha' : ∀ i, HasTotalDegree (a' i) (n + 1 - deg' i)}
    {hb' : ∀ i, HasTotalDegree (b' i) (n + 1 + deg' i)}
    (hea : ∀ i, a' (e i) = rename f (a i)) (heb : ∀ i, b' (e i) = rename f (b i))
    (hdeg : ∀ i, deg' (e i) = deg i) {p p' : ZMod 2} {q q' : ℤ} (hp : p' = p)
    (hq : offset' + q' = offset + q) :
    (koszulFactorization a b deg offset hw ha hb).shift p q ≅
      (koszulFactorization a' b' deg' offset' hw' ha' hb').shift p' q' :=
  MatrixFactorization.isoOfBasis
    (M := (koszulFactorization a b deg offset hw ha hb).shift p q)
    (N := (koszulFactorization a' b' deg' offset' hw' ha' hb').shift p' q')
    (relabel (renameEquiv (MvPolynomial σ ℚ) f) e) (relabelIndex f e)
    (fun x => orderUnit e x.1) (relabel_basis f e)
    (fun ⟨S, c⟩ => by
      show ((S.map e.toEmbedding).card : ZMod 2) + p' = S.card + p
      rw [Finset.card_map, hp])
    (fun ⟨S, c⟩ => by
      show offset' + ∑ i ∈ S.map e.toEmbedding, deg' i +
          2 * (((Finsupp.domCongr f c).degree : ℕ) : ℤ) + q' =
        offset + ∑ i ∈ S, deg i + 2 * (c.degree : ℤ) + q
      have hc : (Finsupp.domCongr f c).degree = c.degree := by
        simp [Finsupp.degree_mapDomain, Finsupp.equivMapDomain_eq_mapDomain]
      simp only [Finset.sum_map, Equiv.coe_toEmbedding, hdeg, hc]
      linear_combination hq)
    (by
      subst hp
      refine LinearMap.ext fun v => ?_
      have h := koszulDifferential_relabel (A := MvPolynomial σ ℚ)
        (renameEquiv (MvPolynomial σ ℚ) f) e hea heb v
      simp only [MatrixFactorization.shift_differential]
      split
      · exact h
      · exact (congrArg Neg.neg h).trans (map_neg _ _).symm)

end Factorization

end Canon.LinkHomology.KhovanovRozansky
