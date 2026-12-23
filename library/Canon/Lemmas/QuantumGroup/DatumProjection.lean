/-
The map of quantum groups onto that of some of the components of a lattice datum.
-/
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Lemmas.QuantumGroup.RestrictedRelations

/-!
# Projections of lattice data

A projection of lattice data keeps some vertices of the Dynkin diagram and forgets the others. It
induces a map of quantum groups that kills the generators of the forgotten vertices.

## Main definitions

* `QuantumGroup.DatumProjection`: the projections.
* `QuantumGroup.RestrictedUq.mapProjection`: the map of the restricted quantum groups, with its
  values on the generators.
-/

noncomputable section

open scoped TensorProduct

namespace QuantumGroup

variable {I J : Type*} {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ'] {C : CartanDatum I}
  {D : CartanDatum J}

/-- A map of lattice data that keeps some vertices of the Dynkin diagram and sends the simple roots
of the others to zero. -/
structure DatumProjection (R : LatticeDatum C Λ) (R' : LatticeDatum D Λ') where
  /-- The vertices that are kept. -/
  index : I → Option J
  /-- The map of lattices. -/
  lattice : Λ →+ Λ'
  index_inj : ∀ {i i' j}, index i = some j → index i' = some j → i = i'
  d_eq : ∀ {i j}, index i = some j → C.d i = D.d j
  cartan_eq : ∀ {i i' j j'}, index i = some j → index i' = some j' →
    C.cartan i i' = D.cartan j j'
  root_eq : ∀ {i j}, index i = some j → lattice (R.root i) = R'.root j
  root_eq_zero : ∀ {i}, index i = none → lattice (R.root i) = 0
  pairing_eq : ∀ {i j}, index i = some j → ∀ μ, R'.pairing j (lattice μ) = R.pairing i μ

variable {R : LatticeDatum C Λ} {R' : LatticeDatum D Λ'} (P : DatumProjection R R')

/-- The quantum Serre expression vanishes if one of its two elements is zero. -/
theorem qSerre_eq_zero {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (v : kˣ) {n : ℕ}
    (hn : n ≠ 0) {x y : A} (h : x = 0 ∨ y = 0) : qSerre k v n x y = 0 :=
  Finset.sum_eq_zero fun l _ => by
    obtain rfl | rfl := h
    · rcases eq_or_ne l 0 with rfl | hl
      · simp [zero_pow hn]
      · simp [zero_pow hl]
    · simp

namespace Uq

variable {k : Type*} [Field k] (q : kˣ)

/-- The image of the generator of a vertex. -/
def projGen (x : J → Uq k q R') (i : I) : Uq k q R' := (P.index i).elim 0 x

variable {q}

theorem projGen_some {x : J → Uq k q R'} {i : I} {j : J} (h : P.index i = some j) :
    projGen P q x i = x j := by
  rw [projGen, h, Option.elim_some]

theorem projGen_none {x : J → Uq k q R'} {i : I} (h : P.index i = none) :
    projGen P q x i = 0 := by
  rw [projGen, h, Option.elim_none]

variable (q)

theorem serreExp_ne_zero {i i' : I} (h : i ≠ i') : C.serreExp i i' ≠ 0 := by
  have := C.cartan_nonpos i i' h
  rw [CartanDatum.serreExp]
  omega

/-- A Serre relation of the images. -/
theorem qSerre_projGen {x : J → Uq k q R'}
    (hx : ∀ {j j'}, j ≠ j' → qSerre k (q ^ D.d j) (D.serreExp j j') (x j) (x j') = 0) {i i' : I}
    (h : i ≠ i') :
    qSerre k (q ^ C.d i) (C.serreExp i i') (projGen P q x i) (projGen P q x i') = 0 := by
  rcases hi : P.index i with _ | j
  · exact qSerre_eq_zero _ (serreExp_ne_zero h) (.inl (projGen_none P hi))
  rcases hi' : P.index i' with _ | j'
  · exact qSerre_eq_zero _ (serreExp_ne_zero h) (.inr (projGen_none P hi'))
  have hj : j ≠ j' := fun e => h (P.index_inj hi (e ▸ hi'))
  rw [projGen_some P hi, projGen_some P hi', P.d_eq hi, CartanDatum.serreExp, P.cartan_eq hi hi']
  exact hx hj

/-- The map of quantum groups of a projection. -/
def mapProjection : Uq k q R →ₐ[k] Uq k q R' :=
  lift (projGen P q (E k q R')) (projGen P q (F k q R')) (fun μ => K k q R' (P.lattice μ))
    (by rw [map_zero, K_zero])
    (fun μ ν => by rw [K_mul_K, map_add])
    (fun μ i => by
      rcases h : P.index i with _ | j
      · simp [projGen_none P h]
      · rw [projGen_some P h, K_mul_E, P.pairing_eq h])
    (fun μ i => by
      rcases h : P.index i with _ | j
      · simp [projGen_none P h]
      · rw [projGen_some P h, K_mul_F, P.pairing_eq h])
    (fun i => by
      rcases h : P.index i with _ | j
      · simp [projGen_none P h, P.root_eq_zero h]
      · rw [projGen_some P h, projGen_some P h, E_mul_F_sub, map_neg, P.root_eq h, P.d_eq h])
    (fun i i' h => by
      rcases hi : P.index i with _ | j
      · simp [projGen_none P hi]
      rcases hi' : P.index i' with _ | j'
      · simp [projGen_none P hi']
      rw [projGen_some P hi, projGen_some P hi']
      exact E_mul_F_comm fun e => h (P.index_inj hi (e ▸ hi')))
    (fun _ _ h => qSerre_projGen P q qSerre_E h)
    fun _ _ h => qSerre_projGen P q qSerre_F h

@[simp]
theorem mapProjection_E (i : I) :
    mapProjection P q (E k q R i) = projGen P q (E k q R') i :=
  lift_E ..

@[simp]
theorem mapProjection_F (i : I) :
    mapProjection P q (F k q R i) = projGen P q (F k q R') i :=
  lift_F ..

@[simp]
theorem mapProjection_K (μ : Λ) : mapProjection P q (K k q R μ) = K k q R' (P.lattice μ) :=
  lift_K ..

/-- A divided power of the image of a generator. -/
theorem dividedPower_projGen (x : J → Uq k q R') (i : I) (n : ℕ) :
    dividedPowerB (q ^ C.d i) (projGen P q x i) n =
      (P.index i).elim (if n = 0 then 1 else 0) fun j => dividedPowerB (q ^ D.d j) (x j) n := by
  rcases h : P.index i with _ | j
  · rw [projGen_none P h, Option.elim_none]
    rcases n with _ | n
    · simp
    · simp [dividedPowerB]
  · rw [projGen_some P h, P.d_eq h, Option.elim_some]

/-- The map carries Lusztig's integral form into Lusztig's integral form. -/
theorem mapProjection_mem_lusztigForm {x : Uq (RatFunc ℚ) (genericParameter ℚ) R}
    (hx : x ∈ lusztigForm ℤ ℚ R) :
    mapProjection P (genericParameter ℚ) x ∈ lusztigForm ℤ ℚ R' := by
  have hgen : ∀ (x : J → Uq (RatFunc ℚ) (genericParameter ℚ) R') (i : I) (n : ℕ),
      (∀ j, dividedPowerB (genericParameter ℚ ^ D.d j) (x j) n ∈ lusztigForm ℤ ℚ R') →
      dividedPowerB (genericParameter ℚ ^ C.d i) (projGen P _ x i) n ∈ lusztigForm ℤ ℚ R' := by
    intro x i n hx
    rw [dividedPower_projGen]
    rcases P.index i with _ | j
    · rw [Option.elim_none]
      split_ifs
      exacts [one_mem _, zero_mem _]
    · exact hx j
  change x ∈ lusztigFormOver _ _ _ at hx
  unfold lusztigFormOver at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with (⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩
    · rw [map_dividedPower, mapProjection_E]
      exact hgen _ i n fun j => Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, n, rfl⟩))
    · rw [map_dividedPower, mapProjection_F]
      exact hgen _ i n fun j => Algebra.subset_adjoin (Or.inl (Or.inr ⟨_, n, rfl⟩))
    · rw [mapProjection_K]
      exact Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)
  | algebraMap a =>
    rw [Algebra.algebraMap_eq_smul_one]
    change mapProjection P (genericParameter ℚ) ((a : RatFunc ℚ) • 1) ∈ _
    rw [map_smul, map_one]
    exact Subalgebra.smul_mem _ (one_mem _) a
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz

/-- The map between Lusztig's integral forms. -/
def lusztigFormMapProjection :
    lusztigForm ℤ ℚ R →ₐ[laurentSubalgebra ℤ ℚ] lusztigForm ℤ ℚ R' where
  toFun x := ⟨mapProjection P (genericParameter ℚ) x.1, mapProjection_mem_lusztigForm P x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.1 y.1)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  commutes' a := Subtype.ext (by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change mapProjection P (genericParameter ℚ) ((a : RatFunc ℚ) • 1) = (a : RatFunc ℚ) • 1
    rw [map_smul, map_one])

end Uq

namespace RestrictedUq

variable (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The map of restricted quantum groups of a projection, as a map of algebras. -/
def mapProjectionAlgHom : RestrictedUq R B ζ →ₐ[B] RestrictedUq R' B ζ :=
  letI := specializationAlgebra B ζ
  Algebra.TensorProduct.map (AlgHom.id B B) (Uq.lusztigFormMapProjection P)

variable {B ζ}

theorem mapProjectionAlgHom_ofLusztigForm (x : Uq.lusztigForm ℤ ℚ R)
    {y : Uq.lusztigForm ℤ ℚ R'} (h : Uq.mapProjection P (genericParameter ℚ) x.1 = y.1) :
    mapProjectionAlgHom P B ζ (ofLusztigForm R B ζ x) = ofLusztigForm R' B ζ y :=
  congrArg (ofLusztigForm R' B ζ) (Subtype.ext h)

theorem mapProjectionAlgHom_E (i : I) (n : ℕ) :
    mapProjectionAlgHom P B ζ (E R B ζ i n) =
      (P.index i).elim (if n = 0 then 1 else 0) fun j => E R' B ζ j n := by
  have h0 := (map_dividedPower _ _ (Uq.mapProjection P (genericParameter ℚ)) n).trans
    ((congrArg (dividedPowerB _ · n) (Uq.mapProjection_E P _ i)).trans
      (Uq.dividedPower_projGen P _ _ i n))
  rcases h : P.index i with _ | j
  · rw [h, Option.elim_none] at h0
    rw [Option.elim_none]
    split_ifs with hn
    · rw [if_pos hn] at h0
      exact (mapProjectionAlgHom_ofLusztigForm P _ (y := 1) h0).trans (map_one _)
    · rw [if_neg hn] at h0
      exact (mapProjectionAlgHom_ofLusztigForm P _ (y := 0) h0).trans (map_zero _)
  · rw [h, Option.elim_some] at h0
    exact mapProjectionAlgHom_ofLusztigForm P _ (y := ⟨_, _⟩) h0

theorem mapProjectionAlgHom_F (i : I) (n : ℕ) :
    mapProjectionAlgHom P B ζ (F R B ζ i n) =
      (P.index i).elim (if n = 0 then 1 else 0) fun j => F R' B ζ j n := by
  have h0 := (map_dividedPower _ _ (Uq.mapProjection P (genericParameter ℚ)) n).trans
    ((congrArg (dividedPowerB _ · n) (Uq.mapProjection_F P _ i)).trans
      (Uq.dividedPower_projGen P _ _ i n))
  rcases h : P.index i with _ | j
  · rw [h, Option.elim_none] at h0
    rw [Option.elim_none]
    split_ifs with hn
    · rw [if_pos hn] at h0
      exact (mapProjectionAlgHom_ofLusztigForm P _ (y := 1) h0).trans (map_one _)
    · rw [if_neg hn] at h0
      exact (mapProjectionAlgHom_ofLusztigForm P _ (y := 0) h0).trans (map_zero _)
  · rw [h, Option.elim_some] at h0
    exact mapProjectionAlgHom_ofLusztigForm P _ (y := ⟨_, _⟩) h0

theorem mapProjectionAlgHom_K (μ : Λ) :
    mapProjectionAlgHom P B ζ (K R B ζ μ) = K R' B ζ (P.lattice μ) :=
  mapProjectionAlgHom_ofLusztigForm P _ (y := ⟨_, _⟩) (Uq.mapProjection_K P _ μ)

variable [Algebra ℚ B]

variable (B ζ) in
/-- The map of restricted quantum groups of a projection. -/
def mapProjection : RestrictedUq R B ζ →ₐc[B] RestrictedUq R' B ζ :=
  BialgHom.ofAlgHom (mapProjectionAlgHom P B ζ)
    (algHom_ext _ _ _
      (fun i n => by
        rcases h : P.index i with _ | j <;> rcases n with _ | n <;>
          simp [mapProjectionAlgHom_E, h, counit_E])
      (fun i n => by
        rcases h : P.index i with _ | j <;> rcases n with _ | n <;>
          simp [mapProjectionAlgHom_F, h, counit_F])
      fun μ => by simp [mapProjectionAlgHom_K])
    (algHom_ext _ _ _
      (fun i n => by
        rcases h : P.index i with _ | j
        · rcases n with _ | n
          · simp [mapProjectionAlgHom_E, h, comul_E]
            rfl
          · simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_E, map_sum, map_smul,
              Algebra.TensorProduct.map_tmul, map_mul, mapProjectionAlgHom_E, h, Option.elim_none,
              if_neg n.succ_ne_zero, map_zero]
            refine Finset.sum_eq_zero fun s _ => ?_
            rcases s with _ | s <;> simp
        · simp [mapProjectionAlgHom_E, mapProjectionAlgHom_K, h, comul_E, P.d_eq h, P.root_eq h])
      (fun i n => by
        rcases h : P.index i with _ | j
        · rcases n with _ | n
          · simp [mapProjectionAlgHom_F, h, comul_F]
            rfl
          · simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_F, map_sum, map_smul,
              Algebra.TensorProduct.map_tmul, map_mul, mapProjectionAlgHom_F, h, Option.elim_none,
              if_neg n.succ_ne_zero, map_zero]
            refine Finset.sum_eq_zero fun s _ => ?_
            rcases s with _ | s <;> simp
        · simp [mapProjectionAlgHom_F, mapProjectionAlgHom_K, h, comul_F, P.d_eq h, P.root_eq h])
      fun μ => by simp [mapProjectionAlgHom_K])

theorem mapProjection_E (i : I) (n : ℕ) :
    mapProjection P B ζ (E R B ζ i n) =
      (P.index i).elim (if n = 0 then 1 else 0) fun j => E R' B ζ j n :=
  mapProjectionAlgHom_E P i n

theorem mapProjection_F (i : I) (n : ℕ) :
    mapProjection P B ζ (F R B ζ i n) =
      (P.index i).elim (if n = 0 then 1 else 0) fun j => F R' B ζ j n :=
  mapProjectionAlgHom_F P i n

theorem mapProjection_K (μ : Λ) : mapProjection P B ζ (K R B ζ μ) = K R' B ζ (P.lattice μ) :=
  mapProjectionAlgHom_K P μ

theorem mapProjection_kBinomial (i : I) (c : ℤ) (t : ℕ) :
    mapProjection P B ζ (kBinomial R B ζ i c t) =
      (P.index i).elim (qBinomialInt (ζ ^ C.d i) c t • 1) fun j => kBinomial R' B ζ j c t := by
  have h0 : Uq.mapProjection P (genericParameter ℚ) (kBinom (genericParameter ℚ ^ C.d i)
      (Uq.K _ _ R (R.root i)) (Uq.K _ _ R (-R.root i)) c t) =
        kBinom (genericParameter ℚ ^ C.d i) (Uq.K _ _ R' (P.lattice (R.root i)))
          (Uq.K _ _ R' (-P.lattice (R.root i))) c t := by
    rw [map_kBinom, Uq.mapProjection_K, Uq.mapProjection_K, map_neg]
  rcases h : P.index i with _ | j
  · rw [Option.elim_none]
    have hv : ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d i) ^ n ≠ 1 :=
      Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne'
    obtain ⟨b, hb⟩ : ∃ b : B, mapProjection P B ζ (kBinomial R B ζ i c t) = b • 1 := by
      refine ⟨_, (mapProjectionAlgHom_ofLusztigForm P _
        (y := qBinomialInt (parameterUnit ^ C.d i) c t • 1) (h0.trans ?_)).trans
          ((ofLusztigForm_smul ..).trans (by rw [map_one]))⟩
      have h1 := map_kBinom (Algebra.ofId (RatFunc ℚ) (Uq _ (genericParameter ℚ) R'))
        (genericParameter ℚ ^ C.d i) 1 1 c t
      rw [map_one, kBinom_one_one hv] at h1
      have h2 := map_qBinomialInt (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ))
        (parameterUnit ^ C.d i) c t
      rw [map_pow, parameterUnit, map_unitOfMem] at h2
      rw [P.root_eq_zero h, neg_zero, Uq.K_zero, ← h1, ← h2, Algebra.ofId_apply,
        Algebra.algebraMap_eq_smul_one]
      rfl
    have h1 := congrArg (Coalgebra.counit (R := B)) hb
    rw [CoalgHomClass.counit_comp_apply, counit_kBinomial, map_smul, Bialgebra.counit_one,
      smul_eq_mul, mul_one] at h1
    rw [hb, h1]
  · exact mapProjectionAlgHom_ofLusztigForm P _ (y := ⟨_, _⟩)
      (h0.trans (by rw [P.root_eq h, P.d_eq h]))

end RestrictedUq

end QuantumGroup

end
