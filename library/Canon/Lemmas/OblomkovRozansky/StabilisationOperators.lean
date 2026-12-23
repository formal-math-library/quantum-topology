/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CharacterTwist
import Canon.Lemmas.OblomkovRozansky.InvariantExactness

/-!
# Operators on a module with a diagonal action

For characters of `G × T^ℓ × T_sc` indexed by a finite set `κ` the space `κ → ℂ` is a rational
representation of `G × B^ℓ × T_sc` on which the unipotent radicals act trivially.  Fields on it
are given by their entries, and the Chevalley–Eilenberg differential acts coordinate by
coordinate.

## Main definitions

* `MatrixFactorization.strongProj`: the projection `G × B^ℓ × T_sc → G × T^ℓ × T_sc`.
* `MatrixFactorization.diagRep`, `MatrixFactorization.diagSign`: the representation and parity.
* `MatrixFactorization.BorelSpace.entry`: the entries of a field.
-/

noncomputable section

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {κ : Type} [Fintype κ]
  [DecidableEq κ]

/-- The projection of `G × B^ℓ × T_sc` on `G × T^ℓ × T_sc` by the diagonals. -/
def strongProj (G : Type) [Group G] (n ℓ : ℕ) : EquivGroup G n ℓ →* StrongGroup G n ℓ :=
  (MonoidHom.fst _ _).prod ((MonoidHom.mk' (fun h k i => copyEntry G k i h)
    fun a b => funext fun k => funext fun i => map_mul (copyEntry G k i) a b).prod
      ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))

theorem strongProj_apply (h : EquivGroup G n ℓ) :
    strongProj G n ℓ h = (h.1, fun k i => copyEntry G k i h, h.2.2) :=
  rfl

theorem strongProj_strongIncl (s : StrongGroup G n ℓ) :
    strongProj G n ℓ (strongIncl G n ℓ s) = s := by
  refine Prod.ext rfl (Prod.ext (funext fun k => funext fun i => ?_) rfl)
  exact copyEntry_strongIncl k i s

theorem strongProj_rootSubgroup (a : Root n ℓ) (t : ℂ) :
    strongProj G n ℓ (rootSubgroup a t) = 1 := by
  refine Prod.ext rfl (Prod.ext (funext fun k => funext fun i => ?_) rfl)
  exact copyEntry_rootSubgroup k i a t

/-- The representation on `κ → ℂ` by characters of the diagonals. -/
def diagRep (ψ : κ → StrongGroup G n ℓ →* ℂˣ) :
    Representation ℂ (EquivGroup G n ℓ) (κ → ℂ) where
  toFun h := LinearMap.pi fun A => (ψ A (strongProj G n ℓ h) : ℂ) • LinearMap.proj A
  map_one' := by
    refine LinearMap.ext fun v => funext fun A => ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun v => funext fun A => ?_
    simp [mul_assoc]

variable {ψ : κ → StrongGroup G n ℓ →* ℂˣ}

omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem diagRep_apply (h : EquivGroup G n ℓ) (v : κ → ℂ) (A : κ) :
    diagRep ψ h v A = (ψ A (strongProj G n ℓ h) : ℂ) * v A :=
  rfl

omit [Fintype κ] [DecidableEq κ] in
theorem diagRep_rootSubgroup (a : Root n ℓ) (t : ℂ) (v : κ → ℂ) :
    diagRep ψ (rootSubgroup (G := G) a t) v = v := by
  funext A
  simp [strongProj_rootSubgroup]

theorem isRationalRep_diagRep
    (hψ : ∀ A, (fun h => (ψ A (strongProj G n ℓ h) : ℂ)) ∈ equivGroupRing R₀ n ℓ) :
    IsRationalRep R₀ (diagRep ψ) := fun v => by
  have e : (fun h => diagRep ψ h v) = ∑ A, fun h =>
      ((ψ A (strongProj G n ℓ h) : ℂ) * v A) • (Pi.single A 1 : κ → ℂ) := by
    funext h B
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  refine Submodule.sum_mem _ fun A _ => smul_vec_mem_regularMaps ?_ _
  exact mul_mem (hψ A) (Subalgebra.algebraMap_mem _ (v A))

/-- The parity of `κ → ℂ` by the parities of the coordinates. -/
def diagSign (q : κ → ℕ) : (κ → ℂ) →ₗ[ℂ] κ → ℂ :=
  LinearMap.pi fun A => (-1 : ℂ) ^ q A • LinearMap.proj A

variable {q : κ → ℕ}

omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem diagSign_apply (v : κ → ℂ) (A : κ) :
    diagSign q v A = (-1 : ℂ) ^ q A * v A :=
  rfl

omit [Fintype κ] [DecidableEq κ] in
theorem diagSign_diagSign (v : κ → ℂ) : diagSign q (diagSign q v) = v := by
  funext A
  simp [← mul_assoc, ← mul_pow]

omit [Fintype κ] [DecidableEq κ] in
theorem diagSign_diagRep (h : EquivGroup G n ℓ) (v : κ → ℂ) :
    diagSign q (diagRep ψ h v) = diagRep ψ h (diagSign q v) := by
  funext A
  simp [mul_left_comm]

omit [Fintype κ] in
theorem diagSign_single (A : κ) :
    diagSign q (Pi.single A 1) = (-1 : ℂ) ^ q A • (Pi.single A 1 : κ → ℂ) := by
  funext B
  by_cases h : B = A
  · subst h
    simp
  · simp [h]

omit [Fintype κ] in
theorem diagRep_single (h : EquivGroup G n ℓ) (A : κ) :
    diagRep ψ h (Pi.single A 1) = (ψ A (strongProj G n ℓ h) : ℂ) • (Pi.single A 1 : κ → ℂ) := by
  funext B
  by_cases hB : B = A
  · subst hB
    simp
  · simp [hB]

omit [DecidableEq κ] in
/-- A vector as a combination of the coordinate vectors. -/
theorem map_eq_sum_apply {M : Type*} [AddCommGroup M] [Module ℂ M] [DecidableEq κ]
    (L : (κ → ℂ) →ₗ[ℂ] M) (v : κ → ℂ) : L v = ∑ A, v A • L (Pi.single A 1) := by
  have h := (Pi.basisFun ℂ κ).sum_repr v
  simp only [Pi.basisFun_repr, Pi.basisFun_apply] at h
  conv_lhs => rw [← h]
  simp

namespace BorelSpace

variable {S : BorelSpace G R₀ n ℓ}

/-- An entry of a field. -/
def entry (f : S.Field (κ → ℂ) (κ → ℂ)) (T : Finset (Root n ℓ)) (A B : κ) : S.Point → ℂ :=
  fun z => f T z (Pi.single A 1) B

/-- The field with given entries. -/
def fieldOfEntries (c : Finset (Root n ℓ) → κ → κ → S.Point → ℂ) : S.Field (κ → ℂ) (κ → ℂ) :=
  fun T z => LinearMap.pi fun B => ∑ A, c T A B z • LinearMap.proj A

theorem entry_fieldOfEntries (c : Finset (Root n ℓ) → κ → κ → S.Point → ℂ)
    (T : Finset (Root n ℓ)) (A B : κ) : entry (fieldOfEntries c) T A B = c T A B := by
  funext z
  simp [entry, fieldOfEntries, Pi.single_apply]

theorem apply_eq_sum_entry (f : S.Field (κ → ℂ) (κ → ℂ)) (T : Finset (Root n ℓ)) (z : S.Point)
    (v : κ → ℂ) (B : κ) : f T z v B = ∑ A, v A * entry f T A B z := by
  rw [map_eq_sum_apply (f T z) v, Finset.sum_apply]
  rfl

theorem regular_of_entry {f : S.Field (κ → ℂ) (κ → ℂ)} (h : ∀ T A B, entry f T A B ∈ S.ring)
    (T : Finset (Root n ℓ)) (w : κ → ℂ) :
    (fun z => f T z w) ∈ regularMaps S.ring (κ → ℂ) := by
  have e : (fun z => f T z w) = ∑ B : κ, fun z =>
      (∑ A, w A * entry f T A B z) • (Pi.single B 1 : κ → ℂ) := by
    funext z C
    simp [Finset.sum_apply, Pi.single_apply, apply_eq_sum_entry f T z w]
  rw [e]
  refine Submodule.sum_mem _ fun B _ => smul_vec_mem_regularMaps ?_ _
  have : (fun z => ∑ A, w A * entry f T A B z) = ∑ A, w A • entry f T A B := by
    funext z
    simp [Finset.sum_apply]
  rw [this]
  exact Subalgebra.sum_mem _ fun A _ => Subalgebra.smul_mem _ (h T A B) _

/-- A field is homogeneous when its entries are semi-invariant with the characters of the
coordinates and vanish off the parity. -/
theorem isHomogeneous_of_entry {p : ℤ} {f : S.Field (κ → ℂ) (κ → ℂ)}
    (hmem : ∀ T A B, entry f T A B ∈ S.ring)
    (hw : ∀ T A B, ∀ (s : StrongGroup G n ℓ) z,
      entry f T A B (strongIncl G n ℓ s • z) * (ψ A s : ℂ) =
        (monomialWeight G T s : ℂ) * (s.2.2.2 : ℂ) ^ p * (ψ B s : ℂ) * entry f T A B z)
    (hpar : ∀ T A B, (-1 : ℂ) ^ q B ≠ (-1 : ℂ) ^ (p + T.card) * (-1) ^ q A →
      entry f T A B = 0) :
    S.IsHomogeneous (diagRep ψ) (diagSign q) (diagRep ψ) (diagSign q) p f where
  regular := regular_of_entry hmem
  parity T z w := by
    funext B
    simp only [diagSign_apply, Pi.smul_apply, smul_eq_mul, apply_eq_sum_entry f T z,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases h : (-1 : ℂ) ^ q B = (-1 : ℂ) ^ (p + T.card) * (-1) ^ q A
    · rw [h]
      ring
    · simp [hpar T A B h]
  equivariant s T z w := by
    funext B
    simp only [diagRep_apply, Pi.smul_apply, smul_eq_mul, apply_eq_sum_entry f T,
      strongProj_strongIncl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    linear_combination w A * hw T A B s z

omit [Fintype κ] in
/-- The entries of a homogeneous field are regular. -/
theorem IsHomogeneous.entry_mem {p : ℤ} {f : S.Field (κ → ℂ) (κ → ℂ)}
    (hf : S.IsHomogeneous (diagRep ψ) (diagSign q) (diagRep ψ) (diagSign q) p f)
    (T : Finset (Root n ℓ)) (A B : κ) : entry f T A B ∈ S.ring :=
  regularMaps_complex.1
    (linearMap_comp_mem_regularMaps (LinearMap.proj B) (hf.regular T (Pi.single A 1)))

omit [Fintype κ] in
/-- The entries of a homogeneous field are semi-invariant. -/
theorem IsHomogeneous.entry_smul {p : ℤ} {f : S.Field (κ → ℂ) (κ → ℂ)}
    (hf : S.IsHomogeneous (diagRep ψ) (diagSign q) (diagRep ψ) (diagSign q) p f)
    (T : Finset (Root n ℓ)) (A B : κ) (s : StrongGroup G n ℓ) (z : S.Point) :
    entry f T A B (strongIncl G n ℓ s • z) * (ψ A s : ℂ) =
      (monomialWeight G T s : ℂ) * (s.2.2.2 : ℂ) ^ p * (ψ B s : ℂ) * entry f T A B z := by
  have h := congrFun (hf.equivariant s T z (Pi.single A 1)) B
  rw [diagRep_single, map_smul] at h
  simp only [Pi.smul_apply, smul_eq_mul, diagRep_apply, strongProj_strongIncl] at h
  simp only [entry]
  linear_combination h

omit [Fintype κ] in
/-- The entries of a homogeneous field vanish off the parity. -/
theorem IsHomogeneous.entry_eq_zero {p : ℤ} {f : S.Field (κ → ℂ) (κ → ℂ)}
    (hf : S.IsHomogeneous (diagRep ψ) (diagSign q) (diagRep ψ) (diagSign q) p f)
    (T : Finset (Root n ℓ)) (A B : κ)
    (h : (-1 : ℂ) ^ q B ≠ (-1 : ℂ) ^ (p + T.card) * (-1) ^ q A) : entry f T A B = 0 := by
  funext z
  have e := congrFun (hf.parity T z (Pi.single A 1)) B
  rw [diagSign_single, map_smul] at e
  simp only [diagSign_apply, Pi.smul_apply, smul_eq_mul] at e
  refine (mul_eq_zero.1 (?_ : ((-1 : ℂ) ^ q B - (-1 : ℂ) ^ (p + T.card) * (-1) ^ q A) *
    entry f T A B z = 0)).resolve_left (sub_ne_zero.2 h)
  simp only [entry]
  linear_combination e

omit [Fintype κ] [DecidableEq κ] in
/-- The Lie algebra acts coordinate by coordinate. -/
theorem lie_diagRep (a : Root n ℓ) {f : S.Point → κ → ℂ} (hf : f ∈ regularMaps S.ring (κ → ℂ))
    (z : S.Point) (B : κ) :
    S.lie (diagRep ψ) a f z B =
      S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) a (fun y => f y B) z := by
  have h₁ : S.lie (diagRep ψ) a f =
      S.lie (1 : Representation ℂ (EquivGroup G n ℓ) (κ → ℂ)) a f := by
    unfold lie
    congr 1
    funext t y
    simp [diagRep_rootSubgroup]
  have h₂ : IsRationalRep R₀ (1 : Representation ℂ (EquivGroup G n ℓ) (κ → ℂ)) := fun v => by
    simpa using const_mem_regularMaps v
  have h₃ := lie_linearMap (S := S) (ρ' := (1 : Representation ℂ (EquivGroup G n ℓ) ℂ)) h₂
    (LinearMap.proj B) (fun h v => by simp) a hf
  rw [h₁]
  exact (congrFun h₃ z).symm

variable (S)

/-- The cochains whose coordinates of weight below `j` vanish. -/
def AtLeast (deg : κ → ℕ) (j : ℕ) (m : Finset (Root n ℓ) → S.Point → κ → ℂ) : Prop :=
  ∀ T z B, deg B < j → m T z B = 0

variable {S}

omit [Fintype κ] [DecidableEq κ] in
/-- The Chevalley–Eilenberg differential does not lower the weight of coordinates. -/
theorem AtLeast.ce {deg : κ → ℕ} {j : ℕ} {m : Finset (Root n ℓ) → S.Point → κ → ℂ}
    (h : S.AtLeast deg j m) (hm : m ∈ S.cochains (κ → ℂ)) :
    S.AtLeast deg j (S.ce (diagRep ψ) m) := fun T z B hB => by
  have hl : ∀ (a : Root n ℓ) U y, S.lieForm (diagRep ψ) a m U y B = 0 := fun a U y => by
    rw [lieForm, lie_diagRep a (hm U), show (fun x => m U x B) = 0 from funext fun x => h U x B hB,
      lie_zero]
    rfl
  rw [BorelSpace.ce, BorelSpace.ceOn, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [Pi.sub_apply, bracketForm, Finset.sum_apply, Forms.ext_apply, Forms.int]
  have e₁ : (if a ∈ T then Forms.shuffle {a} (T.erase a) •
      S.lieForm (diagRep ψ) a m (T.erase a) z else (0 : κ → ℂ)) B = 0 := by
    split_ifs <;> simp [hl]
  rw [e₁, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs <;> simp [h _ _ B hB]

/-- A field that raises the weight of coordinates by `r`. -/
def RaisesBy (deg : κ → ℕ) (r : ℕ) (f : S.Field (κ → ℂ) (κ → ℂ)) : Prop :=
  ∀ T A B, deg B < deg A + r → entry f T A B = 0

/-- A field raising by `r` sends weights at least `j` to weights at least `j + r`. -/
theorem AtLeast.act {deg : κ → ℕ} {r j : ℕ} {f : S.Field (κ → ℂ) (κ → ℂ)}
    (hf : S.RaisesBy deg r f) {p : ℤ}
    (hpar : ∀ T z w, diagSign q (f T z w) = (-1 : ℂ) ^ (p + T.card) • f T z (diagSign q w))
    {m : Finset (Root n ℓ) → S.Point → κ → ℂ} (h : S.AtLeast deg j m) :
    S.AtLeast deg (j + r) (S.act (diagSign q) (diagSign q) f m) := fun T z B hB => by
  simp only [BorelSpace.act, Forms.mul, Finset.sum_apply, Pi.smul_apply,
    conjParity_pow_of_parity diagSign_diagSign hpar, LinearMap.id_coe, id_eq,
    LinearMap.smul_apply]
  refine Finset.sum_eq_zero fun U _ => ?_
  rw [apply_eq_sum_entry, Finset.sum_eq_zero fun A _ => ?_]
  · simp
  by_cases hA : deg A < j
  · simp [h _ z A hA]
  · simp [hf U A B (by omega)]

end BorelSpace

end MatrixFactorization
