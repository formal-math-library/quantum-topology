import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRep
import Canon.Lemmas.Links3.QuantumGroup.SimpleWeightRep
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Classical
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Fusion
import Canon.Published3.QuantumGroup.SimpleHighestWeight

/-!
# Simple representations with a highest weight vector

The proofs describe the simple representation of highest weight `l`, its highest weight vector `v`
and the coefficient `φ` of `v` by properties such as the universal property of `v`.  Officially the
representation is a simple object, `v` is a nonzero vector of weight `l` that the `E i` kill, and
`φ` has the value `1` at `v` and `0` at the other weights.  In finite type, both say the same if the
parameter is no root of unity, and also at parameter one for a dominant weight in characteristic
zero.

## Main results

* `isHighest_iff_isHighestCoefficient`: a parameter that is not a root of unity.
* `isHighest_iff_isHighestCoefficient_one`: the parameter one.
-/

universe u

open CategoryTheory

namespace Published3.Links.SimpleHighestWeight

open Canon Canon.WeightRepresentation Canon.QuantumGroup RootDatum.TriangularModel
open Published3.QuantumGroup.WeightRep (isIso_iff simple_iff kerSub rangeSub)
open WeightRep (ofCanon homEquiv subrepresentationEquiv)

variable {I : Type} {D : Canon.CartanDatum I} {k : Type u} [Field k] {q : kˣ} {l : I → ℤ}
  {L L' : WeightRepresentation D.weightLattice q} {v : L.space} {φ : L.space →ₗ[k] k}

/-- A subspace that is stable under the generators of the half is stable under the half. -/
theorem apply_mem {V : Type*} [AddCommGroup V] [Module k V] (f : Pos D q →ₐ[k] Module.End k V)
    {N : Submodule k V} (hN : ∀ i, ∀ x ∈ N, f (theta D q i) x ∈ N) (y : Pos D q) :
    ∀ x ∈ N, f y x ∈ N := by
  induction y using Pos.induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact fun x hx => N.smul_mem r hx
  | theta i => exact hN i
  | mul a b ha hb =>
    rw [map_mul]
    exact fun x hx => ha _ (hb x hx)
  | add a b ha hb =>
    rw [map_add]
    exact fun x hx => N.add_mem (ha x hx) (hb x hx)

/-- A morphism commutes with the action of the half through the `E i`. -/
theorem map_raise (f : L ⟶ L') (y : Pos D q) (x : L.space) :
    f.toLinearMap (L.raise y x) = L'.raise y (f.toLinearMap x) := by
  induction y using Pos.induction generalizing x with
  | algebraMap r => simp [Module.algebraMap_end_apply]
  | theta i => simp [raise_theta, f.comm_E]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- In finite type, the representation with the properties of the proofs is simple, and `φ` is the
coefficient of its highest weight vector. -/
theorem isHighestCoefficient (hD : D.IsFiniteType) (h : IsHighest L l v φ) :
    (ofCanon L).IsHighestCoefficient l v φ := by
  have hv : v ≠ 0 := fun e => by simpa [e] using h.apply_self
  refine ⟨⟨simple_iff.2 ⟨⟨v, 0, hv⟩, fun N => or_iff_not_imp_left.2 fun hN => ?_⟩, hv, h.mem,
    h.E_eq_zero⟩, h.apply_self, h.apply_of_ne⟩
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hN
  obtain ⟨y, hy⟩ := not_forall.1 fun e => hx0 (h.separating x e)
  have h1 := (subrepresentationEquiv.symm N).weightProj_mem' l _ <|
    apply_mem L.raise (fun i x hx => (L.raise_theta i).symm ▸ N.E_mem i x hx) y x hx
  have h2 : φ ∘ₗ L.weightProj l = φ := L.ext_weight fun μ z hz => by
    rcases eq_or_ne μ l with rfl | hne
    · simp [L.weightProj_self hz]
    · simp [L.weightProj_ne hne hz, h.apply_of_ne _ hne z hz]
  rw [h.eq_smul_top hD (L.weightProj_mem l _)] at h1
  have h3 : v ∈ N.toSubmodule := (N.toSubmodule.smul_mem_iff
    fun e => hy ((LinearMap.congr_fun h2 _).symm.trans e)).1 h1
  refine Submodule.eq_top_iff'.2 fun z => ?_
  obtain ⟨y, rfl⟩ := h.generated z
  exact apply_mem L.lower (fun i x hx => (L.lower_theta i).symm ▸ N.F_mem i x hx) y v h3

/-- In finite type, if one representation has the properties of the proofs, then so has every simple
representation of the same highest weight. -/
theorem isHighest (hD : D.IsFiniteType) {v' : L'.space} {φ' : L'.space →ₗ[k] k}
    (h' : IsHighest L' l v' φ') (h : (ofCanon L).IsHighestCoefficient l v φ) :
    IsHighest L l v φ := by
  obtain ⟨f, hf⟩ := h'.desc L v h.mem_weight h.E_eq_zero
  have hi : Function.Injective f.toLinearMap := LinearMap.ker_eq_bot.1 <|
    ((simple_iff.1 (isHighestCoefficient hD h').simple).2 (kerSub (homEquiv f))).resolve_right
      fun e => h.ne_zero (hf.symm.trans (Submodule.eq_top_iff'.1 e v'))
  have hs : Function.Surjective f.toLinearMap := LinearMap.range_eq_top.1 <|
    ((simple_iff.1 h.simple).2 (rangeSub (homEquiv f))).resolve_left
      fun e => h.ne_zero ((Submodule.eq_bot_iff _).1 e v ⟨v', hf⟩)
  have hφ : φ ∘ₗ f.toLinearMap = φ' := by
    have h1 : φ v = 1 := h.apply_vector
    refine (h'.eq_smul_apply hD fun μ hμ x hx => h.apply_eq_zero μ hμ _ (f.map_mem μ x hx)).trans ?_
    rw [LinearMap.comp_apply, hf, h1, one_smul]
  have hr (y : Pos D q) (x : L'.space) : φ (L.raise y (f.toLinearMap x)) = φ' (L'.raise y x) := by
    rw [← map_raise, ← hφ, LinearMap.comp_apply]
  refine ⟨h.mem_weight, h.E_eq_zero, h.apply_vector, h.apply_eq_zero, fun x hx => ?_,
    fun η y hy hl hx => h'.nondegenerate η y hy hl fun x => (hr y x).symm.trans (hx _),
    fun W x hx hE => ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := hs x
    rw [h'.separating x fun y => (hr y x).symm.trans (hx y), map_zero]
  · obtain ⟨g, hg⟩ := h'.desc W x hx hE
    have : IsIso (homEquiv f) := (isIso_iff _).2 ⟨hi, hs⟩
    refine ⟨homEquiv.symm (inv (homEquiv f)) ≫ g, (congrArg g.toLinearMap ?_).trans hg⟩
    rw [← hf]
    exact LinearMap.congr_fun (congrArg Subtype.val (IsIso.hom_inv_id (homEquiv f))) v'
  · obtain ⟨x, rfl⟩ := hs x
    obtain ⟨y, rfl⟩ := h'.generated x
    exact ⟨y, by rw [← hf]; exact (LinearMap.congr_fun (L'.map_lower f y) v').symm⟩

/-- **Highest weight vectors.**  In finite type, for a parameter that is not a root of unity, the
properties in the proofs say that `L` is the simple representation of highest weight `l`, with the
highest weight vector `v`, and that `φ` is the coefficient of `v`. -/
theorem isHighest_iff_isHighestCoefficient (hD : D.IsFiniteType)
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) :
    IsHighest L l v φ ↔ (ofCanon L).IsHighestCoefficient l v φ := by
  refine ⟨isHighestCoefficient hD, fun h => ?_⟩
  have hl : D.weightLattice.IsDominant l := by
    let := L.toModule hq
    have := L.isScalarTower hq
    refine isDominant_of_singular hq (V := L.space) (v := v)
      ⟨h.ne_zero, L.le_weightSpace hq l h.mem_weight, fun i => ?_⟩
    exact (LinearMap.congr_fun (L.actionHom_E hq i) v).trans (h.E_eq_zero i)
  obtain ⟨L', v', φ', h'⟩ := exists_isHighest hD hq hl
  exact isHighest hD h' h

/-- **Highest weight vectors at parameter one.**  The same in characteristic zero at parameter one,
for a dominant weight. -/
theorem isHighest_iff_isHighestCoefficient_one [CharZero k] (hD : D.IsFiniteType)
    (hl : D.weightLattice.IsDominant l) {L : WeightRepresentation D.weightLattice (1 : kˣ)}
    {v : L.space} {φ : L.space →ₗ[k] k} :
    IsHighest L l v φ ↔ (ofCanon L).IsHighestCoefficient l v φ := by
  classical
  obtain ⟨L', v', φ', h'⟩ := exists_isHighest_one (k := k) hD hl
  exact ⟨isHighestCoefficient hD, isHighest hD h'⟩

end Published3.Links.SimpleHighestWeight
