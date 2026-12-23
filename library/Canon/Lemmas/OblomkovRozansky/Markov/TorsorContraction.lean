/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.TorsorRoots
import Canon.Lemmas.OblomkovRozansky.RegularOperators
import Canon.Lemmas.OblomkovRozansky.WeylKoszul

/-!
# Translations along a first row

Let regular functions `u_j`, fixed by `G`, be coordinates for the roots `(k, 0, j)` of a first row:
the subgroup of such a root shifts its own coordinate and fixes the others.  Then these roots act
on the regular maps fixed by `G` as translations, and the part of the differential along them is
exact above its lowest degree, by fixed forms (`exists_rowDifferential_eq`).

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `MatrixFactorization.EquivariantFactorization.fixedMaps`: the regular maps fixed by `G`.

## Main results

* `MatrixFactorization.EquivariantFactorization.exists_rowDifferential_eq`.
-/

noncomputable section

open Finset
open OblomkovRozansky (WeylKoszul.koszul WeylKoszul.koszul_apply WeylKoszul.exists_koszul_eq
  WeylKoszul.IsCoordinatePair)

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

theorem Forms.shuffle_singleton_erase {τ : Type*} [LinearOrder τ] (j : τ) (J : Finset τ) :
    Forms.shuffle {j} (J.erase j) = LocalizedCech.sign j J := by
  have e : J.filter (· < j) = (J.erase j).filter (· < j) := by
    ext x
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨⟨ne_of_lt h.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  rw [Forms.shuffle, LocalizedCech.sign, e]
  congr 1
  rw [Finset.singleton_product, Finset.filter_map, Finset.card_map]
  rfl

namespace EquivariantFactorization

open BorelSpace Root

variable {S : BorelSpace G R₀ (n + 1) ℓ} {F : S.Point → ℂ} (P : MixedFactorization S F)

/-- The regular maps to the carrier fixed by `G`. -/
def fixedMaps : Submodule ℂ (S.Point → P.carrier) where
  carrier := {f | f ∈ regularMaps S.ring P.carrier ∧ ∀ g : G, S.mapRep P.rep (g, 1, 1) f = f}
  add_mem' hf hf' := ⟨add_mem hf.1 hf'.1, fun g => by rw [map_add, hf.2, hf'.2]⟩
  zero_mem' := ⟨zero_mem _, fun g => map_zero _⟩
  smul_mem' c _ hf := ⟨Submodule.smul_mem _ c hf.1, fun g => by rw [map_smul, hf.2]⟩

theorem strongIncl_group (g : G) :
    strongIncl G (n + 1) ℓ ((g, 1, 1) : StrongGroup G (n + 1) ℓ) = (g, 1, 1) :=
  Prod.ext rfl (Prod.ext (funext fun _ => map_one borelDiag) rfl)

theorem monomialWeight_group (g : G) (T : Finset (Root (n + 1) ℓ)) :
    monomialWeight G T ((g, 1, 1) : StrongGroup G (n + 1) ℓ) = 1 := by
  simp [monomialWeight, rootWeight]

theorem mem_fixedMaps_of_mem_fixedCochains {m : Finset (Root (n + 1) ℓ) → S.Point → P.carrier}
    (hm : m ∈ S.fixedCochains P.rep) (T : Finset (Root (n + 1) ℓ)) : m T ∈ P.fixedMaps :=
  ⟨hm.1 T, fun g => by
    have h := congrFun (hm.2 g) T
    simpa [formRep, monomialWeight_group, strongIncl_group] using h⟩

theorem mem_fixedCochains_of_fixedMaps {m : Finset (Root (n + 1) ℓ) → S.Point → P.carrier}
    (hm : ∀ T, m T ∈ P.fixedMaps) : m ∈ S.fixedCochains P.rep :=
  ⟨fun T => (hm T).1, fun g => funext fun T => by
    simp [formRep, monomialWeight_group, strongIncl_group, (hm T).2 g]⟩

theorem lie_mem_fixedMaps (a : Root (n + 1) ℓ) {f : S.Point → P.carrier} (hf : f ∈ P.fixedMaps) :
    S.lie P.rep a f ∈ P.fixedMaps :=
  ⟨lie_mem_regularMaps P.rational a hf.1, fun g => by
    have h := mapRep_lie ((g, 1, 1) : StrongGroup G (n + 1) ℓ) P.rational a hf.1
    rw [strongIncl_group, hf.2 g] at h
    simpa using h⟩

theorem smul_mem_fixedMaps {a : S.Point → ℂ} (ha : a ∈ S.leftInvariants) {f : S.Point → P.carrier}
    (hf : f ∈ P.fixedMaps) : (fun z => a z • f z) ∈ P.fixedMaps :=
  ⟨smul_mem_regularMaps ha.1 hf.1, fun g => funext fun z => by
    have h : P.rep (g, 1, 1) (f (((g, 1, 1) : EquivGroup G (n + 1) ℓ)⁻¹ • z)) = f z :=
      congrFun (hf.2 g) z
    rw [mapRep_apply, map_smul, h, Prod.inv_mk, Prod.inv_mk, inv_one, inv_one, ha.2 g⁻¹ z]⟩

variable (k : Fin ℓ)

/-- The action of a root of the first row on fixed maps. -/
def rowTranslation (j : Fin n) : Module.End ℂ P.fixedMaps where
  toFun f := ⟨S.lie P.rep (firstRow k j) f.1, P.lie_mem_fixedMaps _ f.2⟩
  map_add' f g := Subtype.ext (lie_add P.rational _ f.2.1 g.2.1)
  map_smul' c f := Subtype.ext (lie_smul P.rational _ c f.2.1)

variable {u : Fin n → S.Point → ℂ} (hu : ∀ j, u j ∈ S.leftInvariants)

/-- A coordinate on fixed maps. -/
def rowCoordinate (j : Fin n) : Module.End ℂ P.fixedMaps where
  toFun f := ⟨fun z => u j z • f.1 z, P.smul_mem_fixedMaps (hu j) f.2⟩
  map_add' _ _ := Subtype.ext (funext fun _ => smul_add _ _ _)
  map_smul' c _ := Subtype.ext (funext fun _ => smul_comm _ c _)

variable (hshift : ∀ i j t z,
  u i ((rootSubgroup (firstRow k j) t : EquivGroup G (n + 1) ℓ)⁻¹ • z) =
    u i z + if i = j then t else 0)

include hu hshift in
/-- A translation moves its own coordinate and no other. -/
theorem rowTranslation_rowCoordinate (i j : Fin n) (f : P.fixedMaps) :
    P.rowTranslation k i (P.rowCoordinate hu j f) =
      P.rowCoordinate hu j (P.rowTranslation k i f) + if j = i then f else 0 := by
  refine Subtype.ext ?_
  have h := lie_bilinear (ρ := (1 : Representation ℂ (EquivGroup G (n + 1) ℓ) ℂ))
    (ρ'' := P.rep) isRationalRep_trivial P.rational (LinearMap.lsmul ℂ P.carrier)
    (fun h c w => by simp) (firstRow k i) (regularMaps_complex.2 (hu j).1) f.2.1
  have hd : S.lie (1 : Representation ℂ (EquivGroup G (n + 1) ℓ) ℂ) (firstRow k i) (u j) =
      fun _ => if j = i then (1 : ℂ) else 0 := by
    refine curveDeriv_eq fun φ => ?_
    have e : (fun t => φ (S.mapRep (1 : Representation ℂ (EquivGroup G (n + 1) ℓ) ℂ)
        (rootSubgroup (firstRow k i) t) (u j))) =
        fun t => φ (u j) + t * φ (fun _ => if j = i then (1 : ℂ) else 0) := by
      funext t
      rw [← smul_eq_mul, ← map_smul, ← map_add]
      congr 1
      funext z
      simp [hshift j i t z]
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const _).const_add (φ (u j))
  show S.lie P.rep (firstRow k i) (fun z => u j z • f.1 z) = _
  refine h.trans ?_
  rw [hd, Submodule.coe_add]
  funext z
  by_cases hji : j = i <;> simp [rowCoordinate, rowTranslation, hji, add_comm]

theorem commute_rowTranslation (i j : Fin n) :
    Commute (P.rowTranslation k i) (P.rowTranslation k j) :=
  LinearMap.ext fun f => Subtype.ext (by
    have h := S.lie_lie_sub P.rational (firstRow k i) (firstRow k j) f.2.1
    rw [dif_neg (not_composes_firstRow k i j), dif_neg (not_composes_firstRow k j i),
      sub_zero, sub_eq_zero] at h
    exact h)

theorem exists_pow_rowTranslation_eq_zero (j : Fin n) (f : P.fixedMaps) :
    ∃ p : ℕ, (P.rowTranslation k j ^ p) f = 0 := by
  obtain ⟨p, hp⟩ := P.exists_lie_iterate_eq_zero (firstRow k j) f.2.1
  refine ⟨p, Subtype.ext (Eq.trans ?_ hp)⟩
  clear hp
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', ← ih]
    rfl

include hu hshift in
/-- **Above their lowest degree the translations are exact, by fixed forms.** -/
theorem exists_rowDifferential_eq {d : ℕ} {m : Finset (Root (n + 1) ℓ) → S.Point → P.carrier}
    (hm : m ∈ S.fixedCochains P.rep)
    (hzero : ∀ T, (firstRowPart k T).card = d + 2 → S.rowDifferential P.rep k m T = 0) :
    ∃ h ∈ S.fixedCochains P.rep, (∀ T, (firstRowPart k T).card ≠ d → h T = 0) ∧
      ∀ T, (firstRowPart k T).card = d + 1 → S.rowDifferential P.rep k h T = m T := by
  classical
  let e : Fin n ↪ Root (n + 1) ℓ := firstRow k
  let rest : Finset (Root (n + 1) ℓ) → Finset (Root (n + 1) ℓ) := fun T =>
    T.filter fun r => ¬(r.copy = k ∧ r.row = 0)
  let cols : Finset (Root (n + 1) ℓ) → Finset (Fin n) := fun T =>
    Finset.univ.filter fun j => e j ∈ T
  have hcols : ∀ T, (cols T).map e = firstRowPart k T := fun T => map_firstRow_filter k T
  have hcard : ∀ T, (cols T).card = (firstRowPart k T).card := fun T => by
    rw [← hcols, card_map]
  have hsplit : ∀ T, (cols T).map e ∪ rest T = T := fun T => by
    rw [hcols]
    exact filter_union_filter_not_eq _ T
  have hdisj : ∀ (J : Finset (Fin n)) T, Disjoint (J.map e) (rest T) := fun J T =>
    disjoint_left.2 fun r hr hr' => by
      obtain ⟨j, -, rfl⟩ := mem_map.1 hr
      exact (mem_filter.1 hr').2 ⟨rfl, rfl⟩
  have hrest : ∀ (J : Finset (Fin n)) T,
      rest (J.map e ∪ rest T) = rest T ∧ cols (J.map e ∪ rest T) = J := fun J T => by
    constructor
    · ext r
      simp only [rest, mem_filter, mem_union]
      exact ⟨fun h => h.1.resolve_left fun hr => by
        obtain ⟨j, -, rfl⟩ := mem_map.1 hr
        exact h.2 ⟨rfl, rfl⟩, fun h => ⟨Or.inr h, h.2⟩⟩
    · ext j
      simp only [cols, rest, mem_filter, mem_univ, true_and, mem_union]
      exact ⟨fun h => h.elim (mem_map' e).1 fun h => absurd (And.intro rfl rfl) h.2,
        fun h => Or.inl ((mem_map' e).2 h)⟩
  have herase : ∀ T, ∀ j ∈ cols T,
      rest (T.erase (e j)) = rest T ∧ cols (T.erase (e j)) = (cols T).erase j := fun T j _ => by
    constructor
    · ext r
      simp only [rest, mem_filter, mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun he => h.2 (he ▸ ⟨rfl, rfl⟩), h.1⟩, h.2⟩⟩
    · ext i
      simp only [cols, mem_filter, mem_univ, true_and, mem_erase, e.injective.ne_iff]
  let x : Finset (Root (n + 1) ℓ) → Finset (Fin n) → P.fixedMaps := fun A J =>
    if J.card = d + 1 then
      Forms.shuffle (J.map e) A • ⟨m (J.map e ∪ A), P.mem_fixedMaps_of_mem_fixedCochains hm _⟩
    else 0
  have hkey : ∀ (g : Finset (Root (n + 1) ℓ) → S.Point → P.carrier) (T : Finset (Root (n + 1) ℓ))
      (y : Finset (Fin n) → P.fixedMaps),
      (∀ j ∈ cols T, g (T.erase (e j)) =
        Forms.shuffle (((cols T).erase j).map e) (rest T) • (y ((cols T).erase j)).1) →
      S.rowDifferential P.rep k g T = Forms.shuffle ((cols T).map e) (rest T) •
        (WeylKoszul.koszul (P.rowTranslation k) y (cols T)).1 := fun g T y hy => by
    funext z
    rw [rowDifferential_apply, WeylKoszul.koszul_apply, AddSubmonoidClass.coe_finsetSum,
      Pi.smul_apply, Finset.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ∈ cols T := hj
    rw [hy j hj', lie_smul P.rational _ _ (y _).2.1]
    have hT : T.erase (e j) = ((cols T).erase j).map e ∪ rest T := by
      conv_lhs => rw [← hsplit (T.erase (e j))]
      rw [(herase T j hj').1, (herase T j hj').2]
    have hU : (cols T).map e = {e j} ∪ ((cols T).erase j).map e := by
      rw [← map_singleton, ← map_union, ← insert_eq, insert_erase hj']
    have hd1 : Disjoint ({e j} : Finset (Root (n + 1) ℓ)) (((cols T).erase j).map e) := by
      rw [← map_singleton, Finset.disjoint_map, disjoint_singleton_left]
      exact notMem_erase _ _
    show Forms.shuffle {e j} (T.erase (e j)) •
      (Forms.shuffle (((cols T).erase j).map e) (rest T) •
        S.lie P.rep (e j) (y ((cols T).erase j)).1) z =
      Forms.shuffle ((cols T).map e) (rest T) •
        ((LocalizedCech.sign j (cols T) : ℂ) • (P.rowTranslation k j (y ((cols T).erase j)))).1 z
    rw [hT, Forms.shuffle_union_right _ (hdisj _ T), hU, Forms.shuffle_union_left hd1,
      ← map_singleton, Forms.shuffle_map (firstRow_strictMono k),
      Forms.shuffle_singleton_erase, Pi.smul_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_smul, smul_smul]
    congr 1
    ring
  have hcocycle : ∀ T, WeylKoszul.koszul (P.rowTranslation k) (x (rest T)) = 0 := fun T =>
    funext fun J => by
      by_cases hJ : J.card = d + 2
      · have hc : (firstRowPart k (J.map e ∪ rest T)).card = d + 2 := by
          rw [← hcard, (hrest J T).2, hJ]
        have h := hkey m (J.map e ∪ rest T) (x (rest T)) fun j hj => by
          obtain ⟨hr, hc'⟩ := herase _ j hj
          rw [(hrest J T).1] at hr
          rw [(hrest J T).1]
          have hcard' : ((cols (J.map e ∪ rest T)).erase j).card = d + 1 := by
            rw [card_erase_of_mem hj, (hrest J T).2, hJ]
            omega
          simp only [x, if_pos hcard', Submodule.coe_smul, smul_smul, Forms.shuffle_mul_self,
            one_smul]
          congr 1
          conv_lhs => rw [← hsplit ((J.map e ∪ rest T).erase (e j))]
          rw [hr, hc']
        rw [hzero _ hc, (hrest J T).2] at h
        refine Subtype.ext ((smul_eq_zero.1 h.symm).resolve_left fun h0 => ?_)
        simpa [h0] using Forms.shuffle_mul_self (J.map e) (rest (J.map e ∪ rest T))
      · rw [WeylKoszul.koszul_apply, Pi.zero_apply]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : ¬(J.erase j).card = d + 1 := by
          rw [card_erase_of_mem hj]
          have := Finset.card_pos.2 ⟨j, hj⟩
          omega
        simp only [x, if_neg hne, map_zero, smul_zero]
  have hpair : ∀ j, WeylKoszul.IsCoordinatePair (P.rowTranslation k j) (P.rowCoordinate hu j) :=
    fun j => ⟨fun f => by
      rw [P.rowTranslation_rowCoordinate k hu hshift, if_pos rfl],
      P.exists_pow_rowTranslation_eq_zero k j⟩
  have hDξ : ∀ i j, i ≠ j → Commute (P.rowTranslation k i) (P.rowCoordinate hu j) :=
    fun i j hij => LinearMap.ext fun f => by
      rw [Module.End.mul_apply, Module.End.mul_apply,
        P.rowTranslation_rowCoordinate k hu hshift, if_neg (Ne.symm hij), add_zero]
  choose y hy using fun T => WeylKoszul.exists_koszul_eq (P.commute_rowTranslation k) hDξ hpair
    (hcocycle T) (by simp [x])
  -- the primitive only depends on the part off the row
  let z : Finset (Root (n + 1) ℓ) → Finset (Fin n) → P.fixedMaps := fun A =>
    if h : ∃ T, rest T = A then y h.choose else 0
  have hz : ∀ T, WeylKoszul.koszul (P.rowTranslation k) (z (rest T)) = x (rest T) := fun T => by
    have h : ∃ T', rest T' = rest T := ⟨T, rfl⟩
    simp only [z, dif_pos h]
    rw [hy, h.choose_spec]
  let h : Finset (Root (n + 1) ℓ) → S.Point → P.carrier := fun T =>
    if (firstRowPart k T).card = d then
      Forms.shuffle ((cols T).map e) (rest T) • (z (rest T) (cols T)).1
    else 0
  refine ⟨h, P.mem_fixedCochains_of_fixedMaps fun T => ?_, fun T hT => if_neg hT, fun T hT => ?_⟩
  · simp only [h]
    split_ifs
    · exact Submodule.smul_mem _ _ (z _ _).2
    · exact Submodule.zero_mem _
  · have hk := hkey h T (z (rest T)) fun j hj => by
      obtain ⟨hr, hc'⟩ := herase T j hj
      have hcard' : (firstRowPart k (T.erase (e j))).card = d := by
        rw [← hcard, hc', card_erase_of_mem hj, hcard, hT]
        rfl
      simp only [h, if_pos hcard', hr, hc']
    rw [hk, hz]
    have hx : (cols T).card = d + 1 := (hcard T).trans hT
    simp only [x, if_pos hx, Submodule.coe_smul, smul_smul, Forms.shuffle_mul_self, one_smul,
      hsplit]

end EquivariantFactorization

end MatrixFactorization
