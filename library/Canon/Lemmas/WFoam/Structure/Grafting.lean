import Canon.Lemmas.WFoam.Structure.Components
import Canon.Lemmas.KashiwaraVergne.PolyTangential

/-!
# Grafting as a derivation of polynomials

Grafting a bracket `X` at the heads of the arrows with tail on strand `i` becomes, after
colouring, the derivation `x_i ↦ [p, x_i]` of polynomials, `p` the colour of `X`. The words of
a bracket that end with the cut of a wheel give the word of the wheel.

## Main definitions

* `WFoamB.StrandWords.endsIn a`: the part of the words ending with the label `a`.

## Main results

* `WFoamB.StrandWords.sum_colour_graft`: grafting is the tangential derivation.
* `WFoamB.StrandWords.cls_cut`: the wheel of a bracket cut at a tail.
-/

namespace WFoamB

attribute [local instance] LieRing.ofAssociativeRing

namespace StrandWords

variable {n : ℕ} {K : Type*} [Field K]

/-! ### The derivation -/

theorem graft_gen (X : HeadAlg K) (b x : ℕ) :
    graft X b (gen K x) = if x = b then br X (gen K b) else gen K x :=
  substHead_gen b _ x

theorem graft_single_of_notMem (X : HeadAlg K) {b : ℕ} {u : List ℕ} (hb : b ∉ u) :
    graft X b (MonoidAlgebra.single (FreeMonoid.ofList u) 1) =
      MonoidAlgebra.single (FreeMonoid.ofList u) 1 := by
  rw [← prod_map_gen, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun x hx => ?_)
  rw [Function.comp_apply, graft_gen, if_neg (fun e : x = b => hb (e ▸ hx))]

/-- Grafting at the arrows with tail on strand `i`, summed, is the derivation `x_i ↦ [p, x_i]`
on a word without repetition. -/
theorem sum_colour_graft_single (c : ℕ → Fin n) (i : Fin n) (X : HeadAlg K) {u : List ℕ}
    (hu : u.Nodup) :
    ∑ b ∈ u.toFinset, (if c b = i then
        colour c (graft X b (MonoidAlgebra.single (FreeMonoid.ofList u) 1)) else 0) =
      -KV.polyTupleDer (Pi.single i (colour c X))
        (colour c (MonoidAlgebra.single (FreeMonoid.ofList u) 1)) := by
  induction u with
  | nil =>
    rw [List.toFinset_nil, Finset.sum_empty, FreeMonoid.ofList_nil, ← MonoidAlgebra.one_def,
      map_one, KV.polyTupleDer_one, neg_zero]
  | cons x u ih =>
    rw [List.nodup_cons] at hu
    have e : (MonoidAlgebra.single (FreeMonoid.ofList (x :: u)) 1 : HeadAlg K) =
        gen K x * MonoidAlgebra.single (FreeMonoid.ofList u) 1 := by
      rw [gen, MonoidAlgebra.single_mul_single, mul_one, FreeMonoid.ofList_cons]
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hu.1), e, map_mul (colour c),
      colour_gen, KV.polyTupleDer_mul, KV.polyTupleDer_ι, Pi.single_apply, neg_add,
      ← mul_neg (FreeAlgebra.ι K (c x)),
      ← ih hu.2, Finset.mul_sum]
    congr 1
    · split_ifs with h
      · rw [map_mul (graft X x), graft_gen, if_pos rfl, graft_single_of_notMem X hu.1, map_mul,
          map_br, colour_gen, ← neg_mul, neg_sub]
        rfl
      · rw [mul_zero, zero_mul, sub_self, zero_mul, neg_zero]
    · refine Finset.sum_congr rfl fun b hb => ?_
      split_ifs
      · rw [map_mul (graft X b), graft_gen,
          if_neg (fun h : x = b => hu.1 (h ▸ List.mem_toFinset.1 hb)), map_mul, colour_gen]
      · rw [mul_zero]

/-- Grafting at the arrows with tail on strand `i`, summed, is the derivation `x_i ↦ [p, x_i]`. -/
theorem sum_colour_graft (c : ℕ → Fin n) (i : Fin n) (X : HeadAlg K) {T : Finset ℕ}
    {Z : HeadAlg K} (hZ : Z ∈ permSpan K T.val) :
    ∑ b ∈ T, (if c b = i then colour c (graft X b Z) else 0) =
      -KV.polyTupleDer (Pi.single i (colour c X)) (colour c Z) := by
  induction hZ using Submodule.span_induction with
  | zero => simp
  | add Z Z' _ _ h h' =>
    rw [map_add, map_add, neg_add, ← h, ← h', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  | smul r Z _ h =>
    rw [map_smul, map_smul, ← smul_neg, ← h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  | mem Z hZ =>
    obtain ⟨u, hu, rfl⟩ := hZ
    have hn : u.Nodup := Multiset.coe_nodup.1 (hu ▸ T.nodup)
    have hT : u.toFinset = T := Finset.ext fun b => by
      rw [List.mem_toFinset, ← Multiset.mem_coe, hu]
      rfl
    rw [← hT, sum_colour_graft_single c i X hn]

/-- The sum of the grafts of a list, as a sum over the arrows. -/
theorem graftSum_toList (X : HeadAlg K) (c : ℕ → Fin n) (i : Fin n) (T : Finset ℕ)
    (Z : HeadAlg K) :
    graftSum X c i T.toList Z = ∑ b ∈ T, if c b = i then graft X b Z else 0 := by
  rw [← Finset.sum_map_toList T]
  induction T.toList with
  | nil => rfl
  | cons b l ih => rw [graftSum_cons, List.map_cons, List.sum_cons, ih]

theorem colour_graftSum (c : ℕ → Fin n) (i : Fin n) (X : HeadAlg K) {T : Finset ℕ}
    {Y : HeadAlg K} (hY : LieOn T Y) :
    colour c (graftSum X c i T.toList Y) =
      -KV.polyTupleDer (Pi.single i (colour c X)) (colour c Y) := by
  rw [graftSum_toList, map_sum, ← sum_colour_graft c i X hY.mem_permSpan]
  exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp

/-! ### The words that end with a label -/

variable (K) in
/-- The part of the words that end with the label `a`. -/
noncomputable def endsIn (a : ℕ) : HeadAlg K →ₗ[K] HeadAlg K :=
  Finsupp.linearCombination K (fun w : FreeMonoid ℕ =>
      if (FreeMonoid.toList w).getLast? = some a then MonoidAlgebra.single w (1 : K) else 0) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

theorem endsIn_single (a : ℕ) (u : List ℕ) :
    endsIn K a (MonoidAlgebra.single (FreeMonoid.ofList u) 1) =
      if u.getLast? = some a then MonoidAlgebra.single (FreeMonoid.ofList u) 1 else 0 := by
  simp only [endsIn, LinearMap.comp_apply, LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply,
    MonoidAlgebra.coeff_single, Finsupp.linearCombination_single, one_smul]
  exact if_congr Iff.rfl rfl rfl

theorem endsIn_gen (a : ℕ) : endsIn K a (gen K a) = gen K a := by
  have h : gen K a = MonoidAlgebra.single (FreeMonoid.ofList [a]) 1 := rfl
  rw [h, endsIn_single]
  simp

theorem linearMap_ext_headAlg {M : Type*} [AddCommMonoid M] [Module K M]
    {φ ψ : HeadAlg K →ₗ[K] M}
    (h : ∀ u, φ (MonoidAlgebra.single (FreeMonoid.ofList u) 1) =
      ψ (MonoidAlgebra.single (FreeMonoid.ofList u) 1)) (Z : HeadAlg K) : φ Z = ψ Z := by
  induction Z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add Z Z' hZ hZ' => rw [map_add, map_add, hZ, hZ']
  | single w r =>
    obtain ⟨u, rfl⟩ := FreeMonoid.ofList.surjective w
    have e : MonoidAlgebra.single (FreeMonoid.ofList u) r =
        r • MonoidAlgebra.single (FreeMonoid.ofList u) (1 : K) := by
      rw [MonoidAlgebra.smul_single', mul_one]
    rw [e, map_smul, map_smul, h]

/-- A bracket without the label `a` in front of a bracket: only the product ending with `a`
survives. -/
theorem endsIn_br {S : Finset ℕ} {P : HeadAlg K} (hP : LieOn S P) {a : ℕ} (ha : a ∉ S)
    (C : HeadAlg K) : endsIn K a (br P C) = P * endsIn K a C := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [hP.eq_zero_of_empty rfl]
    simp [br]
  suffices h : ∀ Q ∈ permSpan K S.val, endsIn K a (br Q C) = Q * endsIn K a C from
    h P hP.mem_permSpan
  intro Q hQ
  induction hQ using Submodule.span_induction with
  | zero => simp [br]
  | add Q Q' _ _ h h' =>
    have e : br (Q + Q') C = br Q C + br Q' C := by
      simp only [br, add_mul, mul_add]
      abel
    rw [e, map_add, h, h', add_mul]
  | smul r Q _ h =>
    have e : br (r • Q) C = r • br Q C := by
      simp only [br, smul_mul_assoc, mul_smul_comm, smul_sub]
    rw [e, map_smul, h, smul_mul_assoc]
  | mem Q hQ =>
    obtain ⟨v, hv, rfl⟩ := hQ
    have hv0 : v ≠ [] := by
      rintro rfl
      exact hS.ne_empty (Finset.val_eq_zero.1 hv.symm)
    have hva : v.getLast? ≠ some a := fun e => ha (by
      have hm : a ∈ (v : Multiset ℕ) := List.mem_of_getLast? e
      rwa [hv] at hm)
    set Q := MonoidAlgebra.single (FreeMonoid.ofList v) (1 : K) with hQdef
    refine linearMap_ext_headAlg (φ := endsIn K a ∘ₗ
      (LinearMap.mulLeft K Q - LinearMap.mulRight K Q))
      (ψ := LinearMap.mulLeft K Q ∘ₗ endsIn K a) (fun u => ?_) C
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, map_sub, hQdef, MonoidAlgebra.single_mul_single, mul_one,
      ← FreeMonoid.ofList_append, endsIn_single, mul_ite, mul_zero]
    have h2 : (u ++ v).getLast? = v.getLast? := List.getLast?_append_of_ne_nil u hv0
    rw [h2, if_neg hva, sub_zero]
    rcases List.eq_nil_or_concat u with rfl | ⟨u', y, rfl⟩
    · simp [hva]
    · rw [List.concat_eq_append, List.getLast?_concat, ← List.append_assoc,
        List.getLast?_concat]

theorem endsIn_comb {u : List ℕ} {a : ℕ} (ha : a ∉ u) :
    endsIn K a (comb K u a) = MonoidAlgebra.single (FreeMonoid.ofList u) 1 * gen K a := by
  induction u with
  | nil => rw [comb_nil, endsIn_gen, FreeMonoid.ofList_nil, ← MonoidAlgebra.one_def, one_mul]
  | cons x u ih =>
    rw [List.mem_cons, not_or] at ha
    rw [comb_cons, endsIn_br (LieOn.gen x) (by simpa using ha.1), ih ha.2, ← mul_assoc,
      gen, MonoidAlgebra.single_mul_single, mul_one, FreeMonoid.ofList_cons]

/-- Grafting at a tail other than the cut commutes with reading off the word of the wheel. -/
theorem endsIn_graft_comb {S : Finset ℕ} {X : HeadAlg K} (hX : LieOn S X) {u : List ℕ} {a b : ℕ}
    (haS : a ∉ S) (hau : a ∉ u) (hab : a ≠ b) (hbS : b ∉ S) :
    endsIn K a (graft X b (comb K u a)) =
      graft X b (MonoidAlgebra.single (FreeMonoid.ofList u) 1) * gen K a := by
  induction u with
  | nil =>
    rw [comb_nil, graft_gen, if_neg hab, endsIn_gen, FreeMonoid.ofList_nil,
      ← MonoidAlgebra.one_def, map_one, one_mul]
  | cons x u ih =>
    rw [List.mem_cons, not_or] at hau
    rw [comb_cons, map_br]
    have e : (MonoidAlgebra.single (FreeMonoid.ofList (x :: u)) 1 : HeadAlg K) =
        gen K x * MonoidAlgebra.single (FreeMonoid.ofList u) 1 := by
      rw [gen, MonoidAlgebra.single_mul_single, mul_one, FreeMonoid.ofList_cons]
    rw [e, map_mul, mul_assoc, ← ih hau.2, graft_gen]
    by_cases hxb : x = b
    · subst hxb
      rw [if_pos rfl]
      exact endsIn_br (LieOn.br (Finset.disjoint_singleton_right.2 hbS) hX (LieOn.gen x))
        (by simp [haS, hau.1]) _
    · rw [if_neg hxb]
      exact endsIn_br (LieOn.gen x) (by simpa using hau.1) _

/-- Grafting at the cut of a comb puts the grafted bracket in front of the cut. -/
theorem endsIn_graft_self {S : Finset ℕ} {X : HeadAlg K} (hX : LieOn S X) {u : List ℕ} {a : ℕ}
    (haS : a ∉ S) (hau : a ∉ u) :
    endsIn K a (graft X a (comb K u a)) =
      MonoidAlgebra.single (FreeMonoid.ofList u) 1 * X * gen K a := by
  induction u with
  | nil =>
    rw [comb_nil, graft_gen, if_pos rfl, endsIn_br hX haS, endsIn_gen, FreeMonoid.ofList_nil,
      ← MonoidAlgebra.one_def, one_mul]
  | cons x u ih =>
    rw [List.mem_cons, not_or] at hau
    rw [comb_cons, map_br, graft_gen, if_neg (Ne.symm hau.1),
      endsIn_br (LieOn.gen x) (by simpa using hau.1), ih hau.2, ← mul_assoc, ← mul_assoc, gen,
      MonoidAlgebra.single_mul_single, mul_one, FreeMonoid.ofList_cons]

/-! ### The wheel of a bracket -/

/-- The word of the cut wheel of a bracket collects its words that end with the cut. -/
theorem cls_cut [CharZero K] (c : ℕ → Fin n) {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) {Z : HeadAlg K}
    (hZ : LieOn S Z) {l : List ℕ} (hl : l.Perm (S.erase a).toList) :
    cls K (tailProd K c l * br (heads K (c a) Z) (tail K (c a) a)) =
      wheelMap K (colour c (endsIn K a Z)) := by
  suffices h : ∀ Y ∈ combSpan K (S.erase a).val a,
      cls K (tailProd K c l * br (heads K (c a) Y) (tail K (c a) a)) =
        wheelMap K (colour c (endsIn K a Y)) from h Z (hZ.mem_span_comb ha)
  intro Y hY
  induction hY using Submodule.span_induction with
  | zero => simp [br]
  | add Y Y' _ _ h h' =>
    simp only [br, map_add, add_mul, mul_add, mul_sub, map_sub] at h h' ⊢
    linear_combination (norm := abel) h + h'
  | smul r Y _ h =>
    simp only [br, map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub] at h ⊢
    rw [h]
  | mem Y hY =>
    obtain ⟨u, hu, rfl⟩ := hY
    have hau : a ∉ u := fun e => Finset.notMem_erase a S (by
      have hm : a ∈ (u : Multiset ℕ) := e
      rw [hu] at hm
      exact hm)
    have hnu : u.Nodup := Multiset.coe_nodup.1 (hu ▸ (S.erase a).nodup)
    have hn : (u ++ [a]).Nodup := List.nodup_append.2 ⟨hnu, List.nodup_singleton a,
      fun x hx y hy e => hau (List.mem_singleton.1 hy ▸ e ▸ hx)⟩
    have hp : l.Perm u := hl.trans (by rw [← Multiset.coe_eq_coe, Finset.coe_toList, hu])
    have e := cls_tailProd_perm hp c (K := K) 1
      (br (heads K (c a) (comb K u a)) (tail K (c a) a))
    rw [one_mul, one_mul] at e
    rw [e, endsIn_comb hau, map_mul (colour c), colour_single, colour_gen]
    have hb : FreeAlgebra.basisFreeMonoid K (Fin n) (FreeMonoid.ofList (u.map c)) *
        FreeAlgebra.ι K (c a) =
        FreeAlgebra.basisFreeMonoid K (Fin n) (FreeMonoid.ofList ((u ++ [a]).map c)) := by
      rw [← colour_gen c, ← colour_single, ← map_mul, ← colour_single, gen,
        MonoidAlgebra.single_mul_single, mul_one, FreeMonoid.ofList_append]
      rfl
    rw [hb, wheelMap_basis, ← wheelWord_eq hn c]
    rfl

end StrandWords

end WFoamB
