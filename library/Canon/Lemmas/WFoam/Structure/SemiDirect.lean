import Canon.Lemmas.WFoam.Structure.Grafting

/-!
# The commutators of trees and wheels

The trees act on each other and on the wheels by the derivations of their polynomials, and the
wheels commute.

## Main definitions

* `WFoamB.StrandWords.lowerMap j`: a word goes to its tree with the heads below the tails.
* `WFoamB.StrandWords.endsLetter j`: the part of the words ending with the letter `j`.

## Main results

* `WFoamB.StrandWords.lie_treeMap_treeMap`: the bracket of two trees.
* `WFoamB.StrandWords.lie_treeMap_wheelMap`: the bracket of a tree and a wheel.
* `WFoamB.StrandWords.lie_wheelMap_wheelMap`: the wheels commute.
* `WFoamB.StrandWords.lowerMap_sub_treeMap`: lowering a tree costs wheels.
-/

namespace WFoamB

attribute [local instance] LieRing.ofAssociativeRing

namespace StrandWords

variable {n : ℕ} {K : Type*} [Field K]

/-! ### Disjoint labels -/

/-- Any word is the colouring of new labels. -/
theorem exists_colour_list (c₀ : ℕ → Fin n) (S : Finset ℕ) (v : List (Fin n)) :
    ∃ (c : ℕ → Fin n) (u : List ℕ), u.Nodup ∧ (∀ x ∈ u, x ∉ S) ∧ (∀ x ∈ S, c x = c₀ x) ∧
      u.map c = v := by
  set N := S.sup id + 1 with hN
  have hS : ∀ x ∈ S, x < N := fun x hx =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hx : id x ≤ S.sup id)
  refine ⟨fun x => if x < N then c₀ x else v.getD (x - N) (c₀ x),
    (List.range v.length).map (· + N),
    List.nodup_range.map (fun a b e => Nat.add_right_cancel e), fun x hx hxS => ?_,
    fun x hx => if_pos (hS x hx), ?_⟩
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    have h := hS _ hxS
    omega
  · refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_range]
    rw [if_neg (by omega), Nat.add_sub_cancel, List.getD_eq_getElem]

/-- Two brackets can be given disjoint labels and one colouring. -/
theorem exists_disjoint_colour (c₁ c₂ : ℕ → Fin n) (S : Finset ℕ) {T : Finset ℕ} {Y : HeadAlg K}
    (hY : LieOn T Y) :
    ∃ (T' : Finset ℕ) (c : ℕ → Fin n) (Y' : HeadAlg K), Disjoint S T' ∧
      T'.card = T.card ∧ LieOn T' Y' ∧ (∀ x ∈ S, c x = c₁ x) ∧ colour c Y' = colour c₂ Y := by
  set N := S.sup id + 1 with hN
  set σ : ℕ ↪ ℕ := ⟨(· + N), fun a b h => Nat.add_right_cancel h⟩
  have hS : ∀ x ∈ S, x < N := fun x hx =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hx : id x ≤ S.sup id)
  refine ⟨T.map σ, fun x => if x < N then c₁ x else c₂ (x - N), relabelHeads σ Y, ?_,
    Finset.card_map σ, hY.relabelHeads σ, fun x hx => if_pos (hS x hx), ?_⟩
  · refine Finset.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hx'
    have h : b + N < N := hS _ hx
    omega
  · rw [colour_relabelHeads]
    refine hY.colour_congr fun b _ => ?_
    change (if b + N < N then c₁ (b + N) else c₂ (b + N - N)) = c₂ b
    rw [if_neg (by omega), Nat.add_sub_cancel]

/-! ### The classes of products -/

theorem treeRep_mem_withLetters (c : ℕ → Fin n) {S : Finset ℕ} (j : Fin n) {X : HeadAlg K}
    (hX : LieOn S X) : treeRep c S j X ∈ withLetters K (endsOf S) :=
  mem_withLetters_of_mem_connectedReps (R := ∅) (μ := 0)
    (Or.inl ⟨c, j, X, ⟨hX, by simp⟩, rfl⟩)

theorem wheelRep_mem_withLetters (c : ℕ → Fin n) {S : Finset ℕ} {a : ℕ} (ha : a ∈ S)
    {X : HeadAlg K} (hX : LieOn S X) : wheelRep c S a X ∈ withLetters K (endsOf S) :=
  mem_withLetters_of_mem_connectedReps (R := ∅) (μ := 0)
    (Or.inr ⟨c, a, X, ha, ⟨hX, by simp⟩, rfl⟩)

theorem cls_br_eq_lie {S T : Finset ℕ} (hd : Disjoint S T) {x y : WordAlg K n}
    (hx : x ∈ withLetters K (endsOf S)) (hy : y ∈ withLetters K (endsOf T)) :
    cls K (br x y) = ⁅cls K x, cls K y⁆ := by
  rw [br, map_sub, cls_mul hd hx hy, cls_mul hd.symm hy hx, Ring.lie_def]

/-- The class of a tree with its tails in any order. -/
theorem cls_tree (c : ℕ → Fin n) {S : Finset ℕ} (j : Fin n) {X : HeadAlg K} (hX : LieOn S X)
    {l : List ℕ} (hl : l.Perm S.toList) :
    cls K (tailProd K c l * heads K j X) = treeMap K j (colour c X) := by
  have e := cls_tailProd_perm hl c (K := K) 1 (heads K j X)
  rw [one_mul, one_mul] at e
  rw [e, ← cls_treeRep c j hX]
  rfl

/-- The bracket of two trees. -/
theorem lie_treeMap_treeMap {d e : ℕ} {p q : FreeAlgebra K (Fin n)} (hp : p ∈ lieColour K n d)
    (hq : q ∈ lieColour K n e) (i j : Fin n) :
    ⁅treeMap K i p, treeMap K j q⁆ = (if i = j then treeMap K i ⁅p, q⁆ else 0) +
      treeMap K j (KV.polyTupleDer (Pi.single i p) q) -
      treeMap K i (KV.polyTupleDer (Pi.single j q) p) := by
  induction hp using Submodule.span_induction with
  | zero => simp
  | add p p' _ _ h h' =>
    simp only [Pi.single_add, map_add, LinearMap.add_apply, add_lie, h, h']
    split_ifs <;> abel
  | smul r p _ h =>
    simp only [Pi.single_smul, map_smul, LinearMap.smul_apply, smul_lie, h, smul_add, smul_sub,
      smul_ite, smul_zero]
  | mem p hp =>
    induction hq using Submodule.span_induction with
    | zero => simp
    | add q q' _ _ h h' =>
      simp only [Pi.single_add, map_add, LinearMap.add_apply, lie_add, h, h']
      split_ifs <;> abel
    | smul r q _ h =>
      simp only [Pi.single_smul, map_smul, LinearMap.smul_apply, lie_smul, h, smul_add, smul_sub,
        smul_ite, smul_zero]
    | mem q hq =>
      obtain ⟨S, c₁, X, -, hX, rfl⟩ := hp
      obtain ⟨T₀, c₂, Y₀, -, hY₀, rfl⟩ := hq
      obtain ⟨T, c, Y, hd, -, hY, hc, eY⟩ := exists_disjoint_colour c₁ c₂ S hY₀
      rw [← hX.colour_congr hc, ← eY, ← cls_treeRep c i hX, ← cls_treeRep c j hY,
        ← cls_br_eq_lie hd (treeRep_mem_withLetters c i hX) (treeRep_mem_withLetters c j hY),
        cls_br_trees_eq hX hY hd c i j]
      have hl := toList_append_perm hd
      have hg₁ := hY.graftSum hX c i (l := T.toList) (fun b hb => Finset.mem_toList.1 hb) hd.symm
      have hg₂ := hX.graftSum hY c j (l := S.toList) (fun b hb => Finset.mem_toList.1 hb) hd
      rw [Finset.union_comm T S] at hg₁
      rw [cls_tree c j hg₁ hl, cls_tree c i hg₂ (List.perm_append_comm.trans hl),
        colour_graftSum c i X hY, colour_graftSum c j Y hX, map_neg, map_neg, sub_neg_eq_add,
        ← sub_eq_add_neg]
      split_ifs with hij
      · subst hij
        rw [← map_br (heads K i), cls_tree c i (LieOn.br hd hX hY) hl, map_br]
        rfl
      · rw [br, (commute_heads_heads hij X Y).eq, sub_self, mul_zero, map_zero]

variable [CharZero K]

/-- The wheels do not depend on where the word is cut. -/
theorem wheelMap_mul_comm (p q : FreeAlgebra K (Fin n)) :
    wheelMap K (p * q) = wheelMap K (q * p) := by
  let B := FreeAlgebra.basisFreeMonoid K (Fin n)
  have h : ∀ w w' : FreeMonoid (Fin n), wheelMap K (B w * B w') = wheelMap K (B w' * B w) := by
    intro w w'
    obtain ⟨v, rfl⟩ := FreeMonoid.ofList.surjective w
    obtain ⟨v', rfl⟩ := FreeMonoid.ofList.surjective w'
    have hm : ∀ x y : FreeMonoid (Fin n), B x * B y = B (x * y) := fun x y => by
      simp only [B, FreeAlgebra.basisFreeMonoid_apply, map_mul]
    rw [hm, hm, ← FreeMonoid.ofList_append, ← FreeMonoid.ofList_append, wheelMap_basis,
      wheelMap_basis, ← List.rotate_append_length_eq v v', wheelClass_rotate]
  have h' : ∀ w, wheelMap K ∘ₗ LinearMap.mulLeft K (B w) =
      wheelMap K ∘ₗ LinearMap.mulRight K (B w) := fun w => B.ext fun w' => h w w'
  exact LinearMap.congr_fun (B.ext (fun w => (LinearMap.congr_fun (h' w) q)) :
    wheelMap K ∘ₗ LinearMap.mulRight K q = wheelMap K ∘ₗ LinearMap.mulLeft K q) p

/-- The bracket of a tree and the wheel of a word. -/
theorem lie_treeMap_wheelClass (c₁ : ℕ → Fin n) {S : Finset ℕ} {X : HeadAlg K} (hX : LieOn S X)
    (i : Fin n) (v : List (Fin n)) :
    ⁅treeMap K i (colour c₁ X), wheelClass K v⁆ = wheelMap K (KV.polyTupleDer
      (Pi.single i (colour c₁ X)) (FreeAlgebra.basisFreeMonoid K (Fin n) (FreeMonoid.ofList v))) := by
  obtain ⟨c, w, hw, hwS, hc, rfl⟩ := exists_colour_list c₁ S v
  rw [← hX.colour_congr hc]
  rcases List.eq_nil_or_concat w with rfl | ⟨u, a, rfl⟩
  · have h1 : FreeAlgebra.basisFreeMonoid K (Fin n) (FreeMonoid.ofList ([].map c)) = 1 := by
      rw [← colour_single, FreeMonoid.ofList_nil, ← MonoidAlgebra.one_def, map_one]
    rw [h1, KV.polyTupleDer_one, map_zero, List.map_nil]
    simp [wheelClass, StrandDiagram.wheelTerms]
  rw [List.concat_eq_append] at hw hwS ⊢
  obtain ⟨hu, -, hua⟩ := List.nodup_append.1 hw
  have hau : a ∉ u := fun e => hua a e a (List.mem_singleton_self a) rfl
  have haS : a ∉ S := hwS a (List.mem_append_right u (List.mem_singleton_self a))
  set T := insert a u.toFinset with hT
  have hY : LieOn T (comb K u a) := lieOn_comb hw
  have ha : a ∈ T := Finset.mem_insert_self _ _
  have hd : Disjoint S T := Finset.disjoint_right.2 fun x hx => hwS x (by
    simpa [hT, or_comm] using hx)
  have hTe : T.erase a = u.toFinset := Finset.erase_insert (by simpa using hau)
  have hL : (T.erase a).toList.Perm u := by
    rw [hTe]
    exact List.toFinset_toList hu
  have hw' : cls K (wheelRep c T a (comb K u a)) = wheelClass K ((u ++ [a]).map c) := by
    rw [wheelRep, cls_cut c ha hY (List.Perm.refl _), endsIn_comb hau, ← wheelMap_basis,
      ← colour_single, gen, MonoidAlgebra.single_mul_single, mul_one, FreeMonoid.ofList_append]
    rfl
  rw [← hw', ← cls_treeRep c i hX,
    ← cls_br_eq_lie hd (treeRep_mem_withLetters c i hX) (wheelRep_mem_withLetters c ha hY),
    cls_br_tree_wheel_eq hX hY hd c i ha]
  set L := (T.erase a).toList
  have hperm : (S.toList ++ L).Perm ((S ∪ T).erase a).toList := by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem haS]
    exact toList_append_perm (hd.mono_right (Finset.erase_subset _ _))
  have haU : a ∈ S ∪ T := Finset.mem_union_right _ ha
  have hLT : ∀ b ∈ L, b ∈ T := fun b hb => Finset.mem_of_mem_erase (Finset.mem_toList.1 hb)
  have hg : LieOn (S ∪ T) (graftSum X c i L (comb K u a)) := by
    rw [Finset.union_comm]
    exact hY.graftSum hX c i hLT hd.symm
  have hv : FreeAlgebra.basisFreeMonoid K (Fin n) (FreeMonoid.ofList ((u ++ [a]).map c)) =
      colour c (MonoidAlgebra.single (FreeMonoid.ofList u) (1 : K)) * FreeAlgebra.ι K (c a) := by
    rw [← colour_gen c, ← map_mul, ← colour_single, gen, MonoidAlgebra.single_mul_single,
      mul_one, FreeMonoid.ofList_append]
    rfl
  have m1 : cls K (tailProd K c (S.toList ++ L) *
      br (heads K (c a) (graftSum X c i L (comb K u a))) (tail K (c a) a)) =
        wheelMap K (-KV.polyTupleDer (Pi.single i (colour c X))
          (colour c (MonoidAlgebra.single (FreeMonoid.ofList u) 1)) *
          FreeAlgebra.ι K (c a)) := by
    rw [cls_cut c haU hg hperm]
    congr 1
    rw [graftSum_toList, map_sum, map_sum, ← colour_gen c,
      ← sum_colour_graft_single c i X hu, Finset.sum_mul, ← hTe]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbu : b ∈ u := by
      rw [hTe] at hb
      exact List.mem_toFinset.1 hb
    split_ifs
    · rw [endsIn_graft_comb hX haS hau (fun e => hau (e ▸ hbu))
        (hwS b (List.mem_append_left _ hbu)), map_mul]
    · simp
  rw [m1, hv, KV.polyTupleDer_mul, KV.polyTupleDer_ι, Pi.single_apply, map_add, neg_mul, map_neg,
    sub_neg_eq_add]
  by_cases hi : c a = i
  · subst hi
    have s := cls_br_site hX hY ha haS (c a) (tailProd K c (S.toList ++ L)) 1
    rw [mul_one, mul_one] at s
    have hgr := hY.graft hX ha hd.symm
    rw [Finset.union_comm] at hgr
    rw [s, cls_cut c haU ((LieOn.br hd hX hY).sub hgr) hperm, map_sub (endsIn K a),
      endsIn_br hX haS, endsIn_comb hau, endsIn_graft_self hX haS hau, map_sub (colour c),
      map_mul (colour c), map_mul (colour c), map_mul (colour c), map_mul (colour c), colour_gen,
      if_pos rfl, mul_sub, map_sub, map_sub]
    generalize KV.polyTupleDer (Pi.single (c a) (colour c X)) _ = D
    generalize colour c X = p
    generalize colour c (MonoidAlgebra.single (FreeMonoid.ofList u) (1 : K)) = r
    generalize FreeAlgebra.ι K (c a) = x
    rw [← wheelMap_mul_comm (r * x) p, mul_assoc r p x, mul_assoc r x p]
    abel
  · have c1 := commute_heads_heads (Ne.symm hi) X (comb K u a)
    have c2 := commute_heads_tail (K := K) (Ne.symm hi) X a
    have hc : Commute (heads K i X)
        (br (heads K (c a) (comb K u a)) (tail K (c a) a)) :=
      (c1.mul_right c2).sub_right (c2.mul_right c1)
    rw [if_neg hi, mul_zero, zero_mul, sub_self, mul_zero, map_zero, add_zero,
      show br (heads K i X) (br (heads K (c a) (comb K u a)) (tail K (c a) a)) = 0 from
        sub_eq_zero.2 hc.eq, mul_zero, map_zero, zero_add]

/-- The bracket of a tree and wheels. -/
theorem lie_treeMap_wheelMap {d : ℕ} {p : FreeAlgebra K (Fin n)} (hp : p ∈ lieColour K n d)
    (i : Fin n) (q : FreeAlgebra K (Fin n)) :
    ⁅treeMap K i p, wheelMap K q⁆ = wheelMap K (KV.polyTupleDer (Pi.single i p) q) := by
  induction hp using Submodule.span_induction with
  | zero => simp
  | add p p' _ _ h h' =>
    simp only [Pi.single_add, map_add, LinearMap.add_apply, add_lie, h, h']
  | smul r p _ h =>
    simp only [Pi.single_smul, map_smul, LinearMap.smul_apply, smul_lie, h]
  | mem p hp =>
    obtain ⟨S, c, X, -, hX, rfl⟩ := hp
    let φ : FreeAlgebra K (Fin n) →ₗ[K] ArrowAlgebra K n :=
      (LinearMap.mulLeft K (treeMap K i (colour c X)) -
        LinearMap.mulRight K (treeMap K i (colour c X))) ∘ₗ wheelMap K
    have h : φ = wheelMap K ∘ₗ KV.polyTupleDer (Pi.single i (colour c X)) :=
      (FreeAlgebra.basisFreeMonoid K (Fin n)).ext fun w => by
        obtain ⟨v, rfl⟩ := FreeMonoid.ofList.surjective w
        simp only [φ, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
          LinearMap.mulRight_apply, wheelMap_basis]
        exact lie_treeMap_wheelClass c hX i v
    exact LinearMap.congr_fun h q

/-- The wheels of two words commute. -/
theorem commute_wheelClass (v v' : List (Fin n)) :
    Commute (wheelClass K v) (wheelClass K v') := by
  rcases List.eq_nil_or_concat v with rfl | ⟨v₀, x, rfl⟩
  · simp [wheelClass, StrandDiagram.wheelTerms]
  rcases List.eq_nil_or_concat v' with rfl | ⟨v₁, y, rfl⟩
  · simp [wheelClass, StrandDiagram.wheelTerms]
  rw [List.concat_eq_append, List.concat_eq_append]
  obtain ⟨c, w, hw, -, -, e⟩ := exists_colour_list (fun _ => x) ∅ ((v₀ ++ [x]) ++ (v₁ ++ [y]))
  obtain ⟨w₀, w₁, rfl, e₀, e₁⟩ := List.map_eq_append_iff.1 e
  obtain ⟨u, a', rfl, eu, ea⟩ := List.map_eq_append_iff.1 e₀
  obtain ⟨u', b', rfl, eu', eb⟩ := List.map_eq_append_iff.1 e₁
  obtain ⟨a, rfl, -⟩ := List.map_eq_singleton_iff.1 ea
  obtain ⟨b, rfl, -⟩ := List.map_eq_singleton_iff.1 eb
  obtain ⟨hn₀, hn₁, hdis⟩ := List.nodup_append.1 hw
  set S := insert a u.toFinset
  set T := insert b u'.toFinset
  have hX : LieOn S (comb K u a) := lieOn_comb hn₀
  have hY : LieOn T (comb K u' b) := lieOn_comb hn₁
  have hd : Disjoint S T := Finset.disjoint_left.2 fun z hz hz' => hdis z
    (by simpa [S, or_comm] using hz) z (by simpa [T, or_comm] using hz') rfl
  have key : ∀ (u : List ℕ) (a : ℕ), (u ++ [a]).Nodup →
      cls K (wheelRep c (insert a u.toFinset) a (comb K u a)) = wheelClass K ((u ++ [a]).map c) := by
    intro u a hn
    have hau : a ∉ u := fun e =>
      (List.nodup_append.1 hn).2.2 a e a (List.mem_singleton_self a) rfl
    rw [wheelRep, cls_cut c (Finset.mem_insert_self _ _) (lieOn_comb hn) (List.Perm.refl _),
      endsIn_comb hau, ← wheelMap_basis, ← colour_single, gen, MonoidAlgebra.single_mul_single,
      mul_one, FreeMonoid.ofList_append]
    rfl
  rw [← e₀, ← e₁, ← key u a hn₀, ← key u' b hn₁, commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def,
    ← cls_br_eq_lie hd (wheelRep_mem_withLetters c (Finset.mem_insert_self _ _) hX)
      (wheelRep_mem_withLetters c (Finset.mem_insert_self _ _) hY)]
  exact cls_br_wheels hX hY hd c (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)

/-- The wheels commute. -/
theorem lie_wheelMap_wheelMap (p q : FreeAlgebra K (Fin n)) :
    ⁅wheelMap K p, wheelMap K q⁆ = 0 := by
  let B := FreeAlgebra.basisFreeMonoid K (Fin n)
  rw [Ring.lie_def, sub_eq_zero]
  have h : ∀ (w : FreeMonoid (Fin n)) (q : FreeAlgebra K (Fin n)),
      wheelMap K (B w) * wheelMap K q = wheelMap K q * wheelMap K (B w) := fun w q =>
    LinearMap.congr_fun (B.ext (fun w' => by
      obtain ⟨v, rfl⟩ := FreeMonoid.ofList.surjective w
      obtain ⟨v', rfl⟩ := FreeMonoid.ofList.surjective w'
      simp only [B, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        wheelMap_basis]
      exact (commute_wheelClass v v').eq) :
      LinearMap.mulLeft K (wheelMap K (B w)) ∘ₗ wheelMap K =
        LinearMap.mulRight K (wheelMap K (B w)) ∘ₗ wheelMap K) q
  exact LinearMap.congr_fun (B.ext (fun w => h w q) :
    LinearMap.mulRight K (wheelMap K q) ∘ₗ wheelMap K =
      LinearMap.mulLeft K (wheelMap K q) ∘ₗ wheelMap K) p

/-! ### Lowering a tree -/

omit [CharZero K]

variable (K) in
/-- A word goes to its tree with the heads on strand `j` below the tails. -/
noncomputable def lowerMap (j : Fin n) : FreeAlgebra K (Fin n) →ₗ[K] ArrowAlgebra K n :=
  (FreeAlgebra.basisFreeMonoid K (Fin n)).constr K fun v =>
    ArrowAlgebra.of K (StrandDiagram.lowerTree j (FreeMonoid.toList v))

theorem lowerMap_basis (j : Fin n) (v : List (Fin n)) :
    lowerMap K j (FreeAlgebra.basisFreeMonoid K (Fin n) (FreeMonoid.ofList v)) =
      ArrowAlgebra.of K (StrandDiagram.lowerTree j v) := by
  rw [lowerMap, Module.Basis.constr_basis, FreeMonoid.toList_ofList]

variable (K) in
/-- The part of the words that end with the letter `j`. -/
noncomputable def endsLetter (j : Fin n) : FreeAlgebra K (Fin n) →ₗ[K] FreeAlgebra K (Fin n) :=
  (FreeAlgebra.basisFreeMonoid K (Fin n)).constr K fun v =>
    if (FreeMonoid.toList v).getLast? = some j then FreeAlgebra.basisFreeMonoid K (Fin n) v else 0

theorem endsLetter_basis (j : Fin n) (v : List (Fin n)) :
    endsLetter K j (FreeAlgebra.basisFreeMonoid K (Fin n) (FreeMonoid.ofList v)) =
      if v.getLast? = some j then FreeAlgebra.basisFreeMonoid K (Fin n) (FreeMonoid.ofList v)
      else 0 := by
  rw [endsLetter, Module.Basis.constr_basis, FreeMonoid.toList_ofList]

/-- The lowered tree of a word of labels is the lowered tree of its word of strands. -/
theorem wordClass_lowerTree {u : List ℕ} (hu : u.Nodup) (c : ℕ → Fin n) (j : Fin n) :
    wordClass K (headWord j u * tailWord c u) =
      ArrowAlgebra.of K (StrandDiagram.lowerTree j (u.map c)) := by
  set σ : ℕ → ℕ := fun b => u.idxOf b with hσdef
  have hσ : ArrowWord.rename σ (toLists (headWord j u * tailWord c u)) =
      (StrandDiagram.lowerTree j (u.map c)).1 := by
    rw [(StrandDiagram.lowerTree_val j (u.map c)).1]
    funext m
    simp only [ArrowWord.rename, toLists_mul, toLists_tailWord, toLists_headWord, List.map_append,
      List.length_map, List.map_map]
    congr 1
    · unfold StrandDiagram.wordsOn
      split_ifs
      · rw [← map_idxOf_self hu, List.map_map, List.map_map]
        rfl
      · rfl
    · have h := map_idxOf_tailWord hu c u.length le_rfl m
      rw [List.take_length] at h
      exact h
  have hv : ArrowWord.IsValid (ArrowWord.rename σ (toLists (headWord j u * tailWord c u))) := by
    rw [hσ]
    exact (StrandDiagram.lowerTree j (u.map c)).2
  have hn : (letters (headWord j u * tailWord c u)).Nodup := by
    have := hv.nodup
    rw [letters_rename] at this
    exact this.of_map
  have hc : Complete (headWord j u * tailWord c u) := by
    refine ⟨hn, fun a => ?_⟩
    have h : ∀ x, x ∈ letters (headWord j u * tailWord c u) ↔
        x ∈ (u : Multiset ℕ).map Sum.inr + (u : Multiset ℕ).map Sum.inl := fun x => by
      rw [← letters_headWord j, ← letters_tailWord c, Multiset.coe_add, Multiset.mem_coe,
        mem_letters_mul, List.mem_append]
    simp [h]
  rw [wordClass_eq_of_rename K hc σ hv]
  exact congrArg (ArrowAlgebra.of K) (Subtype.ext (by rw [StrandDiagram.ofWord_val hv, hσ]))

/-- The class of a lowered tree with its tails in any order. -/
theorem cls_lowerTree (c : ℕ → Fin n) {S : Finset ℕ} (j : Fin n) {X : HeadAlg K}
    (hX : LieOn S X) {l : List ℕ} (hl : l.Perm S.toList) :
    cls K (heads K j X * tailProd K c l) = lowerMap K j (colour c X) := by
  suffices h : ∀ Y ∈ permSpan K S.val,
      cls K (heads K j Y * tailProd K c l) = lowerMap K j (colour c Y) from h X hX.mem_permSpan
  intro Y hY
  induction hY using Submodule.span_induction with
  | zero => simp
  | add Y Y' _ _ h h' => simp only [map_add, add_mul, h, h']
  | smul r Y _ h => simp only [map_smul, smul_mul_assoc, h]
  | mem Y hY =>
    obtain ⟨u, hu, rfl⟩ := hY
    have hp : l.Perm u := hl.trans (by rw [← Multiset.coe_eq_coe, Finset.coe_toList, hu])
    have hnd : u.Nodup := Multiset.coe_nodup.1 (hu ▸ S.nodup)
    have e := cls_tailProd_perm hp c (K := K)
      (heads K j (MonoidAlgebra.single (FreeMonoid.ofList u) 1)) 1
    rw [mul_one, mul_one] at e
    rw [e, tailProd_eq_single, heads_single_ofList, MonoidAlgebra.single_mul_single, mul_one,
      cls_single, one_smul, colour_single, lowerMap_basis, wordClass_lowerTree hnd]

/-- The words ending with the letter `j` end with one of the labels of colour `j`. -/
theorem endsLetter_colour (c : ℕ → Fin n) (j : Fin n) {T : Finset ℕ} {Z : HeadAlg K}
    (hZ : Z ∈ permSpan K T.val) :
    endsLetter K j (colour c Z) = ∑ b ∈ T, if c b = j then colour c (endsIn K b Z) else 0 := by
  induction hZ using Submodule.span_induction with
  | zero => simp
  | add Z Z' _ _ h h' =>
    rw [map_add, map_add, h, h', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  | smul r Z _ h =>
    rw [map_smul, map_smul, h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  | mem Z hZ =>
    obtain ⟨u, hu, rfl⟩ := hZ
    simp only [endsIn_single, apply_ite (colour c), map_zero]
    rw [colour_single, endsLetter_basis, List.getLast?_map]
    rcases List.eq_nil_or_concat u with rfl | ⟨u', b, rfl⟩
    · simp
    have hb : b ∈ T := by
      rw [← Finset.mem_val, ← hu]
      simp
    rw [List.concat_eq_append, List.getLast?_concat, Option.map_some,
      Finset.sum_eq_single b (fun d _ hd => ?_) (fun h => absurd hb h)]
    · by_cases h : c b = j
      · rw [if_pos h, if_pos rfl, if_pos (by rw [h])]
      · rw [if_neg h, if_neg (fun e => h (Option.some.inj e))]
    · rw [if_neg (fun e => hd (Option.some.inj e).symm)]
      simp

variable [CharZero K]

/-- A bracket of heads passes the tails on its strand at the price of wheels. -/
theorem cls_br_heads_tailProd (c : ℕ → Fin n) (j : Fin n) {S : Finset ℕ} {X : HeadAlg K}
    (hX : LieOn S X) (l₁ l : List ℕ) (hl : (l₁ ++ l).Perm S.toList) :
    cls K (tailProd K c l₁ * br (heads K j X) (tailProd K c l)) =
      (l.map fun b => if c b = j then wheelMap K (colour c (endsIn K b X)) else 0).sum := by
  induction l generalizing l₁ with
  | nil => simp [tailProd_nil, br]
  | cons b l ih =>
    have e := ih (l₁ ++ [b]) (by rwa [List.append_assoc, List.singleton_append])
    have hnd : (l₁ ++ b :: l).Nodup := hl.nodup_iff.2 S.nodup_toList
    have hbl : b ∉ l := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
    have hb : b ∈ S := Finset.mem_toList.1 (hl.mem_iff.1 (by simp))
    rw [List.map_cons, List.sum_cons, ← e, tailProd_cons, tailProd_append, tailProd_cons,
      tailProd_nil, mul_one]
    by_cases hc : c b = j
    · subst hc
      have w := cls_wheel_tailProd hX hb c (c b) hbl (tailProd K c l₁) 1
      have hp : (l₁ ++ l).Perm (S.erase b).toList := by
        have h1 : (b :: (l₁ ++ l)).Perm (b :: (S.erase b).toList) :=
          (List.perm_middle.symm.trans hl).trans
            ((Finset.toList_insert (Finset.notMem_erase b S)).symm.trans
              (by rw [Finset.insert_erase hb])).symm
        exact h1.cons_inv
      rw [if_pos rfl, ← cls_cut c hb hX hp, tailProd_append]
      simp only [br, mul_sub, sub_mul, map_sub, mul_one, mul_assoc] at w ⊢
      linear_combination (norm := abel) w
    · have hc' := commute_heads_tail (K := K) (Ne.symm hc) X b
      rw [if_neg hc, zero_add]
      congr 1
      rw [br, br, mul_assoc (tailProd K c l₁) (tail K (c b) b), mul_sub (tail K (c b) b),
        ← mul_assoc (tail K (c b) b) (heads K j X), ← hc'.eq]
      noncomm_ring

/-- A lowered tree is the tree plus the wheels of its words ending on its strand. -/
theorem lowerMap_sub_treeMap {d : ℕ} {p : FreeAlgebra K (Fin n)} (hp : p ∈ lieColour K n d)
    (j : Fin n) : lowerMap K j p - treeMap K j p = wheelMap K (endsLetter K j p) := by
  induction hp using Submodule.span_induction with
  | zero => simp
  | add p p' _ _ h h' =>
    simp only [map_add, ← h, ← h']
    abel
  | smul r p _ h => simp only [map_smul, ← h, smul_sub]
  | mem p hp =>
    obtain ⟨S, c, X, -, hX, rfl⟩ := hp
    have e := cls_br_heads_tailProd c j hX [] S.toList (List.Perm.refl _)
    rw [tailProd_nil, one_mul, br, map_sub, cls_lowerTree c j hX (List.Perm.refl _),
      cls_tree c j hX (List.Perm.refl _)] at e
    rw [e, endsLetter_colour c j hX.mem_permSpan, map_sum, ← Finset.sum_map_toList S]
    refine congrArg List.sum (List.map_congr_left fun b _ => ?_)
    split_ifs <;> simp

end StrandWords

end WFoamB
