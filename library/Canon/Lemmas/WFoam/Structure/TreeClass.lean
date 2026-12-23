import Canon.Lemmas.WFoam.Structure.Primitive
import Canon.Lemmas.WFoam.Weight.Trees
import Canon.Lemmas.KashiwaraVergne.FreeLie

/-!
# Trees as Lie polynomials

A tree with its head on strand `j` is determined by the Lie polynomial obtained from its
bracket of heads by giving each arrow the letter of the strand of its tail, and conversely
every Lie polynomial is obtained in this way from multilinear brackets.

## Main definitions

* `WFoamB.StrandWords.treeMap j`: the linear map sending a word to its tree with the heads on
  strand `j`.
* `WFoamB.StrandWords.colour c`: the polynomial of a combination of words of labels.

## Main results

* `WFoamB.StrandWords.cls_treeRep`: the class of a tree.
* `WFoamB.StrandWords.treeMap_mem_connected`: the trees of Lie polynomials are connected.
-/

namespace WFoamB

attribute [local instance] LieRing.ofAssociativeRing

namespace StrandWords

open StrandDiagram (tailWords wordsOn)

variable {n : ℕ} {K : Type*} [Field K]

/-- The tails of the arrows of a list, as a tuple of words. -/
def tailWord (c : ℕ → Fin n) (u : List ℕ) : Words n :=
  (u.map fun b => point (c b) (Sum.inl b)).prod

/-- The heads of the arrows of a list on strand `j`, as a tuple of words. -/
def headWord (j : Fin n) (u : List ℕ) : Words n :=
  FreeMonoid.lift (fun b => point j (Sum.inr b)) (FreeMonoid.ofList u)

theorem toLists_mul (w w' : Words n) (m : Fin n) :
    toLists (w * w') m = toLists w m ++ toLists w' m := rfl

theorem toLists_point (i m : Fin n) (x : Letter) :
    toLists (point i x) m = if m = i then [x] else [] := by
  unfold toLists point
  by_cases h : m = i
  · subst h
    rw [Pi.mulSingle_eq_same, if_pos rfl]
    rfl
  · rw [Pi.mulSingle_eq_of_ne h, if_neg h]
    rfl

theorem toLists_tailWord (c : ℕ → Fin n) (u : List ℕ) (m : Fin n) :
    toLists (tailWord c u) m = (u.filter fun b => c b = m).map Sum.inl := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    unfold tailWord at ih ⊢
    rw [List.map_cons, List.prod_cons, toLists_mul, ih, toLists_point, List.filter_cons]
    by_cases h : c a = m
    · simp [h]
    · simp [h, Ne.symm h]

theorem toLists_headWord (j : Fin n) (u : List ℕ) (m : Fin n) :
    toLists (headWord j u) m = wordsOn j (u.map Sum.inr) m := by
  induction u with
  | nil =>
    simp only [wordsOn, List.map_nil, ite_self]
    rfl
  | cons a u ih =>
    unfold headWord at ih ⊢
    rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of, toLists_mul, ih, toLists_point]
    unfold wordsOn
    split_ifs <;> rfl

theorem tailProd_eq_single (c : ℕ → Fin n) (u : List ℕ) :
    tailProd K c u = MonoidAlgebra.single (tailWord c u) 1 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [tailProd_cons, ih]
    unfold tail tailWord
    rw [MonoidAlgebra.single_mul_single, mul_one, List.map_cons, List.prod_cons]

theorem heads_single_ofList (j : Fin n) (u : List ℕ) :
    heads K j (MonoidAlgebra.single (FreeMonoid.ofList u) 1) =
      MonoidAlgebra.single (headWord j u) 1 :=
  heads_single j _ 1

theorem map_idxOf_self {u : List ℕ} (hu : u.Nodup) :
    u.map (fun b => u.idxOf b) = List.range u.length :=
  List.ext_getElem (by simp) fun i h₁ h₂ => by simp [hu.idxOf_getElem i (by simpa using h₁)]

/-- The tails of the first letters of a word, read as positions. -/
theorem map_idxOf_tailWord {l : List ℕ} (hl : l.Nodup) (c : ℕ → Fin n) (L : ℕ)
    (hL : L ≤ l.length) (m : Fin n) :
    ((l.take L).filter fun b => c b = m).map (fun b => Sum.inl (l.idxOf b)) =
      tailWords (l.map c) L m := by
  have e : (l.take L).map (fun b => l.idxOf b) = List.range L := by
    rw [List.map_take, map_idxOf_self hl, List.take_range, min_eq_left hL]
  unfold StrandDiagram.tailWords
  rw [← e, List.filter_map, List.map_map]
  refine congrArg (List.map _) (List.filter_congr fun b hb => decide_eq_decide.2 ?_)
  have hb' : b ∈ l := List.mem_of_mem_take hb
  simp only [List.getElem?_map, List.getElem?_idxOf hb', Option.map_some, Option.some.injEq]

/-- The tree of a word of labels is the tree of its word of strands. -/
theorem wordClass_tree {u : List ℕ} (hu : u.Nodup) (c : ℕ → Fin n) (j : Fin n) :
    wordClass K (tailWord c u * headWord j u) =
      ArrowAlgebra.of K (StrandDiagram.tree j (u.map c)) := by
  set σ : ℕ → ℕ := fun b => u.idxOf b with hσdef
  have hσ : ArrowWord.rename σ (toLists (tailWord c u * headWord j u)) =
      (StrandDiagram.tree j (u.map c)).1 := by
    rw [(StrandDiagram.tree_val j (u.map c)).1]
    funext m
    simp only [ArrowWord.rename, toLists_mul, toLists_tailWord, toLists_headWord, List.map_append,
      List.length_map, List.map_map]
    congr 1
    · have h := map_idxOf_tailWord hu c u.length le_rfl m
      rw [List.take_length] at h
      exact h
    · unfold StrandDiagram.wordsOn
      split_ifs
      · rw [← map_idxOf_self hu, List.map_map, List.map_map]
        rfl
      · rfl
  have hv : ArrowWord.IsValid (ArrowWord.rename σ (toLists (tailWord c u * headWord j u))) := by
    rw [hσ]
    exact (StrandDiagram.tree j (u.map c)).2
  have hn : (letters (tailWord c u * headWord j u)).Nodup := by
    have := hv.nodup
    rw [letters_rename] at this
    exact this.of_map
  have hc : Complete (tailWord c u * headWord j u) := by
    refine ⟨hn, fun a => ?_⟩
    simp only [mem_letters_mul]
    have h1 : ∀ x, x ∈ letters (tailWord c u) ↔ ∃ b ∈ u, x = Sum.inl b := fun x => by
      simp only [letters, ArrowWord.ends, List.mem_flatMap, toLists_tailWord, List.mem_finRange,
        true_and, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨m, b, ⟨hb, _⟩, e⟩ => ⟨b, hb, e.symm⟩,
        fun ⟨b, hb, e⟩ => ⟨c b, b, ⟨hb, rfl⟩, e.symm⟩⟩
    have h2 : ∀ x, x ∈ letters (headWord j u) ↔ ∃ b ∈ u, x = Sum.inr b := fun x => by
      simp only [letters, ArrowWord.ends, List.mem_flatMap, toLists_headWord, List.mem_finRange,
        true_and, StrandDiagram.wordsOn]
      exact ⟨fun ⟨m, hm⟩ => by
          split_ifs at hm
          · obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
            exact ⟨b, hb, e.symm⟩
          · exact absurd hm List.not_mem_nil,
        fun ⟨b, hb, e⟩ => ⟨j, by rw [if_pos rfl, e]; exact List.mem_map_of_mem hb⟩⟩
    simp [h1, h2]
  rw [wordClass_eq_of_rename K hc σ hv]
  exact congrArg (ArrowAlgebra.of K) (Subtype.ext (by rw [StrandDiagram.ofWord_val hv, hσ]))

/-! ### The maps of trees and the colouring -/

variable (K) in
/-- A word goes to its tree with the heads on strand `j`. -/
noncomputable def treeMap (j : Fin n) : FreeAlgebra K (Fin n) →ₗ[K] ArrowAlgebra K n :=
  (FreeAlgebra.basisFreeMonoid K (Fin n)).constr K fun v =>
    ArrowAlgebra.of K (StrandDiagram.tree j (FreeMonoid.toList v))

theorem treeMap_basis (j : Fin n) (v : List (Fin n)) :
    treeMap K j (FreeAlgebra.basisFreeMonoid K (Fin n) (FreeMonoid.ofList v)) =
      ArrowAlgebra.of K (StrandDiagram.tree j v) := by
  rw [treeMap, Module.Basis.constr_basis, FreeMonoid.toList_ofList]

/-- A label goes to the letter of its colour. -/
noncomputable def colour (c : ℕ → Fin n) : HeadAlg K →ₐ[K] FreeAlgebra K (Fin n) :=
  MonoidAlgebra.lift K (FreeAlgebra K (Fin n)) (FreeMonoid ℕ)
    (FreeMonoid.lift fun b => FreeAlgebra.ι K (c b))

theorem colour_gen (c : ℕ → Fin n) (a : ℕ) : colour c (gen K a) = FreeAlgebra.ι K (c a) := by
  unfold colour gen
  rw [MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_eval_of]

theorem colour_single (c : ℕ → Fin n) (u : List ℕ) :
    colour c (MonoidAlgebra.single (FreeMonoid.ofList u) (1 : K)) =
      FreeAlgebra.basisFreeMonoid K (Fin n) (FreeMonoid.ofList (u.map c)) := by
  unfold colour
  rw [MonoidAlgebra.lift_single, one_smul, FreeAlgebra.basisFreeMonoid_apply,
    FreeMonoid.lift_apply, FreeMonoid.lift_apply, FreeMonoid.toList_ofList,
    FreeMonoid.toList_ofList, List.map_map]
  rfl

theorem LieOn.colour_mem_lieSpan {S : Finset ℕ} {X : HeadAlg K} (hX : LieOn S X)
    (c : ℕ → Fin n) :
    colour c X ∈
      LieSubalgebra.lieSpan K (FreeAlgebra K (Fin n)) (Set.range (FreeAlgebra.ι K)) := by
  induction hX with
  | gen a => rw [colour_gen]; exact LieSubalgebra.subset_lieSpan (Set.mem_range_self _)
  | br _ _ _ hX hY => rw [map_br]; exact LieSubalgebra.lie_mem _ hX hY
  | zero S => rw [map_zero]; exact LieSubalgebra.zero_mem _
  | add _ _ hX hY => rw [map_add]; exact LieSubalgebra.add_mem _ hX hY
  | smul r _ h => rw [map_smul]; exact LieSubalgebra.smul_mem _ r h

variable (K) in
/-- The combinations of the words in the labels of a multiset, each once. -/
noncomputable def permSpan (M : Multiset ℕ) : Submodule K (HeadAlg K) :=
  Submodule.span K {x | ∃ u : List ℕ, (u : Multiset ℕ) = M ∧
    x = MonoidAlgebra.single (FreeMonoid.ofList u) 1}

theorem mul_mem_permSpan {M M' : Multiset ℕ} {X Y : HeadAlg K} (hX : X ∈ permSpan K M)
    (hY : Y ∈ permSpan K M') : X * Y ∈ permSpan K (M + M') := by
  have h : permSpan K M * permSpan K M' ≤ permSpan K (M + M') := by
    unfold permSpan
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩
    exact ⟨u ++ u', by rw [← hu, ← hu', Multiset.coe_add], by
      simp [MonoidAlgebra.single_mul_single, FreeMonoid.ofList_append]⟩
  exact h (Submodule.mul_mem_mul hX hY)

/-- A bracket on a set of labels contains each of them once. -/
theorem LieOn.mem_permSpan {S : Finset ℕ} {X : HeadAlg K} (hX : LieOn S X) :
    X ∈ permSpan K S.val := by
  induction hX with
  | gen a => exact Submodule.subset_span ⟨[a], rfl, rfl⟩
  | @br S T X Y hd _ _ hX hY =>
    rw [← Finset.disjUnion_eq_union S T hd, Finset.disjUnion_val]
    refine Submodule.sub_mem _ (mul_mem_permSpan hX hY) ?_
    rw [add_comm]
    exact mul_mem_permSpan hY hX
  | zero S => exact Submodule.zero_mem _
  | add _ _ hX hY => exact Submodule.add_mem _ hX hY
  | smul r _ h => exact Submodule.smul_mem _ r h

theorem LieOn.colour_mem_gradedPart {S : Finset ℕ} {X : HeadAlg K} (hX : LieOn S X)
    (c : ℕ → Fin n) : colour c X ∈ FreeAlgebra.gradedPart K (Fin n) S.card := by
  suffices h : permSpan K S.val ≤
      (FreeAlgebra.gradedPart K (Fin n) S.card).comap (colour (K := K) c).toLinearMap from
    h hX.mem_permSpan
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, hu, rfl⟩
  change colour c _ ∈ FreeAlgebra.gradedPart K (Fin n) S.card
  rw [colour_single]
  have hlen : (u.map c).length = S.card := by
    rw [List.length_map, Finset.card_def, ← hu, Multiset.coe_card]
  exact hlen ▸ FreeAlgebra.basisFreeMonoid_mem_gradedPart (FreeMonoid.ofList (u.map c))

/-- The class of a tree is the tree of its coloured bracket. -/
theorem cls_treeRep (c : ℕ → Fin n) {S : Finset ℕ} (j : Fin n) {X : HeadAlg K}
    (hX : LieOn S X) : cls K (treeRep c S j X) = treeMap K j (colour c X) := by
  suffices h : ∀ Y ∈ permSpan K S.val,
      cls K (treeRep c S j Y) = treeMap K j (colour c Y) from h X hX.mem_permSpan
  intro Y hY
  induction hY using Submodule.span_induction with
  | zero => simp [treeRep]
  | add Y Y' _ _ h h' => simp only [treeRep, map_add, mul_add] at h h' ⊢; rw [h, h']
  | smul r Y _ h => simp only [treeRep, map_smul, mul_smul_comm] at h ⊢; rw [h]
  | mem Y hY =>
    obtain ⟨u, hu, rfl⟩ := hY
    have hp : u.Perm S.toList := by
      rw [← Multiset.coe_eq_coe, hu, Finset.coe_toList]
    have hnd : u.Nodup := hp.nodup_iff.2 S.nodup_toList
    have e := cls_tailProd_perm hp c (K := K) 1
      (heads K j (MonoidAlgebra.single (FreeMonoid.ofList u) 1))
    rw [one_mul, one_mul] at e
    rw [treeRep, ← e, tailProd_eq_single, heads_single_ofList, MonoidAlgebra.single_mul_single,
      mul_one, cls_single, one_smul, colour_single, treeMap_basis, wordClass_tree hnd]

/-- The colourings of the multilinear brackets of a degree. -/
noncomputable def lieColour (K : Type*) [Field K] (n d : ℕ) : Submodule K (FreeAlgebra K (Fin n)) :=
  Submodule.span K {p | ∃ (S : Finset ℕ) (c : ℕ → Fin n) (X : HeadAlg K),
    S.card = d ∧ LieOn S X ∧ p = colour c X}

theorem colour_relabelHeads (c : ℕ → Fin n) (σ : ℕ → ℕ) (X : HeadAlg K) :
    colour c (relabelHeads σ X) = colour (fun a => c (σ a)) X := by
  induction X using MonoidAlgebra.induction_linear with
  | zero => simp
  | add X Y hX hY => simp only [map_add, hX, hY]
  | single w r =>
    obtain ⟨u, rfl⟩ := FreeMonoid.ofList.surjective w
    have e : MonoidAlgebra.single (FreeMonoid.ofList u) r =
        r • MonoidAlgebra.single (FreeMonoid.ofList u) (1 : K) := by
      rw [MonoidAlgebra.smul_single', mul_one]
    rw [e, map_smul, map_smul, map_smul, colour_single, relabelHeads,
      MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single, ← FreeMonoid.ofList_map,
      colour_single, List.map_map]
    rfl

theorem LieOn.colour_congr {S : Finset ℕ} {X : HeadAlg K} (hX : LieOn S X) {c c' : ℕ → Fin n}
    (h : ∀ a ∈ S, c a = c' a) : colour c X = colour c' X := by
  induction hX with
  | gen a => rw [colour_gen, colour_gen, h a (Finset.mem_singleton_self a)]
  | br _ _ _ hX hY =>
    rw [map_br, map_br, hX fun a ha => h a (Finset.mem_union_left _ ha),
      hY fun a ha => h a (Finset.mem_union_right _ ha)]
  | zero S => simp
  | add _ _ hX hY => rw [map_add, map_add, hX h, hY h]
  | smul r _ hX => rw [map_smul, map_smul, hX h]

theorem br_mem_lieColour {d e : ℕ} {p q : FreeAlgebra K (Fin n)} (hp : p ∈ lieColour K n d)
    (hq : q ∈ lieColour K n e) : ⁅p, q⁆ ∈ lieColour K n (d + e) := by
  induction hp using Submodule.span_induction with
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | add p p' _ _ h h' => rw [add_lie]; exact Submodule.add_mem _ h h'
  | smul r p _ h => rw [smul_lie]; exact Submodule.smul_mem _ r h
  | mem p hp =>
    induction hq using Submodule.span_induction with
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add q q' _ _ h h' => rw [lie_add]; exact Submodule.add_mem _ h h'
    | smul r q _ h => rw [lie_smul]; exact Submodule.smul_mem _ r h
    | mem q hq =>
      obtain ⟨S, c₁, X, hS, hX, rfl⟩ := hp
      obtain ⟨T, c₂, Y, hT, hY, rfl⟩ := hq
      set N := S.sup id + 1
      set σ : ℕ ↪ ℕ := ⟨(· + N), fun a b h => Nat.add_right_cancel h⟩
      have hd : Disjoint S (T.map σ) := Finset.disjoint_left.2 fun a ha hb => by
        obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hb
        have h1 : b + N ≤ S.sup id := Finset.le_sup (f := id) ha
        omega
      set c : ℕ → Fin n := fun a => if a ∈ S then c₁ a else c₂ (a - N)
      refine Submodule.subset_span ⟨S ∪ T.map σ, c, br X (relabelHeads σ Y), ?_,
        LieOn.br hd hX (hY.relabelHeads σ), ?_⟩
      · rw [Finset.card_union_of_disjoint hd, Finset.card_map, hS, hT]
      · rw [map_br, colour_relabelHeads]
        have e1 : colour c X = colour c₁ X := hX.colour_congr fun a ha => if_pos ha
        have e2 : colour (fun a => c (σ a)) Y = colour c₂ Y := hY.colour_congr fun a ha => by
          change (if a + N ∈ S then c₁ (a + N) else c₂ (a + N - N)) = c₂ a
          rw [if_neg (show a + N ∉ S from
              fun h => Finset.disjoint_left.1 hd h (Finset.mem_map_of_mem σ ha)),
            Nat.add_sub_cancel]
        rw [e1, e2]
        rfl

theorem lieColour_le_gradedPart (d : ℕ) :
    lieColour K n d ≤ FreeAlgebra.gradedPart K (Fin n) d :=
  Submodule.span_le.2 fun _ ⟨_, c, _, hS, hX, e⟩ => e ▸ hS ▸ hX.colour_mem_gradedPart c

/-- A homogeneous polynomial has no component in the other degrees. -/
theorem homogeneousComponent_of_mem_ne {i d : ℕ} {x : FreeAlgebra K (Fin n)}
    (hx : x ∈ FreeAlgebra.gradedPart K (Fin n) i) (h : i ≠ d) :
    FreeAlgebra.homogeneousComponent K (Fin n) d x = 0 := by
  rw [FreeAlgebra.gradedPart_eq_span_basis] at hx
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w, hw, rfl⟩ := ha
    rw [FreeAlgebra.homogeneousComponent_basis, if_neg fun e => h (hw.symm.trans e)]
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add, iha, ihb, add_zero]
  | smul r a _ iha => rw [map_smul, iha, smul_zero]

/-- A homogeneous Lie polynomial is the colouring of multilinear brackets. -/
theorem mem_lieColour {d : ℕ} {p : FreeAlgebra K (Fin n)}
    (hl : p ∈ LieSubalgebra.lieSpan K (FreeAlgebra K (Fin n)) (Set.range (FreeAlgebra.ι K)))
    (hd : p ∈ FreeAlgebra.gradedPart K (Fin n) d) : p ∈ lieColour K n d := by
  let L : LieSubalgebra K (FreeAlgebra K (Fin n)) :=
    { toSubmodule := ⨆ e, lieColour K n e
      lie_mem' := fun {x y} hx hy => by
        change ⁅x, y⁆ ∈ ⨆ e, lieColour K n e
        refine Submodule.iSup_induction (motive := fun x => ⁅x, y⁆ ∈ ⨆ e, lieColour K n e)
          _ hx (fun i x hx => ?_) (by rw [zero_lie]; exact Submodule.zero_mem _)
          (fun x x' h h' => by rw [add_lie]; exact Submodule.add_mem _ h h')
        refine Submodule.iSup_induction (motive := fun y => ⁅x, y⁆ ∈ ⨆ e, lieColour K n e)
          _ hy (fun j y hy => Submodule.mem_iSup_of_mem (i + j) (br_mem_lieColour hx hy))
          (by rw [lie_zero]; exact Submodule.zero_mem _)
          (fun y y' h h' => by rw [lie_add]; exact Submodule.add_mem _ h h') }
  have hp : p ∈ L := by
    refine LieSubalgebra.lieSpan_le.2 ?_ hl
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem 1
      (Submodule.subset_span ⟨{0}, fun _ => i, gen K 0, rfl, LieOn.gen 0,
        (colour_gen (K := K) (fun _ => i) 0).symm⟩)
  have key : ∀ x ∈ ⨆ e, lieColour K n e,
      FreeAlgebra.homogeneousComponent K (Fin n) d x ∈ lieColour K n d := fun x hx => by
    refine Submodule.iSup_induction (motive := fun x =>
      FreeAlgebra.homogeneousComponent K (Fin n) d x ∈ lieColour K n d) _ hx (fun i x hx => ?_)
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun x x' h h' => by rw [map_add]; exact Submodule.add_mem _ h h')
    by_cases h : i = d
    · subst h
      rwa [FreeAlgebra.homogeneousComponent_of_mem (lieColour_le_gradedPart i hx)]
    · rw [homogeneousComponent_of_mem_ne (lieColour_le_gradedPart i hx) h]
      exact Submodule.zero_mem _
  have := key p hp
  rwa [FreeAlgebra.homogeneousComponent_of_mem hd] at this

/-- The trees of Lie polynomials are connected. -/
theorem treeMap_mem_connected {d : ℕ} {p : FreeAlgebra K (Fin n)}
    (hl : p ∈ LieSubalgebra.lieSpan K (FreeAlgebra K (Fin n)) (Set.range (FreeAlgebra.ι K)))
    (hd : p ∈ FreeAlgebra.gradedPart K (Fin n) d) (j : Fin n) :
    treeMap K j p ∈ connected K ∅ 0 d := by
  suffices h : lieColour K n d ≤ (connected K ∅ 0 d).comap (treeMap K j) from
    h (mem_lieColour hl hd)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨S, c, X, rfl, hX, rfl⟩
  change treeMap K j (colour c X) ∈ connected K ∅ 0 S.card
  rw [← cls_treeRep c j hX]
  exact cls_mem_connected
    (Or.inl ⟨c, j, X, ⟨hX, fun r hr => absurd hr (Finset.notMem_empty r)⟩, rfl⟩)

end StrandWords

end WFoamB
