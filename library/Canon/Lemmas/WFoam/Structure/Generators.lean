import Canon.Lemmas.WFoam.Structure.Wheel

/-!
# Trees and wheels in the algebra of arrow diagrams on strands

A tree is a bracket of heads standing above the tails of its arrows; a wheel is the pair of a
bracket of heads with the tail of one of its arrows, the other tails standing below. The span of
their classes, the connected elements of a given number of arrows, is closed under the
commutator of the algebra `𝒜ˢʷ(↑ₙ)`: trees bracket to trees, a tree and a wheel to wheels, and
two wheels commute.

## Main results

* `WFoamB.StrandWords.cls_mul`: the class of a product without common arrows.
* `WFoamB.StrandWords.connected`: the span of the trees and the wheels with a given number of
  arrows and given numbers of legs on some strands.
* `WFoamB.StrandWords.mul_sub_mul_mem_connected`: it is closed under the commutator, the legs
  being kept on every strand with at most one.
-/

namespace WFoamB

namespace StrandWords

variable {n : ℕ} {K : Type*} [Field K]

/-! ### Products without common arrows -/

/-- The two ends of each arrow of a finite set. -/
def endsOf (S : Finset ℕ) : Multiset Letter := S.val.map Sum.inl + S.val.map Sum.inr

theorem mem_endsOf {S : Finset ℕ} {x : Letter} : x ∈ endsOf S ↔ Sum.elim id id x ∈ S := by
  cases x <;> simp [endsOf]

theorem complete_of_letters_eq {w : Words n} {S : Finset ℕ}
    (h : (letters w : Multiset Letter) = endsOf S) : Complete w := by
  have hn : (endsOf S).Nodup :=
    Multiset.nodup_add.2 ⟨S.nodup.map Sum.inl_injective, S.nodup.map Sum.inr_injective, by
      simp [Multiset.disjoint_left]⟩
  refine ⟨Multiset.coe_nodup.1 (h ▸ hn), fun a => ?_⟩
  rw [← Multiset.mem_coe, ← Multiset.mem_coe, h, mem_endsOf, mem_endsOf]
  rfl

/-- The class of a product of two combinations without common arrows is the product of the
classes. -/
theorem cls_mul {S T : Finset ℕ} (hd : Disjoint S T) {x y : WordAlg K n}
    (hx : x ∈ withLetters K (endsOf S)) (hy : y ∈ withLetters K (endsOf T)) :
    cls K (x * y) = cls K x * cls K y := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x x' _ _ h h' => rw [add_mul, map_add, map_add, add_mul, h, h']
  | smul c x _ h => rw [smul_mul_assoc, map_smul, map_smul, h, smul_mul_assoc]
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => simp
    | add y y' _ _ h h' => rw [mul_add, map_add, map_add, mul_add, h, h']
    | smul c y _ h => rw [mul_smul_comm, map_smul, map_smul, h, mul_smul_comm]
    | mem y hy =>
      obtain ⟨w', hw', rfl⟩ := hy
      rw [MonoidAlgebra.single_mul_single, mul_one, cls_single, cls_single, cls_single, one_smul,
        one_smul, one_smul]
      refine wordClass_mul K (complete_of_letters_eq hw) (complete_of_letters_eq hw')
        fun a ha ha' => ?_
      rw [← Multiset.mem_coe, hw, mem_endsOf] at ha
      rw [← Multiset.mem_coe, hw', mem_endsOf] at ha'
      exact Finset.disjoint_left.1 hd ha ha'

/-! ### Elements on different strands commute -/

theorem commute_single {w w' : Words n} (h : Commute w w') (c d : K) :
    Commute (MonoidAlgebra.single w c : WordAlg K n) (MonoidAlgebra.single w' d) := by
  unfold Commute SemiconjBy
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, h.eq, mul_comm c d]

theorem heads_single (i : Fin n) (w : FreeMonoid ℕ) (c : K) :
    heads K i (MonoidAlgebra.single w c) =
      MonoidAlgebra.single (FreeMonoid.lift (fun a => point i (Sum.inr a)) w) c := by
  unfold heads
  rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]

theorem commute_lift_point {i k : Fin n} (h : i ≠ k) (w : FreeMonoid ℕ) (y : Letter) :
    Commute (FreeMonoid.lift (fun a => point i (Sum.inr a)) w) (point k y) := by
  induction w using FreeMonoid.inductionOn' with
  | one => rw [map_one]; exact Commute.one_left _
  | of_mul a w ih =>
    rw [map_mul, FreeMonoid.lift_eval_of]
    exact (commute_point h _ _).mul_left ih

/-- Heads on one strand commute with a tail on another one. -/
theorem commute_heads_tail {i k : Fin n} (h : i ≠ k) (X : HeadAlg K) (b : ℕ) :
    Commute (heads K i X) (tail K k b) := by
  induction X using MonoidAlgebra.induction_linear with
  | zero => simp
  | add X Y hX hY => rw [map_add]; exact hX.add_left hY
  | single w c =>
    rw [heads_single]
    exact commute_single (commute_lift_point h w _) c 1

/-- Heads on different strands commute. -/
theorem commute_heads_heads {i k : Fin n} (h : i ≠ k) (X Y : HeadAlg K) :
    Commute (heads K i X) (heads K k Y) := by
  induction X using MonoidAlgebra.induction_linear with
  | zero => simp
  | add X Z hX hZ => rw [map_add]; exact hX.add_left hZ
  | single w c =>
    induction Y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add Y Z hY hZ => rw [map_add]; exact hY.add_right hZ
    | single v d =>
      rw [heads_single, heads_single]
      refine commute_single ?_ c d
      induction v using FreeMonoid.inductionOn' with
      | one => rw [map_one]; exact Commute.one_right _
      | of_mul a v ih =>
        rw [map_mul, FreeMonoid.lift_eval_of]
        exact (commute_lift_point h w _).mul_right ih

/-! ### Products of tails -/

variable (K) in
/-- The tails of the arrows of a list, each on the strand given by a colouring. -/
noncomputable def tailProd (c : ℕ → Fin n) (l : List ℕ) : WordAlg K n :=
  (l.map fun a => tail K (c a) a).prod

theorem tailProd_nil (c : ℕ → Fin n) : tailProd K c [] = 1 := rfl

theorem tailProd_cons (c : ℕ → Fin n) (a : ℕ) (l : List ℕ) :
    tailProd K c (a :: l) = tail K (c a) a * tailProd K c l := List.prod_cons

theorem tailProd_append (c : ℕ → Fin n) (l l' : List ℕ) :
    tailProd K c (l ++ l') = tailProd K c l * tailProd K c l' := by
  unfold tailProd
  rw [List.map_append, List.prod_append]

theorem tailProd_congr {c c' : ℕ → Fin n} {l : List ℕ} (h : ∀ a ∈ l, c a = c' a) :
    tailProd K c l = tailProd K c' l := by
  unfold tailProd
  rw [List.map_congr_left fun a ha => by rw [h a ha]]

/-- The order of tails does not matter. -/
theorem cls_tailProd_perm {l l' : List ℕ} (hl : l.Perm l') (c : ℕ → Fin n)
    (P Q : WordAlg K n) : cls K (P * tailProd K c l * Q) = cls K (P * tailProd K c l' * Q) := by
  induction hl generalizing P Q with
  | nil => rfl
  | cons a _ ih =>
    rw [tailProd_cons, tailProd_cons, ← mul_assoc P, ← mul_assoc P]
    exact ih (P * tail K (c a) a) Q
  | swap a b l =>
    rw [tailProd_cons, tailProd_cons, tailProd_cons, tailProd_cons]
    by_cases h : c a = c b
    · have t := cls_tc P (tailProd K c l * Q) (c a) b a
      rw [← h]
      simp only [mul_sub, sub_mul, map_sub, mul_assoc] at t ⊢
      exact sub_eq_zero.1 t
    · have hc : Commute (tail K (c a) a) (tail K (c b) b) :=
        commute_single (commute_point h _ _) 1 1
      rw [← mul_assoc (tail K (c b) b), ← hc.eq, mul_assoc (tail K (c a) a)]
  | trans _ _ ih₁ ih₂ => exact (ih₁ P Q).trans (ih₂ P Q)

/-- The sum of the grafts at the heads of the arrows of a list with tail on a given strand. -/
noncomputable def graftSum (X : HeadAlg K) (c : ℕ → Fin n) (i : Fin n) (l : List ℕ)
    (Z : HeadAlg K) : HeadAlg K :=
  ((l.filter fun b => c b = i).map fun b => graft X b Z).sum

theorem graftSum_cons (X : HeadAlg K) (c : ℕ → Fin n) (i : Fin n) (b : ℕ) (l : List ℕ)
    (Z : HeadAlg K) :
    graftSum X c i (b :: l) Z = (if c b = i then graft X b Z else 0) + graftSum X c i l Z := by
  unfold graftSum
  by_cases h : c b = i <;> simp [h]

theorem LieOn.graftSum {S T : Finset ℕ} {Z X : HeadAlg K} (hZ : LieOn T Z) (hX : LieOn S X)
    (c : ℕ → Fin n) (i : Fin n) {l : List ℕ} (hl : ∀ b ∈ l, b ∈ T) (h : Disjoint T S) :
    LieOn (T ∪ S) (StrandWords.graftSum X c i l Z) := by
  induction l with
  | nil => exact LieOn.zero _
  | cons b l ih =>
    rw [graftSum_cons]
    refine LieOn.add ?_ (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    split_ifs with hb
    · exact hZ.graft hX (hl b (List.mem_cons_self ..)) h
    · exact LieOn.zero _

/-- A bracket slides past tails whose heads are in another bracket above. -/
theorem cls_br_tailProd {S T : Finset ℕ} {X Z : HeadAlg K} (hX : LieOn S X) (hZ : LieOn T Z)
    (c : ℕ → Fin n) (i j : Fin n) {l : List ℕ} (hlT : ∀ b ∈ l, b ∈ T) (hlS : ∀ b ∈ l, b ∉ S)
    (P Q R : WordAlg K n) :
    cls K (P * br (heads K i X) (tailProd K c l) * Q * heads K j Z * R) =
      -cls K (P * tailProd K c l * Q * heads K j (graftSum X c i l Z) * R) := by
  induction l generalizing P with
  | nil => simp [tailProd_nil, br, graftSum]
  | cons b l ih =>
    have e := ih (fun x hx => hlT x (List.mem_cons_of_mem _ hx))
      (fun x hx => hlS x (List.mem_cons_of_mem _ hx)) (P * tail K (c b) b)
    rw [graftSum_cons, tailProd_cons]
    by_cases hb : c b = i
    · have s := cls_slide_lie hZ hX (hlT b (List.mem_cons_self ..)) (hlS b (List.mem_cons_self ..))
        i j P (tailProd K c l * Q) R
      rw [if_pos hb]
      rw [hb] at e ⊢
      simp only [br, map_add, mul_add, add_mul, mul_sub, sub_mul, map_sub, mul_assoc] at e s ⊢
      linear_combination (norm := abel) e + s
    · rw [if_neg hb, zero_add]
      have hc := commute_heads_tail (K := K) (Ne.symm hb) X b
      have h1 : br (heads K i X) (tail K (c b) b * tailProd K c l) =
          tail K (c b) b * br (heads K i X) (tailProd K c l) := by
        unfold br
        rw [mul_sub, ← mul_assoc, hc.eq, mul_assoc, mul_assoc]
      rw [h1]
      simp only [mul_assoc] at e ⊢
      exact e

/-- A wheel commutes with tails. -/
theorem cls_wheel_tailProd [CharZero K] {S : Finset ℕ} {X : HeadAlg K} (hX : LieOn S X) {a : ℕ}
    (ha : a ∈ S) (c : ℕ → Fin n) (s : Fin n) {l : List ℕ} (hl : a ∉ l) (P Q : WordAlg K n) :
    cls K (P * br (br (heads K s X) (tail K s a)) (tailProd K c l) * Q) = 0 := by
  induction l generalizing P with
  | nil => simp [tailProd_nil, br]
  | cons b l ih =>
    rw [List.mem_cons, not_or] at hl
    have e := ih hl.2 (P * tail K (c b) b)
    rw [tailProd_cons]
    by_cases hb : c b = s
    · have w := cls_wheel_tail hX ha hl.1 s P (tailProd K c l * Q)
      rw [hb] at e ⊢
      simp only [br, mul_sub, sub_mul, map_sub, mul_assoc] at e w ⊢
      linear_combination (norm := abel) e + w
    · have hc : Commute (br (heads K s X) (tail K s a)) (tail K (c b) b) := by
        have h1 := commute_heads_tail (K := K) (Ne.symm hb) X b
        have h2 : Commute (tail K s a) (tail K (c b) b) :=
          commute_single (commute_point (Ne.symm hb) _ _) 1 1
        exact (h1.mul_left h2).sub_left (h2.mul_left h1)
      have h3 : br (br (heads K s X) (tail K s a)) (tail K (c b) b * tailProd K c l) =
          tail K (c b) b * br (br (heads K s X) (tail K s a)) (tailProd K c l) := by
        generalize br (heads K s X) (tail K s a) = W at hc ⊢
        unfold br
        rw [mul_sub, ← mul_assoc, hc.eq, mul_assoc, mul_assoc]
      rw [h3]
      simp only [mul_assoc] at e ⊢
      exact e

/-! ### Trees and wheels -/

/-- The tree of a bracket `X` with its heads on strand `j` above the tails. -/
noncomputable def treeRep (c : ℕ → Fin n) (S : Finset ℕ) (j : Fin n) (X : HeadAlg K) :
    WordAlg K n :=
  tailProd K c S.toList * heads K j X

/-- The wheel of a bracket `X` cut at the tail of `a`, the other tails standing below. -/
noncomputable def wheelRep (c : ℕ → Fin n) (S : Finset ℕ) (a : ℕ) (X : HeadAlg K) :
    WordAlg K n :=
  tailProd K c (S.erase a).toList * br (heads K (c a) X) (tail K (c a) a)

variable (K) in
/-- The representatives of the connected diagrams on the arrows of a set: trees and wheels. The
legs of a tree are the strands of its tails and of its root, those of a wheel the strands of
its tails; on every strand `r` of `R` their number is `μ r`. -/
def connectedReps (R : Finset (Fin n)) (μ : Fin n → ℕ) (S : Finset ℕ) : Set (WordAlg K n) :=
  {x | ∃ (c : ℕ → Fin n) (j : Fin n) (X : HeadAlg K),
      (LieOn S X ∧ ∀ r ∈ R, (S.val.map c + {j}).count r = μ r) ∧ x = treeRep c S j X} ∪
    {x | ∃ (c : ℕ → Fin n) (a : ℕ) (X : HeadAlg K),
      a ∈ S ∧ (LieOn S X ∧ ∀ r ∈ R, (S.val.map c).count r = μ r) ∧ x = wheelRep c S a X}

theorem tailProd_mem_withLetters (c : ℕ → Fin n) (l : List ℕ) :
    tailProd K c l ∈ withLetters K ((l : Multiset ℕ).map Sum.inl) := by
  induction l with
  | nil => exact one_mem_withLetters
  | cons a l ih =>
    rw [tailProd_cons, ← Multiset.cons_coe, Multiset.map_cons, ← Multiset.singleton_add]
    exact mul_mem_withLetters (tail_mem_withLetters (c a) a) ih

theorem mem_withLetters_of_mem_connectedReps {R : Finset (Fin n)} {μ : Fin n → ℕ} {S : Finset ℕ}
    {x : WordAlg K n} (hx : x ∈ connectedReps K R μ S) : x ∈ withLetters K (endsOf S) := by
  rcases hx with ⟨c, j, X, ⟨hX, -⟩, rfl⟩ | ⟨c, a, X, ha, ⟨hX, -⟩, rfl⟩
  · have h := mul_mem_withLetters (tailProd_mem_withLetters (K := K) c S.toList)
      (hX.heads_mem_withLetters j)
    rwa [Finset.coe_toList] at h
  · have h := mul_mem_withLetters (tailProd_mem_withLetters (K := K) c (S.erase a).toList)
      (br_mem_withLetters (hX.heads_mem_withLetters (c a)) (tail_mem_withLetters (K := K) (c a) a))
    rw [Finset.coe_toList, Finset.erase_val] at h
    have e : (S.val.erase a).map Sum.inl + (S.val.map Sum.inr + {(Sum.inl a : Letter)}) =
        endsOf S := by
      unfold endsOf
      conv_rhs => rw [← Multiset.cons_erase ((show a ∈ S.val from ha))]
      rw [Multiset.map_cons, Multiset.map_cons, ← Multiset.singleton_add, ← Multiset.singleton_add]
      conv_lhs => rw [← Multiset.cons_erase ((show a ∈ S.val from ha)), Multiset.map_cons,
        Multiset.erase_cons_head, ← Multiset.singleton_add]
      abel
    rwa [e] at h

variable (K) in
/-- The span of the classes of the trees and the wheels with `d` arrows and with `μ r` legs on
every strand `r` of `R`. -/
noncomputable def connected (R : Finset (Fin n)) (μ : Fin n → ℕ) (d : ℕ) :
    Submodule K (ArrowAlgebra K n) :=
  Submodule.span K {y | ∃ (S : Finset ℕ) (x : WordAlg K n), S.card = d ∧
    x ∈ connectedReps K R μ S ∧ y = cls K x}

variable {R : Finset (Fin n)} {μ : Fin n → ℕ}

theorem cls_mem_connected {S : Finset ℕ} {x : WordAlg K n} (hx : x ∈ connectedReps K R μ S) :
    cls K x ∈ connected K R μ S.card :=
  Submodule.subset_span ⟨S, x, rfl, hx, rfl⟩

theorem cls_tree_mem_connected (c : ℕ → Fin n) (j : Fin n) {S : Finset ℕ} {X : HeadAlg K}
    (hX : LieOn S X) (hμ : ∀ r ∈ R, (S.val.map c + {j}).count r = μ r) {l : List ℕ}
    (hl : l.Perm S.toList) :
    cls K (tailProd K c l * heads K j X) ∈ connected K R μ S.card := by
  have e := cls_tailProd_perm hl c (K := K) 1 (heads K j X)
  rw [one_mul, one_mul] at e
  rw [e]
  exact cls_mem_connected (Or.inl ⟨c, j, X, ⟨hX, hμ⟩, rfl⟩)

theorem cls_wheel_mem_connected (c : ℕ → Fin n) {S : Finset ℕ} {a : ℕ} (ha : a ∈ S)
    {X : HeadAlg K} (hX : LieOn S X) (hμ : ∀ r ∈ R, (S.val.map c).count r = μ r) {l : List ℕ}
    (hl : l.Perm (S.erase a).toList) :
    cls K (tailProd K c l * br (heads K (c a) X) (tail K (c a) a)) ∈ connected K R μ S.card := by
  have e := cls_tailProd_perm hl c (K := K) 1 (br (heads K (c a) X) (tail K (c a) a))
  rw [one_mul, one_mul] at e
  rw [e]
  exact cls_mem_connected (Or.inr ⟨c, a, X, ha, ⟨hX, hμ⟩, rfl⟩)

/-! ### Relabelling -/

/-- The relabelling of a word of heads. -/
noncomputable def relabelHeads (σ : ℕ → ℕ) : HeadAlg K →ₐ[K] HeadAlg K :=
  MonoidAlgebra.mapDomainAlgHom K K (FreeMonoid.map σ)

theorem relabelHeads_gen (σ : ℕ → ℕ) (a : ℕ) : relabelHeads σ (gen K a) = gen K (σ a) := by
  unfold relabelHeads gen
  rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
  rfl

theorem LieOn.relabelHeads {S : Finset ℕ} {X : HeadAlg K} (hX : LieOn S X) (σ : ℕ ↪ ℕ) :
    LieOn (S.map σ) (StrandWords.relabelHeads σ X) := by
  induction hX with
  | gen a => rw [relabelHeads_gen, Finset.map_singleton]; exact LieOn.gen _
  | br h _ _ ihX ihY =>
    rw [map_br, Finset.map_union]
    exact LieOn.br ((Finset.disjoint_map σ).2 h) ihX ihY
  | zero S => rw [map_zero]; exact LieOn.zero _
  | add _ _ hX hY => rw [map_add]; exact hX.add hY
  | smul c _ h => rw [map_smul]; exact h.smul c

theorem relabel_heads (σ : ℕ → ℕ) (i : Fin n) (X : HeadAlg K) :
    relabel K σ (heads K i X) = heads K i (relabelHeads σ X) := by
  induction X using MonoidAlgebra.induction_linear with
  | zero => simp
  | add X Y hX hY => simp only [map_add, hX, hY]
  | single w c =>
    unfold relabel relabelHeads
    rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomainAlgHom_apply, heads_single,
      MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, heads_single]
    congr 1
    induction w using FreeMonoid.inductionOn' with
    | one => simp only [map_one]
    | of_mul a w ih =>
      simp only [map_mul, FreeMonoid.lift_eval_of, ih, relabel_point, FreeMonoid.map_of]
      rfl

theorem relabel_tailProd (σ : ℕ → ℕ) (c c' : ℕ → Fin n) (l : List ℕ)
    (h : ∀ a ∈ l, c' (σ a) = c a) :
    relabel K σ (tailProd K c l) = tailProd K c' (l.map σ) := by
  unfold tailProd
  rw [map_list_prod, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun a ha => ?_)
  simp only [Function.comp_apply, relabel_tail, h a ha]

/-- A connected class can be written on arrows with large labels. -/
theorem exists_connectedReps_shift {S : Finset ℕ} {x : WordAlg K n}
    (hx : x ∈ connectedReps K R μ S) (N : ℕ) :
    ∃ (S' : Finset ℕ) (x' : WordAlg K n), S'.card = S.card ∧ (∀ a ∈ S', N ≤ a) ∧
      x' ∈ connectedReps K R μ S' ∧ cls K x' = cls K x := by
  set σ : ℕ ↪ ℕ := ⟨(· + N), fun a b h => Nat.add_right_cancel h⟩
  have hperm : ∀ T : Finset ℕ, (T.toList.map σ).Perm (T.map σ).toList := fun T => by
    refine (List.perm_ext_iff_of_nodup ((T.nodup_toList).map σ.injective) (Finset.nodup_toList _)).2
      fun z => ?_
    simp
  refine ⟨S.map σ, ?_⟩
  have hlegs : ∀ c : ℕ → Fin n, (S.map σ).val.map (fun b => c (b - N)) = S.val.map c := fun c => by
    rw [Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun b _ => congrArg c (Nat.add_sub_cancel b N)
  rcases hx with ⟨c, j, X, ⟨hX, hμ⟩, rfl⟩ | ⟨c, a, X, ha, ⟨hX, hμ⟩, rfl⟩
  · refine ⟨treeRep (fun b => c (b - N)) (S.map σ) j (relabelHeads σ X), Finset.card_map σ, ?_,
      Or.inl ⟨_, _, _, ⟨hX.relabelHeads σ, fun r hr => by rw [hlegs c]; exact hμ r hr⟩, rfl⟩, ?_⟩
    · intro b hb
      obtain ⟨b', -, rfl⟩ := Finset.mem_map.1 hb
      exact Nat.le_add_left N b'
    · conv_rhs => rw [← cls_relabel (σ := σ) σ.injective]
      unfold treeRep
      rw [map_mul (relabel K (n := n) σ), relabel_tailProd σ c (fun b => c (b - N)) _
        (fun b _ => congrArg c (Nat.add_sub_cancel b N)),
        relabel_heads]
      have e := cls_tailProd_perm (hperm S) (fun b => c (b - N)) (K := K) 1
        (heads K j (relabelHeads σ X))
      rw [one_mul, one_mul] at e
      exact e.symm
  · refine ⟨wheelRep (fun b => c (b - N)) (S.map σ) (σ a) (relabelHeads σ X), Finset.card_map σ,
      ?_, Or.inr ⟨_, _, _, Finset.mem_map_of_mem σ ha,
        ⟨hX.relabelHeads σ, fun r hr => by rw [hlegs c]; exact hμ r hr⟩, rfl⟩, ?_⟩
    · intro b hb
      obtain ⟨b', -, rfl⟩ := Finset.mem_map.1 hb
      exact Nat.le_add_left N b'
    · conv_rhs => rw [← cls_relabel (σ := σ) σ.injective]
      unfold wheelRep
      rw [map_mul (relabel K (n := n) σ), relabel_tailProd σ c (fun b => c (b - N)) _
        (fun b _ => congrArg c (Nat.add_sub_cancel b N)), map_br,
        relabel_heads, relabel_tail, ← Finset.map_erase]
      have e := cls_tailProd_perm (hperm (S.erase a)) (fun b => c (b - N)) (K := K) 1
        (br (heads K (c a) (relabelHeads σ X)) (tail K (c a) (σ a)))
      rw [one_mul, one_mul] at e
      have hca : c (σ a - N) = c a := congrArg c (Nat.add_sub_cancel a N)
      simp only [hca]
      exact e.symm

/-! ### Commutators -/

/-- The commutator of a bracket with the pair of a bracket and a tail is a pair. -/
theorem cls_br_site {S T : Finset ℕ} {X Y : HeadAlg K} (hX : LieOn S X) (hY : LieOn T Y) {a : ℕ}
    (ha : a ∈ T) (haS : a ∉ S) (i : Fin n) (P Q : WordAlg K n) :
    cls K (P * br (heads K i X) (br (heads K i Y) (tail K i a)) * Q) =
      cls K (P * br (heads K i (br X Y - graft X a Y)) (tail K i a) * Q) := by
  have g1 := cls_slide_lie' hY hX ha haS i i P 1 Q
  have g2 := cls_slide_lie hY hX ha haS i i P 1 Q
  simp only [br, map_sub, map_mul, mul_sub, sub_mul, mul_one, mul_assoc] at g1 g2 ⊢
  linear_combination (norm := abel) g1 - g2

/-- The tails of two disjoint sets, in a colouring that restricts to the two colourings. -/
theorem exists_colouring {S T : Finset ℕ} (h : Disjoint S T) (c₁ c₂ : ℕ → Fin n) :
    ∃ c : ℕ → Fin n, (∀ a ∈ S, c a = c₁ a) ∧ ∀ a ∈ T, c a = c₂ a :=
  ⟨fun a => if a ∈ S then c₁ a else c₂ a, fun _ ha => if_pos ha,
    fun _ ha => if_neg (Finset.disjoint_right.1 h ha)⟩

theorem toList_append_perm {S T : Finset ℕ} (h : Disjoint S T) :
    (S.toList ++ T.toList).Perm (S ∪ T).toList := by
  refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).2 fun z => by simp
  exact List.nodup_append.2 ⟨S.nodup_toList, T.nodup_toList, fun x hx y hy e =>
    Finset.disjoint_left.1 h (Finset.mem_toList.1 hx) (e ▸ Finset.mem_toList.1 hy)⟩

theorem count_map_union {S T : Finset ℕ} (h : Disjoint S T) (c : ℕ → Fin n) (r : Fin n) :
    ((S ∪ T).val.map c).count r = (S.val.map c).count r + (T.val.map c).count r := by
  rw [← Finset.disjUnion_eq_union S T h, ← Multiset.count_add, ← Multiset.map_add]
  rfl

theorem one_le_count_map {S : Finset ℕ} {b : ℕ} (hb : b ∈ S) (c : ℕ → Fin n) :
    1 ≤ (S.val.map c).count (c b) :=
  Multiset.one_le_count_iff_mem.2 (Multiset.mem_map_of_mem c hb)

theorem graftSum_eq_zero (X : HeadAlg K) {c : ℕ → Fin n} {i : Fin n} {l : List ℕ}
    (h : ∀ b ∈ l, c b ≠ i) (Z : HeadAlg K) : graftSum X c i l Z = 0 := by
  unfold graftSum
  rw [List.filter_eq_nil_iff.2 fun b hb => by simp [h b hb]]
  rfl

/-- The commutator of two trees, by sliding each bracket past the tails of the other. -/
theorem cls_br_trees_eq {S T : Finset ℕ} {X Y : HeadAlg K} (hX : LieOn S X) (hY : LieOn T Y)
    (h : Disjoint S T) (c : ℕ → Fin n) (i j : Fin n) :
    cls K (br (treeRep c S i X) (treeRep c T j Y)) =
      cls K (tailProd K c (S.toList ++ T.toList) * br (heads K i X) (heads K j Y)) -
        cls K (tailProd K c (S.toList ++ T.toList) * heads K j (graftSum X c i T.toList Y)) +
        cls K (tailProd K c (T.toList ++ S.toList) * heads K i (graftSum Y c j S.toList X)) := by
  have e1 := cls_br_tailProd hX hY c i j (l := T.toList) (fun b hb => Finset.mem_toList.1 hb)
    (fun b hb => Finset.disjoint_right.1 h (Finset.mem_toList.1 hb)) (tailProd K c S.toList) 1 1
  have e2 := cls_br_tailProd hY hX c j i (l := S.toList) (fun b hb => Finset.mem_toList.1 hb)
    (fun b hb => Finset.disjoint_left.1 h (Finset.mem_toList.1 hb)) (tailProd K c T.toList) 1 1
  have p1 := cls_tailProd_perm
    (List.perm_append_comm : (T.toList ++ S.toList).Perm (S.toList ++ T.toList)) c (K := K) 1
    (heads K j Y * heads K i X)
  simp only [tailProd_append, br, treeRep, mul_sub, sub_mul, map_sub, mul_one, one_mul,
    mul_assoc] at e1 e2 p1 ⊢
  linear_combination (norm := abel) e1 - e2 - p1

theorem cls_br_trees {S T : Finset ℕ} {X Y : HeadAlg K} (hX : LieOn S X) (hY : LieOn T Y)
    (h : Disjoint S T) (c : ℕ → Fin n) (i j : Fin n)
    (hμ : ∀ r ∈ R, (S.val.map c + {i}).count r + (T.val.map c + {j}).count r = μ r ∧ μ r ≤ 1) :
    cls K (br (treeRep c S i X) (treeRep c T j Y)) ∈ connected K R μ (S ∪ T).card := by
  have hl := toList_append_perm h
  have hX' := hY.graftSum hX c i (l := T.toList) (fun b hb => Finset.mem_toList.1 hb) h.symm
  have hY' := hX.graftSum hY c j (l := S.toList) (fun b hb => Finset.mem_toList.1 hb) h
  rw [Finset.union_comm T S] at hX'
  have t1 : cls K (tailProd K c (S.toList ++ T.toList) *
      heads K j (graftSum X c i T.toList Y)) ∈ connected K R μ (S ∪ T).card := by
    by_cases hi : ∀ b ∈ T.toList, c b ≠ i
    · rw [graftSum_eq_zero X hi, map_zero, mul_zero, map_zero]
      exact Submodule.zero_mem _
    simp only [not_forall, not_not] at hi
    obtain ⟨b, hb, rfl⟩ := hi
    refine cls_tree_mem_connected c j hX' (fun r hr => ?_) hl
    have h2 := hμ r hr
    simp only [Multiset.count_add, Multiset.count_singleton, count_map_union h] at h2 ⊢
    by_cases hbr : r = c b
    · have h3 := one_le_count_map (Finset.mem_toList.1 hb) c
      rw [← hbr] at h3
      rw [if_pos hbr] at h2
      omega
    · rw [if_neg hbr] at h2
      omega
  have t2 : cls K (tailProd K c (T.toList ++ S.toList) *
      heads K i (graftSum Y c j S.toList X)) ∈ connected K R μ (S ∪ T).card := by
    by_cases hj : ∀ b ∈ S.toList, c b ≠ j
    · rw [graftSum_eq_zero Y hj, map_zero, mul_zero, map_zero]
      exact Submodule.zero_mem _
    simp only [not_forall, not_not] at hj
    obtain ⟨b, hb, rfl⟩ := hj
    refine cls_tree_mem_connected c i hY' (fun r hr => ?_) (List.perm_append_comm.trans hl)
    have h2 := hμ r hr
    simp only [Multiset.count_add, Multiset.count_singleton, count_map_union h] at h2 ⊢
    by_cases hbr : r = c b
    · have h3 := one_le_count_map (Finset.mem_toList.1 hb) c
      rw [← hbr] at h3
      rw [if_pos hbr] at h2
      omega
    · rw [if_neg hbr] at h2
      omega
  have t3 : cls K (tailProd K c (S.toList ++ T.toList) * br (heads K i X) (heads K j Y)) ∈
      connected K R μ (S ∪ T).card := by
    by_cases hij : i = j
    · subst hij
      rw [← map_br]
      refine cls_tree_mem_connected c i (LieOn.br h hX hY) (fun r hr => ?_) hl
      have h2 := hμ r hr
      simp only [Multiset.count_add, Multiset.count_singleton, count_map_union h] at h2 ⊢
      split_ifs at h2 ⊢ <;> omega
    · rw [br, (commute_heads_heads hij X Y).eq, sub_self, mul_zero, map_zero]
      exact Submodule.zero_mem _
  rw [cls_br_trees_eq hX hY h c i j]
  exact Submodule.add_mem _ (Submodule.sub_mem _ t3 t1) t2

variable [CharZero K]

/-- The commutator of a tree and a wheel, by sliding the tree past the tails of the wheel. -/
theorem cls_br_tree_wheel_eq {S T : Finset ℕ} {X Y : HeadAlg K} (hX : LieOn S X)
    (hY : LieOn T Y) (h : Disjoint S T) (c : ℕ → Fin n) (i : Fin n) {a : ℕ} (ha : a ∈ T) :
    cls K (br (treeRep c S i X) (wheelRep c T a Y)) =
      cls K (tailProd K c (S.toList ++ (T.erase a).toList) *
          br (heads K i X) (br (heads K (c a) Y) (tail K (c a) a))) -
        cls K (tailProd K c (S.toList ++ (T.erase a).toList) *
          br (heads K (c a) (graftSum X c i (T.erase a).toList Y)) (tail K (c a) a)) := by
  have haS : a ∉ S := Finset.disjoint_right.1 h ha
  set L := (T.erase a).toList
  have hLT : ∀ b ∈ L, b ∈ T := fun b hb =>
    Finset.mem_of_mem_erase (Finset.mem_toList.1 hb)
  have hLS : ∀ b ∈ L, b ∉ S := fun b hb => Finset.disjoint_right.1 h (hLT b hb)
  have e1 := cls_br_tailProd hX hY c i (c a) hLT hLS (tailProd K c S.toList) 1 (tail K (c a) a)
  have e2 := cls_br_tailProd hX hY c i (c a) hLT hLS (tailProd K c S.toList) (tail K (c a) a) 1
  have w := cls_wheel_tailProd hY ha c (c a) (l := S.toList)
    (fun hm => haS (Finset.mem_toList.1 hm)) (tailProd K c L) (heads K i X)
  have p := cls_tailProd_perm
    (List.perm_append_comm : (L ++ S.toList).Perm (S.toList ++ L)) c (K := K) 1
    (br (heads K (c a) Y) (tail K (c a) a) * heads K i X)
  simp only [tailProd_append, br, treeRep, wheelRep, L, mul_sub, sub_mul, map_sub, mul_one,
    one_mul, mul_assoc] at e1 e2 w p ⊢
  linear_combination (norm := abel) e1 - e2 - w - p

theorem cls_br_tree_wheel {S T : Finset ℕ} {X Y : HeadAlg K} (hX : LieOn S X) (hY : LieOn T Y)
    (h : Disjoint S T) (c : ℕ → Fin n) (i : Fin n) {a : ℕ} (ha : a ∈ T)
    (hμ : ∀ r ∈ R, (S.val.map c + {i}).count r + (T.val.map c).count r = μ r ∧ μ r ≤ 1) :
    cls K (br (treeRep c S i X) (wheelRep c T a Y)) ∈ connected K R μ (S ∪ T).card := by
  have haS : a ∉ S := Finset.disjoint_right.1 h ha
  set L := (T.erase a).toList
  have hLT : ∀ b ∈ L, b ∈ T := fun b hb =>
    Finset.mem_of_mem_erase (Finset.mem_toList.1 hb)
  have hperm : (S.toList ++ L).Perm ((S ∪ T).erase a).toList := by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem haS]
    exact toList_append_perm (h.mono_right (Finset.erase_subset _ _))
  have haU : a ∈ S ∪ T := Finset.mem_union_right _ ha
  have hlegs : ∀ b ∈ T, c b = i → ∀ r ∈ R, ((S ∪ T).val.map c).count r = μ r := by
    intro b hb hbi r hr
    have h2 := hμ r hr
    simp only [Multiset.count_add, Multiset.count_singleton, count_map_union h] at h2 ⊢
    by_cases hbr : r = i
    · have h3 := one_le_count_map hb c
      rw [hbi, ← hbr] at h3
      rw [if_pos hbr] at h2
      omega
    · rw [if_neg hbr] at h2
      omega
  have m1 : cls K (tailProd K c (S.toList ++ L) *
      br (heads K (c a) (graftSum X c i L Y)) (tail K (c a) a)) ∈
        connected K R μ (S ∪ T).card := by
    by_cases hi : ∀ b ∈ L, c b ≠ i
    · rw [graftSum_eq_zero X hi, map_zero, br, zero_mul, mul_zero, sub_zero, mul_zero, map_zero]
      exact Submodule.zero_mem _
    simp only [not_forall, not_not] at hi
    obtain ⟨b, hb, hbi⟩ := hi
    exact cls_wheel_mem_connected c haU
      (show LieOn (S ∪ T) (graftSum X c i L Y) by
        rw [Finset.union_comm]; exact hY.graftSum hX c i hLT h.symm)
      (hlegs b (hLT b hb) hbi) hperm
  have m2 : cls K (tailProd K c (S.toList ++ L) *
      br (heads K i X) (br (heads K (c a) Y) (tail K (c a) a))) ∈
        connected K R μ (S ∪ T).card := by
    by_cases hi : i = c a
    · subst hi
      have s := cls_br_site hX hY ha haS (c a) (tailProd K c (S.toList ++ L)) 1
      rw [mul_one, mul_one] at s
      rw [s]
      refine cls_wheel_mem_connected c haU ?_ (hlegs a ha rfl) hperm
      have hg := hY.graft hX ha h.symm
      rw [Finset.union_comm] at hg
      exact (LieOn.br h hX hY).sub hg
    · have c1 := commute_heads_heads hi X Y
      have c2 := commute_heads_tail (K := K) hi X a
      have hc : Commute (heads K i X) (br (heads K (c a) Y) (tail K (c a) a)) :=
        (c1.mul_right c2).sub_right (c2.mul_right c1)
      generalize br (heads K (c a) Y) (tail K (c a) a) = W at hc ⊢
      rw [br, hc.eq, sub_self, mul_zero, map_zero]
      exact Submodule.zero_mem _
  rw [cls_br_tree_wheel_eq hX hY h c i ha]
  exact Submodule.sub_mem _ m2 m1

theorem cls_br_wheels {S T : Finset ℕ} {X Y : HeadAlg K} (hX : LieOn S X) (hY : LieOn T Y)
    (h : Disjoint S T) (c : ℕ → Fin n) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ T) :
    cls K (br (wheelRep c S a X) (wheelRep c T b Y)) = 0 := by
  have hab : a ≠ b := fun e => Finset.disjoint_left.1 h ha (e ▸ hb)
  set L := (S.erase a).toList
  set M := (T.erase b).toList
  have w1 := cls_wheel_tailProd hX ha c (c a) (l := M)
    (fun hm => Finset.disjoint_left.1 h ha (Finset.mem_of_mem_erase (Finset.mem_toList.1 hm)))
    (tailProd K c L) (br (heads K (c b) Y) (tail K (c b) b))
  have w2 := cls_wheel_tailProd hY hb c (c b) (l := L)
    (fun hm => Finset.disjoint_left.1 h (Finset.mem_of_mem_erase (Finset.mem_toList.1 hm)) hb)
    (tailProd K c M) (br (heads K (c a) X) (tail K (c a) a))
  have p := cls_tailProd_perm
    (List.perm_append_comm : (M ++ L).Perm (L ++ M)) c (K := K) 1
    (br (heads K (c b) Y) (tail K (c b) b) * br (heads K (c a) X) (tail K (c a) a))
  have z : cls K (tailProd K c (L ++ M) *
      br (br (heads K (c a) X) (tail K (c a) a)) (br (heads K (c b) Y) (tail K (c b) b))) = 0 := by
    by_cases hst : c a = c b
    · set P := tailProd K c (L ++ M)
      rw [hst]
      set s := c b
      have hbS : b ∉ S := Finset.disjoint_right.1 h hb
      have haT : a ∉ T := Finset.disjoint_left.1 h ha
      have u1 := cls_wheel_tail hX ha hab s (P * heads K s Y) 1
      have u2 := cls_wheel_tail hX ha hab s P (heads K s Y)
      have s1 := cls_br_site hY hX ha haT s P (tail K s b)
      have s2 := cls_br_site hY hX ha haT s (P * tail K s b) 1
      have hg := hX.graft hY ha h
      rw [Finset.union_comm] at hg
      have u3 := cls_wheel_tail ((LieOn.br h.symm hY hX).sub hg)
        (Finset.mem_union_right _ ha) hab s P 1
      simp only [br, mul_sub, sub_mul, map_sub, mul_one, mul_assoc] at u1 u2 u3 s1 s2 ⊢
      linear_combination (norm := abel) -s1 + s2 + u1 - u2 - u3
    · have c1 := commute_heads_heads hst X Y
      have c2 := commute_heads_tail (K := K) hst X b
      have c3 := (commute_heads_tail (K := K) (Ne.symm hst) Y a).symm
      have c4 : Commute (tail K (c a) a) (tail K (c b) b) :=
        commute_single (commute_point hst _ _) 1 1
      have d1 : Commute (br (heads K (c a) X) (tail K (c a) a)) (heads K (c b) Y) :=
        (c1.mul_left c3).sub_left (c3.mul_left c1)
      have d2 : Commute (br (heads K (c a) X) (tail K (c a) a)) (tail K (c b) b) :=
        (c2.mul_left c4).sub_left (c4.mul_left c2)
      have hc : Commute (br (heads K (c a) X) (tail K (c a) a))
          (br (heads K (c b) Y) (tail K (c b) b)) :=
        (d1.mul_right d2).sub_right (d2.mul_right d1)
      generalize br (heads K (c a) X) (tail K (c a) a) = W at hc ⊢
      generalize br (heads K (c b) Y) (tail K (c b) b) = W' at hc ⊢
      rw [br, hc.eq, sub_self, mul_zero, map_zero]
  simp only [tailProd_append, br, wheelRep, L, M, mul_sub, sub_mul, map_sub, one_mul,
    mul_assoc] at w1 w2 p z ⊢
  linear_combination (norm := abel) z + w1 - w2 - p

/-- The connected classes are closed under the commutator. -/
theorem mul_sub_mul_mem_connected {μ₁ μ₂ : Fin n → ℕ} (hμ : ∀ r ∈ R, μ₁ r + μ₂ r = μ r ∧ μ r ≤ 1)
    {d e : ℕ} {y z : ArrowAlgebra K n} (hy : y ∈ connected K R μ₁ d)
    (hz : z ∈ connected K R μ₂ e) : y * z - z * y ∈ connected K R μ (d + e) := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add y y' _ _ h h' =>
    rw [add_mul, mul_add, add_sub_add_comm]
    exact Submodule.add_mem _ h h'
  | smul r y _ h =>
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    exact Submodule.smul_mem _ r h
  | mem y hy =>
    induction hz using Submodule.span_induction with
    | zero => simp
    | add z z' _ _ h h' =>
      rw [mul_add, add_mul, add_sub_add_comm]
      exact Submodule.add_mem _ h h'
    | smul r z _ h =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ r h
    | mem z hz =>
      obtain ⟨S, x, hS, hx, rfl⟩ := hy
      obtain ⟨T₀, x₀, hT₀, hx₀, rfl⟩ := hz
      obtain ⟨T, x', hT, hbig, hx', hcls⟩ := exists_connectedReps_shift hx₀ (S.sup id + 1)
      have hd : Disjoint S T := Finset.disjoint_left.2 fun a ha haT => by
        have h1 : a ≤ S.sup id := Finset.le_sup (f := id) ha
        have h2 := hbig a haT
        omega
      have hbr : cls K x * cls K x₀ - cls K x₀ * cls K x = cls K (br x x') := by
        rw [br, map_sub, cls_mul hd (mem_withLetters_of_mem_connectedReps hx)
          (mem_withLetters_of_mem_connectedReps hx'), cls_mul hd.symm
            (mem_withLetters_of_mem_connectedReps hx') (mem_withLetters_of_mem_connectedReps hx),
          hcls]
      have hcard : (S ∪ T).card = d + e := by rw [Finset.card_union_of_disjoint hd, hS, hT, hT₀]
      rw [hbr, ← hcard]
      rcases hx with ⟨c₁, i, X, ⟨hX, hμ₁⟩, rfl⟩ | ⟨c₁, a, X, ha, ⟨hX, hμ₁⟩, rfl⟩ <;>
        rcases hx' with ⟨c₂, j, Y, ⟨hY, hμ₂⟩, rfl⟩ | ⟨c₂, b, Y, hb, ⟨hY, hμ₂⟩, rfl⟩ <;>
          obtain ⟨c, hc₁, hc₂⟩ := exists_colouring hd c₁ c₂ <;>
          rw [← Multiset.map_congr rfl fun x hx => hc₁ x hx] at hμ₁ <;>
          rw [← Multiset.map_congr rfl fun x hx => hc₂ x hx] at hμ₂
      · have e1 : treeRep c₁ S i X = treeRep c S i X := by
          rw [treeRep, treeRep, tailProd_congr fun x hx => (hc₁ x (Finset.mem_toList.1 hx)).symm]
        have e2 : treeRep c₂ T j Y = treeRep c T j Y := by
          rw [treeRep, treeRep, tailProd_congr fun x hx => (hc₂ x (Finset.mem_toList.1 hx)).symm]
        rw [e1, e2]
        exact cls_br_trees hX hY hd c i j fun r hr =>
          ⟨by rw [hμ₁ r hr, hμ₂ r hr]; exact (hμ r hr).1, (hμ r hr).2⟩
      · have e1 : treeRep c₁ S i X = treeRep c S i X := by
          rw [treeRep, treeRep, tailProd_congr fun x hx => (hc₁ x (Finset.mem_toList.1 hx)).symm]
        have e2 : wheelRep c₂ T b Y = wheelRep c T b Y := by
          rw [wheelRep, wheelRep, hc₂ b hb, tailProd_congr fun x hx =>
            (hc₂ x (Finset.mem_of_mem_erase (Finset.mem_toList.1 hx))).symm]
        rw [e1, e2]
        exact cls_br_tree_wheel hX hY hd c i hb fun r hr =>
          ⟨by rw [hμ₁ r hr, hμ₂ r hr]; exact (hμ r hr).1, (hμ r hr).2⟩
      · have e1 : wheelRep c₁ S a X = wheelRep c S a X := by
          rw [wheelRep, wheelRep, hc₁ a ha, tailProd_congr fun x hx =>
            (hc₁ x (Finset.mem_of_mem_erase (Finset.mem_toList.1 hx))).symm]
        have e2 : treeRep c₂ T j Y = treeRep c T j Y := by
          rw [treeRep, treeRep, tailProd_congr fun x hx => (hc₂ x (Finset.mem_toList.1 hx)).symm]
        rw [e1, e2, br_swap, map_neg, Finset.union_comm]
        exact Submodule.neg_mem _ (cls_br_tree_wheel hY hX hd.symm c j ha fun r hr =>
          ⟨by rw [hμ₁ r hr, hμ₂ r hr, add_comm]; exact (hμ r hr).1, (hμ r hr).2⟩)
      · have e1 : wheelRep c₁ S a X = wheelRep c S a X := by
          rw [wheelRep, wheelRep, hc₁ a ha, tailProd_congr fun x hx =>
            (hc₁ x (Finset.mem_of_mem_erase (Finset.mem_toList.1 hx))).symm]
        have e2 : wheelRep c₂ T b Y = wheelRep c T b Y := by
          rw [wheelRep, wheelRep, hc₂ b hb, tailProd_congr fun x hx =>
            (hc₂ x (Finset.mem_of_mem_erase (Finset.mem_toList.1 hx))).symm]
        rw [e1, e2, cls_br_wheels hX hY hd c ha hb]
        exact Submodule.zero_mem _

end StrandWords

end WFoamB
