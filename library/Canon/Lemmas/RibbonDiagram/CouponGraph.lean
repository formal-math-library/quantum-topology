/-
Ribbon diagrams of graphs of coupons, and their values in vector spaces.
-/
import Canon.Lemmas.RibbonDiagram.VectorSpaces

/-!
# Graphs of coupons in vector spaces

A graph of coupons is given by its strands, its coupons and the places where the strands end.  In
space it is drawn by a ribbon diagram: the strands begin as cups, and a braid leads them to the
coupons.  For vector spaces the Reshetikhin–Turaev functor sends this diagram to the contraction of
the coupons.

## Main definitions

* `RibbonDiagramB.VectorSpaces.CouponGraph`: graphs of coupons, coloured by vector spaces.
* `RibbonDiagramB.VectorSpaces.CouponGraph.diagram`: a ribbon diagram of such a graph.

## Main results

* `RibbonDiagramB.VectorSpaces.exists_braid`: a diagram without coupons permutes strands.
* `RibbonDiagramB.VectorSpaces.CouponGraph.matrix_eval_diagram`: the value of the diagram.
-/

universe w w' u

open CategoryTheory MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace RibbonDiagramB.VectorSpaces

variable {k : Type u} [Field k]

/-- The dimension of a signed colour. -/
abbrev dim (v : FGModuleCat.{u} k × Bool) : ℕ :=
  Module.finrank k v.1

section Value

variable {X Y Z W : Row k}

/-- The matrix of the value of a diagram under the Reshetikhin–Turaev functor. -/
def value (D : RibbonDiagramB (FGModuleCat.{u} k) X Y) : Matrix (Index Y) (Index X) k :=
  matrix (eval (Iso.refl (𝟭 (FGModuleCat k))) D)

theorem value_id : value (.id X : RibbonDiagramB (FGModuleCat.{u} k) X X) = 1 :=
  matrix_id

theorem value_id_apply (a b : Index X) :
    value (.id X : RibbonDiagramB (FGModuleCat.{u} k) X X) b a = if b = a then 1 else 0 :=
  (congrFun₂ value_id b a).trans (Matrix.one_apply ..)

theorem value_comp (D : RibbonDiagramB (FGModuleCat.{u} k) X Y)
    (E : RibbonDiagramB (FGModuleCat.{u} k) Y Z) : value (D.comp E) = value E * value D :=
  matrix_comp _ _

theorem value_tensor (D : RibbonDiagramB (FGModuleCat.{u} k) X Y)
    (E : RibbonDiagramB (FGModuleCat.{u} k) Z W) (a : Index X) (b : Index Y) (c : Index Z)
    (d : Index W) : value (D.tensor E) (b, d) (a, c) = value D b a * value E d c :=
  congrFun₂ (matrix_tensor _ _) (b, d) (a, c)

theorem value_struct (s : X ⟶ Y) (a : Index X) (b : Index Y) :
    value (.struct s) b a = if flat a = flat b then 1 else 0 :=
  matrix_struct s a b

theorem value_coupon (f : obj X ⟶ obj Y) : value (.coupon X Y f) = matrix f :=
  rfl

theorem value_comp_struct (D : RibbonDiagramB (FGModuleCat.{u} k) X Y) (s : Y ⟶ Z) (a : Index X)
    {b : Index Y} {c : Index Z} (h : flat b = flat c) :
    value (D.comp (.struct s)) c a = value D b a := by
  rw [value_comp, Matrix.mul_apply, Finset.sum_eq_single b]
  · rw [value_struct, if_pos h, one_mul]
  · intro j _ hj
    rw [value_struct, if_neg, zero_mul]
    exact fun h' => hj (flat_injective (h'.trans h.symm))
  · exact fun h => absurd (Finset.mem_univ _) h

theorem value_struct_comp (s : X ⟶ Y) (D : RibbonDiagramB (FGModuleCat.{u} k) Y Z) {a : Index X}
    {b : Index Y} (c : Index Z) (h : flat a = flat b) :
    value ((RibbonDiagramB.struct s).comp D) c a = value D c b := by
  rw [value_comp, Matrix.mul_apply, Finset.sum_eq_single b]
  · rw [value_struct, if_pos h, mul_one]
  · intro j _ hj
    rw [value_struct, if_neg, mul_zero]
    exact fun h' => hj (flat_injective (h'.symm.trans h))
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The value of the diagram sends the basis vector `a` to the basis vector `b`. -/
def Sends (D : RibbonDiagramB (FGModuleCat.{u} k) X Y) (a : Index X) (b : Index Y) : Prop :=
  (eval (Iso.refl (𝟭 (FGModuleCat k))) D).hom.hom (basis X a) = basis Y b

theorem sends_id (a : Index X) : Sends (.id X) a a :=
  rfl

theorem Sends.comp {D : RibbonDiagramB (FGModuleCat.{u} k) X Y}
    {E : RibbonDiagramB (FGModuleCat.{u} k) Y Z} {a : Index X} {b : Index Y} {c : Index Z}
    (h : Sends D a b) (h' : Sends E b c) : Sends (D.comp E) a c :=
  (congrArg _ h).trans h'

theorem Sends.tensor {D : RibbonDiagramB (FGModuleCat.{u} k) X Y}
    {E : RibbonDiagramB (FGModuleCat.{u} k) Z W} {a : Index X} {b : Index Y} {c : Index Z}
    {d : Index W} (h : Sends D a b) (h' : Sends E c d) : Sends (D.tensor E) (a, c) (b, d) :=
  map_basis_tensor h h'

theorem sends_struct (s : X ⟶ Y) {a : Index X} {b : Index Y} (h : flat a = flat b) :
    Sends (.struct s) a b := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_struct s
  exact (hφ' a).trans (congrArg _ (flat_injective ((hφ a).trans h)))

theorem sends_crossing (a : Index X) (b : Index Y) : Sends (.crossing X Y) (a, b) (b, a) := by
  unfold Sends
  rw [basis_tensor, basis_tensor]
  rfl

theorem Sends.value_comp {D : RibbonDiagramB (FGModuleCat.{u} k) X Y} {a : Index X} {b : Index Y}
    (h : Sends D a b) (E : RibbonDiagramB (FGModuleCat.{u} k) Y Z) (c : Index Z) :
    value (D.comp E) c a = value E c b := by
  unfold Sends at h
  rw [value, value, matrix, matrix, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, ← h]
  rfl

theorem isEmpty_coupon_comp {D : RibbonDiagramB (FGModuleCat.{u} k) X Y}
    {E : RibbonDiagramB (FGModuleCat.{u} k) Y Z} (h : IsEmpty (Coupon D))
    (h' : IsEmpty (Coupon E)) : IsEmpty (Coupon (D.comp E)) :=
  inferInstanceAs (IsEmpty (_ ⊕ _))

theorem isEmpty_coupon_tensor {D : RibbonDiagramB (FGModuleCat.{u} k) X Y}
    {E : RibbonDiagramB (FGModuleCat.{u} k) Z W} (h : IsEmpty (Coupon D))
    (h' : IsEmpty (Coupon E)) : IsEmpty (Coupon (D.tensor E)) :=
  inferInstanceAs (IsEmpty (_ ⊕ _))

theorem isEmpty_coupon_id : IsEmpty (Coupon (.id X : RibbonDiagramB (FGModuleCat.{u} k) X X)) :=
  inferInstanceAs (IsEmpty Empty)

theorem isEmpty_coupon_struct (s : X ⟶ Y) :
    IsEmpty (Coupon (.struct s : RibbonDiagramB (FGModuleCat.{u} k) X Y)) :=
  inferInstanceAs (IsEmpty Empty)

theorem isEmpty_coupon_crossing :
    IsEmpty (Coupon (.crossing X Y : RibbonDiagramB (FGModuleCat.{u} k) _ _)) :=
  inferInstanceAs (IsEmpty Empty)

end Value

section Row

variable {H : Type w} {col : H → FGModuleCat.{u} k × Bool}

variable (col) in
/-- The row of the colours of a list of ends of strands. -/
def row : List H → Row k
  | [] => .unit
  | h :: l => .tensor (.of (col h)) (row l)

/-- The basis indices of a list of ends. -/
def index (x : ∀ h, Fin (dim (col h))) : ∀ l : List H, Index (row col l)
  | [] => ()
  | h :: l => (x h, index x l)

theorem flat_index (x : ∀ h, Fin (dim (col h))) :
    ∀ l : List H, flat (index x l) = l.map fun h => (x h : ℕ)
  | [] => rfl
  | _ :: l => congrArg (List.cons _) (flat_index x l)

theorem index_eq_iff {x y : ∀ h, Fin (dim (col h))} {l : List H} :
    index x l = index y l ↔ ∀ h ∈ l, x h = y h := by
  rw [← flat_injective.eq_iff, flat_index, flat_index, List.map_inj_left]
  simp only [Fin.val_inj]

theorem card_index : ∀ l : List H,
    Fintype.card (Index (row col l)) = (l.map fun h => dim (col h)).prod
  | [] => rfl
  | h :: l => by
    have e : Fintype.card (Index (row col (h :: l))) =
        Fintype.card (Fin (dim (col h)) × Index (row col l)) := Fintype.card_congr (.refl _)
    rw [e, Fintype.card_prod, card_index l, Fintype.card_fin]
    rfl

theorem bijective_index [Fintype H] {l : List H} (hl : l.Nodup) (hl' : ∀ h, h ∈ l) :
    Function.Bijective fun x : ∀ h, Fin (dim (col h)) => index x l := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => funext fun i => index_eq_iff.1 h i (hl' i), ?_⟩
  rw [card_index, Fintype.card_pi, ← List.prod_toFinset _ hl]
  simp only [Fintype.card_fin]
  exact Finset.prod_congr (Finset.eq_univ_of_forall fun h => List.mem_toFinset.2 (hl' h)).symm
    fun _ _ => rfl

variable (col) in
/-- The rebracketing that separates two parts of a row. -/
def split : ∀ l l' : List H, row col (l ++ l') ⟶ (row col l).tensor (row col l')
  | [], l' => (λ_ (row col l')).inv
  | h :: l, l' => (FreeMonoidalCategory.of (col h)) ◁ split l l' ≫
      (α_ (FreeMonoidalCategory.of (col h)) (row col l) (row col l')).inv

variable (col) in
/-- The rebracketing that joins two parts of a row. -/
def merge : ∀ l l' : List H, (row col l).tensor (row col l') ⟶ row col (l ++ l')
  | [], l' => (λ_ (row col l')).hom
  | h :: l, l' => (α_ (FreeMonoidalCategory.of (col h)) (row col l) (row col l')).hom ≫
      (FreeMonoidalCategory.of (col h)) ◁ merge l l'

variable (col) in
/-- A row under other names for its ends. -/
def rename {H' : Type w'} (f : H' → H) :
    ∀ l : List H', row (fun h => col (f h)) l ⟶ row col (l.map f)
  | [] => 𝟙 _
  | h :: l => (FreeMonoidalCategory.of (col (f h))) ◁ rename f l

variable (col) in
/-- A row under other names for its ends. -/
def unname {H' : Type w'} (f : H' → H) :
    ∀ l : List H', row col (l.map f) ⟶ row (fun h => col (f h)) l
  | [] => 𝟙 _
  | h :: l => (FreeMonoidalCategory.of (col (f h))) ◁ unname f l

/-- **Braids.**  A diagram without coupons leads the strands of a row to any other order. -/
theorem exists_braid {l l' : List H} (h : l.Perm l') :
    ∃ β : RibbonDiagramB (FGModuleCat.{u} k) (row col l) (row col l'),
      IsEmpty (Coupon β) ∧ ∀ x : ∀ h, Fin (dim (col h)), Sends β (index x l) (index x l') := by
  induction h with
  | nil => exact ⟨.id _, isEmpty_coupon_id, fun _ => rfl⟩
  | cons h _ ih =>
    obtain ⟨β, h₀, hβ⟩ := ih
    exact ⟨.tensor (.id _) β, isEmpty_coupon_tensor isEmpty_coupon_id h₀,
      fun x => (sends_id (X := .of (col h)) (x h)).tensor (hβ x)⟩
  | swap h h' l =>
    let X : Row k := .of (col h')
    let Y : Row k := .of (col h)
    refine ⟨.comp (.struct (α_ X Y (row col l)).inv)
      (.comp (.tensor (.crossing X Y) (.id (row col l))) (.struct (α_ Y X (row col l)).hom)),
      isEmpty_coupon_comp (isEmpty_coupon_struct _) (isEmpty_coupon_comp
        (isEmpty_coupon_tensor isEmpty_coupon_crossing isEmpty_coupon_id)
        (isEmpty_coupon_struct _)), fun x => ?_⟩
    exact (sends_struct (α_ X Y (row col l)).inv (b := ((x h', x h), index x l)) rfl).comp
      (((sends_crossing (X := X) (Y := Y) (x h') (x h)).tensor (sends_id (index x l))).comp
        (sends_struct (α_ Y X (row col l)).hom rfl))
  | trans _ _ ih ih' =>
    obtain ⟨β, h₀, hβ⟩ := ih
    obtain ⟨γ, h₁, hγ⟩ := ih'
    exact ⟨.comp β γ, isEmpty_coupon_comp h₀ h₁, fun x => (hβ x).comp (hγ x)⟩

end Row

/-- A **graph of coupons**, coloured by vector spaces, with incoming and outgoing ends.  A strand
`s` has two ends `(s, true)` and `(s, false)`, where it counts as its colour and as the dual.  These
ends and the incoming ones are legs of coupons or go on to the outgoing ends.  A coupon is given by
its entries in the bases of the colours of its legs. -/
structure CouponGraph (k : Type u) [Field k] where
  /-- The incoming ends. -/
  In : Type w
  /-- The outgoing ends. -/
  Out : Type w
  /-- The strands. -/
  Strand : Type w
  /-- The coupons. -/
  Coupon : Type w
  [finite_in : Finite In]
  [finite_out : Finite Out]
  [finite_strand : Finite Strand]
  [finite_coupon : Finite Coupon]
  /-- The signed colours of the incoming ends. -/
  inColour : In → FGModuleCat.{u} k × Bool
  /-- The colours of the strands. -/
  colour : Strand → FGModuleCat.{u} k
  /-- The end of a strand (or the incoming end) that goes on to an outgoing end. -/
  outEnd : Out → In ⊕ Strand × Bool
  /-- The coupon or outgoing end at an end of a strand or an incoming end. -/
  place : In ⊕ Strand × Bool → Coupon ⊕ Out
  place_eq_inr : ∀ h o, place h = .inr o ↔ h = outEnd o
  /-- The entries of the coupons. -/
  entry : ∀ q, (∀ h : {h // place h = .inl q},
    Fin (dim (Sum.elim inColour (fun s : Strand × Bool => (colour s.1, s.2)) h.1))) → k

namespace CouponGraph

variable (G : CouponGraph.{w} k)

/-- The incoming ends and the ends of the strands. -/
abbrev End : Type w :=
  G.In ⊕ G.Strand × Bool

/-- The signed colours of the ends. -/
abbrev col : G.End → FGModuleCat.{u} k × Bool :=
  Sum.elim G.inColour fun s => (G.colour s.1, s.2)

instance : Finite G.In := G.finite_in

instance : Finite G.Out := G.finite_out

instance : Finite G.Strand := G.finite_strand

instance : Finite G.Coupon := G.finite_coupon

/-- The elements of a finite type in some order. -/
def list (A : Type w) [Finite A] : List A :=
  have := Fintype.ofFinite A
  Finset.univ.toList

theorem mem_list {A : Type w} [Finite A] (a : A) : a ∈ list A :=
  letI := Fintype.ofFinite A
  Finset.mem_toList.2 (Finset.mem_univ a)

theorem nodup_list (A : Type w) [Finite A] : (list A).Nodup :=
  letI := Fintype.ofFinite A
  Finset.nodup_toList _

/-- The incoming ends in some order. -/
abbrev ins : List G.In :=
  list G.In

/-- The outgoing ends in some order. -/
abbrev outs : List G.Out :=
  list G.Out

/-- The row of the incoming ends. -/
abbrev source : Row k :=
  row G.inColour G.ins

/-- The row of the outgoing ends. -/
abbrev target : Row k :=
  row (fun o => G.col (G.outEnd o)) G.outs

/-- The ends of a list of strands. -/
def ends : List G.Strand → List G.End
  | [] => []
  | s :: l => .inr (s, true) :: .inr (s, false) :: ends l

/-- A cup for every strand. -/
def cups : ∀ l : List G.Strand, RibbonDiagramB (FGModuleCat.{u} k) .unit (row G.col (G.ends l))
  | [] => .id _
  | s :: l => (RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.unit : Row k)).inv).comp
      (((RibbonDiagramB.cup (G.colour s)).tensor (cups l)).comp (.struct
        (α_ (.of (G.colour s, true) : Row k) (.of (G.colour s, false)) (row G.col (G.ends l))).hom))

/-- The legs of a coupon in some order. -/
abbrev Leg (q : G.Coupon) : Type w :=
  {h // G.place h = .inl q}

/-- The row of the legs of a coupon. -/
abbrev legRow (q : G.Coupon) : Row k :=
  row (fun h : G.Leg q => G.col h.1) (list (G.Leg q))

/-- The map that is the colour of a coupon. -/
def couponMap (q : G.Coupon) : obj (G.legRow q) ⟶ obj (.unit : Row k) :=
  FGModuleCat.ofHom (Matrix.toLin (basis (G.legRow q)) (basis .unit) fun _ i =>
    Function.extend (fun x => index x (list (G.Leg q))) (G.entry q) 0 i)

/-- The legs of a list of coupons. -/
def legsRow : List G.Coupon → Row k
  | [] => .unit
  | q :: l => .tensor (G.legRow q) (legsRow l)

/-- The coupons of a list, side by side. -/
def coupons : ∀ l : List G.Coupon, RibbonDiagramB (FGModuleCat.{u} k) (G.legsRow l) .unit
  | [] => .id _
  | q :: l => ((RibbonDiagramB.coupon (G.legRow q) .unit (G.couponMap q)).tensor (coupons l)).comp
      (.struct (λ_ (FreeMonoidalCategory.unit : Row k)).hom)

open Classical in
/-- The entries of the cups. -/
theorem value_cups (x : ∀ h, Fin (dim (G.col h))) : ∀ l : List G.Strand,
    value (G.cups l) (index x (G.ends l)) () =
      if ∀ s ∈ l, x (.inr (s, true)) = x (.inr (s, false)) then 1 else 0
  | [] => by
    rw [if_pos (by simp)]
    exact congrFun₂ (value_id (X := (.unit : Row k))) () ()
  | s :: l => by
    have h₁ := value_struct_comp (λ_ (FreeMonoidalCategory.unit : Row k)).inv
      (((RibbonDiagramB.cup (G.colour s)).tensor (G.cups l)).comp (.struct
        (α_ (.of (G.colour s, true) : Row k) (.of (G.colour s, false)) (row G.col (G.ends l))).hom))
      (a := ()) (b := ((), ())) (index x (G.ends (s :: l))) rfl
    have h₂ := value_comp_struct ((RibbonDiagramB.cup (G.colour s)).tensor (G.cups l))
      (α_ (.of (G.colour s, true) : Row k) (.of (G.colour s, false)) (row G.col (G.ends l))).hom
      ((), ()) (b := ((x (.inr (s, true)), x (.inr (s, false))), index x (G.ends l)))
      (c := index x (G.ends (s :: l))) rfl
    have h₃ := value_tensor (RibbonDiagramB.cup (G.colour s)) (G.cups l) ()
      (x (.inr (s, true)), x (.inr (s, false))) () (index x (G.ends l))
    have h₄ : value (.cup (G.colour s)) (x (.inr (s, true)), x (.inr (s, false))) () =
        if x (.inr (s, true)) = x (.inr (s, false)) then 1 else 0 :=
      (matrix_cup _ _ _).trans (by congr)
    refine h₁.trans (h₂.trans (h₃.trans ?_))
    rw [h₄, value_cups x l]
    by_cases hs : x (.inr (s, true)) = x (.inr (s, false))
    · rw [if_pos hs, one_mul]
      exact if_congr (by rw [List.forall_mem_cons, and_iff_right hs]) rfl rfl
    · rw [if_neg hs, zero_mul, if_neg fun h => hs (h s List.mem_cons_self)]

/-- The legs of a list of coupons with their basis indices. -/
def legsIndex (x : ∀ h, Fin (dim (G.col h))) : ∀ l : List G.Coupon, Index (G.legsRow l)
  | [] => ()
  | q :: l => (index (fun h : G.Leg q => x h.1) (list (G.Leg q)), legsIndex x l)

/-- The entries of a coupon. -/
theorem matrix_couponMap (q : G.Coupon) (x : ∀ h : G.Leg q, Fin (dim (G.col h.1))) :
    matrix (G.couponMap q) () (index x (list (G.Leg q))) = G.entry q x := by
  have : matrix (G.couponMap q) = fun _ i =>
      Function.extend (fun x => index x (list (G.Leg q))) (G.entry q) 0 i :=
    LinearMap.toMatrix_toLin _ _ _
  rw [this]
  exact Function.Injective.extend_apply
    (fun y z h => funext fun i => index_eq_iff.1 h i (mem_list i)) _ _ _

/-- The entries of the coupons, side by side. -/
theorem value_coupons (x : ∀ h, Fin (dim (G.col h))) : ∀ l : List G.Coupon,
    value (G.coupons l) () (G.legsIndex x l) = (l.map fun q => G.entry q fun h => x h.1).prod
  | [] => congrFun₂ (value_id (X := (.unit : Row k))) () ()
  | q :: l => by
    have h₁ := value_comp_struct
      ((RibbonDiagramB.coupon (G.legRow q) .unit (G.couponMap q)).tensor (G.coupons l))
      (λ_ (FreeMonoidalCategory.unit : Row k)).hom (G.legsIndex x (q :: l)) (b := ((), ()))
      (c := ()) rfl
    have h₂ := value_tensor (RibbonDiagramB.coupon (G.legRow q) .unit (G.couponMap q)) (G.coupons l)
      (index (fun h : G.Leg q => x h.1) (list (G.Leg q))) () (G.legsIndex x l) ()
    refine h₁.trans (h₂.trans ?_)
    rw [value_coupons x l, value_coupon, matrix_couponMap]
    rfl

variable {G} in
theorem mem_ends {l : List G.Strand} {h : G.End} :
    h ∈ G.ends l ↔ ∃ s ∈ l, ∃ i, h = .inr (s, i) := by
  induction l with
  | nil => simp [ends]
  | cons s l ih =>
    simp only [ends, List.mem_cons, ih, exists_eq_or_imp, Bool.exists_bool]
    rw [← or_assoc, or_comm (a := h = _)]

theorem nodup_ends : ∀ {l : List G.Strand}, l.Nodup → (G.ends l).Nodup
  | [], _ => List.nodup_nil
  | s :: l, h => by
    rw [List.nodup_cons] at h
    have hs (i : Bool) : Sum.inr (s, i) ∉ G.ends l := fun h' => by
      obtain ⟨t, ht, j, hj⟩ := mem_ends.1 h'
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hj
      exact h.1 (hj.1 ▸ ht)
    exact List.nodup_cons.2 ⟨by simpa using hs true, List.nodup_cons.2 ⟨hs false, nodup_ends h.2⟩⟩

/-- The incoming ends and the ends of the strands, as the diagram begins. -/
def lower : List G.End :=
  G.ins.map .inl ++ G.ends (list G.Strand)

theorem mem_lower (h : G.End) : h ∈ G.lower := by
  rcases h with i | ⟨s, j⟩
  · exact List.mem_append_left _ (List.mem_map_of_mem (mem_list i))
  · exact List.mem_append_right _ (mem_ends.2 ⟨s, mem_list s, j, rfl⟩)

theorem nodup_lower : G.lower.Nodup := by
  refine List.Nodup.append ((nodup_list _).map Sum.inl_injective) (G.nodup_ends (nodup_list _)) ?_
  intro h h₁ h₂
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 h₁
  obtain ⟨s, -, j, h⟩ := mem_ends.1 h₂
  cases h

/-- The legs of a list of coupons. -/
def legs (l : List G.Coupon) : List G.End :=
  l.flatMap fun q => (list (G.Leg q)).map Subtype.val

/-- The legs of the coupons and the outgoing ends, as the diagram goes on. -/
def upper : List G.End :=
  G.legs (list G.Coupon) ++ G.outs.map G.outEnd

theorem mem_legs {l : List G.Coupon} {h : G.End} : h ∈ G.legs l ↔ ∃ q ∈ l, G.place h = .inl q := by
  simp only [legs, List.mem_flatMap, List.mem_map, Subtype.exists, exists_and_right,
    exists_eq_right]
  exact ⟨fun ⟨q, hq, hh, _⟩ => ⟨q, hq, hh⟩, fun ⟨q, hq, hh⟩ => ⟨q, hq, hh, mem_list _⟩⟩

theorem mem_upper (h : G.End) : h ∈ G.upper := by
  rcases hq : G.place h with q | o
  · exact List.mem_append_left _ (G.mem_legs.2 ⟨q, mem_list q, hq⟩)
  · exact List.mem_append_right _ (List.mem_map.2 ⟨o, mem_list o, ((G.place_eq_inr h o).1 hq).symm⟩)

theorem place_outEnd (o : G.Out) : G.place (G.outEnd o) = .inr o :=
  (G.place_eq_inr _ o).2 rfl

theorem nodup_upper : G.upper.Nodup := by
  refine List.Nodup.append ?_ ((nodup_list _).map fun o o' h => ?_) ?_
  · refine List.nodup_flatMap.2 ⟨fun q _ => (nodup_list _).map Subtype.val_injective, ?_⟩
    refine (nodup_list G.Coupon).pairwise_of_forall_ne fun q _ q' _ hne => ?_
    intro h h₁ h₂
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 h₁
    obtain ⟨y, -, hy⟩ := List.mem_map.1 h₂
    exact hne (Sum.inl_injective (x.2.symm.trans (hy ▸ y.2)))
  · exact Sum.inr_injective ((G.place_outEnd o).symm.trans (h ▸ G.place_outEnd o'))
  · intro h h₁ h₂
    obtain ⟨q, -, hq⟩ := G.mem_legs.1 h₁
    obtain ⟨o, -, rfl⟩ := List.mem_map.1 h₂
    rw [G.place_outEnd] at hq
    cases hq

theorem lower_perm_upper : G.lower.Perm G.upper :=
  (List.perm_ext_iff_of_nodup G.nodup_lower G.nodup_upper).2 fun h =>
    iff_of_true (G.mem_lower h) (G.mem_upper h)

/-- A braid that leads the ends of the strands to the coupons and outgoing ends. -/
def braid : RibbonDiagramB (FGModuleCat.{u} k) (row G.col G.lower) (row G.col G.upper) :=
  (exists_braid G.lower_perm_upper).choose

theorem isEmpty_coupon_braid : IsEmpty (VectorSpaces.Coupon G.braid) :=
  (exists_braid G.lower_perm_upper).choose_spec.1

theorem sends_braid (x : ∀ h, Fin (dim (G.col h))) :
    Sends G.braid (index x G.lower) (index x G.upper) :=
  (exists_braid G.lower_perm_upper).choose_spec.2 x

/-- The rebracketing of the legs of a list of coupons, coupon by coupon. -/
def splitLegs : ∀ l : List G.Coupon, row G.col (G.legs l) ⟶ G.legsRow l
  | [] => 𝟙 _
  | q :: l => split G.col ((list (G.Leg q)).map Subtype.val) (G.legs l) ≫
      (unname G.col Subtype.val (list (G.Leg q)) ⊗ₘ splitLegs l)

/-- The incoming strands with a cup for every strand of the graph. -/
def lowerDiagram : RibbonDiagramB (FGModuleCat.{u} k) G.source (row G.col G.lower) :=
  (RibbonDiagramB.struct (ρ_ G.source).inv).comp
    (((RibbonDiagramB.id G.source).tensor (G.cups (list G.Strand))).comp
      (.struct ((rename G.col Sum.inl G.ins ⊗ₘ 𝟙 (row G.col (G.ends (list G.Strand)))) ≫
        merge G.col (G.ins.map .inl) (G.ends (list G.Strand)))))

/-- The coupons in a row, and the outgoing strands. -/
def upperDiagram : RibbonDiagramB (FGModuleCat.{u} k) (row G.col G.upper) G.target :=
  (RibbonDiagramB.struct (split G.col (G.legs (list G.Coupon)) (G.outs.map G.outEnd) ≫
      (G.splitLegs (list G.Coupon) ⊗ₘ unname G.col G.outEnd G.outs))).comp
    (((G.coupons (list G.Coupon)).tensor (.id G.target)).comp (.struct (λ_ G.target).hom))

/-- A ribbon diagram of a graph of coupons: the strands begin as cups and are led by a braid to the
coupons, which stand in a row, and to the outgoing ends. -/
def diagram : RibbonDiagramB (FGModuleCat.{u} k) G.source G.target :=
  G.lowerDiagram.comp (G.braid.comp G.upperDiagram)

/-- Basis indices at all ends that agree at the two ends of a strand and are `a` and `b` at the
incoming and outgoing ends. -/
def IsColouring (a : ∀ i, Fin (dim (G.inColour i))) (b : ∀ o, Fin (dim (G.col (G.outEnd o))))
    (x : ∀ h, Fin (dim (G.col h))) : Prop :=
  (∀ i, x (.inl i) = a i) ∧ (∀ s, x (.inr (s, true)) = x (.inr (s, false))) ∧
    ∀ o, x (G.outEnd o) = b o

theorem flat_legsIndex (x : ∀ h, Fin (dim (G.col h))) : ∀ l : List G.Coupon,
    flat (G.legsIndex x l) = (G.legs l).map fun h => (x h : ℕ)
  | [] => rfl
  | q :: l => by
    refine (congrArg₂ (· ++ ·) (flat_index _ _) (flat_legsIndex x l)).trans ?_
    simp [legs]

open Classical in
/-- The lower part leads basis indices on and gives the two ends of a strand equal ones. -/
theorem value_lowerDiagram (a : ∀ i, Fin (dim (G.inColour i))) (x : ∀ h, Fin (dim (G.col h))) :
    value G.lowerDiagram (index x G.lower) (index a G.ins) =
      if (∀ i, x (.inl i) = a i) ∧ ∀ s, x (.inr (s, true)) = x (.inr (s, false)) then 1 else 0 := by
  have h₁ := value_struct_comp (ρ_ G.source).inv
    (((RibbonDiagramB.id G.source).tensor (G.cups (list G.Strand))).comp
      (.struct ((rename G.col Sum.inl G.ins ⊗ₘ 𝟙 (row G.col (G.ends (list G.Strand)))) ≫
        merge G.col (G.ins.map .inl) (G.ends (list G.Strand)))))
    (a := index a G.ins) (b := (index a G.ins, ())) (index x G.lower) (List.append_nil _).symm
  have h₂ := value_comp_struct ((RibbonDiagramB.id G.source).tensor (G.cups (list G.Strand)))
    ((rename G.col Sum.inl G.ins ⊗ₘ 𝟙 (row G.col (G.ends (list G.Strand)))) ≫
        merge G.col (G.ins.map .inl) (G.ends (list G.Strand))) (index a G.ins, ())
    (b := (index (col := G.inColour) (fun i => x (.inl i)) G.ins, index x (G.ends (list G.Strand))))
    (c := index x G.lower) ((congrArg₂ (· ++ ·) (flat_index _ _) (flat_index _ _)).trans
      (.trans (by rw [lower, List.map_append, List.map_map]; rfl) (flat_index x G.lower).symm))
  have h₃ := value_tensor (RibbonDiagramB.id G.source) (G.cups (list G.Strand)) (index a G.ins)
    (index (col := G.inColour) (fun i => x (.inl i)) G.ins) () (index x (G.ends (list G.Strand)))
  refine h₁.trans (h₂.trans (h₃.trans ((congrArg₂ (· * ·) (value_id_apply _ _)
    (G.value_cups x _)).trans ?_)))
  have h₄ : index (col := G.inColour) (fun i => x (.inl i)) G.ins = index a G.ins ↔
      ∀ i, x (.inl i) = a i :=
    index_eq_iff.trans ⟨fun h i => h i (mem_list i), fun h i _ => h i⟩
  have h₅ : (∀ s ∈ list G.Strand, x (.inr (s, true)) = x (.inr (s, false))) ↔
      ∀ s, x (.inr (s, true)) = x (.inr (s, false)) :=
    ⟨fun h i => h i (mem_list i), fun h i _ => h i⟩
  refine (congrArg₂ (· * ·) (if_congr h₄ rfl rfl) (if_congr h₅ rfl rfl)).trans ?_
  by_cases h : ∀ i, x (.inl i) = a i
  · rw [if_pos h, one_mul]
    exact if_congr (and_iff_right h).symm rfl rfl
  · rw [if_neg h, zero_mul, if_neg fun h' => h h'.1]

open Classical in
/-- The upper part is the product of the entries of the coupons. -/
theorem value_upperDiagram (b : ∀ o, Fin (dim (G.col (G.outEnd o))))
    (x : ∀ h, Fin (dim (G.col h))) :
    value G.upperDiagram (index b G.outs) (index x G.upper) =
      if ∀ o, x (G.outEnd o) = b o then ∏ᶠ q, G.entry q fun h => x h.1 else 0 := by
  have h₁ := value_struct_comp (split G.col (G.legs (list G.Coupon)) (G.outs.map G.outEnd) ≫
      (G.splitLegs (list G.Coupon) ⊗ₘ unname G.col G.outEnd G.outs))
    (((G.coupons (list G.Coupon)).tensor (.id G.target)).comp (.struct (λ_ G.target).hom))
    (a := index x G.upper)
    (b := (G.legsIndex x (list G.Coupon), index (fun o => x (G.outEnd o)) G.outs))
    (index b G.outs) ((flat_index x G.upper).trans (.trans
      (by rw [upper, List.map_append, List.map_map]; rfl)
      (congrArg₂ (· ++ ·) (G.flat_legsIndex x _) (flat_index _ _)).symm))
  have h₂ := value_comp_struct ((G.coupons (list G.Coupon)).tensor (.id G.target))
    (λ_ G.target).hom (G.legsIndex x (list G.Coupon), index (fun o => x (G.outEnd o)) G.outs)
    (b := ((), index b G.outs)) (c := index b G.outs) rfl
  have h₃ := value_tensor (G.coupons (list G.Coupon)) (.id G.target)
    (G.legsIndex x (list G.Coupon)) () (index (fun o => x (G.outEnd o)) G.outs) (index b G.outs)
  refine h₁.trans (h₂.trans (h₃.trans ((congrArg₂ (· * ·) (G.value_coupons x _)
    (value_id_apply _ _)).trans ?_)))
  have h₄ : index b G.outs = index (fun o => x (G.outEnd o)) G.outs ↔ ∀ o, x (G.outEnd o) = b o :=
    index_eq_iff.trans ⟨fun h i => (h i (mem_list i)).symm, fun h i _ => (h i).symm⟩
  have h₅ : ((list G.Coupon).map fun q => G.entry q fun h => x h.1).prod =
      ∏ᶠ q, G.entry q fun h => x h.1 := by
    let _ := Fintype.ofFinite G.Coupon
    rw [finprod_eq_prod_of_fintype]
    exact Finset.prod_map_toList _ _
  refine (congrArg₂ (· * ·) h₅ (if_congr h₄ rfl rfl)).trans ?_
  by_cases h : ∀ o, x (G.outEnd o) = b o
  · rw [if_pos h, mul_one, if_pos h]
  · rw [if_neg h, mul_zero, if_neg h]

/-- **The Reshetikhin–Turaev value of a graph of coupons is the contraction of its coupons.** -/
theorem matrix_eval_diagram (a : ∀ i, Fin (dim (G.inColour i)))
    (b : ∀ o, Fin (dim (G.col (G.outEnd o)))) :
    matrix (eval (Iso.refl (𝟭 (FGModuleCat k))) G.diagram) (index b G.outs) (index a G.ins) =
      ∑ᶠ x : {x // G.IsColouring a b x}, ∏ᶠ q, G.entry q fun h => x.1 h.1 := by
  classical
  let _ := Fintype.ofFinite G.End
  have h₁ : value G.diagram = value (G.braid.comp G.upperDiagram) * value G.lowerDiagram :=
    value_comp _ _
  have h₂ := (bijective_index (col := G.col) G.nodup_lower G.mem_lower).sum_comp fun j =>
    value (G.braid.comp G.upperDiagram) (index b G.outs) j * value G.lowerDiagram j (index a G.ins)
  refine (congrFun₂ h₁ _ _).trans ((Matrix.mul_apply ..).trans (h₂.symm.trans ?_))
  let _ := Fintype.ofFinite {x // G.IsColouring a b x}
  let F (x : ∀ h, Fin (dim (G.col h))) : k := ∏ᶠ q, G.entry q fun h => x h.1
  have h₃ (x : ∀ h, Fin (dim (G.col h))) :
      value (G.braid.comp G.upperDiagram) (index b G.outs) (index x G.lower) *
        value G.lowerDiagram (index x G.lower) (index a G.ins) =
      if G.IsColouring a b x then F x else 0 := by
    refine (congrArg₂ (· * ·) (((G.sends_braid x).value_comp _ _).trans (G.value_upperDiagram b x))
      (G.value_lowerDiagram a x)).trans ?_
    by_cases h : G.IsColouring a b x
    · rw [if_pos h, if_pos h.2.2, if_pos ⟨h.1, h.2.1⟩, mul_one]
    · rw [if_neg h, ite_mul, zero_mul, mul_ite, mul_zero]
      exact ite_eq_right_iff.2 fun h₁ => ite_eq_right_iff.2 fun h₂ => absurd ⟨h₂.1, h₂.2, h₁⟩ h
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun x _ => h₃ x, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) F

end CouponGraph

end RibbonDiagramB.VectorSpaces
