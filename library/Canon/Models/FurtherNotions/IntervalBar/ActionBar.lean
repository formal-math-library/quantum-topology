import Canon.Lemmas.InfinityCat.MonoidBar
import Canon.Models.FoundationalLemmas.RelativeTensor.GroupSets

/-!
# The two-sided bar construction of two actions of a monoid

For a set `M` with a right action and a set `N` with a left action of a monoid `G`, the simplicial
set `B(M, G, N)` consists of the families `(m, g₁, …, gₐ, n)`.  It is the simplicial set of chains
in the category whose hom-types are `M`, `G` and `N`.

## Main definitions and results

* `ComparisonTheorems.IntervalModules.actionBar`: the simplicial set `B(M, G, N)`.
* `ComparisonTheorems.IntervalModules.actionModules`: the two modules over the algebra `G`.
* `ComparisonTheorems.IntervalModules.nonempty_barProd_iso`: it is the simplicial set of chains.
-/

open CategoryTheory Opposite Simplicial InfinityCat FoundationalLemmas FoundationalLemmas.Chain
  InfinityCat.MonoidBar

noncomputable section

namespace ComparisonTheorems.IntervalModules

section Coordinates

variable {K : Type} [Category.{0} K] {k₀ k₁ k₂ : K} {a : ℕ} {w : Fin (a + 3) → K}
  (h₀ : k₀ = w 0) (h₁ : ∀ l : Fin (a + 1), k₁ = w l.castSucc.succ) (h₂ : k₂ = w (Fin.last _))
  (x : ∀ c : Fin (a + 2), w c.castSucc ⟶ w c.succ)

/-- The composite of the members of a chain between two points in the middle. -/
def inner (i j : Fin (a + 1)) (h : i ≤ j) : k₁ ⟶ k₁ :=
  eqToHom (h₁ i) ≫ seg (S := fun _ => True) (fun d _ => x d) i.castSucc.succ j.castSucc.succ
    (Fin.succ_le_succ_iff.2 (Fin.castSucc_le_castSucc_iff.2 h)) (fun _ _ _ => trivial) ≫
      eqToHom (h₁ j).symm

/-- The first member of a chain. -/
def firstMember : k₀ ⟶ k₁ :=
  eqToHom h₀ ≫ x 0 ≫ eqToHom (h₁ 0).symm

/-- The last member of a chain. -/
def lastMember : k₁ ⟶ k₂ :=
  eqToHom (h₁ (Fin.last a)) ≫ x (Fin.last (a + 1)) ≫ eqToHom h₂.symm

/-- A member in the middle. -/
def middleMember (i : Fin a) : k₁ ⟶ k₁ :=
  eqToHom (h₁ i.castSucc) ≫ x i.castSucc.succ ≫ eqToHom (h₁ i.succ).symm

/-- A composite conjugated by identities is the composite of the conjugates. -/
theorem conj_comp {p q r k l m : K} (e₁ : k = p) (e₂ : l = q) (e₃ : r = m) (α : p ⟶ q)
    (β : q ⟶ r) : eqToHom e₁ ≫ (α ≫ β) ≫ eqToHom e₃ =
      (eqToHom e₁ ≫ α ≫ eqToHom e₂.symm) ≫ eqToHom e₂ ≫ β ≫ eqToHom e₃ := by
  subst e₁ e₂ e₃
  simp

/-- The empty composite is the identity. -/
theorem inner_self (i : Fin (a + 1)) : inner h₁ x i i le_rfl = 𝟙 k₁ := by
  rw [inner, seg_self]
  simp

/-- A composite with one more member. -/
theorem inner_succ (i : Fin (a + 1)) (j : Fin a) (h : i ≤ j.castSucc) (h' : i ≤ j.succ) :
    inner h₁ x i j.succ h' = inner h₁ x i j.castSucc h ≫ middleMember h₁ x j :=
  (congrArg (fun f => eqToHom (h₁ i) ≫ f ≫ eqToHom (h₁ j.succ).symm) (seg_succ (S := fun _ => True)
    (fun d _ => x d) (a := i.castSucc.succ) j.castSucc.succ
    (Fin.succ_le_succ_iff.2 (Fin.castSucc_le_castSucc_iff.2 h))
    (Fin.succ_le_succ_iff.2 (Fin.castSucc_le_castSucc_iff.2 h')) (fun _ _ _ => trivial))).trans
      (conj_comp _ (h₁ j.castSucc) _ _ _)

/-- The composite from the start is the first member followed by members in the middle. -/
theorem first_inner (j : Fin (a + 1)) :
    eqToHom h₀ ≫ seg (S := fun _ => True) (fun d _ => x d) 0 j.castSucc.succ (Fin.zero_le _)
      (fun _ _ _ => trivial) ≫ eqToHom (h₁ j).symm =
        firstMember h₀ h₁ x ≫ inner h₁ x 0 j (Fin.zero_le _) := by
  have h := seg_trans (S := fun _ => True) (fun d _ => x d) 0 (Fin.castSucc 0).succ j.castSucc.succ
    (Fin.zero_le _) (Fin.succ_le_succ_iff.2 (Fin.castSucc_le_castSucc_iff.2 (Fin.zero_le _)))
    (fun _ _ _ => trivial)
  have h' := seg_single (S := fun _ => True) (fun d _ => x d) 0 (Fin.zero_le _)
    (fun _ _ _ => trivial)
  exact (congrArg (fun f => eqToHom h₀ ≫ f ≫ eqToHom (h₁ j).symm)
    (h.trans (congrArg (· ≫ _) h'))).trans (conj_comp _ (h₁ 0) _ _ _)

/-- The composite up to the end is one of members in the middle followed by the last member. -/
theorem inner_last (i : Fin (a + 1)) :
    eqToHom (h₁ i) ≫ seg (S := fun _ => True) (fun d _ => x d) i.castSucc.succ (Fin.last _)
      (Fin.le_last _) (fun _ _ _ => trivial) ≫ eqToHom h₂.symm =
        inner h₁ x i (Fin.last a) (Fin.le_last _) ≫ lastMember h₁ h₂ x :=
  (congrArg (fun f => eqToHom (h₁ i) ≫ f ≫ eqToHom h₂.symm) (seg_succ (S := fun _ => True)
    (fun d _ => x d) (a := i.castSucc.succ) (Fin.last (a + 1))
    (Fin.succ_le_succ_iff.2 (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))) (Fin.le_last _)
    (fun _ _ _ => trivial))).trans (conj_comp _ (h₁ (Fin.last a)) _ _ _)

/-- A map to a monoid that multiplies composites turns composites into ordered products. -/
theorem inner_eq_segProd {G : Type} [Monoid G] (F : (k₁ ⟶ k₁) → G) (h1 : F (𝟙 k₁) = 1)
    (hmul : ∀ f g, F (f ≫ g) = F f * F g) (i : Fin (a + 1)) : ∀ (j : Fin (a + 1)) (h : i ≤ j),
      F (inner h₁ x i j h) = segProd (fun l => F (middleMember h₁ x l)) i j := by
  refine Fin.induction ?_ ?_
  · intro h
    obtain rfl := le_antisymm h (Fin.zero_le i)
    rw [inner_self, h1, segProd_self]
  · intro j ih h
    rcases le_or_gt i j.castSucc with hj | hj
    · rw [inner_succ h₁ x i j hj, hmul, ih hj]
      exact (congrArg (segProd _ _ _ * ·) (segProd_succ _ j j.is_lt).symm).trans
        (segProd_mul _ hj (Nat.le_succ j))
    · obtain rfl := le_antisymm h (Fin.castSucc_lt_iff_succ_le.1 hj)
      rw [inner_self, h1, segProd_self]

end Coordinates

section Chains

variable {K : Type} (v : Fin 3 → K)

/-- A chain starts at `v 0`. -/
theorem at_zero (X : (DeltaN.{1} 1)ᵒᵖ) :
    v 0 = at' (I := DeltaN.two) v (DeltaN.barOverObj X.unop) 0 :=
  rfl

/-- The inner points of a chain are `v 1`. -/
theorem at_mid (X : (DeltaN.{1} 1)ᵒᵖ) (l : Fin ((X.unop.shape 0).len + 1)) :
    v 1 = at' (I := DeltaN.two) v (DeltaN.barOverObj X.unop) l.castSucc.succ :=
  congrArg v (DeltaN.barCellFun_mid _ l).symm

/-- A chain ends at `v 2`. -/
theorem at_last (X : (DeltaN.{1} 1)ᵒᵖ) :
    v 2 = at' (I := DeltaN.two) v (DeltaN.barOverObj X.unop) (Fin.last _) :=
  congrArg v (DeltaN.barCellFun_last _).symm

variable [Category.{0} K]

/-- Two conjugations by identities are one. -/
theorem eqToHom_conj_conj {k l p q r s : K} (e₁ : k = p) (e₂ : p = r) (e₃ : s = q) (e₄ : q = l)
    (α : r ⟶ s) : eqToHom e₁ ≫ (eqToHom e₂ ≫ α ≫ eqToHom e₃) ≫ eqToHom e₄ =
      eqToHom (e₁.trans e₂) ≫ α ≫ eqToHom (e₃.trans e₄) := by
  subst e₁ e₂ e₃ e₄
  simp

variable {v} {X Y : (DeltaN.{1} 1)ᵒᵖ} (f : X ⟶ Y) (x : (barProd v).obj X)

/-- A map of the bar construction composes the first member with members in the middle. -/
theorem firstMember_map :
    firstMember (at_zero v Y) (at_mid v Y) (link v ((barProd v).map f x)) =
      firstMember (at_zero v X) (at_mid v X) (link v x) ≫
        inner (at_mid v X) (link v x) 0 ((f.unop 0).toOrderHom 0) (Fin.zero_le _) := by
  refine Eq.trans ?_ (first_inner (at_zero v X) (at_mid v X) (link v x)
    ((f.unop 0).toOrderHom 0))
  refine (congrArg (fun g => eqToHom _ ≫ g ≫ eqToHom _) (link_map f x
    (0 : Fin ((Y.unop.shape 0).len + 2)) (0 : Fin ((X.unop.shape 0).len + 3))
    ((f.unop 0).toOrderHom 0).castSucc.succ (DeltaN.barFun_zero _) (DeltaN.barFun_mid _ 0)
    (Fin.zero_le _) rfl ((at_mid v X _).symm.trans (at_mid v Y 0)))).trans ?_
  exact eqToHom_conj_conj _ _ _ _ _

/-- A map of the bar construction composes members in the middle. -/
theorem middleMember_map (i : Fin (Y.unop.shape 0).len) :
    middleMember (at_mid v Y) (link v ((barProd v).map f x)) i =
      inner (at_mid v X) (link v x) ((f.unop 0).toOrderHom i.castSucc)
        ((f.unop 0).toOrderHom i.succ)
        ((f.unop 0).toOrderHom.monotone (Fin.castSucc_le_succ i)) := by
  refine (congrArg (fun g => eqToHom _ ≫ g ≫ eqToHom _) (link_map f x i.castSucc.succ
    ((f.unop 0).toOrderHom i.castSucc).castSucc.succ ((f.unop 0).toOrderHom i.succ).castSucc.succ
    (DeltaN.barFun_mid _ i.castSucc) (DeltaN.barFun_mid _ i.succ)
    (Fin.succ_le_succ_iff.2 (Fin.castSucc_le_castSucc_iff.2
      ((f.unop 0).toOrderHom.monotone (Fin.castSucc_le_succ i))))
    ((at_mid v Y i.castSucc).symm.trans (at_mid v X _))
    ((at_mid v X _).symm.trans (at_mid v Y i.succ)))).trans ?_
  exact eqToHom_conj_conj _ _ _ _ _

/-- A map of the bar construction composes members in the middle with the last member. -/
theorem lastMember_map :
    lastMember (at_mid v Y) (at_last v Y) (link v ((barProd v).map f x)) =
      inner (at_mid v X) (link v x) ((f.unop 0).toOrderHom (Fin.last _)) (Fin.last _)
        (Fin.le_last _) ≫ lastMember (at_mid v X) (at_last v X) (link v x) := by
  refine Eq.trans ?_ (inner_last (at_mid v X) (at_last v X) (link v x)
    ((f.unop 0).toOrderHom (Fin.last _)))
  refine (congrArg (fun g => eqToHom _ ≫ g ≫ eqToHom _) (link_map f x (Fin.last _)
    ((f.unop 0).toOrderHom (Fin.last _)).castSucc.succ (Fin.last _)
    (DeltaN.barFun_mid _ (Fin.last _)) (DeltaN.barFun_last _) (Fin.le_last _)
    ((at_mid v Y (Fin.last _)).symm.trans (at_mid v X _))
    ((at_last v X).symm.trans (at_last v Y)))).trans ?_
  exact eqToHom_conj_conj _ _ _ _ _

/-- A chain is determined by its members. -/
theorem members_injective {x y : (barProd v).obj X}
    (h₀ : firstMember (at_zero v X) (at_mid v X) (link v x) =
      firstMember (at_zero v X) (at_mid v X) (link v y))
    (h₁ : middleMember (at_mid v X) (link v x) = middleMember (at_mid v X) (link v y))
    (h₂ : lastMember (at_mid v X) (at_last v X) (link v x) =
      lastMember (at_mid v X) (at_last v X) (link v y)) : x = y := by
  have key : ∀ {k l p q : K} (e₁ : k = p) (e₂ : q = l) (α β : p ⟶ q),
      eqToHom e₁ ≫ α ≫ eqToHom e₂ = eqToHom e₁ ≫ β ≫ eqToHom e₂ → α = β := by
    rintro k l p q rfl rfl α β h
    simpa using h
  refine barProd_ext fun c => ?_
  induction c using Fin.cases with
  | zero => exact key _ _ _ _ h₀
  | succ c =>
    induction c using Fin.lastCases with
    | last => exact key _ _ _ _ h₂
    | cast i => exact key _ _ _ _ (congrFun h₁ i)

/-- There is a chain with given members. -/
theorem exists_members (m : v 0 ⟶ v 1) (g : Fin (X.unop.shape 0).len → (v 1 ⟶ v 1))
    (n : v 1 ⟶ v 2) : ∃ x : (barProd v).obj X,
      firstMember (at_zero v X) (at_mid v X) (link v x) = m ∧
        middleMember (at_mid v X) (link v x) = g ∧
          lastMember (at_mid v X) (at_last v X) (link v x) = n := by
  have key : ∀ {k l p q : K} (e₁ : k = p) (e₂ : q = l) (α : k ⟶ l),
      eqToHom e₁ ≫ (eqToHom e₁.symm ≫ α ≫ eqToHom e₂.symm) ≫ eqToHom e₂ = α := by
    rintro k l p q rfl rfl α
    simp
  let r : ∀ c : Fin ((X.unop.shape 0).len + 1),
      at' (I := DeltaN.two) v (DeltaN.barOverObj X.unop) c.succ.castSucc ⟶
        at' (I := DeltaN.two) v (DeltaN.barOverObj X.unop) c.succ.succ :=
    Fin.lastCases (eqToHom (at_mid v X (Fin.last _)).symm ≫ n ≫ eqToHom (at_last v X))
      fun i => eqToHom (at_mid v X i.castSucc).symm ≫ g i ≫ eqToHom (at_mid v X i.succ)
  have hr (i : Fin (X.unop.shape 0).len) : r i.castSucc = eqToHom (at_mid v X i.castSucc).symm ≫
      g i ≫ eqToHom (at_mid v X i.succ) := Fin.lastCases_castSucc ..
  have hr' : r (Fin.last _) = eqToHom (at_mid v X (Fin.last _)).symm ≫ n ≫
      eqToHom (at_last v X) := Fin.lastCases_last ..
  let l : ∀ c : Fin ((X.unop.shape 0).len + 2),
      at' (I := DeltaN.two) v (DeltaN.barOverObj X.unop) c.castSucc ⟶
        at' (I := DeltaN.two) v (DeltaN.barOverObj X.unop) c.succ :=
    Fin.cases (eqToHom (at_zero v X).symm ≫ m ≫ eqToHom (at_mid v X 0)) r
  have hl : link v (ofLinks v l) = l := funext fun c => link_ofLinks l c
  refine ⟨ofLinks v l, ?_, ?_, ?_⟩
  · rw [hl]
    exact key (at_zero v X) (at_mid v X 0).symm m
  · rw [hl]
    refine funext fun i => ?_
    refine Eq.trans ?_ (key (at_mid v X i.castSucc) (at_mid v X i.succ).symm (g i))
    exact congrArg (fun f => eqToHom (at_mid v X i.castSucc) ≫ f ≫
      eqToHom (at_mid v X i.succ).symm) (hr i)
  · rw [hl]
    refine Eq.trans ?_ (key (at_mid v X (Fin.last _)) (at_last v X).symm n)
    exact congrArg (fun f => eqToHom (at_mid v X (Fin.last _)) ≫ f ≫
      eqToHom (at_last v X).symm) hr'

end Chains

section Actions

variable (G M N : Type) [Monoid G] [MulAction Gᵐᵒᵖ M] [MulAction G N]

/-- The two-sided bar construction `B(M, G, N)` of a right action of the monoid `G` on `M` and a
left action on `N`: its simplices of dimension `a` are the families `(m, g₁, …, gₐ, n)`, the first
and the last face let `g₁` act on `m` and `gₐ` act on `n`, the other faces multiply two neighbours,
and the degeneracies insert the unit. -/
def actionBar : SSet.{0} where
  obj X := M × (Fin X.unop.len → G) × N
  map {X _} f := ↾fun x => (MulOpposite.op (segProd x.2.1 0 (f.unop.toOrderHom 0)) • x.1,
    barMap f.unop.toOrderHom x.2.1,
    segProd x.2.1 (f.unop.toOrderHom (Fin.last _)) X.unop.len • x.2.2)
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (congrArg (fun g => MulOpposite.op g • x.1) (segProd_self x.2.1 0)).trans
        (one_smul Gᵐᵒᵖ x.1)
    · exact barMap_id x.2.1
    · exact (congrArg (fun g => g • x.2.2) (segProd_self x.2.1 _)).trans (one_smul G x.2.2)
  map_comp {X Y Z} f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · refine Eq.trans ?_ (mul_smul _ _ _)
      refine congrArg (fun g => g • x.1) (Eq.trans ?_ (MulOpposite.op_mul _ _))
      refine congrArg MulOpposite.op ?_
      exact (segProd_mul x.2.1 (Nat.zero_le _)
        (f.unop.toOrderHom.monotone (Fin.zero_le (g.unop.toOrderHom 0)))).symm.trans
          (congrArg (segProd x.2.1 0 _ * ·) (segProd_barMap f.unop.toOrderHom x.2.1 0 _
            (Nat.zero_le _) (Nat.lt_succ_iff.1 (g.unop.toOrderHom 0).is_lt)).symm)
    · exact barMap_comp _ _ _
    · refine Eq.trans ?_ (mul_smul _ _ _)
      refine congrArg (fun g => g • x.2.2) ?_
      exact (segProd_mul x.2.1 (f.unop.toOrderHom.monotone (Fin.le_last (g.unop.toOrderHom _)))
        (Nat.lt_succ_iff.1 (Fin.is_lt _))).symm.trans
          (congrArg (· * segProd x.2.1 _ _) (segProd_barMap f.unop.toOrderHom x.2.1 _ _
            (Nat.lt_succ_iff.1 (g.unop.toOrderHom _).is_lt) le_rfl).symm)

/-- The object `[a]` of the simplex category and its maps, without the lift of the universe. -/
def toSimplex : (DeltaN.{1} 1)ᵒᵖ ⥤ SimplexCategoryᵒᵖ where
  obj X := op (X.unop.shape 0)
  map f := (f.unop 0).op

/-- The three objects of the collage in their order. -/
abbrev ends : Fin 3 → Collage := ![.left, .middle, .right]

/-- The right module `M` and the left module `N` over the algebra `G` in the sets with the cartesian
product. -/
def actionModules : NDelta.cellOver.{1} DeltaN.two ⟶
    Limits.pullback TypeProd.proj (NDelta.cut.{1} 1) :=
  @alg Collage (collageCategory G M N) DeltaN.two ends

/-- The simplicial set of chains in the collage of the two actions is `B(M, G, N)`. -/
theorem nonempty_barProd_iso :
    Nonempty (@barProd Collage (collageCategory G M N) ends ≅ toSimplex ⋙ actionBar G M N) := by
  let _ := collageCategory G M N
  have hin {X : (DeltaN.{1} 1)ᵒᵖ} (x : (barProd ends).obj X) :=
    inner_eq_segProd (at_mid ends X) (link ends x) (G := G) id rfl fun _ _ => rfl
  let φ (X : (DeltaN.{1} 1)ᵒᵖ) (x : (barProd ends).obj X) :
      M × (Fin (X.unop.shape 0).len → G) × N :=
    (firstMember (at_zero ends X) (at_mid ends X) (link ends x),
      middleMember (at_mid ends X) (link ends x),
      lastMember (at_mid ends X) (at_last ends X) (link ends x))
  have hφ (X : (DeltaN.{1} 1)ᵒᵖ) : Function.Bijective (φ X) :=
    ⟨fun x y h => members_injective (congrArg Prod.fst h) (congrArg (fun z => z.2.1) h)
      (congrArg (fun z => z.2.2) h), fun z => by
        obtain ⟨x, h₀, h₁, h₂⟩ := exists_members (v := ends) (X := X) z.1 z.2.1 z.2.2
        exact ⟨x, Prod.ext h₀ (Prod.ext h₁ h₂)⟩⟩
  refine ⟨NatIso.ofComponents (fun X => (Equiv.ofBijective (φ X) (hφ X)).toIso) fun {X Y} f => ?_⟩
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · refine (firstMember_map f x).trans ?_
    exact congrArg (fun g : G => MulOpposite.op g • (show M from
      firstMember (at_zero ends X) (at_mid ends X) (link ends x))) (hin x _ _ _)
  · exact funext fun i => (middleMember_map f x i).trans (hin x _ _ _)
  · refine (lastMember_map f x).trans ?_
    exact congrArg (fun g : G => g • (show N from
      lastMember (at_mid ends X) (at_last ends X) (link ends x))) (hin x _ _ _)

end Actions

end ComparisonTheorems.IntervalModules
