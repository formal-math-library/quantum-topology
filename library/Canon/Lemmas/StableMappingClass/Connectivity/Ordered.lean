/-
Acyclicity of ordered complexes deduced from that of bipartite complexes.
-/
import Canon.Lemmas.StableMappingClass.Acyclic.BadSimplex
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Ordered complexes

`T` is a family of finite sets of vertices, closed downward (in the application: nonseparating
systems of arcs between two boundary points), and `r₀`, `r₁` order each member of `T` linearly
(the orders at the two ends).  The ordered subcomplex consists of the members whose two orders
agree.

For `ρ ∈ T` the other vertices fall into cells: the cell of `v` is the pair of the subsets of `ρ`
below `v` in the two orders (the gaps of the two end points that `v` uses once one cuts along `ρ`).
If for every `ρ` and every cell the complex of simplices in that cell is `d (g - #ρ)`-acyclic,
`d n = ⌊(n - 3) / 2⌋`, then the ordered complex is `d g`-acyclic.  One allowed cell is treated by
removing bad simplices, those in which every vertex is out of order with another one, and further
cells are added one at a time.
-/

namespace StableMappingClass.Ordered

open Finset

variable {V : Type*}

/-- The relation `r` is a strict linear order on every member of `T`. -/
structure IsOrderedBy (T : Set (Finset V)) (r : V → V → Prop) : Prop where
  irrefl : ∀ v, ¬ r v v
  trans : ∀ σ ∈ T, ∀ u ∈ σ, ∀ v ∈ σ, ∀ w ∈ σ, r u v → r v w → r u w
  total : ∀ σ ∈ T, ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → r u v ∨ r v u

/-- In an ordered family no two vertices of one simplex are in both orders. -/
theorem IsOrderedBy.asymm {T : Set (Finset V)} {r : V → V → Prop} (h : IsOrderedBy T r)
    {σ : Finset V} (hσ : σ ∈ T) {u v : V} (hu : u ∈ σ) (hv : v ∈ σ) (huv : r u v) : ¬ r v u :=
  fun hvu => h.irrefl u (h.trans σ hσ u hu v hv u hu huv hvu)

open scoped Classical in
/-- The members of `ρ` below `v`. -/
noncomputable def below (r : V → V → Prop) (ρ : Finset V) (v : V) : Finset V :=
  ρ.filter (r · v)

/-- Membership of `below`. -/
theorem mem_below {r : V → V → Prop} {ρ : Finset V} {v w : V} :
    w ∈ below r ρ v ↔ w ∈ ρ ∧ r w v := by
  simp [below]

/-- The subset `A` of `ρ` is an initial segment. -/
def IsInitial (r : V → V → Prop) (ρ A : Finset V) : Prop :=
  A ⊆ ρ ∧ ∀ u ∈ ρ, ∀ w ∈ A, r u w → u ∈ A

/-- Two vertices are in order if the two relations agree on them. -/
def InOrder (r₀ r₁ : V → V → Prop) (u v : V) : Prop :=
  (r₀ u v ↔ r₁ u v) ∧ (r₀ v u ↔ r₁ v u)

/-- Being in order is symmetric. -/
theorem InOrder.symm {r₀ r₁ : V → V → Prop} {u v : V} (h : InOrder r₀ r₁ u v) :
    InOrder r₀ r₁ v u :=
  And.symm h

/-- The cell of a vertex with respect to `ρ`. -/
noncomputable def cellOf (r₀ r₁ : V → V → Prop) (ρ : Finset V) (v : V) : Finset V × Finset V :=
  (below r₀ ρ v, below r₁ ρ v)

variable [DecidableEq V]

/-- The simplices of the link of `ρ` all of whose vertices lie in the cell `c`. -/
def cellComplex (T : Set (Finset V)) (r₀ r₁ : V → V → Prop) (ρ : Finset V)
    (c : Finset V × Finset V) : Set (Finset V) :=
  {τ | τ ∪ ρ ∈ T ∧ Disjoint τ ρ ∧ ∀ v ∈ τ, cellOf r₀ r₁ ρ v = c}

/-- The ordered simplices of the link of `ρ` with vertices in the cells `C`. -/
def orderedComplex (T : Set (Finset V)) (r₀ r₁ : V → V → Prop) (ρ : Finset V)
    (C : Finset (Finset V × Finset V)) : Set (Finset V) :=
  {τ | τ ∪ ρ ∈ T ∧ Disjoint τ ρ ∧ (∀ v ∈ τ, cellOf r₀ r₁ ρ v ∈ C) ∧
    ∀ u ∈ τ, ∀ v ∈ τ, InOrder r₀ r₁ u v}

/-- An admissible family of cells: pairs of initial segments, strictly increasing in both ends
together. -/
structure IsAdmissible (r₀ r₁ : V → V → Prop) (ρ : Finset V)
    (C : Finset (Finset V × Finset V)) : Prop where
  initial₀ : ∀ c ∈ C, IsInitial r₀ ρ c.1
  initial₁ : ∀ c ∈ C, IsInitial r₁ ρ c.2
  strict : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
    (c.1 ⊂ c'.1 ∧ c.2 ⊂ c'.2) ∨ (c'.1 ⊂ c.1 ∧ c'.2 ⊂ c.2)

variable {T : Set (Finset V)} {r r₀ r₁ : V → V → Prop} {ρ σ τ : Finset V}
  {C : Finset (Finset V × Finset V)}

omit [DecidableEq V] in
/-- A vertex whose gap in `ρ` lies strictly lower precedes. -/
theorem rel_of_below_ssubset (h : IsOrderedBy T r) {π : Finset V} (hπ : π ∈ T) (hρ : ρ ⊆ π)
    {u v : V} (hu : u ∈ π) (hv : v ∈ π) (huρ : u ∉ ρ) (hlt : below r ρ u ⊂ below r ρ v) :
    r u v := by
  obtain ⟨w, hwv, hwu⟩ := Finset.exists_of_ssubset hlt
  rw [mem_below] at hwv hwu
  have hwπ := hρ hwv.1
  rcases h.total π hπ u hu w hwπ (fun e => huρ (e ▸ hwv.1)) with h' | h'
  · exact h.trans π hπ u hu w hwπ v hv h' hwv.2
  · exact absurd ⟨hwv.1, h'⟩ hwu

omit [DecidableEq V] in
/-- Vertices in two different cells of an admissible family are in order. -/
theorem inOrder_of_cell_ne (h₀ : IsOrderedBy T r₀) (h₁ : IsOrderedBy T r₁)
    (hC : IsAdmissible r₀ r₁ ρ C) {π : Finset V} (hπ : π ∈ T) (hρ : ρ ⊆ π) {u v : V}
    (hu : u ∈ π) (hv : v ∈ π) (huρ : u ∉ ρ) (hvρ : v ∉ ρ)
    (hcu : cellOf r₀ r₁ ρ u ∈ C) (hcv : cellOf r₀ r₁ ρ v ∈ C)
    (hne : cellOf r₀ r₁ ρ u ≠ cellOf r₀ r₁ ρ v) : InOrder r₀ r₁ u v := by
  rcases hC.strict _ hcu _ hcv hne with ⟨a, b⟩ | ⟨a, b⟩
  · have ha := rel_of_below_ssubset h₀ hπ hρ hu hv huρ a
    have hb := rel_of_below_ssubset h₁ hπ hρ hu hv huρ b
    exact ⟨iff_of_true ha hb, iff_of_false (h₀.asymm hπ hu hv ha) (h₁.asymm hπ hu hv hb)⟩
  · have ha := rel_of_below_ssubset h₀ hπ hρ hv hu hvρ a
    have hb := rel_of_below_ssubset h₁ hπ hρ hv hu hvρ b
    exact ⟨iff_of_false (h₀.asymm hπ hv hu ha) (h₁.asymm hπ hv hu hb), iff_of_true ha hb⟩

/-- The gap in a union is the union of the gaps. -/
theorem below_union (v : V) : below r (ρ ∪ σ) v = below r ρ v ∪ below r σ v := by
  ext w
  simp only [mem_below, mem_union]
  tauto

/-- A decomposition along two disjoint sets is unique. -/
theorem union_eq_union_iff {A A' B B' : Finset V} (hd : Disjoint ρ σ) (hA : A ⊆ ρ)
    (hA' : A' ⊆ ρ) (hB : B ⊆ σ) (hB' : B' ⊆ σ) :
    A ∪ B = A' ∪ B' ↔ A = A' ∧ B = B' := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2]⟩
  all_goals
    ext x
    have hx := Finset.ext_iff.1 h x
    simp only [mem_union] at hx
    have d1 : x ∈ ρ → x ∉ σ := fun a => Finset.disjoint_left.mp hd a
    have a1 : x ∈ A → x ∈ ρ := fun a => hA a
    have a2 : x ∈ A' → x ∈ ρ := fun a => hA' a
    have b1 : x ∈ B → x ∈ σ := fun a => hB a
    have b2 : x ∈ B' → x ∈ σ := fun a => hB' a
    tauto

/-- The cell of a vertex in a union determines, and is determined by, the two cells. -/
theorem below_union_eq_iff (hd : Disjoint ρ σ) {A B : Finset V} (hA : A ⊆ ρ) (hB : B ⊆ σ)
    (v : V) : below r (ρ ∪ σ) v = A ∪ B ↔ below r ρ v = A ∧ below r σ v = B := by
  rw [below_union]
  exact union_eq_union_iff hd (fun _ hx => (mem_below.1 hx).1) hA
    (fun _ hx => (mem_below.1 hx).1) hB

/-- An initial segment of a cut inside one gap gives an initial segment of the union. -/
theorem isInitial_union (h : IsOrderedBy T r) (hπ : ρ ∪ σ ∈ T) {A B : Finset V}
    (hA : IsInitial r ρ A) (hB : IsInitial r σ B) (hlow : ∀ u ∈ σ, u ∉ B → A ⊆ below r ρ u)
    (hhigh : ∀ w ∈ B, below r ρ w ⊆ A) : IsInitial r (ρ ∪ σ) (A ∪ B) := by
  refine ⟨union_subset_union hA.1 hB.1, fun u hu w hw huw => ?_⟩
  simp only [mem_union] at hu hw ⊢
  rcases hu with hu | hu <;> rcases hw with hw | hw
  · exact Or.inl (hA.2 u hu w hw huw)
  · exact Or.inl (hhigh w hw (mem_below.2 ⟨hu, huw⟩))
  · by_contra hcon
    rw [not_or] at hcon
    exact h.asymm hπ (mem_union_right _ hu) (mem_union_left _ (hA.1 hw)) huw
      (mem_below.1 (hlow u hu hcon.2 hw)).2
  · exact Or.inr (hB.2 u hu w hw huw)

omit [DecidableEq V] in
/-- Initial segments of a linearly ordered simplex are nested. -/
theorem IsInitial.subset_or_subset (h : IsOrderedBy T r) {π : Finset V} (hπ : π ∈ T)
    (hσ : σ ⊆ π) {A B : Finset V} (hA : IsInitial r σ A) (hB : IsInitial r σ B) :
    A ⊆ B ∨ B ⊆ A := by
  by_contra hcon
  rw [not_or, Finset.not_subset, Finset.not_subset] at hcon
  obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hcon
  rcases h.total π hπ a (hσ (hA.1 ha)) b (hσ (hB.1 hb)) (fun e => ha' (e ▸ hb)) with h' | h'
  · exact ha' (hB.2 a (hA.1 ha) b hb h')
  · exact hb' (hA.2 b (hB.1 hb) a ha h')

open scoped Classical in
/-- The cells of `ρ ∪ σ` in which an arc is in order with all of `σ`, inside the cell `c`. -/
noncomputable def allowedCells (r₀ r₁ : V → V → Prop) (σ : Finset V)
    (c : Finset V × Finset V) : Finset (Finset V × Finset V) :=
  (σ.powerset.filter fun A => IsInitial r₀ σ A ∧ IsInitial r₁ σ A).image
    fun A => (c.1 ∪ A, c.2 ∪ A)

/-- Membership of `allowedCells`. -/
theorem mem_allowedCells {c x : Finset V × Finset V} :
    x ∈ allowedCells r₀ r₁ σ c ↔
      ∃ A, IsInitial r₀ σ A ∧ IsInitial r₁ σ A ∧ (c.1 ∪ A, c.2 ∪ A) = x := by
  simp only [allowedCells, mem_image, mem_filter, mem_powerset]
  exact ⟨fun ⟨A, ⟨_, a, b⟩, e⟩ => ⟨A, a, b, e⟩, fun ⟨A, a, b, e⟩ => ⟨A, ⟨a.1, a, b⟩, e⟩⟩

/-- The first corner is allowed. -/
theorem allowedCells_nonempty (c : Finset V × Finset V) :
    (allowedCells r₀ r₁ σ c).Nonempty :=
  ⟨(c.1 ∪ ∅, c.2 ∪ ∅), mem_allowedCells.2
    ⟨∅, ⟨empty_subset _, by simp⟩, ⟨empty_subset _, by simp⟩, rfl⟩⟩

/-- The allowed cells form an admissible family. -/
theorem isAdmissible_allowedCells (h₀ : IsOrderedBy T r₀) (h₁ : IsOrderedBy T r₁)
    (hπ : ρ ∪ σ ∈ T) (hd : Disjoint ρ σ) {c : Finset V × Finset V}
    (hc₀ : IsInitial r₀ ρ c.1) (hc₁ : IsInitial r₁ ρ c.2)
    (hσc : ∀ v ∈ σ, cellOf r₀ r₁ ρ v = c) :
    IsAdmissible r₀ r₁ (ρ ∪ σ) (allowedCells r₀ r₁ σ c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨A, hA, -, rfl⟩ := mem_allowedCells.1 hx
    refine isInitial_union h₀ hπ hc₀ hA (fun u hu _ => ?_) (fun w hw => ?_)
    · exact (congrArg Prod.fst (hσc u hu)).symm.subset
    · exact (congrArg Prod.fst (hσc w (hA.1 hw))).subset
  · intro x hx
    obtain ⟨A, -, hA, rfl⟩ := mem_allowedCells.1 hx
    refine isInitial_union h₁ hπ hc₁ hA (fun u hu _ => ?_) (fun w hw => ?_)
    · exact (congrArg Prod.snd (hσc u hu)).symm.subset
    · exact (congrArg Prod.snd (hσc w (hA.1 hw))).subset
  · rintro x hx y hy hne
    obtain ⟨A, hA, -, rfl⟩ := mem_allowedCells.1 hx
    obtain ⟨B, hB, -, rfl⟩ := mem_allowedCells.1 hy
    have hAB : A ≠ B := fun e => hne (by rw [e])
    have key : ∀ D : Finset V, D ⊆ ρ → ∀ {P Q : Finset V}, P ⊆ σ → Q ⊆ σ → P ⊂ Q →
        D ∪ P ⊂ D ∪ Q := by
      intro D hD P Q hP hQ hPQ
      refine Finset.ssubset_iff_subset_ne.2 ⟨union_subset_union_right hPQ.subset, fun e => ?_⟩
      exact hPQ.ne ((union_eq_union_iff hd hD hD hP hQ).1 e).2
    rcases IsInitial.subset_or_subset h₀ hπ subset_union_right hA hB with h' | h'
    · have := Finset.ssubset_iff_subset_ne.2 ⟨h', hAB⟩
      exact Or.inl ⟨key _ hc₀.1 hA.1 hB.1 this, key _ hc₁.1 hA.1 hB.1 this⟩
    · have := Finset.ssubset_iff_subset_ne.2 ⟨h', hAB.symm⟩
      exact Or.inr ⟨key _ hc₀.1 hB.1 hA.1 this, key _ hc₁.1 hB.1 hA.1 this⟩

/-- The good link of a bad simplex `σ` of a cell is an ordered complex over the allowed cells. -/
theorem goodLink_eq (h₀ : IsOrderedBy T r₀) (h₁ : IsOrderedBy T r₁) (hd : Disjoint ρ σ)
    {c : Finset V × Finset V} (hc₀ : IsInitial r₀ ρ c.1) (hc₁ : IsInitial r₁ ρ c.2)
    (hσc : ∀ v ∈ σ, cellOf r₀ r₁ ρ v = c) :
    {τ | τ ∈ orderedComplex T r₀ r₁ ρ {c} ∧ Disjoint τ σ ∧
        τ ∪ σ ∈ cellComplex T r₀ r₁ ρ c ∧ ∀ v ∈ τ, ∀ w ∈ σ, InOrder r₀ r₁ v w} =
      {τ | τ ∪ ρ ∈ T ∧ τ ∈ orderedComplex T r₀ r₁ (ρ ∪ σ) (allowedCells r₀ r₁ σ c)} := by
  ext τ
  simp only [Set.mem_ofPred_eq, orderedComplex, cellComplex, mem_singleton]
  constructor
  · rintro ⟨⟨hτρ, hdτρ, hτc, hord⟩, hdτσ, ⟨hu, -, -⟩, hτσ⟩
    have hall : τ ∪ (ρ ∪ σ) ∈ T := by
      rwa [union_comm ρ, ← union_assoc]
    refine ⟨hτρ, hall, disjoint_union_right.2 ⟨hdτρ, hdτσ⟩, fun v hv => ?_, hord⟩
    have hsame : below r₀ σ v = below r₁ σ v := by
      ext w
      simp only [mem_below, and_congr_right_iff]
      exact fun hw => (hτσ v hv w hw).2
    have hvm : v ∈ τ ∪ (ρ ∪ σ) := mem_union_left _ hv
    have hsub : σ ⊆ τ ∪ (ρ ∪ σ) := fun x hx => mem_union_right _ (mem_union_right _ hx)
    have hinit : ∀ {r}, IsOrderedBy T r → IsInitial r σ (below r σ v) := fun hr =>
      ⟨fun x hx => (mem_below.1 hx).1, fun u hu w hw huw => mem_below.2
        ⟨hu, hr.trans _ hall u (hsub hu) w (hsub (mem_below.1 hw).1) v hvm huw
          (mem_below.1 hw).2⟩⟩
    refine mem_allowedCells.2 ⟨below r₀ σ v, hinit h₀, hsame ▸ hinit h₁, ?_⟩
    rw [← hτc v hv]
    simp only [cellOf, below_union, ← hsame]
  · rintro ⟨hτρ, hall, hdis, hcells, hord⟩
    obtain ⟨hdτρ, hdτσ⟩ := disjoint_union_right.1 hdis
    have hsplit : ∀ v ∈ τ, cellOf r₀ r₁ ρ v = c ∧ below r₀ σ v = below r₁ σ v := by
      intro v hv
      obtain ⟨A, hA, hA', he⟩ := mem_allowedCells.1 (hcells v hv)
      have e₀ := (below_union_eq_iff hd hc₀.1 hA.1 v).1 (congrArg Prod.fst he).symm
      have e₁ := (below_union_eq_iff hd hc₁.1 hA'.1 v).1 (congrArg Prod.snd he).symm
      exact ⟨Prod.ext e₀.1 e₁.1, e₀.2.trans e₁.2.symm⟩
    refine ⟨⟨hτρ, hdτρ, fun v hv => (hsplit v hv).1, hord⟩, hdτσ, ⟨?_, ?_, ?_⟩, ?_⟩
    · rwa [union_assoc, union_comm σ]
    · exact disjoint_union_left.2 ⟨hdτρ, hd.symm⟩
    · intro v hv
      rcases mem_union.1 hv with hv | hv
      exacts [(hsplit v hv).1, hσc v hv]
    · intro v hv w hw
      have hvm : v ∈ τ ∪ (ρ ∪ σ) := mem_union_left _ hv
      have hwm : w ∈ τ ∪ (ρ ∪ σ) := mem_union_right _ (mem_union_right _ hw)
      have hne : v ≠ w := fun e => Finset.disjoint_left.1 hdτσ hv (e ▸ hw)
      have hwv : r₀ w v ↔ r₁ w v := by
        have := congrArg (w ∈ ·) (hsplit v hv).2
        simpa [mem_below, hw] using this
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, hwv⟩
      · exact (h₁.total _ hall v hvm w hwm hne).resolve_right
          (fun h' => h₀.asymm hall hvm hwm h (hwv.2 h'))
      · exact (h₀.total _ hall v hvm w hwm hne).resolve_right
          (fun h' => h₁.asymm hall hvm hwm h (hwv.1 h'))

/-- The cell that `c'` becomes after cutting along `σ`, which lies in the cell `c`. -/
def shiftCell (σ : Finset V) (c c' : Finset V × Finset V) : Finset V × Finset V :=
  if c'.1 ⊂ c.1 then c' else (c'.1 ∪ σ, c'.2 ∪ σ)

/-- Cutting along `σ` in the cell `c` carries the other cells to an admissible family. -/
theorem isAdmissible_image_shiftCell (h₀ : IsOrderedBy T r₀) (h₁ : IsOrderedBy T r₁)
    (hπ : ρ ∪ σ ∈ T) (hd : Disjoint ρ σ) {c : Finset V × Finset V} (hc : c ∉ C)
    (hC : IsAdmissible r₀ r₁ ρ (insert c C)) (hσc : ∀ v ∈ σ, cellOf r₀ r₁ ρ v = c) :
    IsAdmissible r₀ r₁ (ρ ∪ σ) (C.image (shiftCell σ c)) := by
  have side : ∀ c' ∈ C, (c'.1 ⊂ c.1 ∧ c'.2 ⊂ c.2) ∨ (¬ c'.1 ⊂ c.1 ∧ c.1 ⊂ c'.1 ∧ c.2 ⊂ c'.2) := by
    intro c' hc'
    rcases hC.strict c' (mem_insert_of_mem hc') c (mem_insert_self c C)
      (fun e => hc (e ▸ hc')) with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨fun e => lt_asymm h'.1 e, h'⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [forall_mem_image]
    intro c' hc'
    have hi := hC.initial₀ c' (mem_insert_of_mem hc')
    rcases side c' hc' with h' | h'
    · rw [shiftCell, if_pos h'.1, ← union_empty c'.1]
      exact isInitial_union h₀ hπ hi ⟨empty_subset _, by simp⟩
        (fun u hu _ => h'.1.subset.trans (congrArg Prod.fst (hσc u hu)).symm.subset) (by simp)
    · rw [shiftCell, if_neg h'.1]
      exact isInitial_union h₀ hπ hi ⟨Subset.rfl, fun u hu _ _ _ => hu⟩
        (fun u hu hu' => absurd hu hu')
        (fun w hw => (congrArg Prod.fst (hσc w hw)).subset.trans h'.2.1.subset)
  · simp only [forall_mem_image]
    intro c' hc'
    have hi := hC.initial₁ c' (mem_insert_of_mem hc')
    rcases side c' hc' with h' | h'
    · rw [shiftCell, if_pos h'.1, ← union_empty c'.2]
      exact isInitial_union h₁ hπ hi ⟨empty_subset _, by simp⟩
        (fun u hu _ => h'.2.subset.trans (congrArg Prod.snd (hσc u hu)).symm.subset) (by simp)
    · rw [shiftCell, if_neg h'.1]
      exact isInitial_union h₁ hπ hi ⟨Subset.rfl, fun u hu _ _ _ => hu⟩
        (fun u hu hu' => absurd hu hu')
        (fun w hw => (congrArg Prod.snd (hσc w hw)).subset.trans h'.2.2.subset)
  · simp only [forall_mem_image]
    intro x hx y hy hne
    have mono : ∀ {A B : Finset V}, A ⊆ ρ → B ⊆ ρ → A ⊂ B → A ∪ σ ⊂ B ∪ σ := by
      intro A B hA hB hAB
      refine Finset.ssubset_iff_subset_ne.2 ⟨union_subset_union_left hAB.subset, fun e => ?_⟩
      exact hAB.ne ((union_eq_union_iff hd hA hB Subset.rfl Subset.rfl).1 e).1
    have hsub : ∀ z ∈ C, z.1 ⊆ ρ ∧ z.2 ⊆ ρ := fun z hz =>
      ⟨(hC.initial₀ z (mem_insert_of_mem hz)).1, (hC.initial₁ z (mem_insert_of_mem hz)).1⟩
    have hxy := hC.strict x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
      (fun e => hne (by rw [e]))
    have cross : ∀ {A D B : Finset V}, A ⊂ D → D ⊂ B → A ⊂ B ∪ σ :=
      fun hAD hDB => lt_of_lt_of_le (lt_trans hAD hDB) subset_union_left
    rcases side x hx with hx' | hx' <;> rcases side y hy with hy' | hy'
    · simpa [shiftCell, hx'.1, hy'.1] using hxy
    · simp only [shiftCell, if_pos hx'.1, if_neg hy'.1]
      exact Or.inl ⟨cross hx'.1 hy'.2.1, cross hx'.2 hy'.2.2⟩
    · simp only [shiftCell, if_neg hx'.1, if_pos hy'.1]
      exact Or.inr ⟨cross hy'.1 hx'.2.1, cross hy'.2 hx'.2.2⟩
    · simp only [shiftCell, if_neg hx'.1, if_neg hy'.1]
      obtain ⟨x₁, x₂⟩ := hsub x hx
      obtain ⟨y₁, y₂⟩ := hsub y hy
      exact hxy.imp (fun h => ⟨mono x₁ y₁ h.1, mono x₂ y₂ h.2⟩)
        (fun h => ⟨mono y₁ x₁ h.1, mono y₂ x₂ h.2⟩)

/-- A vertex of another cell sees all or none of `σ` below it, as its cell dictates. -/
theorem cellOf_union_eq_shiftCell (h₀ : IsOrderedBy T r₀) (h₁ : IsOrderedBy T r₁)
    (hd : Disjoint ρ σ) {c : Finset V × Finset V} (hc : c ∉ C)
    (hC : IsAdmissible r₀ r₁ ρ (insert c C)) (hσc : ∀ v ∈ σ, cellOf r₀ r₁ ρ v = c)
    {π : Finset V} (hπ : π ∈ T) (hρ : ρ ⊆ π) (hσ : σ ⊆ π) {v : V} (hv : v ∈ π) (hvρ : v ∉ ρ)
    (hvc : cellOf r₀ r₁ ρ v ∈ C) :
    cellOf r₀ r₁ (ρ ∪ σ) v = shiftCell σ c (cellOf r₀ r₁ ρ v) := by
  have hne : cellOf r₀ r₁ ρ v ≠ c := fun e => hc (e ▸ hvc)
  have hσρ : ∀ w ∈ σ, w ∉ ρ := fun w hw h => Finset.disjoint_left.1 hd h hw
  rcases hC.strict _ (mem_insert_of_mem hvc) c (mem_insert_self c C) hne with h' | h'
  · have hvw : ∀ w ∈ σ, r₀ v w ∧ r₁ v w := fun w hw => by
      refine ⟨rel_of_below_ssubset h₀ hπ hρ hv (hσ hw) hvρ ?_,
        rel_of_below_ssubset h₁ hπ hρ hv (hσ hw) hvρ ?_⟩
      · exact lt_of_lt_of_eq h'.1 (congrArg Prod.fst (hσc w hw)).symm
      · exact lt_of_lt_of_eq h'.2 (congrArg Prod.snd (hσc w hw)).symm
    have e₀ : below r₀ σ v = ∅ := Finset.eq_empty_of_forall_notMem fun w hw =>
      h₀.asymm hπ hv (hσ (mem_below.1 hw).1) (hvw w (mem_below.1 hw).1).1 (mem_below.1 hw).2
    have e₁ : below r₁ σ v = ∅ := Finset.eq_empty_of_forall_notMem fun w hw =>
      h₁.asymm hπ hv (hσ (mem_below.1 hw).1) (hvw w (mem_below.1 hw).1).2 (mem_below.1 hw).2
    rw [shiftCell, if_pos h'.1]
    simp [cellOf, below_union, e₀, e₁]
  · have e₀ : below r₀ σ v = σ := by
      refine Finset.ext fun w => ⟨fun hw => (mem_below.1 hw).1, fun hw => mem_below.2 ⟨hw, ?_⟩⟩
      refine rel_of_below_ssubset h₀ hπ hρ (hσ hw) hv (hσρ w hw) ?_
      exact lt_of_eq_of_lt (congrArg Prod.fst (hσc w hw)) h'.1
    have e₁ : below r₁ σ v = σ := by
      refine Finset.ext fun w => ⟨fun hw => (mem_below.1 hw).1, fun hw => mem_below.2 ⟨hw, ?_⟩⟩
      refine rel_of_below_ssubset h₁ hπ hρ (hσ hw) hv (hσρ w hw) ?_
      exact lt_of_eq_of_lt (congrArg Prod.snd (hσc w hw)) h'.2
    rw [shiftCell, if_neg (lt_asymm h'.1)]
    simp [cellOf, below_union, e₀, e₁]

/-- The link, outside the new cell, of a simplex `σ` of that cell is an ordered complex over the
shifted cells. -/
theorem addingLink_eq (h₀ : IsOrderedBy T r₀) (h₁ : IsOrderedBy T r₁) (hd : Disjoint ρ σ)
    {c : Finset V × Finset V} (hc : c ∉ C) (hC : IsAdmissible r₀ r₁ ρ (insert c C))
    (hσc : ∀ v ∈ σ, cellOf r₀ r₁ ρ v = c) (hσo : ∀ u ∈ σ, ∀ v ∈ σ, InOrder r₀ r₁ u v) :
    {τ | (∀ v ∈ τ, cellOf r₀ r₁ ρ v ≠ c) ∧ τ ∪ σ ∈ orderedComplex T r₀ r₁ ρ (insert c C)} =
      orderedComplex T r₀ r₁ (ρ ∪ σ) (C.image (shiftCell σ c)) := by
  ext τ
  simp only [Set.mem_ofPred_eq, orderedComplex]
  constructor
  · rintro ⟨hτc, hu, hdis, hcells, hord⟩
    have hdτρ := (disjoint_union_left.1 hdis).1
    have hall : τ ∪ (ρ ∪ σ) ∈ T := by rwa [union_comm ρ, ← union_assoc]
    refine ⟨hall, disjoint_union_right.2 ⟨hdτρ, Finset.disjoint_left.2 fun v hv hv' =>
      hτc v hv (hσc v hv')⟩, fun v hv => ?_, fun u hu v hv => hord u (mem_union_left _ hu) v
        (mem_union_left _ hv)⟩
    have hvC : cellOf r₀ r₁ ρ v ∈ C :=
      (mem_insert.1 (hcells v (mem_union_left _ hv))).resolve_left (hτc v hv)
    exact mem_image.2 ⟨_, hvC, (cellOf_union_eq_shiftCell h₀ h₁ hd hc hC hσc hall
      (fun x hx => mem_union_right _ (mem_union_left _ hx))
      (fun x hx => mem_union_right _ (mem_union_right _ hx)) (mem_union_left _ hv)
      (Finset.disjoint_left.1 hdτρ hv) hvC).symm⟩
  · rintro ⟨hall, hdis, hcells, hord⟩
    obtain ⟨hdτρ, hdτσ⟩ := disjoint_union_right.1 hdis
    have hcell : ∀ v ∈ τ, cellOf r₀ r₁ ρ v ∈ C := by
      intro v hv
      obtain ⟨c', hc', he⟩ := mem_image.1 (hcells v hv)
      suffices cellOf r₀ r₁ ρ v = c' from this ▸ hc'
      have hi₀ := (hC.initial₀ c' (mem_insert_of_mem hc')).1
      have hi₁ := (hC.initial₁ c' (mem_insert_of_mem hc')).1
      have e₀ := (congrArg Prod.fst he).symm
      have e₁ := (congrArg Prod.snd he).symm
      unfold shiftCell at e₀ e₁
      split at e₀
      · rw [if_pos ‹_›, ← union_empty c'.2] at e₁
        rw [← union_empty c'.1] at e₀
        exact Prod.ext ((below_union_eq_iff hd hi₀ (empty_subset _) v).1 e₀).1
          ((below_union_eq_iff hd hi₁ (empty_subset _) v).1 e₁).1
      · rw [if_neg ‹_›] at e₁
        exact Prod.ext ((below_union_eq_iff hd hi₀ Subset.rfl v).1 e₀).1
          ((below_union_eq_iff hd hi₁ Subset.rfl v).1 e₁).1
    have hne : ∀ v ∈ τ, cellOf r₀ r₁ ρ v ≠ c := fun v hv e => hc (e ▸ hcell v hv)
    have hπ : τ ∪ (ρ ∪ σ) ∈ T := hall
    have cross : ∀ v ∈ τ, ∀ w ∈ σ, InOrder r₀ r₁ v w := fun v hv w hw =>
      inOrder_of_cell_ne h₀ h₁ hC hπ (fun x hx => mem_union_right _ (mem_union_left _ hx))
        (mem_union_left _ hv) (mem_union_right _ (mem_union_right _ hw))
        (Finset.disjoint_left.1 hdτρ hv) (fun h => Finset.disjoint_left.1 hd h hw)
        (mem_insert_of_mem (hcell v hv)) (by rw [hσc w hw]; exact mem_insert_self c C)
        (by rw [hσc w hw]; exact hne v hv)
    refine ⟨hne, ?_, disjoint_union_left.2 ⟨hdτρ, hd.symm⟩, fun v hv => ?_,
      fun u hu v hv => ?_⟩
    · rwa [union_assoc, union_comm σ]
    · rcases mem_union.1 hv with hv | hv
      · exact mem_insert_of_mem (hcell v hv)
      · rw [hσc v hv]; exact mem_insert_self c C
    · rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hv with hv | hv
      exacts [hord u hu v hv, cross u hu v hv, (cross v hv u hu).symm, hσo u hu v hv]

/-- The bound `(n + 1) / 2` on lengths, that is `⌊(n - 3) / 2⌋` on degrees, tolerates the drop
needed for bad simplices. -/
theorem bound_bad {g n c : ℕ} (hc : 2 ≤ c) :
    (g - n + 1) / 2 + 1 - c ≤ (g - (n + c) + 1) / 2 := by
  omega

/-- The bound `(n + 1) / 2` tolerates the drop needed for adding simplices. -/
theorem bound_add {g n c : ℕ} (hc : 1 ≤ c) : (g - n + 1) / 2 - c ≤ (g - (n + c) + 1) / 2 := by
  omega

omit [DecidableEq V] in
/-- A vertex is in order with itself. -/
theorem inOrder_self (h₀ : IsOrderedBy T r₀) (h₁ : IsOrderedBy T r₁) (v : V) :
    InOrder r₀ r₁ v v :=
  ⟨iff_of_false (h₀.irrefl v) (h₁.irrefl v), iff_of_false (h₀.irrefl v) (h₁.irrefl v)⟩

omit [DecidableEq V] in
/-- Vertices in a bad simplex are out of order with another, so there are at least two. -/
theorem two_le_card_of_bad (h₀ : IsOrderedBy T r₀) (h₁ : IsOrderedBy T r₁) (hne : σ.Nonempty)
    (h : ∀ v ∈ σ, ∃ w ∈ σ, ¬ InOrder r₀ r₁ v w) : 2 ≤ σ.card := by
  obtain ⟨v, hv⟩ := hne
  obtain ⟨w, hw, hvw⟩ := h v hv
  have hne' : v ≠ w := by
    rintro rfl
    exact hvw (inOrder_self h₀ h₁ v)
  exact Finset.one_lt_card.2 ⟨v, hv, w, hw, hne'⟩

/-- Cell complexes are complexes. -/
theorem isLowerSet_cellComplex (hT : IsLowerSet T) (c : Finset V × Finset V) :
    IsLowerSet (cellComplex T r₀ r₁ ρ c) := fun _ _ hts hs =>
  ⟨hT (union_subset_union_left hts) hs.1, hs.2.1.mono_left hts, fun v hv => hs.2.2 v (hts hv)⟩

/-- Ordered complexes are complexes. -/
theorem isLowerSet_orderedComplex (hT : IsLowerSet T) :
    IsLowerSet (orderedComplex T r₀ r₁ ρ C) := fun _ _ hts hs =>
  ⟨hT (union_subset_union_left hts) hs.1, hs.2.1.mono_left hts,
    fun v hv => hs.2.2.1 v (hts hv), fun u hu v hv => hs.2.2.2 u (hts hu) v (hts hv)⟩

/-- **Ordered complexes are acyclic.** If the complex of simplices in each cell of each simplex
`ρ` is `⌊(g - #ρ - 3) / 2⌋`-acyclic, so is the ordered complex of every admissible family of
cells. -/
theorem acyclic_orderedComplex (hT : IsLowerSet T)
    (h₀ : IsOrderedBy T r₀) (h₁ : IsOrderedBy T r₁) {g : ℕ}
    (hcell : ∀ ρ ∈ T, ∀ c : Finset V × Finset V, IsInitial r₀ ρ c.1 → IsInitial r₁ ρ c.2 →
      Acyclic (cellComplex T r₀ r₁ ρ c) ((g - ρ.card + 1) / 2))
    (ρ : Finset V) (hρ : ρ ∈ T) (C : Finset (Finset V × Finset V)) (hne : C.Nonempty)
    (hC : IsAdmissible r₀ r₁ ρ C) :
    Acyclic (orderedComplex T r₀ r₁ ρ C) ((g - ρ.card + 1) / 2) := by
  induction hm : g - ρ.card using Nat.strong_induction_on generalizing ρ C with
  | _ m ih =>
    subst hm
    rcases Nat.eq_zero_or_pos (g - ρ.card) with hz | hpos
    · exact Acyclic.mono (Acyclic.acyclic_zero _) (by omega)
    induction hne using Finset.Nonempty.cons_induction with
    | singleton c =>
      have hc₀ := hC.initial₀ c (mem_singleton_self c)
      have hc₁ := hC.initial₁ c (mem_singleton_self c)
      let Bad : Set (Finset V) :=
        {σ | σ.Nonempty ∧ ∀ v ∈ σ, ∃ w ∈ σ, ¬ InOrder r₀ r₁ v w}
      have hgood : orderedComplex T r₀ r₁ ρ {c} =
          Acyclic.goodFaces (cellComplex T r₀ r₁ ρ c) Bad := by
        ext π
        simp only [orderedComplex, Acyclic.goodFaces, cellComplex, mem_singleton, Set.mem_ofPred_eq]
        refine ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, fun b hb hbπ => ?_⟩, fun h =>
          ⟨h.1.1, h.1.2.1, h.1.2.2, fun u hu v hv => ?_⟩⟩
        · obtain ⟨v, hv⟩ := hb.1
          obtain ⟨w, hw, hvw⟩ := hb.2 v hv
          exact hvw (h.2.2.2 v (hbπ hv) w (hbπ hw))
        · by_contra hcon
          refine h.2 {u, v} ⟨⟨u, mem_insert_self _ _⟩, ?_⟩ (by simp [insert_subset_iff, hu, hv])
          intro z hz
          rcases mem_insert.1 hz with rfl | hz
          · exact ⟨v, by simp, hcon⟩
          · rw [mem_singleton] at hz
            subst hz
            exact ⟨u, by simp, fun h' => hcon h'.symm⟩
      rw [hgood]
      refine Acyclic.good (isLowerSet_cellComplex hT c) (fun b hb => hb.1) ?_
        (hcell ρ hρ c hc₀ hc₁) ?_
      · intro a ha b hb _
        refine ⟨ha.1.mono subset_union_left, fun v hv => ?_⟩
        rcases mem_union.1 hv with h | h
        · exact (ha.2 v h).imp fun w hw => ⟨mem_union_left _ hw.1, hw.2⟩
        · exact (hb.2 v h).imp fun w hw => ⟨mem_union_right _ hw.1, hw.2⟩
      intro σ hσb hσ
      obtain ⟨hσne, hσbad⟩ := hσb
      have hp : 2 ≤ σ.card := two_le_card_of_bad h₀ h₁ hσne hσbad
      obtain ⟨hσT, hd, hσc⟩ := hσ
      have hcard : (ρ ∪ σ).card = ρ.card + σ.card := card_union_of_disjoint hd.symm
      have hπ : ρ ∪ σ ∈ T := by rwa [union_comm]
      have hlink : Acyclic.goodLink (cellComplex T r₀ r₁ ρ c) Bad σ =
          {τ | τ ∈ orderedComplex T r₀ r₁ ρ {c} ∧ Disjoint τ σ ∧
            τ ∪ σ ∈ cellComplex T r₀ r₁ ρ c ∧ ∀ v ∈ τ, ∀ w ∈ σ, InOrder r₀ r₁ v w} := by
        ext τ
        simp only [Acyclic.goodLink, Acyclic.link, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hdis, hK⟩, hgd⟩
          have key : ∀ v ∈ τ, ∀ w ∈ σ ∪ τ, InOrder r₀ r₁ v w := by
            intro v hv w hw
            by_contra hcon
            refine Finset.disjoint_left.1 hdis (hgd (σ ∪ {v, w}) ⟨hσne.mono subset_union_left,
              fun z hz => ?_⟩ ?_ (mem_union_right _ (mem_insert_self v {w}))) hv
            · simp only [mem_union, mem_insert, mem_singleton] at hz
              rcases hz with hz | rfl | rfl
              · exact (hσbad z hz).imp fun y hy => ⟨mem_union_left _ hy.1, hy.2⟩
              · exact ⟨w, by simp, hcon⟩
              · exact ⟨v, by simp, fun h' => hcon h'.symm⟩
            · refine union_subset subset_union_left ?_
              rw [insert_subset_iff, singleton_subset_iff]
              exact ⟨mem_union_right _ hv, hw⟩
          rw [union_comm] at hK
          refine ⟨⟨?_, hK.2.1.mono_left subset_union_left, fun v hv => mem_singleton.2
            (hK.2.2 v (mem_union_left _ hv)), fun u hu v hv => key u hu v (mem_union_right _ hv)⟩,
            hdis.symm, hK, fun v hv w hw => key v hv w (mem_union_left _ hw)⟩
          exact hT (union_subset_union_left subset_union_left) hK.1
        · rintro ⟨hτ, hdis, hK, hcross⟩
          rw [union_comm] at hK
          refine ⟨⟨hdis.symm, hK⟩, fun b hb hbs v hv => ?_⟩
          by_contra hvσ
          have hvτ : v ∈ τ := (mem_union.1 (hbs hv)).resolve_left hvσ
          obtain ⟨w, hw, hvw⟩ := hb.2 v hv
          rcases mem_union.1 (hbs hw) with h | h
          · exact hvw (hcross v hvτ w h)
          · exact hvw (hτ.2.2.2 v hvτ w h)
      rw [hlink, goodLink_eq h₀ h₁ hd.symm hc₀ hc₁ hσc]
      have hsimp : {τ | τ ∪ ρ ∈ T ∧
            τ ∈ orderedComplex T r₀ r₁ (ρ ∪ σ) (allowedCells r₀ r₁ σ c)} =
          orderedComplex T r₀ r₁ (ρ ∪ σ) (allowedCells r₀ r₁ σ c) := by
        ext τ
        exact ⟨And.right, fun h => ⟨hT (union_subset_union_right subset_union_left) h.1, h⟩⟩
      rw [hsimp]
      refine Acyclic.mono (ih _ (by omega) (ρ ∪ σ) hπ _ (allowedCells_nonempty c)
        (isAdmissible_allowedCells h₀ h₁ hπ hd.symm hc₀ hc₁ hσc) rfl) ?_
      rw [hcard]
      exact bound_bad hp
    | cons c C hc hne' ihC =>
      rw [cons_eq_insert] at hC ⊢
      have hC' : IsAdmissible r₀ r₁ ρ C :=
        ⟨fun x hx => hC.initial₀ x (mem_insert_of_mem hx),
          fun x hx => hC.initial₁ x (mem_insert_of_mem hx),
          fun x hx y hy => hC.strict x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)⟩
      refine Acyclic.of_good
        (Bad := {σ | σ.Nonempty ∧ ∀ v ∈ σ, cellOf r₀ r₁ ρ v = c})
        (isLowerSet_orderedComplex hT) (fun b hb => hb.1) ?_ ?_ ?_
      · exact fun a ha b hb _ => ⟨ha.1.mono subset_union_left,
          fun v hv => (mem_union.1 hv).elim (ha.2 v) (hb.2 v)⟩
      · have heq : Acyclic.goodFaces (orderedComplex T r₀ r₁ ρ (insert c C))
              {σ | σ.Nonempty ∧ ∀ v ∈ σ, cellOf r₀ r₁ ρ v = c} =
            orderedComplex T r₀ r₁ ρ C := by
          ext τ
          simp only [Acyclic.goodFaces, Set.mem_ofPred_eq, orderedComplex]
          refine ⟨fun h => ⟨h.1.1, h.1.2.1, fun v hv =>
              (mem_insert.1 (h.1.2.2.1 v hv)).resolve_left fun e =>
                h.2 {v} ⟨singleton_nonempty v, by simp [e]⟩ (singleton_subset_iff.2 hv), h.1.2.2.2⟩,
            fun h => ⟨⟨h.1, h.2.1, fun v hv => mem_insert_of_mem (h.2.2.1 v hv), h.2.2.2⟩,
              fun b hb hbτ => ?_⟩⟩
          obtain ⟨v, hv⟩ := hb.1
          exact hc ((hb.2 v hv) ▸ h.2.2.1 v (hbτ hv))
        rw [heq]
        exact ihC hC'
      · intro σ hσb hσ
        obtain ⟨hσne, hσc⟩ := hσb
        obtain ⟨hσT, hd, -, hσo⟩ := hσ
        have hcard : (ρ ∪ σ).card = ρ.card + σ.card := card_union_of_disjoint hd.symm
        have hπ : ρ ∪ σ ∈ T := by rwa [union_comm]
        have hp : 1 ≤ σ.card := hσne.card_pos
        have hlink : Acyclic.goodLink (orderedComplex T r₀ r₁ ρ (insert c C))
              {σ | σ.Nonempty ∧ ∀ v ∈ σ, cellOf r₀ r₁ ρ v = c} σ =
            {τ | (∀ v ∈ τ, cellOf r₀ r₁ ρ v ≠ c) ∧
              τ ∪ σ ∈ orderedComplex T r₀ r₁ ρ (insert c C)} := by
          ext τ
          simp only [Acyclic.goodLink, Acyclic.link, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨⟨hdis, hK⟩, hgd⟩
            refine ⟨fun v hv e => Finset.disjoint_left.1 hdis
              (hgd {v} ⟨singleton_nonempty v, by simp [e]⟩
                (singleton_subset_iff.2 (mem_union_right _ hv)) (mem_singleton_self v)) hv, ?_⟩
            rwa [union_comm]
          · rintro ⟨hne, hK⟩
            rw [union_comm] at hK
            exact ⟨⟨Finset.disjoint_left.2 fun v hv hv' => hne v hv' (hσc v hv), hK⟩,
              fun b hb hbs v hv => (mem_union.1 (hbs hv)).resolve_right
                fun h => hne v h (hb.2 v hv)⟩
        rw [hlink, addingLink_eq h₀ h₁ hd.symm hc hC hσc hσo]
        refine Acyclic.mono (ih _ (by omega) (ρ ∪ σ) hπ _ (hne'.image _)
          (isAdmissible_image_shiftCell h₀ h₁ hπ hd.symm hc hC hσc) rfl) ?_
        rw [hcard]
        exact bound_add hp

/-- **The ordered complex.** If every cell complex is `⌊(g - #ρ - 3) / 2⌋`-acyclic, the complex of
all simplices whose two orders agree is `⌊(g - 3) / 2⌋`-acyclic. -/
theorem acyclic_inOrder (hT : IsLowerSet T) (hempty : ∅ ∈ T)
    (h₀ : IsOrderedBy T r₀) (h₁ : IsOrderedBy T r₁) {g : ℕ}
    (hcell : ∀ ρ ∈ T, ∀ c : Finset V × Finset V, IsInitial r₀ ρ c.1 → IsInitial r₁ ρ c.2 →
      Acyclic (cellComplex T r₀ r₁ ρ c) ((g - ρ.card + 1) / 2)) :
    Acyclic {τ | τ ∈ T ∧ ∀ u ∈ τ, ∀ v ∈ τ, InOrder r₀ r₁ u v} ((g + 1) / 2) := by
  have hC : IsAdmissible r₀ r₁ ∅ ({(∅, ∅)} : Finset (Finset V × Finset V)) := by
    constructor <;> simp [IsInitial]
  have h := acyclic_orderedComplex hT h₀ h₁ hcell ∅ hempty _ (singleton_nonempty _) hC
  have heq : orderedComplex T r₀ r₁ ∅ {(∅, ∅)} =
      {τ | τ ∈ T ∧ ∀ u ∈ τ, ∀ v ∈ τ, InOrder r₀ r₁ u v} := by
    ext τ
    simp [orderedComplex, cellOf, below]
  simpa [heq] using h

end StableMappingClass.Ordered
