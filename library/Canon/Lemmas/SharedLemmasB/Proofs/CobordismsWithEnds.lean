/-
Cobordisms between smoothings with any number of ends, in the two forms.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.Smoothings

/-!
# Bar-Natan's cobordisms: the two definitions agree

`BarNatan.Cobordism` records an abstract cobordism by the partition of its ports, the genus of
every class and the genera of the closed components.  `Canon.BarNatan.Cobordism` records the
multiset of its components, each with its part of the boundary, its Euler characteristic less half
the number of its vertical lines, and its dots.  `Canon/Bridge` compares the two for smoothings
without ends; here the number of ends is arbitrary.

## Main results

* `SharedLemmasB.CobordismsWithEnds.toOther_injective`, `exists_toOther_eq`: the cobordisms of the
  first kind are those of the second kind without dots.
* `SharedLemmasB.CobordismsWithEnds.toOther_id`, `toOther_comp`: products correspond to products and
  stacks to stacks.
-/

namespace SharedLemmasB.CobordismsWithEnds

open BarNatan BarNatan.Cobordism
open Canon.BarNatan (ComponentData Atom amalgamate)

variable {k : ℕ} {O O' O'' : Smoothing k}

/-- A smoothing in the other form. -/
abbrev other (O : Smoothing k) : Canon.BarNatan.Smoothing k where
  Circle := O.Loop
  matching := Smoothings.matching O

/-- This is the equivalence between the two kinds of smoothings. -/
theorem other_eq_equiv (O : Smoothing k) : other O = Smoothings.equiv O :=
  rfl

/-- The ports of a cobordism as the pieces of its boundary: the loops of the bottom, the loops of
the top and the vertical lines over the ends. -/
def portAtom (O O' : Smoothing k) : Port O O' ≃ Atom (other O) (other O') :=
  (Equiv.sumComm (Fin k) (O.Loop ⊕ O'.Loop)).trans (Equiv.sumAssoc O.Loop O'.Loop (Fin k))

/-- The port of an end is the vertical line over the end. -/
@[simp] theorem portAtom_inl (i : Fin k) : portAtom O O' (Sum.inl i) = Sum.inr (Sum.inr i) := rfl

/-- The port of a loop of the bottom is this loop. -/
@[simp] theorem portAtom_bot (l : O.Loop) :
    portAtom O O' (Sum.inr (Sum.inl l)) = Sum.inl l := rfl

/-- The port of a loop of the top is this loop. -/
@[simp] theorem portAtom_top (l : O'.Loop) :
    portAtom O O' (Sum.inr (Sum.inr l)) = Sum.inr (Sum.inl l) := rfl

/-- The ends on one circle of the boundary, in the two forms. -/
theorem filter_sameCircle (O O' : Smoothing k) (i : Fin k) :
    Finset.univ.filter (O.SameCircle O' i) =
      Canon.closureUnder (other O).arc (other O').arc i := by
  ext j
  rw [Canon.mem_closureUnder_iff (other O).arc.injective (other O').arc.injective,
    Finset.mem_filter, and_iff_right (Finset.mem_univ j), Smoothing.sameCircle_iff_circleRel,
    InvolutionPair.circleRel_iff_eqvGen O.pair_pair O'.pair_pair]
  exact ⟨fun h => h.mono fun _ _ h => h.imp Eq.symm Eq.symm,
    fun h => h.mono fun _ _ h => h.imp Eq.symm Eq.symm⟩

/-- The component with the ports `K` and genus `g`, in the other form. -/
def piece (O O' : Smoothing k) (K : Finset (Port O O')) (g : ℕ) :
    ComponentData (Atom (other O) (other O')) :=
  ⟨K.image (portAtom O O'), partWeight O O' g K, 0⟩

/-- A port lies on the boundary of the component with the ports `K` exactly when it belongs to
`K`. -/
theorem mem_piece_boundary {K : Finset (Port O O')} {g : ℕ} {x : Port O O'} :
    portAtom O O' x ∈ (piece O O' K g).boundary ↔ x ∈ K := by
  simp [piece]

/-- A component has the vertical line over an end exactly when this line belongs to its boundary. -/
theorem mem_walls_iff {p : ComponentData (Atom (other O) (other O'))} {i : Fin k} :
    i ∈ p.walls ↔ portAtom O O' (Sum.inl i) ∈ p.boundary := by
  rw [ComponentData.walls, Finset.mem_toRight, Finset.mem_toRight, portAtom_inl]

/-- The vertical lines of the component with the ports `K` are those over the ends in `K`. -/
theorem walls_piece (K : Finset (Port O O')) (g : ℕ) :
    (piece O O' K g).walls = Finset.univ.filter fun i => Sum.inl i ∈ K := by
  ext i
  rw [mem_walls_iff, mem_piece_boundary]
  simp

/-- The boundary circles are counted alike. -/
theorem boundaryCircles_piece (K : Finset (Port O O')) (g : ℕ) :
    (piece O O' K g).boundaryCircles = circleCount O O' K := by
  have h₁ : (piece O O' K g).boundary.toLeft =
      Finset.univ.filter fun l : O.Loop => Sum.inr (Sum.inl l) ∈ K := by
    ext l
    rw [Finset.mem_toLeft, ← portAtom_bot (O' := O'), mem_piece_boundary]
    simp
  have h₂ : (piece O O' K g).boundary.toRight.toLeft =
      Finset.univ.filter fun l : O'.Loop => Sum.inr (Sum.inr l) ∈ K := by
    ext l
    rw [Finset.mem_toLeft, Finset.mem_toRight, ← portAtom_top (O := O), mem_piece_boundary]
    simp
  rw [ComponentData.boundaryCircles, walls_piece, circleCount, card_filter_sum, h₁, h₂, add_comm]
  congr 2
  exact Finset.image_congr fun i _ => (filter_sameCircle O O' i).symm

/-- Twice the degree of a component plus the number of its vertical lines is twice its Euler
characteristic, if its ends come in pairs of the bottom. -/
theorem two_mul_degree_piece {K : Finset (Port O O')} (g : ℕ)
    (hK : ∀ i, Sum.inl i ∈ K → Sum.inl (O.pair i) ∈ K) :
    2 * (piece O O' K g).degree + (piece O O' K g).walls.card =
      2 * (2 - 2 * (g : ℤ) - (piece O O' K g).boundaryCircles) := by
  have h := O.card_filter_eq_two_mul (fun i => Sum.inl i ∈ K) hK
  rw [boundaryCircles_piece, walls_piece, show (piece O O' K g).degree = partWeight O O' g K
    from rfl, partWeight, pointCount, h]
  omega

/-- A component whose ends come in pairs of the bottom and in pairs of the top is a surface. -/
theorem piece_isSurface {K : Finset (Port O O')} (g : ℕ)
    (hK : ∀ i, Sum.inl i ∈ K → Sum.inl (O.pair i) ∈ K)
    (hK' : ∀ i, Sum.inl i ∈ K → Sum.inl (O'.pair i) ∈ K) : (piece O O' K g).IsSurface := by
  refine ⟨fun i hi => ?_, g, two_mul_degree_piece g hK⟩
  rw [walls_piece, Finset.mem_filter] at hi
  rw [walls_piece, Finset.mem_filter, Finset.mem_filter]
  exact ⟨⟨Finset.mem_univ _, hK i hi.2⟩, Finset.mem_univ _, hK' i hi.2⟩

/-- The genus of a component can be read off in the other form. -/
theorem piece_injective {K K' : Finset (Port O O')} {g g' : ℕ}
    (h : piece O O' K g = piece O O' K' g') : K = K' ∧ g = g' := by
  have hK : K = K' :=
    Finset.image_injective (portAtom O O').injective (congrArg ComponentData.boundary h)
  subst hK
  have hd := congrArg ComponentData.degree h
  simp only [piece, partWeight] at hd
  exact ⟨rfl, by omega⟩

section

variable (C : Cobordism O O')

/-- The components with boundary, in the other form. -/
def openPieces : Multiset (ComponentData (Atom (other O) (other O'))) :=
  (Finset.univ.image C.cls).val.map fun K => piece O O' K (K.sup C.genus)

/-- The components without boundary, in the other form. -/
def closedPieces : Multiset (ComponentData (Atom (other O) (other O'))) :=
  C.closed.map (piece O O' ∅)

/-- The components with boundary are the components of the ports. -/
theorem mem_openPieces {p : ComponentData (Atom (other O) (other O'))} :
    p ∈ openPieces C ↔ ∃ x, p = piece O O' (C.cls x) (C.genus x) := by
  simp only [openPieces, Multiset.mem_map, Finset.mem_val, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨K, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, by rw [sup_genus_cls]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, by rw [sup_genus_cls]⟩

/-- Each piece of the boundary belongs to exactly one component. -/
theorem countP_openPieces (a : Atom (other O) (other O')) :
    (openPieces C).countP (fun p => a ∈ p.boundary) = 1 := by
  classical
  obtain ⟨x, rfl⟩ := (portAtom O O').surjective a
  rw [openPieces, Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def,
    Finset.card_eq_one]
  refine ⟨C.cls x, Finset.ext fun K => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton, mem_piece_boundary]
  constructor
  · rintro ⟨⟨y, rfl⟩, h⟩
    exact C.cls_eq_of_rel (C.mem_cls.1 h)
  · rintro rfl
    exact ⟨⟨_, rfl⟩, C.mem_cls.2 (C.rel.refl _)⟩

/-- The components with boundary have a boundary. -/
theorem openPieces_nonempty : ∀ p ∈ openPieces C, p.boundary.Nonempty := by
  intro p hp
  obtain ⟨x, rfl⟩ := (mem_openPieces C).1 hp
  exact ⟨portAtom O O' x, mem_piece_boundary.2 (C.mem_cls.2 (C.rel.refl _))⟩

/-- The closed components have no boundary. -/
theorem closedPieces_empty : ∀ p ∈ closedPieces C, ¬p.boundary.Nonempty := by
  intro p hp
  obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 hp
  exact Finset.not_nonempty_empty

end

/-- A cobordism as a family of components without dots. -/
def toOther (C : Cobordism O O') : Canon.BarNatan.Cobordism (other O) (other O') where
  components := openPieces C + closedPieces C
  countP_eq_one a := by
    rw [Multiset.countP_add, countP_openPieces, Multiset.countP_eq_zero.2]
    exact fun p hp ha => closedPieces_empty C p hp ⟨a, ha⟩
  isSurface p hp := by
    rcases Multiset.mem_add.1 hp with h | h
    · obtain ⟨x, rfl⟩ := (mem_openPieces C).1 h
      exact piece_isSurface _
        (fun i hi => C.mem_cls.2 (C.rel.trans (C.mem_cls.1 hi) (C.rel_pair i)))
        fun i hi => C.mem_cls.2 (C.rel.trans (C.mem_cls.1 hi) (C.rel_pair' i))
    · obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 h
      exact piece_isSurface _ (fun i hi => absurd hi (Finset.notMem_empty _))
        fun i hi => absurd hi (Finset.notMem_empty _)

/-- The components of the cobordism in the other form are those with boundary and the closed
ones. -/
theorem toOther_components (C : Cobordism O O') :
    (toOther C).components = openPieces C + closedPieces C :=
  rfl

/-- The cobordism in the other form has no dots. -/
theorem isUndotted_toOther (C : Cobordism O O') : (toOther C).IsUndotted := by
  intro p hp
  rcases Multiset.mem_add.1 hp with h | h <;> obtain ⟨K, -, rfl⟩ := Multiset.mem_map.1 h <;> rfl

/-- Among the components in the other form those with boundary are the components of the ports. -/
theorem filter_nonempty_toOther (C : Cobordism O O') :
    (toOther C).components.filter (fun p => p.boundary.Nonempty) = openPieces C := by
  rw [toOther_components, Multiset.filter_add,
    Multiset.filter_eq_self.2 (openPieces_nonempty C),
    Multiset.filter_eq_nil.2 (closedPieces_empty C), add_zero]

/-- Among the components in the other form those without boundary are the closed components. -/
theorem filter_empty_toOther (C : Cobordism O O') :
    (toOther C).components.filter (fun p => ¬p.boundary.Nonempty) = closedPieces C := by
  rw [toOther_components, Multiset.filter_add, Multiset.filter_eq_nil.2 fun p hp =>
    not_not.2 (openPieces_nonempty C p hp), Multiset.filter_eq_self.2 (closedPieces_empty C),
    zero_add]

/-- Different cobordisms have different components. -/
theorem toOther_injective : Function.Injective (toOther (O := O) (O' := O')) := by
  intro C D h
  have ho : openPieces C = openPieces D := by
    rw [← filter_nonempty_toOther, ← filter_nonempty_toOther, h]
  have hp : ∀ x, C.cls x = D.cls x ∧ C.genus x = D.genus x := by
    intro x
    obtain ⟨y, hy⟩ := (mem_openPieces D).1 (ho ▸ (mem_openPieces C).2 ⟨x, rfl⟩)
    obtain ⟨hc, hg⟩ := piece_injective hy
    have hx : D.rel.r y x := D.mem_cls.1 (hc ▸ C.mem_cls.2 (C.rel.refl x))
    exact ⟨hc.trans (D.cls_eq_of_rel hx), hg.trans (D.genus_congr y x hx)⟩
  refine Cobordism.ext' (fun x y => ?_) (fun x => (hp x).2) ?_
  · rw [← C.mem_cls, ← D.mem_cls, (hp x).1]
  · have hc : closedPieces C = closedPieces D := by
      rw [← filter_empty_toOther, ← filter_empty_toOther, h]
    exact Multiset.map_injective (fun g g' e => (piece_injective e).2) hc

/-- A surface of the other form without dots is the component with its ports and its genus. -/
theorem exists_piece_eq {p : ComponentData (Atom (other O) (other O'))} (hp : p.IsSurface)
    (hd : p.dots = 0) :
    ∃ g, piece O O' (Finset.univ.filter fun x => portAtom O O' x ∈ p.boundary) g = p := by
  obtain ⟨hw, g, hg⟩ := hp
  set K := Finset.univ.filter fun x => portAtom O O' x ∈ p.boundary with hK
  have hb : K.image (portAtom O O') = p.boundary := by
    ext a
    obtain ⟨x, rfl⟩ := (portAtom O O').surjective a
    simp [hK]
  refine ⟨g, ComponentData.ext hb ?_ hd.symm⟩
  have hq : (piece O O' K g).boundary = p.boundary := hb
  have hwq : (piece O O' K g).walls = p.walls := by rw [ComponentData.walls, hq]; rfl
  have hbq : (piece O O' K g).boundaryCircles = p.boundaryCircles := by
    rw [ComponentData.boundaryCircles, hq, hwq]; rfl
  have hmem : ∀ i, Sum.inl i ∈ K ↔ i ∈ p.walls := by
    intro i
    rw [← hwq, walls_piece]
    simp
  have h := two_mul_degree_piece (K := K) g fun i hi => (hmem _).2 (hw i ((hmem i).1 hi)).1
  rw [hwq, hbq] at h
  omega

/-- Every cobordism of the other form without dots comes from a cobordism. -/
theorem exists_toOther_eq (f : Canon.BarNatan.Cobordism (other O) (other O'))
    (hf : f.IsUndotted) : ∃ C : Cobordism O O', toOther C = f := by
  classical
  have hex : ∀ x : Port O O', ∃ p ∈ f.components, portAtom O O' x ∈ p.boundary := fun x =>
    Multiset.countP_pos.1 (by rw [f.countP_eq_one]; exact Nat.one_pos)
  choose c hc hxc using hex
  have hg : ∀ p ∈ f.components, ∃ g,
      piece O O' (Finset.univ.filter fun x => portAtom O O' x ∈ p.boundary) g = p :=
    fun p hp => exists_piece_eq (f.isSurface p hp) (hf p hp)
  choose! genus hgenus using hg
  have hcc : ∀ x y, portAtom O O' y ∈ (c x).boundary → c x = c y := fun x y h =>
    f.isSeparated.eq_of_mem (hc x) (hc y) h (hxc y)
  let C : Cobordism O O' :=
    { rel := Setoid.ker c
      decRel := Classical.decRel _
      rel_pair := fun i => hcc _ _ (mem_walls_iff.1
        ((f.isSurface _ (hc (Sum.inl i))).1 i (mem_walls_iff.2 (hxc (Sum.inl i)))).1)
      rel_pair' := fun i => hcc _ _ (mem_walls_iff.1
        ((f.isSurface _ (hc (Sum.inl i))).1 i (mem_walls_iff.2 (hxc (Sum.inl i)))).2)
      genus := fun x => genus (c x)
      genus_congr := fun x y h => congrArg genus (show c x = c y from h)
      closed := (f.components.filter fun p => ¬p.boundary.Nonempty).map genus }
  have hcls : ∀ x, C.cls x = Finset.univ.filter fun y => portAtom O O' y ∈ (c x).boundary := by
    intro x
    ext y
    rw [C.mem_cls, Finset.mem_filter, and_iff_right (Finset.mem_univ y)]
    exact ⟨fun h => (show c x = c y from h) ▸ hxc y, hcc x y⟩
  have hpiece : ∀ x, piece O O' (C.cls x) (C.genus x) = c x := fun x => by
    rw [hcls]
    exact hgenus _ (hc x)
  have hopen : openPieces C = f.components.filter fun p => p.boundary.Nonempty := by
    refine Canon.BarNatan.eq_of_forall_mem (countP_openPieces C) (fun a => ?_)
      (openPieces_nonempty C) (fun p h => (Multiset.mem_filter.1 h).2) fun p h => ?_
    · rw [Multiset.countP_filter, ← f.countP_eq_one a]
      exact Multiset.countP_congr rfl fun p _ => by
        simpa using fun ha : a ∈ p.boundary => ⟨a, ha⟩
    · obtain ⟨x, rfl⟩ := (mem_openPieces C).1 h
      rw [hpiece]
      exact Multiset.mem_filter.2 ⟨hc x, _, hxc x⟩
  refine ⟨C, Canon.BarNatan.Cobordism.ext ?_⟩
  rw [toOther_components, hopen, closedPieces]
  conv_rhs => rw [← Multiset.filter_add_not (fun p => p.boundary.Nonempty) f.components]
  congr 1
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id (f.components.filter fun p => ¬p.boundary.Nonempty)]
  refine Multiset.map_congr rfl fun p h => ?_
  obtain ⟨h₁, h₂⟩ := Multiset.mem_filter.1 h
  rw [Function.comp_apply, id_eq]
  conv_rhs => rw [← hgenus p h₁]
  congr 1
  refine (Finset.filter_eq_empty_iff.2 fun x _ hx => h₂ ⟨_, hx⟩).symm

/-- In the product cobordism no curtain meets a cylinder. -/
theorem not_id_rel (i : Fin k) (l : O.Loop ⊕ O.Loop) :
    ¬(Cobordism.id O).rel.r (Sum.inl i) (Sum.inr l) := by
  intro h
  have h' : idLabel O (Sum.inl i) = idLabel O (Sum.inr l) := h
  rcases l with l | l <;> simp [idLabel] at h'

/-- The product cobordism keeps its components. -/
theorem toOther_id (O : Smoothing k) :
    toOther (Cobordism.id O) = Canon.BarNatan.Cobordism.id (other O) := by
  refine Canon.BarNatan.Cobordism.ext ?_
  rw [toOther_components, Canon.BarNatan.Cobordism.id_components, closedPieces,
    show (Cobordism.id O).closed = 0 from rfl, Multiset.map_zero, add_zero]
  refine Canon.BarNatan.eq_of_forall_mem (countP_openPieces _)
    Canon.BarNatan.Cobordism.countP_idComponents (openPieces_nonempty _) ?_ ?_
  · intro p hp
    rcases Multiset.mem_add.1 hp with h | h <;> obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 h
    exacts [⟨_, Finset.mem_insert_self _ _⟩, ⟨_, Finset.mem_insert_self _ _⟩]
  intro p hp
  obtain ⟨x, rfl⟩ := (mem_openPieces _).1 hp
  have hdeg : (piece O O ((Cobordism.id O).cls x) ((Cobordism.id O).genus x)).degree = 0 :=
    weight_id O x
  rcases x with i | l
  · have hmin : min i (O.pair i) < O.pair (min i (O.pair i)) ∧
        ({min i (O.pair i), O.pair (min i (O.pair i))} : Finset (Fin k)) = {i, O.pair i} := by
      rcases lt_or_gt_of_ne (O.pair_ne i) with h | h
      · rw [min_eq_right h.le, O.pair_pair, Finset.pair_comm]
        exact ⟨h, rfl⟩
      · rw [min_eq_left h.le]
        exact ⟨h, rfl⟩
    refine Multiset.mem_add.2 (.inr (Multiset.mem_map.2 ⟨min i (O.pair i),
      (Finset.mem_filter (p := fun i => i < O.pair i)).2 ⟨Finset.mem_univ _, hmin.1⟩, ?_⟩))
    refine ComponentData.ext (Finset.ext fun a => ?_) hdeg.symm rfl
    obtain ⟨y, rfl⟩ := (portAtom O O).surjective a
    rw [mem_piece_boundary, mem_cls]
    rcases y with j | l
    · have hj := Finset.ext_iff.1 hmin.2 j
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [id_rel_inl_iff, ← hj]
      simp [Canon.BarNatan.Cobordism.curtain]
      rfl
    · refine iff_of_false ?_ (not_id_rel i l)
      rcases l with l | l <;> simp [Canon.BarNatan.Cobordism.curtain]
  · refine Multiset.mem_add.2 (.inl (Multiset.mem_map.2 ⟨Sum.elim id id l, Finset.mem_univ _, ?_⟩))
    refine ComponentData.ext (Finset.ext fun a => ?_) hdeg.symm rfl
    obtain ⟨y, rfl⟩ := (portAtom O O).surjective a
    rw [mem_piece_boundary, mem_cls]
    rcases y with j | m | m
    · refine iff_of_false ?_ fun h => not_id_rel j l ((Cobordism.id O).rel.symm h)
      simp [Canon.BarNatan.Cobordism.cylinder]
    all_goals
      rw [id_rel_inr_iff]
      simp [Canon.BarNatan.Cobordism.cylinder, eq_comm]

section Stack

/-- The boundary pieces of a stack of two cobordisms. -/
abbrev StackAtom (O O' O'' : Smoothing k) : Type :=
  O.Loop ⊕ (O'.Loop ⊕ (O''.Loop ⊕ Fin k))

/-- The ports of a stack as the pieces of its boundary. -/
def midAtom (O O' O'' : Smoothing k) : Mid O O' O'' ≃ StackAtom O O' O'' :=
  (Equiv.sumComm (Fin k) (O.Loop ⊕ O'.Loop ⊕ O''.Loop)).trans
    ((Equiv.sumAssoc O.Loop (O'.Loop ⊕ O''.Loop) (Fin k)).trans
      (Equiv.sumCongr (Equiv.refl O.Loop) (Equiv.sumAssoc O'.Loop O''.Loop (Fin k))))

/-- The boundary pieces of a lower cobordism among those of a stack. -/
abbrev lowAtom (O O' O'' : Smoothing k) :
    Atom (other O) (other O') → StackAtom O O' O'' :=
  Canon.BarNatan.Cobordism.lowerIncl (S := other O) (T := other O') (U := other O'')

/-- The boundary pieces of an upper cobordism among those of a stack. -/
abbrev upAtom (O O' O'' : Smoothing k) :
    Atom (other O') (other O'') → StackAtom O O' O'' :=
  Canon.BarNatan.Cobordism.upperIncl (S := other O) (T := other O') (U := other O'')

/-- The outer boundary pieces among those of a stack. -/
abbrev outAtom (O O' O'' : Smoothing k) :
    Atom (other O) (other O'') → StackAtom O O' O'' :=
  Canon.BarNatan.Cobordism.outerIncl (S := other O) (T := other O') (U := other O'')

/-- The ports of the lower cobordism have the same place in the stack in both forms. -/
theorem lowAtom_portAtom (p : Port O O') :
    lowAtom O O' O'' (portAtom O O' p) = midAtom O O' O'' (lowPort O'' p) := by
  rcases p with i | l | l <;> rfl

/-- The ports of the upper cobordism have the same place in the stack in both forms. -/
theorem upAtom_portAtom (p : Port O' O'') :
    upAtom O O' O'' (portAtom O' O'' p) = midAtom O O' O'' (upPort O p) := by
  rcases p with i | l | l <;> rfl

/-- The outer ports have the same place in the stack in both forms. -/
theorem outAtom_portAtom (p : Port O O'') :
    outAtom O O' O'' (portAtom O O'' p) = midAtom O O' O'' (keepPort O' p) := by
  rcases p with i | l | l <;> rfl

variable (C : Cobordism O O') (C' : Cobordism O' O'')

/-- The pieces with boundary of two stacked cobordisms. -/
def stackPieces : Multiset (ComponentData (StackAtom O O' O'')) :=
  (openPieces C).map (ComponentData.map (lowAtom O O' O'')) +
    (openPieces C').map (ComponentData.map (upAtom O O' O''))

/-- The glued component on a class of ports of the stack, with its weight as degree. -/
def gluedPiece (K : Finset (Mid O O' O'')) : ComponentData (StackAtom O O' O'') :=
  ⟨K.image (midAtom O O' O''), C.glueWeight C' K, 0⟩

/-- The pieces of a stack with boundary are those of the ports of the lower cobordism and those of
the ports of the upper one. -/
theorem mem_stackPieces {p : ComponentData (StackAtom O O' O'')} :
    p ∈ stackPieces C C' ↔
      (∃ x, p = (piece O O' (C.cls x) (C.genus x)).map (lowAtom O O' O'')) ∨
        ∃ x, p = (piece O' O'' (C'.cls x) (C'.genus x)).map (upAtom O O' O'') := by
  rw [stackPieces, Multiset.mem_add, Multiset.mem_map, Multiset.mem_map]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x, rfl⟩ := (mem_openPieces C).1 hq
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, (mem_openPieces C).2 ⟨x, rfl⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x, rfl⟩ := (mem_openPieces C').1 hq
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, (mem_openPieces C').2 ⟨x, rfl⟩, rfl⟩

/-- A port of the stack lies on the piece of a port `x` of the lower cobordism exactly when it is a
lower port on the component of `x`. -/
theorem mem_map_lowAtom_iff {x : Port O O'} {z : Mid O O' O''} :
    midAtom O O' O'' z ∈ ((piece O O' (C.cls x) (C.genus x)).map (lowAtom O O' O'')).boundary ↔
      ∃ p, C.rel.r x p ∧ lowPort O'' p = z := by
  simp only [piece, Canon.BarNatan.ComponentData.map_boundary, Finset.image_image,
    Finset.mem_image, Function.comp_apply, mem_cls, lowAtom_portAtom,
    EmbeddingLike.apply_eq_iff_eq]

/-- A port of the stack lies on the piece of a port `x` of the upper cobordism exactly when it is an
upper port on the component of `x`. -/
theorem mem_map_upAtom_iff {x : Port O' O''} {z : Mid O O' O''} :
    midAtom O O' O'' z ∈
        ((piece O' O'' (C'.cls x) (C'.genus x)).map (upAtom O O' O'')).boundary ↔
      ∃ p, C'.rel.r x p ∧ upPort O p = z := by
  simp only [piece, Canon.BarNatan.ComponentData.map_boundary, Finset.image_image,
    Finset.mem_image, Function.comp_apply, mem_cls, upAtom_portAtom,
    EmbeddingLike.apply_eq_iff_eq]

/-- The pieces of a stack have a boundary. -/
theorem stackPieces_nonempty : ∀ p ∈ stackPieces C C', p.boundary.Nonempty := by
  intro p hp
  rcases (mem_stackPieces C C').1 hp with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact ⟨_, (mem_map_lowAtom_iff C (z := lowPort O'' x)).2 ⟨x, C.rel.refl _, rfl⟩⟩
  · exact ⟨_, (mem_map_upAtom_iff C' (z := upPort O x)).2 ⟨x, C'.rel.refl _, rfl⟩⟩

/-- Each port of the stack lies on the boundary of one of its pieces. -/
theorem exists_stackPiece_mem (z : Mid O O' O'') :
    ∃ p ∈ stackPieces C C', midAtom O O' O'' z ∈ p.boundary := by
  rcases z with i | l | l | l
  · exact ⟨_, (mem_stackPieces C C').2 (.inl ⟨Sum.inl i, rfl⟩),
      (mem_map_lowAtom_iff C).2 ⟨_, C.rel.refl _, rfl⟩⟩
  · exact ⟨_, (mem_stackPieces C C').2 (.inl ⟨Sum.inr (Sum.inl l), rfl⟩),
      (mem_map_lowAtom_iff C).2 ⟨_, C.rel.refl _, rfl⟩⟩
  · exact ⟨_, (mem_stackPieces C C').2 (.inl ⟨Sum.inr (Sum.inr l), rfl⟩),
      (mem_map_lowAtom_iff C).2 ⟨_, C.rel.refl _, rfl⟩⟩
  · exact ⟨_, (mem_stackPieces C C').2 (.inr ⟨Sum.inr (Sum.inr l), rfl⟩),
      (mem_map_upAtom_iff C').2 ⟨_, C'.rel.refl _, rfl⟩⟩

/-- The pieces of a stack lie in one class of ports each. -/
theorem glue_of_mem_stackPiece {p : ComponentData (StackAtom O O' O'')}
    (hp : p ∈ stackPieces C C') {z w : Mid O O' O''}
    (hz : midAtom O O' O'' z ∈ p.boundary) (hw : midAtom O O' O'' w ∈ p.boundary) :
    (C.glue C').r z w := by
  rcases (mem_stackPieces C C').1 hp with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := (mem_map_lowAtom_iff C).1 hz
    obtain ⟨b, hb, rfl⟩ := (mem_map_lowAtom_iff C).1 hw
    exact glue_lowPort C C' (C.rel.trans (C.rel.symm ha) hb)
  · obtain ⟨a, ha, rfl⟩ := (mem_map_upAtom_iff C').1 hz
    obtain ⟨b, hb, rfl⟩ := (mem_map_upAtom_iff C').1 hw
    exact glue_upPort C C' (C'.rel.trans (C'.rel.symm ha) hb)

/-- A glued component contains the whole class of each of its ports. -/
theorem mem_of_glue {Q : ComponentData (StackAtom O O' O'')}
    (hQ : Q ∈ amalgamate (stackPieces C C')) {z w : Mid O O' O''} (h : (C.glue C').r z w) :
    midAtom O O' O'' z ∈ Q.boundary ↔ midAtom O O' O'' w ∈ Q.boundary := by
  induction h with
  | rel z w h =>
    rcases h with ⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩
    · obtain rfl := eq_lowPort_of_mem_asLow hp
      obtain rfl := eq_lowPort_of_mem_asLow hq
      have hm := (mem_stackPieces C C').2 (.inl ⟨p, rfl⟩)
      have hp' := (mem_map_lowAtom_iff C (z := lowPort O'' p)).2 ⟨p, C.rel.refl _, rfl⟩
      have hq' := (mem_map_lowAtom_iff C (x := p) (z := lowPort O'' q)).2 ⟨q, hpq, rfl⟩
      exact ⟨fun h => Canon.BarNatan.mem_boundary_of_share hQ hm hp' hq' h,
        fun h => Canon.BarNatan.mem_boundary_of_share hQ hm hq' hp' h⟩
    · obtain rfl := eq_upPort_of_mem_asUp hp
      obtain rfl := eq_upPort_of_mem_asUp hq
      have hm := (mem_stackPieces C C').2 (.inr ⟨p, rfl⟩)
      have hp' := (mem_map_upAtom_iff C' (z := upPort O p)).2 ⟨p, C'.rel.refl _, rfl⟩
      have hq' := (mem_map_upAtom_iff C' (x := p) (z := upPort O q)).2 ⟨q, hpq, rfl⟩
      exact ⟨fun h => Canon.BarNatan.mem_boundary_of_share hQ hm hp' hq' h,
        fun h => Canon.BarNatan.mem_boundary_of_share hQ hm hq' hp' h⟩
  | refl z => exact Iff.rfl
  | symm z w _ ih => exact ih.symm
  | trans z w v _ _ ih ih' => exact ih.trans ih'

/-- The glued components of two stacked cobordisms are the classes of ports of the stack, with
their weights. -/
theorem amalgamate_stackPieces :
    amalgamate (stackPieces C C') =
      (Finset.univ.image (C.glueCls C')).val.map (gluedPiece C C') := by
  classical
  refine Canon.BarNatan.eq_of_forall_mem (fun a => ?_) (fun a => ?_)
    (fun p hp => Canon.BarNatan.nonempty_of_mem_amalgamate (stackPieces_nonempty C C') hp) ?_ ?_
  · obtain ⟨z, rfl⟩ := (midAtom O O' O'').surjective a
    exact Canon.BarNatan.countP_amalgamate (exists_stackPiece_mem C C' z)
  · obtain ⟨z, rfl⟩ := (midAtom O O' O'').surjective a
    rw [Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def, Finset.card_eq_one]
    refine ⟨C.glueCls C' z, Finset.ext fun K => ?_⟩
    simp only [gluedPiece, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
    constructor
    · rintro ⟨⟨w, rfl⟩, h⟩
      exact (C.glueCls_eq_iff C').2 ((C.mem_glueCls C').1 h)
    · rintro rfl
      exact ⟨⟨z, rfl⟩, (C.mem_glueCls C').2 ((C.glue C').refl _)⟩
  · intro p hp
    obtain ⟨K, hK, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hK
    exact ⟨_, Finset.mem_image_of_mem _ ((C.mem_glueCls C').2 ((C.glue C').refl z))⟩
  intro Q hQ
  obtain ⟨a, ha⟩ := Canon.BarNatan.nonempty_of_mem_amalgamate (stackPieces_nonempty C C') hQ
  obtain ⟨z, rfl⟩ := (midAtom O O' O'').surjective a
  set K := C.glueCls C' z with hK
  have hmem : ∀ w, midAtom O O' O'' w ∈ Q.boundary ↔ w ∈ K := by
    intro w
    rw [hK, mem_glueCls]
    refine ⟨fun hw => ?_, fun hw => (mem_of_glue C C' hQ hw).1 ha⟩
    refine (C.glueCls_eq_iff C').1 (Finset.ext fun v => ?_)
    have := Canon.BarNatan.label_eq_of_mem_amalgamate
      (fun b => decide (v ∈ C.glueCls C' ((midAtom O O' O'').symm b))) (fun p hp b hb b' hb' => ?_)
      hQ ha hw
    · simpa using this
    · obtain ⟨u, rfl⟩ := (midAtom O O' O'').surjective b
      obtain ⟨u', rfl⟩ := (midAtom O O' O'').surjective b'
      simp only [Equiv.symm_apply_apply,
        (C.glueCls_eq_iff C').2 (glue_of_mem_stackPiece C C' hp hb hb')]
  have hlow : ∀ x : Port O O', ComponentData.Meets
      ((piece O O' (C.cls x) (C.genus x)).map (lowAtom O O' O'')) Q ↔ lowPort O'' x ∈ K := by
    intro x
    rw [Canon.BarNatan.ComponentData.meets_iff]
    constructor
    · rintro ⟨b, hb, hbQ⟩
      obtain ⟨w, rfl⟩ := (midAtom O O' O'').surjective b
      obtain ⟨p, hp, rfl⟩ := (mem_map_lowAtom_iff C).1 hb
      have h := (hmem _).1 hbQ
      rw [hK] at h ⊢
      exact lowPort_mem_glueCls C C' z h (C.rel.symm hp)
    · intro h
      exact ⟨_, (mem_map_lowAtom_iff C).2 ⟨x, C.rel.refl _, rfl⟩, (hmem _).2 h⟩
  have hup : ∀ x : Port O' O'', ComponentData.Meets
      ((piece O' O'' (C'.cls x) (C'.genus x)).map (upAtom O O' O'')) Q ↔ upPort O x ∈ K := by
    intro x
    rw [Canon.BarNatan.ComponentData.meets_iff]
    constructor
    · rintro ⟨b, hb, hbQ⟩
      obtain ⟨w, rfl⟩ := (midAtom O O' O'').surjective b
      obtain ⟨p, hp, rfl⟩ := (mem_map_upAtom_iff C').1 hb
      have h := (hmem _).1 hbQ
      rw [hK] at h ⊢
      exact upPort_mem_glueCls C C' z h (C'.rel.symm hp)
    · intro h
      exact ⟨_, (mem_map_upAtom_iff C').2 ⟨x, C'.rel.refl _, rfl⟩, (hmem _).2 h⟩
  have hset : ∀ {α : Type} [DecidableEq α] [Fintype α] (cls : α → Finset α) (P : Finset α → Prop)
      [DecidablePred P] (R : α → Prop) [DecidablePred R], (∀ x, P (cls x) ↔ R x) →
      (Finset.univ.image cls).filter P = (Finset.univ.filter R).image cls := by
    intro α _ _ cls P _ R _ h
    ext s
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨x, hx⟩, hs⟩ => ⟨x, (h x).1 (hx ▸ hs), hx⟩,
      fun ⟨x, hR, hx⟩ => ⟨⟨x, hx⟩, hx ▸ (h x).2 hR⟩⟩
  refine Multiset.mem_map.2 ⟨K, Finset.mem_image.2 ⟨z, Finset.mem_univ z, rfl⟩, ?_⟩
  have hQeq := Canon.BarNatan.eq_sum_filter_meets (stackPieces_nonempty C C') hQ
  refine ComponentData.ext (Finset.ext fun b => ?_) ?_ ?_
  · obtain ⟨w, rfl⟩ := (midAtom O O' O'').surjective b
    rw [gluedPiece]
    simp only [Finset.mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right, hmem]
  · conv_rhs => rw [hQeq]
    simp only [gluedPiece, glueWeight, stackPieces, openPieces, Multiset.map_map,
      Multiset.filter_add, Multiset.filter_map, Multiset.sum_add,
      Canon.BarNatan.Cobordism.degree_sum, Canon.BarNatan.ComponentData.add_degree,
      Function.comp_def, ← Finset.filter_val]
    rw [hset C.cls _ (fun p => lowPort O'' p ∈ K) (fun x => by rw [sup_genus_cls]; exact hlow x),
      hset C'.cls _ (fun p => upPort O p ∈ K) (fun x => by rw [sup_genus_cls]; exact hup x)]
    simp only [Canon.BarNatan.ComponentData.map_degree, Finset.sum_map_val, piece]
  · conv_rhs => rw [hQeq]
    rw [Canon.BarNatan.Cobordism.dots_sum, show (gluedPiece C C' K).dots = 0 from rfl]
    refine (Multiset.sum_eq_zero fun d hd => ?_).symm
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hd
    rcases (mem_stackPieces C C').1 (Multiset.mem_of_mem_filter hq) with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rfl

/-- The glued component of a class of ports, seen on the outer boundary pieces. -/
theorem comap_gluedPiece (z : Mid O O' O'') :
    (gluedPiece C C' (C.glueCls C' z)).comap (outAtom O O' O'') =
      piece O O'' (keptPorts O' (C.glueCls C' z)) (C.glueGenus C' (C.glueCls C' z)) := by
  refine ComponentData.ext (Finset.ext fun a => ?_) ?_ rfl
  · obtain ⟨x, rfl⟩ := (portAtom O O'').surjective a
    simp only [Canon.BarNatan.ComponentData.mem_comap_boundary, gluedPiece, piece,
      outAtom_portAtom, Finset.mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right,
      keptPorts, Finset.mem_filter, Finset.mem_univ, true_and]
  · have h := C.two_mul_glueGenus C' z
    have hp : pointCount (keptPorts O' (C.glueCls C' z)) = pointCount (C.glueCls C' z) :=
      congrArg Finset.card (Finset.filter_congr fun i _ => by
        simp only [keptPorts, Finset.mem_filter, Finset.mem_univ, true_and, keepPort_inl])
    simp only [Canon.BarNatan.ComponentData.comap_degree, gluedPiece, piece, partWeight, hp]
    simp only [keptPorts]
    omega

end Stack

/-- **Stacking commutes with passing to the other form**, for smoothings with any number of
ends. -/
theorem toOther_comp (C : Cobordism O O') (C' : Cobordism O' O'') :
    toOther (C.comp C') = (toOther C).comp (toOther C') := by
  classical
  refine Canon.BarNatan.Cobordism.ext ?_
  rw [Canon.BarNatan.Cobordism.comp_components, Canon.BarNatan.Cobordism.compComponents,
    toOther_components, toOther_components, toOther_components, Multiset.map_add,
    Multiset.map_add, add_add_add_comm, ← stackPieces, add_comm (stackPieces C C'),
    amalgamate_add_of_empty, Multiset.map_add, amalgamate_stackPieces, Multiset.map_map]
  swap
  · intro p hp
    rcases Multiset.mem_add.1 hp with h | h <;> obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 h <;>
      obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 hq <;>
      simp [Canon.BarNatan.ComponentData.map, piece]
  set G := Finset.univ.image (C.glueCls C') with hG
  have e : ∀ K ∈ G, ∀ y ∈ keptPorts O' K,
      C.glueGenus C' K = (keptPorts O' K).sup (C.comp C').genus := by
    intro K hK y hy
    rw [hG, Finset.mem_image] at hK
    obtain ⟨z, -, rfl⟩ := hK
    exact (sup_genus_keptPorts C C' (Finset.mem_filter.1 hy).2).symm
  have hsplit : G.val.map
        ((fun p => p.comap (outAtom O O' O'')) ∘ gluedPiece C C') =
      (G.filter fun K => ¬∀ x, keepPort O' x ∉ K).val.map
          (fun K => piece O O'' (keptPorts O' K) ((keptPorts O' K).sup (C.comp C').genus)) +
        (G.filter fun K => ∀ x, keepPort O' x ∉ K).val.map
          (fun K => piece O O'' ∅ (C.glueGenus C' K)) := by
    conv_lhs => rw [← Multiset.filter_add_not (fun K => ¬∀ x, keepPort O' x ∉ K) G.val]
    rw [Multiset.map_add]
    simp only [not_not, ← Finset.filter_val]
    refine congrArg₂ (· + ·) (Multiset.map_congr rfl fun K hK => ?_)
      (Multiset.map_congr rfl fun K hK => ?_)
    · obtain ⟨hKG, hne⟩ := Finset.mem_filter.1 hK
      obtain ⟨y, hy⟩ := not_forall_not.1 hne
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hKG
      rw [Function.comp_apply, comap_gluedPiece,
        e _ hKG y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)]
    · obtain ⟨hKG, he⟩ := Finset.mem_filter.1 hK
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hKG
      rw [Function.comp_apply, comap_gluedPiece,
        show keptPorts O' (C.glueCls C' z) = ∅ from
          Finset.filter_eq_empty_iff.2 fun y _ => he y]
  have hclosed : ∀ {P P' : Smoothing k} (D : Cobordism P P')
      (f : Atom (other P) (other P') → StackAtom O O' O''),
      ((closedPieces D).map (ComponentData.map f)).map
          (fun p => p.comap (outAtom O O' O'')) =
        D.closed.map (piece O O'' ∅) := by
    intro P P' D f
    rw [closedPieces, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun g _ => ?_
    ext1
    · ext a; simp [Canon.BarNatan.ComponentData.map, piece]
    · simp [Canon.BarNatan.ComponentData.map, piece, partWeight, circleCount, pointCount]
    · rfl
  rw [Multiset.map_add, hclosed C _, hclosed C' _, hsplit, openPieces, image_cls_comp,
    Finset.image_val_of_injOn fun K₁ h₁ K₂ h₂ => keptPorts_injOn C C' h₁ h₂, Multiset.map_map,
    closedPieces,
    show (C.comp C').closed = C.closed + C'.closed +
      ((G.filter fun K => ∀ x, keepPort O' x ∉ K).val.map (C.glueGenus C')) from rfl,
    Multiset.map_add, Multiset.map_add, Multiset.map_map]
  simp only [Function.comp_def]
  abel

end SharedLemmasB.CobordismsWithEnds
