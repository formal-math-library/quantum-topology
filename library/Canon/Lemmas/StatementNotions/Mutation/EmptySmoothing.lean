/-
Cutting through the empty smoothing, and the endomorphisms of the empty smoothing.
-/
import Canon.BarNatan.ElementaryCobordism
import Canon.Lemmas.BarNatan.KhovanovFunctor
import Canon.Lemmas.StatementNotions.Mutation.DiskSpan

/-!
# The empty smoothing in Wehrli's category

A cobordism all of whose components with boundary are disks is a composite through the empty
smoothing `∅`, and the endomorphisms of `∅` are spanned by the powers of the sphere with three
dots: a sphere with `d + 2` dots is that sphere beside one with `d` dots, a sphere with two dots
is zero, and so is a closed component with a handle.

## Main results

* `KhovanovB.Wehrli.CobEll.mem_span_through`: every morphism is a combination of composites
  through `∅`.
* `KhovanovB.Wehrli.CobEll.mem_span_threePow`: the endomorphisms of `∅`.
-/

open CategoryTheory BarNatan Finset

noncomputable section

namespace BarNatan.DottedCobordism

variable {O O' : Smoothing 0} (C : DottedCobordism O O')

instance : IsEmpty (Smoothing.circles 0).Loop := inferInstanceAs (IsEmpty (Fin 0))

instance : IsEmpty (Port (Smoothing.circles 0) (Smoothing.circles 0)) :=
  inferInstanceAs (IsEmpty (Fin 0 ⊕ Fin 0 ⊕ Fin 0))

/-- The lower half of a cobordism cut along the empty smoothing: its disks on the loops of the
bottom and its closed components. -/
def lowHalf : DottedCobordism O (Smoothing.circles 0) :=
  (disks O (Smoothing.circles 0) (fun x => match x with
      | Sum.inr (Sum.inl l) => C.dots (Sum.inr (Sum.inl l))
      | _ => 0) (by
    rintro (i | l) (j | m) h
    · exact i.elim0
    · exact h.elim
    · exact h.elim
    · rw [show l = m from h])).withClosed C.closed

/-- The upper half of a cobordism cut along the empty smoothing: its disks on the loops of the
top. -/
def upHalf : DottedCobordism (Smoothing.circles 0) O' :=
  disks (Smoothing.circles 0) O' (fun x => match x with
      | Sum.inr (Sum.inr l) => C.dots (Sum.inr (Sum.inr l))
      | _ => 0) (by
    rintro (i | l) (j | m) h
    · exact i.elim0
    · exact h.elim
    · exact h.elim
    · rw [show l = m from h])

/-- Without boundary points two ports lie on one circle only if they are equal. -/
theorem onCircle_iff_eq (x y : Port O O') : O.OnCircle O' x y ↔ x = y := by
  rcases x with i | l
  · exact i.elim0
  rcases y with j | m
  · exact j.elim0
  · exact ⟨fun h => congrArg Sum.inr (show l = m from h), fun h => Sum.inr_injective h⟩

/-- **A cobordism whose components with boundary are disks is cut by the empty smoothing.** -/
theorem lowHalf_comp_upHalf (h : ∀ y, C.IsDiskAt y) : C.lowHalf.comp C.upHalf = C := by
  let E := Smoothing.circles 0
  let A := C.lowHalf
  let B := C.upHalf
  have hA : ∀ x y, A.rel.r x y ↔ x = y := onCircle_iff_eq
  have hB : ∀ x y, B.rel.r x y ↔ x = y := onCircle_iff_eq
  have hglue : ∀ z w : Cobordism.Mid O E O',
      (A.toCobordism.glue B.toCobordism).r z w ↔ z = w := by
    refine fun z w => ⟨fun hzw => ?_, fun hzw => hzw ▸ (A.toCobordism.glue B.toCobordism).refl z⟩
    have key : A.toCobordism.glue B.toCobordism ≤ (⊥ : Setoid (Cobordism.Mid O E O')) := by
      refine Setoid.eqvGen_le fun a b hab => ?_
      rcases hab with ⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩
      · rw [Cobordism.eq_lowPort_of_mem_asLow hp, Cobordism.eq_lowPort_of_mem_asLow hq,
          (hA p q).1 hpq]
      · rw [Cobordism.eq_upPort_of_mem_asUp hp, Cobordism.eq_upPort_of_mem_asUp hq,
          (hB p q).1 hpq]
    exact key hzw
  have hcls : ∀ z, A.toCobordism.glueCls B.toCobordism z = {z} := fun z => by
    ext w
    rw [Cobordism.mem_glueCls, hglue, mem_singleton, eq_comm]
  have hclA : ∀ p, A.toCobordism.cls p = {p} := fun p => by
    ext q
    rw [Cobordism.mem_cls, mem_singleton, eq_comm]
    exact hA p q
  have hclB : ∀ p, B.toCobordism.cls p = {p} := fun p => by
    ext q
    rw [Cobordism.mem_cls, mem_singleton, eq_comm]
    exact hB p q
  refine ext' (fun x y => ?_) (fun x => ?_) (fun x => ?_) ?_
  · change (A.toCobordism.glue B.toCobordism).r (Cobordism.keepPort E x) (Cobordism.keepPort E y) ↔
      C.rel.r x y
    rw [hglue]
    refine ⟨fun hxy => ?_, fun hxy => congrArg _ ((onCircle_iff_eq x y).1 ((h x).2 y hxy))⟩
    rcases x with i | l | l <;> rcases y with j | m | m <;>
      first
        | exact i.elim0
        | exact j.elim0
        | (simp only [Cobordism.keepPort, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at hxy
           subst hxy
           exact C.rel.refl _)
        | simp [Cobordism.keepPort] at hxy
  · change A.toCobordism.glueGenus B.toCobordism
        (A.toCobordism.glueCls B.toCobordism (Cobordism.keepPort E x)) = C.genus x
    rw [hcls, (h x).1]
    refine Cobordism.glueGenus_eq_zero_of_le _ _ _ ?_
    rw [Cobordism.circleCount_eq]
    have hkeep : (univ.filter fun y => y ∈ univ.filter fun y : Port O O' =>
        Cobordism.keepPort E y ∈ ({Cobordism.keepPort E x} : Finset _)) = {x} := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun hy => ?_, fun hy => hy ▸ rfl⟩
      rcases x with i | l | l <;> rcases y with j | m | m <;>
        first
          | exact i.elim0
          | exact j.elim0
          | (simp [Cobordism.keepPort] at hy ⊢; try exact hy)
    rw [hkeep, card_singleton]
    unfold Cobordism.glueWeight
    rcases x with i | l | l
    · exact i.elim0
    · have h1 : (univ.filter fun p : Port O E => Cobordism.lowPort O' p ∈
          ({Cobordism.keepPort E (Sum.inr (Sum.inl l))} : Finset _)) = {Sum.inr (Sum.inl l)} := by
        ext p
        rcases p with j | m | m
        · exact j.elim0
        · simp [Cobordism.keepPort, Cobordism.lowPort]
        · exact isEmptyElim m
      have h2 : (univ.filter fun p : Port E O' => Cobordism.upPort O p ∈
          ({Cobordism.keepPort E (Sum.inr (Sum.inl l))} : Finset _)) = ∅ := by
        ext p
        rcases p with j | m | m
        · exact j.elim0
        · exact isEmptyElim m
        · simp [Cobordism.keepPort, Cobordism.upPort]
      rw [h1, h2, image_singleton, sum_singleton, image_empty, sum_empty, hclA]
      unfold partWeight
      rw [sup_singleton, Cobordism.circleCount_eq, filter_mem_eq_inter, univ_inter, card_singleton]
      simp [A, lowHalf, withClosed, disks, DottedCobordism.toCobordism, pointCount]
    · have h1 : (univ.filter fun p : Port E O' => Cobordism.upPort O p ∈
          ({Cobordism.keepPort E (Sum.inr (Sum.inr l))} : Finset _)) = {Sum.inr (Sum.inr l)} := by
        ext p
        rcases p with j | m | m
        · exact j.elim0
        · exact isEmptyElim m
        · simp [Cobordism.keepPort, Cobordism.upPort]
      have h2 : (univ.filter fun p : Port O E => Cobordism.lowPort O' p ∈
          ({Cobordism.keepPort E (Sum.inr (Sum.inr l))} : Finset _)) = ∅ := by
        ext p
        rcases p with j | m | m
        · exact j.elim0
        · simp [Cobordism.keepPort, Cobordism.lowPort]
        · exact isEmptyElim m
      rw [h1, h2, image_singleton, sum_singleton, image_empty, sum_empty, hclB]
      unfold partWeight
      rw [sup_singleton, Cobordism.circleCount_eq, filter_mem_eq_inter, univ_inter, card_singleton]
      simp [B, upHalf, disks, DottedCobordism.toCobordism, pointCount]
  · change A.glueDots B (A.toCobordism.glueCls B.toCobordism (Cobordism.keepPort E x)) = C.dots x
    rw [hcls]
    unfold glueDots
    rcases x with i | l | l
    · exact i.elim0
    · rw [show (univ.filter fun p : Port O E => Cobordism.lowPort O' p ∈
          ({Cobordism.keepPort E (Sum.inr (Sum.inl l))} : Finset _)) = {Sum.inr (Sum.inl l)}
          from ?_,
        show (univ.filter fun p : Port E O' => Cobordism.upPort O p ∈
          ({Cobordism.keepPort E (Sum.inr (Sum.inl l))} : Finset _)) = ∅ from ?_,
        image_singleton, sum_singleton, image_empty, sum_empty, hclA, sup_singleton, add_zero]
      · rfl
      all_goals
        ext p
        rcases p with j | m | m
        all_goals first
          | exact j.elim0
          | exact isEmptyElim m
          | simp [Cobordism.keepPort, Cobordism.lowPort, Cobordism.upPort]
    · rw [show (univ.filter fun p : Port O E => Cobordism.lowPort O' p ∈
          ({Cobordism.keepPort E (Sum.inr (Sum.inr l))} : Finset _)) = ∅ from ?_,
        show (univ.filter fun p : Port E O' => Cobordism.upPort O p ∈
          ({Cobordism.keepPort E (Sum.inr (Sum.inr l))} : Finset _)) = {Sum.inr (Sum.inr l)}
          from ?_,
        image_singleton, sum_singleton, image_empty, sum_empty, hclB, sup_singleton, zero_add]
      · rfl
      all_goals
        ext p
        rcases p with j | m | m
        all_goals first
          | exact j.elim0
          | exact isEmptyElim m
          | simp [Cobordism.keepPort, Cobordism.lowPort, Cobordism.upPort]
  · change C.closed + 0 + Multiset.map _ (Finset.val _) = C.closed
    rw [filter_eq_empty_iff.2 fun K hK hK' => ?_]
    · simp
    obtain ⟨z, -, rfl⟩ := mem_image.1 hK
    rcases z with i | l | l | l
    · exact i.elim0
    · exact hK' (Sum.inr (Sum.inl l)) (by rw [hcls]; exact mem_singleton_self _)
    · exact isEmptyElim l
    · exact hK' (Sum.inr (Sum.inr l)) (by rw [hcls]; exact mem_singleton_self _)

/-- Endomorphisms of the empty smoothing are their closed components. -/
theorem eq_withClosed (C : DottedCobordism (Smoothing.circles 0) (Smoothing.circles 0)) :
    C = (DottedCobordism.id (Smoothing.circles 0)).withClosed C.closed :=
  ext' (fun x => isEmptyElim x) (fun x => isEmptyElim x) (fun x => isEmptyElim x) rfl

/-- Closed components lie beside each other in a composite of endomorphisms of the empty
smoothing. -/
theorem withClosed_comp_withClosed (s t : Multiset (ℕ × ℕ)) :
    ((DottedCobordism.id (Smoothing.circles 0)).withClosed s).comp
        ((DottedCobordism.id (Smoothing.circles 0)).withClosed t) =
      (DottedCobordism.id (Smoothing.circles 0)).withClosed (s + t) := by
  refine ext' (fun x => isEmptyElim x) (fun x => isEmptyElim x) (fun x => isEmptyElim x) ?_
  change s + t + Multiset.map _ (Finset.val _) = s + t
  rw [filter_eq_empty_iff.2 fun K hK => ?_]
  · simp
  obtain ⟨z, -, rfl⟩ := mem_image.1 hK
  rcases z with i | l | l | l
  · exact i.elim0
  all_goals exact isEmptyElim l

/-- Two disks with `a` and `b` dots bounded by two new loops beside the empty smoothing. -/
def twoDisks (a b : ℕ) :
    DottedCobordism ((Smoothing.circles 0).addLoops 2) (Smoothing.circles 0) :=
  disks _ _ (Cobordism.portExt (fun _ => 0) ![a, b]) (by
    rintro (i | l) (j | m) h
    · exact i.elim0
    · exact h.elim
    · exact h.elim
    · rw [show l = m from h])

/-- A tube between the two disks makes a sphere with the dots of both. -/
theorem neckOff_twoDisks (a b : ℕ) :
    (twoDisks a b).neckOff =
      (DottedCobordism.id (Smoothing.circles 0)).withClosed {(0, a + b)} := by
  refine ext' (fun x => isEmptyElim x) (fun x => isEmptyElim x) (fun x => isEmptyElim x) ?_
  have hne : ¬ (twoDisks a b).rel.r
      (Cobordism.newPort (Smoothing.circles 0) (Smoothing.circles 0) 0)
      (Cobordism.newPort _ _ 1) := fun h => by
    have h' : (Sum.inr 0 : Fin 0 ⊕ Fin 2) = Sum.inr 1 :=
      Sum.inl_injective (Sum.inr_injective ((onCircle_iff_eq _ _).1 h))
    exact absurd (Sum.inr_injective h') (by decide)
  change (0 : Multiset (ℕ × ℕ)) + (if ∀ y, ¬ (twoDisks a b).toCobordism.OnNeck
    (Cobordism.oldPort 2 y) then {((twoDisks a b).toCobordism.neckGenus, (twoDisks a b).neckDots)}
      else 0) = {(0, a + b)}
  rw [if_pos fun y => isEmptyElim y, zero_add,
    show (twoDisks a b).toCobordism.neckGenus = 0 + 0 from congrArg (0 + ·) (if_neg hne),
    show (twoDisks a b).neckDots = a + b from congrArg (a + ·) (if_neg hne)]

/-- The two disks capped off are two spheres. -/
theorem capOff_twoDisks (a b : ℕ) (e : Fin 2 → ℕ) :
    (twoDisks a b).capOff e =
      (DottedCobordism.id (Smoothing.circles 0)).withClosed {(0, a + e 0), (0, b + e 1)} := by
  refine ext' (fun x => isEmptyElim x) (fun x => isEmptyElim x) (fun x => isEmptyElim x) ?_
  let D := twoDisks a b
  have hcl : ∀ j : Fin 2, D.toCobordism.cls (Cobordism.newPort _ _ j) =
      {Cobordism.newPort (Smoothing.circles 0) (Smoothing.circles 0) j} := fun j => by
    ext q
    rw [Cobordism.mem_cls, mem_singleton, eq_comm]
    exact onCircle_iff_eq _ q
  have hinj : ∀ j j' : Fin 2, Cobordism.newPort (Smoothing.circles 0) (Smoothing.circles 0) j =
      Cobordism.newPort (Smoothing.circles 0) (Smoothing.circles 0) j' → j = j' := fun j j' h =>
    Sum.inr_injective (Sum.inl_injective (Sum.inr_injective h))
  have himg : ((univ.image D.toCobordism.cls).filter fun K => ∀ x, Cobordism.oldPort 2 x ∉ K) =
      univ.map ⟨fun j : Fin 2 =>
        ({Cobordism.newPort (Smoothing.circles 0) (Smoothing.circles 0) j} : Finset _),
        fun j j' h => hinj j j' (singleton_injective h)⟩ := by
    ext K
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_map]
    refine ⟨fun ⟨⟨p, hp⟩, _⟩ => ?_, fun ⟨j, hj⟩ => ⟨⟨_, (hcl j).trans hj⟩, fun x => isEmptyElim x⟩⟩
    rcases Cobordism.exists_oldPort_or_newPort p with ⟨y, rfl⟩ | ⟨j, rfl⟩
    · exact isEmptyElim y
    · exact ⟨j, (hcl j).symm.trans hp⟩
  have hfil : ∀ j : Fin 2, (univ.filter fun i : Fin 2 => Cobordism.newPort
      (Smoothing.circles 0) (Smoothing.circles 0) i ∈
        ({Cobordism.newPort _ _ j} : Finset _)) = {j} := fun j => by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨hinj i j, fun h => h ▸ rfl⟩
  change (0 : Multiset (ℕ × ℕ)) + Multiset.map _ (Finset.val _) = _
  rw [himg, zero_add, Finset.map_val, Multiset.map_map]
  rw [show (univ : Finset (Fin 2)).val = {0, 1} from rfl]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Function.comp_apply]
  dsimp only [DFunLike.coe]
  simp only [hfil, sum_singleton, sup_singleton]
  rfl

end BarNatan.DottedCobordism

namespace KhovanovB.Wehrli.CobEll

open DottedCobordism

variable {O O' : Smoothing 0}

/-- Every morphism is a combination of composites through the empty smoothing. -/
theorem mem_span_through (f : CobEll.of O ⟶ CobEll.of O') :
    f ∈ Submodule.span (ZMod 2) {f | ∃ (a : CobEll.of O ⟶ CobEll.of (Smoothing.circles 0))
      (b : CobEll.of (Smoothing.circles 0) ⟶ CobEll.of O'), f = a ≫ b} := by
  refine Submodule.span_mono ?_ (mem_span_disks f)
  rintro _ ⟨C, hC, rfl⟩
  exact ⟨CobEll.homMk C.lowHalf, CobEll.homMk C.upHalf,
    by rw [homMk_comp, lowHalf_comp_upHalf C hC]⟩

/-- The class of some closed components beside nothing. -/
def scalar (s : Multiset (ℕ × ℕ)) :
    CobEll.of (Smoothing.circles 0) ⟶ CobEll.of (Smoothing.circles 0) :=
  CobEll.homMk ((DottedCobordism.id (Smoothing.circles 0)).withClosed s)

/-- Nothing is the identity. -/
theorem scalar_zero : scalar 0 = 𝟙 _ :=
  CobEll.homMk_id _

/-- Closed components compose by lying beside each other. -/
theorem scalar_add (s t : Multiset (ℕ × ℕ)) : scalar (s + t) = scalar s ≫ scalar t := by
  rw [scalar, scalar, scalar, homMk_comp, withClosed_comp_withClosed]

/-- The sphere with three dots, `n` times. -/
def threePow (n : ℕ) : CobEll.of (Smoothing.circles 0) ⟶ CobEll.of (Smoothing.circles 0) :=
  scalar (Multiset.replicate n (0, 3))

/-- The powers multiply. -/
theorem threePow_comp (m n : ℕ) : threePow m ≫ threePow n = threePow (m + n) := by
  rw [threePow, threePow, threePow, ← scalar_add, Multiset.replicate_add]

/-- Neck cutting of a sphere into two. -/
theorem scalar_sphere_add (a b : ℕ) :
    scalar {(0, a + b)} = scalar {(0, a + 1)} ≫ scalar {(0, b)} +
      scalar {(0, a)} ≫ scalar {(0, b + 1)} := by
  have h := homMk_neckOff (twoDisks a b)
  rw [neckOff_twoDisks, capOff_twoDisks, capOff_twoDisks] at h
  rw [scalar, h, ← scalar_add, ← scalar_add]
  simp [scalar, Multiset.singleton_add]

/-- A sphere with one dot is nothing. -/
theorem scalar_one_dot : scalar {(0, 1)} = 𝟙 _ :=
  (homMk_addClosed_zero_one _).trans (CobEll.homMk_id _)

/-- A sphere with two dots is zero. -/
theorem scalar_two_dots : scalar {(0, 2)} = 0 := by
  rw [show scalar {(0, 2)} = _ from scalar_sphere_add 1 1, scalar_one_dot, Category.comp_id,
    Category.id_comp, add_self]

/-- Two more dots on a sphere are one more sphere with three dots. -/
theorem scalar_sphere_add_two (d : ℕ) : scalar {(0, d + 2)} = scalar {(0, d)} ≫ threePow 1 := by
  rw [scalar_sphere_add d 2, scalar_two_dots, Limits.comp_zero, zero_add]
  rfl

/-- A closed component is a multiple of a power of the sphere with three dots. -/
theorem scalar_singleton_mem (c : ℕ × ℕ) :
    scalar {c} ∈ Submodule.span (ZMod 2) (Set.range threePow) := by
  obtain ⟨g, d⟩ := c
  rcases g with - | g
  · induction d using Nat.twoStepInduction with
    | zero =>
      rw [show scalar {(0, 0)} = 0 from
        homMk_eq_zero_of_sphere _ (Multiset.mem_singleton_self _)]
      exact zero_mem _
    | one =>
      rw [scalar_one_dot, ← scalar_zero]
      exact Submodule.subset_span ⟨0, rfl⟩
    | more d ih _ =>
      rw [show d + 1 + 1 = d + 2 from rfl, scalar_sphere_add_two]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ih
      · rintro _ ⟨n, rfl⟩
        exact Submodule.subset_span ⟨n + 1, (threePow_comp n 1).symm⟩
      · rw [Limits.zero_comp]
        exact zero_mem _
      · intro x y _ _ hx hy
        rw [Preadditive.add_comp]
        exact add_mem hx hy
      · intro r x _ hx
        rw [Linear.smul_comp]
        exact Submodule.smul_mem _ r hx
  · rw [show scalar {(g + 1, d)} = 0 from homMk_addClosed_succ _ g d]
    exact zero_mem _

/-- **The endomorphisms of the empty smoothing** are combinations of the powers of the sphere
with three dots. -/
theorem mem_span_threePow
    (f : CobEll.of (Smoothing.circles 0) ⟶ CobEll.of (Smoothing.circles 0)) :
    f ∈ Submodule.span (ZMod 2) (Set.range threePow) := by
  refine hom_induction (zero_mem _) (fun C => ?_) (fun _ _ hx hy => add_mem hx hy)
    (fun r _ hx => Submodule.smul_mem _ r hx) f
  rw [eq_withClosed C]
  change scalar C.closed ∈ _
  induction C.closed using Multiset.induction with
  | empty => exact Submodule.subset_span ⟨0, rfl⟩
  | cons c s ih =>
    rw [← Multiset.singleton_add, scalar_add]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (scalar_singleton_mem c)
    · rintro _ ⟨m, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ih
      · rintro _ ⟨n, rfl⟩
        exact Submodule.subset_span ⟨m + n, (threePow_comp m n).symm⟩
      · rw [Limits.comp_zero]
        exact zero_mem _
      · intro x y _ _ hx hy
        rw [Preadditive.comp_add]
        exact add_mem hx hy
      · intro r x _ hx
        rw [Linear.comp_smul]
        exact Submodule.smul_mem _ r hx
    · rw [Limits.zero_comp]
      exact zero_mem _
    · intro x y _ _ hx hy
      rw [Preadditive.add_comp]
      exact add_mem hx hy
    · intro r x _ hx
      rw [Linear.smul_comp]
      exact Submodule.smul_mem _ r hx

end KhovanovB.Wehrli.CobEll
