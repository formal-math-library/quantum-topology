/-
Cobordisms turned upside down.
-/
import Canon.Lemmas.BarNatan.DottedComp
import Canon.Lemmas.BarNatan.LoopIso

/-!
# Cobordisms turned upside down

A cobordism from `O` to `O'`, read from its top to its bottom, is a cobordism from `O'` to `O`.
This is an involution that reverses the order of composition, and it keeps the dots of dotted
cobordisms.

## Main definitions

* `FurtherTheory.CobordismDual.reflect`: a cobordism turned upside down.
* `FurtherTheory.CobordismDual.reflectDot`: a dotted cobordism turned upside down.

## Main results

* `FurtherTheory.CobordismDual.reflect_comp`, `FurtherTheory.CobordismDual.reflectDot_comp`: a
  composite turned upside down is the composite, in the other order, of its pieces turned upside
  down.
-/

namespace FurtherTheory

namespace CobordismDual

open BarNatan BarNatan.Cobordism

variable {k : ℕ} {O O' O'' : Smoothing k}

/-- The ports of a cobordism turned upside down: the loops of the bottom and those of the top are
exchanged. -/
def swapPort (O O' : Smoothing k) : Port O O' ≃ Port O' O :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)

/-- The ports of a stack of two cobordisms turned upside down. -/
def swapMid (O O' O'' : Smoothing k) : Mid O O' O'' ≃ Mid O'' O' O :=
  Equiv.sumCongr (Equiv.refl _)
    { toFun := fun
        | Sum.inl l => Sum.inr (Sum.inr l)
        | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl l)
        | Sum.inr (Sum.inr l) => Sum.inl l
      invFun := fun
        | Sum.inl l => Sum.inr (Sum.inr l)
        | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl l)
        | Sum.inr (Sum.inr l) => Sum.inl l
      left_inv := by rintro (l | l | l) <;> rfl
      right_inv := by rintro (l | l | l) <;> rfl }

/-- The inverse of turning ports upside down. -/
theorem swapPort_symm : (swapPort O O').symm = swapPort O' O := rfl

/-- Turning ports upside down twice changes nothing. -/
theorem swapPort_swapPort (x : Port O O') : swapPort O' O (swapPort O O' x) = x := by
  rcases x with i | l | l <;> rfl

/-- The inverse of turning the ports of a stack upside down. -/
theorem swapMid_symm : (swapMid O O' O'').symm = swapMid O'' O' O := by
  ext z
  rcases z with i | l | l | l <;> rfl

/-- The outer ports of a stack upside down. -/
theorem keepPort_swapPort (x : Port O O'') :
    keepPort O' (swapPort O O'' x) = swapMid O O' O'' (keepPort O' x) := by
  rcases x with i | l | l <;> rfl

/-- The ports of the upper cobordism of a stack are those of the lower one upside down. -/
theorem lowPort_swapPort (p : Port O' O'') :
    lowPort O (swapPort O' O'' p) = swapMid O O' O'' (upPort O p) := by
  rcases p with i | l | l <;> rfl

/-- The ports of the lower cobordism of a stack are those of the upper one upside down. -/
theorem upPort_swapPort (p : Port O O') :
    upPort O'' (swapPort O O' p) = swapMid O O' O'' (lowPort O'' p) := by
  rcases p with i | l | l <;> rfl

/-- Reading a port of a stack in the lower cobordism, upside down. -/
theorem asLow_swapMid (z : Mid O O' O'') :
    asLow (swapMid O O' O'' z) = (asUp z).map (swapPort O' O'') := by
  rcases z with i | l | l | l <;> rfl

/-- Reading a port of a stack in the upper cobordism, upside down. -/
theorem asUp_swapMid (z : Mid O O' O'') :
    asUp (swapMid O O' O'' z) = (asLow z).map (swapPort O O') := by
  rcases z with i | l | l | l <;> rfl

/-! ### Counting circles -/

/-- Following the arcs of the second smoothing first leads along the same circles. -/
theorem sameCircle_of_swap {i j : Fin k} (h : O'.SameCircle O i j) : O.SameCircle O' i j := by
  have he := Smoothing.sameCircle_equivalence O O'
  have key : ∀ n : ℕ, O.SameCircle O' i ((O'.turn O)^[n] i) := by
    intro n
    induction n with
    | zero => exact he.refl i
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact he.trans ih (he.trans (Smoothing.sameCircle_pair' O O' _)
        (Smoothing.sameCircle_pair O O' _))
  obtain ⟨n, h | h⟩ := h
  · exact h ▸ key n
  · exact h ▸ he.trans (key n) (Smoothing.sameCircle_pair' O O' _)

/-- The circles of a closed-up pair of smoothings do not depend on their order. -/
theorem sameCircle_swap (i j : Fin k) : O'.SameCircle O i j ↔ O.SameCircle O' i j :=
  ⟨sameCircle_of_swap, sameCircle_of_swap⟩

/-- Exchanging bottom and top does not change the number of circles in a set of ports. -/
theorem circleCount_swapPort (K : Finset (Port O O')) :
    circleCount O' O (K.map (swapPort O O').toEmbedding) = circleCount O O' K := by
  unfold circleCount
  have h1 : (Finset.univ.filter fun i : Fin k =>
      Sum.inl i ∈ K.map (swapPort O O').toEmbedding) =
      Finset.univ.filter fun i : Fin k => Sum.inl i ∈ K := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    exact Iff.rfl
  have h2 : ∀ i : Fin k, Finset.univ.filter (O'.SameCircle O i) =
      Finset.univ.filter (O.SameCircle O' i) := fun i =>
    Finset.filter_congr fun j _ => sameCircle_swap i j
  have h3 : (Finset.univ.filter fun l : O'.Loop ⊕ O.Loop =>
      Sum.inr l ∈ K.map (swapPort O O').toEmbedding).card =
      (Finset.univ.filter fun l : O.Loop ⊕ O'.Loop => Sum.inr l ∈ K).card := by
    refine (Finset.card_equiv (Equiv.sumComm _ _) fun l => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    rcases l with l | l <;> exact Iff.rfl
  rw [h1, h3]
  simp only [h2]

/-- Exchanging bottom and top does not change the weight of a component. -/
theorem partWeight_swapPort (g : ℕ) (K : Finset (Port O O')) :
    partWeight O' O g (K.map (swapPort O O').toEmbedding) = partWeight O O' g K := by
  unfold partWeight
  rw [circleCount_swapPort, show (swapPort O O').toEmbedding =
    (Equiv.sumCongr (Equiv.refl (Fin k)) (Equiv.sumComm _ _)).toEmbedding from rfl, pointCount_map]

/-! ### Cobordisms -/

/-- **A cobordism turned upside down**: the same surface, read from its top to its bottom. -/
def reflect (C : Cobordism O O') : Cobordism O' O where
  rel := C.rel.comap (swapPort O' O)
  decRel := fun x y => inferInstanceAs (Decidable (C.rel.r (swapPort O' O x) (swapPort O' O y)))
  rel_pair := C.rel_pair'
  rel_pair' := C.rel_pair
  genus := fun x => C.genus (swapPort O' O x)
  genus_congr := fun _ _ h => C.genus_congr _ _ h
  closed := C.closed

/-- Two ports are on one component upside down exactly when they are so before. -/
theorem reflect_rel (C : Cobordism O O') (x y : Port O' O) :
    (reflect C).rel.r x y ↔ C.rel.r (swapPort O' O x) (swapPort O' O y) := Iff.rfl

/-- Turning a cobordism upside down twice changes nothing. -/
theorem reflect_reflect (C : Cobordism O O') : reflect (reflect C) = C := by
  refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) rfl
  · rw [reflect_rel, reflect_rel, swapPort_swapPort, swapPort_swapPort]
  · exact congrArg C.genus (swapPort_swapPort x)

/-- The product cobordism is the same upside down. -/
theorem reflect_id (O : Smoothing k) : reflect (Cobordism.id O) = Cobordism.id O := by
  refine Cobordism.ext' (fun x y => ?_) (fun x => rfl) rfl
  have key : ∀ x : Port O O, idLabel O (swapPort O O x) = idLabel O x := by
    rintro (i | l | l) <;> rfl
  change idLabel O _ = idLabel O _ ↔ idLabel O x = idLabel O y
  rw [key, key]

/-- The component of a port upside down. -/
theorem reflect_cls (C : Cobordism O O') (x : Port O O') :
    (reflect C).cls (swapPort O O' x) = (C.cls x).map (swapPort O O').toEmbedding := by
  ext y
  rw [mem_cls, Finset.mem_map_equiv, mem_cls, reflect_rel, swapPort_swapPort]
  exact Iff.rfl

/-- The components of a cobordism turned upside down through a set of ports. -/
theorem image_cls_reflect (C : Cobordism O O') (S : Finset (Port O O')) :
    (S.map (swapPort O O').toEmbedding).image (reflect C).cls =
      (S.image C.cls).map ⟨Finset.map (swapPort O O').toEmbedding, Finset.map_injective _⟩ := by
  ext r
  simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨x, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨C.cls p, ⟨p, hp, rfl⟩, (reflect_cls C p).symm⟩
  · rintro ⟨r₀, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨swapPort O O' p, ⟨p, hp, rfl⟩, reflect_cls C p⟩

/-- The genus of a component does not change. -/
theorem sup_genus_reflect (C : Cobordism O O') (r : Finset (Port O O')) :
    (r.map (swapPort O O').toEmbedding).sup (reflect C).genus = r.sup C.genus := by
  rw [Finset.sup_map]
  exact Finset.sup_congr rfl fun p _ => congrArg C.genus (swapPort_swapPort p)

section Comp

variable (C : Cobordism O O') (C' : Cobordism O' O'')

/-- Ports of a stack are joined upside down exactly when they are joined before. -/
theorem glueAdj_reflect (x y : Mid O O' O'') :
    (reflect C').glueAdj (reflect C) (swapMid O O' O'' x) (swapMid O O' O'' y) ↔
      C.glueAdj C' x y := by
  unfold glueAdj
  rw [asLow_swapMid, asLow_swapMid, asUp_swapMid, asUp_swapMid]
  constructor
  · rintro (⟨p, hp, q, hq, h⟩ | ⟨p, hp, q, hq, h⟩)
    · obtain ⟨p₀, hp₀, rfl⟩ := Option.mem_map.1 hp
      obtain ⟨q₀, hq₀, rfl⟩ := Option.mem_map.1 hq
      rw [reflect_rel, swapPort_swapPort, swapPort_swapPort] at h
      exact Or.inr ⟨p₀, hp₀, q₀, hq₀, h⟩
    · obtain ⟨p₀, hp₀, rfl⟩ := Option.mem_map.1 hp
      obtain ⟨q₀, hq₀, rfl⟩ := Option.mem_map.1 hq
      rw [reflect_rel, swapPort_swapPort, swapPort_swapPort] at h
      exact Or.inl ⟨p₀, hp₀, q₀, hq₀, h⟩
  · rintro (⟨p, hp, q, hq, h⟩ | ⟨p, hp, q, hq, h⟩)
    · refine Or.inr ⟨_, Option.mem_map_of_mem _ hp, _, Option.mem_map_of_mem _ hq, ?_⟩
      rw [reflect_rel, swapPort_swapPort, swapPort_swapPort]
      exact h
    · refine Or.inl ⟨_, Option.mem_map_of_mem _ hp, _, Option.mem_map_of_mem _ hq, ?_⟩
      rw [reflect_rel, swapPort_swapPort, swapPort_swapPort]
      exact h

/-- Ports of a stack are on one component upside down exactly when they are so before. -/
theorem glue_reflect (x y : Mid O O' O'') :
    ((reflect C').glue (reflect C)).r (swapMid O O' O'' x) (swapMid O O' O'' y) ↔
      (C.glue C').r x y :=
  eqvGen_equiv_iff (swapMid O O' O'') (glueAdj_reflect C C') x y

/-- The component of a port of a stack upside down. -/
theorem glueCls_reflect (z : Mid O O' O'') :
    (reflect C').glueCls (reflect C) (swapMid O O' O'' z) =
      (C.glueCls C' z).map (swapMid O O' O'').toEmbedding := by
  ext u
  rw [mem_glueCls, Finset.mem_map_equiv, mem_glueCls]
  have h := glue_reflect C C' z ((swapMid O O' O'').symm u)
  rw [Equiv.apply_symm_apply] at h
  exact h

/-- The weights of the components inside a set of ports do not change. -/
theorem sum_partWeight_reflect (S : Finset (Port O O')) :
    ∑ r ∈ (S.map (swapPort O O').toEmbedding).image (reflect C).cls,
        partWeight O' O (r.sup (reflect C).genus) r =
      ∑ r ∈ S.image C.cls, partWeight O O' (r.sup C.genus) r := by
  rw [image_cls_reflect, Finset.sum_map]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Function.Embedding.coeFn_mk, partWeight_swapPort, sup_genus_reflect]

/-- The weight of a component of a stack does not change. -/
theorem glueWeight_reflect (K : Finset (Mid O O' O'')) :
    (reflect C').glueWeight (reflect C) (K.map (swapMid O O' O'').toEmbedding) =
      C.glueWeight C' K := by
  unfold glueWeight
  have h1 : (Finset.univ.filter fun p => lowPort O p ∈ K.map (swapMid O O' O'').toEmbedding) =
      (Finset.univ.filter fun p => upPort O p ∈ K).map (swapPort O' O'').toEmbedding := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    rw [swapMid_symm, swapPort_symm, ← upPort_swapPort]
  have h2 : (Finset.univ.filter fun p => upPort O'' p ∈ K.map (swapMid O O' O'').toEmbedding) =
      (Finset.univ.filter fun p => lowPort O'' p ∈ K).map (swapPort O O').toEmbedding := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    rw [swapMid_symm, swapPort_symm, ← lowPort_swapPort]
  rw [h1, h2, sum_partWeight_reflect, sum_partWeight_reflect, add_comm]

/-- The genus of a component of a stack does not change. -/
theorem glueGenus_reflect (K : Finset (Mid O O' O'')) :
    (reflect C').glueGenus (reflect C) (K.map (swapMid O O' O'').toEmbedding) =
      C.glueGenus C' K := by
  unfold glueGenus
  have h1 : (Finset.univ.filter fun x => keepPort O' x ∈ K.map (swapMid O O' O'').toEmbedding) =
      (Finset.univ.filter fun x => keepPort O' x ∈ K).map (swapPort O O'').toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    rw [swapMid_symm, swapPort_symm, ← keepPort_swapPort]
  rw [h1, circleCount_swapPort, glueWeight_reflect, swapMid, pointCount_map]

/-- **Turning upside down reverses composition.** -/
theorem reflect_comp : reflect (C.comp C') = (reflect C').comp (reflect C) := by
  refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) ?_
  · change (C.glue C').r (keepPort O' (swapPort O'' O x)) (keepPort O' (swapPort O'' O y)) ↔
      ((reflect C').glue (reflect C)).r (keepPort O' x) (keepPort O' y)
    rw [← glue_reflect, ← keepPort_swapPort, ← keepPort_swapPort, swapPort_swapPort,
      swapPort_swapPort]
  · change C.glueGenus C' (C.glueCls C' (keepPort O' (swapPort O'' O x))) =
      (reflect C').glueGenus (reflect C) ((reflect C').glueCls (reflect C) (keepPort O' x))
    rw [← glueGenus_reflect, ← glueCls_reflect, ← keepPort_swapPort, swapPort_swapPort]
  · change C.closed + C'.closed + _ = C'.closed + C.closed + _
    congr 1
    · exact add_comm _ _
    have h1 : Finset.univ.image ((reflect C').glueCls (reflect C)) =
        (Finset.univ.image (C.glueCls C')).map
          ⟨Finset.map (swapMid O O' O'').toEmbedding, Finset.map_injective _⟩ := by
      ext K
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨z, rfl⟩
        refine ⟨C.glueCls C' ((swapMid O O' O'').symm z), ⟨_, rfl⟩, ?_⟩
        rw [← glueCls_reflect, Equiv.apply_symm_apply]
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨swapMid O O' O'' z, glueCls_reflect C C' z⟩
    have h2 : ∀ K : Finset (Mid O O' O''),
        (∀ x, keepPort O' x ∉ K.map (swapMid O O' O'').toEmbedding) ↔
          ∀ x, keepPort O' x ∉ K := by
      intro K
      constructor
      · intro h x hx
        refine h (swapPort O O'' x) ?_
        rw [keepPort_swapPort]
        exact Finset.mem_map_of_mem _ hx
      · intro h x hx
        rw [Finset.mem_map_equiv, swapMid_symm, ← keepPort_swapPort] at hx
        exact h _ hx
    rw [h1, Finset.filter_map, Finset.map_val, Multiset.map_map]
    have h3 : (Finset.univ.image (C.glueCls C')).filter
        ((fun K => ∀ x, keepPort O' x ∉ K) ∘
          (⟨Finset.map (swapMid O O' O'').toEmbedding, Finset.map_injective _⟩ :
            Finset (Mid O O' O'') ↪ Finset (Mid O'' O' O))) =
        (Finset.univ.image (C.glueCls C')).filter fun K => ∀ x, keepPort O' x ∉ K :=
      Finset.filter_congr fun K _ => h2 K
    rw [h3]
    exact Multiset.map_congr rfl fun K _ => (glueGenus_reflect C C' K).symm

end Comp

/-! ### Dotted cobordisms -/

/-- **A dotted cobordism turned upside down**, with its dots. -/
def reflectDot (C : DottedCobordism O O') : DottedCobordism O' O where
  rel := C.rel.comap (swapPort O' O)
  decRel := fun x y => inferInstanceAs (Decidable (C.rel.r (swapPort O' O x) (swapPort O' O y)))
  rel_pair := C.rel_pair'
  rel_pair' := C.rel_pair
  genus := fun x => C.genus (swapPort O' O x)
  genus_congr := fun _ _ h => C.genus_congr _ _ h
  dots := fun x => C.dots (swapPort O' O x)
  dots_congr := fun _ _ h => C.dots_congr _ _ h
  closed := C.closed

/-- Replacing dots by handles commutes with turning upside down. -/
theorem weigh_reflectDot (N : ℕ) (C : DottedCobordism O O') :
    (reflectDot C).weigh N = reflect (C.weigh N) := rfl

/-- Turning a dotted cobordism upside down twice changes nothing. -/
theorem reflectDot_reflectDot (C : DottedCobordism O O') : reflectDot (reflectDot C) = C :=
  DottedCobordism.eq_of_weigh_eq fun N => reflect_reflect (C.weigh N)

/-- The product cobordism without dots is the same upside down. -/
theorem reflectDot_id (O : Smoothing k) :
    reflectDot (DottedCobordism.id O) = DottedCobordism.id O :=
  DottedCobordism.eq_of_weigh_eq fun N => by
    rw [weigh_reflectDot, DottedCobordism.weigh_id, reflect_id]

/-- **Turning upside down reverses composition**, dots included. -/
theorem reflectDot_comp (C : DottedCobordism O O') (C' : DottedCobordism O' O'') :
    reflectDot (C.comp C') = (reflectDot C').comp (reflectDot C) :=
  DottedCobordism.eq_of_weigh_eq fun N => by
    rw [weigh_reflectDot, DottedCobordism.weigh_comp, DottedCobordism.weigh_comp, reflect_comp,
      weigh_reflectDot, weigh_reflectDot]

end CobordismDual

end FurtherTheory
