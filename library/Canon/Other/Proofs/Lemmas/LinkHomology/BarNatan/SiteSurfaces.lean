import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SpannedSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.Saddle.Square

/-!
# Surfaces made of saddles at sites

When points map onto the circles of both ends of a surface, the surface may have one component
for each class of a partition of the points, with Euler characteristic minus the number of saddles
at sites in that class. Such surfaces compose by joining the partitions and adding the sites, so
two orders of the same saddles give one surface.
-/

noncomputable section

namespace Canon.BarNatan.Cobordism

open Sum ComponentData LinkHomology
open scoped Classical

variable {E : Type} {S T U : Smoothing 0}
  {qS : E → S.Circle} {qT : E → T.Circle} {qU : E → U.Circle}
  {hS : Function.Surjective qS} {hT : Function.Surjective qT} {hU : Function.Surjective qU}

/-- The class of a boundary circle in a partition of points that map onto the circles. -/
def pointClass (hS : Function.Surjective qS) (hT : Function.Surjective qT) (j : Setoid E) :
    Atom S T → Quotient j :=
  Sum.elim (fun C => Quotient.mk j (Function.surjInv hS C))
    (Sum.elim (fun C => Quotient.mk j (Function.surjInv hT C)) Fin.elim0)

/-- Minus the number of sites in a class. -/
def siteDegree (j : Setoid E) (sites : Multiset E) (K : Quotient j) : ℤ :=
  -(((sites.map (Quotient.mk j)).count K : ℕ) : ℤ)

/-- The surface has one component for each class, whose degree is minus its number of sites. -/
structure IsSiteSurface (f : Cobordism S T) (hS : Function.Surjective qS)
    (hT : Function.Surjective qT) (j : Setoid E) (sites : Multiset E) : Prop where
  /-- The circles of the first end lie in classes. -/
  le_left : Setoid.ker qS ≤ j
  /-- The circles of the last end lie in classes. -/
  le_right : Setoid.ker qT ≤ j
  /-- The components are the classes. -/
  components_eq : f.components = labelComponents (pointClass hS hT j) (siteDegree j sites)

theorem pointClass_inl {j : Setoid E} (hle : Setoid.ker qS ≤ j) (e : E) :
    pointClass hS hT j (inl (qS e)) = Quotient.mk j e :=
  Quotient.sound (hle (Function.surjInv_eq hS (qS e)))

theorem pointClass_inr {j : Setoid E} (hle : Setoid.ker qT ≤ j) (e : E) :
    pointClass hS hT j (inr (inl (qT e))) = Quotient.mk j e :=
  Quotient.sound (hle (Function.surjInv_eq hT (qT e)))

theorem pointClass_surjective {j : Setoid E} (hle : Setoid.ker qS ≤ j) :
    Function.Surjective (pointClass hS hT j) := by
  rintro ⟨e⟩
  exact ⟨inl (qS e), pointClass_inl hle e⟩

/-- The fibres that meet a union of fibres of a coarser labelling are those it consists of. -/
theorem sum_degree_meets {A A' N N' : Type} [Fintype A] [DecidableEq A'] [Fintype N]
    [DecidableEq N] [DecidableEq N'] (L : A → N)
    (hL : Function.Surjective L) (deg : N → ℤ) (ι : A → A') (G : A' → N') (χ : N → N')
    (hι : ∀ a, G (ι a) = χ (L a)) (Q : ComponentData A') (K : N')
    [DecidablePred fun p : ComponentData A' => Meets p Q]
    (hQ : ∀ a', a' ∈ Q.boundary ↔ G a' = K) :
    ((((labelComponents L deg).map (ComponentData.map ι)).filter fun p => Meets p Q).map
        ComponentData.degree).sum = ∑ n with χ n = K, deg n := by
  simp only [labelComponents, Finset.image_univ_of_surjective hL, Multiset.map_map,
    Multiset.filter_map, ← Finset.filter_val]
  refine Finset.sum_congr (Finset.ext fun n => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, meets_iff,
    map_boundary, Finset.mem_image]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, hzQ⟩
    rw [← hx, ← hι x]
    exact (hQ _).1 hzQ
  · obtain ⟨x, rfl⟩ := hL n
    exact ⟨ι x, ⟨x, rfl, rfl⟩, (hQ _).2 ((hι x).trans h)⟩

/-- Two surfaces of the same partition and sites are equal. -/
theorem IsSiteSurface.eq {f g : Cobordism S T} {j : Setoid E} {sites : Multiset E}
    (hf : IsSiteSurface f hS hT j sites) (hg : IsSiteSurface g hS hT j sites) : f = g :=
  Cobordism.ext (hf.components_eq.trans hg.components_eq.symm)

/-- The classes that a coarser class contains hold its sites between them. -/
theorem sum_siteDegree_fiber [Fintype E] {j J : Setoid E} (h : j ≤ J) (sites : Multiset E)
    (K : Quotient J) :
    ∑ n ∈ Finset.univ.filter (fun n : Quotient j => Quotient.map' id h n = K),
        siteDegree j sites n = siteDegree J sites K := by
  induction sites using Multiset.induction_on with
  | empty => simp [siteDegree]
  | cons e sites ih =>
    simp only [siteDegree, Multiset.map_cons, Multiset.count_cons, Nat.cast_add, neg_add,
      Finset.sum_add_distrib] at ih ⊢
    rw [ih]
    congr 1
    simp [eq_comm]

/-- Stacking joins the partitions and adds the sites. -/
theorem IsSiteSurface.comp [Fintype E] {f : Cobordism S T} {g : Cobordism T U} {j j' : Setoid E}
    {sites sites' : Multiset E} (hf : IsSiteSurface f hS hT j sites)
    (hg : IsSiteSurface g hT hU j' sites') :
    IsSiteSurface (f.comp g) hS hU (j ⊔ j') (sites + sites') := by
  refine ⟨hf.le_left.trans le_sup_left, hg.le_right.trans le_sup_right, ?_⟩
  let J := j ⊔ j'
  let G : S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin 0)) → Quotient J :=
    Sum.elim (fun C => Quotient.mk J (Function.surjInv hS C))
      (Sum.elim (fun C => Quotient.mk J (Function.surjInv hT C))
        (Sum.elim (fun C => Quotient.mk J (Function.surjInv hU C)) Fin.elim0))
  let φ : Quotient j → Quotient J := Quotient.map' id fun _ _ h => (le_sup_left : j ≤ J) h
  let ψ : Quotient j' → Quotient J := Quotient.map' id fun _ _ h => (le_sup_right : j' ≤ J) h
  have hlow : ∀ a, G (lowerIncl a) = φ (pointClass hS hT j a) := by
    rintro (C | C | i)
    exacts [rfl, rfl, i.elim0]
  have hup : ∀ a, G (upperIncl a) = ψ (pointClass hT hU j' a) := by
    rintro (C | C | i)
    exacts [rfl, rfl, i.elim0]
  set X := f.components.map (ComponentData.map (lowerIncl (U := U))) +
    g.components.map (ComponentData.map (upperIncl (S := S))) with hX
  have hXne : ∀ p ∈ X, p.boundary.Nonempty := by
    intro p hp
    rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    · exact (nonempty_of_mem_labelComponents (hf.components_eq ▸ hq)).image _
    · exact (nonempty_of_mem_labelComponents (hg.components_eq ▸ hq)).image _
  have hXconst : ∀ p ∈ X, ∀ a ∈ p.boundary, ∀ a' ∈ p.boundary, G a = G a' := by
    intro p hp a ha a' ha'
    rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    all_goals
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 ha'
    · rw [hf.components_eq] at hq
      obtain ⟨c, rfl⟩ := mem_labelComponents.1 hq
      rw [hlow, hlow, (Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hx').2]
    · rw [hg.components_eq] at hq
      obtain ⟨c, rfl⟩ := mem_labelComponents.1 hq
      rw [hup, hup, (Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hx').2]
  have hcover : ∀ a, ∃ p ∈ X, a ∈ p.boundary := fun a =>
    Multiset.countP_pos.1 (by
      rcases a with C | C | a
      · rw [countP_stack f g]; simp
      · rw [countP_stack f g]; simp
      · rcases a with C | i
        · rw [countP_stack f g]; simp
        · exact i.elim0)
  have hlow' : ∀ Q ∈ amalgamate X, ∀ a a', pointClass hS hT j a = pointClass hS hT j a' →
      lowerIncl a ∈ Q.boundary → lowerIncl a' ∈ Q.boundary := fun Q hQ a a' h ha => by
    refine mem_boundary_of_share hQ (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _
      (hf.components_eq.symm ▸ mem_labelComponents.2 ⟨a, rfl⟩)))) ?_ ?_ ha <;>
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [h]⟩)
  have hup' : ∀ Q ∈ amalgamate X, ∀ a a', pointClass hT hU j' a = pointClass hT hU j' a' →
      upperIncl a ∈ Q.boundary → upperIncl a' ∈ Q.boundary := fun Q hQ a a' h ha => by
    refine mem_boundary_of_share hQ (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _
      (hg.components_eq.symm ▸ mem_labelComponents.2 ⟨a, rfl⟩)))) ?_ ?_ ha <;>
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [h]⟩)
  -- the middle circle through a point stands for the point
  have hmid : ∀ Q ∈ amalgamate X, ∀ e e', J e e' →
      ((inr (inl (qT e)) : S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin 0))) ∈ Q.boundary ↔
        inr (inl (qT e')) ∈ Q.boundary) := by
    intro Q hQ e e' h
    rw [show J = j ⊔ j' from rfl, Setoid.sup_eq_eqvGen] at h
    change Relation.EqvGen _ e e' at h
    induction h with
    | rel x y h =>
      rcases h with h | h
      · exact ⟨hlow' Q hQ (inr (inl (qT x))) (inr (inl (qT y))) (by
            rw [pointClass_inr hf.le_right, pointClass_inr hf.le_right]; exact Quotient.sound h),
          hlow' Q hQ (inr (inl (qT y))) (inr (inl (qT x))) (by
            rw [pointClass_inr hf.le_right, pointClass_inr hf.le_right]
            exact (Quotient.sound h).symm)⟩
      · exact ⟨hup' Q hQ (inl (qT x)) (inl (qT y)) (by
            rw [pointClass_inl hg.le_left, pointClass_inl hg.le_left]; exact Quotient.sound h),
          hup' Q hQ (inl (qT y)) (inl (qT x)) (by
            rw [pointClass_inl hg.le_left, pointClass_inl hg.le_left]
            exact (Quotient.sound h).symm)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hanchor : ∀ a, ∃ e, Quotient.mk J e = G a ∧ ∀ Q ∈ amalgamate X,
      (a ∈ Q.boundary ↔ inr (inl (qT e)) ∈ Q.boundary) := by
    rintro (C | C | C | i)
    · refine ⟨Function.surjInv hS C, rfl, fun Q hQ => ?_⟩
      have h : pointClass hS hT j (inl C) =
          pointClass hS hT j (inr (inl (qT (Function.surjInv hS C)))) :=
        (pointClass_inr hf.le_right _).symm
      exact ⟨hlow' Q hQ (inl C) (inr (inl _)) h, hlow' Q hQ (inr (inl _)) (inl C) h.symm⟩
    · exact ⟨Function.surjInv hT C, rfl, fun Q hQ => by rw [Function.surjInv_eq hT]⟩
    · refine ⟨Function.surjInv hU C, rfl, fun Q hQ => ?_⟩
      have h : pointClass hT hU j' (inr (inl C)) =
          pointClass hT hU j' (inl (qT (Function.surjInv hU C))) :=
        (pointClass_inl hg.le_left _).symm
      exact ⟨hup' Q hQ (inr (inl C)) (inl _) h, hup' Q hQ (inl _) (inr (inl C)) h.symm⟩
    · exact i.elim0
  have hne' : ∀ p ∈ (f.comp g).components, p.boundary.Nonempty := by
    intro p hp
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 (show p ∈ (amalgamate X).map _ from hp)
    obtain ⟨z, hz⟩ := nonempty_of_mem_amalgamate hXne hQ
    obtain ⟨e, -, he⟩ := hanchor z
    refine ⟨inl (qS e), ?_⟩
    rw [mem_comap_boundary]
    refine hlow' Q hQ (inr (inl (qT e))) (inl (qS e)) ?_ ((he Q hQ).1 hz)
    rw [pointClass_inr hf.le_right, pointClass_inl hf.le_left]
  refine (labelComponents_eq (countP_compComponents f g) hne' fun c => ?_).symm
  obtain ⟨Q, hQ, hcQ⟩ := Multiset.countP_pos.1
    (countP_amalgamate (hcover (outerIncl (T := T) c)) ▸ Nat.one_pos :)
  have hK : G (outerIncl (T := T) c) = pointClass hS hU J c := by
    rcases c with C | C | i
    exacts [rfl, rfl, i.elim0]
  have hmem : ∀ a, a ∈ Q.boundary ↔ G a = pointClass hS hU J c := by
    intro a
    refine ⟨fun ha => (label_eq_of_mem_amalgamate G hXconst hQ ha hcQ).trans hK, fun ha => ?_⟩
    obtain ⟨e, hGe, he⟩ := hanchor a
    obtain ⟨e₀, hG₀, h₀⟩ := hanchor (outerIncl (T := T) c)
    refine (he Q hQ).2 ((hmid Q hQ e₀ e (Quotient.exact ?_)).1 ((h₀ Q hQ).1 hcQ))
    rw [hG₀, hGe, ha, hK]
  refine Multiset.mem_map.2 ⟨Q, hQ, ?_⟩
  have hQsum := eq_sum_filter_meets hXne hQ
  have hdots : ∀ p ∈ X, p.dots = 0 := by
    intro p hp
    rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    · rw [hf.components_eq] at hq; obtain ⟨_, rfl⟩ := mem_labelComponents.1 hq; rfl
    · rw [hg.components_eq] at hq; obtain ⟨_, rfl⟩ := mem_labelComponents.1 hq; rfl
  refine ComponentData.ext (Finset.ext fun a => ?_) ?_ ?_
  · rw [mem_comap_boundary, hmem, Finset.mem_filter]
    have : G (outerIncl (T := T) a) = pointClass hS hU J a := by
      rcases a with C | C | i
      exacts [rfl, rfl, i.elim0]
    simp only [Finset.mem_univ, true_and]
    rw [this]
  · rw [comap_degree, hQsum, degree_sum, hX, Multiset.filter_add, Multiset.map_add,
      Multiset.sum_add, hf.components_eq, hg.components_eq,
      sum_degree_meets (pointClass hS hT j) (pointClass_surjective hf.le_left) _ lowerIncl G φ hlow
        Q _ hmem,
      sum_degree_meets (pointClass hT hU j') (pointClass_surjective hg.le_left) _ upperIncl G ψ hup
        Q _ hmem,
      sum_siteDegree_fiber, sum_siteDegree_fiber]
    simp [siteDegree, Multiset.count_add]
    ring
  · rw [comap_dots, hQsum, dots_sum]
    exact Multiset.sum_eq_zero fun x hx => by
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
      exact hdots p (Multiset.mem_of_mem_filter hp)

/-- Linked points span the surface of the sites whose classes have that many circles over two. -/
theorem isSiteSurface_spanned [Fintype E] {j : Setoid E} {sites : Multiset E}
    (hle : Setoid.ker qS ≤ j) (hle' : Setoid.ker qT ≤ j)
    (hgen : j ≤ Setoid.ker qS ⊔ Setoid.ker qT) (L : S.Circle → T.Circle → Prop)
    (hL : ∀ e, L (qS e) (qT e))
    (hL' : ∀ C C', L C C' → pointClass hS hT j (inl C) = pointClass hS hT j (inr (inl C')))
    (handles : Atom S T → ℕ) (hh : ∀ a, handles a = 0)
    (hcard : ∀ K, ({a | pointClass hS hT j a = K} : Finset (Atom S T)).card =
      2 + (sites.map (Quotient.mk j)).count K) :
    IsSiteSurface (spanned L handles) hS hT j sites := by
  refine ⟨hle, hle', spanned_components L handles _ _ hL' ?_ fun a => ?_⟩
  · have hlink : ∀ e e', (Setoid.ker qS ⊔ Setoid.ker qT) e e' →
        linkClass L (inl (qS e)) = linkClass L (inl (qS e')) := by
      intro e e' h
      rw [Setoid.sup_eq_eqvGen] at h
      change Relation.EqvGen _ e e' at h
      induction h with
      | rel x y h =>
        rcases h with h | h
        · rw [show qS x = qS y from h]
        · rw [linkClass_eq_of_link L (hL x), linkClass_eq_of_link L (hL y),
            show qT x = qT y from h]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    have hanchor : ∀ a, ∃ e, Quotient.mk j e = pointClass hS hT j a ∧
        linkClass L a = linkClass L (inl (qS e)) := by
      rintro (C | C | i)
      · exact ⟨Function.surjInv hS C, rfl, by rw [Function.surjInv_eq hS]⟩
      · refine ⟨Function.surjInv hT C, rfl, ?_⟩
        rw [linkClass_eq_of_link L (hL _), Function.surjInv_eq hT]
      · exact i.elim0
    intro a a' h
    obtain ⟨e, he, hl⟩ := hanchor a
    obtain ⟨e', he', hl'⟩ := hanchor a'
    rw [hl, hl', hlink e e' (hgen (Quotient.exact (he.trans (h.trans he'.symm))))]
  · rw [siteDegree, hcard, Finset.sum_eq_zero fun b _ => hh b]
    push_cast
    ring

/-- The circles of the first end in one class of their own partition are one. -/
theorem card_classes [Fintype E] (hS : Function.Surjective qS) {j : Setoid E}
    (hj : j = Setoid.ker qS) (K : Quotient j) :
    ({C | Quotient.mk j (Function.surjInv hS C) = K} : Finset S.Circle).card = 1 := by
  subst hj
  obtain ⟨e, rfl⟩ := Quotient.exists_rep K
  refine Finset.card_eq_one.2 ⟨qS e, Finset.ext fun C => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Quotient.eq,
    Setoid.ker_def, Function.surjInv_eq hS]

/-- A merged class holds two circles of the finer partition, and every other class one. -/
theorem card_classes_of_isMerge [Fintype E] (hS : Function.Surjective qS) {j : Setoid E} {a c : E}
    (h : IsMerge (Setoid.ker qS) j a c) (K : Quotient j) :
    ({C | Quotient.mk j (Function.surjInv hS C) = K} : Finset S.Circle).card =
      1 + (({a} : Multiset E).map (Quotient.mk j)).count K := by
  obtain ⟨e, rfl⟩ := Quotient.exists_rep K
  simp only [Quotient.eq, Multiset.map_singleton, Multiset.count_singleton]
  by_cases he : j e a
  · rw [if_pos he]
    refine Finset.card_eq_two.2 ⟨qS a, qS c, h.not_rel, Finset.ext fun C => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have key := h.rel_left_iff (x := Function.surjInv hS C)
    simp only [Setoid.ker_def, Function.surjInv_eq hS] at key
    exact ⟨fun hC => key.1 (j.trans hC he), fun hC => j.trans (key.2 hC) (j.symm he)⟩
  · rw [if_neg he]
    refine Finset.card_eq_one.2 ⟨qS e, Finset.ext fun C => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have key := h.rel_iff_of_not' (y := Function.surjInv hS C) he
    simp only [Setoid.ker_def, Function.surjInv_eq hS] at key
    exact ⟨fun hC => (key.1 (j.symm hC)).symm, fun hC => j.symm (key.2 hC.symm)⟩

theorem card_atoms_class [Fintype E] (j : Setoid E) (K : Quotient j) :
    ({a | pointClass hS hT j a = K} : Finset (Atom S T)).card =
      ({C | Quotient.mk j (Function.surjInv hS C) = K} : Finset S.Circle).card +
        ({C | Quotient.mk j (Function.surjInv hT C) = K} : Finset T.Circle).card := by
  simp only [Finset.card_filter]
  refine (Fintype.sum_sum_type _).trans (congrArg₂ _ rfl ((Fintype.sum_sum_type _).trans ?_))
  simp only [pointClass, Sum.elim_inr, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero]
  exact Finset.sum_congr rfl fun _ _ => by congr

/-- Linked points whose partitions differ by a saddle span the saddle at its site. -/
theorem isSiteSurface_of_isSaddle [Fintype E] (L : S.Circle → T.Circle → Prop) {a c : E}
    (h : IsSaddle (Setoid.ker qS) (Setoid.ker qT) a c) (hL : ∀ e, L (qS e) (qT e))
    (hL' : ∀ e e', L (qS e) (qT e') → (Setoid.ker qS ⊔ Setoid.ker qT) e e')
    (handles : Atom S T → ℕ) (hh : ∀ x, handles x = 0) :
    IsSiteSurface (spanned L handles) hS hT (Setoid.ker qS ⊔ Setoid.ker qT) {a} := by
  refine isSiteSurface_spanned le_sup_left le_sup_right le_rfl L hL (fun C C' hC => ?_) handles hh
    fun K => ?_
  · exact Quotient.sound (hL' _ _ (by rwa [Function.surjInv_eq hS, Function.surjInv_eq hT]))
  rw [card_atoms_class]
  rcases h with h | h
  · revert K
    rw [sup_eq_right.2 h.le]
    intro K
    rw [card_classes hT rfl, card_classes_of_isMerge hS h]
    ring
  · revert K
    rw [sup_eq_left.2 h.le]
    intro K
    rw [card_classes hS rfl, card_classes_of_isMerge hT h]
    ring

section square

variable {T' : Smoothing 0} {qT' : E → T'.Circle} {hT' : Function.Surjective qT'}

/-- Two orders of the sites between the same outer ends give one surface, when each middle
partition lies in the join of the other's. -/
theorem comp_eq_comp [Fintype E] {f : Cobordism S T} {g : Cobordism T U} {f' : Cobordism S T'}
    {g' : Cobordism T' U} {j₁ j₂ j₁' j₂' : Setoid E} {s₁ s₂ s₁' s₂' : Multiset E}
    (hf : IsSiteSurface f hS hT j₁ s₁) (hg : IsSiteSurface g hT hU j₂ s₂)
    (hf' : IsSiteSurface f' hS hT' j₁' s₁') (hg' : IsSiteSurface g' hT' hU j₂' s₂')
    (hj : j₁ ⊔ j₂ = j₁' ⊔ j₂') (hs : s₁ + s₂ = s₁' + s₂') : f.comp g = f'.comp g' :=
  (hf.comp hg).eq (hj ▸ hs ▸ hf'.comp hg')

end square

end Canon.BarNatan.Cobordism

namespace Canon.LinkHomology

/-- A saddle's site is joined in the sum of its two partitions. -/
theorem IsSaddle.rel_sup {E : Type*} {r r' : Setoid E} {p q : E} (h : IsSaddle r r' p q) :
    (r ⊔ r') p q :=
  h.elim (fun h => (le_sup_right : r' ≤ r ⊔ r') h.rel) fun h => (le_sup_left : r ≤ r ⊔ r') h.rel

/-- A partition after a saddle lies in any that holds the one before and the site. -/
theorem IsSaddle.le_of_rel {E : Type*} {r r' J : Setoid E} {p q : E} (h : IsSaddle r r' p q)
    (hr : r ≤ J) (hpq : J p q) : r' ≤ J :=
  h.elim (fun h => h.eq_joinPair ▸ joinPair_le hr hpq) fun h => h.le.trans hr

/-- The two orders of two saddles join the same partitions. -/
theorem IsSaddle.sup_square {E : Type*} {r₀ r₁ r₂ r₃ : Setoid E} {pc qc pd qd : E}
    (h₁ : IsSaddle r₀ r₁ pc qc) (h₂ : IsSaddle r₁ r₃ pd qd) (h₃ : IsSaddle r₀ r₂ pd qd)
    (h₄ : IsSaddle r₂ r₃ pc qc) : (r₀ ⊔ r₁) ⊔ (r₁ ⊔ r₃) = (r₀ ⊔ r₂) ⊔ (r₂ ⊔ r₃) := by
  refine le_antisymm (sup_le (sup_le ?_ ?_) (sup_le ?_ ?_))
    (sup_le (sup_le ?_ ?_) (sup_le ?_ ?_))
  all_goals first
    | exact le_sup_of_le_left le_sup_left
    | exact le_sup_of_le_right le_sup_right
    | exact h₁.le_of_rel (le_sup_of_le_left le_sup_left)
        ((le_sup_right : r₂ ⊔ r₃ ≤ (r₀ ⊔ r₂) ⊔ (r₂ ⊔ r₃)) h₄.rel_sup)
    | exact h₃.le_of_rel (le_sup_of_le_left le_sup_left)
        ((le_sup_right : r₁ ⊔ r₃ ≤ (r₀ ⊔ r₁) ⊔ (r₁ ⊔ r₃)) h₂.rel_sup)

end Canon.LinkHomology

end
