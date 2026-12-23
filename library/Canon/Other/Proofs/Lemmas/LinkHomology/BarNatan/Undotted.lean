import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Amalgamation
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Filling
import Canon.Other.Proofs.LinkHomology.BarNatan.KhovanovTQFT
import Canon.Other.Proofs.LinkHomology.BarNatan.Undotted

/-!
# Values and dots in the category without dots

Khovanov's TQFT respects S, T and 4Tu, and gluing the relations into cobordisms with dots
identifies no combinations of cobordisms without dots.
-/

namespace Canon.BarNatan

open ComponentData Cobordism Sum LinkHomology

variable {k : Type*} [CommRing k] {n : ℕ} {S T : Smoothing n}

/-- Khovanov's TQFT gives every relation the value zero. -/
theorem localRelations_eval {r : LocalPicture k} (hr : r ∈ localRelations k)
    (l : Fin r.1 → KhovanovLabel) :
    (r.2.sum fun P c => c * cobordismCoeff k P l Fin.elim0) = 0 := by
  classical
  simp only [localRelations, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  have hclosed : ∀ g : ℕ, cobordismCoeff k (Cobordism.closedSurface g 0) (Fin.elim0 : Fin 0 → _)
      Fin.elim0 = if g = 1 then 2 else 0 := by
    intro g
    have hg : (⟨∅, 2 - 2 * (g : ℤ), 0⟩ :
        ComponentData (Atom (Smoothing.ofCircles (Fin 0)) Smoothing.empty)).genus = g :=
      genus_eq (by simp)
    simp only [cobordismCoeff, closedSurface, stateValue, Multiset.map_singleton,
      Multiset.prod_singleton, componentValue, hg, Finset.sum_empty, zero_add, add_zero]
    split_ifs with h <;> simp_all
  rcases hr with rfl | rfl | rfl
  · simp only at l ⊢
    rw [Finsupp.sum_single_index (by simp), one_mul, Subsingleton.elim l Fin.elim0, hclosed]
    simp
  · simp only at l ⊢
    rw [Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _), Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp), one_mul, Subsingleton.elim l Fin.elim0, hclosed,
      cobordismCoeff_id]
    simp
  · simp only at l ⊢
    rw [Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _),
      Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _),
      Finsupp.sum_add_index (fun _ _ => zero_mul _) (fun _ _ _ _ => add_mul _ _ _),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp only [one_mul]
    have htube : ∀ (i j : Fin 4) (h : i ≠ j), cobordismCoeff k (Cobordism.tube i j h) l Fin.elim0 =
        (if (if l i = .x then 1 else 0) + (if l j = .x then 1 else 0) = 1 then 1 else 0) *
          ∏ c ∈ ({i, j} : Finset (Fin 4))ᶜ, if l c = .x then 1 else 0 := by
      intro i j h
      simp only [cobordismCoeff, Cobordism.tube, stateValue, Multiset.map_cons, Multiset.map_map,
        Multiset.prod_cons, Finset.prod_map_val]
      congr 1
      · simp [componentValue, genus, labelWeight, h]
      · refine Finset.prod_congr rfl fun c _ => ?_
        simp [componentValue, genus, labelWeight]
    rw [htube, htube, htube, htube,
      show ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} from by decide,
      show ({2, 3} : Finset (Fin 4))ᶜ = {0, 1} from by decide,
      show ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} from by decide,
      show ({1, 3} : Finset (Fin 4))ᶜ = {0, 2} from by decide,
      Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide),
      Finset.prod_pair (by decide)]
    cases l 0 <;> cases l 1 <;> cases l 2 <;> cases l 3 <;> simp

variable (k) in
/-- The linear map of labellings given by a combination of cobordisms modulo S, T and 4Tu. -/
noncomputable def localValue (S T : Smoothing 0) :
    LocalHom (localRelations k) S T →ₗ[k]
      (((S.Circle → KhovanovLabel) → k) →ₗ[k] ((T.Circle → KhovanovLabel) → k)) :=
  Submodule.liftQ _ (Finsupp.linearCombination k (cobordismMap k)) fun _ hx =>
    LinearMap.mem_ker.2 (cobordismMap_mem_ker (fun _ hr => localRelations_eval hr) hx)

theorem localValue_localClass {S T : Smoothing 0} (f : Cobordism S T) :
    localValue k S T (localClass _ f) = cobordismMap k f := by
  simp [localValue, localClass]

theorem localValue_single {S T : Smoothing 0} (f : Cobordism S T) (x : S.Circle → KhovanovLabel)
    (y : T.Circle → KhovanovLabel) :
    localValue k S T (localClass _ f) (Pi.single x 1) y = cobordismCoeff k f x y := by
  classical
  rw [localValue_localClass]
  simp only [cobordismMap, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.of_apply]

/-- Gluing keeps all dots. -/
theorem sum_dots_amalgamate {A : Type*} [DecidableEq A] (X : Multiset (ComponentData A)) :
    ((amalgamate X).map ComponentData.dots).sum = (X.map ComponentData.dots).sum := by
  induction X using Multiset.induction with
  | empty => rfl
  | cons p X ih =>
    rw [amalgamate, Multiset.foldr_cons, ← amalgamate, insertComponent, Multiset.map_cons,
      Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, add_dots, dots_sum, ← ih, add_assoc]
    congr 1
    conv_rhs => rw [← Multiset.filter_add_not (Meets p) (amalgamate X), Multiset.map_add,
      Multiset.sum_add]

theorem Cobordism.isUndotted_iff_sum_dots (f : Cobordism S T) :
    f.IsUndotted ↔ (f.components.map ComponentData.dots).sum = 0 := by
  simp only [IsUndotted, Multiset.sum_eq_zero_iff, Multiset.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- A local picture glued into a cobordism keeps the dots of both. -/
theorem sum_dots_fill {C : Type} [Fintype C] [DecidableEq C] (X : Cobordism S (T.addCircles C))
    (P : Cobordism (Smoothing.ofCircles C) Smoothing.empty) :
    ((X.comp (sideBySide (Cobordism.id T) P)).components.map ComponentData.dots).sum =
      (X.components.map ComponentData.dots).sum + (P.components.map ComponentData.dots).sum := by
  rw [fill_components, Multiset.map_map]
  show ((amalgamate _).map ComponentData.dots).sum = _
  rw [sum_dots_amalgamate, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
  rfl

theorem isUndotted_of_mem_localRelations {r : LocalPicture k} (hr : r ∈ localRelations k)
    {P : Cobordism (Smoothing.ofCircles (Fin r.1)) Smoothing.empty} (hP : P ∈ r.2.support) :
    P.IsUndotted := by
  classical
  have hs : ∀ g, (closedSurface g 0).IsUndotted := fun g p hp => by
    rw [closedSurface, Multiset.mem_singleton] at hp
    exact hp ▸ rfl
  have ht : ∀ (i j : Fin 4) (h : i ≠ j), (tube i j h).IsUndotted := fun i j h p hp => by
    rw [tube, Multiset.mem_cons, Multiset.mem_map] at hp
    rcases hp with rfl | ⟨c, -, rfl⟩ <;> rfl
  simp only [localRelations, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl
  · rcases Finset.mem_singleton.1 (Finsupp.support_single_subset hP) with rfl
    exact hs 0
  · rcases Finset.mem_union.1 (Finsupp.support_sub hP) with h | h <;>
      rcases Finset.mem_singleton.1 (Finsupp.support_single_subset h) with rfl
    exacts [hs 1, isUndotted_id _]
  · rcases Finset.mem_union.1 (Finsupp.support_sub hP) with h | h
    · rcases Finset.mem_union.1 (Finsupp.support_sub h) with h | h
      · rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h <;>
          rcases Finset.mem_singleton.1
            (Finsupp.support_single_subset h) with rfl <;> exact ht _ _ _
      · rcases Finset.mem_singleton.1 (Finsupp.support_single_subset h) with rfl; exact ht _ _ _
    · rcases Finset.mem_singleton.1 (Finsupp.support_single_subset h) with rfl; exact ht _ _ _

/-- A combination of undotted cobordisms that the relations kill is a combination of their gluings
into undotted cobordisms. -/
theorem mem_span_undotted_gluings {x : Cobordism S T →₀ k}
    (hx : x ∈ localSubmodule (localRelations k) S T) (hu : ∀ f ∈ x.support, f.IsUndotted) :
    x ∈ Submodule.span k {y | ∃ r ∈ localRelations k,
      ∃ X : Cobordism S (T.addCircles (Fin r.1)), X.IsUndotted ∧ y = glueLocal X r.2} := by
  classical
  let M : Submodule k (Cobordism S T →₀ k) := Submodule.span k {y | ∃ r ∈ localRelations k,
    ∃ X : Cobordism S (T.addCircles (Fin r.1)), X.IsUndotted ∧ y = glueLocal X r.2}
  suffices h : localSubmodule (localRelations k) S T ≤
      M.comap (Finsupp.lsum k fun f : Cobordism S T =>
        if f.IsUndotted then Finsupp.lsingle (R := k) f else 0) by
    have h' := h hx
    rw [Submodule.mem_comap, Finsupp.lsum_apply, Finsupp.sum] at h'
    rw [← Finsupp.sum_single x, Finsupp.sum]
    rwa [Finset.sum_congr rfl fun f hf => by rw [if_pos (hu f hf)]] at h'
  refine Submodule.span_le.2 ?_
  rintro _ ⟨r, hr, X, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, Finsupp.lsum_apply, glueLocal,
    Finsupp.sum_mapDomain_index (fun _ => map_zero _) fun _ _ _ => map_add _ _ _]
  have key : ∀ P ∈ r.2.support,
      ((X.comp (sideBySide (Cobordism.id T) P)).IsUndotted ↔ X.IsUndotted) := fun P hP => by
    rw [isUndotted_iff_sum_dots, isUndotted_iff_sum_dots, sum_dots_fill,
      (isUndotted_iff_sum_dots P).1 (isUndotted_of_mem_localRelations hr hP), add_zero]
  by_cases hX : X.IsUndotted
  · suffices e : glueLocal X r.2 = r.2.sum fun P c =>
        (if (X.comp (sideBySide (Cobordism.id T) P)).IsUndotted then
          Finsupp.lsingle (R := k) (X.comp (sideBySide (Cobordism.id T) P)) else 0) c by
      exact e ▸ Submodule.subset_span ⟨r, hr, X, hX, rfl⟩
    rw [glueLocal, Finsupp.mapDomain]
    refine Finset.sum_congr rfl fun P hP => ?_
    dsimp only
    rw [if_pos ((key P hP).2 hX)]
    rfl
  · suffices e : (r.2.sum fun P c =>
        (if (X.comp (sideBySide (Cobordism.id T) P)).IsUndotted then
          Finsupp.lsingle (R := k) (X.comp (sideBySide (Cobordism.id T) P)) else 0) c) = 0 by
      rw [e]; exact zero_mem M
    refine Finset.sum_eq_zero fun P hP => ?_
    dsimp only
    rw [if_neg (mt (key P hP).1 hX)]
    rfl

open scoped Classical in
/-- Among surfaces of genus zero without dots and closed parts some labelling has value one. -/
theorem exists_cobordismCoeff_eq_one {S T : Smoothing 0} (f : Cobordism S T) (hu : f.IsUndotted)
    (hne : ∀ p ∈ f.components, p.boundary.Nonempty) (hg : ∀ p ∈ f.components, p.genus = 0) :
    ∃ x y, cobordismCoeff k f x y = 1 := by
  let R : Atom S T → Prop := fun a => ∃ p, ∃ hp : p ∈ f.components, a = (hne p hp).choose
  let x : S.Circle → KhovanovLabel := fun c => if R (inl c) then .x else .one
  let y : T.Circle → KhovanovLabel := fun c => if R (inr (inl c)) then .one else .x
  refine ⟨x, y, Multiset.prod_eq_one fun v hv => ?_⟩
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hv
  have hw : ∀ a, labelWeight x y a = if R a then 1 else 0 := by
    rintro (c | c | i)
    · by_cases h : R (inl c) <;> simp [labelWeight, x, h]
    · by_cases h : R (inr (inl c)) <;> simp [labelWeight, y, h]
    · exact i.elim0
  have hsum : ∑ a ∈ p.boundary, labelWeight x y a = 1 := by
    rw [Finset.sum_eq_single (hne p hp).choose]
    · exact (hw _).trans (if_pos ⟨p, hp, rfl⟩)
    · refine fun a ha hne' => (hw a).trans (if_neg ?_)
      rintro ⟨q, hq, rfl⟩
      obtain rfl : q = p :=
        (Cobordism.isSeparated f).eq_of_mem hq hp (hne q hq).choose_spec ha
      exact hne' rfl
    · exact fun h => absurd (hne p hp).choose_spec h
  rw [componentValue, hu p hp, hg p hp, hsum]
  simp

end Canon.BarNatan
