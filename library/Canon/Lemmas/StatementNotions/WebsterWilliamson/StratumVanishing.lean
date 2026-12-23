import Canon.Lemmas.StatementNotions.WebsterWilliamson.FactoringMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Localisation

/-!
# Maps between the parts on the strata

For every letter of a finite set there are two localisations of a triangulated category: the
extension by zero from an open part with the restriction to the closed part, and the sections with
support in the closed part with the direct image from the open part. A set of letters gives a
stratum: the closed parts of the letters in the set, and the open parts of the others. If powers of
`ℓ` kill the maps between the parts of two objects on the strata, then powers of `ℓ` kill the maps
between the objects. For `ℓ = 1` this says that there are no maps.

## Main definitions and results

* `StatementNotions.WebsterWilliamson.partOn`: the part of an object on a stratum.
* `StatementNotions.WebsterWilliamson.exists_isTorsionBetween_of_partOn`: powers of `ℓ` kill the maps
  between two objects, if they do so on the strata.
-/

open CategoryTheory Limits Pretriangulated WebsterWilliamson

namespace StatementNotions.WebsterWilliamson

variable {D : Type*} [Category* D] {ι : Type*} [DecidableEq ι]

/-- The part of the object `X` on the stratum of the set `Z`: the functors `C a` for the letters in
`Z`, and then the functors `U a` for the others. -/
def partOn (U C : ι → D ⥤ D) (l : List ι) (Z : Finset ι) (X : D) : D :=
  (l.filter (· ∉ Z)).foldr (fun a ↦ (U a).obj) ((l.filter (· ∈ Z)).foldr (fun a ↦ (C a).obj) X)

section Cons

variable {U C : ι → D ⥤ D} {a : ι} {l : List ι} (ha : a ∉ l) (Z : Finset ι) (X : D)

include ha

theorem filter_eq_of_notMem {Z' : Finset ι} (h : ∀ b ≠ a, b ∈ Z' ↔ b ∈ Z) :
    l.filter (· ∈ Z') = l.filter (· ∈ Z) ∧ l.filter (· ∉ Z') = l.filter (· ∉ Z) :=
  ⟨List.filter_congr fun b hb ↦ by simp [h b (ne_of_mem_of_not_mem hb ha)],
    List.filter_congr fun b hb ↦ by simp [h b (ne_of_mem_of_not_mem hb ha)]⟩

theorem partOn_cons_erase : partOn U C (a :: l) (Z.erase a) X = (U a).obj (partOn U C l Z X) := by
  obtain ⟨h, h'⟩ := filter_eq_of_notMem ha Z (Z' := Z.erase a) fun b hb ↦ by simp [hb]
  rw [partOn, List.filter_cons_of_neg (by simp), List.filter_cons_of_pos (by simp), h, h']
  rfl

theorem partOn_cons_insert : partOn U C (a :: l) (insert a Z) X =
    (l.filter (· ∉ Z)).foldr (fun a ↦ (U a).obj)
      ((C a).obj ((l.filter (· ∈ Z)).foldr (fun a ↦ (C a).obj) X)) := by
  obtain ⟨h, h'⟩ := filter_eq_of_notMem ha Z (Z' := insert a Z) fun b hb ↦ by simp [hb]
  rw [partOn, List.filter_cons_of_pos (by simp), List.filter_cons_of_neg (by simp), h, h']
  rfl

end Cons

/-- The part on a stratum commutes with shifts. -/
theorem nonempty_partOn_shift_iso [HasShift D ℤ] {U C : ι → D ⥤ D} [∀ a, (U a).CommShift ℤ]
    [∀ a, (C a).CommShift ℤ] (l : List ι) (Z : Finset ι) (X : D) (d : ℤ) :
    Nonempty (partOn U C l Z (X⟦d⟧) ≅ (partOn U C l Z X)⟦d⟧) := by
  unfold partOn
  induction l.filter (· ∉ Z) with
  | cons a _ ih => exact ⟨(U a).mapIso ih.some ≪≫ ((U a).commShiftIso d).app _⟩
  | nil =>
    induction l.filter (· ∈ Z) with
    | nil => exact ⟨.refl _⟩
    | cons a _ ih => exact ⟨(C a).mapIso ih.some ≪≫ ((C a).commShiftIso d).app _⟩

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] {ℓ : ℕ}

namespace IsLocalisation

variable {A C : D ⥤ D} {τ : A ⟶ 𝟭 D} {η : 𝟭 D ⟶ C} (h : IsLocalisation τ η) {X X' X'' Y Y' : D}

include h

/-- There are no maps from an object that the second functor of a localisation kills to a value of
this functor. -/
theorem eq_zero_of_isZero (hX : IsZero (C.obj X)) (f : X ⟶ C.obj Y) : f = 0 := by
  have : IsIso (η.app (C.obj Y)) := h.isIso_right Y
  rw [← cancel_mono (η.app (C.obj Y)), zero_comp]
  exact (η.naturality f).trans ((congrArg (_ ≫ ·) (hX.eq_of_src (C.map f) 0)).trans comp_zero)

/-- Powers of `ℓ` kill the maps from an object, if they kill the maps from its two parts. -/
theorem isTorsionBetween_add {a c : ℕ}
    (hA : IsTorsionBetween ℓ a (A.obj X) (A.obj X') (A.obj X'') Y Y')
    (hC : IsTorsionBetween ℓ c (C.obj X) (C.obj X') (C.obj X'') Y Y') :
    IsTorsionBetween ℓ (a + c) X X' X'' Y Y' := fun p hp q hq f ↦ by
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_comp_of_mem_factoring_pow hp
  obtain ⟨u, hu, v, hv, rfl⟩ := exists_comp_of_mem_factoring_pow (add_comm a c ▸ hq)
  obtain ⟨δ, hδ⟩ := h.1 X
  obtain ⟨n, hn⟩ := hA _ (map_mem_factoring_pow hx A) v hv (τ.app X ≫ f)
  obtain ⟨g, hg⟩ : ∃ g : C.obj X ⟶ Y, ℓ ^ n • (x ≫ f ≫ v) = η.app X ≫ g :=
    Triangle.yoneda_exact₂ _ hδ _ (by
      have h₁ := τ.naturality_assoc x (f ≫ v)
      rw [Functor.id_map] at h₁
      change τ.app X ≫ (ℓ ^ n • (x ≫ f ≫ v)) = 0
      rw [Preadditive.comp_nsmul, ← h₁, ← hn, Category.assoc])
  obtain ⟨m, hm⟩ := hC _ (map_mem_factoring_pow hy C) u hu g
  refine ⟨m + n, ?_⟩
  have h₁ : ℓ ^ n • ((y ≫ x) ≫ f ≫ v ≫ u) = y ≫ (ℓ ^ n • (x ≫ f ≫ v)) ≫ u := by simp
  have h₂ := η.naturality_assoc y (g ≫ u)
  rw [Functor.id_map] at h₂
  rw [pow_add, mul_smul, h₁, hg, Category.assoc, h₂, ← Preadditive.comp_nsmul, hm, comp_zero]

/-- If the second functor kills the source, then powers of `ℓ` kill the maps if they kill those to
the value of the first functor. -/
theorem isTorsionBetween_of_isZero {m : ℕ} (hX : IsZero (C.obj X))
    (hA : IsTorsionBetween ℓ m X X' X'' (A.obj Y) (A.obj Y')) :
    IsTorsionBetween ℓ m X X' X'' Y Y' := fun p hp q hq f ↦ by
  obtain ⟨δ, hδ⟩ := h.1 Y
  obtain ⟨g, rfl⟩ : ∃ g : X ⟶ A.obj Y, f = g ≫ τ.app Y :=
    Triangle.coyoneda_exact₂ _ hδ f (h.eq_zero_of_isZero hX _)
  obtain ⟨n, hn⟩ := hA p hp _ (map_mem_factoring_pow hq A) g
  have h₁ := τ.naturality q
  rw [Functor.id_map] at h₁
  refine ⟨n, ?_⟩
  rw [Category.assoc, ← h₁, ← Category.assoc g, ← Category.assoc p, ← Preadditive.nsmul_comp, hn,
    zero_comp]

end IsLocalisation

variable {U R K J : ι → D ⥤ D} {τ : ∀ a, U a ⟶ 𝟭 D} {η : ∀ a, 𝟭 D ⟶ R a} {τ' : ∀ a, K a ⟶ 𝟭 D}
  {η' : ∀ a, 𝟭 D ⟶ J a} (h : ∀ a, IsLocalisation (τ a) (η a))
  (hR : ∀ a b X, IsZero ((R a).obj X) → IsZero ((R a).obj ((U b).obj X)))
  (hU : ∀ a b X, IsZero ((U a).obj X) →
    IsZero ((U a).obj ((U b).obj X)) ∧ IsZero ((U a).obj ((R b).obj X)))

include h

include hR in
theorem isZero_closed_partOn {a : ι} {l : List ι} (ha : a ∈ l) {Z : Finset ι} (haZ : a ∉ Z)
    (X : D) : IsZero ((R a).obj (partOn U R l Z X)) := by
  have ha' : a ∈ l.filter (· ∉ Z) := List.mem_filter.2 ⟨ha, by simpa using haZ⟩
  unfold partOn
  generalize l.filter (· ∉ Z) = l' at ha'
  induction l' with
  | nil => simp at ha'
  | cons b _ ih =>
    obtain rfl | ha' := List.mem_cons.1 ha'
    · exact (h a).2.2 _
    · exact hR a b _ (ih ha')

include hU in
theorem isZero_open_partOn {a : ι} {l : List ι} (ha : a ∈ l) {Z : Finset ι} (haZ : a ∈ Z)
    (X : D) : IsZero ((U a).obj (partOn U R l Z X)) := by
  have ha' : a ∈ l.filter (· ∈ Z) := List.mem_filter.2 ⟨ha, by simpa using haZ⟩
  unfold partOn
  generalize l.filter (· ∈ Z) = l' at ha'
  induction l.filter (· ∉ Z) with
  | cons b _ ih => exact (hU a b _ ih).1
  | nil =>
    induction l' with
    | nil => simp at ha'
    | cons b _ ih =>
      obtain rfl | ha' := List.mem_cons.1 ha'
      · exact (h a).2.1 _
      · exact (hU a b _ (ih ha')).2

omit [DecidableEq ι] in
/-- Powers of `ℓ` kill the maps from an object with support in some open parts and some closed
parts, if they kill the maps to the part of the target there. -/
theorem isTorsionBetween_of_foldr (h' : ∀ a, IsLocalisation (τ' a) (η' a))
    (hJ : ∀ a X, IsZero ((U a).obj X) → IsZero ((J a).obj X)) {m : ℕ} {W W' W'' Y Y' : D}
    {l l' : List ι} (hl : ∀ a ∈ l, IsZero ((R a).obj W)) (hl' : ∀ a ∈ l', IsZero ((U a).obj W))
    (H : IsTorsionBetween ℓ m W W' W''
      (l.foldr (fun a ↦ (U a).obj) (l'.foldr (fun a ↦ (K a).obj) Y))
      (l.foldr (fun a ↦ (U a).obj) (l'.foldr (fun a ↦ (K a).obj) Y'))) :
    IsTorsionBetween ℓ m W W' W'' Y Y' := by
  induction l with
  | cons a l ih =>
    exact ih (fun b hb ↦ hl b (List.mem_cons_of_mem a hb))
      ((h a).isTorsionBetween_of_isZero (hl a List.mem_cons_self) H)
  | nil =>
    induction l' with
    | nil => exact H
    | cons a l' ih =>
      exact ih (fun b hb ↦ hl' b (List.mem_cons_of_mem a hb))
        ((h' a).isTorsionBetween_of_isZero (hJ a W (hl' a List.mem_cons_self)) H)

variable [∀ a, (U a).CommShift ℤ] [∀ a, (U a).IsTriangulated] [∀ a, (R a).CommShift ℤ]
  [∀ a, (R a).IsTriangulated]

include hR hU

/-- The restriction to the closed part of a letter commutes with the extensions by zero. -/
theorem nonempty_closed_partOn_iso {a : ι} {l : List ι} (ha : a ∉ l) (Z : Finset ι) (X : D) :
    Nonempty ((R a).obj (partOn U R l Z X) ≅ partOn U R (a :: l) (insert a Z) X) := by
  rw [partOn_cons_insert ha, partOn]
  induction l.filter (· ∉ Z) with
  | nil => exact ⟨.refl _⟩
  | cons b l ih =>
    obtain ⟨e⟩ := ih
    set Y := l.foldr (fun a ↦ (U a).obj) _
    obtain ⟨δ, hδ⟩ := (h a).1 Y
    have h₁ := (Triangle.isZero₁_iff_isIso₂ _
      ((R a).map_distinguished _ ((U b).map_distinguished _ hδ))).1 (hR a b _ ((h a).2.2 Y))
    obtain ⟨δ', hδ'⟩ := (h a).1 ((U b).obj ((R a).obj Y))
    have h₂ := (Triangle.isZero₁_iff_isIso₂ _ hδ').1 (hU a b _ ((h a).2.1 Y)).1
    exact ⟨@asIso _ _ _ _ _ h₁ ≪≫ (@asIso _ _ _ _ _ h₂).symm ≪≫ (U b).mapIso e⟩

/-- Powers of `ℓ` kill the maps between two objects, if they kill the maps between their parts on
the strata. -/
theorem exists_isTorsionBetween_of_partOn (h' : ∀ a, IsLocalisation (τ' a) (η' a))
    (hJ : ∀ a X, IsZero ((U a).obj X) → IsZero ((J a).obj X)) {l : List ι} (hl : l.Nodup)
    {X X' X'' Y Y' : D} (H : ∀ Z, ∃ m, IsTorsionBetween ℓ m (partOn U R l Z X) (partOn U R l Z X')
      (partOn U R l Z X'') (partOn U K l Z Y) (partOn U K l Z Y')) :
    ∃ m, IsTorsionBetween ℓ m X X' X'' Y Y' := by
  replace H (Z : Finset ι) : ∃ m,
      IsTorsionBetween ℓ m (partOn U R l Z X) (partOn U R l Z X') (partOn U R l Z X'') Y Y' :=
    (H Z).imp fun _ ↦ isTorsionBetween_of_foldr h h' hJ
      (fun _ ha ↦ have ha := List.mem_filter.1 ha
        isZero_closed_partOn h hR ha.1 (by simpa using ha.2) X)
      (fun _ ha ↦ have ha := List.mem_filter.1 ha
        isZero_open_partOn h hU ha.1 (by simpa using ha.2) X)
  induction l with
  | nil => exact H ∅
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    refine ih hl fun Z ↦ ?_
    obtain ⟨m, hm⟩ := H (Z.erase a)
    obtain ⟨m', hm'⟩ := H (insert a Z)
    rw [partOn_cons_erase ha, partOn_cons_erase ha, partOn_cons_erase ha] at hm
    exact ⟨_, (h a).isTorsionBetween_add hm
      (hm'.of_iso (nonempty_closed_partOn_iso h hR hU ha Z X).some.symm
        (nonempty_closed_partOn_iso h hR hU ha Z X').some.symm
          (nonempty_closed_partOn_iso h hR hU ha Z X'').some.symm)⟩

end StatementNotions.WebsterWilliamson
