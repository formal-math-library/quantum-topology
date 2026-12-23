import Canon.Other.Proofs.Lemmas.Knot.Tangle.HoleGluing

/-!
# Classes of glued points under further steps inside the holes

Pairings in the holes of an arc diagram form paths and loops. When further maps of the points
inside the holes join paths, two remaining points share a class exactly when they do so by paths
and these maps, and every loop stays a class of its own.
-/

namespace Canon.ArcCode

open Function Sum Relation

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : Fin d → Type*}

/-- A map of the points inside the holes, on the remaining points. -/
def innerStep (σ : ∀ i, A i → A i) : Remaining l A → Remaining l A :=
  Sum.map (fun a => ⟨a.1, σ a.1 a.2⟩) id

/-- The classes of all points under the pairings, the arcs and the further maps. -/
abbrev gluedClasses (D : ArcCode k l) (e : ∀ i, Equiv.Perm (A i ⊕ Fin (k i)))
    (σs : List (∀ i, A i → A i)) : Setoid (GluePlace k l A) :=
  EqvGen.setoid fun x y => (D.glueArc e x = y ∨ glueSwap x = y) ∨
    ∃ σ ∈ σs, ∃ a, remainingIncl k a = x ∧ remainingIncl k (innerStep σ a) = y

variable (D : ArcCode k l) {e : ∀ i, Equiv.Perm (A i ⊕ Fin (k i))}
  {σs : List (∀ i, A i → A i)}

theorem gluedClasses_of_glueSetoid {x y : GluePlace k l A} (h : D.glueSetoid e x y) :
    D.gluedClasses e σs x y :=
  h.mono fun _ _ h => .inl h

theorem gluedClasses_mono {τs : List (∀ i, A i → A i)} (h : σs ⊆ τs) {x y : GluePlace k l A}
    (hxy : D.gluedClasses e σs x y) : D.gluedClasses e τs x y :=
  hxy.mono fun _ _ h' => h'.imp_right fun ⟨σ, hσ, h'⟩ => ⟨σ, h hσ, h'⟩

variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  (he : ∀ i x, e i (e i x) = x) (hne : ∀ i x, e i x ≠ x)

variable (σs) in
/-- The classes of the remaining points under paths and the further maps. -/
abbrev pathClasses : Setoid (Remaining l A) :=
  EqvGen.setoid fun a b => D.pathPartner he hne a = b ∨ ∃ σ ∈ σs, innerStep σ a = b

theorem glueSetoid_pathPartner (a : Remaining l A) :
    D.glueSetoid e (remainingIncl k a) (remainingIncl k (D.pathPartner he hne a)) :=
  (D.mem_glueClass_iff he).1 (D.pathJoins_pathPartner he hne a).2

/-- One path has two ends. -/
theorem eq_or_eq_pathPartner {a b : Remaining l A}
    (h : D.glueSetoid e (remainingIncl k a) (remainingIncl k b)) :
    b = a ∨ b = D.pathPartner he hne a :=
  (em (b = a)).imp_right fun hba =>
    ((D.pathPartner_eq_iff he hne).2 ⟨Ne.symm hba, (D.mem_glueClass_iff he).2 h⟩).symm

theorem gluedClasses_of_pathClasses {a b : Remaining l A} (h : D.pathClasses σs he hne a b) :
    D.gluedClasses e σs (remainingIncl k a) (remainingIncl k b) := by
  induction h with
  | rel a b h =>
    rcases h with rfl | ⟨σ, hσ, rfl⟩
    · exact D.gluedClasses_of_glueSetoid (D.glueSetoid_pathPartner he hne a)
    · exact .rel _ _ (.inr ⟨σ, hσ, a, rfl, rfl⟩)
  | refl a => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A class is a path or loop, or a class of remaining points. -/
theorem gluedClasses_cases {x y : GluePlace k l A} (h : D.gluedClasses e σs x y) :
    D.glueSetoid e x y ∨ ∃ a b, D.glueSetoid e x (remainingIncl k a) ∧
      D.glueSetoid e y (remainingIncl k b) ∧ D.pathClasses σs he hne a b := by
  induction h with
  | rel x y h =>
    rcases h with h | ⟨σ, hσ, a, rfl, rfl⟩
    · exact .inl (.rel _ _ h)
    · exact .inr ⟨a, _, .refl _, .refl _, .rel _ _ (.inr ⟨σ, hσ, rfl⟩)⟩
  | refl x => exact .inl (.refl _)
  | symm x y _ ih =>
    rcases ih with h | ⟨a, b, ha, hb, hab⟩
    · exact .inl (.symm _ _ h)
    · exact .inr ⟨b, a, hb, ha, .symm _ _ hab⟩
  | trans x y z _ _ ih ih' =>
    rcases ih with h | ⟨a, b, ha, hb, hab⟩
    · rcases ih' with h' | ⟨a', b', ha', hb', hab'⟩
      · exact .inl (.trans _ _ _ h h')
      · exact .inr ⟨a', b', .trans _ _ _ h ha', hb', hab'⟩
    · rcases ih' with h' | ⟨a', b', ha', hb', hab'⟩
      · exact .inr ⟨a, b, ha, .trans _ _ _ (.symm _ _ h') hb, hab⟩
      · refine .inr ⟨a, b', ha, hb', .trans _ _ _ hab (.trans _ _ _ ?_ hab')⟩
        rcases D.eq_or_eq_pathPartner he hne (.trans _ _ _ (.symm _ _ hb) ha') with e' | e'
        · exact e' ▸ .refl _
        · exact e' ▸ .rel _ _ (.inl rfl)

/-- Remaining points share a class exactly when paths and the further maps join them. -/
theorem gluedClasses_remainingIncl_iff {a b : Remaining l A} :
    D.gluedClasses e σs (remainingIncl k a) (remainingIncl k b) ↔
      D.pathClasses σs he hne a b := by
  refine ⟨fun h => ?_, D.gluedClasses_of_pathClasses he hne⟩
  have hend : ∀ {x y}, D.glueSetoid e (remainingIncl k x) (remainingIncl k y) →
      D.pathClasses σs he hne x y := fun {x y} h => by
    rcases D.eq_or_eq_pathPartner he hne h with e' | e'
    · exact e' ▸ .refl _
    · exact e' ▸ .rel _ _ (.inl rfl)
  rcases D.gluedClasses_cases he hne h with h | ⟨a', b', ha, hb, hab⟩
  · exact hend h
  · exact .trans _ _ _ (hend ha) (.trans _ _ _ hab (.symm _ _ (hend hb)))

include he in
/-- A point lies on a path from a remaining point or on a loop. -/
theorem exists_glueSetoid_or_mem_loops (x : GluePlace k l A) :
    (∃ a, D.glueSetoid e x (remainingIncl k a)) ∨ D.glueClass e x ∈ D.loops e := by
  refine (em _).imp_right fun h => ?_
  refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), fun a ha => h ⟨a, ?_⟩⟩
  exact (D.mem_glueClass_iff he).1 ha

include he in
theorem loops_nonempty {C : Finset (GluePlace k l A)} (hC : C ∈ D.loops e) : C.Nonempty := by
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hC).1
  exact ⟨z, (D.mem_glueClass_iff he).2 (.refl _)⟩

include he in
/-- The points of a loop are the class of each of them. -/
theorem mem_loop_iff {C : Finset (GluePlace k l A)} (hC : C ∈ D.loops e) {x y : GluePlace k l A}
    (hx : x ∈ C) : y ∈ C ↔ D.glueSetoid e x y := by
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hC).1
  rw [D.mem_glueClass_iff he] at hx ⊢
  exact ⟨fun h => .trans _ _ _ (.symm _ _ hx) h, fun h => .trans _ _ _ hx h⟩

include he hne in
/-- A loop is a class of its own. -/
theorem glueSetoid_of_mem_loop {C : Finset (GluePlace k l A)} (hC : C ∈ D.loops e)
    {x y : GluePlace k l A} (hx : x ∈ C) (h : D.gluedClasses e σs x y) : D.glueSetoid e x y :=
  (D.gluedClasses_cases he hne h).resolve_right fun ⟨a, _, ha, _⟩ =>
    (Finset.mem_filter.1 hC).2 a ((D.mem_loop_iff he hC hx).2 ha)

include he hne in
/-- A loop shares no class with a remaining point. -/
theorem not_gluedClasses_loop_remainingIncl {C : Finset (GluePlace k l A)} (hC : C ∈ D.loops e)
    {x : GluePlace k l A} (hx : x ∈ C) (a : Remaining l A) :
    ¬ D.gluedClasses e σs x (remainingIncl k a) := fun h =>
  (Finset.mem_filter.1 hC).2 a
    ((D.mem_loop_iff he hC hx).2 (D.glueSetoid_of_mem_loop he hne hC hx h))

end Canon.ArcCode
