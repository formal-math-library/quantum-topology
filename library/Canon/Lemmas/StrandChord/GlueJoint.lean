/-
Moving a factor across the joints of a gluing.
-/
import Canon.Lemmas.StrandChord.GlueSupport

/-!
# Moving a factor across the joints of a gluing

When the lower end of each strand of a family is glued to the upper end of a strand of another
family, a lower factor on the first family may be moved to become an upper factor on the second
one.

## Main definitions

* `StrandChord.Diagram.IsJoint`: the lower end of a strand is glued to the upper end of another.
* `StrandChord.ChordAlgebra.relabel`: the strands are moved along a one-to-one map.

## Main results

* `StrandChord.ChordAlgebra.glue_of_chord`: the gluing of a chord.
* `StrandChord.ChordAlgebra.glue_mul_of_first_turned`: an upper factor on first pieces that are
  turned comes out as a lower factor.
* `StrandChord.ChordAlgebra.glue_mul_relabel_of_isJoint`: a factor moves across the joints.
-/

namespace StrandChord

/-- The lower end of the strand `a` is glued to the upper end of the strand `b`: these are
neighbouring pieces of one glued strand, in this order if both are turned and in the other order
if neither is. -/
structure Diagram.IsJoint {ι κ : Type*} (p : ι → κ × ℕ) (r : ι → Bool) (a b : ι) : Prop where
  /-- The strands are pieces of one glued strand. -/
  fst_eq : (p b).1 = (p a).1
  /-- Both strands are turned or neither is. -/
  turned_eq : r b = r a
  /-- The strands are neighbouring pieces. -/
  snd_eq : if r a then (p b).2 = (p a).2 + 1 else (p a).2 = (p b).2 + 1

namespace ChordAlgebra

open Diagram

variable {R : Type*} [CommRing R] {ι₀ ι κ : Type*} [DecidableEq ι₀] [DecidableEq ι]
  [DecidableEq κ]

/-- Moving the strands along a one-to-one map before a gluing is absorbed by the gluing. -/
theorem glue_relabel {e : ι₀ → ι} (he : Function.Injective e) {p : ι → κ × ℕ}
    (hp : Function.Injective p) (r : ι → Bool) (x : ChordAlgebra R ι₀) :
    glue R p r (glue R (fun i => (e i, 0)) (fun _ => false) x) =
      glue R (fun i => p (e i)) (fun i => r (e i)) x :=
  glue_glue R (fun _ _ h => he (Prod.mk.inj h).1) hp _ _ (fun _ _ h => he (hp h)) (fun _ => rfl)
    (fun _ _ _ h => Or.inl h) (fun _ => (Bool.false_xor _).symm) x

variable (R) in
/-- Moving the strands along a one-to-one map, as a map of algebras. -/
noncomputable def relabel {e : ι → κ} (he : Function.Injective e) :
    ChordAlgebra R ι →ₐ[R] ChordAlgebra R κ :=
  AlgHom.ofLinearMap (glue R (fun i => (e i, 0)) fun _ => false)
    (glue_one (fun _ _ h => he (Prod.mk.inj h).1) _) (glue_relabel_mul he)

/-- The chord between two strands goes to the chord between their images. -/
theorem relabel_of_chord {e : ι → κ} (he : Function.Injective e) {a b : ι} (hab : a ≠ b) :
    relabel R he (of R ι (chord a b)) = of R κ (chord (e a) (e b)) := by
  change glue R (fun i => (e i, 0)) (fun _ => false) (of R ι (chord a b)) = _
  rw [glue_of R fun _ _ h => he (Prod.mk.inj h).1, glueSign_eq_one fun _ _ => rfl, one_smul,
    glue_of_injective_fst he, chords_chord hab, Finset.image_singleton, chord_eq_ofRaw (he.ne hab)]
  rfl

/-- Moving the strands twice is moving them once. -/
theorem relabel_relabel {e : ι₀ → ι} (he : Function.Injective e) {e' : ι → κ}
    (he' : Function.Injective e') (x : ChordAlgebra R ι₀) :
    relabel R he' (relabel R he x) = relabel R (he'.comp he) x :=
  glue_relabel he (fun _ _ h => he' (Prod.mk.inj h).1) _ x

/-- The moved strands carry the end points. -/
theorem relabel_mem_supportedOn {e : ι → κ} (he : Function.Injective e) {S : Set ι}
    {x : ChordAlgebra R ι} (hx : x ∈ supportedOn R S) : relabel R he x ∈ supportedOn R (e '' S) :=
  glue_mem_supportedOn (fun _ _ h => he (Prod.mk.inj h).1) _ hx

/-- The gluing of a chord between two strands, both turned or neither, that are pieces of different
glued strands is the chord between these. -/
theorem glue_of_chord {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool} {i j : ι}
    (h : (p i).1 ≠ (p j).1) (hr : r i = r j) :
    glue R p r (of R ι (chord i j)) = of R κ (chord (p i).1 (p j).1) := by
  have hij : i ≠ j := fun e => h (by rw [e])
  have hne : ((i, 0) : ι × ℕ) ≠ (j, 0) := fun e => hij (Prod.mk.inj e).1
  have hU : Raw.IsValid ({s((i, 0), (j, 0))} : Finset (Sym2 (ι × ℕ))) :=
    Raw.isValid_singleton hne
  have hsame : ∀ x ∈ Raw.points ({s((i, 0), (j, 0))} : Finset (Sym2 (ι × ℕ))),
      ∀ y ∈ Raw.points ({s((i, 0), (j, 0))} : Finset (Sym2 (ι × ℕ))),
        (p x.1).1 = (p y.1).1 → x = y := by
    intro x hx y hy hxy
    rw [Raw.points_singleton, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    all_goals first | rfl | exact absurd hxy h | exact absurd hxy.symm h
  rw [chord_eq_ofRaw hij, chord_eq_ofRaw h, glue_of R hp, glueSign_ofRaw hU,
    glue_ofRaw hU hp r (φ := fun z => ((p z.1).1, z.2)) (fun _ _ => rfl)
      (fun x hx y hy hxy hlt => by rw [hsame x hx y hy hxy] at hlt; exact absurd hlt (lt_irrefl _))
      (fun x hx y hy hxy hlt => by
        rw [hsame x hx y hy (by rw [hxy])] at hlt; exact absurd hlt (lt_irrefl _)),
    Finset.image_singleton, Sym2.map_mk, Raw.points_singleton, Finset.filter_insert,
    Finset.filter_singleton]
  cases hj : r j <;> simp [hr, hj, Finset.card_pair hne]

/-- An upper factor supported on first pieces that are turned comes out of a gluing as a lower
factor. -/
theorem glue_mul_of_first_turned {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {S : Set ι} (hS : ∀ b ∈ S, r b = true ∧ ∀ a, a ≠ b → (p a).1 = (p b).1 → (p b).2 < (p a).2)
    {y : ChordAlgebra R ι} (hy : y ∈ supportedOn R S) (x : ChordAlgebra R ι) :
    glue R p r (y * x) = glue R p r x * glue R p r y := by
  refine glue_mul_of_forall' (fun D hD E _ => ?_) hy (mem_supportedOn_univ x)
  refine glue_of_mul_of_of_above hp r fun a b ha _ hab => ?_
  obtain ⟨h1, h2⟩ := hS a (hD a ha)
  by_cases e : b = a
  · exact Or.inr ⟨e.symm, h1⟩
  · exact Or.inl (h2 b e hab.symm)

/-- **A factor moves across the joints of a gluing.** Let `T` be placed on the strands `e i` or on
the strands `e' i`, where for every `i` the lower end of `e i` is glued to the upper end of `e' i`,
or both are one strand without end point of `x`. Then `T` below `x` on the first family has the
gluing of `T` above `x` on the second one. -/
theorem glue_mul_relabel_of_isJoint {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {e e' : ι₀ → ι} (he : Function.Injective e) (he' : Function.Injective e') {S : Set ι}
    (h : ∀ i, IsJoint p r (e i) (e' i) ∨ e' i = e i ∧ e i ∉ S) (T : ChordAlgebra R ι₀)
    {x : ChordAlgebra R ι} (hx : x ∈ supportedOn R S) :
    glue R p r (x * relabel R he T) = glue R p r (relabel R he' T * x) := by
  have hinl : Function.Injective (Sum.inl : ι → ι ⊕ ι) := Sum.inl_injective
  have hinr : Function.Injective (Sum.inr : ι → ι ⊕ ι) := Sum.inr_injective
  have hinl₀ : Function.Injective fun i : ι₀ => ((Sum.inl i : ι₀ ⊕ ι), 0) :=
    fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1
  have hinr₀ : Function.Injective fun i : ι => ((Sum.inr i : ι₀ ⊕ ι), 0) :=
    fun _ _ h => Sum.inr_injective (Prod.mk.inj h).1
  have hinl₁ : Function.Injective fun i : ι => ((Sum.inl i : ι ⊕ ι), 0) :=
    fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1
  have hinr₁ : Function.Injective fun i : ι => ((Sum.inr i : ι ⊕ ι), 0) :=
    fun _ _ h => Sum.inr_injective (Prod.mk.inj h).1
  let e₁ : ι₀ ⊕ ι → ι ⊕ ι := Sum.elim (fun i => .inl (e' i)) .inr
  let e₂ : ι₀ ⊕ ι → ι ⊕ ι := Sum.elim (fun i => .inr (e i)) .inl
  have he₁ : Function.Injective e₁ :=
    Sum.elim_injective.mpr ⟨hinl.comp he', hinr, fun _ _ => by simp⟩
  have he₂ : Function.Injective e₂ :=
    Sum.elim_injective.mpr ⟨hinr.comp he, hinl, fun _ _ => by simp⟩
  have hp₁ : Function.Injective fun i => ((e₁ i, 0) : (ι ⊕ ι) × ℕ) :=
    fun _ _ h => he₁ (Prod.mk.inj h).1
  have hp₂ : Function.Injective fun i => ((e₂ i, 0) : (ι ⊕ ι) × ℕ) :=
    fun _ _ h => he₂ (Prod.mk.inj h).1
  set T₀ := glue R (fun i : ι₀ => ((Sum.inl i : ι₀ ⊕ ι), 0)) (fun _ => false) T with hT₀
  set x₀ := glue R (fun i : ι => ((Sum.inr i : ι₀ ⊕ ι), 0)) (fun _ => false) x with hx₀
  have hT₀S : T₀ ∈ supportedOn R (Set.range (Sum.inl : ι₀ → ι₀ ⊕ ι)) := by
    refine supportedOn_mono ?_ (glue_mem_supportedOn hinl₀ _ (mem_supportedOn_univ T))
    rintro _ ⟨a, -, rfl⟩
    exact ⟨a, rfl⟩
  have hx₀S : x₀ ∈ supportedOn R ((Sum.inr : ι → ι₀ ⊕ ι) '' S) := by
    refine supportedOn_mono ?_ (glue_mem_supportedOn hinr₀ _ hx)
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩
  have hcomm : Commute x₀ T₀ := by
    refine commute_of_supportedOn_of_disjoint (Set.disjoint_left.mpr ?_) hx₀S hT₀S
    rintro _ ⟨a, -, rfl⟩ ⟨b, hb⟩
    cases hb
  rw [glue_mul_eq_glue_glueDouble hp, glue_mul_eq_glue_glueDouble hp]
  have t₁ : glue R (fun i : ι => ((Sum.inl i : ι ⊕ ι), 0)) (fun _ => false) (relabel R he' T) =
      glue R (fun i => (e₁ i, 0)) (fun _ => false) T₀ := by
    refine (glue_relabel he' hinl₁ _ T).trans ?_
    rw [hT₀, glue_relabel Sum.inl_injective hp₁]
    rfl
  have x₁ : glue R (fun i : ι => ((Sum.inr i : ι ⊕ ι), 0)) (fun _ => false) x =
      glue R (fun i => (e₁ i, 0)) (fun _ => false) x₀ := by
    rw [hx₀, glue_relabel Sum.inr_injective hp₁]
    rfl
  have t₂ : glue R (fun i : ι => ((Sum.inr i : ι ⊕ ι), 0)) (fun _ => false) (relabel R he T) =
      glue R (fun i => (e₂ i, 0)) (fun _ => false) T₀ := by
    refine (glue_relabel he hinr₁ _ T).trans ?_
    rw [hT₀, glue_relabel Sum.inl_injective hp₂]
    rfl
  have x₂ : glue R (fun i : ι => ((Sum.inl i : ι ⊕ ι), 0)) (fun _ => false) x =
      glue R (fun i => (e₂ i, 0)) (fun _ => false) x₀ := by
    rw [hx₀, glue_relabel Sum.inr_injective hp₂]
    rfl
  rw [t₁, x₁, t₂, x₂, ← glue_relabel_mul he₁, ← glue_relabel_mul he₂, hcomm.eq,
    glue_relabel he₁ (glueDouble_injective hp r), glue_relabel he₂ (glueDouble_injective hp r)]
  have hS : T₀ * x₀ ∈ supportedOn R
      (Set.range (Sum.inl : ι₀ → ι₀ ⊕ ι) ∪ (Sum.inr : ι → ι₀ ⊕ ι) '' S) :=
    mul_mem_supportedOn (supportedOn_mono Set.subset_union_left hT₀S)
      (supportedOn_mono Set.subset_union_right hx₀S)
  have hq₁ := (glueDouble_injective hp r).comp he₁
  have hq₂ := (glueDouble_injective hp r).comp he₂
  -- the two places of a strand are neighbours on one glued strand
  have hne : ∀ i, e' i = e i ∨ IsJoint p r (e i) (e' i) := fun i =>
    (h i).symm.imp_left And.left
  have hfst : ∀ a, (glueDouble p r (e₂ a)).1 = (glueDouble p r (e₁ a)).1 := by
    rintro (i | a)
    · rcases hne i with hi | hi
      · exact congrArg (fun s => (p s).1) hi.symm
      · exact hi.fst_eq.symm
    · rfl
  have hsnd : ∀ a, (glueDouble p r (e₂ a)).2 = (glueDouble p r (e₁ a)).2 + 1 ∨
      (glueDouble p r (e₁ a)).2 = (glueDouble p r (e₂ a)).2 + 1 := by
    rintro (i | a)
    · change 2 * (p (e i)).2 + (if r (e i) then 1 else 0) =
          2 * (p (e' i)).2 + (if r (e' i) then 0 else 1) + 1 ∨
        2 * (p (e' i)).2 + (if r (e' i) then 0 else 1) =
          2 * (p (e i)).2 + (if r (e i) then 1 else 0) + 1
      rcases hne i with hi | hi
      · rw [hi]
        split_ifs <;> omega
      · have := hi.snd_eq
        rw [hi.turned_eq]
        split_ifs at this ⊢ <;> omega
    · change 2 * (p a).2 + (if r a then 0 else 1) = 2 * (p a).2 + (if r a then 1 else 0) + 1 ∨
        2 * (p a).2 + (if r a then 1 else 0) = 2 * (p a).2 + (if r a then 0 else 1) + 1
      split_ifs <;> omega
  refine glue_congr_of_mem_supportedOn hq₁ hq₂ (fun a _ => hfst a) ?_ ?_ hS
  · intro a ha b hb hab hlt
    change (glueDouble p r (e₂ a)).2 < (glueDouble p r (e₂ b)).2
    change (glueDouble p r (e₁ a)).1 = (glueDouble p r (e₁ b)).1 at hab
    change (glueDouble p r (e₁ a)).2 < (glueDouble p r (e₁ b)).2 at hlt
    have h₁ : (glueDouble p r (e₂ a)).2 ≠ (glueDouble p r (e₂ b)).2 := fun e => by
      have : a = b := hq₂ (Prod.ext ((hfst a).trans (hab.trans (hfst b).symm)) e)
      rw [this] at hlt
      exact lt_irrefl _ hlt
    have h₂ : (glueDouble p r (e₂ a)).2 ≠ (glueDouble p r (e₁ b)).2 ∨
        (glueDouble p r (e₂ b)).2 ≠ (glueDouble p r (e₁ a)).2 := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      have k₁ : e₂ a = e₁ b :=
        glueDouble_injective hp r (Prod.ext ((hfst a).trans hab) hcon.1)
      have k₂ : e₂ b = e₁ a :=
        glueDouble_injective hp r (Prod.ext ((hfst b).trans hab.symm) hcon.2)
      have key : ∀ i, e' i = e i → e i ∉ S := fun i hi => by
        rcases h i with hj | hj
        · have := hj.snd_eq
          rw [hi] at this
          split_ifs at this <;> omega
        · exact hj.2
      rcases ha with ⟨i, rfl⟩ | ⟨s, hs, rfl⟩ <;> rcases hb with ⟨j, rfl⟩ | ⟨t, ht, rfl⟩
      · cases k₁
      · have m₁ : e i = t := Sum.inr_injective k₁
        have m₂ : t = e' i := Sum.inl_injective k₂
        exact key i (m₁.trans m₂).symm (m₁ ▸ ht)
      · have m₁ : s = e' j := Sum.inl_injective k₁
        have m₂ : e j = s := Sum.inr_injective k₂
        exact key j (m₂.trans m₁).symm (m₂ ▸ hs)
      · cases k₁
    have := hsnd a
    have := hsnd b
    omega
  · rintro (i | a) -
    · rcases hne i with hi | hi
      · exact congrArg r hi.symm
      · exact hi.turned_eq.symm
    · rfl

end ChordAlgebra

end StrandChord
