/-
The sides of the tetrahedra after a bistellar flip.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.Patch

/-!
# The gluing after a bistellar flip

After a flip the sides outside the patch stay, each outer side of the patch becomes the side of a
new tetrahedron with the same names, and the new tetrahedra are glued to each other keeping the
names. This is a pairing of the sides of the new tetrahedra.

## Main definitions

* `SpineCalculus.Flip.Patch.Corresp`: an old side and the side that takes its place.
* `SpineCalculus.Flip.Patch.flipGluing`: the pairing after the flip.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.Flip.Patch

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {P : Finset (Fin 5)}
  (X : Patch T P) (ord : ↥Pᶜ → Perm (Fin 4))

/-- The tetrahedra after the flip. -/
abbrev NewTet : Type :=
  {t : T.Tet // t ∉ Set.range X.tet} ⊕ ↥Pᶜ

/-- An inner side of the patch. -/
def IsInner (x : T.Tet × Fin 4) : Prop :=
  ∃ p q : ↥P, p ≠ q ∧ x = (X.tet p, place p (X.order p) q)

/-- An old side and the side that takes its place after the flip, with the map of vertices. -/
inductive Corresp : T.Tet × Fin 4 → X.NewTet × Fin 4 → Perm (Fin 4) → Prop
  /-- A side outside the patch stays. -/
  | keep (t : {t : T.Tet // t ∉ Set.range X.tet}) (a : Fin 4) : Corresp (t.1, a) (.inl t, a) 1
  /-- An outer side of the patch becomes the side with the same names. -/
  | flip (p : ↥P) (q : ↥Pᶜ) : Corresp (X.tet p, place p (X.order p) q)
      (.inr q, place q (ord q) p) (corr p q (X.order p) (ord q))

/-- An old and a new missed name differ. -/
theorem coe_ne (p : ↥P) (q : ↥Pᶜ) : (p : Fin 5) ≠ q :=
  fun h => mem_compl.1 q.2 (h ▸ p.2)

variable {X ord}

/-- The vertices with two names beside the missed one differ. -/
theorem place_injOn {p v w : Fin 5} {π : Perm (Fin 4)} (hv : v ≠ p) (hw : w ≠ p)
    (h : place p π v = place p π w) : v = w := by
  rw [← name_place π hv, h, name_place π hw]

/-- The map of vertices carries the opposite vertex to the opposite vertex. -/
theorem Corresp.apex {x : T.Tet × Fin 4} {y : X.NewTet × Fin 4} {φ : Perm (Fin 4)}
    (h : X.Corresp ord x y φ) : φ x.2 = y.2 := by
  cases h with
  | keep t a => rfl
  | flip p q => exact corr_place _ _ (coe_ne p q)

/-- A side that has a place after the flip is not inner. -/
theorem Corresp.not_isInner {x : T.Tet × Fin 4} {y : X.NewTet × Fin 4} {φ : Perm (Fin 4)}
    (h : X.Corresp ord x y φ) : ¬ X.IsInner x := by
  rintro ⟨p', q', hne, he⟩
  cases h with
  | keep t a => exact t.2 ⟨p', (congrArg Prod.fst he).symm⟩
  | flip p q =>
    obtain rfl := X.tet_injective (congrArg Prod.fst he)
    exact coe_ne q' q (place_injOn (Subtype.coe_injective.ne hne.symm) (coe_ne p q).symm
      (congrArg Prod.snd he).symm)

/-- A side that is not inner has a place after the flip. -/
theorem exists_corresp {x : T.Tet × Fin 4} (h : ¬ X.IsInner x) :
    ∃ y φ, X.Corresp ord x y φ := by
  obtain ⟨t, a⟩ := x
  by_cases ht : t ∈ Set.range X.tet
  · obtain ⟨p, rfl⟩ := ht
    rw [← place_name (↑p) (X.order p) a] at h ⊢
    by_cases hv : name p (X.order p) a ∈ P
    · exact absurd ⟨p, ⟨_, hv⟩, fun e => name_ne p (X.order p) a (congrArg Subtype.val e).symm,
        rfl⟩ h
    · exact ⟨_, _, .flip p ⟨_, mem_compl.2 hv⟩⟩
  · exact ⟨_, _, .keep ⟨t, ht⟩ a⟩

/-- The place of an old side and the map of vertices are unique. -/
theorem Corresp.right_unique {x : T.Tet × Fin 4} {y y' : X.NewTet × Fin 4} {φ φ' : Perm (Fin 4)}
    (h : X.Corresp ord x y φ) (h' : X.Corresp ord x y' φ') : y = y' ∧ φ = φ' := by
  cases h with
  | keep t a =>
    generalize hx : (t.1, a) = x at h'
    cases h' with
    | keep t' a' =>
      obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 hx
      obtain rfl := Subtype.ext h1
      exact ⟨rfl, rfl⟩
    | flip p q => exact absurd ⟨p, (congrArg Prod.fst hx).symm⟩ t.2
  | flip p q =>
    generalize hx : (X.tet p, place p (X.order p) q) = x at h'
    cases h' with
    | keep t' a' => exact absurd ⟨p, congrArg Prod.fst hx⟩ t'.2
    | flip p' q' =>
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
      obtain rfl := X.tet_injective h1
      obtain rfl : q = q' := Subtype.ext (place_injOn (coe_ne p q).symm (coe_ne p q').symm h2)
      exact ⟨rfl, rfl⟩

/-- The old side of a new side and the map of vertices are unique. -/
theorem Corresp.left_unique {x x' : T.Tet × Fin 4} {y : X.NewTet × Fin 4} {φ φ' : Perm (Fin 4)}
    (h : X.Corresp ord x y φ) (h' : X.Corresp ord x' y φ') : x = x' ∧ φ = φ' := by
  cases h with
  | keep t a => cases h' with | keep => exact ⟨rfl, rfl⟩
  | flip p q =>
    generalize hy : ((Sum.inr q : X.NewTet), place (q : Fin 5) (ord q) p) = y at h'
    cases h' with
    | keep t' a' => exact absurd (congrArg Prod.fst hy) Sum.inr_ne_inl
    | flip p' q' =>
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hy
      obtain rfl := Sum.inr_injective h1
      obtain rfl : p = p' := Subtype.ext (place_injOn (coe_ne p q) (coe_ne p' q) h2)
      exact ⟨rfl, rfl⟩

/-- The neighbour of an inner side is inner. -/
theorem IsInner.neighbour {x : T.Tet × Fin 4} (h : X.IsInner x) :
    X.IsInner (T.neighbourSide x.1 x.2) := by
  obtain ⟨p, q, hne, rfl⟩ := h
  exact ⟨q, p, hne.symm, (X.glue p q hne).1⟩

/-- The neighbour of an outer side is not inner. -/
theorem Corresp.not_isInner_neighbour {x : T.Tet × Fin 4} {y : X.NewTet × Fin 4}
    {φ : Perm (Fin 4)} (h : X.Corresp ord x y φ) :
    ¬ X.IsInner (T.neighbourSide x.1 x.2) := fun hi =>
  h.not_isInner (by simpa [neighbourSide_neighbourSide] using hi.neighbour)

variable (X ord)

/-- The gluing after the flip: new tetrahedra keep the names, all other sides are glued as the
sides whose places they take. -/
inductive GlueTo : X.NewTet × Fin 4 → X.NewTet × Fin 4 → Perm (Fin 4) → Prop
  /-- Two new tetrahedra are glued along their common side. -/
  | inner (q r : ↥Pᶜ) (h : q ≠ r) : GlueTo (.inr q, place q (ord q) r)
      (.inr r, place r (ord r) q) (corr q r (ord q) (ord r))
  /-- Other sides are glued as before. -/
  | outer {x : T.Tet × Fin 4} {y y' : X.NewTet × Fin 4} {φ ψ : Perm (Fin 4)}
      (h : X.Corresp ord x y φ) (h' : X.Corresp ord (T.neighbourSide x.1 x.2) y' ψ) :
      GlueTo y y' (ψ * T.gluingPerm x.1 x.2 * φ⁻¹)

/-- A side between two new tetrahedra is the place of no old side. -/
theorem not_corresp_inner {q r : ↥Pᶜ} (h : q ≠ r) (x : T.Tet × Fin 4) (φ : Perm (Fin 4)) :
    ¬ X.Corresp ord x (.inr q, place q (ord q) r) φ := by
  intro hc
  generalize hy : ((Sum.inr q : X.NewTet), place (q : Fin 5) (ord q) r) = y at hc
  cases hc with
  | keep t a => exact absurd (congrArg Prod.fst hy) Sum.inr_ne_inl
  | flip p q' =>
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hy
    obtain rfl := Sum.inr_injective h1
    exact coe_ne p r (place_injOn (Subtype.coe_injective.ne h.symm) (coe_ne p q) h2).symm

/-- Every side after the flip lies between two new tetrahedra or takes the place of an old one. -/
theorem inner_or_corresp (y : X.NewTet × Fin 4) :
    (∃ q r : ↥Pᶜ, q ≠ r ∧ y = (.inr q, place q (ord q) r)) ∨ ∃ x φ, X.Corresp ord x y φ := by
  obtain ⟨t | q, a⟩ := y
  · exact .inr ⟨_, _, .keep t a⟩
  · rw [← place_name (↑q) (ord q) a]
    by_cases hv : name q (ord q) a ∈ P
    · exact .inr ⟨_, _, .flip ⟨_, hv⟩ q⟩
    · exact .inl ⟨q, ⟨_, mem_compl.2 hv⟩,
        fun e => name_ne q (ord q) a (congrArg Subtype.val e).symm, rfl⟩

/-- Every side after the flip is glued. -/
theorem exists_glueTo (y : X.NewTet × Fin 4) : ∃ r : (X.NewTet × Fin 4) × Perm (Fin 4),
    X.GlueTo ord y r.1 r.2 := by
  obtain ⟨q, r, h, rfl⟩ | ⟨x, φ, h⟩ := X.inner_or_corresp ord y
  · exact ⟨(_, _), .inner q r h⟩
  · obtain ⟨y', ψ, h'⟩ := exists_corresp (ord := ord) h.not_isInner_neighbour
    exact ⟨(_, _), .outer h h'⟩

variable {X ord}

/-- The gluing after the flip is mutual. -/
theorem GlueTo.symm {y y' : X.NewTet × Fin 4} {ρ : Perm (Fin 4)} (h : X.GlueTo ord y y' ρ) :
    X.GlueTo ord y' y ρ⁻¹ := by
  cases h with
  | inner q r h => exact corr_symm (q : Fin 5) r _ _ ▸ .inner r q h.symm
  | @outer x _ _ φ ψ h h' =>
    have hx := T.neighbourSide_neighbourSide x.1 x.2
    have := GlueTo.outer (ord := ord) h' (show X.Corresp ord _ _ φ by rw [hx]; exact h)
    rw [gluingPerm_neighbourSide] at this
    rw [show (ψ * T.gluingPerm x.1 x.2 * φ⁻¹)⁻¹ = φ * (T.gluingPerm x.1 x.2).symm * ψ⁻¹ by
      rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc]; rfl]
    exact this

/-- The gluing after the flip is a function of the side. -/
theorem GlueTo.unique {y y₁ y₂ : X.NewTet × Fin 4} {ρ₁ ρ₂ : Perm (Fin 4)}
    (h₁ : X.GlueTo ord y y₁ ρ₁) (h₂ : X.GlueTo ord y y₂ ρ₂) : y₁ = y₂ ∧ ρ₁ = ρ₂ := by
  cases h₁ with
  | inner q r h =>
    generalize hy : ((Sum.inr q : X.NewTet), place (q : Fin 5) (ord q) r) = y at h₂
    cases h₂ with
    | inner q' r' h' =>
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hy
      obtain rfl := Sum.inr_injective e1
      obtain rfl : r = r' := Subtype.ext
        (place_injOn (Subtype.coe_injective.ne h.symm) (Subtype.coe_injective.ne h'.symm) e2)
      exact ⟨rfl, rfl⟩
    | outer h' _ => subst hy; exact absurd h' (X.not_corresp_inner ord h _ _)
  | outer h h' =>
    cases h₂ with
    | inner q r hne => exact absurd h (X.not_corresp_inner ord hne _ _)
    | outer g g' =>
      obtain ⟨rfl, rfl⟩ := h.left_unique g
      obtain ⟨rfl, rfl⟩ := h'.right_unique g'
      exact ⟨rfl, rfl⟩

/-- No side is glued to itself after the flip. -/
theorem GlueTo.ne {y y' : X.NewTet × Fin 4} {ρ : Perm (Fin 4)} (h : X.GlueTo ord y y' ρ) :
    y' ≠ y := by
  cases h with
  | inner q r h => exact fun e => h (Sum.inr_injective (congrArg Prod.fst e)).symm
  | @outer x _ _ φ ψ h h' =>
    rintro rfl
    exact T.neighbourSide_ne x.1 x.2 (h.left_unique h').1.symm

/-- The gluing after the flip carries opposite vertex to opposite vertex. -/
theorem GlueTo.apex {y y' : X.NewTet × Fin 4} {ρ : Perm (Fin 4)} (h : X.GlueTo ord y y' ρ) :
    ρ y.2 = y'.2 := by
  cases h with
  | inner q r h => exact corr_place _ _ (Subtype.coe_injective.ne h)
  | @outer x _ _ φ ψ h h' =>
    rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq.2 h.apex.symm, gluingPerm_apply_self,
      h'.apex]

variable (X ord)

/-- The side glued to a side after the flip, with the map of vertices. -/
def partnerData (y : X.NewTet × Fin 4) : (X.NewTet × Fin 4) × Perm (Fin 4) :=
  (X.exists_glueTo ord y).choose

/-- The chosen gluing is the gluing. -/
theorem glueTo_partnerData (y : X.NewTet × Fin 4) :
    X.GlueTo ord y (X.partnerData ord y).1 (X.partnerData ord y).2 :=
  (X.exists_glueTo ord y).choose_spec

/-- The pairing of the sides after the flip. -/
def flipGluing : TetrahedralGluing X.NewTet where
  partner y := (X.partnerData ord y).1
  vertexMap y := (X.partnerData ord y).2
  partner_partner y :=
    ((X.glueTo_partnerData ord _).unique (X.glueTo_partnerData ord y).symm).1
  partner_ne y := (X.glueTo_partnerData ord y).ne
  vertexMap_self y := (X.glueTo_partnerData ord y).apex
  vertexMap_partner y :=
    ((X.glueTo_partnerData ord _).unique (X.glueTo_partnerData ord y).symm).2

/-- The pairing after the flip, read at a glued side. -/
theorem flipGluing_eq {y y' : X.NewTet × Fin 4} {ρ : Perm (Fin 4)} (h : X.GlueTo ord y y' ρ) :
    (X.flipGluing ord).partner y = y' ∧ (X.flipGluing ord).vertexMap y = ρ :=
  (X.glueTo_partnerData ord y).unique h

end SpineCalculus.Flip.Patch

end
