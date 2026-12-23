/-
The determinant of the exact sequence of a glued pair of spaces.
-/
import Canon.Lemmas.RefinedNotions.DeterminantSequence.Volume
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.StatementNotions.OpenModuli.SurfaceChains

/-!
# The determinant of the exact sequence of a glued pair of spaces

A pair of spaces `(Z, C)` glued from `(S, A)` and a later piece `(T, B)` has the exact sequence
`0 → H⁰(S, A) → H⁰(Z, C) → H⁰(T, B) → H¹(S, A) → H¹(Z, C) → H¹(T, B) → 0`.  Its determinant is an
isomorphism of the determinant lines.  The isomorphism by which sections over glued surfaces are
multiplied is this one, at all bases and not at adapted bases alone.

## Main definitions

* `RefinedNotions.DeterminantSequence.extend`, `restrict`, `connect`: the maps of the sequence.
* `RefinedNotions.DeterminantSequence.IsDeterminant`: the isomorphism of lines that it gives.

## Main statements

* `RefinedNotions.DeterminantSequence.injective_extend`, `exact_extend_restrict`,
  `exact_restrict_connect`, `exact_connect_extend`, `surjective_restrict`: the sequence is exact.
* `RefinedNotions.DeterminantSequence.isGluing_iff`: an isomorphism of lines is the gluing if and only
  if it is the determinant of the sequence.
* `RefinedNotions.DeterminantSequence.isDeterminant_composite`, `isDeterminant_union`: so are the
  isomorphisms for composites and disjoint unions of surfaces.
-/

open AlgebraicTopology Function Module Set StatementNotions.OpenModuli
open scoped TensorProduct

universe u v

noncomputable section

namespace RefinedNotions.DeterminantSequence

variable {S T Z : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z] {A : Set S}
  {B : Set T} {C : Set Z} {f : C(S, Z)} {g : C(T, Z)}

omit [TopologicalSpace T] in
theorem mapsTo_union (C : Set Z) (g : T → Z) : MapsTo (ContinuousMap.id Z) C (C ∪ range g) :=
  fun _ => .inl

/-- The classes of `(S, A)`, extended by zero to `(Z, C)`. -/
def extend (h : IsPairGluing A B C f g) {n : ℕ} (hn : n < 2) :
    relativeCohomology ℤ S ℤ A n →ₗ[ℤ] relativeCohomology ℤ Z ℤ C n :=
  relativeCohomology.map ℤ ℤ n (.id Z) (mapsTo_union C g) ∘ₗ
    (LinearEquiv.ofBijective _ (h.bijective_map_left n hn)).symm.toLinearMap

/-- The classes of `(Z, C)`, restricted to `(T, B)`. -/
def restrict (h : IsPairGluing A B C f g) (n : ℕ) :
    relativeCohomology ℤ Z ℤ C n →ₗ[ℤ] relativeCohomology ℤ T ℤ B n :=
  relativeCohomology.map ℤ ℤ n g h.mapsTo_right

/-- The connecting map of the exact sequence of a glued pair of spaces. -/
def connect (h : IsPairGluing A B C f g) :
    relativeCohomology ℤ T ℤ B 0 →ₗ[ℤ] relativeCohomology ℤ S ℤ A 1 :=
  relativeCohomology.map ℤ ℤ 1 f h.mapsTo_left ∘ₗ
    relativeCohomology.connecting ℤ ℤ (C ∪ range g) (Subtype.val ⁻¹' C) 0 ∘ₗ
      (LinearEquiv.ofBijective _ (h.bijective_map_toUnion 0 two_pos)).symm.toLinearMap

theorem isExtension_iff (h : IsPairGluing A B C f g) {n : ℕ} (hn : n < 2)
    {x : relativeCohomology ℤ S ℤ A n} {z : relativeCohomology ℤ Z ℤ C n} :
    IsExtension f g x z ↔ extend h hn x = z := by
  constructor
  · rintro ⟨_, w, rfl, rfl⟩
    exact congrArg _ (LinearEquiv.ofBijective_symm_apply_apply _ _)
  · rintro rfl
    exact ⟨h.mapsTo_left, _, LinearEquiv.apply_symm_apply
      (LinearEquiv.ofBijective _ (h.bijective_map_left n hn)) x, rfl⟩

theorem isRestriction_iff (h : IsPairGluing A B C f g) {n : ℕ} {z : relativeCohomology ℤ Z ℤ C n}
    {y : relativeCohomology ℤ T ℤ B n} : IsRestriction g z y ↔ restrict h n z = y :=
  ⟨fun ⟨_, hz⟩ => hz, fun hz => ⟨h.mapsTo_right, hz⟩⟩

theorem connect_map (h : IsPairGluing A B C f g)
    (w : relativeCohomology ℤ ↥(C ∪ range g) ℤ (Subtype.val ⁻¹' C) 0) :
    connect h (relativeCohomology.map ℤ ℤ 0 (toUnion C g) h.mapsTo_toUnion w) =
      relativeCohomology.map ℤ ℤ 1 f h.mapsTo_left (relativeCohomology.connecting ℤ ℤ _ _ 0 w) := by
  have e : (LinearEquiv.ofBijective _ (h.bijective_map_toUnion 0 two_pos)).symm
      (relativeCohomology.map ℤ ℤ 0 (toUnion C g) h.mapsTo_toUnion w) = w :=
    LinearEquiv.ofBijective_symm_apply_apply _ _
  rw [connect, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, e]

theorem isConnecting_iff (h : IsPairGluing A B C f g) {y : relativeCohomology ℤ T ℤ B 0}
    {x : relativeCohomology ℤ S ℤ A 1} : IsConnecting f g C y x ↔ connect h y = x := by
  obtain ⟨w, rfl⟩ := (h.bijective_map_toUnion 0 two_pos).2 y
  rw [connect_map]
  constructor
  · rintro ⟨g', _, _, w', hg, hw, rfl⟩
    obtain rfl : g' = toUnion C g := ContinuousMap.ext fun y => Subtype.ext (hg y)
    rw [(h.bijective_map_toUnion 0 two_pos).1 hw]
  · rintro rfl
    exact ⟨toUnion C g, h.mapsTo_left, h.mapsTo_toUnion, w, fun _ => rfl, rfl, rfl⟩

section Exact

variable (h : IsPairGluing A B C f g)

theorem injective_extend : Injective (extend h two_pos) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨_, w, rfl, hw⟩ := (isExtension_iff h two_pos).2 hx
  have : w = 0 := (relH0Equiv _).map_eq_zero_iff.1 (Subtype.ext (Subtype.ext (funext fun z =>
    congrArg (fun c : relFunctions C => c.1 z) ((relH0Equiv_map w).symm.trans
      (congrArg (fun c => (relH0Equiv C c).1) hw)))))
  rw [this, map_zero]

theorem exact_extend_restrict {n : ℕ} (hn : n < 2) : Exact (extend h hn) (restrict h n) := by
  intro z
  constructor
  · intro hz
    have hz : relativeCohomology.map ℤ ℤ n g h.mapsTo_right z = 0 := hz
    rw [← h.map_toUnion_map,
      ← map_zero (relativeCohomology.map ℤ ℤ n (toUnion C g) h.mapsTo_toUnion)] at hz
    obtain ⟨w, hw⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero ℤ ℤ n _ _ z
      ((h.bijective_map_toUnion n hn).1 hz)
    exact ⟨_, (isExtension_iff h hn).1 ⟨h.mapsTo_left, w, rfl, hw⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨_, w, rfl, rfl⟩ := (isExtension_iff h hn).2 hx
    exact (h.map_toUnion_map n _).symm.trans ((congrArg _
      (relativeCohomology.map_restrict_map_id ℤ ℤ n _ _ w)).trans (map_zero _))

theorem exact_restrict_connect : Exact (restrict h 0) (connect h) := by
  intro y
  constructor
  · intro hy
    obtain ⟨w, rfl⟩ := (h.bijective_map_toUnion 0 two_pos).2 y
    rw [connect_map] at hy
    obtain ⟨z, rfl⟩ := relativeCohomology.exists_map_restrict_eq_of_connecting_eq_zero ℤ ℤ 0
      subset_union_left (mapsTo_preimage _ _) w
      ((h.bijective_map_left 1 one_lt_two).1 (hy.trans (map_zero _).symm))
    exact ⟨z, (h.map_toUnion_map 0 z).symm⟩
  · rintro ⟨z, rfl⟩
    refine (congrArg (connect h) (h.map_toUnion_map 0 z).symm).trans ((connect_map h _).trans ?_)
    exact (congrArg _ (relativeCohomology.connecting_map_restrict ℤ ℤ 0 _ z)).trans (map_zero _)

theorem exact_connect_extend : Exact (connect h) (extend h one_lt_two) := by
  intro x
  constructor
  · intro hx
    obtain ⟨_, w, rfl, hw⟩ := (isExtension_iff h one_lt_two).2 hx
    obtain ⟨v, rfl⟩ := relativeCohomology.exists_connecting_eq_of_map_id_eq_zero ℤ ℤ 0 _ w hw
    exact ⟨_, connect_map h v⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨w, rfl⟩ := (h.bijective_map_toUnion 0 two_pos).2 y
    rw [connect_map]
    exact (isExtension_iff h one_lt_two).1 ⟨h.mapsTo_left, _, rfl,
      relativeCohomology.map_id_connecting ℤ ℤ 0 _ w⟩

theorem surjective_restrict : Surjective (restrict h 1) := by
  intro y
  obtain ⟨c, hc⟩ := Submodule.mkQ_surjective _ (relH1Equiv B y)
  obtain ⟨c, rfl⟩ := h.isShortExact.surjective₁ c
  obtain ⟨z, hz⟩ := (relH1Equiv C).surjective (Submodule.mkQ _ c)
  exact ⟨z, (relH1Equiv B).injective ((relH1Equiv_map hz.symm).symm.trans hc)⟩

end Exact

section Lines

variable {K : Type v} [CommRing K] {d : ℤ}

/-- The isomorphism `φ` of determinant lines is the power `d` of the one that the exact sequence
gives.  The coordinate of a product is the product of the coordinates, up to a sign, at all bases
whose volume elements correspond under the determinant of the sequence. -/
def IsDeterminant (h : IsPairGluing A B C f g)
    (φ : surfaceLine K d B ⊗[K] surfaceLine K d A ≃ₗ[K] surfaceLine K d C) : Prop :=
  ∀ p q r t e x₀ x₁ y₀ y₁ z₀ z₁,
    Corresponds (p := p) (q := q) (r := r) (t := t) (e := e) (extend h two_pos) (restrict h 0)
      (connect h) (extend h one_lt_two) (restrict h 1) x₀ z₀ y₀ x₁ z₁ y₁ →
    ∀ s s' a a' a'', surfaceLine.IsRelative s a → surfaceLine.IsRelative s' a' →
      surfaceLine.IsRelative (φ (s' ⊗ₜ s)) a'' →
        a''.1 _ _ z₀ z₁ = (d * (t * (q + e))).negOnePow • (a'.1 _ _ y₀ y₁ * a.1 _ _ x₀ x₁)

/-- The isomorphism by which sections are multiplied is the determinant of the exact sequence. -/
theorem isGluing_iff (h : IsPairGluing A B C f g)
    {φ : surfaceLine K d B ⊗[K] surfaceLine K d A ≃ₗ[K] surfaceLine K d C}
    (a : DetCohomology.Res (relCoboundary A)) (b : DetCohomology.Res (relCoboundary B))
    (c : DetCohomology.Res (relCoboundary C)) :
    surfaceLine.IsGluing f g φ ↔ IsDeterminant h φ := by
  constructor
  · intro hφ p q r t e x₀ x₁ y₀ y₁ z₀ z₁ H s s' a₁ a₂ a₃ h₁ h₂ h₃
    obtain ⟨p', q', r', t', e', u₀, u₁, v₀, v₁, w₀, w₁, hx⟩ := h.exists_isAdapted a b c
    obtain rfl := Fin.equiv_iff_eq.1 ⟨x₀.indexEquiv u₀⟩
    obtain rfl := Fin.equiv_iff_eq.1 ⟨y₁.indexEquiv v₁⟩
    obtain rfl := Nat.add_left_cancel (Fin.equiv_iff_eq.1 ⟨z₀.indexEquiv w₀⟩)
    obtain rfl := Nat.add_right_cancel (Fin.equiv_iff_eq.1 ⟨z₁.indexEquiv w₁⟩)
    obtain rfl := Nat.add_right_cancel (Fin.equiv_iff_eq.1 ⟨y₀.indexEquiv v₀⟩)
    have key := hφ _ _ _ _ _ _ _ _ _ _ _ hx s s' a₁ a₂ a₃ h₁ h₂ h₃
    obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := hx
    refine linePower.apply_eq_smul_mul ?_ key
    exact H.unit_det_eq_of_adapted (exact_extend_restrict h two_pos).apply_apply_eq_zero
      (exact_restrict_connect h).apply_apply_eq_zero (exact_connect_extend h).apply_apply_eq_zero
      (exact_extend_restrict h one_lt_two).apply_apply_eq_zero
      (fun k => (isExtension_iff h two_pos).1 (k₁ k)) (fun k => (isRestriction_iff h).1 (k₂ k))
      (fun k => (isConnecting_iff h).1 (k₃ k)) (fun k => (isExtension_iff h one_lt_two).1 (k₄ k))
      fun k => (isRestriction_iff h).1 (k₅ k)
  · intro H p q r t e x₀ x₁ y₀ y₁ z₀ z₁ ⟨k₁, k₂, k₃, k₄, k₅⟩
    exact H p q r t e x₀ x₁ y₀ y₁ z₀ z₁ (corresponds_of_adapted
      (fun k => (isExtension_iff h two_pos).1 (k₁ k)) (fun k => (isRestriction_iff h).1 (k₂ k))
      (fun k => (isConnecting_iff h).1 (k₃ k)) (fun k => (isExtension_iff h one_lt_two).1 (k₄ k))
      fun k => (isRestriction_iff h).1 (k₅ k))

end Lines

section Surfaces

variable {L K : Type u} [CommRing K] {d : ℤ} {n : ℕ}

variable (K d) in
/-- The line of a composite surface is that of its pieces by the determinant of the sequence. -/
theorem isDeterminant_composite {α β γ : OpenBoundary L} {X : OpenClosedFamily α.1 β.1 n}
    {Y : OpenClosedFamily β.1 γ.1 n} {Z : OpenClosedFamily α.1 γ.1 n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    (h : OpenClosedFamily.IsComposite X Y Z i j) :
    IsDeterminant (OpenClosedFamily.isComposite_toOpen_iff.2 h).isPairGluing (h.lineEquiv K d) :=
  (isGluing_iff _ X.nonempty_res.some Y.nonempty_res.some Z.nonempty_res.some).1
    (h.existsUnique_isGluing K d).choose_spec.1

variable (K d) in
/-- The line of a disjoint union is that of its parts by the determinant of the sequence. -/
theorem isDeterminant_union {α α' β β' : OpenBoundary L} {X : OpenClosedFamily α.1 α'.1 n}
    {Y : OpenClosedFamily β.1 β'.1 n} {Z : OpenClosedFamily (α.union β).1 (α'.union β').1 n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    (h : OpenClosedFamily.IsUnion X Y Z i j) :
    IsDeterminant (OpenClosedFamily.isUnion_toOpen_iff.2 h).isPairGluing (h.lineEquiv K d) :=
  (isGluing_iff _ Y.nonempty_res.some X.nonempty_res.some Z.nonempty_res.some).1
    (h.existsUnique_isGluing K d).choose_spec.1

end Surfaces

end RefinedNotions.DeterminantSequence

end
