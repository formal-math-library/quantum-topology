import Canon.Lemmas.NormalSurfaces.SeifertClass.Relators
import Canon.Published3.Seifert.Group

/-!
# The groups of Seifert fibre spaces and of their bases

The proofs about normal surfaces present the orbifold fundamental group of a closed surface with
cone points and the fundamental group of a Seifert fibre space on generators in a sum of finite
types. The official presentations have generators with names. The generators correspond, the long
relators and the relators of the bases are the same words, and the groups are isomorphic; the
isomorphisms respect the orientation characters and the projections onto the groups of the bases.

## Main definitions

* `Published3.Links.SeifertPresentation.generatorEquiv`: the correspondence of the generators.
* `Published3.Links.SeifertPresentation.orbifoldGroupEquiv`,
  `Published3.Links.SeifertPresentation.seifertGroupEquiv`: the isomorphisms.
-/

noncomputable section

namespace Published3.Links.SeifertPresentation

open NormalSurfaces Seifert

/-- The generators of the proofs and the official generators: the first generator of a handle is
`u_j`, the second one `v_j`, and the generator of a crosscap is `v_j`. -/
def generatorEquiv (g r : ℕ) : (ε : Bool) → SeifertClass.Gen ε g r ≃ Generator g r ε
  | true =>
    { toFun := fun x => match x with
        | Sum.inl i => .a i
        | Sum.inr (j, false) => .u j
        | Sum.inr (j, true) => .v j
      invFun := fun x => match x with
        | .a i => Sum.inl i
        | .u j => Sum.inr (j, false)
        | .v j => Sum.inr (j, true)
      left_inv := by rintro (i | ⟨j, _ | _⟩) <;> rfl
      right_inv := by rintro (i | j | j) <;> rfl }
  | false =>
    { toFun := fun x => match x with
        | Sum.inl i => .a i
        | Sum.inr (j, ()) => .v j
      invFun := fun x => match x with
        | .a i => Sum.inl i
        | .v j => Sum.inr (j, ())
      left_inv := by rintro (i | ⟨j, _⟩) <;> rfl
      right_inv := by rintro (i | j) <;> rfl }

variable {ε : Bool} {g r : ℕ}

/-- The generator of a cone point is the official one. -/
theorem generatorEquiv_cone (i : Fin r) :
    generatorEquiv g r ε (SeifertClass.cone i) = .a i := by
  cases ε <;> rfl

/-- **Signs of the generators.** Corresponding generators have the same sign. -/
theorem sign_generatorEquiv (x : SeifertClass.Gen ε g r) :
    (generatorEquiv g r ε x).sign = SeifertClass.baseSign x := by
  cases ε
  · rcases x with i | ⟨j, _⟩ <;> rfl
  · rcases x with i | ⟨j, _ | _⟩ <;> rfl

/-- **The long relator.** The relator of the base with its cone points is the official one. -/
theorem map_baseWord : FreeGroup.map (generatorEquiv g r ε) (SeifertClass.baseWord ε g r) =
    orbifoldWord g r ε := by
  cases ε <;>
    simp [SeifertClass.baseWord, SeifertClass.surfaceWord, orbifoldWord, map_list_prod,
      List.ofFn_eq_map, Function.comp_def, generatorEquiv_cone] <;> rfl

/-- **Relators of the base.** The relators of the orbifold group are the official ones. -/
theorem image_orbifoldRels (α : Fin r → ℕ) :
    FreeGroup.map (generatorEquiv g r ε) '' SeifertClass.orbifoldRels ε g α =
      orbifoldRelators ε g α := by
  rw [SeifertClass.orbifoldRels, Set.image_insert_eq, map_baseWord, orbifoldRelators,
    ← Set.range_comp]
  refine congrArg _ (congrArg _ (funext fun i => ?_))
  simp [SeifertClass.coneWord, generatorEquiv_cone]

/-- Two presentations with corresponding generators give isomorphic groups when the relators have
the same normal closure. -/
def presentedGroupCongr {A B : Type*} (e : A ≃ B) {R : Set (FreeGroup A)} {R' : Set (FreeGroup B)}
    (h : Subgroup.normalClosure (FreeGroup.map e '' R) = Subgroup.normalClosure R') :
    PresentedGroup R ≃* PresentedGroup R' :=
  QuotientGroup.congr _ _ (FreeGroup.freeGroupCongr e) <|
    (Subgroup.map_normalClosure _ _ (FreeGroup.freeGroupCongr e).surjective).trans h

/-- The isomorphism sends generators to the corresponding generators. -/
theorem presentedGroupCongr_of {A B : Type*} (e : A ≃ B) {R : Set (FreeGroup A)}
    {R' : Set (FreeGroup B)}
    (h : Subgroup.normalClosure (FreeGroup.map e '' R) = Subgroup.normalClosure R') (x : A) :
    presentedGroupCongr e h (PresentedGroup.of x) = PresentedGroup.of (e x) :=
  congrArg (PresentedGroup.mk R') (FreeGroup.map.of (f := e))

/-- **The orbifold group.** The orbifold group of the proofs is isomorphic to the official one. -/
def orbifoldGroupEquiv (ε : Bool) (g : ℕ) (α : Fin r → ℕ) :
    SeifertClass.OrbifoldGroup ε g α ≃* OrbifoldGroup ε g α :=
  presentedGroupCongr (generatorEquiv g r ε) (congrArg _ (image_orbifoldRels α))

/-- The isomorphism of the orbifold groups sends generators to the corresponding generators. -/
@[simp]
theorem orbifoldGroupEquiv_of (α : Fin r → ℕ) (x : SeifertClass.Gen ε g r) :
    orbifoldGroupEquiv ε g α (PresentedGroup.of x) = PresentedGroup.of (generatorEquiv g r ε x) :=
  presentedGroupCongr_of _ _ x

/-- **The orientation character.** The isomorphism of the orbifold groups respects the orientation
characters. -/
theorem orientationCharacter_orbifoldGroupEquiv (α : Fin r → ℕ)
    (x : SeifertClass.OrbifoldGroup ε g α) :
    orientationCharacter α (orbifoldGroupEquiv ε g α x) = SeifertClass.orbifoldSign ε g α x := by
  refine DFunLike.congr_fun (PresentedGroup.ext (φ := (orientationCharacter α).comp
    (orbifoldGroupEquiv ε g α).toMonoidHom) (ψ := SeifertClass.orbifoldSign ε g α) fun y => ?_) x
  rw [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, orbifoldGroupEquiv_of,
    orientationCharacter, SeifertClass.orbifoldSign, PresentedGroup.toGroup.of,
    PresentedGroup.toGroup.of, sign_generatorEquiv]

/-- An element of a group conjugates `h` to `h` or to `h⁻¹` when its inverse does. -/
private theorem inv_mul_mul_eq {G : Type*} [Group G] {x h : G} {s : ℤˣ}
    (e : x * h * x⁻¹ = h ^ (s : ℤ)) : x⁻¹ * h * x = h ^ (s : ℤ) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [Units.val_one, zpow_one] at e ⊢
    nth_rw 1 [← e]
    simp [mul_assoc]
  · rw [Units.val_neg, Units.val_one, zpow_neg_one] at e ⊢
    have e' : x * h⁻¹ * x⁻¹ = h := inv_injective (by simpa [mul_assoc] using e)
    nth_rw 1 [← e']
    simp [mul_assoc]

/-- In a normal subgroup lies the relation that `x` conjugates `h` to `h ^ s`, for a sign `s`,
exactly when the one for the inverse of `x` does. -/
theorem conj_mem_iff {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (x h : G) (s : ℤˣ) :
    x * h * x⁻¹ * h ^ (-(s : ℤ)) ∈ N ↔ x⁻¹ * h * x * h ^ (-(s : ℤ)) ∈ N := by
  have key : ∀ X H : G ⧸ N, X * H * X⁻¹ * H ^ (-(s : ℤ)) = 1 ↔
      X⁻¹ * H * X * H ^ (-(s : ℤ)) = 1 := fun X H => by
    rw [zpow_neg, mul_inv_eq_one, mul_inv_eq_one]
    refine ⟨inv_mul_mul_eq, fun e => ?_⟩
    have := inv_mul_mul_eq (x := X⁻¹) (h := H) (s := s) (by rwa [inv_inv])
    rwa [inv_inv] at this
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.eq_one_iff]
  exact key x h

/-- **Relators of the manifold.** The relators of the group of a Seifert fibre space and the
official ones have the same normal closure. -/
theorem normalClosure_image_seifertRels (α : Fin r → ℕ) (β : Fin r → ℤ) (b : ℤ) :
    Subgroup.normalClosure (FreeGroup.map (Equiv.optionCongr (generatorEquiv g r ε)) ''
        SeifertClass.seifertRels ε g α β b) =
      Subgroup.normalClosure (seifertRelators ε g b fun i => (α i, β i)) := by
  set e := FreeGroup.map (Equiv.optionCongr (generatorEquiv g r ε))
  have hlift : ∀ W : FreeGroup (SeifertClass.Gen ε g r), e (SeifertClass.liftWord W) =
      FreeGroup.map some (FreeGroup.map (generatorEquiv g r ε) W) := fun W => by
    rw [SeifertClass.liftWord, FreeGroup.map.comp, FreeGroup.map.comp]
    rfl
  have hh : e SeifertClass.fibreGen = FreeGroup.of none := FreeGroup.map.of
  have hx : ∀ x, e (FreeGroup.of (some x)) = FreeGroup.of (some (generatorEquiv g r ε x)) :=
    fun x => FreeGroup.map.of
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) (Subgroup.normalClosure_le_normal ?_)
  · rintro _ ⟨w, ⟨x, rfl⟩ | rfl | ⟨i, rfl⟩, rfl⟩
    · simp only [map_mul, map_inv, map_zpow, hh, hx]
      rw [SetLike.mem_coe, conj_mem_iff, ← sign_generatorEquiv]
      exact Subgroup.subset_normalClosure (.inr (.inl ⟨_, rfl⟩))
    · rw [map_mul, map_zpow, hh, hlift, map_baseWord]
      exact Subgroup.subset_normalClosure (.inl rfl)
    · rw [map_mul, map_zpow, hh, hlift]
      refine Subgroup.subset_normalClosure (.inr (.inr ⟨i, ?_⟩))
      simp [SeifertClass.coneWord, generatorEquiv_cone]
  · rintro _ (rfl | ⟨x, rfl⟩ | ⟨i, rfl⟩)
    · refine Subgroup.subset_normalClosure ⟨_, .inr (.inl rfl), ?_⟩
      rw [map_mul, map_zpow, hh, hlift, map_baseWord]
    · obtain ⟨y, rfl⟩ := (generatorEquiv g r ε).surjective x
      rw [SetLike.mem_coe, ← conj_mem_iff]
      refine Subgroup.subset_normalClosure ⟨_, .inl ⟨y, rfl⟩, ?_⟩
      simp only [map_mul, map_inv, map_zpow, hh, hx, sign_generatorEquiv]
    · refine Subgroup.subset_normalClosure ⟨_, .inr (.inr ⟨i, rfl⟩), ?_⟩
      rw [map_mul, map_zpow, hh, hlift]
      simp [SeifertClass.coneWord, generatorEquiv_cone]

/-- **The group of a Seifert fibre space.** The group of the proofs is isomorphic to the official
one. -/
def seifertGroupEquiv (ε : Bool) (g : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ) (b : ℤ) :
    SeifertClass.SeifertGroup ε g α β b ≃* SeifertGroup ε g b fun i => (α i, β i) :=
  presentedGroupCongr (Equiv.optionCongr (generatorEquiv g r ε))
    (normalClosure_image_seifertRels α β b)

/-- The isomorphism of the groups of Seifert fibre spaces sends the fibre to the fibre and the other
generators to the corresponding generators. -/
@[simp]
theorem seifertGroupEquiv_of (α : Fin r → ℕ) (β : Fin r → ℤ) (b : ℤ)
    (x : Option (SeifertClass.Gen ε g r)) :
    seifertGroupEquiv ε g α β b (PresentedGroup.of x) =
      PresentedGroup.of (x.map (generatorEquiv g r ε)) :=
  presentedGroupCongr_of _ _ x

/-- **The projection onto the group of the base.** The isomorphisms respect the projections that
kill the regular fibre. -/
theorem toOrbifold_seifertGroupEquiv (α : Fin r → ℕ) (β : Fin r → ℤ) (b : ℤ)
    (x : SeifertClass.SeifertGroup ε g α β b) :
    toOrbifold b (fun i => (α i, β i)) (seifertGroupEquiv ε g α β b x) =
      orbifoldGroupEquiv ε g α (SeifertClass.toOrbifold ε g α β b x) := by
  refine DFunLike.congr_fun (PresentedGroup.ext (φ := (toOrbifold b fun i => (α i, β i)).comp
    (seifertGroupEquiv ε g α β b).toMonoidHom) (ψ := (orbifoldGroupEquiv ε g α).toMonoidHom.comp
      (SeifertClass.toOrbifold ε g α β b)) fun y => ?_) x
  simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    seifertGroupEquiv_of, toOrbifold, SeifertClass.toOrbifold, PresentedGroup.toGroup.of]
  rcases y with _ | y
  · exact (map_one _).symm
  · exact (orbifoldGroupEquiv_of α y).symm

end Published3.Links.SeifertPresentation
