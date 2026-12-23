import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ConeSlice
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ToFamilies
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SliceFunctor

/-!
# The discs over an open subset as discs over a member

Among discs and families the category of discs over an open subset of a framed manifold in
`ℝ^N × ℝ^n` is the part of the slice over its member over the point made of discs and of maps to
the member forgetting no disc.

## Main definitions

* `Canon.DiscsAndOpens.discsToMember`: the comparison with the slice over the member.

## Main results

* `Canon.DiscsAndOpens.mem_range_discsToMember`

See more: Lurie, *Higher algebra*, Section 3.1.2.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

namespace Canon

variable {n N : ℕ} {M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))}
  {U : TopologicalSpace.Opens M.carrier}

namespace DiscsAndOpens

/-- The objects over the cone of an open subset: families of discs and that open subset. -/
def IsOverOpen (U : TopologicalSpace.Opens M.carrier) (B : DiscsAndOpens M) : Prop :=
  B.obj.isLeft ∨ B = DiscsAndOpens.of (.inr (OpenTuple.one U))

/-- Among discs and one open subset the map to discs and families is fully faithful. -/
theorem isFullyFaithfulOn_familiesFunctor :
    coherentNerve.IsFullyFaithfulOn (familiesFunctor M) (IsOverOpen U) where
  inj {X Y} hX hY h := by
    rcases X with X | X <;> rcases Y with Y | Y
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · exact (hX.resolve_left Bool.false_ne_true).trans (hY.resolve_left Bool.false_ne_true).symm
  bijective {X Y} hX hY L := by
    rcases X with X | X <;> rcases Y with Y | Y
    · refine ⟨fun f g h ↦ ?_, fun g ↦ ?_⟩
      · cases f with | discs f => cases g with | discs g => cases h; rfl
      · cases g with | discs g => exact ⟨.discs g, rfl⟩
    · refine ⟨fun f g h ↦ ?_, fun g ↦ ?_⟩
      · cases f with | embedding d => cases g with | embedding e =>
          exact congrArg _ (DiscsInOpens.toMembers_injective
            (DiscsAndFamiliesHom.embedding.inj h))
      · cases g with | embedding e =>
          obtain ⟨d, rfl⟩ := DiscsInOpens.membersEquiv.surjective e
          exact ⟨.embedding d, rfl⟩
    · exact ⟨fun f ↦ (nomatch f), fun g ↦ (nomatch g)⟩
    · obtain rfl : X = OpenTuple.one U := Sum.inr.inj (hX.resolve_left Bool.false_ne_true)
      obtain rfl : Y = OpenTuple.one U := Sum.inr.inj (hY.resolve_left Bool.false_ne_true)
      refine ⟨fun f g h ↦ ?_, fun g ↦ ?_⟩
      · cases f with | opens φ => cases g with | opens ψ =>
          exact congrArg _ (Subtype.ext
            (congrArg FamilyTuple.Hom.map (DiscsAndFamiliesHom.families.inj h) :))
      · cases g with | families φ =>
          exact ⟨.opens ⟨φ.map, fun _ _ _ ↦ le_rfl,
              fun i i' _ hne _ _ ↦ absurd (Subsingleton.elim (α := Fin 1) i i') hne⟩,
            congrArg DiscsAndFamiliesHom.families
              (FamilyTuple.Hom.ext (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) rfl)⟩

variable (M U)

/-- The member of an open subset as a vertex among discs and families. -/
noncomputable abbrev memberVertex : (DiscsAndFamilies.nerve n) _⦋0⦌ :=
  (toFamilies M).app _ (openVertex M U)

/-- The discs over an open subset in the slice over its member. -/
noncomputable def discsToMember :
    discsOver (M.restrictOpen U) ⟶ SSet.overVertex (memberVertex M U) :=
  discsToSlice M U ≫ coherentNerve.sliceMap (familiesFunctor M) (openVertex M U)

variable {M U}

theorem isOverOpen_discsToSlice {m : SimplexCategoryᵒᵖ}
    (σ : (discsOver (M.restrictOpen U)).obj m)
    (x : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))) :
    IsOverOpen U (coherentNerve.objAt ((discsToSlice M U).app m σ).1 x) := by
  show IsOverOpen U (DiscsAndOpens.of
    (ofConeObj U (DiscCone.vertexObj (m := m.unop.len + 1) σ.1 x.as.down)))
  generalize DiscCone.vertexObj (m := m.unop.len + 1) σ.1 x.as.down = o
  cases o
  · exact Or.inr rfl
  · exact Or.inl rfl

instance : Mono (discsToMember M U) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun m ↦ (mono_iff_injective _).2 fun σ τ h ↦ ?_
  exact (mono_iff_injective ((discsToSlice M U).app m)).1 inferInstance
    (isFullyFaithfulOn_familiesFunctor.sliceMap_injOn
      (isOverOpen_discsToSlice σ) (isOverOpen_discsToSlice τ) h)

/-- The discs over an open subset are the discs of the slice over its member whose maps to the
member forget no disc. -/
theorem mem_range_discsToMember {m : SimplexCategoryᵒᵖ}
    (τ : (SSet.overVertex (memberVertex M U)).obj m) :
    τ ∈ (SSet.Subcomplex.range (discsToMember M U)).obj m ↔
      ∀ i : Fin (m.unop.len + 1),
        (coherentNerve.objAt τ.1 ⟨⟨i.castSucc⟩⟩).obj.isLeft ∧
          ∀ a : Fin _, ((NerveSection.chain (DiscsAndFamilies.toGamma n).toNerve
            (m := op ⦋m.unop.len + 1⦌) τ.1).map (homOfLE (Fin.le_last i.castSucc))).toFun a ≠
              none := by
  have key : ∀ (σ : (SSet.overVertex (openVertex M U)).obj m),
      NerveSection.chain (DiscsAndFamilies.toGamma n).toNerve (m := op ⦋m.unop.len + 1⦌)
          ((coherentNerve.sliceMap (familiesFunctor M) (openVertex M U)).app m σ).1 =
        NerveSection.chain (toGamma M).toNerve (m := op ⦋m.unop.len + 1⦌) σ.1 := fun σ ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (toFamilies_toGamma M) _) σ.1
  constructor
  · rintro ⟨ρ, rfl⟩ i
    have hρ : (discsToSlice M U).app m ρ ∈ (activeDiscs M U).obj m :=
      range_discsToSlice.le _ ⟨ρ, rfl⟩
    refine ⟨?_, ?_⟩
    · have := hρ.1 i
      change (familiesObj (DiscsAndOpens.obj
        (coherentNerve.objAt ((discsToSlice M U).app m ρ).1 ⟨⟨i.castSucc⟩⟩))).isLeft = true
      revert this
      generalize (DiscsAndOpens.obj
        (coherentNerve.objAt ((discsToSlice M U).app m ρ).1 ⟨⟨i.castSucc⟩⟩)) = o
      intro this
      cases o with
      | inl X => rfl
      | inr V => exact absurd this Bool.false_ne_true
    · have aux : ∀ c, c = NerveSection.chain (toGamma M).toNerve (m := op ⦋m.unop.len + 1⦌)
          ((discsToSlice M U).app m ρ).1 → ∀ a : Fin _,
            (c.map (homOfLE (Fin.le_last i.castSucc))).toFun a ≠ none := by
        rintro _ rfl a
        exact hρ.2 _ a
      exact aux _ (key ((discsToSlice M U).app m ρ))
  · intro h
    obtain ⟨σ, hσ, rfl⟩ := isFullyFaithfulOn_familiesFunctor.exists_sliceMap_eq
      (v := openVertex M U) (Or.inr rfl) (τ := τ) fun x ↦ by
        obtain ⟨⟨j⟩⟩ := x
        induction j using Fin.lastCases with
        | last => exact ⟨DiscsAndOpens.of (.inr (OpenTuple.one U)), Or.inr rfl,
            (congrArg (fun s ↦ coherentNerve.objAt s ⟨⟨0⟩⟩) τ.2).symm⟩
        | cast i =>
          obtain ⟨X, hX⟩ := Sum.isLeft_iff.1 (h i).1
          exact ⟨DiscsAndOpens.of (.inl X), Or.inl rfl, hX.symm⟩
    have hleft : ∀ i : Fin (m.unop.len + 1),
        (coherentNerve.objAt σ.1 ⟨⟨i.castSucc⟩⟩).obj.isLeft := fun i ↦ by
      have := (h i).1
      change (familiesObj (DiscsAndOpens.obj
        (coherentNerve.objAt σ.1 ⟨⟨i.castSucc⟩⟩))).isLeft = true at this
      revert this
      generalize (DiscsAndOpens.obj (coherentNerve.objAt σ.1 ⟨⟨i.castSucc⟩⟩)) = o
      intro this
      cases o with
      | inl X => rfl
      | inr V => exact absurd this Bool.false_ne_true
    let c := NerveSection.chain (toGamma M).toNerve (m := op ⦋m.unop.len + 1⦌) σ.1
    have hc : ∀ (i : Fin (m.unop.len + 1 + 1)) (a : Fin _),
        (c.map (homOfLE (Fin.le_last i))).toFun a ≠ none := by
      intro i
      induction i using Fin.lastCases with
      | last =>
        intro a
        rw [show homOfLE (Fin.le_last (Fin.last (m.unop.len + 1))) = 𝟙 _ from rfl,
          CategoryTheory.Functor.map_id]
        exact Option.some_ne_none a
      | cast i =>
        have aux : ∀ d, d = c → (∀ a : Fin _,
            (d.map (homOfLE (Fin.le_last i.castSucc))).toFun a ≠ none) → ∀ a : Fin _,
            (c.map (homOfLE (Fin.le_last i.castSucc))).toFun a ≠ none := by
          rintro _ rfl h'
          exact h'
        exact aux _ (key σ) (h i).2
    obtain ⟨ρ, hρ⟩ : σ ∈ (SSet.Subcomplex.range (discsToSlice M U)).obj m := by
      rw [range_discsToSlice]
      refine ⟨hleft, fun {i j} f a ha ↦ hc i a ?_⟩
      rw [show homOfLE (Fin.le_last i) = f ≫ homOfLE (Fin.le_last j) from rfl,
        Functor.map_comp]
      change ((c.map f).toFun a).bind (c.map (homOfLE (Fin.le_last j))).toFun = none
      rw [show (c.map f).toFun a = none from ha]
      rfl
    exact ⟨ρ, congrArg ((coherentNerve.sliceMap (familiesFunctor M) (openVertex M U)).app m) hρ⟩

end DiscsAndOpens

end Canon
