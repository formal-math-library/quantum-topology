import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.BraidPerverse
import Canon.Lemmas.StatementNotions.WebsterWilliamson.WeightUniqueness

/-!
# Extensions of pure complexes

Among the complexes that are constant on the strata, an extension of a perverse complex by a
perverse complex of smaller weight is not pure. The sheaf of a closed braid with one crossing is
such an extension.

## Main results

* `WebsterWilliamson.not_isConstantPure_of_distTriang`
* `WebsterWilliamson.not_isConstantPure_braidSheaf`
-/

open CategoryTheory Limits Pretriangulated DerivedCategory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open Charts

section

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {T : Triangle C}

/-- The maps between the objects of a distinguished triangle are not zero, if there are no maps of
degree `-1` from the first object to the last one. -/
theorem ne_zero_of_distTriang (hT : T ∈ distTriang C) (h : ∀ f : T.obj₁⟦(1 : ℤ)⟧ ⟶ T.obj₃, f = 0)
    (h₁ : ¬ IsZero T.obj₁) (h₃ : ¬ IsZero T.obj₃) : T.mor₁ ≠ 0 ∧ T.mor₂ ≠ 0 := by
  constructor
  · intro h'
    obtain ⟨g, hg⟩ := T.coyoneda_exact₁ hT (𝟙 _) (by rw [h', Functor.map_zero, comp_zero])
    rw [h g, zero_comp] at hg
    exact h₁ ((IsZero.iff_id_eq_zero _).2 ((shiftFunctor C (1 : ℤ)).map_injective (by
      rw [CategoryTheory.Functor.map_id, hg, Functor.map_zero])))
  · intro h'
    obtain ⟨g, hg⟩ := T.yoneda_exact₃ hT (𝟙 _) (by rw [h', zero_comp])
    rw [h g, comp_zero] at hg
    exact h₃ ((IsZero.iff_id_eq_zero _).2 hg)

variable (P : ObjectProperty C) [P.IsTriangulated]

/-- A distinguished triangle of objects in a triangulated subcategory. -/
theorem exists_distTriang_fullSubcategory (hT : T ∈ distTriang C) (h₁ : P T.obj₁) (h₂ : P T.obj₂)
    (h₃ : P T.obj₃) :
    ∃ (f : (⟨_, h₁⟩ : P.FullSubcategory) ⟶ ⟨_, h₂⟩) (g : (⟨_, h₂⟩ : P.FullSubcategory) ⟶ ⟨_, h₃⟩)
      (h : (⟨_, h₃⟩ : P.FullSubcategory) ⟶ (⟨_, h₁⟩ : P.FullSubcategory)⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang _ := by
  let X₁ : P.FullSubcategory := ⟨_, h₁⟩
  let X₃ : P.FullSubcategory := ⟨_, h₃⟩
  let m : P.ι.obj X₃ ⟶ (P.ι.obj X₁)⟦(1 : ℤ)⟧ := T.mor₃
  refine ⟨P.ι.preimage T.mor₁, P.ι.preimage T.mor₂,
    P.ι.preimage (m ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app X₁), ?_⟩
  rw [← P.ι.map_distinguished_iff]
  refine isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · exact (Category.comp_id _).trans ((P.ι.map_preimage _).trans (Category.id_comp _).symm)
  · exact (Category.comp_id _).trans ((P.ι.map_preimage _).trans (Category.id_comp _).symm)
  · have h : P.ι.map (P.ι.preimage (m ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app X₁)) ≫
        (P.ι.commShiftIso (1 : ℤ)).hom.app X₁ = m := by
      rw [P.ι.map_preimage, Category.assoc, Iso.inv_hom_id_app]
      exact Category.comp_id _
    refine Eq.trans ?_ (h.trans (Category.id_comp _).symm)
    exact (congrArg _ (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (G : P.FullSubcategory ⥤ D)
  [G.CommShift ℤ] [G.IsTriangulated]

/-- The image of a distinguished triangle of objects in a triangulated subcategory. -/
theorem exists_distTriang_obj (hT : T ∈ distTriang C) (h₁ : P T.obj₁) (h₂ : P T.obj₂)
    (h₃ : P T.obj₃) :
    ∃ (f : G.obj ⟨_, h₁⟩ ⟶ G.obj ⟨_, h₂⟩) (g : G.obj ⟨_, h₂⟩ ⟶ G.obj ⟨_, h₃⟩)
      (h : G.obj ⟨_, h₃⟩ ⟶ (G.obj ⟨_, h₁⟩)⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang _ := by
  obtain ⟨f, g, h, H⟩ := exists_distTriang_fullSubcategory P hT h₁ h₂ h₃
  exact ⟨_, _, _, G.map_distinguished _ H⟩

end

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- An extension of a perverse complex by a perverse complex of smaller weight is not a pure complex
that is constant on the strata, if both are. -/
theorem not_isConstantPure_of_distTriang {T : Triangle (RationalComplex (braidStack w k) F E)}
    (hT : T ∈ distTriang _) {d : ℤ} (h₁ : IsPerverse (T.obj₁⟦d⟧)) (h₂ : IsPerverse (T.obj₂⟦d⟧))
    (h₃ : IsPerverse (T.obj₃⟦d⟧)) {a b : ℤ} (ha : IsConstantPure a T.obj₁)
    (hb : IsConstantPure b T.obj₃) (hab : a < b) (h₀ : ¬ IsZero T.obj₁) (h₀' : ¬ IsZero T.obj₃)
    (v : ℤ) : ¬ IsConstantPure v T.obj₂ := by
  intro hv
  have h₁' : IsPerverse ((T.obj₁⟦(1 : ℤ)⟧)⟦d - 1⟧) :=
    IsPerverse.prop_of_iso ((shiftFunctorAdd' _ 1 (d - 1) d (by ring)).app _) h₁
  obtain ⟨hmor₁, hmor₂⟩ := ne_zero_of_distTriang hT (fun f ↦ by
    refine (cancel_mono ((shiftFunctorZero _ ℤ).inv.app _)).1 (Eq.trans ?_ zero_comp.symm)
    exact h₁'.eq_zero_of_shift h₃ (by lia) _) h₀ h₀'
  have hav : v ≤ a := by
    by_contra! h
    refine hmor₁ ((shiftFunctor _ d).map_injective ?_)
    rw [Functor.map_zero]
    exact h₁.eq_zero_of_hasStratumWeights h₂ (ha.isDualPure.1.shift d)
      (hv.hasConstantWeightGE.shift d) (by lia) _
  have hvb : b ≤ v := by
    by_contra! h
    refine hmor₂ ((shiftFunctor _ d).map_injective ?_)
    rw [Functor.map_zero]
    exact h₂.eq_zero_of_hasStratumWeights h₃ (hv.isDualPure.1.shift d)
      (hb.hasConstantWeightGE.shift d) (by lia) _
  lia

open QuotientStack

variable {u : (IntegerRing E)ˣ} {v : ℤ} (hu : IsWeilNumber (Nat.card k) v
  (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u))

include hu

/-- A shift of the constant sheaf of rank one on the closure of a stratum is shifted perverse, pure
and not zero. -/
theorem exists_isPerverse_isConstantPure_of_iso
    {X : Plus (WeilSheaf (braidStack w k) F (IntegerRing E))} {S : Finset (Fin w.length)} {m d : ℤ}
    (hd : d + m + S.card = w.length * (n + 2) + n)
    (e : Nonempty (X ≅ ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
      (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) (braidStack.letter w k '' S)))⟦m⟧)) :
    ∃ hX : constructibleComplex (braidStack w k) F (IntegerRing E) ℓ X,
      IsPerverse (((ofLattice _ F E).obj ⟨X, hX⟩)⟦d⟧) ∧
      IsConstantPure (v + m) ((ofLattice _ F E).obj ⟨X, hX⟩) ∧
      ¬ IsZero ((ofLattice _ F E).obj ⟨X, hX⟩) := by
  obtain ⟨e⟩ := e
  have hL := (isConstructible_quotients ℓ (scalarAut (adicQuotients ℓ (IntegerRing E)) u)
    (braidStack.letter w k '' (S : Set (Fin w.length)))).constructibleComplex (F := F)
  have hX : constructibleComplex (braidStack w k) F (IntegerRing E) ℓ X :=
    ObjectProperty.prop_of_iso _ e.symm (ObjectProperty.le_shift _ m _ hL)
  let e' : (ofLattice _ F E).obj ⟨X, hX⟩ ≅ ((ofLattice _ F E).obj ⟨_, hL⟩)⟦m⟧ := ofLatticeShiftIso e
  obtain ⟨h₁, h₂⟩ := isPerverse_isConstantPure_stratumSheaf (F := F) (S := S) hu
  refine ⟨hX, ?_, (IsConstantPure _).prop_of_iso e'.symm (h₂.shift m), fun h ↦ ?_⟩
  · exact IsPerverse.prop_of_iso ((shiftFunctorAdd' _ m d _ (by lia)).app _ ≪≫
      (shiftFunctor _ d).mapIso e'.symm) h₁
  · exact not_isZero_locallyConstantSheaf k F S u (((shiftFunctor _ (-m)).map_isZero
      (h.of_iso e'.symm)).of_iso ((shiftFunctorCompIsoId _ m (-m) (by ring)).symm.app _))

/-- The part of the constant sheaf of rank one outside of the open cell of a crossing. -/
theorem exists_closedPart_iso (a : Fin w.length) (s : Bool) :
    ∃ (u' : (IntegerRing E)ˣ) (m : ℤ), m = (if s then 2 else 0) ∧
      IsWeilNumber (Nat.card k) (v + m)
        (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u') ∧
      Nonempty ((closedPart F (IntegerRing E) (braidStack.letter w k a).openPart s).obj
          ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E))
            (scalarAut _ u) ∅)) ≅
        ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E))
          (scalarAut _ u') (braidStack.letter w k '' ({a} : Finset (Fin w.length)))))⟦-m⟧) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  cases s
  · obtain ⟨e⟩ := nonempty_closedPart_false_iso (F := F) (adicQuotients ℓ (IntegerRing E))
      (scalarAut _ u) ∅ (braidStack.letter w k a) 0
    refine ⟨u, 0, rfl, by rwa [add_zero], ?_⟩
    rw [Finset.coe_singleton, Set.image_singleton, ← insert_empty_eq, neg_zero]
    exact ⟨(closedPart F _ (braidStack.letter w k a).openPart false).mapIso
      ((shiftFunctorZero _ ℤ).symm.app _) ≪≫ e⟩
  · let q : (IntegerRing E)ˣ := Units.map (algebraMap ℤ_[ℓ] (IntegerRing E)).toMonoidHom
      (isUnit_natCard k ℓ).unit
    have h : ((q * u : (IntegerRing E)ˣ) : IntegerRing E) = Nat.card k * u := by simp [q]
    have h' := nonempty_closedPart_locallyConstantSheaf_iso w F ℓ h (Finset.notMem_empty a)
    rw [Finset.coe_empty, Set.image_empty] at h'
    refine ⟨q * u, 2, rfl, ?_, h'⟩
    rw [h]
    simpa using isWeilNumber_pow_mul Nat.card_pos hu 1

/-- The extension of the constant sheaf from the open cell of the only crossing is not a pure
complex that is constant on the strata. -/
theorem not_isConstantPure_extension {i : Fin (n - 1)} {s : Bool} {a : Fin [(i, s)].length}
    (hX : constructibleComplex (braidStack [(i, s)] k) F (IntegerRing E) ℓ
      ((extension F (IntegerRing E) (braidStack.letter _ k a).openPart s).obj
        ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) ∅))))
    (h : IsPerverse (((ofLattice _ F E).obj ⟨_, hX⟩)⟦(2 * n + 2 : ℤ)⟧))
    (b : ℤ) : ¬ IsConstantPure b ((ofLattice _ F E).obj ⟨_, hX⟩) := by
  let K := (Plus.singleFunctor _ 0).obj (locallyConstantSheaf (S := braidStack [(i, s)] k) F
    (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) ∅)
  obtain ⟨hK, hK₁, hK₂, hK₃⟩ := exists_isPerverse_isConstantPure_of_iso (X := K) (S := ∅) (m := 0)
    (d := 2 * n + 2) hu (by simp; ring) (by
      rw [Finset.coe_empty, Set.image_empty]
      exact ⟨(shiftFunctorZero _ ℤ).symm.app K⟩)
  obtain ⟨u', m, hm, hu', ⟨e⟩⟩ := exists_closedPart_iso (F := F) hu a s
  have key (d : ℤ) (hd : d = m - 1) := exists_isPerverse_isConstantPure_of_iso (d := 2 * n + 2) hu'
    (X := ((closedPart F (IntegerRing E) (braidStack.letter _ k a).openPart s).obj K)⟦d⟧) (m := -1)
      (by simp; ring)
      ⟨(shiftFunctor _ d).mapIso e ≪≫ (shiftFunctorAdd' _ (-m) d (-1) (by lia)).symm.app _⟩
  cases s
  · obtain ⟨δ, hδ⟩ := (isLocalisation_extension (extensionByZeroAdjunction F (IntegerRing E) _)
      (restrictionAdjunction F (IntegerRing E) (braidStack.letter _ k a).openPart)).1 K
    obtain ⟨hY, hY₁, hY₂, hY₃⟩ := key (-1) (by simp [hm])
    obtain ⟨f, g, δ', H⟩ := exists_distTriang_obj _ (ofLattice _ F E)
      (inv_rot_of_distTriang _ hδ) hY hX hK
    exact not_isConstantPure_of_distTriang H hY₁ h hK₁ hY₂ hK₂ (by simp [hm]) hY₃ hK₃ b
  · obtain ⟨δ, hδ⟩ := (isLocalisation_directImage (extensionByZeroAdjunction F (IntegerRing E) _)
      (restrictionAdjunction F (IntegerRing E) (braidStack.letter _ k a).openPart)).1 K
    obtain ⟨hY, hY₁, hY₂, hY₃⟩ := key 1 (by simp [hm])
    obtain ⟨f, g, δ', H⟩ := exists_distTriang_obj _ (ofLattice _ F E)
      (rot_of_distTriang _ hδ) hK hX hY
    exact not_isConstantPure_of_distTriang H hK₁ h hY₁ hK₂ hY₂ (by simp [hm]) hK₃ hY₃ b

omit hu in
/-- The sheaf of a closed braid with one crossing is not a pure complex that is constant on the
strata. -/
theorem not_isConstantPure_braidSheaf (i : Fin (n - 1)) (s : Bool) (r : SquareRoot E k) (b : ℤ) :
    ¬ IsConstantPure b (braidSheaf [(i, s)] F r) := by
  intro h
  obtain ⟨h₁, ⟨e⟩⟩ := exists_braidSheaf_iso_of_perm (w := [(i, s)]) (F := F) r (L := [0]) (.refl _)
  let P := constructibleComplex (braidStack [(i, s)] k) F (IntegerRing E) ℓ
  have h₂ := P.prop_of_iso ((shiftFunctorCompIsoId _ 1 (-1) (by ring)).app _) (P.le_shift (-1) _ h₁)
  let e' := ofLatticeShiftIso (X := ⟨_, h₁⟩) (Y := ⟨_, h₂⟩) (E := E) (a := 1) (Iso.refl _)
  have h₄ := IsPerverse.prop_of_iso ((shiftFunctor _ _).mapIso (e ≪≫ e'))
    (isPerverse_braidSheaf [(i, s)] F r)
  refine not_isConstantPure_extension (isWeilNumber_algebraMap_zpow _ r.2 (-1)) h₂ ?_ (b - 1) ?_
  · exact IsPerverse.prop_of_iso ((shiftFunctorAdd' _ 1 _ _ (by simp; ring)).symm.app _) h₄
  · exact (IsConstantPure _).prop_of_iso ((shiftFunctor _ (-1)).mapIso (e ≪≫ e') ≪≫
      (shiftFunctorCompIsoId _ 1 (-1) (by ring)).app _) (h.shift (-1))

end WebsterWilliamson
