import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.PieceCovectors

/-!
# Covectors of direct images over an open piece

Let a crystal on `T × Z` live over an open piece of the proper scheme `T`, and let a covector of `Z`
have only one local point, over this piece.  It belongs to the direct image if it belongs to the
extensions by zero of the crystal near this point.

## Main results

* `SatakeTheory.MainEquivalence.existsUnique_lift`: points over an open piece.
* `SatakeTheory.MainEquivalence.isDirectImageCovector_of_piece`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry MonoidalCategory CartesianMonoidalCategory
  LanglandsTheory
open DerivedGeometry.ClassicalPrestack (FunctorCovector exists_factor_of_isOpenImmersion)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

section Lifts

variable {k : Type u} [Field k] {D : ∀ ⦃Q : Scheme.{u}⦄, (Q ⟶ Spec (.of k)) → Prop}
  {T Z : Over (Spec (CommRingCat.of k))}

/-- Points over an open piece lift uniquely. -/
theorem existsUnique_lift (p : LinePiece D T) [IsOpenImmersion p.incl]
    {W : Over (Spec (CommRingCat.of k))} (s : W ⟶ T) (hs : Set.range s.left ⊆ Set.range p.incl) :
    ∃ y : W ⟶ p.closure, y ≫ p.toScheme = s ∧ Set.range y.left ⊆ Set.range p.lift ∧
      ∀ y', y' ≫ p.toScheme = s → y' = y := by
  let P : Over (Spec (CommRingCat.of k)) := Over.mk (p.incl ≫ T.hom)
  let i : P ⟶ T := Over.homMk p.incl rfl
  let l : P ⟶ p.closure := Over.homMk p.lift (by
    change p.lift ≫ p.closure.hom = p.incl ≫ T.hom
    rw [← Over.w p.toScheme, ← Category.assoc, p.isPullback.w, Category.id_comp])
  have sq : IsPullback l (𝟙 P) p.toScheme i := IsPullback.of_map (Over.forget _)
    (Over.OverMorphism.ext p.isPullback.w) p.isPullback
  have : IsOpenImmersion i.left := ‹IsOpenImmersion p.incl›
  obtain ⟨w, hw⟩ := exists_factor_of_isOpenImmersion i s hs
  have : Mono i := Over.mono_of_mono_left i
  refine ⟨w ≫ l, ?_, ?_, fun y' hy' => ?_⟩
  · rw [Category.assoc, sq.w, Category.id_comp, hw]
  · rintro _ ⟨x, rfl⟩
    exact ⟨w.left x, rfl⟩
  · rw [← sq.lift_fst y' w (hy'.trans hw.symm)]
    congr 1
    exact (Category.comp_id _).symm.trans (sq.lift_snd y' w (hy'.trans hw.symm))

/-- Open parts of an open piece are open in the scheme. -/
theorem isOpenImmersion_comp_toScheme (p : LinePiece D T) [IsOpenImmersion p.incl]
    {V : Over (Spec (CommRingCat.of k))} (a : V ⟶ p.closure) [IsOpenImmersion a.left]
    (ha : Set.range a.left ⊆ Set.range p.lift) :
    IsOpenImmersion (a ≫ p.toScheme).left ∧
      Set.range (a ≫ p.toScheme).left ⊆ Set.range p.incl := by
  have : IsOpenImmersion p.lift := MorphismProperty.of_isPullback p.isPullback.flip ‹_›
  have : IsOpenImmersion (IsOpenImmersion.lift p.lift a.left ha ≫ p.lift) := by
    rwa [IsOpenImmersion.lift_fac]
  have := IsOpenImmersion.of_comp (IsOpenImmersion.lift p.lift a.left ha) p.lift
  have h : (a ≫ p.toScheme).left = IsOpenImmersion.lift p.lift a.left ha ≫ p.incl :=
    (congrArg (· ≫ p.toScheme.left) (IsOpenImmersion.lift_fac p.lift a.left ha)).symm.trans (by
      rw [Category.assoc, p.isPullback.w, Category.id_comp])
  rw [h]
  refine ⟨inferInstance, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨_, rfl⟩

end Lifts

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]
  {T Z : Over (Spec (CommRingCat.of k))} [IsProper T.hom] (hZ : IsSeparatedFiniteType Z)
  [Smooth Z.hom] {E : SchemeCrystals (T ⊗ Z)} {γ : A →ₐ[k] End E} {K : Type u} [Field K]
  [Algebra k K] [IsAlgClosed K] {χ : A →ₐ[k] CommAlgCat.of k K}
  {z : ((Scheme.schemePoints (.of k)).obj Z).obj (.of k K)} {θ : FunctorCovector z}
  {N : SchemeCrystals T} {F : SchemeCrystals (T ⊗ Z)} {φ : A →ₐ[k] End F}
  (hφ : IsMultiple ((schemeInverse (fst T Z)).obj N) γ φ)

include hZ hφ in
/-- **Covectors of direct images over an open piece**: a covector with a single local point belongs
to the direct image of a multiple that lives over the piece, if it belongs to its extensions by zero
near this point. -/
theorem isDirectImageCovector_of_piece (p : LinePiece IsCovectorFactor T) [IsOpenImmersion p.incl]
    (hN : vanishesOff T (Set.range p.incl) N)
    {s : (algSpec (CommRingCat.of k)).obj (.op (.of k K)) ⟶ T ⊗ Z} (hs : localPoints γ χ θ ⊆ {s})
    (hsp : Set.range (s ≫ fst T Z).left ⊆ Set.range p.incl)
    (h : ∀ (C V : Over (Spec (CommRingCat.of k))) (i : V ⟶ C) (a : V ⟶ T)
      (G : SchemeCrystals (C ⊗ Z)) (δ : A →ₐ[k] End G)
      (e : (schemeInverse (i ▷ Z)).obj G ≅ (schemeInverse (a ▷ Z)).obj F)
      (v : (algSpec (CommRingCat.of k)).obj (.op (.of k K)) ⟶ V ⊗ Z), IsAffine C.left →
        Smooth C.hom → IsClosedImmersion i.left → IsOpenImmersion a.left →
        Set.range a.left ⊆ Set.range p.incl → v ≫ a ▷ Z = s →
        vanishesOff (C ⊗ Z) (Set.range (i ▷ Z).left) G →
        (∀ r, (schemeInverse (i ▷ Z)).map (δ r) ≫ e.hom =
          e.hom ≫ (schemeInverse (a ▷ Z)).map (φ r)) →
        (v ≫ i ▷ Z : (algSpec (CommRingCat.of k)).obj (.op (.of k K)) ⟶ C ⊗ Z) ∈
          characteristicPoints ((Scheme.schemePoints (.of k)).map (snd C Z)) δ χ θ) :
    IsDirectImageCovector ((Scheme.schemePoints (.of k)).map (snd T Z)) φ χ θ := by
  have hF := hφ.vanishesOff (vanishesOff_inverseImage (fst T Z) hN)
  obtain ⟨G, δ, e, he, hG, h'⟩ := exists_ambient hZ φ p hF
  have hQ : IsSeparatedFiniteType (p.ambient ⊗ Z) := .of_isProper (snd p.ambient Z) hZ
  have : Smooth p.ambient.hom := p.mem.2.1
  have : IsSeparated Z.hom := hZ.1
  have : Smooth (p.ambient ⊗ Z).hom :=
    inferInstanceAs (Smooth (Limits.pullback.fst p.ambient.hom Z.hom ≫ p.ambient.hom))
  have : IsSeparated (p.ambient ⊗ Z).hom := hQ.1
  have : IsClosedImmersion (p.toAmbient ▷ Z).left :=
    prop_whiskerRight @IsClosedImmersion Z inferInstance
  have hG' : vanishesOff (p.ambient ⊗ Z) (Set.range (p.toAmbient ▷ Z).left) G := by
    have := hG _ isClosed_univ (vanishesOff_univ F)
    rwa [Set.preimage_univ, Set.image_univ] at this
  obtain ⟨y, hy, hyr, hyu⟩ := existsUnique_lift p (s ≫ fst T Z) hsp
  let y₀ : (algSpec (CommRingCat.of k)).obj (.op (.of k K)) ⟶ p.closure ⊗ Z := lift y (s ≫ snd T Z)
  have hy₀ : y₀ ≫ p.toScheme ▷ Z = s := by ext : 1 <;> simp [y₀, hy]
  -- there is at most one point
  have h₀ : characteristicPoints ((Scheme.schemePoints (.of k)).map (snd p.ambient Z)) δ χ θ ⊆
      {(y₀ ≫ p.toAmbient ▷ Z : (algSpec (CommRingCat.of k)).obj (.op (.of k K)) ⟶ _)} := by
    intro x hx
    have hr := hx.2.range_subset (Field.toIsField K)
      (p.toAmbient ▷ Z).left.isClosedEmbedding.isClosed_range hG'
    obtain ⟨y', rfl⟩ := ClosedSupport.liftsReducedPoints_of_isClosedImmersion (p.toAmbient ▷ Z)
      (.of k K) inferInstance x hr
    have hy' : y' ≫ p.toScheme ▷ Z = s := hs (mem_localPoints e he hφ hG' (Field.toIsField K) hx)
    have : y' = y₀ := by
      ext : 1
      · simpa [y₀] using hyu (y' ≫ fst _ _) (by simp [← hy'])
      · simp [y₀, ← hy']
    rw [this]
    rfl
  rw [h', isDirectImageCovector_iff_nonempty (seesIsolatedCovectors_snd p.mem hZ)
    (exists_schemeImage (snd p.ambient Z) hZ G)
    ((Set.finite_singleton _).subset h₀)]
  -- and there is one
  have : IsOpenImmersion p.lift := MorphismProperty.of_isPullback p.isPullback.flip ‹_›
  let O : p.ambient.left.Opens := ⟨(p.toAmbient.left '' (Set.range p.lift)ᶜ)ᶜ,
    (p.toAmbient.left.isClosedMap _
      p.lift.isOpenEmbedding.isOpen_range.isClosed_compl).isOpen_compl⟩
  have hy₁ : y₀ ≫ fst _ _ ≫ p.toAmbient = y ≫ p.toAmbient := by simp [y₀]
  obtain ⟨C, V, i, a, b, v, hC, hC', hi, hb, hbO, sq, hv⟩ :=
    exists_closed_chart (O := O) p.toAmbient (Field.toIsField K) y₀ (by
      rw [hy₁]
      rintro _ ⟨x, rfl⟩ ⟨x', hx', h⟩
      obtain rfl : x' = y.left x := p.toAmbient.left.isClosedEmbedding.injective h
      exact hx' (hyr ⟨x, rfl⟩))
  have : IsOpenImmersion a.left := MorphismProperty.of_isPullback (sq.map (Over.forget _)).flip hb
  obtain ⟨ha, har⟩ := isOpenImmersion_comp_toScheme p a (by
    rintro _ ⟨x, rfl⟩
    by_contra hx
    exact hbO ⟨i.left x, rfl⟩ ⟨_, hx, congrArg (fun t => t.left x) sq.w⟩)
  obtain ⟨e₁, he₁⟩ := exists_iso_of_chart e he sq.w
  have hv' : v ≫ (a ≫ p.toScheme) ▷ Z = s := by rw [comp_whiskerRight, reassoc_of% hv, hy₀]
  exact ⟨(y₀ ≫ p.toAmbient ▷ Z : (algSpec (CommRingCat.of k)).obj (.op (.of k K)) ⟶ _),
    (mem_characteristicPoints_iff (Field.toIsField K) (by
      rw [Category.assoc, ← comp_whiskerRight, ← sq.w, comp_whiskerRight, reassoc_of% hv])).1
      (h C V i (a ≫ p.toScheme) ((schemeInverse (b ▷ Z)).obj G)
        (((schemeInverse (b ▷ Z)).mapEndAlgHom G).comp δ) e₁ v hC hC' hi ha har hv'
        (vanishesOff_of_isPullback sq hG') he₁)⟩

end SatakeTheory.MainEquivalence

end
