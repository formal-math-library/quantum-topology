import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange

/-!
# Weak equivalences from lifts after a deformation

A map of Kan complexes is a weak equivalence when its source and target carry compatible
deformations after which every lifting problem against a boundary inclusion has a solution up to a
homotopy which on the boundary comes from the source.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HomotopicalAlgebra Limits
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

attribute [local instance 10000] FunctorToTypes.monoidalClosed

universe u

namespace Canon

variable {A B E K M : SSet.{u}}

/-- A lift at the end of a homotopy of lifting problems against a Kan fibration gives one at its
start. -/
theorem exists_lift_start (p : E ⟶ B) [Fibration p] (i : K ⟶ M) [Mono i] (S : K ⊗ Δ[1] ⟶ E)
    (T : M ⊗ Δ[1] ⟶ B) (w : i ▷ _ ≫ T = S ≫ p) (L : M ⟶ E) (hL : i ≫ L = SSet.ι₁ ≫ S)
    (hL' : L ≫ p = SSet.ι₁ ≫ T) :
    ∃ L₀ : M ⟶ E, i ≫ L₀ = SSet.ι₀ ≫ S ∧ L₀ ≫ p = SSet.ι₀ ≫ T := by
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p
  have : Fibration sq₁₃.π := SSet.fibration_pullbackObjObjπ sq₁₃
  have hab : curry S ≫ (ihom K).map p = curry T ≫ (MonoidalClosed.pre i).app B := by
    rw [curry_pre_app, ← curry_natural_right, w]
  obtain ⟨z, hz, hz'⟩ := exists_lift_edgeHom sq₁₃.π (homVertexEquiv L) 0
    (sq₁₃.isPullback.lift (curry S) (curry T) hab) (by
      refine sq₁₃.isPullback.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans
          (Eq.trans ?_ (Category.assoc (homVertexEquiv L) _ _).symm)
        erw [IsPullback.lift_fst, sq₁₃.π_fst]
        exact (δ_zero_curry S).trans
          ((congrArg _ hL.symm).trans (homVertexEquiv_precomp _ _).symm)
      · refine (Category.assoc _ _ _).trans
          (Eq.trans ?_ (Category.assoc (homVertexEquiv L) _ _).symm)
        erw [IsPullback.lift_snd, sq₁₃.π_snd]
        exact (δ_zero_curry T).trans
          ((congrArg _ hL'.symm).trans (homVertexEquiv_postcomp _ _).symm))
  have h₁ : z ≫ (MonoidalClosed.pre i).app E = curry S :=
    (congrArg (z ≫ ·) sq₁₃.π_fst).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ sq₁₃.fst) hz').trans (IsPullback.lift_fst _ _ _ _)))
  have h₂ : z ≫ (ihom M).map p = curry T :=
    (congrArg (z ≫ ·) sq₁₃.π_snd).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ sq₁₃.snd) hz').trans (IsPullback.lift_snd _ _ _ _)))
  have e₁ : i ▷ _ ≫ uncurry z = S :=
    (uncurry_pre_app _ z i).symm.trans ((congrArg uncurry h₁).trans (uncurry_curry S))
  have e₂ : uncurry z ≫ p = T :=
    (uncurry_natural_right z p).symm.trans ((congrArg uncurry h₂).trans (uncurry_curry T))
  refine ⟨SSet.ι₀ ≫ uncurry z, ?_, ?_⟩
  · exact (SSet.ι₀_comp_assoc _ _).symm.trans (congrArg (SSet.ι₀ ≫ ·) e₁)
  · exact (Category.assoc _ _ _).trans (congrArg (SSet.ι₀ ≫ ·) e₂)

/-- A homotopy on a subobject of maps into a Kan complex extends, starting at a given map. -/
theorem exists_homotopy_extension [SSet.KanComplex B] (i : K ⟶ M) [Mono i] (τ : M ⟶ B)
    (h : K ⊗ Δ[1] ⟶ B) (w : SSet.ι₀ ≫ h = i ≫ τ) :
    ∃ T : M ⊗ Δ[1] ⟶ B, SSet.ι₀ ≫ T = τ ∧ i ▷ _ ≫ T = h := by
  obtain ⟨y, hy, hy'⟩ := exists_lift_edgeHom ((MonoidalClosed.pre i).app B) (homVertexEquiv τ) 1
    (curry h) (by rw [δ_one_curry, w, homVertexEquiv_precomp])
  exact ⟨uncurry y, homVertexEquiv.injective (by rw [← δ_one_curry, curry_uncurry, hy]),
    by rw [← uncurry_pre_app, hy', uncurry_curry]⟩

/-- A map of Kan complexes is a weak equivalence when, after compatible deformations of its source
and target, every lifting problem against a boundary inclusion has a solution up to a homotopy
which on the boundary is the image of a homotopy in the source. -/
theorem isWeakEquivalence_of_deformed_lifts [SSet.KanComplex A] [SSet.KanComplex B] (f : A ⟶ B)
    (HA : A ⊗ Δ[1] ⟶ A) (HB : B ⊗ Δ[1] ⟶ B) (hA : SSet.ι₀ ≫ HA = 𝟙 A)
    (hB : SSet.ι₀ ≫ HB = 𝟙 B) (hf : f ▷ _ ≫ HB = HA ≫ f)
    (h : ∀ (l : ℕ) (σ : (∂Δ[l] : SSet.{u}) ⟶ A) (τ : Δ[l] ⟶ B), σ ≫ f = ∂Δ[l].ι ≫ τ →
      ∃ (L : Δ[l] ⟶ A) (G : Δ[l] ⊗ Δ[1] ⟶ B) (S : (∂Δ[l] : SSet.{u}) ⊗ Δ[1] ⟶ A),
        SSet.ι₀ ≫ S = σ ≫ SSet.ι₁ ≫ HA ∧ SSet.ι₁ ≫ S = ∂Δ[l].ι ≫ L ∧
        SSet.ι₀ ≫ G = τ ≫ SSet.ι₁ ≫ HB ∧ SSet.ι₁ ≫ G = L ≫ f ∧
        ∂Δ[l].ι ▷ Δ[1] ≫ G = S ≫ f) :
    IsWeakEquivalence f := by
  let d := MorphismProperty.factorizationData J.rlp.llp J.rlp f
  have : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).2 d.hp
  have : SSet.KanComplex d.Z := isFibrant_of_fibration d.p
  rw [← d.fac]
  refine (IsWeakEquivalence.of_anodyne d.hi).comp (IsWeakEquivalence.of_rlp ?_)
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨l⟩
  refine ⟨fun {σ τ} w ↦ ?_⟩
  obtain ⟨r, H, -, H₀, H₁, -⟩ := exists_deformation_retraction_of_anodyne d.hi
  -- move the boundary into the source
  obtain ⟨T, hT, hT'⟩ := exists_homotopy_extension ∂Δ[l].ι τ (σ ▷ _ ≫ H ≫ d.p) (by
    rw [SSet.ι₀_comp_assoc, reassoc_of% H₀, w.w])
  have hτ : (σ ≫ r) ≫ f = ∂Δ[l].ι ≫ SSet.ι₁ ≫ T := by
    rw [← SSet.ι₁_comp_assoc, hT', SSet.ι₁_comp_assoc, reassoc_of% H₁, Category.assoc, d.fac]
  obtain ⟨L, G, S, hS₀, hS₁, hG₀, hG₁, hG⟩ := h l (σ ≫ r) (SSet.ι₁ ≫ T) hτ
  -- undo the homotopy, the deformations, and the move
  obtain ⟨L₁, hL₁, hL₁'⟩ := exists_lift_start d.p ∂Δ[l].ι (S ≫ d.i) G (by
      rw [hG]; simp only [Category.assoc, d.fac]) (L ≫ d.i) (by
      rw [← reassoc_of% hS₁]) (by rw [Category.assoc, d.fac, hG₁])
  obtain ⟨L₂, hL₂, hL₂'⟩ := exists_lift_start d.p ∂Δ[l].ι
    ((σ ≫ r) ▷ _ ≫ HA ≫ d.i) ((SSet.ι₁ ≫ T) ▷ _ ≫ HB) (by
      rw [← comp_whiskerRight_assoc, ← hτ, comp_whiskerRight_assoc, hf]
      simp only [Category.assoc, d.fac]) L₁ (by
      rw [hL₁, reassoc_of% hS₀, SSet.ι₁_comp_assoc, Category.assoc]) (by
      rw [hL₁', hG₀, SSet.ι₁_comp_assoc])
  obtain ⟨L₃, hL₃, hL₃'⟩ := exists_lift_start d.p ∂Δ[l].ι (σ ▷ _ ≫ H) T
    (by rw [hT', Category.assoc]) L₂ (by
      rw [hL₂, SSet.ι₀_comp_assoc, reassoc_of% hA, SSet.ι₁_comp_assoc, H₁, Category.assoc]) (by
      rw [hL₂', SSet.ι₀_comp_assoc, hB, Category.comp_id])
  exact CommSq.HasLift.mk' ⟨L₃, by rw [hL₃, SSet.ι₀_comp_assoc, H₀, Category.comp_id],
    hL₃'.trans hT⟩

/-- An inclusion of Kan subcomplexes is a weak equivalence when, for every simplex of the larger
one, some self-homotopy of it starting at the identity keeps the smaller one and ends with that
simplex in it. -/
theorem isWeakEquivalence_homOfLe_of_deformations {X : SSet.{u}} {A B : X.Subcomplex}
    [SSet.KanComplex (A : SSet.{u})] [SSet.KanComplex (B : SSet.{u})] (h : A ≤ B)
    (H : ∀ (l : ℕ) (t : (B : SSet.{u}) _⦋l⦌), ∃ D : (B : SSet.{u}) ⊗ Δ[1] ⟶ (B : SSet.{u}),
      SSet.ι₀ ≫ D = 𝟙 _ ∧
        (∀ (m : SimplexCategoryᵒᵖ) (z : ((B : SSet.{u}) ⊗ Δ[1]).obj m),
          z.1.1 ∈ A.obj m → (D.app m z).1 ∈ A.obj m) ∧
        ((SSet.ι₁ ≫ D).app (op ⦋l⦌) t).1 ∈ A.obj _) :
    IsWeakEquivalence (Subfunctor.homOfLe h) := by
  refine isWeakEquivalence_of_deformed_lifts _ (fst _ _) (fst _ _) (by simp [SSet.ι₀])
    (by simp [SSet.ι₀]) rfl fun l σ τ hστ ↦ ?_
  obtain ⟨D, hD₀, hDA, hD₁⟩ := H l (SSet.yonedaEquiv τ)
  let incl := Subfunctor.homOfLe h
  let S : (∂Δ[l] : SSet.{u}) ⊗ Δ[1] ⟶ (A : SSet.{u}) :=
    Subfunctor.lift ((σ ≫ incl) ▷ _ ≫ D ≫ B.ι) (by
      rintro m - ⟨z, rfl⟩
      exact hDA m _ (σ.app m z.1).2)
  let L : Δ[l] ⟶ (A : SSet.{u}) := Subfunctor.lift (SSet.ι₁ ≫ τ ▷ _ ≫ D ≫ B.ι) (by
    rintro m - ⟨z, rfl⟩
    obtain ⟨g, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective z
    have e : (SSet.ι₁ ≫ τ ▷ _ ≫ D ≫ B.ι).app m (SSet.stdSimplex.objEquiv.symm g) =
        ((SSet.ι₁ ≫ D).app m ((B : SSet.{u}).map g.op (SSet.yonedaEquiv τ))).1 := by
      rw [SSet.ι₁_comp_assoc]
      exact congrArg (fun w ↦ ((SSet.ι₁ ≫ D).app m w).1)
        ((congrArg (τ.app m) (SSet.stdSimplex.objEquiv.injective (Category.comp_id g).symm)).trans
          (NatTrans.naturality_apply τ g.op _))
    rw [e, NatTrans.naturality_apply (SSet.ι₁ ≫ D)]
    exact A.map g.op hD₁)
  refine ⟨L, τ ▷ _ ≫ D, S, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← cancel_mono incl, ← cancel_mono B.ι]
    show SSet.ι₀ ≫ (σ ≫ incl) ▷ _ ≫ D ≫ B.ι = _
    rw [SSet.ι₀_comp_assoc, reassoc_of% hD₀]
    simp [SSet.ι₁, incl]
  · rw [← cancel_mono incl, ← cancel_mono B.ι]
    show SSet.ι₁ ≫ (σ ≫ incl) ▷ _ ≫ D ≫ B.ι = ∂Δ[l].ι ≫ SSet.ι₁ ≫ τ ▷ _ ≫ D ≫ B.ι
    rw [hστ, comp_whiskerRight_assoc, SSet.ι₁_comp_assoc, SSet.ι₁_comp_assoc]
  · rw [SSet.ι₀_comp_assoc, hD₀]
    simp [SSet.ι₁]
  · rw [← cancel_mono B.ι]
    exact (Category.assoc _ _ _).trans rfl
  · rw [← cancel_mono B.ι, ← comp_whiskerRight_assoc, ← hστ]
    exact (Category.assoc _ _ _).trans rfl

end Canon
