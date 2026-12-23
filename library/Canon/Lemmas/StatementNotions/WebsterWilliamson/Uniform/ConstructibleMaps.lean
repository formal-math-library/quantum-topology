import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LocalisedSheaves
import Canon.StatementNotions.WebsterWilliamson.WeilSheaf

/-!
# Maps from constructible `ℓ`-adic sheaves

The map from the later members of a constructible `ℓ`-adic sheaf to the sheaf has a right inverse up
to a power of `ℓ`. The constructible `ℓ`-adic sheaves have the same maps as projective systems and
as `ℓ`-adic complexes.

## Main results

* `WebsterWilliamson.exists_comp_transitionMap`: the right inverse.
* `WebsterWilliamson.bijective_map_of_isConstructible`: the maps between constructible sheaves.
* `WebsterWilliamson.exists_smul_eq_zero_of_nullSystem`: maps from lattices.
-/

open CategoryTheory Limits DerivedCategory Opposite Pretriangulated

namespace WebsterWilliamson

/-- If the `m`-th object of a projective system is the quotient by `ℓ ^ m` of the next one, then the
maps that `ℓ ^ m` kills vanish on the kernel of the transition maps to the `m`-th object. -/
theorem comp_eq_zero_of_smul_eq_zero {A : Type*} [Category* A] [Abelian A] {ℓ : ℕ} {H : ℕᵒᵖ ⥤ A}
    (h : ∀ m : ℕ, ∃ w : (ℓ ^ m • 𝟙 (H.obj (op (m + 1)))) ≫ H.map (homOfLE m.le_succ).op = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ _ w))) (m r : ℕ) {X Y : A}
    {x : X ⟶ H.obj (op (m + r))} (hx : x ≫ H.map (homOfLE (m.le_add_right r)).op = 0)
    {y : H.obj (op (m + r)) ⟶ Y} (hy : ℓ ^ m • y = 0) : x ≫ y = 0 := by
  induction r with
  | zero =>
    have h : H.map (homOfLE (m.le_add_right 0)).op = 𝟙 _ := H.map_id _
    rw [h, Category.comp_id] at hx
    rw [hx, zero_comp]
  | succ r ih =>
    obtain ⟨w, ⟨hw⟩⟩ := h (m + r)
    have : Epi (H.map (homOfLE (m + r).le_succ).op) := epi_of_isColimit_cofork hw
    have hy' : (ℓ ^ (m + r) • 𝟙 _) ≫ y = 0 := by
      rw [Preadditive.nsmul_comp, Category.id_comp, pow_add, mul_comm, mul_smul, hy, smul_zero]
    let z : H.obj (op (m + r)) ⟶ Y := hw.desc (CokernelCofork.ofπ y hy')
    have hz : H.map (homOfLE (m + r).le_succ).op ≫ z = y := hw.fac _ WalkingParallelPair.one
    rw [← hz]
    refine (Category.assoc _ _ _).symm.trans (ih ((Category.assoc _ _ _).trans
      ((congrArg (x ≫ ·) (H.map_comp _ _).symm).trans hx)) ?_)
    rw [← cancel_epi (H.map (homOfLE (m + r).le_succ).op), Preadditive.comp_nsmul, hz, hy,
      comp_zero]

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

section

variable [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {V W : WeilSystem S F R} {r ℓ : ℕ}
  (hV : Weil.IsConstructible ℓ V.obj.a)

include hV

theorem epi_transitionMap (r : ℕ) : Epi ((transitionMap S F R r).app V) := by
  have h (m : ℕᵒᵖ) : Epi (((forgetSystem S F R).map ((transitionMap S F R r).app V)).app m) :=
    (epi_map_and_smul_eq_zero (fun m ↦ (hV m).2.2) m.unop r).1
  exact (forgetSystem S F R).epi_of_epi_map (NatTrans.epi_of_epi_app _)

/-- The map from the later members of a constructible `ℓ`-adic sheaf has a right inverse up to
`ℓ ^ r`. -/
theorem exists_comp_transitionMap : ∃ s : V ⟶ (laterMembers S F R r).obj V,
    s ≫ (transitionMap S F R r).app V = ℓ ^ r • 𝟙 V := by
  let τ := (transitionMap S F R r).app V
  have : Epi τ := epi_transitionMap hV r
  have h₁ : kernel.ι τ ≫ (ℓ ^ r • 𝟙 _) = 0 := by
    rw [Preadditive.comp_nsmul, Category.comp_id]
    exact (forgetSystem S F R).map_injective (NatTrans.ext (funext fun m ↦
      (epi_map_and_smul_eq_zero (fun m ↦ (hV m).2.2) m.unop r).2 _
        congr(((forgetSystem S F R).map $(kernel.condition τ)).app m)))
  have h₂ := (ShortComplex.exact_kernel τ).g_desc _ h₁
  refine ⟨(ShortComplex.exact_kernel τ).desc _ h₁, (cancel_epi τ).1 ?_⟩
  rw [reassoc_of% h₂, Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp]
  exact congrArg (ℓ ^ r • ·) (Category.comp_id τ).symm

variable (hW : Weil.IsConstructible ℓ W.obj.a)

include hW

/-- The maps from the later members of a constructible `ℓ`-adic sheaf to a constructible `ℓ`-adic
sheaf come from maps between the sheaves. -/
theorem exists_transitionMap_comp_eq (f : (laterMembers S F R r).obj V ⟶ W) :
    ∃ g : V ⟶ W, (transitionMap S F R r).app V ≫ g = f := by
  let τ := (transitionMap S F R r).app V
  have : Epi τ := epi_transitionMap hV r
  refine ⟨(ShortComplex.exact_kernel τ).desc f ?_, (ShortComplex.exact_kernel τ).g_desc _ _⟩
  refine (forgetSystem S F R).map_injective (NatTrans.ext (funext fun m ↦ ?_))
  obtain ⟨w, ⟨hw⟩⟩ := (hW m.unop).2.2
  have : Epi (W.obj.a.map (homOfLE m.unop.le_succ).op) := epi_of_isColimit_cofork hw
  have h : ℓ ^ m.unop • 𝟙 (W.obj.a.obj m) = 0 := by
    rw [← cancel_epi (W.obj.a.map (homOfLE m.unop.le_succ).op), comp_zero, ← w]
    simp
  exact comp_eq_zero_of_smul_eq_zero (fun m ↦ (hV m).2.2) m.unop r
    congr(((forgetSystem S F R).map $(kernel.condition τ)).app m)
    (((Preadditive.comp_nsmul _ _ _).trans (congrArg (ℓ ^ m.unop • ·)
      (Category.comp_id (((forgetSystem S F R).map f).app m)))).symm.trans
        ((congrArg (_ ≫ ·) h).trans comp_zero))

/-- The constructible `ℓ`-adic sheaves have the same maps as projective systems and as `ℓ`-adic
complexes. -/
theorem bijective_map_of_isConstructible : Function.Bijective
    ((Plus.singleFunctor _ 0 ⋙ AdicComplex.of S F R).map : (V ⟶ W) → _) := by
  let G := Plus.singleFunctor (WeilSystem S F R) 0
  have hG : G.Faithful :=
    ⟨fun h ↦ (singleFunctor (WeilSystem S F R) 0).map_injective congr(Plus.ι.map $h)⟩
  refine ⟨(injective_iff_map_eq_zero (G ⋙ AdicComplex.of S F R).mapAddHom).2 fun f hf ↦ ?_,
    fun g ↦ ?_⟩
  · obtain ⟨r, hr⟩ := exists_comp_eq_zero_of_map_eq_zero (AdicComplex.of S F R)
      (P := cohomologyProperty (nullSystem S F R))
      (fun _ f hN ↦ exists_transitionMap_comp_eq_zero hN f) hf
    have := epi_transitionMap hV r
    exact (cancel_epi ((transitionMap S F R r).app V)).1 (G.map_injective ((G.map_comp _ _).trans
      (hr.trans ((congrArg G.map comp_zero).trans (G.map_zero _ _)).symm)))
  · obtain ⟨r, f, hf⟩ := exists_map_eq_transitionMap_comp g
    obtain ⟨f, rfl⟩ : ∃ f', G.map f' = f := by
      obtain ⟨f', hf⟩ := (singleFunctor (WeilSystem S F R) 0).map_surjective (Plus.ι.map f)
      exact ⟨f', Plus.ι.map_injective hf⟩
    obtain ⟨f, rfl⟩ := exists_transitionMap_comp_eq hV hW f
    have := isIso_map_transitionMap V r
    exact ⟨f, (cancel_epi ((AdicComplex.of S F R).map (G.map ((transitionMap S F R r).app V)))).1
      (((G ⋙ AdicComplex.of S F R).map_comp _ _).symm.trans hf)⟩

end

variable [S.IsAlgebraic] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- Powers of `ℓ` kill the maps from an equivariant complex to a complex whose cohomology is zero in
the sense of Artin and Rees. -/
theorem exists_smul_eq_zero_of_nullSystem {K N : Plus (WeilSystem S F (IntegerRing E))}
    (hK : Weil.latticeComplex S F E K) (f : K ⟶ N)
    (hN : cohomologyProperty (nullSystem S F _) N) : ∃ m : ℕ, ℓ ^ m • f = 0 := by
  let P : ObjectProperty (Plus (WeilSystem S F (IntegerRing E))) := fun K ↦
    ∀ ⦃N⦄ (f : K ⟶ N), cohomologyProperty (nullSystem S F _) N → ∃ m : ℕ, ℓ ^ m • f = 0
  have : P.IsStableUnderRetracts := ⟨fun {K L} r hL N f hN ↦ by
    obtain ⟨m, hm⟩ := hL (r.r ≫ f) hN
    exact ⟨m, by rw [← Category.id_comp f, ← r.retract, Category.assoc, ← Preadditive.comp_nsmul,
      hm, comp_zero]⟩⟩
  have : P.IsTriangulated :=
    { exists_zero := ⟨_, isZero_zero _, fun N f _ ↦ ⟨0, (isZero_zero _).eq_of_src _ _⟩⟩
      isStableUnderShiftBy a := ⟨fun K hK N f hN ↦ by
        obtain ⟨m, hm⟩ := hK ((shiftShiftNeg K a).inv ≫ (shiftFunctor _ (-a)).map f)
          ((cohomologyProperty _).le_shift (-a) _ hN)
        refine ⟨m, (shiftFunctor _ (-a)).map_injective
          ((cancel_epi (shiftShiftNeg K a).inv).1 ?_)⟩
        rw [Functor.map_nsmul, Preadditive.comp_nsmul, hm, Functor.map_zero, comp_zero]⟩
      toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ N f hN ↦ by
        obtain ⟨m, hm⟩ := h₁ (T.mor₁ ≫ f) hN
        obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT (ℓ ^ m • f)
          ((Preadditive.comp_nsmul ..).trans hm)
        obtain ⟨r, hr⟩ := h₃ g hN
        exact ⟨r + m, by rw [pow_add, mul_smul, hg, ← Preadditive.comp_nsmul, hr, comp_zero]⟩ }
  refine (ObjectProperty.triangEnvelope_le_iff _).2 (?_ : _ ≤ P) K hK f hN
  rintro K ⟨V, hV, ⟨e⟩⟩ N f hN
  obtain ⟨m, hm⟩ := exists_smul_eq_zero_of_comp_transitionMap
    (fun _ ↦ exists_comp_transitionMap hV) (e.hom ≫ f) hN
  exact ⟨m, (cancel_epi e.hom).1 (by rw [Preadditive.comp_nsmul, hm, comp_zero])⟩

end WebsterWilliamson
