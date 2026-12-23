import Canon.Lemmas.Supplements.WebsterWilliamson.AdicSequences
import Canon.Lemmas.Supplements.WebsterWilliamson.FreeConstructible

/-!
# Resolutions of torsion sheaves

A constructible `ℓ`-adic sheaf that a power of `ℓ` kills is the quotient of one without torsion by
another, up to systems that are zero in the sense of Artin and Rees.

## Main result

* `Supplements.WebsterWilliamson.exists_torsion_resolution`
-/

open CategoryTheory Limits Opposite ZeroObject WebsterWilliamson FurtherNotions.WebsterWilliamson
  QuotientStack

noncomputable section

namespace Supplements.WebsterWilliamson

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R]

instance : (nullSystem S F R).IsClosedUnderSubobjects where
  prop_of_mono f hf := fun ⟨r, hr⟩ ↦ ⟨r, fun m ↦ by
    have := (member (op m)).map_mono f
    exact (cancel_mono ((member (op m)).map f)).1
      ((f.hom.f.naturality (homOfLE (m.le_add_right r)).op).trans
        ((congrArg (_ ≫ ·) (hr m)).trans (comp_zero.trans zero_comp.symm)))⟩

instance : (nullSystem S F R).IsClosedUnderQuotients where
  prop_of_epi f hf := fun ⟨r, hr⟩ ↦ ⟨r, fun m ↦ by
    have := (member (op (m + r))).map_epi f
    exact (cancel_epi ((member (op (m + r))).map f)).1
      ((f.hom.f.naturality (homOfLE (m.le_add_right r)).op).symm.trans
        ((congrArg (· ≫ _) (hr m)).trans (zero_comp.trans comp_zero.symm)))⟩

variable (S F R) in
/-- The Weil systems whose transition maps are isomorphisms. -/
def constantSystem : ObjectProperty (WeilSystem S F R) := fun V ↦
  ∀ m : ℕ, IsIso (V.obj.a.map (homOfLE m.le_succ).op)

instance : (constantSystem S F R).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, fun m ↦
    ⟨0, ((member _).map_isZero (isZero_zero _)).eq_of_src _ _,
      ((member (op m)).map_isZero (isZero_zero _)).eq_of_src _ _⟩⟩

instance : IsClosedUnderExact (constantSystem S F R) where
  prop_of_exact e₁ e₂ e₃ h₁ h₂ h₄ h₅ m :=
    (isClosedUnderExact_isIso_app (Functor.whiskerLeft (forgetSystem S F R)
      ((evaluation _ _).map (homOfLE m.le_succ).op))).prop_of_exact e₁ e₂ e₃ (h₁ m) (h₂ m) (h₄ m)
        (h₅ m)

/-- If a power of `c` kills a Weil system, then the system with the transition maps multiplied by
`c` is zero in the sense of Artin and Rees. -/
theorem nullSystem_scaledSystem {V : WeilSystem S F R} {c N : ℕ} (hV : c ^ N • 𝟙 V = 0) :
    nullSystem S F R ((scaledSystem S F R c).obj V) := ⟨N, fun m ↦ by
  have h : c ^ N • 𝟙 ((member (op m)).obj V) = 0 := by
    rw [← (member (op m)).map_id, ← Functor.map_nsmul, hV, Functor.map_zero]
  change c ^ (m + N - m) • V.obj.a.map (homOfLE (m.le_add_right N)).op = 0
  rw [Nat.add_sub_cancel_left, ← Category.comp_id (V.obj.a.map _), ← Preadditive.comp_nsmul]
  exact (congrArg (_ ≫ ·) h).trans comp_zero⟩

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

variable (S F E) in
/-- The systems of modules that are zero in the sense of Artin and Rees. -/
abbrev nullModule : ObjectProperty (Adic.ModuleSystem S F E) :=
  (nullSystem S F _).inverseImage (ObjectProperty.ι _)

/-- Exact sequences of modules are those of Weil systems. -/
theorem exists_shortExact_homMk {X Y Z : Adic.ModuleSystem S F E} {f : X.obj ⟶ Y.obj}
    {g : Y.obj ⟶ Z.obj} {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).ShortExact) :
    ∃ w : (ObjectProperty.homMk f : X ⟶ Y) ≫ (ObjectProperty.homMk g : Y ⟶ Z) = 0,
      (ShortComplex.mk _ _ w).ShortExact :=
  ⟨ObjectProperty.hom_ext _ w,
    { exact := (ShortComplex.exact_map_iff_of_faithful _ (Adic.IsModule ℓ).ι).1 h.exact
      mono_f := ((Adic.IsModule ℓ).ι).mono_of_mono_map h.mono_f
      epi_g := (Adic.IsModule ℓ).ι.epi_of_epi_map h.epi_g }⟩

/-- An adic system is the quotient of its later members by the powers of `ℓ`. -/
theorem isIso_of_comp_eq_transitionMap {T : Adic.ModuleSystem S F E} {N : ℕ}
    (hT : IsAdicSystem ℓ T.obj.obj.a)
    {L : WeilSystem S F (IntegerRing E)} {q : (laterMembers S F _ N).obj T.obj ⟶ L} [Epi q]
    (w : (scaledSystemMap S F _ ℓ).app _ ≫ q = 0) {φ : L ⟶ T.obj}
    (hφ : q ≫ φ = (transitionMap S F _ N).app T.obj) : IsIso φ := by
  have h (m : ℕᵒᵖ) : IsIso (((forgetSystem S F _).map φ).app m) := by
    have h₀ := (member m).map_epi q
    obtain ⟨w', h'⟩ := exact_map_of_isAdicSystem hT m.unop N
    have h₁ := (epi_map_and_smul_eq_zero hT m.unop N).1
    have h₂ : (member m).map q ≫ (member m).map φ =
        𝟙 _ ≫ T.obj.obj.a.map (homOfLE (m.unop.le_add_right N)).op :=
      ((member m).map_comp q φ).symm.trans ((congrArg (member m).map hφ).trans
        (Category.id_comp _).symm)
    have h₃ : (ℓ ^ m.unop • 𝟙 _) ≫ (member m).map q = 0 := ((member m).map_comp _ q).symm.trans
      ((congrArg (member m).map w).trans ((member m).map_zero _ _))
    exact @isIso_of_exact _ _ _ _ _ _ _ _ _ _ h₀ h₃ h₁ _ h' _ (IsIso.id _) _ h₂
  have : IsIso ((forgetSystem S F _).map φ) := NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso φ (forgetSystem S F _)

theorem isModule_of_epi {P Q : WeilSystem S F (IntegerRing E)} {q : P ⟶ Q} (hq : Epi q)
    (w : (scaledSystemMap S F _ ℓ).app P ≫ q = 0) : Adic.IsModule ℓ Q := by
  have := (scaledSystem S F (IntegerRing E) ℓ).map_epi q
  exact scaledSystemMap_app_eq_zero_iff.1 ((cancel_epi ((scaledSystem S F _ ℓ).map q)).1
    (((scaledSystemMap S F _ ℓ).naturality q).trans (w.trans comp_zero.symm)))

/-- An exact sequence of modules is composed of two short exact sequences. -/
theorem exists_shortExact {V' V T : Adic.ModuleSystem S F E} {f : V'.obj ⟶ V.obj}
    {g : V.obj ⟶ T.obj} {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) (hg : Epi g)
    (hf : nullSystem S F _ (kernel f)) :
    ∃ (W I : Adic.ModuleSystem S F E) (a : W ⟶ V') (b : V' ⟶ I) (c : I ⟶ V) (d : V ⟶ T)
      (w : a ≫ b = 0) (w' : c ≫ d = 0), (ShortComplex.mk a b w).ShortExact ∧
        (ShortComplex.mk c d w').ShortExact ∧ nullModule S F E W := by
  have w₁ : kernel.ι f ≫ kernel.lift g f w = 0 := by
    rw [← cancel_mono (kernel.ι g), Category.assoc, kernel.lift_ι, kernel.condition, zero_comp]
  obtain ⟨w₂, h₂⟩ := exists_shortExact_homMk
    (X := ⟨kernel f, (Adic.IsModule ℓ).prop_of_mono (kernel.ι f) V'.property⟩) (Y := V')
      (Z := ⟨kernel g, (Adic.IsModule ℓ).prop_of_mono (kernel.ι g) V.property⟩)
        (shortExact_kernel_lift h w₁)
  obtain ⟨w₃, h₃⟩ := exists_shortExact_homMk
    (X := ⟨kernel g, (Adic.IsModule ℓ).prop_of_mono (kernel.ι g) V.property⟩) (Y := V) (Z := T)
      (w := kernel.condition g) { exact := ShortComplex.exact_kernel g }
  exact ⟨_, _, _, _, _, _, w₂, w₃, h₂, h₃, hf⟩

section

variable {X : ShortComplex (WeilSystem S F (IntegerRing E))} (hX : X.ShortExact)
  (h : Mono (ℓ • 𝟙 X.X₂)) (h₂ : constantSystem S F _ X.X₂)
include h h₂

theorem isConstructible_snakeInput_snd (hV : Adic.IsModule ℓ (snakeInput
    (scaledSystemMap S F (IntegerRing E) ℓ) hX).L₃.X₂) (hV' : constructibleMembers S F _ (snakeInput
      (scaledSystemMap S F (IntegerRing E) ℓ) hX).L₃.X₂) :
    Weil.IsConstructible ℓ (snakeInput (scaledSystemMap S F (IntegerRing E) ℓ) hX).L₃.X₂.obj.a ∧
      Adic.IsTorsionFree (⟨_, hV⟩ : Adic.ModuleSystem S F E) :=
  let D := snakeInput (scaledSystemMap S F (IntegerRing E) ℓ) hX
  @isConstructible_and_isTorsionFree_of_exact _ _ _ _ _ _ _ _ _ _ _ ⟨_, hV⟩ X.X₂ h₂ h D.v₂₃.τ₂
    D.epi_v₂₃_τ₂ D.w₁₃_τ₂ D.exact_C₂_down hV'

theorem isConstructible_snakeInput_fst [FiniteDimensional ℚ_[ℓ] E] (h₃ : constantSystem S F _ X.X₃)
    (h' : constructibleMembers S F _ X.X₃) (hV : Adic.IsModule ℓ (snakeInput
      (scaledSystemMap S F (IntegerRing E) ℓ) hX).L₃.X₁) (hV' : constructibleMembers S F _
        (snakeInput (scaledSystemMap S F (IntegerRing E) ℓ) hX).L₃.X₂) :
    Weil.IsConstructible ℓ (snakeInput (scaledSystemMap S F (IntegerRing E) ℓ) hX).L₃.X₁.obj.a ∧
      Adic.IsTorsionFree (⟨_, hV⟩ : Adic.ModuleSystem S F E) := by
  let D := snakeInput (scaledSystemMap S F (IntegerRing E) ℓ) hX
  have hf := hX.mono_f
  have h₁ : constantSystem S F _ X.X₁ := prop_of_mono hX.exact hf h₂ h₃
  have hℓ : Mono (ℓ • 𝟙 X.X₁) := by
    have : Mono ((ℓ • 𝟙 X.X₁) ≫ X.f) := by
      rw [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id X.f,
        ← Preadditive.comp_nsmul]
      infer_instance
    exact mono_of_mono _ X.f
  have hD : Mono D.v₁₂.τ₂ := mono_scaledSystemMap_app h
  have hV'' : constructibleMembers S F _ D.L₃.X₁ :=
    prop_of_snakeInput D (P := constructibleMembers S F _) (fun m ↦ h' m) h' hV'
  exact @isConstructible_and_isTorsionFree_of_exact _ _ _ _ _ _ _ _ _ _ _ ⟨_, hV⟩ X.X₁ h₁ hℓ
    D.v₂₃.τ₁ D.epi_v₂₃_τ₁ D.w₁₃_τ₁ D.exact_C₁_down hV''

end

section

variable {T : Adic.ModuleSystem S F E} {N : ℕ}

/-- The later members of a constructible sheaf that a power of `ℓ` kills form a constant system. -/
theorem constantSystem_laterMembers (hT : Weil.IsConstructible ℓ T.obj.obj.a)
    (hN : ℓ ^ N • 𝟙 T.obj = 0) : constantSystem S F _ ((laterMembers S F _ N).obj T.obj) := fun m ↦
  isIso_map_of_smul_eq_zero (H := T.obj.obj.a) (fun m ↦ (hT m).2.2) (fun m ↦ by
    have h : ℓ ^ N • 𝟙 ((member m).obj T.obj) = 0 := by
      rw [← (member m).map_id, ← Functor.map_nsmul, hN, Functor.map_zero]
    exact h) (Nat.add_le_add_right m.le_succ N) (N.le_add_left m)

/-- They are a quotient of a constant system without torsion. -/
theorem exists_epi_constantSystem [FiniteDimensional ℚ_[ℓ] E]
    (hT : Weil.IsConstructible ℓ T.obj.obj.a) (hN : ℓ ^ N • 𝟙 T.obj = 0) :
    ∃ (P : WeilSystem S F (IntegerRing E)) (p : P ⟶ (laterMembers S F _ N).obj T.obj),
      Epi p ∧ Mono (ℓ • 𝟙 P) ∧ constantSystem S F _ P ∧
        ∀ (V : Adic.ModuleSystem S F E) (q : P ⟶ V.obj) (_ : Epi q)
          (w : (scaledSystemMap S F _ ℓ).app P ≫ q = 0), (ShortComplex.mk _ _ w).Exact →
            constructibleMembers S F _ V.obj := by
  have hT' : constructibleMembers S F _ ((laterMembers S F _ N).obj T.obj) := fun m ↦
    (isConstructible_iff.1 hT).1 _
  obtain ⟨P, p, η, hp, hP, hη, hη'⟩ := exists_epi_free (c := ℓ) (fun x hx ↦
    (mul_eq_zero.1 ((nsmul_eq_mul ℓ x).symm.trans hx)).resolve_left
      (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)) ((laterMembers S F _ N).obj T.obj)
  exact ⟨P, p, hp, hP, fun m ↦ isIso_map_of_free hη hη' _ (constantSystem_laterMembers hT hN m),
    fun V q hq w h' ↦ constructibleMembers_of_free hT' hη h'⟩

/-- The snake lemma for the quotients by the powers of `ℓ`. -/
theorem exists_exact_of_snakeInput {X : ShortComplex (WeilSystem S F (IntegerRing E))}
    (hX : X.ShortExact) (hN : ℓ ^ N • 𝟙 X.X₃ = 0)
    (φ : (snakeInput (scaledSystemMap S F (IntegerRing E) ℓ) hX).L₃.X₃ ≅ T.obj) :
    ∃ (h₁ : Adic.IsModule ℓ (snakeInput (scaledSystemMap S F (IntegerRing E) ℓ) hX).L₃.X₁)
      (h₂ : Adic.IsModule ℓ (snakeInput (scaledSystemMap S F (IntegerRing E) ℓ) hX).L₃.X₂)
      (W I : Adic.ModuleSystem S F E) (a : W ⟶ ⟨_, h₁⟩) (b : ⟨_, h₁⟩ ⟶ I) (c : I ⟶ ⟨_, h₂⟩)
      (d : ⟨_, h₂⟩ ⟶ T) (w : a ≫ b = 0) (w' : c ≫ d = 0), (ShortComplex.mk a b w).ShortExact ∧
        (ShortComplex.mk c d w').ShortExact ∧ nullModule S F E W := by
  let D := snakeInput (scaledSystemMap S F (IntegerRing E) ℓ) hX
  have w : D.L₃.f ≫ D.L₃.g ≫ φ.hom = 0 := by
    rw [← Category.assoc, D.L₃.zero, zero_comp]
  let ψ : D.L₃ ⟶ .mk D.L₃.f (D.L₃.g ≫ φ.hom) w := { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := φ.hom }
  have : Mono ψ.τ₃ := inferInstanceAs (Mono φ.hom)
  have : IsIso ψ.τ₂ := IsIso.id _
  have : Epi ψ.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have h : (ShortComplex.mk D.L₃.f (D.L₃.g ≫ φ.hom) w).Exact :=
    (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).1 D.L₃_exact
  have hg : Epi D.L₃.g := @ShortComplex.SnakeInput.epi_L₃_g _ _ _ D hX.epi_g
  exact ⟨isModule_of_epi D.epi_v₂₃_τ₁ D.w₁₃_τ₁, isModule_of_epi D.epi_v₂₃_τ₂ D.w₁₃_τ₂,
    exists_shortExact (V' := ⟨_, _⟩) (V := ⟨_, _⟩) h (epi_comp _ _)
      (prop_kernel_of_snakeInput D (nullSystem_scaledSystem hN))⟩

/-- A constructible sheaf that a power of `ℓ` kills is the quotient of one without torsion by
another, up to systems that are zero in the sense of Artin and Rees. -/
theorem exists_torsion_resolution [FiniteDimensional ℚ_[ℓ] E]
    (hT : Weil.IsConstructible ℓ T.obj.obj.a) (hN : ℓ ^ N • 𝟙 T.obj = 0) :
    ∃ (W V' I V : Adic.ModuleSystem S F E) (a : W ⟶ V') (b : V' ⟶ I) (c : I ⟶ V) (d : V ⟶ T)
      (w : a ≫ b = 0) (w' : c ≫ d = 0), (ShortComplex.mk a b w).ShortExact ∧
        (ShortComplex.mk c d w').ShortExact ∧ nullModule S F E W ∧
          (Weil.IsConstructible ℓ V'.obj.obj.a ∧ Adic.IsTorsionFree V') ∧
            Weil.IsConstructible ℓ V.obj.obj.a ∧ Adic.IsTorsionFree V := by
  obtain ⟨P, p, hp, hP, hP', h⟩ := exists_epi_constantSystem hT hN
  have hX : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  have hN' : ℓ ^ N • 𝟙 ((laterMembers S F _ N).obj T.obj) = 0 := by
    rw [← (laterMembers S F _ N).map_id, ← Functor.map_nsmul, hN, Functor.map_zero]
  let τ := scaledSystemMap S F (IntegerRing E) ℓ
  let D := snakeInput τ hX
  let t : (laterMembers S F _ N).obj T.obj ⟶ T.obj := (transitionMap S F _ N).app T.obj
  have ht : τ.app ((laterMembers S F _ N).obj T.obj) ≫ t = 0 := (τ.naturality t).symm.trans
    ((congrArg (_ ≫ ·) (scaledSystemMap_app_eq_zero T)).trans comp_zero)
  let φ : D.L₃.X₃ ⟶ T.obj := D.exact_C₃_down.desc t ht
  have hφ : D.v₂₃.τ₃ ≫ φ = t := D.exact_C₃_down.g_desc t ht
  have : IsIso φ := @isIso_of_comp_eq_transitionMap _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun m ↦ (hT m).2.2) _ _ D.epi_v₂₃_τ₃ D.w₁₃_τ₃ _ hφ
  obtain ⟨h₁, h₂, W, I, a, b, c, d, w, w', h₃, h₄, h₅⟩ :=
    exists_exact_of_snakeInput hX hN' (asIso φ)
  have hV : constructibleMembers S F _ D.L₃.X₂ :=
    h ⟨_, h₂⟩ D.v₂₃.τ₂ D.epi_v₂₃_τ₂ D.w₁₃_τ₂ D.exact_C₂_down
  exact ⟨W, _, I, _, a, b, c, d, w, w', h₃, h₄, h₅,
    isConstructible_snakeInput_fst hX hP hP' (constantSystem_laterMembers hT hN)
      (fun m ↦ (isConstructible_iff.1 hT).1 _) h₁ hV,
        isConstructible_snakeInput_snd hX hP hP' h₂ hV⟩

end

end Supplements.WebsterWilliamson
