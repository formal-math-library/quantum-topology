import Canon.Lemmas.StatementNotions.WebsterWilliamson.RepresentedDerived
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.PowerSystem
import Canon.StatementNotions.WebsterWilliamson.WeilHypercohomology

/-!
# Maps from constant `ℓ`-adic sheaves

The maps from a constant `ℓ`-adic Weil sheaf of rank one to the shifts of a constructible complex
have exact sequences with the derived global sections over the algebraic closure. The coefficients
are the integers of a finite extension of the `ℓ`-adic numbers.

## Main results

* `WebsterWilliamson.Weil.exists_adicPushforward_equiv`: the derived global sections are the maps
  from the regular Weil sheaf.
* `WebsterWilliamson.Weil.exists_exact_adicPushforward`: the exact sequences.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section

variable {R C D : Type*} [Ring R] [Category* C] [Preadditive C] [Linear R C] [HasShift C ℤ]
  [Category* D] [Preadditive D] [Linear R D] [HasShift D ℤ] (G : C ⥤ D) [G.CommShift ℤ] [G.Linear R]
  {P : C} {j : ℤ}

/-- A functor that is bijective on the maps to a shift of an object is bijective on the maps to the
shift of its value. -/
theorem exists_map_shift_equiv [G.Additive] {L : C}
    (h : Function.Bijective (G.map : (P ⟶ L⟦j⟧) → _)) :
    ∃ e : (P ⟶ L⟦j⟧) ≃ₗ[R] (G.obj P ⟶ (G.obj L)⟦j⟧), ∀ θ x, e (θ ≫ x) = G.map θ ≫ e x :=
  ⟨(LinearEquiv.ofBijective (G.mapLinearMap R) h).trans
    (Linear.homCongr R (.refl _) ((G.commShiftIso j).app L)), fun θ x ↦ by
      change (𝟙 _ ≫ G.map _) ≫ _ = _ ≫ (𝟙 _ ≫ G.map _) ≫ _
      rw [Category.id_comp, Category.id_comp, Functor.map_comp, Category.assoc]⟩

end

/-- Let an object `P` represent a functor with values in representations in degree `j`. If an
essentially surjective functor is bijective on the maps from `P`, then its value on `P` represents
the induced functor. -/
theorem exists_shift_equiv_of_essSurj {R Γ C D : Type*} [CommRing R] [Monoid Γ] [Category* C]
    [Preadditive C] [Linear R C] [HasShift C ℤ] [Category* D] [Preadditive D] [Linear R D]
    [HasShift D ℤ] (G : C ⥤ D) [G.CommShift ℤ] [G.Additive] [G.Linear R] [G.EssSurj] {P : C} {j : ℤ}
    (h : ∀ L : C, Function.Bijective (G.map : (P ⟶ L⟦j⟧) → _)) {H : C ⥤ Rep R Γ} {H' : D ⥤ Rep R Γ}
    (i : G ⋙ H' ≅ H) {θ : P ⟶ P} {g : Γ} (h' : ∀ L : C, ∃ e : (P ⟶ L⟦j⟧) ≃ₗ[R] H.obj L,
      ∀ x, e (θ ≫ x) = (H.obj L).ρ g (e x)) (K : D) :
    ∃ e : (G.obj P ⟶ K⟦j⟧) ≃ₗ[R] H'.obj K, ∀ x, e (G.map θ ≫ x) = (H'.obj K).ρ g (e x) := by
  obtain ⟨L, ⟨f⟩⟩ := Functor.EssSurj.mem_essImage (F := G) K
  obtain ⟨e, he⟩ := h' L
  obtain ⟨e', he'⟩ := exists_map_shift_equiv (R := R) G (h L)
  let f' := Representation.equivOfIso ((i.app L).symm ≪≫ H'.mapIso f)
  let e'' := Linear.homCongr R (.refl (G.obj P)) ((shiftFunctor D j).mapIso f)
  refine ⟨e''.symm.trans (e'.symm.trans (e.trans f'.toLinearEquiv)), fun x ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e''.surjective x
  obtain ⟨x, rfl⟩ := e'.surjective x
  have h₁ : G.map θ ≫ e'' (e' x) = e'' (e' (θ ≫ x)) := by
    rw [he']
    change _ ≫ (𝟙 _ ≫ _) ≫ _ = (𝟙 _ ≫ _) ≫ _
    simp
  simp only [LinearEquiv.trans_apply, h₁, LinearEquiv.symm_apply_apply, he]
  exact congr($(f'.isIntertwining' g) (e x))

section

variable {R A D : Type*} [CommRing R] [Category* A] [Abelian A] [Linear R A] [HasDerivedCategory A]
  [Category* D] [Preadditive D] [Linear R D] (G : Plus A ⥤ D) [G.Linear R] {P : A} {θ : P ⟶ P}
  {u : R}

theorem sub_smul_comp_eq [G.Additive] {L : D} {M : Type*} [AddCommGroup M] [Module R M]
    {φ : Module.End R M} (e : (G.obj ((Plus.singleFunctor A 0).obj P) ⟶ L) ≃ₗ[R] M)
    (he : ∀ x, e (G.map ((Plus.singleFunctor A 0).map θ) ≫ x) = φ (e x)) :
    (φ - u • 1) ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ
      Linear.leftComp R L (G.map ((Plus.singleFunctor A 0).map (θ - u • 𝟙 P))) := by
  let Q := (Plus.singleFunctor A 0).obj P
  have h : (Plus.singleFunctor A 0).map (u • 𝟙 P) = u • 𝟙 Q :=
    Plus.ι.map_injective (((singleFunctor A 0).map_smul u (𝟙 P)).trans
      ((congrArg (u • ·) ((singleFunctor A 0).map_id P)).trans (Plus.ι.map_smul u (𝟙 Q)).symm))
  refine LinearMap.ext fun x ↦ ?_
  have h' : G.map ((Plus.singleFunctor A 0).map (θ - u • 𝟙 P)) ≫ x =
      G.map ((Plus.singleFunctor A 0).map θ) ≫ x - u • x := by
    rw [Functor.map_sub, Functor.map_sub, Preadditive.sub_comp, h, Functor.map_smul,
      CategoryTheory.Functor.map_id, Linear.smul_comp, Category.id_comp]
  exact ((congrArg e h').trans ((map_sub e _ _).trans
    (congrArg₂ (· - ·) (he x) (map_smul e u x)))).symm

variable [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Linear R] [Pretriangulated D] [G.CommShift ℤ] [G.IsTriangulated]

/-- Let `Z` be the cokernel of an injective map from `X` to the cokernel of `θ - u`, for an
injective difference of an endomorphism `θ` of `P` and a number `u`. If there are no maps from `X`
to the shifts of an object, then the maps from `Z` have exact sequences with those from `P`. -/
theorem exists_exact_of_equiv {X Y Z : A} {i : X ⟶ Y} {π : Y ⟶ Z}
    (h : ∃ w, (ShortComplex.mk i π w).ShortExact)
    (h' : ∃ (g : P ⟶ Y) (w : _), (ShortComplex.mk (θ - u • 𝟙 P) g w).ShortExact) {L : D}
    (hX : ∀ (a : ℤ) (f : G.obj ((Plus.singleFunctor A 0).obj X) ⟶ L⟦a⟧), f = 0) {a b : ℤ}
    (hab : a + 1 = b) {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    {φ : Module.End R M} {ψ : Module.End R N}
    (e : ∃ e : (G.obj ((Plus.singleFunctor A 0).obj P) ⟶ L⟦a⟧) ≃ₗ[R] M, ∀ x,
      e (G.map ((Plus.singleFunctor A 0).map θ) ≫ x) = φ (e x))
    (e' : ∃ e : (G.obj ((Plus.singleFunctor A 0).obj P) ⟶ L⟦b⟧) ≃ₗ[R] N, ∀ x,
      e (G.map ((Plus.singleFunctor A 0).map θ) ≫ x) = ψ (e x)) :
    ∃ (δ : M →ₗ[R] (G.obj ((Plus.singleFunctor A 0).obj Z) ⟶ L⟦b⟧))
      (ε : (G.obj ((Plus.singleFunctor A 0).obj Z) ⟶ L⟦b⟧) →ₗ[R] N),
      Function.Exact (φ - u • 1 : Module.End R M) δ ∧ Function.Exact δ ε ∧
        Function.Exact ε (ψ - u • 1 : Module.End R N) := by
  obtain ⟨w, h⟩ := h
  obtain ⟨g, w', h'⟩ := h'
  obtain ⟨_, hT⟩ := exists_singleFunctor_distinguished h
  obtain ⟨_, hT'⟩ := exists_singleFunctor_distinguished h'
  obtain ⟨δ, ε, h₁, h₂, h₃⟩ := exists_exact_maps (R := R) (G.map_distinguished _ hT)
    (G.map_distinguished _ hT') hX hab
  obtain ⟨e, he⟩ := e
  obtain ⟨e', he'⟩ := e'
  let δ' := δ ∘ₗ e.symm.toLinearMap
  let ε' := e'.toLinearMap ∘ₗ ε
  have hδ : δ' ∘ₗ e.toLinearMap = (LinearEquiv.refl R _).toLinearMap ∘ₗ δ :=
    LinearMap.ext fun x ↦ congrArg δ (e.symm_apply_apply x)
  have hε : ε' ∘ₗ (LinearEquiv.refl R _).toLinearMap = e'.toLinearMap ∘ₗ ε := rfl
  exact ⟨δ', ε', (Function.Exact.iff_of_ladder_linearEquiv (sub_smul_comp_eq G e he) hδ).2 h₁,
    (Function.Exact.iff_of_ladder_linearEquiv hδ hε).2 h₂,
      (Function.Exact.iff_of_ladder_linearEquiv hε (sub_smul_comp_eq G e' he')).2 h₃⟩

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

/-- The regular Weil sheaf has the same maps to complexes of projective systems and to complexes of
`ℓ`-adic sheaves. -/
theorem bijective_map_regularSystem [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]
    (L : Plus (WeilSystem S F R)) : Function.Bijective ((AdicComplex.of S F R).map :
      ((Plus.singleFunctor _ 0).obj (Weil.regularSystem S F R) ⟶ L) → _) := by
  have h ⦃N : Plus (WeilSystem S F R)⦄ (f : (Plus.singleFunctor _ 0).obj
      (Weil.regularSystem S F R) ⟶ N) (hN : cohomologyProperty (nullSystem S F R) N) :
      ∃ m : ℕ, 1 ^ m • f = 0 :=
    exists_smul_eq_zero_of_comp_transitionMap (fun r ↦ ⟨𝟙 _, by
      rw [one_pow, one_smul]
      exact ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext (funext fun m ↦
        (Category.id_comp _).trans ((Weil.constantSheaf S F R).map_id _))))⟩) f hN
  refine ⟨(injective_iff_map_eq_zero (AdicComplex.of S F R).mapAddHom).2 fun f hf ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨m, hm⟩ := exists_smul_eq_zero_of_map_eq_zero (AdicComplex.of S F R) h hf
    rwa [one_pow, one_smul] at hm
  · obtain ⟨m, f, hf⟩ := exists_map_eq_smul (AdicComplex.of S F R) h g
    exact ⟨f, by rwa [one_pow, one_smul] at hf⟩

namespace Weil

variable [IsAlgClosure k F]

/-- The maps from the regular Weil sheaf to the shifts of an `ℓ`-adic complex are its derived global
sections, with the same Frobenius automorphism. -/
theorem exists_adicPushforward_equiv {R : Type} [CommRing R] (K : AdicComplex S F R) (j : ℤ) :
    ∃ e : ((AdicComplex.of S F R).obj ((Plus.singleFunctor _ 0).obj (regularSystem S F R)) ⟶ K⟦j⟧)
        ≃ₗ[R] (adicPushforward S F R j).obj K,
      ∀ x, e ((AdicComplex.of S F R).map ((Plus.singleFunctor _ 0).map (translation S F R)) ≫ x) =
        ((adicPushforward S F R j).obj K).ρ (.ofAdd 1) (e x) := by
  let _ := HasDerivedCategory.standard (Rep.{1} R (Multiplicative ℤ))
  have := Localization.essSurj (AdicComplex.of S F R) (cohomologyProperty (nullSystem S F R)).trW
  refine exists_shift_equiv_of_essSurj _ (fun _ ↦ bijective_map_regularSystem _)
    (adicPushforwardIso S F R j) (fun L ↦ ?_) K
  obtain ⟨e, -, he⟩ := exists_shiftedHom_linearEquiv (G := pushforward S F R) (j := j)
    (e := regularSection S F R 0) bijective_map_regularSection rfl (g := .ofAdd 1)
      (θ := translation S F R) ((Subtype.ext (funext₂ fun _ p ↦ LocallyConstant.ext
        (X := PrimeSpectrum p.unop.ring) fun _ ↦ Finsupp.domLCongr_single (R := R)
          (Equiv.addRight (1 : ℤ)) 0 (1 : R))).trans (frobenius_regularSection S F R 0).symm)
  obtain ⟨e', he'⟩ := exists_map_shift_equiv (R := R) Plus.ι
    (P := (Plus.singleFunctor _ 0).obj (regularSystem S F R)) (L := L) (j := j)
    ⟨Plus.ι.map_injective, Plus.ι.map_surjective⟩
  exact ⟨e'.trans (e L), fun x ↦ (congrArg (e L) (he' _ x)).trans (he L _)⟩

variable [S.IsAlgebraic] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

variable (S F E) in
/-- The constant `ℓ`-adic Weil sheaf of rank one over the ring of integers, on which the geometric
Frobenius automorphism acts by the unit `u`. -/
abbrev adicRankOne (u : (IntegerRing E)ˣ) : AdicComplex S F (IntegerRing E) :=
  (AdicComplex.of S F _).obj
    ((Plus.singleFunctor _ 0).obj (constantSystem S F (scalarAut (adicQuotients ℓ _) u)))

/-- The difference of the generator of the integers and a number, on a representation. -/
def frobeniusSub {R : Type*} [CommRing R] (V : Rep.{1} R (Multiplicative ℤ)) (u : R) :
    Module.End R V :=
  V.ρ (.ofAdd 1) - u • 1

/-- The maps from a constant `ℓ`-adic Weil sheaf of rank one to the shifts of a constructible
complex have exact sequences with the derived global sections. -/
theorem exists_exact_adicPushforward [NeZero (ℓ : k)] (u : (IntegerRing E)ˣ)
    {K : AdicComplex S F (IntegerRing E)} (hK : constructibleComplex S F E K) {i j : ℤ}
    (hij : i + 1 = j) :
    ∃ (δ : (adicPushforward S F _ i).obj K →ₗ[IntegerRing E] (adicRankOne S F E u ⟶ K⟦j⟧))
      (ε : (adicRankOne S F E u ⟶ K⟦j⟧) →ₗ[IntegerRing E] (adicPushforward S F _ j).obj K),
      Function.Exact (frobeniusSub ((adicPushforward S F _ i).obj K) u) δ ∧ Function.Exact δ ε ∧
        Function.Exact ε (frobeniusSub ((adicPushforward S F _ j).obj K) u) :=
  exists_exact_of_equiv (AdicComplex.of S F _)
    (exists_shortExact_quotients S F (Fact.out : ℓ.Prime).ne_zero u)
      (exists_shortExact_regularSystem S F u) (fun _ f ↦ eq_zero_of_constructibleComplex u hK f) hij
        (exists_adicPushforward_equiv K i) (exists_adicPushforward_equiv K j)

end Weil

end WebsterWilliamson
