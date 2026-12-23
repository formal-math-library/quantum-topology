import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Abelian
import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Functors
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteFiltrations
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Independent
import Canon.StatementNotions.WebsterWilliamson.WeilHypercohomology

/-!
# Finite filtrations after an extension of scalars

Let `C` be an abelian category that is linear over a principal ideal ring `O`, and `A` a field of
characteristic zero that is algebraic over `O`. A map `φ` from an object `V` of `C` to an object `W`
of the extension of scalars of `C` to `A` can have a kernel without killing any map of `C` to `V`.
Then `V` inherits finite filtrations from `W`.

## Main definitions

* `WebsterWilliamson.ScalarExtension.IsRationallyMono φ`: the map `φ` kills no map of `C`.

## Main results

* `WebsterWilliamson.ScalarExtension.exists_isRationallyMono`: each object `W` is a direct summand
  of an object of `C` with such a map to `W`.
* `WebsterWilliamson.ScalarExtension.HasFiniteFiltration.of_isRationallyMono`: finite filtrations.
-/

open CategoryTheory Idempotents Limits TensorProduct StatementNotions.WebsterWilliamson

noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts

namespace WebsterWilliamson.ScalarExtension

section

variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {C : Type*} [Category* C]
  [Preadditive C] [Linear O C]

/-- The map `φ` after the extension of scalars kills no map of the category: it is a linear
combination of maps `g` with independent coefficients, and only zero maps become zero after all of
these. -/
def IsRationallyMono {V : C} {W : Karoubi (ScalarExtension O A C)}
    (φ : (ofKaroubi O A C).obj V ⟶ W) : Prop :=
  ∃ (Z : C) (i : W ⟶ (ofKaroubi O A C).obj Z) (n : ℕ) (b : Fin n → A) (g : Fin n → (V ⟶ Z)),
    Mono i ∧ LinearIndependent O b ∧ (∀ ⦃T : C⦄ (t : T ⟶ V), (∀ s, t ≫ g s = 0) → t = 0) ∧
      φ ≫ i = ∑ s, b s • (ofKaroubi O A C).map (g s)

/-- The value of the maps of representations at an element. -/
def evalAt {K H : Type} [CommRing K] [Monoid H] {M N : Rep.{1} K H} (v : M) : (M ⟶ N) →+ N where
  toFun f := f.hom v
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A map that kills no map of the category kills no element of a representation that the category
has, but torsion. -/
theorem IsRationallyMono.map_ne_zero [HasFiniteBiproducts C] [Fact (IsField A)] [FaithfulSMul O A]
    {H : Type} [Monoid H] (J : C ⥤ Rep.{1} O H) [J.Additive] [J.PreservesMonomorphisms]
    (G : Karoubi (ScalarExtension O A C) ⥤ Rep.{1} A H) [G.Additive] [G.Linear A]
    (e : ofKaroubi O A C ⋙ G ≅ J ⋙ extendRep O A H) {V : C} {W : Karoubi (ScalarExtension O A C)}
    {φ : (ofKaroubi O A C).obj V ⟶ W} (h : IsRationallyMono φ) {x : J.obj V}
    (hx : (1 : A) ⊗ₜ[O] x ≠ 0) : (G.map φ).hom ((e.inv.app V).hom ((1 : A) ⊗ₜ[O] x)) ≠ 0 :=
  fun h₀ ↦ by
  let : Field A := (Fact.out : IsField A).toField
  have := IsDomain.of_faithfulSMul O A
  have := flat_of_isField O A
  obtain ⟨Z, i, n, b, g, _, hb, hg, h⟩ := h
  have h₁ : (G.map (φ ≫ i)).hom ((e.inv.app V).hom ((1 : A) ⊗ₜ[O] x)) = 0 := by
    rw [G.map_comp]
    exact (congrArg (G.map i).hom h₀).trans (map_zero _)
  rw [h, G.map_sum] at h₁
  have h₂ (s : Fin n) : (G.map (b s • (ofKaroubi O A C).map (g s))).hom
      ((e.inv.app V).hom ((1 : A) ⊗ₜ[O] x)) =
        (e.inv.app Z).hom (b s ⊗ₜ[O] (J.map (g s)).hom x) := by
    rw [G.map_smul]
    refine (congrArg (b s • ·) (congr($(e.inv.naturality (g s)).hom
      ((1 : A) ⊗ₜ[O] x))).symm).trans ?_
    refine (map_smul (e.inv.app Z).hom (b s) _).symm.trans (congrArg (e.inv.app Z).hom ?_)
    exact (smul_tmul' (b s) (1 : A) _).trans (congrArg (· ⊗ₜ[O] _) (mul_one (b s)))
  let t (s : Fin n) : (J ⋙ extendRep O A H).obj Z := b s ⊗ₜ[O] (J.map (g s)).hom x
  have h₃ : (e.inv.app Z).hom (∑ s, t s) = 0 := by
    rw [map_sum, ← h₁]
    let v : G.obj ((ofKaroubi O A C).obj V) := (e.inv.app V).hom ((1 : A) ⊗ₜ[O] x)
    exact (Finset.sum_congr rfl fun s _ ↦ (h₂ s).symm).trans
      (map_sum (evalAt (N := G.obj ((ofKaroubi O A C).obj Z)) v) _ _).symm
  have h₄ := (injective_iff_map_eq_zero (e.inv.app Z).hom).1
    ((Rep.mono_iff_injective _).1 inferInstance) _ h₃
  let γ : V ⟶ ⨁ fun _ : Fin n ↦ Z := biproduct.lift g
  have : Mono γ := Preadditive.mono_of_cancel_zero _ fun t ht ↦ hg t fun s ↦ by
    simpa [γ] using congr($ht ≫ biproduct.π _ s)
  have h₅ : (J.map γ).hom x ∈ Submodule.torsion O (J.obj (⨁ fun _ : Fin n ↦ Z)) := by
    have : (J.map γ).hom x = ∑ s, (J.map (biproduct.ι (fun _ : Fin n ↦ Z) s)).hom
        ((J.map (g s)).hom x) := by
      have h₆ : J.map γ = ∑ s, J.map (g s) ≫ J.map (biproduct.ι (fun _ : Fin n ↦ Z) s) := by
        simp_rw [← J.map_comp]
        rw [← J.map_sum, ← biproduct.lift_eq]
      exact (congrArg (evalAt x) h₆).trans (map_sum (evalAt x) _ _)
    rw [this]
    refine Submodule.sum_mem _ fun s _ ↦ ?_
    obtain ⟨r, hr, hr'⟩ := exists_smul_eq_zero_of_sum_tmul hb h₄ s
    exact ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩, (map_smul _ r _).symm.trans
      ((congrArg _ hr').trans (map_zero _))⟩
  obtain ⟨⟨r, hr⟩, hr'⟩ := h₅
  have h₆ : r • x = 0 := (Rep.mono_iff_injective (J.map γ)).1 inferInstance
    ((map_smul (J.map γ).hom r x).trans (hr'.trans (map_zero _).symm))
  obtain ⟨c, hc⟩ := (Fact.out : IsField A).mul_inv_cancel
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective O A)).2 (nonZeroDivisors.ne_zero hr))
  refine hx ?_
  rw [← one_smul A ((1 : A) ⊗ₜ[O] x), ← hc, mul_comm, mul_smul, algebraMap_smul, ← tmul_smul, h₆,
    tmul_zero, smul_zero]

/-- Each map after the extension of scalars is a linear combination with independent
coefficients. -/
theorem exists_sum_smul_map [IsPrincipalIdealRing O] [Fact (IsField A)] [FaithfulSMul O A] {V Z : C}
    (φ : (ofKaroubi O A C).obj V ⟶ (ofKaroubi O A C).obj Z) :
    ∃ (n : ℕ) (b : Fin n → A) (g : Fin n → (V ⟶ Z)), LinearIndependent O b ∧
      φ = ∑ s, b s • (ofKaroubi O A C).map (g s) := by
  let : Field A := (Fact.out : IsField A).toField
  have := IsDomain.of_faithfulSMul O A
  obtain ⟨n, b, g, hb, h⟩ := exists_sum_tmul_eq (O := O) (K := A) (Q := V ⟶ Z) φ.f
  refine ⟨n, b, g, hb, Karoubi.hom_ext _ _ (h.symm.trans ?_)⟩
  rw [Karoubi.sum_hom]
  exact Finset.sum_congr rfl fun s _ ↦ congrArg (· ⊗ₜ[O] g s) (mul_one (b s)).symm

/-- The identity kills no map of the category. -/
theorem isRationallyMono_id [Fact (IsField A)] [FaithfulSMul O A] (V : C) :
    IsRationallyMono (𝟙 ((ofKaroubi O A C).obj V)) :=
  have := (Fact.out : IsField A).isDomain
  have := IsDomain.of_faithfulSMul O A
  ⟨V, 𝟙 _, 1, fun _ ↦ 1, fun _ ↦ 𝟙 V, inferInstance, .of_subsingleton 0 one_ne_zero,
    fun T t h ↦ by simpa using h 0, by simp⟩

end

variable {O A : Type} [CommRing O] [IsPrincipalIdealRing O] [CommRing A] [Fact (IsField A)]
  [CharZero A] [Algebra O A] [FaithfulSMul O A] [Algebra.IsAlgebraic O A] {C : Type*} [Category* C]
  [Abelian C] [Linear O C]

/-- Let a map after the extension of scalars kill no map of the category. Then the source has a
finite filtration, if the target has one. -/
theorem HasFiniteFiltration.of_isRationallyMono {Q : ObjectProperty C} [Q.IsClosedUnderSubobjects]
    {Q' : ObjectProperty (Karoubi (ScalarExtension O A C))} (h₀ : ∀ W, IsZero W → Q' W)
    (hQ : ∀ {V : C} {W : Karoubi (ScalarExtension O A C)} (φ : (ofKaroubi O A C).obj V ⟶ W),
      IsRationallyMono φ → Q' W → Q V) {W : Karoubi (ScalarExtension O A C)}
    (hW : HasFiniteFiltration Q' W) {V : C} (φ : (ofKaroubi O A C).obj V ⟶ W)
    (hφ : IsRationallyMono φ) : HasFiniteFiltration Q V := by
  let R : ObjectProperty (Karoubi (ScalarExtension O A C)) := fun W ↦
    ∀ ⦃V : C⦄ (φ : (ofKaroubi O A C).obj V ⟶ W), IsRationallyMono φ → HasFiniteFiltration Q V
  have : R.IsClosedUnderIsomorphisms := ⟨fun {X Y} e h V φ ⟨Z, i, n, b, g, _, hb, hg, h'⟩ ↦
    h (φ ≫ e.inv) ⟨Z, e.hom ≫ i, n, b, g, inferInstance, hb, hg, by simpa using h'⟩⟩
  refine hW.induction (R := R) (fun W hW V φ hφ ↦ hasFiniteFiltration_of_prop (hQ φ hφ (h₀ W hW)))
    (fun {T} hT h₁ h₃ V φ hφ ↦ ?_) φ hφ
  obtain ⟨Z, i, n, b, g, _, hb, hg, h⟩ := hφ
  have := hT.mono_f
  have := hT.epi_g
  let r : Retract T.X₃ ((ofKaroubi O A C).obj T.X₃.X.obj) := T.X₃.retract
  have hr : Mono r.i := inferInstance
  obtain ⟨n₃, b₃, g₃, hb₃, h'⟩ := exists_sum_smul_map (φ ≫ T.g ≫ r.i)
  let γ : V ⟶ ⨁ fun _ : Fin n₃ ↦ T.X₃.X.obj := biproduct.lift g₃
  have hγ (s) : γ ≫ biproduct.π _ s = g₃ s := biproduct.lift_π _ _
  let P : ShortComplex C := .mk (kernel.ι γ) (Abelian.coimage.π γ) (cokernel.condition _)
  have hP : P.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  have hP' := hP.map_of_exact (ofKaroubi O A C)
  have := hP'.epi_g
  have h₄ : ((ofKaroubi O A C).map (kernel.ι γ) ≫ φ) ≫ T.g = 0 := by
    rw [← cancel_mono r.i, Category.assoc, Category.assoc, h', Preadditive.comp_sum, zero_comp]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [Linear.comp_smul, ← Functor.map_comp, ← hγ, kernel.condition_assoc, zero_comp,
      Functor.map_zero, smul_zero]
  have h₅ := hT.exact.lift_f _ h₄
  have h₆ : (ofKaroubi O A C).map (kernel.ι γ) ≫ φ ≫ T.g = 0 :=
    (Category.assoc _ _ _).symm.trans h₄
  let φ'' : (ofKaroubi O A C).obj (Abelian.coimage γ) ⟶ T.X₃ := hP'.exact.desc (φ ≫ T.g) h₆
  have h₇ : (ofKaroubi O A C).map (Abelian.coimage.π γ) ≫ φ'' = φ ≫ T.g :=
    hP'.exact.g_desc (φ ≫ T.g) h₆
  refine (HasFiniteFiltration Q).prop_X₂_of_shortExact hP (h₁ (hT.exact.lift _ h₄)
    ⟨Z, T.f ≫ i, n, b, fun s ↦ kernel.ι γ ≫ g s, inferInstance, hb, fun _ t ht ↦ ?_, ?_⟩)
    (hasFiniteFiltration_of_prop (hQ φ'' ⟨_, r.i, n₃, b₃,
      fun s ↦ Abelian.factorThruCoimage γ ≫ biproduct.π _ s, hr, hb₃, fun _ t ht ↦ ?_, ?_⟩ h₃))
  · rw [← cancel_mono (kernel.ι γ), zero_comp]
    exact hg _ fun s ↦ (Category.assoc _ _ _).trans (ht s)
  · rw [← Category.assoc, h₅, Category.assoc, h, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [Linear.comp_smul, Functor.map_comp]
  · rw [← cancel_mono (Abelian.factorThruCoimage γ), zero_comp]
    ext s
    simpa using ht s
  · have : Epi ((ofKaroubi O A C).map (Abelian.coimage.π γ)) := hP'.epi_g
    rw [← cancel_epi ((ofKaroubi O A C).map (Abelian.coimage.π γ)), ← Category.assoc, h₇,
      Category.assoc, h', Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Linear.comp_smul, ← Functor.map_comp, ← Category.assoc, Abelian.coimage.fac, hγ]

/-- Each object after the extension of scalars is a direct summand of an object of the category, and
a map from this object to it kills no map of the category. -/
theorem exists_isRationallyMono (W : Karoubi (ScalarExtension O A C)) :
    ∃ (V : C) (φ : (ofKaroubi O A C).obj V ⟶ W), IsRationallyMono φ ∧
      Nonempty (Retract W ((ofKaroubi O A C).obj V)) := by
  let r : Retract W ((ofKaroubi O A C).obj W.X.obj) := W.retract
  obtain ⟨n, b, g, hb, h⟩ := exists_sum_smul_map (r.r ≫ r.i)
  let γ : W.X.obj ⟶ ⨁ fun _ : Fin n ↦ W.X.obj := biproduct.lift g
  have hγ (s) : γ ≫ biproduct.π _ s = g s := biproduct.lift_π _ _
  let V := Abelian.coimage γ
  let p : (ofKaroubi O A C).obj W.X.obj ⟶ (ofKaroubi O A C).obj V :=
    (ofKaroubi O A C).map (Abelian.coimage.π γ)
  let g' (s : Fin n) : V ⟶ W.X.obj := Abelian.factorThruCoimage γ ≫ biproduct.π _ s
  let ψ : (ofKaroubi O A C).obj V ⟶ (ofKaroubi O A C).obj W.X.obj :=
    ∑ s, b s • (ofKaroubi O A C).map (g' s)
  have hp : Epi p := inferInstance
  have hψ : p ≫ ψ = r.r ≫ r.i := by
    rw [h, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Linear.comp_smul, ← Functor.map_comp, ← Category.assoc, Abelian.coimage.fac, hγ]
  refine ⟨V, ψ ≫ r.r, ⟨W.X.obj, r.i, n, b, g', inferInstance, hb, fun _ t ht ↦ ?_, ?_⟩,
    ⟨⟨r.i ≫ p, ψ ≫ r.r, ?_⟩⟩⟩
  · rw [← cancel_mono (Abelian.factorThruCoimage γ), zero_comp]
    ext s
    simpa using ht s
  · rw [← cancel_epi p, Category.assoc, reassoc_of% hψ, r.retract_assoc]
    exact hψ.symm
  · rw [Category.assoc, reassoc_of% hψ, r.retract_assoc, r.retract]

end WebsterWilliamson.ScalarExtension
