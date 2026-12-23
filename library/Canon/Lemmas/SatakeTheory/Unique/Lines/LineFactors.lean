import Canon.Lemmas.SatakeTheory.Unique.Lines.BaseAction
import Canon.Lemmas.SatakeTheory.Unique.OneLabelTransport
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Simple

/-!
# Monoidal functors that differ by invertible base objects

Let `F` and `G` be monoidal functors from a semisimple category to the objects over one label, and
let each of them take a simple object to a value of the other one, acted on by a base object.  If
base objects can be read off their action on simple objects, `F V` is `l V · G V` for invertible
base objects `l V`, which multiply: `l U = l V * l W` when `U` is a summand of `V ⊗ W`.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main results

* `SatakeTheory.OneLabelFunctor.exists_lineFactors`.
-/

universe w v₁ u₁ v u

open CategoryTheory Functor Limits MonoidalCategory InfinityCat LanglandsStatement
  FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

/-- Convolution as a map of positions. -/
theorem convolveSteps_one : convolveSteps.{w} 1 =
    kindsMap (ε := fun _ => true) (δ := fun _ => true) (fun _ => some 0) ⟨by decide, by decide⟩ :=
  hom_ext_of_meets (fun _ => rfl) (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _)
    (isOrderedBy_stepsMap _ _) (isOrderedBy_kindsMap _ _) fun _ _ _ _ _ => Iff.rfl

namespace OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u} [Category.{v} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}}

/-- The values of a monoidal functor on tensor products are convolutions. -/
theorem isConvolution (F : OneLabelFunctor C P) (V W : C) :
    IsConvolution P (F.toFunctor.obj V) (F.toFunctor.obj W) (F.toFunctor.obj (V ⊗ W)) := by
  have h₀ : P.IsStronglyCocartesian (positionMap (steps 2) (0 : Fin 2)) (F.fst V W) :=
    selectSteps_eq_positionMap (p := 2) (Fin.castSuccEmb (n := 1)) ▸
      F.isStronglyCocartesian_fst V W
  have h₁ : P.IsStronglyCocartesian (positionMap (steps 2) (1 : Fin 2)) (F.snd V W) :=
    selectSteps_eq_positionMap (p := 2) (Fin.succEmb 1) ▸ F.isStronglyCocartesian_snd V W
  have key : IsProduct P (fun _ : Fin 2 => true) true ![F.toFunctor.obj V, F.toFunctor.obj W]
      (F.toFunctor.obj (V ⊗ W)) :=
    ⟨⟨by decide, by decide⟩, F.pair V W,
      Fin.cons (F.fst V W) (Fin.cons (F.snd V W) finZeroElim), F.mul V W,
      Fin.forall_fin_two.2 ⟨h₀, h₁⟩, convolveSteps_one ▸ F.isStronglyCocartesian_mul V W⟩
  rwa [show (fun _ : Fin 2 => true) = ![true, true] by decide] at key

/-- The values lie over one step. -/
theorem obj_eq (F : OneLabelFunctor C P) (V : C) : P.obj (F.toFunctor.obj V) = steps 1 :=
  IsHomLift.domain_eq P (𝟙 (steps 1)) (F.toFunctor.map (𝟙 V))

variable {F G : OneLabelFunctor C P}

/-- A retract of a value of a fully faithful functor is the value of a retract. -/
theorem IsFullyFaithful.exists_retract [IsIdempotentComplete C] (hG : G.IsFullyFaithful) {Y : C}
    {z : 𝒳} {i : z ⟶ G.toFunctor.obj Y} {r : G.toFunctor.obj Y ⟶ z}
    (hi : P.IsHomLift (𝟙 (steps 1)) i) (hr : P.IsHomLift (𝟙 (steps 1)) r) (hir : i ≫ r = 𝟙 z) :
    ∃ (Q : C) (j : Q ⟶ Y) (p : Y ⟶ Q) (e : z ≅ G.toFunctor.obj Q), j ≫ p = 𝟙 Q ∧
      P.IsHomLift (𝟙 (steps 1)) e.hom := by
  obtain ⟨f, hf, -⟩ := hG (r ≫ i) (isHomLift_id_comp hr hi)
  obtain ⟨Q, j, p, hjp, hpj⟩ := IsIdempotentComplete.idempotents_split Y f
    (hG.map_injective (by rw [G.toFunctor.map_comp, hf, Category.assoc, reassoc_of% hir]))
  refine ⟨Q, j, p, ⟨i ≫ G.toFunctor.map p, G.toFunctor.map j ≫ r, ?_, ?_⟩, hjp,
    isHomLift_id_comp hi inferInstance⟩
  · rw [Category.assoc, ← G.toFunctor.map_comp_assoc, hpj, hf, Category.assoc, hir,
      Category.comp_id, hir]
  · rw [Category.assoc, ← reassoc_of% hf, ← G.toFunctor.map_comp, ← G.toFunctor.map_comp, ← hpj]
    simp [hjp]

/-- Isomorphic values of an action. -/
theorem exists_iso_of_isAction (hP : HasTuples P) {A y z z' : 𝒳} (h : IsAction P A y z)
    (h' : IsAction P A y z') : ∃ e : z ≅ z', P.IsHomLift (𝟙 (steps 1)) e.hom := by
  have hy := IsHomLift.id (p := P) (h.obj_eq 1)
  obtain ⟨i, r, hi, -, h₁, h₂⟩ := h.exists_maps hP h' hy hy
  exact ⟨⟨i, r, h₁ (Category.comp_id _), h₂ (Category.comp_id _)⟩, hi⟩

/-- If a base object takes a value to one of a fully faithful functor, so it does for retracts. -/
theorem IsFullyFaithful.exists_isAction [IsIdempotentComplete C] (hG : G.IsFullyFaithful)
    (hP : HasTuples P) {A : 𝒳} {V W Y : C} {i : V ⟶ W} {r : W ⟶ V} (hir : i ≫ r = 𝟙 V)
    (h : IsAction P A (F.toFunctor.obj W) (G.toFunctor.obj Y)) :
    ∃ (Q : C) (j : Q ⟶ Y) (p : Y ⟶ Q), j ≫ p = 𝟙 Q ∧
      IsAction P A (F.toFunctor.obj V) (G.toFunctor.obj Q) := by
  obtain ⟨z, hz⟩ := SatakeTheory.exists_isAction hP (h.obj_eq 0) (F.obj_eq V)
  obtain ⟨i', r', hi', hr', h₁, -⟩ := hz.exists_maps hP h (F.isHomLift_map i) (F.isHomLift_map r)
  obtain ⟨Q, j, p, e, hjp, he⟩ := hG.exists_retract hi' hr'
    (h₁ (by rw [← F.toFunctor.map_comp, hir, F.toFunctor.map_id]))
  exact ⟨Q, j, p, hjp, hz.of_iso e he⟩

variable {Λ : Type*} [CommMonoid Λ] {a : Λ → 𝒳}

/-- An invertible base object takes only zero to zero. -/
theorem IsFullyFaithful.isZero_of_isAction [Preadditive C] [IsIdempotentComplete C]
    (hG : G.IsFullyFaithful) (hP : HasTuples P) (hone : IsBaseUnit P (a 1))
    (hmul : ∀ c d, IsBaseProduct P (a c) (a d) (a (c * d))) {c d : Λ} (hcd : d * c = 1) {V Z : C}
    (hZ : IsZero Z) (h : IsAction P (a c) (G.toFunctor.obj V) (G.toFunctor.obj Z)) : IsZero V := by
  obtain ⟨Q, j, p, hjp, hQ⟩ := hG.exists_isAction hP (i := (0 : Z ⟶ V)) (r := 0)
    (hZ.eq_of_src _ _) h
  have hQ' : IsZero Q := by
    rw [IsZero.iff_id_eq_zero, ← hjp, hZ.eq_of_tgt j 0, zero_comp]
  let e := G.toFunctor.mapIso (hQ'.iso hZ)
  have hZZ : IsAction P (a c) (G.toFunctor.obj Z) (G.toFunctor.obj Z) :=
    hQ.of_iso e (G.isHomLift_map _)
  have key : ∀ {W : C}, IsAction P (a c) (G.toFunctor.obj W) (G.toFunctor.obj Z) →
      IsAction P (a d) (G.toFunctor.obj Z) (G.toFunctor.obj W) := fun hW =>
    (isAction_comp_iff hP hW (hmul d c)).2 (hcd ▸ hone.isAction hP (G.obj_eq _))
  obtain ⟨i, hi⟩ := exists_iso_of_isAction hP (key h) (key hZZ)
  exact hZ.of_iso (hG.exists_iso i).choose

/-- **Monoidal functors that differ by base objects on simple objects** differ by invertible ones,
which multiply. -/
theorem exists_lineFactors [Abelian C] (hP : HasTuples P) (hG : G.IsFullyFaithful)
    (hsplit : ∀ {V W : C} (i : V ⟶ W) [Mono i], IsSplitMono i)
    (hsimple : ∀ V : C, ¬ IsZero V → ∃ (U : C) (i : U ⟶ V), Simple U ∧ Mono i)
    (hone : IsBaseUnit P (a 1)) (hmul : ∀ c d, IsBaseProduct P (a c) (a d) (a (c * d)))
    (K : Submonoid Λ)
    (hFG : ∀ V : C, Simple V → ∃ c ∈ K, IsAction P (a c) (G.toFunctor.obj V) (F.toFunctor.obj V))
    (hGF : ∀ V : C, Simple V → ∃ c ∈ K, IsAction P (a c) (F.toFunctor.obj V) (G.toFunctor.obj V))
    (hu : ∀ V W : C, Simple V → Simple W → ∀ c ∈ K,
      IsAction P (a c) (G.toFunctor.obj V) (G.toFunctor.obj W) → c = 1) :
    ∃ l : C → Λ, (∀ V : C, Simple V → l V ∈ K ∧ (∃ d ∈ K, l V * d = 1) ∧
        IsAction P (a (l V)) (G.toFunctor.obj V) (F.toFunctor.obj V)) ∧
      ∀ U V W : C, Simple U → Simple V → Simple W → ∀ f : U ⟶ V ⊗ W, f ≠ 0 → l U = l V * l W := by
  classical
  choose! l hlK hl using hFG
  choose! l' hlK' hl' using hGF
  -- the two factors are inverse
  have hll : ∀ V : C, Simple V → l' V * l V = 1 := fun V hV =>
    hu V V hV hV _ (K.mul_mem (hlK' V hV) (hlK V hV))
      ((isAction_comp_iff hP (hl V hV) (hmul _ _)).1 (hl' V hV))
  refine ⟨l, fun V hV => ⟨hlK V hV, ⟨l' V, hlK' V hV, (mul_comm _ _).trans (hll V hV)⟩, hl V hV⟩,
    fun U V W hU hV hW f hf => ?_⟩
  have : Mono f := Preadditive.mono_of_kernel_zero (kernel_zero_of_nonzero_from_simple hf)
  obtain ⟨⟨r, hfr⟩⟩ := hsplit f
  -- the tensor product
  have hVW : IsAction P (a (l V * l W)) (G.toFunctor.obj (V ⊗ W)) (F.toFunctor.obj (V ⊗ W)) :=
    (isConvolution_iff hP (hl V hV) (hl W hW) (hmul _ _) (G.isConvolution V W)).1
      (F.isConvolution V W)
  have e₁ : l' V * l' W * (l V * l W) = 1 := by
    rw [mul_mul_mul_comm, hll V hV, hll W hW, one_mul]
  have h₁ : IsAction P (a (l' V * l' W)) (F.toFunctor.obj (V ⊗ W)) (G.toFunctor.obj (V ⊗ W)) :=
    (isAction_comp_iff hP hVW (hmul _ _)).2 (e₁ ▸ hone.isAction hP (G.obj_eq _))
  -- its simple summand, acted on by an invertible base object
  obtain ⟨Q, -, -, -, hQ⟩ := hG.exists_isAction hP hfr h₁
  rw [isAction_comp_iff hP (hl U hU) (hmul _ _)] at hQ
  have e₂ : l' U * (l V * l W) * (l' V * l' W * l U) = 1 := by
    calc _ = l' U * l U * (l' V * l' W * (l V * l W)) := by ac_rfl
      _ = 1 := by rw [hll U hU, e₁, one_mul]
  obtain ⟨A, i, hA, hi⟩ := hsimple Q fun h => Simple.not_isZero U
    (hG.isZero_of_isAction hP hone hmul e₂ h hQ)
  obtain ⟨⟨q, hiq⟩⟩ := hsplit i
  obtain ⟨Q', j, p, hjp, hQ'⟩ := hG.exists_isAction hP hiq
    ((isAction_comp_iff hP hQ (hmul _ _)).2 (e₂ ▸ hone.isAction hP (G.obj_eq U)))
  have hj : j ≠ 0 := fun h => Simple.not_isZero A (hG.isZero_of_isAction hP hone hmul
    ((mul_comm _ _).trans e₂) (by rw [IsZero.iff_id_eq_zero, ← hjp, h, zero_comp]) hQ')
  have : Mono j := ⟨fun x y h => by simpa [hjp] using h =≫ p⟩
  have := isIso_of_mono_of_nonzero hj
  have e₃ : l' U * (l V * l W) = 1 := hu A U hA hU _
    (K.mul_mem (hlK' U hU) (K.mul_mem (hlK V hV) (hlK W hW)))
    (hQ'.of_iso (G.toFunctor.mapIso (asIso j)) (G.isHomLift_map _))
  calc l U = l U * (l' U * (l V * l W)) := by rw [e₃, mul_one]
    _ = l' U * l U * (l V * l W) := by ac_rfl
    _ = _ := by rw [hll U hU, one_mul]

end OneLabelFunctor

end SatakeTheory
