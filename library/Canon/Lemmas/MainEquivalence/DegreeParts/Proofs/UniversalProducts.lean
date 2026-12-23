import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.PowerMaps
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.UniversalParts

/-!
# Products of universal parts of the functions

The products of universal parts of the functions on two families of prestacks are the universal part
of the functions on the product of the families: sheaves on the product are sheaves on one factor,
linear in the other.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 4.7.

## Main results

* `MainEquivalence.IsUniversalPart.prodMap`: products of two parts.
* `MainEquivalence.exists_isUniversalPart_prod`: finite products.
-/

universe u

open CategoryTheory Opposite MonoidalCategory DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor
open Limits (Fan IsLimit BinaryFan)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y' Y D Y₀ : Prestack k} {f : Y' ⟶ Y}

/-- **Products of universal families of functions** along a composite of two maps. -/
theorem isUniversalFor_pullFamilyClass_mul {R' R Y₂ Y₁ : Prestack k} {g : R' ⟶ R} {f₁ : Y₂ ⟶ Y₁}
    {g₁ : Y₁ ⟶ Y₀} {h : Y₂ ⟶ Y₀} (e : f₁ ≫ g₁ = h) {τ₀ : Y₀ ⟶ Y} {τ₁ : Y₁ ⟶ Y} {τ₂ : Y₂ ⟶ Y'}
    (hτ : g₁ ≫ τ₀ = τ₁) (sq₀ : τ₂ ≫ f = h ≫ τ₀) (sq₁ : τ₂ ≫ f = f₁ ≫ τ₁) {σ₀ : Y₀ ⟶ R}
    {σ₁ : Y₁ ⟶ R'} {σ₂ : Y₂ ⟶ R'} (hσ : f₁ ≫ σ₁ = σ₂) (sq₀' : σ₂ ≫ g = h ≫ σ₀)
    (sq₁' : σ₁ ≫ g = g₁ ≫ σ₀) {a : FunctionClass (colourPullback f)}
    {b : FunctionClass (colourPullback g)}
    (ha : FunctionClass.object _ a ∈ dualisableClasses Y) {x : SheafClasses Y₀}
    (hb : ∀ s : SheafClasses Y,
      (pullFamilyClass sq₁' b).IsUniversalFor (pullbackClass τ₀ s * x))
    (ha' : (pullFamilyClass sq₁ a).IsUniversalFor (pullbackClass g₁ x)) :
    (pullFamilyClass sq₀ a * pullFamilyClass sq₀' b).IsUniversalFor x := by
  have hq {A A' B B' : Prestack k} {φ : A ⟶ B} {ψ : B ⟶ B'} {φ' : A ⟶ A'} {ψ' : A' ⟶ B'}
      (w : φ ≫ ψ = φ' ≫ ψ') (C : sheafColours B') :
      ∃ p, (exists_colourPullback_square w).choose.hom.app C = eqToHom p :=
    ⟨_, (exists_colourPullback_square w).choose_spec.2 C⟩
  obtain ⟨⟨A, a⟩, rfl⟩ := Quotient.exists_rep a
  obtain ⟨⟨B, b⟩, rfl⟩ := Quotient.exists_rep b
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x
  obtain ⟨κ, hκ, hκ'⟩ := exists_colourPullback_of_comp e
  obtain ⟨o, o', ⟨ho⟩, i⟩ := ha
  obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 i
  let _ : ExactPairing A o' := exactPairingCongrLeft i.symm
  let _ := Functor.Monoidal.mapExactPairing (colourPullback τ₀) A o'
  have key := isUniversalFor_functionMul κ (A := (colourPullback τ₀).obj A)
    (A' := (colourPullback τ₀).obj o') (B := (colourPullback σ₀).obj B) (x := x)
    (w := squareFunction (exists_colourPullback_square sq₀).choose a)
    (b := squareFunction (exists_colourPullback_square sq₁').choose b) ?_ ?_
  · obtain ⟨ν, hν, hν'⟩ := exists_colourPullback_of_comp hσ
    have h₁ := functionClass_squareFunction_squareFunction
      (exists_colourPullback_square sq₁').choose
      (S₁ := 𝟭 _) (F₁ := colourPullback h) κ (exists_colourPullback_square sq₀').choose
      (Functor.rightUnitor _) ν b (hq sq₁' B) (hκ' _) (hq sq₀' B) ⟨rfl, rfl⟩ (hν' _)
    exact Eq.mp (congrArg (fun c => FunctionClass.IsUniversalFor (functionClass (colourPullback h)
      (squareFunction (exists_colourPullback_square sq₀).choose a) * c) (toSkeleton x)) h₁) key
  · have h₁ := hb (toSkeleton o')
    rwa [← toSkeleton_colourPullback, ← Skeleton.toSkeleton_tensorObj] at h₁
  · obtain ⟨ν, hν, hν'⟩ := exists_colourPullback_of_comp hτ
    have h₁ := functionClass_squareFunction_squareFunction
      (exists_colourPullback_square sq₀).choose (G₁ := 𝟭 _) κ.symm
      (exists_colourPullback_square sq₁).choose ν (Functor.rightUnitor _) a (hq sq₀ A)
      (exists_inv_app_eq_eqToHom κ (hκ' _)) (hq sq₁ A) (hν' _) ⟨rfl, rfl⟩
    rw [← toSkeleton_colourPullback] at ha'
    exact Eq.mp (congrArg (FunctionClass.IsUniversalFor · _) h₁.symm) ha'

omit [CharZero k] in
/-- The second of three factors is moved to the end. -/
theorem isPointwiseEquivalence_prodLift (A B C : Prestack k) : IsPointwiseEquivalence
    (prod.lift (prod.map (𝟙 A) (prod.snd B C)) (prod.snd A (prod B C) ≫ prod.fst B C)) :=
  have : IsIso (prod.lift (prod.map (𝟙 A) (prod.snd B C)) (prod.snd A (prod B C) ≫ prod.fst B C)) :=
    ⟨prod.lift (prod.fst _ _ ≫ prod.fst _ _)
      (prod.lift (prod.snd _ _) (prod.fst _ _ ≫ prod.snd _ _)), by
        refine prod.hom_ext ?_ (prod.hom_ext ?_ ?_) <;> simp only [Category.assoc, prod.lift_fst,
          prod.lift_snd, prod.map_fst, prod.map_snd, reassoc_of% @prod.lift_fst.{u},
          Category.id_comp, Category.comp_id], by
        refine prod.hom_ext (prod.hom_ext ?_ ?_) ?_ <;> simp only [Category.assoc, prod.lift_fst,
          prod.lift_snd, prod.map_fst, prod.map_snd, reassoc_of% @prod.lift_snd.{u},
          Category.id_comp, Category.comp_id]⟩
  isPointwiseEquivalence_of_isIso _

/-- **Products of universal parts** are universal parts. -/
theorem IsUniversalPart.prodMap {p : Y ⟶ D} {ℓ : SheafClasses Y}
    {a : FunctionClass (colourPullback f)} (ha : IsUniversalPart f p ℓ a)
    (hd : FunctionClass.object _ a ∈ dualisableClasses Y) {R' R S : Prestack k} {g : R' ⟶ R}
    {s : R ⟶ S} {ℓ' : SheafClasses R} {b : FunctionClass (colourPullback g)}
    (hb : IsUniversalPart g s ℓ' b) : IsUniversalPart (prod.map f g) (prod.map p s)
      (pullbackClass (prod.fst Y R) ℓ * pullbackClass (prod.snd Y R) ℓ')
        (pullFamilyClass (prod.map_fst f g).symm a * pullFamilyClass (prod.map_snd f g).symm b) :=
  fun Z n => by
  let f₁ : prod Z (prod Y' R') ⟶ prod Z (prod Y R') := prod.map (𝟙 Z) (prod.map f (𝟙 R'))
  let g₁ : prod Z (prod Y R') ⟶ prod Z (prod Y R) := prod.map (𝟙 Z) (prod.map (𝟙 Y) g)
  have e : f₁ ≫ g₁ = prod.map (𝟙 Z) (prod.map f g) := by
    refine prod.hom_ext ?_ (prod.hom_ext ?_ ?_) <;> simp only [f₁, g₁, Category.assoc, prod.map_fst,
      prod.map_snd, reassoc_of% @prod.map_snd.{u}, Category.comp_id, Category.id_comp]
  have sq : (prod.snd Z (prod Y' R') ≫ prod.fst Y' R') ≫ f =
      f₁ ≫ prod.snd Z (prod Y R') ≫ prod.fst Y R' := by
    simp only [f₁, Category.assoc, prod.map_fst, reassoc_of% @prod.map_snd.{u}]
  have sq' : (prod.snd Z (prod Y R') ≫ prod.snd Y R') ≫ g =
      g₁ ≫ prod.snd Z (prod Y R) ≫ prod.snd Y R := by
    simp only [g₁, Category.assoc, prod.map_snd, reassoc_of% @prod.map_snd.{u}]
  have hτ : g₁ ≫ prod.snd Z (prod Y R) ≫ prod.fst Y R = prod.snd Z (prod Y R') ≫ prod.fst Y R' := by
    simp only [g₁, prod.map_fst, reassoc_of% @prod.map_snd.{u}, Category.comp_id]
  rw [map_mul, pullFamilyClass_pullFamilyClass _ _ rfl rfl (by
    simp only [Category.assoc, prod.map_fst, reassoc_of% @prod.map_snd.{u}]),
    pullFamilyClass_pullFamilyClass _ _ rfl rfl (by
    simp only [Category.assoc, prod.map_snd, reassoc_of% @prod.map_snd.{u}])]
  refine isUniversalFor_pullFamilyClass_mul e hτ _ sq (by
    simp only [f₁, prod.map_snd, reassoc_of% @prod.map_snd.{u}, Category.comp_id]) _ sq' hd
    (fun y => ?_) ?_
  · let m := prod.lift (prod.fst (prod Z Y) S ≫ prod.fst Z Y)
      (prod.lift (prod.fst (prod Z Y) S ≫ prod.snd Z Y ≫ p) (prod.snd (prod Z Y) S))
    let r := prod.lift (prod.map (𝟙 Z) (prod.fst Y R)) ((prod.snd Z (prod Y R) ≫ prod.snd Y R) ≫ s)
    have h₁ : r ≫ m = prod.map (𝟙 Z) (prod.map p s) := by
      refine prod.hom_ext ?_ (prod.hom_ext ?_ ?_) <;> simp only [r, m, Category.assoc,
        prod.lift_fst, prod.lift_snd, prod.map_fst, prod.map_snd, reassoc_of% @prod.lift_fst.{u},
        reassoc_of% @prod.map_snd.{u}, Category.comp_id]
    have h₂ : r ≫ prod.fst (prod Z Y) S ≫ prod.snd Z Y = prod.snd Z (prod Y R) ≫ prod.fst Y R := by
      simp only [r, reassoc_of% @prod.lift_fst.{u}, prod.map_snd]
    have h := hb.isUniversalFor (isPointwiseEquivalence_of_isIso (prodAssoc Z Y R).inv) (by
      have h₃ : g₁ ≫ prod.map (𝟙 Z) (prod.fst Y R) = prod.map (𝟙 Z) (prod.fst Y R') := by
        rw [prod.map_id_comp, prod.map_fst, Category.comp_id]
      rw [h₃]
      exact isPointwiseEquivalence_of_isIso (prodAssoc Z Y R').inv) sq'
      (pullbackClass m n * pullbackClass (prod.fst (prod Z Y) S ≫ prod.snd Z Y) (y * ℓ))
    simp only [map_mul, pullbackClass_pullbackClass] at h ⊢
    rw [h₁, h₂] at h
    convert h using 1
    ac_rfl
  · let m := prod.lift (prod.fst (prod Z R') D ≫ prod.fst Z R')
      (prod.lift (prod.snd (prod Z R') D) (prod.fst (prod Z R') D ≫ prod.snd Z R' ≫ g ≫ s))
    let r := prod.lift (prod.map (𝟙 Z) (prod.snd Y R'))
      ((prod.snd Z (prod Y R') ≫ prod.fst Y R') ≫ p)
    have h₁ : r ≫ m = g₁ ≫ prod.map (𝟙 Z) (prod.map p s) := by
      refine prod.hom_ext ?_ (prod.hom_ext ?_ ?_) <;> simp only [r, m, g₁, Category.assoc,
        prod.lift_fst, prod.lift_snd, prod.map_fst, prod.map_snd, reassoc_of% @prod.lift_fst.{u},
        reassoc_of% @prod.map_fst.{u}, reassoc_of% @prod.map_snd.{u}, Category.comp_id,
        Category.id_comp]
    have h₂ : r ≫ prod.fst (prod Z R') D ≫ prod.snd Z R' ≫ g =
        g₁ ≫ prod.snd Z (prod Y R) ≫ prod.snd Y R := by
      simp only [r, g₁, reassoc_of% @prod.lift_fst.{u}, prod.map_snd, reassoc_of% @prod.map_snd.{u}]
    have h := ha.isUniversalFor (isPointwiseEquivalence_prodLift Z Y R') (by
      have h₃ : f₁ ≫ prod.map (𝟙 Z) (prod.snd Y R') = prod.map (𝟙 Z) (prod.snd Y' R') := by
        rw [prod.map_id_comp, prod.map_snd, Category.comp_id]
      rw [h₃]
      exact isPointwiseEquivalence_prodLift Z Y' R') sq
      (pullbackClass m n * pullbackClass (prod.fst (prod Z R') D ≫ prod.snd Z R' ≫ g) ℓ')
    simp only [map_mul, pullbackClass_pullbackClass] at h ⊢
    rw [h₁, h₂] at h
    rw [hτ]
    convert h using 1
    ac_rfl

/-- The function `1` on a point is a universal part. -/
theorem isUniversalPart_one : IsUniversalPart (𝟙 (point k)) (𝟙 (point k)) 1 1 := fun Z n => by
  have : IsIso (prod.map (𝟙 Z) (𝟙 (point k))) := by
    rw [prod.map_id_id]
    infer_instance
  have := isEquivalence_colourPullback
    (isPointwiseEquivalence_of_isIso (prod.map (𝟙 Z) (𝟙 (point k))))
  rw [map_one]
  exact isUniversalFor_η _

/-- **Finite products of universal parts** are universal parts. -/
theorem exists_isUniversalPart_prod {p : Y ⟶ D} {κ : Type*} [Fintype κ] {ℓ : κ → SheafClasses Y}
    {a : κ → FunctionClass (colourPullback f)} (ha : ∀ j, IsUniversalPart f p (ℓ j) (a j))
    (hd : ∀ j, FunctionClass.object _ (a j) ∈ dualisableClasses Y) :
    ∃ (A B C : Prestack k) (α : κ → (A ⟶ Y')) (β : κ → (B ⟶ Y)) (γ : κ → (C ⟶ D))
      (_ : IsLimit (Fan.mk A α)) (_ : IsLimit (Fan.mk B β)) (_ : IsLimit (Fan.mk C γ)) (g : A ⟶ B)
      (q : B ⟶ C) (hg : ∀ j, α j ≫ f = g ≫ β j), (∀ j, β j ≫ p = q ≫ γ j) ∧
        IsUniversalPart g q (∏ j, pullbackClass (β j) (ℓ j))
          (∏ j, pullFamilyClass (hg j) (a j)) := by
  have e (Y A : Prestack k) : IsLimit (BinaryFan.mk (prod.fst Y A) (prod.snd Y A)) :=
    BinaryFan.isLimitMk (fun s => prod.lift s.fst s.snd) (fun _ => prod.lift_fst _ _)
      (fun _ => prod.lift_snd _ _) fun s m h₁ h₂ => prod.hom_ext
        (h₁.trans (prod.lift_fst _ _).symm) (h₂.trans (prod.lift_snd _ _).symm)
  have key : ∀ (n : ℕ) (ℓ : Fin n → SheafClasses Y) (a : Fin n → FunctionClass (colourPullback f)),
      (∀ j, IsUniversalPart f p (ℓ j) (a j)) →
      (∀ j, FunctionClass.object _ (a j) ∈ dualisableClasses Y) →
      ∃ (A B C : Prestack k) (α : Fin n → (A ⟶ Y')) (β : Fin n → (B ⟶ Y)) (γ : Fin n → (C ⟶ D))
        (_ : IsLimit (Fan.mk A α)) (_ : IsLimit (Fan.mk B β)) (_ : IsLimit (Fan.mk C γ))
        (g : A ⟶ B) (q : B ⟶ C) (hg : ∀ j, α j ≫ f = g ≫ β j), (∀ j, β j ≫ p = q ≫ γ j) ∧
          IsUniversalPart g q (∏ j, pullbackClass (β j) (ℓ j))
            (∏ j, pullFamilyClass (hg j) (a j)) := fun n => by
    induction n with
    | zero =>
      intro ℓ a _ _
      have h (Y : Prestack k) : IsLimit (Fan.mk (point k) fun j : Fin 0 =>
          j.elim0 (α := point k ⟶ Y)) :=
        Fan.IsLimit.mk _ (fun s => toPoint _) (fun s j => j.elim0) fun s m _ => toPoint_ext _ _
      exact ⟨_, _, _, _, _, _, h _, h _, h _, 𝟙 _, 𝟙 _, fun j => j.elim0, fun j => j.elim0,
        isUniversalPart_one⟩
    | succ n ih =>
      intro ℓ a ha hd
      obtain ⟨A, B, C, α, β, γ, hA, hB, hC, g, q, hg, hq, h⟩ := ih (fun j => ℓ j.succ)
        (fun j => a j.succ) (fun j => ha j.succ) fun j => hd j.succ
      have hs {Y₁ Y₂ A₁ A₂ : Prestack k} {f : Y₁ ⟶ Y₂} {g : A₁ ⟶ A₂} {a : A₁ ⟶ Y₁} {b : A₂ ⟶ Y₂}
          (h : a ≫ f = g ≫ b) : (prod.snd Y₁ A₁ ≫ a) ≫ f = prod.map f g ≫ prod.snd Y₂ A₂ ≫ b := by
        rw [Category.assoc, h, reassoc_of% @prod.map_snd.{u}]
      refine ⟨_, _, _, _, _, _, extendFanIsLimit (fun _ => Y') hA (e Y' A),
        extendFanIsLimit (fun _ => Y) hB (e Y B), extendFanIsLimit (fun _ => D) hC (e D C),
        prod.map f g, prod.map p q, Fin.cases (prod.map_fst f g).symm fun j => hs (hg j),
        Fin.cases (prod.map_fst p q).symm fun j => hs (hq j), ?_⟩
      have h' := (ha 0).prodMap (hd 0) h
      rw [map_prod, map_prod] at h'
      simp only [pullbackClass_pullbackClass] at h'
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      refine Eq.mp (congrArg₂ (IsUniversalPart (prod.map f g) (prod.map p q)) rfl
        (congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun j _ => ?_))) h'
      exact pullFamilyClass_pullFamilyClass _ _ rfl rfl _ _
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨A, B, C, α, β, γ, hA, hB, hC, g, q, hg, hq, h⟩ := key n (fun j => ℓ (e.symm j))
    (fun j => a (e.symm j)) (fun j => ha _) fun j => hd _
  refine ⟨A, B, C, _, _, _, Fan.isLimitEquivOfEquiv e _ hA, Fan.isLimitEquivOfEquiv e _ hB,
    Fan.isLimitEquivOfEquiv e _ hC, g, q, fun j => hg (e j), fun j => hq (e j), ?_⟩
  refine Eq.mp (congrArg₂ (IsUniversalPart g q) ((e.prod_comp _).symm.trans
    (Finset.prod_congr rfl fun j _ => ?_)) ((e.prod_comp _).symm.trans
      (Finset.prod_congr rfl fun j _ => ?_))) h
  · exact congrArg (pullbackClass (β (e j))) (congrArg ℓ (e.symm_apply_apply j))
  · exact congrArg (pullFamilyClass (hg (e j))) (congrArg a (e.symm_apply_apply j))

end MainEquivalence

end
