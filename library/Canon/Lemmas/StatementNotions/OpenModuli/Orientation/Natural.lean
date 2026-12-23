/-
Naturality and units of products in determinant lines.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Product

/-!
# Naturality and units of products in determinant lines

Products in determinant lines commute with the maps of short exact sequences that are bijective on
cohomology.  The determinant line of an acyclic complex has a standard element, which is a unit for
the products.

## Main statements

* `StatementNotions.OpenModuli.IsProduct.map`, `OpenModuli.isProduct_map_iff`.
* `StatementNotions.OpenModuli.isProduct_one_right`, `StatementNotions.OpenModuli.isProduct_one_left`.
-/

open DetCohomology Matrix

namespace StatementNotions.OpenModuli

universe u v

variable {R : Type u} [CommRing R]
  {M₀ M₁ N₀ N₁ P₀ P₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup N₀]
  [AddCommGroup N₁] [AddCommGroup P₀] [AddCommGroup P₁] [Module R M₀] [Module R M₁]
  [Module R N₀] [Module R N₁] [Module R P₀] [Module R P₁]
  {d' : N₀ →ₗ[R] N₁} {d : M₀ →ₗ[R] M₁} {d'' : P₀ →ₗ[R] P₁} {α : Square d' d} {β : Square d d''}

section Map

variable {A₀ A₁ B₀ B₁ C₀ C₁ : Type v} [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup B₀]
  [AddCommGroup B₁] [AddCommGroup C₀] [AddCommGroup C₁] [Module R A₀] [Module R A₁] [Module R B₀]
  [Module R B₁] [Module R C₀] [Module R C₁] {e' : A₀ →ₗ[R] A₁} {e : B₀ →ₗ[R] B₁}
  {e'' : C₀ →ₗ[R] C₁} {α₁ : Square e' e} {β₁ : Square e e''} {φ' : Square d' e'} {φ : Square d e}
  {φ'' : Square d'' e''} {ω' : detLine e'} {ω'' : detLine e''} {ω : detLine e}

/-- Maps of short exact sequences that are bijective on cohomology respect products. -/
theorem IsProduct.map (h : IsProduct α₁ β₁ ω' ω'' ω) (hφ' : φ'.IsQuis) (hφ : φ.IsQuis)
    (hφ'' : φ''.IsQuis) (hα : α.comp φ = φ'.comp α₁) (hβ : φ.comp β₁ = β.comp φ'') :
    IsProduct α β (detLineMap φ' hφ' ω') (detLineMap φ'' hφ'' ω'') (detLineMap φ hφ ω) := by
  intro a' a'' A hA
  have hα₀ := fun z => LinearMap.congr_fun (congrArg Square.φ₀ hα) z
  have hα₁ := fun z => LinearMap.congr_fun (congrArg Square.φ₁ hα) z
  have hβ₀ := fun z => LinearMap.congr_fun (congrArg Square.φ₀ hβ) z
  have hβ₁ := fun z => LinearMap.congr_fun (congrArg Square.φ₁ hβ) z
  simp only [Square.comp, LinearMap.comp_apply] at hα₀ hα₁ hβ₀ hβ₁
  let B : Adapted α₁ β₁ (a'.push hφ').1 (a''.push hφ'').1 :=
    { e := A.e
      g₀ := φ.φ₀.comp A.g₀
      g₁ := φ.φ₁.comp A.g₁
      proj₀ := fun x => by simp [hβ₀, A.proj₀]
      proj₁ := fun x => by simp [hβ₁, A.proj₁]
      comm' := fun x => by simp [φ.comm, A.comm', hα₁] }
  have e₀ : B.approx = A.approx.push φ := by
    simp only [Adapted.approx, Approx.push, B, Approx.mk.injEq, heq_eq_eq, true_and]
    constructor <;> refine LinearMap.ext fun x => ?_
    · simp [hα₀]
    · simp [hα₁]
  have hB : B.approx.IsQuis := e₀ ▸ hA.push hφ
  have key := h (a'.push hφ') (a''.push hφ'') B hB
  exact (congrArg ω.1 (Subtype.ext e₀.symm :
    (⟨A.approx.push φ, hA.push hφ⟩ : Res e) = ⟨B.approx, hB⟩)).trans key

/-- Maps of short exact sequences that are bijective on cohomology detect products. -/
theorem isProduct_map_iff (h : IsShortExact α β) (h₁ : IsShortExact α₁ β₁) (a' : Res d')
    (a'' : Res d'') (hφ' : φ'.IsQuis) (hφ : φ.IsQuis) (hφ'' : φ''.IsQuis)
    (hα : α.comp φ = φ'.comp α₁) (hβ : φ.comp β₁ = β.comp φ'') :
    IsProduct α β (detLineMap φ' hφ' ω') (detLineMap φ'' hφ'' ω'') (detLineMap φ hφ ω) ↔
      IsProduct α₁ β₁ ω' ω'' ω := by
  refine ⟨fun H => ?_, fun H => H.map hφ' hφ hφ'' hα hβ⟩
  obtain ⟨η, hη⟩ := exists_isProduct h₁ (a'.push hφ') (a''.push hφ'') ω' ω''
  obtain ⟨A⟩ := Adapted.exists_adapted (a'' := a''.1) h a'.2
  rwa [(detLineMap_bijective φ hφ ⟨A.approx, A.isQuis h a'.2 a''.2⟩).1
    (H.unique (hη.map hφ' hφ hφ'' hα hβ) h a' a'')]

end Map

/-- The zero complex with its map to `d`. -/
abbrev zeroApprox (d : M₀ →ₗ[R] M₁) : Approx d where
  cx := ⟨0, 0, 0⟩
  ψ₀ := 0
  ψ₁ := 0
  comm _ := by simp

/-- The zero complex resolves the acyclic complexes. -/
theorem isQuis_zeroApprox_iff : (zeroApprox d).IsQuis ↔ Function.Bijective d := by
  refine ⟨fun h => ⟨(injective_iff_map_eq_zero d).2 fun m hm => ?_, fun m => ?_⟩,
    fun h => ⟨fun x _ _ => Subsingleton.elim _ _, fun m hm => ⟨0, Subsingleton.elim _ _, ?_⟩,
      fun y m _ => ⟨0, Subsingleton.elim _ _⟩, fun m => ?_⟩⟩
  · obtain ⟨x, -, rfl⟩ := h.surj₀ m hm
    rfl
  · obtain ⟨y, n, rfl⟩ := h.surj₁ m
    exact ⟨n, by simp⟩
  · exact h.1 (by simp [hm])
  · obtain ⟨n, rfl⟩ := h.2 m
    exact ⟨0, n, by simp⟩

/-- The standard element of the determinant line of an acyclic complex is a unit on the right. -/
theorem isProduct_one_right (h : IsShortExact α β) (h'' : (zeroApprox d'').IsQuis)
    (hα : α.IsQuis) (a' : Res d') {ω' : detLine d'} {ω'' : detLine d''} {ω : detLine d}
    (hω'' : ω''.1 ⟨zeroApprox d'', h''⟩ = 1) :
    IsProduct α β ω' ω'' ω ↔ detLineMap α hα ω = ω' := by
  let A : Adapted α β a'.1 (zeroApprox d'') :=
    { e := 0, g₀ := 0, g₁ := 0, proj₀ := fun _ => by simp, proj₁ := fun _ => by simp,
      comm' := fun _ => by simp }
  have hA := A.isQuis h a'.2 h''
  have key : ω.1 ⟨A.approx, hA⟩ = ω.1 (a'.push hα) := by
    refine detLine_apply_cast ω (a := a'.push hα) rfl rfl (fun x => ?_) (fun x => ?_) fun x => ?_
    · exact (congrArg Prod.fst (splitVec_submatrix_mulVec a'.1.cx.d A.e 0 x)).trans (by simp; rfl)
    · simp [A]; rfl
    · simp [A]; rfl
  constructor
  · intro H
    refine detLine_ext a' ?_
    change ω.1 (a'.push hα) = _
    rw [← key, H a' ⟨_, h''⟩ A hA, hω'']
    simp [TwoTerm.Hom.extSign]
  · rintro rfl
    refine isProduct_of_eq h (a'' := ⟨_, h''⟩) A hA ?_
    rw [key, hω'']
    simp [TwoTerm.Hom.extSign, detLineMap]

/-- The standard element of the determinant line of an acyclic complex is a unit on the left. -/
theorem isProduct_one_left (h : IsShortExact α β) (h' : (zeroApprox d').IsQuis) (hβ : β.IsQuis)
    (a : Res d) {ω' : detLine d'} {ω'' : detLine d''} {ω : detLine d}
    (hω' : ω'.1 ⟨zeroApprox d', h'⟩ = 1) :
    IsProduct α β ω' ω'' ω ↔ ω = detLineMap β hβ ω'' := by
  let A : Adapted α β (zeroApprox d') (a.push hβ).1 :=
    { e := 0, g₀ := a.1.ψ₀, g₁ := a.1.ψ₁, proj₀ := fun _ => rfl, proj₁ := fun _ => rfl,
      comm' := fun x => by simp [a.1.comm] }
  have hA := A.isQuis h h' (a.push hβ).2
  have hv : ∀ {n : ℕ} (x : Fin (0 + n) → R),
      (splitVec R 0 n x).2 = x ∘ Fin.cast (Nat.zero_add n).symm := fun x =>
    funext fun i => congrArg x (Fin.ext (Nat.zero_add _))
  have key : ω.1 ⟨A.approx, hA⟩ = ω.1 a := by
    refine detLine_apply_cast ω (a := a) (Nat.zero_add _) (Nat.zero_add _) (fun x => ?_)
      (fun x => ?_) fun x => ?_
    · rw [← hv, ← hv]
      exact congrArg Prod.snd (splitVec_submatrix_mulVec 0 A.e a.1.cx.d x)
    · simp [A, hv]
    · simp [A, hv]
  constructor
  · intro H
    refine detLine_ext a ?_
    rw [← key, H ⟨_, h'⟩ (a.push hβ) A hA, hω']
    simp [TwoTerm.Hom.extSign, detLineMap]
  · rintro rfl
    refine isProduct_of_eq h (a' := ⟨_, h'⟩) A hA ?_
    rw [key, hω']
    simp [TwoTerm.Hom.extSign, detLineMap]

end StatementNotions.OpenModuli
