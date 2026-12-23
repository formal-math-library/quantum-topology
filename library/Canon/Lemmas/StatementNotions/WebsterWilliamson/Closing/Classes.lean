import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ChernProducts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.ThomQuotient

/-!
# The classes of a sheaf in all degrees

The extensions of a sheaf on the charts of a quotient stack by the Tate twists, in all degrees, form
a module. The products with the Chern classes of the characters are commuting endomorphisms of it.

## Main definitions

* `WebsterWilliamson.QuotientStack.Classes`: the module.
* `WebsterWilliamson.QuotientStack.Classes.comap`: the composition with a morphism of sheaves.
* `WebsterWilliamson.QuotientStack.Classes.pull`: the inverse image for a smooth map.
* `WebsterWilliamson.QuotientStack.ChernClasses.mul`: the product with a Chern class.

## Main results

* `WebsterWilliamson.QuotientStack.Map.IsPuncture.pull_eq_zero_iff` and
  `WebsterWilliamson.QuotientStack.Map.IsPuncture.surjective_pull`: the inverse image to a line
  bundle without its zero section.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {S T U : QuotientStack k} {P Q R : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}

/-- The classes of a sheaf, for all twists and in all degrees. -/
abbrev Classes (P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) : Type w :=
  ∀ (b : ℤ) (n : ℕ), Ext P (constantSheaf F ℓ ∅ b) n

namespace Classes

variable {b : ℤ} {n : ℕ}

/-- The classes for one twist and of one degree. -/
def component (b : ℤ) (n : ℕ) : Classes P →ₗ[ℤ_[ℓ]] Ext P (constantSheaf F ℓ ∅ b) n :=
  .proj n ∘ₗ .proj b

/-- The composition of classes with a morphism of sheaves. -/
def comap (f : P ⟶ Q) : Classes Q →ₗ[ℤ_[ℓ]] Classes P :=
  .pi fun b ↦ .pi fun n ↦ (Ext.mk₀ f).precompOfLinear ℤ_[ℓ] (constantSheaf F ℓ ∅ b) (zero_add n) ∘ₗ
    component b n

theorem comap_apply (f : P ⟶ Q) (x : Classes Q) :
    comap f x b n = (Ext.mk₀ f).comp (x b n) (zero_add n) :=
  rfl

theorem comap_id (x : Classes P) : comap (𝟙 P) x = x :=
  funext fun b ↦ funext fun n ↦ Ext.mk₀_id_comp (x b n)

theorem comap_comap (f : P ⟶ Q) (g : Q ⟶ R) (x : Classes R) :
    comap f (comap g x) = comap (f ≫ g) x :=
  funext fun b ↦ funext fun n ↦ Ext.mk₀_comp_mk₀_assoc f g (x b n)

theorem bijective_comap (f : P ⟶ Q) [IsIso f] : Function.Bijective (comap f) :=
  Function.bijective_iff_has_inverse.2 ⟨comap (inv f), fun x ↦ by
    rw [comap_comap, IsIso.inv_hom_id, comap_id], fun x ↦ by
    rw [comap_comap, IsIso.hom_inv_id, comap_id]⟩

variable {φ : Map S T} (hφ : φ.IsSmooth) {θ : Map T U} (hθ : θ.IsSmooth)
  {X Y : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}

/-- The inverse image of classes for a smooth map. -/
def pull (X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) :
    Classes X →ₗ[ℤ_[ℓ]] Classes ((inverseImage hφ ℤ_[ℓ]).obj X) :=
  .pi fun b ↦ .pi fun n ↦
    extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (.refl _) (constantIso F hφ ℓ b) n ∘ₗ component b n

theorem pull_apply (x : Classes X) : pull @hφ X x b n =
    extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (.refl _) (constantIso F hφ ℓ b) n (x b n) :=
  rfl

theorem pull_comap (f : X ⟶ Y) (x : Classes Y) :
    pull @hφ X (comap f x) = comap ((inverseImage hφ ℤ_[ℓ]).map f) (pull @hφ Y x) :=
  funext fun b ↦ funext fun n ↦ extMap_inverseImage_mk₀_comp @hφ f b n (x b n)

section Composite

variable {ψ : Map S U} (hψ : ψ.IsSmooth) (h : θ.comp φ = ψ)

variable (F ℓ) in
/-- The inverse image functors for the composite of two maps. -/
def compIso : inverseImage (F := F) hθ ℤ_[ℓ] ⋙ inverseImage hφ ℤ_[ℓ] ≅ inverseImage hψ ℤ_[ℓ] := by
  subst h
  exact NatIso.ofComponents fun X ↦ ObjectProperty.isoMk _ (.refl _)

omit [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] in
theorem map_constantIso_compIso (b : ℤ) :
    (inverseImage hφ ℤ_[ℓ]).map (constantIso F hθ ℓ b).hom ≫ (constantIso F hφ ℓ b).hom =
      (compIso F ℓ @hφ @hθ @hψ h).hom.app (constantSheaf F ℓ ∅ b) ≫ (constantIso F hψ ℓ b).hom := by
  subst h
  rfl

theorem pull_pull (X : Sheaf (etaleTopology U F) (ModuleCat.{0} ℤ_[ℓ])) (x : Classes X) :
    pull @hφ _ (pull @hθ X x) =
      comap ((compIso F ℓ @hφ @hθ @hψ h).hom.app X) (pull @hψ X x) := by
  funext b n
  let α := compIso F ℓ @hφ @hθ @hψ h
  rw [pull_apply, pull_apply]
  refine (extMap_extMap ℤ_[ℓ] _ α.hom (e := .refl _) (e' := .refl _) (e'' := (α.app X).symm)
    (by simp) (map_constantIso_compIso @hφ @hθ @hψ h b) (x b n)).trans ?_
  rw [comap_apply, pull_apply, extMap_apply, extMap_apply]
  simp [α]

end Composite

end Classes

namespace ChernClasses

variable (c : ChernClasses.{w} k F ℓ) (χ χ' : Character S) {b b' : ℤ} {n n' : ℕ}

/-- The product with a Chern class, in one degree. -/
def mulAt (hb : b + 1 = b') (hn : n + 2 = n') :
    Classes P →ₗ[ℤ_[ℓ]] Ext P (constantSheaf F ℓ ∅ b') n' :=
  (c.chern χ hb).postcompOfLinear ℤ_[ℓ] P hn ∘ₗ Classes.component b n

/-- The product with the Chern class of a character. -/
def mul : Module.End ℤ_[ℓ] (Classes P) :=
  .pi fun b ↦ .pi fun n ↦
    if h : 2 ≤ n then c.mulAt χ (Int.sub_add_cancel b 1) (Nat.sub_add_cancel h) else 0

theorem mul_apply_of_lt (hn : n < 2) (x : Classes P) : c.mul χ x b n = 0 :=
  congrArg (fun f : Classes P →ₗ[ℤ_[ℓ]] Ext P (constantSheaf F ℓ ∅ b) n ↦ f x) (dif_neg hn.not_ge)

theorem mul_apply (hb : b + 1 = b') (hn : n + 2 = n') (x : Classes P) :
    c.mul χ x b' n' = (x b n).comp (c.chern χ hb) hn := by
  obtain rfl := eq_sub_of_add_eq hb
  subst hn
  rw [mul, LinearMap.pi_apply, LinearMap.pi_apply, dif_pos (Nat.le_add_left 2 n)]
  rfl

variable {χ χ'} in
/-- Classes that agree with the product with a Chern class in all degrees. -/
theorem eq_mul {x y : Classes P} (h₀ : ∀ b n, n < 2 → y b n = 0)
    (h : ∀ {b b' : ℤ} (hb : b + 1 = b') (n : ℕ), y b' (n + 2) = (x b n).comp (c.chern χ hb) rfl) :
    y = c.mul χ x := by
  funext b n
  obtain hn | hn := lt_or_ge n 2
  · rw [h₀ b n hn, c.mul_apply_of_lt χ hn]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [h (Int.sub_add_cancel b 1), c.mul_apply χ (Int.sub_add_cancel b 1) rfl]

theorem comap_mul (f : P ⟶ Q) (x : Classes Q) :
    Classes.comap f (c.mul χ x) = c.mul χ (Classes.comap f x) := by
  refine c.eq_mul (fun b n hn ↦ ?_) fun {b b'} hb n ↦ ?_
  · rw [Classes.comap_apply, c.mul_apply_of_lt χ hn, Ext.comp_zero]
  · rw [Classes.comap_apply, Classes.comap_apply, c.mul_apply χ hb rfl,
      Ext.comp_assoc _ _ _ (zero_add n) rfl (by rw [zero_add])]

theorem pull_mul {φ : Map S T} (hφ : φ.IsSmooth) {χ : Character S} {χ' : Character T}
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
      χ'.value A (φ.onGroup A g) = χ.value A g)
    (X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (x : Classes X) :
    Classes.pull @hφ X (c.mul χ' x) = c.mul χ (Classes.pull @hφ X x) := by
  refine c.eq_mul (fun b n hn ↦ ?_) fun {b b'} hb n ↦ ?_
  · rw [Classes.pull_apply, c.mul_apply_of_lt χ' hn, map_zero]
  · rw [Classes.pull_apply, Classes.pull_apply, c.mul_apply χ' hb rfl]
    exact extMap_comp_chern @hφ (.refl _) c h hb (x b n)

theorem commute_mul [IsAlgClosed F] : Commute (c.mul χ (P := P)) (c.mul χ') := by
  refine LinearMap.ext fun x ↦ c.eq_mul (x := c.mul χ x) (y := c.mul χ (c.mul χ' x))
    (fun b n hn ↦ c.mul_apply_of_lt χ hn _) fun {b b'} hb n ↦ ?_
  rw [c.mul_apply χ hb rfl]
  obtain hn | hn := lt_or_ge n 2
  · rw [c.mul_apply_of_lt χ hn, c.mul_apply_of_lt χ' hn, Ext.zero_comp, Ext.zero_comp]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [c.mul_apply χ (Int.sub_add_cancel b 1) rfl, c.mul_apply χ' (Int.sub_add_cancel b 1) rfl,
      Ext.comp_assoc _ _ _ rfl rfl rfl, Ext.comp_assoc _ _ _ rfl rfl rfl,
      c.chern_comp_chern χ χ' _ _ rfl]

/-- The product with a Chern class is injective in every degree, if it is injective. -/
theorem eq_zero_of_injective_mul (h : Function.Injective (c.mul χ (P := P))) (hb : b + 1 = b')
    (hn : n + 2 = n') (y : Ext P (constantSheaf F ℓ ∅ b) n) (hy : y.comp (c.chern χ hb) hn = 0) :
    y = 0 := by
  have key : c.mul χ (Pi.single b (Pi.single n y) : Classes P) = 0 := by
    refine (c.eq_mul (fun _ _ _ ↦ rfl) fun {b₁ b₁'} hb₁ m ↦ ?_).symm
    by_cases h₁ : b₁ = b
    · subst h₁
      rw [Pi.single_eq_same]
      by_cases h₂ : m = n
      · subst h₂ hn hb
        subst hb₁
        rw [Pi.single_eq_same]
        exact hy.symm
      · rw [Pi.single_eq_of_ne h₂, Ext.zero_comp]
    · rw [Pi.single_eq_of_ne h₁, Pi.zero_apply, Ext.zero_comp]
  have := congrFun (congrFun (h (key.trans (map_zero _).symm)) b) n
  rwa [Pi.single_eq_same, Pi.single_eq_same] at this

theorem injective_mul (h : ∀ {b b' : ℤ} (hb : b + 1 = b') {n : ℕ}
    (y : Ext P (constantSheaf F ℓ ∅ b) n), y.comp (c.chern χ hb) rfl = 0 → y = 0) :
    Function.Injective (c.mul χ (P := P)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ funext fun b ↦ funext fun n ↦ h rfl (x b n) ?_
  rw [← c.mul_apply χ rfl rfl, hx]
  rfl

end ChernClasses

namespace Map.IsPuncture

variable [IsAlgClosed F] (c : ChernClasses.{w} k F ℓ) {σ : Map U T} {ψ : Character T}
  (h : σ.IsPuncture ψ) {X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}

/-- The classes with inverse image zero on a line bundle without its zero section are the multiples
of the Chern class. -/
theorem pull_eq_zero_iff (x : Classes X) :
    Classes.pull @h.isSmooth X x = 0 ↔ ∃ y, c.mul ψ y = x := by
  have key (b : ℤ) (n : ℕ) : Classes.pull @h.isSmooth X x b n = 0 ↔
      (x b n).mapExactFunctor (inverseImage h.isSmooth ℤ_[ℓ]) = 0 := extMap_eq_zero_iff _ _ _
  constructor
  · intro hx
    replace hx (b : ℤ) (n : ℕ) := (key b n).1 (congrFun (congrFun hx b) n)
    choose y hy using fun (b : ℤ) (n : ℕ) ↦
      (h.mapExactFunctor_eq_zero_iff c rfl (x (b + 1) (n + 2))).1 (hx _ _)
    refine ⟨y, (c.eq_mul (fun b n hn ↦ ?_) fun {b b'} hb n ↦ ?_).symm⟩
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · exact (map_eq_zero_iff _ (h.bijective_zero c b).1).1 (hx b 0)
      · exact (map_eq_zero_iff _ (h.injective_one c b)).1 (hx b 1)
    · subst hb
      exact (hy b n).symm
  · rintro ⟨y, rfl⟩
    funext b n
    refine (key b n).2 ?_
    obtain hn | hn := lt_or_ge n 2
    · rw [c.mul_apply_of_lt ψ hn, Ext.mapExactFunctor_zero]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [c.mul_apply ψ (Int.sub_add_cancel b 1) rfl]
      exact (h.mapExactFunctor_eq_zero_iff c _ _).2 ⟨_, rfl⟩

/-- If the product with the Chern class is injective, then all classes on the line bundle without
its zero section are inverse images. -/
theorem surjective_pull (hψ : Function.Injective (c.mul ψ (P := X))) :
    Function.Surjective (Classes.pull @h.isSmooth X) := by
  have key (b : ℤ) (n : ℕ) : Function.Surjective (extMap ℤ_[ℓ] (inverseImage h.isSmooth ℤ_[ℓ])
      (.refl ((inverseImage h.isSmooth ℤ_[ℓ]).obj X)) (constantIso F h.isSmooth ℓ b) n) := by
    refine (surjective_extMap_iff _ _).2 ?_
    cases n with
    | zero => exact (h.bijective_zero c b).2
    | succ n => exact (h.surjective_iff c (Int.sub_add_cancel b 1) n).2 fun y hy ↦
        c.eq_zero_of_injective_mul ψ hψ _ rfl y hy
  intro z
  choose x hx using fun b n ↦ key b n (z b n)
  exact ⟨x, funext fun b ↦ funext (hx b)⟩

end Map.IsPuncture

end WebsterWilliamson.QuotientStack
