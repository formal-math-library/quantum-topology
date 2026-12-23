import Canon.CategoryTheory.Monoidal.FibreFunctor

/-!
# Endomorphisms of a fibre functor that commute with the factors of a derivation

Let classes on windows read the monoidal structure of `F` through an injective pairing and let a
derivation `e` be the action of classes whose actions on pairs are `u` on a product and `u'` on
its second factor. If a natural endomorphism `η` respects every relation by `u` and by `u'`
between paired classes, then on `F A ⊗ F B` it commutes with `e ⊗ 1` and with `1 ⊗ e`.

## Main results

* `SatakeTheory.commute_of_stable_windows`: one linear map.
* `SatakeTheory.commute_tensor_factors_of_windows`: both factors of a derivation.
-/

noncomputable section

universe u w v v'

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace SatakeTheory

variable {k : Type u} [CommRing k]

/-- If eventually injective readings `P` turn `R` into `a` and `T` respects the relations by `a`
between readings, then `T` commutes with `R`. -/
theorem commute_of_stable_windows {V : Type u} [AddCommGroup V] [Module k V]
    {W : ℕ → ℕ → ModuleCat.{w} k} (P : ∀ b c, V →ₗ[k] W b c) (a : ∀ b c, W b c →ₗ[k] W b c)
    (R T : V →ₗ[k] V)
    (hinj : ∃ n, ∀ b c, n ≤ b → b + n ≤ c → Function.Injective (P b c))
    (hR : ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ z, a b c (P b c z) = P b c (R z))
    (hT : ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ z z', a b c (P b c z) = P b c z' →
      a b c (P b c (T z)) = P b c (T z')) :
    T ∘ₗ R = R ∘ₗ T := by
  obtain ⟨n₁, h₁⟩ := hinj
  obtain ⟨n₂, h₂⟩ := hR
  obtain ⟨n₃, h₃⟩ := hT
  let n := n₁ + n₂ + n₃
  have hn : ∀ m, m ≤ n → m ≤ n ∧ n + m ≤ n + n := fun m hm => ⟨hm, by omega⟩
  obtain ⟨e₁, e₁'⟩ := hn n₁ (by omega)
  obtain ⟨e₂, e₂'⟩ := hn n₂ (by omega)
  obtain ⟨e₃, e₃'⟩ := hn n₃ (by omega)
  refine LinearMap.ext fun z => h₁ n (n + n) e₁ e₁' ?_
  exact (h₃ n (n + n) e₃ e₃' z (R z) (h₂ n (n + n) e₂ e₂' z)).symm.trans
    (h₂ n (n + n) e₂ e₂' (T z))

variable {C : Type v'} [Category.{v} C] [MonoidalCategory C] {F : C ⥤ ModuleCat.{u} k} [F.Monoidal]

/-- **An endomorphism that respects the relations of the classes of a derivation between pairs
commutes with both factors of the derivation.** -/
theorem commute_tensor_factors_of_windows {cl : C → ℕ → ℕ → ModuleCat.{w} k}
    {cl₂ : C → C → ℕ → ℕ → ℕ → ModuleCat.{w} k}
    (box : ∀ A B a b c, cl A b c →ₗ[k] cl B a b →ₗ[k] cl₂ A B a b c)
    (pair : ∀ A B a b c, cl (A ⊗ B) a c →ₗ[k] cl₂ A B a b c)
    (bottom : ∀ A b, F.obj A →ₗ[k] cl A 0 b) (lift : ∀ A b c, F.obj A →ₗ[k] cl A b c)
    (hinj : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective (pair A B 0 b c ∘ₗ bottom (A ⊗ B) c))
    (hμ : ∀ A B : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ (x : F.obj A) (y : F.obj B),
      pair A B 0 b c (bottom (A ⊗ B) c ((Functor.LaxMonoidal.μ F A B).hom (x ⊗ₜ y))) =
        box A B 0 b c (lift A b c x) (bottom B b y))
    (e η : F ⟶ F) (he : F.IsMonoidalDerivation e) (act : ∀ A a b, cl A a b →ₗ[k] cl A a b)
    (u u' : ∀ A B a b c, cl₂ A B a b c →ₗ[k] cl₂ A B a b c)
    (hbottom : ∀ A : C, ∃ n, ∀ b, n ≤ b → ∀ x,
      bottom A b ((e.app A).hom x) = act A 0 b (bottom A b x))
    (hpair : ∀ A B : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ z,
      pair A B 0 b c (act (A ⊗ B) 0 c z) = u A B 0 b c (pair A B 0 b c z))
    (hbox : ∀ A B : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x y,
      u' A B 0 b c (box A B 0 b c x y) = box A B 0 b c x (act B 0 b y))
    (hη : ∀ A B : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ z z',
      let P := pair A B 0 b c ∘ₗ bottom (A ⊗ B) c
      (u A B 0 b c (P z) = P z' →
        u A B 0 b c (P ((η.app (A ⊗ B)).hom z)) = P ((η.app (A ⊗ B)).hom z')) ∧
      (u' A B 0 b c (P z) = P z' →
        u' A B 0 b c (P ((η.app (A ⊗ B)).hom z)) = P ((η.app (A ⊗ B)).hom z')))
    (A B : C) :
    let d := Functor.LaxMonoidal.μ F A B ≫ η.app (A ⊗ B) ≫ Functor.OplaxMonoidal.δ F A B
    d ≫ (e.app A ▷ F.obj B) = (e.app A ▷ F.obj B) ≫ d ∧
      d ≫ (F.obj A ◁ e.app B) = (F.obj A ◁ e.app B) ≫ d := by
  intro d
  -- the second factor as an endomorphism of the value at the product
  let R : F.obj (A ⊗ B) →ₗ[k] F.obj (A ⊗ B) :=
    (Functor.OplaxMonoidal.δ F A B ≫ (F.obj A ◁ e.app B) ≫ Functor.LaxMonoidal.μ F A B).hom
  have hδμ : ∀ t, (Functor.OplaxMonoidal.δ F A B).hom ((Functor.LaxMonoidal.μ F A B).hom t) = t :=
    fun t => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Functor.Monoidal.μ_δ F A B)) t
  have hμδ : ∀ z, (Functor.LaxMonoidal.μ F A B).hom ((Functor.OplaxMonoidal.δ F A B).hom z) = z :=
    fun z => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Functor.Monoidal.δ_μ F A B)) z
  have hR : ∀ t, R ((Functor.LaxMonoidal.μ F A B).hom t) =
      (Functor.LaxMonoidal.μ F A B).hom ((F.obj A ◁ e.app B).hom t) := fun t =>
    congrArg (fun t => (Functor.LaxMonoidal.μ F A B).hom ((F.obj A ◁ e.app B).hom t)) (hδμ t)
  let T : F.obj (A ⊗ B) →ₗ[k] F.obj (A ⊗ B) := (η.app (A ⊗ B)).hom
  let E : F.obj (A ⊗ B) →ₗ[k] F.obj (A ⊗ B) := (e.app (A ⊗ B)).hom
  let P := fun b c => pair A B 0 b c ∘ₗ bottom (A ⊗ B) c
  have hright : T ∘ₗ R = R ∘ₗ T := by
    obtain ⟨n₁, h₁⟩ := hμ A B
    obtain ⟨n₂, h₂⟩ := hbox A B
    obtain ⟨n₃, h₃⟩ := hbottom B
    obtain ⟨n₄, h₄⟩ := hη A B
    refine commute_of_stable_windows P (fun b c => u' A B 0 b c) R T (hinj A B)
      ⟨n₁ + n₂ + n₃, fun b c hb hc z => ?_⟩ ⟨n₄, fun b c hb hc z z' => (h₄ b c hb hc z z').2⟩
    have h : u' A B 0 b c ∘ₗ P b c ∘ₗ (Functor.LaxMonoidal.μ F A B).hom =
        P b c ∘ₗ R ∘ₗ (Functor.LaxMonoidal.μ F A B).hom :=
      TensorProduct.ext' fun x y => by
        simp only [LinearMap.comp_apply, P, hR]
        rw [h₁ b c (by omega) (by omega), h₂ b c (by omega) (by omega), ← h₃ b (by omega)]
        exact (h₁ b c (by omega) (by omega) x _).symm
    rw [← hμδ z]
    exact LinearMap.congr_fun h _
  have hsum : T ∘ₗ E = E ∘ₗ T := by
    obtain ⟨n₁, h₁⟩ := hpair A B
    obtain ⟨n₂, h₂⟩ := hbottom (A ⊗ B)
    obtain ⟨n₃, h₃⟩ := hη A B
    refine commute_of_stable_windows P (fun b c => u A B 0 b c) E T (hinj A B)
      ⟨n₁ + n₂, fun b c hb hc z => ?_⟩ ⟨n₃, fun b c hb hc z z' => (h₃ b c hb hc z z').1⟩
    simp only [P, E, LinearMap.comp_apply]
    rw [h₂ c (by omega), h₁ b c (by omega) (by omega)]
  have hE : ∀ t, E ((Functor.LaxMonoidal.μ F A B).hom t) =
      (Functor.LaxMonoidal.μ F A B).hom ((e.app A ▷ F.obj B).hom t + (F.obj A ◁ e.app B).hom t) := by
    intro t
    have h : E ∘ₗ (Functor.LaxMonoidal.μ F A B).hom =
        (Functor.LaxMonoidal.μ F A B).hom ∘ₗ
          ((e.app A ▷ F.obj B).hom + (F.obj A ◁ e.app B).hom) :=
      TensorProduct.ext' fun x y => (he.app_μ A B x y).trans (map_add _ _ _).symm
    exact LinearMap.congr_fun h t
  have hd : ∀ (L : F.obj (A ⊗ B) →ₗ[k] F.obj (A ⊗ B)) (f : F.obj A ⊗ F.obj B ⟶ F.obj A ⊗ F.obj B),
      T ∘ₗ L = L ∘ₗ T →
      (∀ t, L ((Functor.LaxMonoidal.μ F A B).hom t) = (Functor.LaxMonoidal.μ F A B).hom (f.hom t)) →
      ∀ t, d.hom (f.hom t) = f.hom (d.hom t) := fun L f hL hf t => by
    have h := congrArg (Functor.OplaxMonoidal.δ F A B).hom
      (LinearMap.congr_fun hL ((Functor.LaxMonoidal.μ F A B).hom t))
    have h' := hf ((Functor.OplaxMonoidal.δ F A B).hom (T ((Functor.LaxMonoidal.μ F A B).hom t)))
    rw [hμδ] at h'
    simp only [LinearMap.comp_apply, hf, h', hδμ] at h
    exact h
  have h2 := hd R (F.obj A ◁ e.app B) hright hR
  refine ⟨ModuleCat.hom_ext (LinearMap.ext fun t => ?_),
    ModuleCat.hom_ext (LinearMap.ext fun t => (h2 t).symm)⟩
  have h3 := hd E (e.app A ▷ F.obj B + F.obj A ◁ e.app B) hsum hE t
  change d.hom ((e.app A ▷ F.obj B).hom t + (F.obj A ◁ e.app B).hom t) =
    (e.app A ▷ F.obj B).hom (d.hom t) + (F.obj A ◁ e.app B).hom (d.hom t) at h3
  rw [map_add, h2] at h3
  exact (add_right_cancel h3).symm

end SatakeTheory

end
