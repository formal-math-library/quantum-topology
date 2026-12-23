/-
The powers of an algebra are determined by the smash product.
-/
import Canon.AlgebraicTopology.Spectrum.LSpectrum.Basic
import Mathlib.GroupTheory.Perm.Option

/-!
# The powers of a smash product

A smash product on the algebras over a monad on spectra is recorded together with its powers `Mʲ`
and the permutations of their factors.  These are determined by the smash product, its sphere,
associativity and symmetry.

## Main statements

* `RefinedNotions.LSpectrum.exists_powerIso`: isomorphic smash products have isomorphic powers, in
  exactly one way, with the same permutations.
* `RefinedNotions.LSpectrum.isIso_smashFamilyToPower`: the power `Mᵏ` is `M ∧ ⋯ ∧ M`.
* `RefinedNotions.LSpectrum.smashFamilyToPower_comp_map`: the power of a map `f` is `f ∧ ⋯ ∧ f`.
-/

open CategoryTheory CoordinateFree

universe u v

noncomputable section

namespace RefinedNotions.LSpectrum

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L L' : LSmashStructure 𝕃}

@[reassoc]
theorem map_app_comp_map_app (L : LSmashStructure 𝕃) {M M' M'' : 𝕃.Algebra} (f : M ⟶ M')
    (g : M' ⟶ M'') (N : 𝕃.Algebra) :
    (L.smash.map f).app N ≫ (L.smash.map g).app N = (L.smash.map (f ≫ g)).app N := by
  rw [L.smash.map_comp, NatTrans.comp_app]

@[reassoc]
theorem powerSucc_inv_naturality (L : LSmashStructure 𝕃) (j : ℕ) {M M' : 𝕃.Algebra} (f : M ⟶ M') :
    (L.powerSucc j M).inv ≫ (L.power (j + 2)).map f =
      (L.smash.map ((L.power (j + 1)).map f)).app M ≫
        (L.smash.obj ((L.power (j + 1)).obj M')).map f ≫ (L.powerSucc j M').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv, Category.assoc]
  exact L.powerSucc_naturality j f

/-- The smash product `M ∧ ⋯ ∧ M` is the power of `M`. -/
theorem isIso_smashFamilyToPower (L : LSmashStructure 𝕃) (M : 𝕃.Algebra) (k : ℕ) :
    IsIso (L.smashFamilyToPower k fun _ => 𝟙 M) := by
  obtain _ | k := k
  · exact inferInstanceAs (IsIso (L.powerZero.inv.app M))
  induction k with
  | zero => exact inferInstanceAs (IsIso (𝟙 M ≫ L.powerOne.inv.app M))
  | succ k ih =>
    have := ih
    exact inferInstanceAs (IsIso ((L.smash.map (L.smashFamilyToPower (k + 1) fun _ => 𝟙 M)).app M ≫
      (L.smash.obj _).map (𝟙 M) ≫ (L.powerSucc k M).inv))

/-- The power of a map `f` is `f ∧ ⋯ ∧ f`. -/
theorem smashFamilyToPower_comp_map (L : LSmashStructure 𝕃) {M N : 𝕃.Algebra} (f : M ⟶ N) (k : ℕ) :
    (L.smashFamilyToPower k fun _ => 𝟙 M) ≫ (L.power k).map f =
      L.smashFamilyToPower k fun _ => f := by
  obtain _ | k := k
  · exact (L.powerZero.inv.naturality f).symm.trans (Category.id_comp _)
  induction k with
  | zero =>
    exact (congrArg (· ≫ _) (Category.id_comp _)).trans (L.powerOne.inv.naturality f).symm
  | succ k ih =>
    have h : ∀ {X} (a : X ⟶ (L.power (k + 1)).obj M), ((L.smash.map a).app M ≫
        (L.smash.obj _).map (𝟙 M) ≫ (L.powerSucc k M).inv) ≫ (L.power (k + 2)).map f =
          (L.smash.map (a ≫ (L.power (k + 1)).map f)).app M ≫ (L.smash.obj _).map f ≫
            (L.powerSucc k N).inv := fun a => by
      rw [Category.assoc, Category.assoc, powerSucc_inv_naturality, CategoryTheory.Functor.map_id,
        Category.id_comp, map_app_comp_map_app_assoc]
    refine (h _).trans ?_
    rw [ih]
    rfl

variable (θ : L.smash ≅ L'.smash) (ψ : L.sphere ≅ L'.sphere)

@[reassoc]
theorem map_app_comp_app {M M' : 𝕃.Algebra} (f : M ⟶ M') (N : 𝕃.Algebra) :
    (L.smash.map f).app N ≫ (θ.hom.app M').app N =
      (θ.hom.app M).app N ≫ (L'.smash.map f).app N := by
  rw [← NatTrans.comp_app, θ.hom.naturality, NatTrans.comp_app]

/-- The isomorphisms of powers that an isomorphism of smash products gives. -/
def powerIso : ∀ j, L.power j ≅ L'.power j
  | 0 => L.powerZero ≪≫ (Functor.const _).mapIso ψ ≪≫ L'.powerZero.symm
  | 1 => L.powerOne ≪≫ L'.powerOne.symm
  | j + 2 => NatIso.ofComponents (fun M => L.powerSucc j M ≪≫
      (L.smash.mapIso ((powerIso (j + 1)).app M)).app M ≪≫ (θ.app _).app M ≪≫
        (L'.powerSucc j M).symm) fun {M M'} f => by
      have h := (powerIso (j + 1)).hom.naturality f
      simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
      rw [reassoc_of% L.powerSucc_naturality j f, powerSucc_inv_naturality,
        map_app_comp_app_assoc, map_app_comp_app_assoc, (θ.hom.app _).naturality_assoc,
        map_app_comp_app_assoc, NatTrans.naturality_assoc, map_app_comp_map_app_assoc,
        map_app_comp_map_app_assoc, h]

theorem powerIso_succ (j : ℕ) (M : 𝕃.Algebra) :
    (powerIso θ ψ (j + 2)).hom.app M ≫ (L'.powerSucc j M).hom = (L.powerSucc j M).hom ≫
      (L.smash.map ((powerIso θ ψ (j + 1)).hom.app M)).app M ≫ (θ.hom.app _).app M := by
  simp [powerIso]

theorem powerIso_two (M : 𝕃.Algebra) : (powerIso θ ψ 2).hom.app M ≫ (L'.powerSucc 0 M).hom ≫
    (L'.smash.map (L'.powerOne.hom.app M)).app M = (L.powerSucc 0 M).hom ≫
      (L.smash.map (L.powerOne.hom.app M)).app M ≫ (θ.hom.app M).app M := by
  rw [reassoc_of% powerIso_succ, ← map_app_comp_app, map_app_comp_map_app_assoc]
  simp [powerIso]

variable {θ} (hα : ∀ M N P, (L.smash.map ((θ.hom.app M).app N)).app P ≫ (θ.hom.app _).app P ≫
  (L'.assoc M N P).hom =
    (L.assoc M N P).hom ≫ (L.smash.obj M).map ((θ.hom.app N).app P) ≫ (θ.hom.app M).app _)

include hα

theorem powerIso_three (j : ℕ) (M : 𝕃.Algebra) :
    (powerIso θ ψ (j + 3)).hom.app M ≫ (L'.powerSucc (j + 1) M).hom ≫
      (L'.smash.map (L'.powerSucc j M).hom).app M ≫ (L'.assoc _ M M).hom =
        ((L.powerSucc (j + 1) M).hom ≫ (L.smash.map (L.powerSucc j M).hom).app M ≫
          (L.assoc _ M M).hom) ≫ (L.smash.map ((powerIso θ ψ (j + 1)).hom.app M)).app _ ≫
            (L.smash.obj _).map ((θ.hom.app M).app M) ≫ (θ.hom.app _).app _ := by
  rw [reassoc_of% powerIso_succ, ← map_app_comp_app_assoc, map_app_comp_map_app_assoc,
    powerIso_succ, ← map_app_comp_map_app_assoc, ← map_app_comp_map_app_assoc, hα,
    reassoc_of% L.assoc_naturality_left]
  simp only [Category.assoc]

variable (hτ : ∀ M N, (L.braid M N).hom ≫ (θ.hom.app N).app M =
  (θ.hom.app M).app N ≫ (L'.braid M N).hom)

include hτ

theorem powerAct_swap_comp_powerIso (j : ℕ) (M : 𝕃.Algebra) :
    (L.powerAct (j + 3) (Equiv.swap (Fin.last (j + 1)).castSucc (Fin.last (j + 2)))).app M ≫
      (powerIso θ ψ (j + 3)).hom.app M = (powerIso θ ψ (j + 3)).hom.app M ≫
    (L'.powerAct (j + 3) (Equiv.swap (Fin.last (j + 1)).castSucc (Fin.last (j + 2)))).app M := by
  rw [← cancel_mono ((L'.powerSucc (j + 1) M).hom ≫
    (L'.smash.map (L'.powerSucc j M).hom).app M ≫ (L'.assoc _ M M).hom), Category.assoc,
    powerIso_three ψ hα, Category.assoc ((powerIso θ ψ (j + 3)).hom.app M), L'.powerAct_swap_succ]
  simp only [Category.assoc]
  rw [reassoc_of% L.powerAct_swap_succ, reassoc_of% powerIso_three ψ hα,
    ← (θ.hom.app _).naturality, ← Functor.map_comp_assoc, ← hτ, Functor.map_comp_assoc,
    (L.smash.map _).naturality_assoc]

/-- The isomorphisms of powers respect the permutations of the factors. -/
theorem powerAct_comp_powerIso (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    L.powerAct n σ ≫ (powerIso θ ψ n).hom = (powerIso θ ψ n).hom ≫ L'.powerAct n σ := by
  obtain _ | n := n
  · rw [Subsingleton.elim σ 1, L.powerAct_one, L'.powerAct_one, Category.id_comp, Category.comp_id]
  induction n with
  | zero =>
    rw [Subsingleton.elim (α := Equiv.Perm (Fin 1)) σ 1, L.powerAct_one, L'.powerAct_one,
      Category.id_comp, Category.comp_id]
  | succ n ih =>
    have hσ : σ ∈ Submonoid.closure
        (Set.range fun i : Fin (n + 1) => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    induction hσ using Submonoid.closure_induction with
    | one => rw [L.powerAct_one, L'.powerAct_one, Category.id_comp, Category.comp_id]
    | mul σ τ _ _ hσ hτ =>
      rw [L.powerAct_mul, L'.powerAct_mul, Category.assoc, hτ, reassoc_of% hσ]
    | mem σ hσ =>
      obtain ⟨i, rfl⟩ := hσ
      refine NatTrans.ext (funext fun M => ?_)
      rw [NatTrans.comp_app, NatTrans.comp_app]
      induction i using Fin.lastCases with
      | cast i =>
        have h : Equiv.swap i.castSucc.castSucc i.castSucc.succ = finSuccEquivLast.symm.permCongr
            (Equiv.swap i.castSucc i.succ).optionCongr := by
          rw [Equiv.optionCongr_swap, Equiv.permCongr_def, Equiv.symm_trans_swap_trans,
            finSuccEquivLast_symm_some, finSuccEquivLast_symm_some, Fin.succ_castSucc]
        have ih := NatTrans.congr_app (ih (Equiv.swap i.castSucc i.succ)) M
        rw [NatTrans.comp_app, NatTrans.comp_app] at ih
        dsimp only
        rw [← cancel_mono (L'.powerSucc n M).hom, Category.assoc, Category.assoc, powerIso_succ, h,
          L'.powerAct_castSucc, reassoc_of% powerIso_succ, reassoc_of% L.powerAct_castSucc,
          map_app_comp_map_app_assoc, ih, ← map_app_comp_app, map_app_comp_map_app_assoc]
      | last =>
        obtain _ | n := n
        · have h := L.powerAct_swap_zero M
          have h' := L'.powerAct_swap_zero M
          rw [← cancel_mono ((L'.powerSucc 0 M).hom ≫
            (L'.smash.map (L'.powerOne.hom.app M)).app M), Category.assoc, powerIso_two,
            Category.assoc]
          refine ((reassoc_of% h) _).trans (.trans ?_ (congrArg (_ ≫ ·) h').symm)
          rw [Category.assoc, reassoc_of% powerIso_two, hτ]
        · exact powerAct_swap_comp_powerIso ψ hα hτ n M

/-- **The powers are determined by the smash product.**  An isomorphism of two smash products and
of their spheres that respects associativity and symmetry gives exactly one family of natural
isomorphisms of the powers that respects `M⁰ = S`, `M¹ = M` and `M^{j+2} ≅ M^{j+1} ∧ M`, and these
isomorphisms respect the permutations of the factors. -/
theorem exists_powerIso : ∃ e : ∀ j, L.power j ≅ L'.power j,
    (∀ j σ, L.powerAct j σ ≫ (e j).hom = (e j).hom ≫ L'.powerAct j σ) ∧
      ∀ e' : ∀ j, L.power j ≅ L'.power j, e' = e ↔
        (e' 0).hom ≫ L'.powerZero.hom = L.powerZero.hom ≫ (Functor.const _).map ψ.hom ∧
        (e' 1).hom ≫ L'.powerOne.hom = L.powerOne.hom ∧
        ∀ j M, (e' (j + 2)).hom.app M ≫ (L'.powerSucc j M).hom = (L.powerSucc j M).hom ≫
          (L.smash.map ((e' (j + 1)).hom.app M)).app M ≫ (θ.hom.app _).app M := by
  refine ⟨powerIso θ ψ, powerAct_comp_powerIso ψ hα hτ, fun e' => ⟨?_, fun ⟨h₀, h₁, h₂⟩ => ?_⟩⟩
  · rintro rfl
    exact ⟨by simp [powerIso], by simp [powerIso], powerIso_succ θ ψ⟩
  · have h : ∀ j, e' (j + 1) = powerIso θ ψ (j + 1) := fun j => by
      induction j with
      | zero => exact Iso.ext ((cancel_mono L'.powerOne.hom).1 (h₁.trans (by simp [powerIso])))
      | succ j ih =>
        refine Iso.ext (NatTrans.ext (funext fun M => (cancel_mono (L'.powerSucc j M).hom).1 ?_))
        rw [h₂, ih, powerIso_succ]
    funext j
    obtain _ | j := j
    · exact Iso.ext ((cancel_mono L'.powerZero.hom).1 (h₀.trans (by simp [powerIso])))
    · exact h j

end RefinedNotions.LSpectrum

end
