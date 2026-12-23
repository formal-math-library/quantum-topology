/-
Isomorphisms of functors with balancings from their values on a section.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedDataGeneration

/-!
# Extension of isomorphisms between functors with balancings

Let `Φ` and `Ψ` be functors of two variables `M × N → L` with balancings over a monoidal
category `X` (`TensorCat.BalancedData`). When the two module categories are generated from
base objects `m₀` and `n₀`, an isomorphism between `Φ` and `Ψ` is determined by its values
on few pairs of objects, and can be built from them.

* `BalancedData.exists_natIso_of_base`: if every object `m` is naturally `m₀ ⊙ᵣ S m`, a
  natural isomorphism `Φ (m₀, -) ≅ Ψ (m₀, -)` extends to a natural isomorphism `Φ ≅ Ψ`
  that commutes with the balancings at the triples `(m₀, S w, n)`.
* `BalancedData.exists_natIso_base_of_section`: if every object `n` is naturally
  `T n ⊙ₗ n₀` and `m₀ ⊙ᵣ T n` is naturally `σ (p n)`, a natural isomorphism
  `Φ (σ -, n₀) ≅ Ψ (σ -, n₀)` gives a natural isomorphism `Φ (m₀, -) ≅ Ψ (m₀, -)`.
* `BalancedData.exists_iso_of_section`: together, under three compatibilities between the
  isomorphisms of objects, a natural isomorphism `Φ (σ -, n₀) ≅ Ψ (σ -, n₀)` extends to
  an isomorphism of functors with balancings.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅

namespace BalancedData

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction X M] {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction X N]
  {L : Type u₄} [Category.{v₄} L]

/-- Let every object `m` of `M` be `m₀ ⊙ᵣ S m`, naturally in `m`, the isomorphism at `m₀`
being the unitor of the action. Then every natural isomorphism `Φ (m₀, -) ≅ Ψ (m₀, -)`
extends to a natural isomorphism `Φ ≅ Ψ` of functors of two variables that commutes with
the balancings at the triples `(m₀, S w, n)`. -/
theorem exists_natIso_of_base (Φ Ψ : BalancedData X M N L) {m₀ : M} (S : M ⥤ X)
    (κ : ∀ m : M, m₀ ⊙ᵣ S.obj m ≅ m)
    (hκ : ∀ {m m' : M} (f : m ⟶ m'), m₀ ⊴ᵣ S.map f ≫ (κ m').hom = (κ m).hom ≫ f)
    (e : S.obj m₀ ≅ 𝟙_ X) (he : (κ m₀).hom = m₀ ⊴ᵣ e.hom ≫ (ρᵣ m₀).hom)
    (θ₀ : Φ.functor.obj m₀ ≅ Ψ.functor.obj m₀) :
    ∃ θ : Φ.functor ≅ Ψ.functor, θ.app m₀ = θ₀ ∧
      ∀ (w : M) (n : N), CommAt θ.hom m₀ (S.obj w) n := by
  have hκ' : ∀ {m m' : M} (f : m ⟶ m'), f ≫ (κ m').inv = (κ m).inv ≫ m₀ ⊴ᵣ S.map f := by
    intro m m' f
    rw [Iso.comp_inv_eq, Category.assoc, hκ, Iso.inv_hom_id_assoc]
  let c : ∀ (m : M) (n : N), (Φ.functor.obj m).obj n ≅ (Ψ.functor.obj m).obj n := fun m n =>
    (Φ.functor.mapIso (κ m).symm).app n ≪≫ Φ.balancing m₀ (S.obj m) n ≪≫
      θ₀.app (S.obj m ⊙ₗ n) ≪≫ (Ψ.balancing m₀ (S.obj m) n).symm ≪≫
        (Ψ.functor.mapIso (κ m)).app n
  have hc : ∀ (m : M) (n : N), (c m n).hom = (Φ.functor.map (κ m).inv).app n ≫
      (Φ.balancing m₀ (S.obj m) n).hom ≫ θ₀.hom.app (S.obj m ⊙ₗ n) ≫
        (Ψ.balancing m₀ (S.obj m) n).inv ≫ (Ψ.functor.map (κ m).hom).app n := fun m n => rfl
  have hn : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
      (Φ.functor.obj m).map g ≫ (c m n').hom = (c m n).hom ≫ (Ψ.functor.obj m).map g := by
    intro m n n' g
    rw [hc, hc]
    simp only [Category.assoc]
    rw [NatTrans.naturality_assoc, Φ.balancing_naturality_right_assoc,
      θ₀.hom.naturality_assoc, ← Ψ.balancing_inv_naturality_right_assoc, NatTrans.naturality]
  have hm : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      (Φ.functor.map f).app n ≫ (c m' n).hom = (c m n).hom ≫ (Ψ.functor.map f).app n := by
    intro m m' f n
    rw [hc, hc]
    simp only [Category.assoc]
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, hκ', Functor.map_comp,
      NatTrans.comp_app_assoc, Φ.balancing_naturality_middle_assoc, θ₀.hom.naturality_assoc,
      ← Ψ.balancing_inv_naturality_middle_assoc, ← NatTrans.comp_app, ← Functor.map_comp, hκ,
      Functor.map_comp, NatTrans.comp_app]
  let θ : Φ.functor ≅ Ψ.functor :=
    NatIso.ofComponents (fun m => NatIso.ofComponents (fun n => c m n) (hn m))
      (fun f => by ext n; exact hm f n)
  have hθ : ∀ (m : M) (n : N), (θ.hom.app m).app n = (c m n).hom := fun m n => rfl
  have h₀ : ∀ n : N, (c m₀ n).hom = θ₀.hom.app n := by
    intro n
    have hinv : (κ m₀).inv = (ρᵣ m₀).inv ≫ m₀ ⊴ᵣ e.inv := by
      rw [← cancel_epi (κ m₀).hom, Iso.hom_inv_id, he, Category.assoc, Iso.hom_inv_id_assoc,
        MonoidalRightAction.actionHomRight_hom_inv]
    have t₁ : (Φ.functor.map (ρᵣ m₀).inv).app n ≫ (Φ.balancing m₀ (𝟙_ X) n).hom =
        (Φ.functor.obj m₀).map (λₗ n).inv := by
      rw [← cancel_mono ((Φ.functor.obj m₀).map (λₗ n).hom), Category.assoc, Φ.triangle,
        ← NatTrans.comp_app, ← Functor.map_comp, Iso.inv_hom_id, ← Functor.map_comp,
        Iso.inv_hom_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        NatTrans.id_app]
    have t₂ : (Ψ.balancing m₀ (𝟙_ X) n).inv ≫ (Ψ.functor.map (ρᵣ m₀).hom).app n =
        (Ψ.functor.obj m₀).map (λₗ n).hom := by
      rw [Iso.inv_comp_eq, Ψ.triangle]
    rw [hc, hinv, he]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [Φ.balancing_naturality_middle_assoc, reassoc_of% t₁,
      Ψ.balancing_inv_naturality_middle_assoc, t₂, θ₀.hom.naturality_assoc,
      θ₀.hom.naturality_assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      MonoidalLeftAction.inv_hom_actionHomLeft_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  refine ⟨θ, ?_, fun w n => ?_⟩
  · ext n
    exact h₀ n
  · unfold CommAt
    have hw : (κ (m₀ ⊙ᵣ S.obj w)).hom = m₀ ⊴ᵣ S.map (κ w).hom := by
      rw [← cancel_mono (κ w).hom, hκ]
    have hw' : (κ (m₀ ⊙ᵣ S.obj w)).inv = m₀ ⊴ᵣ S.map (κ w).inv := by
      rw [← cancel_epi (κ (m₀ ⊙ᵣ S.obj w)).hom, Iso.hom_inv_id, hw,
        ← MonoidalRightAction.actionHomRight_comp, ← Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, MonoidalRightAction.actionHomRight_id]
    rw [hθ, hθ, h₀, hc, hw, hw']
    simp only [Category.assoc]
    rw [Φ.balancing_naturality_middle_assoc, θ₀.hom.naturality_assoc,
      Ψ.balancing_inv_naturality_middle_assoc, Iso.inv_hom_id, Category.comp_id,
      ← Functor.map_comp, ← MonoidalLeftAction.comp_actionHomLeft, ← Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, MonoidalLeftAction.id_actionHomLeft,
      CategoryTheory.Functor.map_id, Category.comp_id]

/-- Let every object `n` of `N` be `T n ⊙ₗ n₀`, naturally in `n`, and let `m₀ ⊙ᵣ T n` be
`σ (p n)`, naturally in `n`, for functors `σ : R ⥤ M` and `p : N ⥤ R`. Then a natural
isomorphism `Φ (σ -, n₀) ≅ Ψ (σ -, n₀)` gives a natural isomorphism `Φ (m₀, -) ≅ Ψ (m₀, -)`:
move `T n` across, from `n` to `m₀`, by the balancings. -/
theorem exists_natIso_base_of_section (Φ Ψ : BalancedData X M N L) (m₀ : M) (n₀ : N)
    {R : Type u₅} [Category.{v₅} R] (T : N ⥤ X) (σ : R ⥤ M) (p : N ⥤ R)
    (h : ∀ n : N, n ≅ T.obj n ⊙ₗ n₀)
    (hh : ∀ {n n' : N} (f : n ⟶ n'), f ≫ (h n').hom = (h n).hom ≫ T.map f ⊵ₗ n₀)
    (j : ∀ n : N, m₀ ⊙ᵣ T.obj n ≅ σ.obj (p.obj n))
    (hj : ∀ {n n' : N} (f : n ⟶ n'),
      m₀ ⊴ᵣ T.map f ≫ (j n').hom = (j n).hom ≫ σ.map (p.map f))
    (θc : σ ⋙ Φ.functor.flip.obj n₀ ≅ σ ⋙ Ψ.functor.flip.obj n₀) :
    ∃ θ₀ : Φ.functor.obj m₀ ≅ Ψ.functor.obj m₀, ∀ n : N, θ₀.hom.app n =
      (Φ.functor.obj m₀).map (h n).hom ≫ (Φ.balancing m₀ (T.obj n) n₀).inv ≫
        (Φ.functor.map (j n).hom).app n₀ ≫ θc.hom.app (p.obj n) ≫
          (Ψ.functor.map (j n).inv).app n₀ ≫ (Ψ.balancing m₀ (T.obj n) n₀).hom ≫
            (Ψ.functor.obj m₀).map (h n).inv := by
  have hh' : ∀ {n n' : N} (f : n ⟶ n'), T.map f ⊵ₗ n₀ ≫ (h n').inv = (h n).inv ≫ f := by
    intro n n' f
    rw [Iso.comp_inv_eq, Category.assoc, hh, Iso.inv_hom_id_assoc]
  have hj' : ∀ {n n' : N} (f : n ⟶ n'),
      σ.map (p.map f) ≫ (j n').inv = (j n).inv ≫ m₀ ⊴ᵣ T.map f := by
    intro n n' f
    rw [Iso.comp_inv_eq, Category.assoc, hj, Iso.inv_hom_id_assoc]
  have hθc : ∀ {n n' : N} (f : n ⟶ n'),
      (Φ.functor.map (σ.map (p.map f))).app n₀ ≫ θc.hom.app (p.obj n') =
        θc.hom.app (p.obj n) ≫ (Ψ.functor.map (σ.map (p.map f))).app n₀ :=
    fun f => θc.hom.naturality (p.map f)
  let c : ∀ n : N, (Φ.functor.obj m₀).obj n ≅ (Ψ.functor.obj m₀).obj n := fun n =>
    (Φ.functor.obj m₀).mapIso (h n) ≪≫ (Φ.balancing m₀ (T.obj n) n₀).symm ≪≫
      (Φ.functor.mapIso (j n)).app n₀ ≪≫ θc.app (p.obj n) ≪≫
        (Ψ.functor.mapIso (j n).symm).app n₀ ≪≫ Ψ.balancing m₀ (T.obj n) n₀ ≪≫
          (Ψ.functor.obj m₀).mapIso (h n).symm
  have hc : ∀ n : N, (c n).hom =
      (Φ.functor.obj m₀).map (h n).hom ≫ (Φ.balancing m₀ (T.obj n) n₀).inv ≫
        (Φ.functor.map (j n).hom).app n₀ ≫ θc.hom.app (p.obj n) ≫
          (Ψ.functor.map (j n).inv).app n₀ ≫ (Ψ.balancing m₀ (T.obj n) n₀).hom ≫
            (Ψ.functor.obj m₀).map (h n).inv := fun n => rfl
  refine ⟨NatIso.ofComponents c fun {n n'} f => ?_, hc⟩
  rw [hc, hc]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, hh, Functor.map_comp_assoc,
    ← Φ.balancing_inv_naturality_middle_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    hj, Functor.map_comp, NatTrans.comp_app_assoc, reassoc_of% hθc f,
    ← NatTrans.comp_app_assoc, ← Functor.map_comp, hj', Functor.map_comp,
    NatTrans.comp_app_assoc, Ψ.balancing_naturality_middle_assoc, ← Functor.map_comp, hh',
    Functor.map_comp]

/-- **Extension from a section.** Let `Φ` and `Ψ` be functors of two variables with
balancings over `X`. Let every object `m` of `M` be `m₀ ⊙ᵣ S m` and every object `n` of `N`
be `T n ⊙ₗ n₀`, naturally, let `m₀ ⊙ᵣ T n` be `σ (p n)`, naturally, and let these
isomorphisms be compatible at `m₀` and at the objects `σ c`. If moreover the objects `S m`
and `T n` generate `X` in the sense of `BalancedData.commAt_of_generators`, then every natural
isomorphism `Φ (σ -, n₀) ≅ Ψ (σ -, n₀)` extends to an isomorphism between `Φ` and `Ψ` as
functors with balancings. -/
theorem exists_iso_of_section (Φ Ψ : BalancedData X M N L) {m₀ : M} {n₀ : N}
    {R : Type u₅} [Category.{v₅} R] (S : M ⥤ X) (T : N ⥤ X) (σ : R ⥤ M) (p : N ⥤ R)
    (κ : ∀ m : M, m₀ ⊙ᵣ S.obj m ≅ m)
    (hκ : ∀ {m m' : M} (f : m ⟶ m'), m₀ ⊴ᵣ S.map f ≫ (κ m').hom = (κ m).hom ≫ f)
    (e : S.obj m₀ ≅ 𝟙_ X) (he : (κ m₀).hom = m₀ ⊴ᵣ e.hom ≫ (ρᵣ m₀).hom)
    (h : ∀ n : N, n ≅ T.obj n ⊙ₗ n₀)
    (hh : ∀ {n n' : N} (f : n ⟶ n'), f ≫ (h n').hom = (h n).hom ≫ T.map f ⊵ₗ n₀)
    (j : ∀ n : N, m₀ ⊙ᵣ T.obj n ≅ σ.obj (p.obj n))
    (hj : ∀ {n n' : N} (f : n ⟶ n'),
      m₀ ⊴ᵣ T.map f ≫ (j n').hom = (j n).hom ≫ σ.map (p.map f))
    (g : ∀ c : R, T.obj (S.obj (σ.obj c) ⊙ₗ n₀) ≅ S.obj (σ.obj c))
    (hg : ∀ c : R, (h (S.obj (σ.obj c) ⊙ₗ n₀)).hom = (g c).inv ⊵ₗ n₀)
    (q : ∀ c : R, c ≅ p.obj (S.obj (σ.obj c) ⊙ₗ n₀))
    (hq : ∀ c : R, σ.map (q c).hom =
      (κ (σ.obj c)).inv ≫ m₀ ⊴ᵣ (g c).inv ≫ (j (S.obj (σ.obj c) ⊙ₗ n₀)).hom)
    (hs : ∀ m w : M, ∃ m' : M, Nonempty (S.obj m ⊗ S.obj w ≅ S.obj m'))
    (hX : ∀ x : X, ∃ (w : M) (x₂ : X), Nonempty (S.obj w ⊗ x₂ ≅ x) ∧
      (∃ w' : M, Nonempty (m₀ ⊙ᵣ S.obj w' ≅ m₀ ⊙ᵣ x₂) ∧
        ∀ n : N, ∃ n' : N, Nonempty (T.obj n' ≅ S.obj w' ⊗ T.obj n)) ∧
      (∀ n : N, ∃ n' : N, Nonempty (T.obj n' ≅ x₂ ⊗ T.obj n)) ∧
      ∀ m : M, ∃ m' : M, Nonempty (x₂ ⊗ S.obj m' ≅ S.obj m ⊗ x₂))
    (θc : σ ⋙ Φ.functor.flip.obj n₀ ≅ σ ⋙ Ψ.functor.flip.obj n₀) :
    ∃ θ : Φ.Iso Ψ, ∀ c : R, (θ.iso (σ.obj c) n₀).hom = θc.hom.app c := by
  obtain ⟨θ₀, hθ₀⟩ := exists_natIso_base_of_section Φ Ψ m₀ n₀ T σ p h hh j hj θc
  obtain ⟨θ, hθ, hA⟩ := exists_natIso_of_base Φ Ψ S κ hκ e he θ₀
  have hθ' : ∀ n : N, (θ.hom.app m₀).app n = θ₀.hom.app n := by
    intro n
    rw [← hθ]
    rfl
  have hθc : ∀ {c c' : R} (f : c ⟶ c'),
      (Φ.functor.map (σ.map f)).app n₀ ≫ θc.hom.app c' =
        θc.hom.app c ≫ (Ψ.functor.map (σ.map f)).app n₀ :=
    fun f => θc.hom.naturality f
  have key : ∀ c : R, (θ.hom.app (σ.obj c)).app n₀ = θc.hom.app c := by
    intro c
    have hinv : (h (S.obj (σ.obj c) ⊙ₗ n₀)).inv = (g c).hom ⊵ₗ n₀ := by
      rw [← cancel_epi (h (S.obj (σ.obj c) ⊙ₗ n₀)).hom, Iso.hom_inv_id, hg,
        MonoidalLeftAction.inv_hom_actionHomLeft]
    have hq' : σ.map (q c).inv =
        (j (S.obj (σ.obj c) ⊙ₗ n₀)).inv ≫ m₀ ⊴ᵣ (g c).hom ≫ (κ (σ.obj c)).hom := by
      rw [← cancel_epi (σ.map (q c).hom), ← Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, hq]
      simp
    have a := hA (σ.obj c) n₀
    unfold CommAt at a
    rw [hθ', hθ₀, hg, hinv, ← Φ.balancing_inv_naturality_middle_assoc, Iso.hom_inv_id_assoc,
      ← cancel_mono (Ψ.balancing m₀ (S.obj (σ.obj c)) n₀).inv] at a
    simp only [Category.assoc] at a
    rw [← Ψ.balancing_naturality_middle_assoc, Iso.hom_inv_id, Category.comp_id,
      Category.comp_id] at a
    have b := NatTrans.congr_app (θ.hom.naturality (κ (σ.obj c)).inv) n₀
    rw [NatTrans.comp_app, NatTrans.comp_app, ← a] at b
    have d : (Φ.functor.map (σ.map (q c).hom)).app n₀ ≫
        θc.hom.app (p.obj (S.obj (σ.obj c) ⊙ₗ n₀)) ≫
          (Ψ.functor.map (σ.map (q c).inv)).app n₀ = (θ.hom.app (σ.obj c)).app n₀ := by
      rw [hq, hq']
      simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
      rw [reassoc_of% b, ← NatTrans.comp_app, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id]
    rw [← d, reassoc_of% hθc (q c).hom, ← NatTrans.comp_app, ← Functor.map_comp,
      ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app]
    exact Category.comp_id (θc.hom.app c)
  have hQ : ∀ n : N, CommAt θ.hom m₀ (T.obj n) n₀ := by
    intro n
    unfold CommAt
    have a : θ₀.hom.app (T.obj n ⊙ₗ n₀) = (Φ.balancing m₀ (T.obj n) n₀).inv ≫
        (Φ.functor.map (j n).hom).app n₀ ≫ θc.hom.app (p.obj n) ≫
          (Ψ.functor.map (j n).inv).app n₀ ≫ (Ψ.balancing m₀ (T.obj n) n₀).hom := by
      have a' := θ₀.hom.naturality (h n).hom
      rw [hθ₀ n] at a'
      simp only [Category.assoc] at a'
      rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.comp_id] at a'
      exact (cancel_epi _).1 a'
    have b := NatTrans.congr_app (θ.hom.naturality (j n).hom) n₀
    rw [NatTrans.comp_app, NatTrans.comp_app, key] at b
    have c : (Ψ.functor.map (j n).hom).app n₀ ≫ (Ψ.functor.map (j n).inv).app n₀ = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, NatTrans.id_app]
    rw [hθ', a, Iso.hom_inv_id_assoc, reassoc_of% b, reassoc_of% c]
  have hcomm : ∀ (m : M) (x : X) (n : N), CommAt θ.hom m x n :=
    commAt_of_generators (s := S.obj) (t := T.obj) hA hQ (fun m => ⟨κ m⟩)
      (fun n => ⟨(h n).symm⟩) hs hX
  exact ⟨{ iso := fun m n => (θ.app m).app n
           naturality_left := fun f n => NatTrans.congr_app (θ.hom.naturality f) n
           naturality_right := fun m _ _ g => (θ.hom.app m).naturality g
           comm := hcomm }, key⟩

end BalancedData

end TensorCat
