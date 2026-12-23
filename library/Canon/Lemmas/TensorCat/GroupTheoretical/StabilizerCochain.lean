/-
The 2-cochain of an object stable under a subgroup in a right module category over Vec_G^ω.
-/
import Canon.Lemmas.TensorCat.VecG.Grading
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Cochains of stable objects in right module categories over `Vec_G^ω`

Let `Vec_G^ω` act on the right on a `k`-linear category `D`, let `m` be an object of `D` and
`S` a subgroup of `G`. A function `ξ : S → S → kˣ` is a cochain of `m` on `S` when there are
isomorphisms `u a : m ⊙ᵣ δ_a ≅ m` for `a : S` whose composite along `δ_a ⊗ δ_b` is `ξ a b`
times the one along `δ_{ab}`. This is the invariant which tells the module categories
`M(L, ψ)` apart.

* `TensorCat.RightAction.IsStableCochain m S ξ`: `ξ` is a cochain of `m` on `S`.
* `TensorCat.RightAction.IsStableCochain.cohomologous`: when the endomorphisms of `m` are the
  scalars, two cochains of `m` on `S` are cohomologous.
* `TensorCat.RightAction.IsStableCochain.map`: a linear functor of right module categories
  carries a cochain of `m` to a cochain of its image.
-/

universe u v w w'

open CategoryTheory MonoidalCategory MonoidalRightAction

namespace TensorCat

namespace VecG

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The product `δ_a ⊗ δ_b ≅ δ_{ab}` inside a subgroup, with the degree written in the
subgroup. -/
def subgroupTensorIso {S : Subgroup G} (a b : S) :
    single k ω (a : G) ⊗ single k ω (b : G) ≅ single k ω ((a * b : S) : G) :=
  singleTensorIso (a : G) (b : G)

end VecG

namespace RightAction

open VecG

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}
  {D : Type w} [Category.{w'} D] [Preadditive D] [Linear k D] [MonoidalRightAction (VecG k ω) D]

/-- Left whiskering by a morphism of `D` is `k`-linear. -/
def IsLinearInLeft (k : Type u) [Field k] {G : Type v} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) (D : Type w) [Category.{w'} D] [Preadditive D]
    [Linear k D] [MonoidalRightAction (VecG k ω) D] : Prop :=
  ∀ {x y : D} (r : k) (f : x ⟶ y) (c : VecG k ω), (r • f) ⊵ᵣ c = r • (f ⊵ᵣ c)

/-- The composite of two stabilising morphisms along `δ_a ⊗ δ_b`. -/
def stableComp {m : D} {S : Subgroup G} (u : ∀ a : S, m ⊙ᵣ single k ω (a : G) ⟶ m) (a b : S) :
    m ⊙ᵣ (single k ω (a : G) ⊗ single k ω (b : G)) ⟶ m :=
  (αᵣ m (single k ω (a : G)) (single k ω (b : G))).hom ≫
    u a ⊵ᵣ single k ω (b : G) ≫ u b

/-- One object acts on isomorphic objects to give isomorphic objects. -/
@[simps]
def actionLeftMapIso {m m' : D} (i : m ≅ m') (c : VecG k ω) : m ⊙ᵣ c ≅ m' ⊙ᵣ c where
  hom := i.hom ⊵ᵣ c
  inv := i.inv ⊵ᵣ c
  hom_inv_id := by rw [← comp_actionHomLeft, Iso.hom_inv_id, id_actionHomLeft]
  inv_hom_id := by rw [← comp_actionHomLeft, Iso.inv_hom_id, id_actionHomLeft]

/-- `ξ` is a cochain of `m` on the subgroup `S`: there are isomorphisms `m ⊙ᵣ δ_a ≅ m` for
`a : S` with composite along `δ_a ⊗ δ_b` equal to `ξ a b` times the one along `δ_{ab}`. -/
def IsStableCochain (m : D) (S : Subgroup G) (ξ : S → S → kˣ) : Prop :=
  ∃ u : ∀ a : S, m ⊙ᵣ single k ω (a : G) ≅ m, ∀ a b : S,
    stableComp (fun c => (u c).hom) a b =
      (ξ a b : k) • (m ⊴ᵣ (subgroupTensorIso a b).hom ≫ (u (a * b)).hom)

/-- The composite along `δ_a ⊗ δ_b` of rescaled morphisms is the rescaled composite. -/
theorem stableComp_smul (hD : IsLinearInLeft k ω D) {m : D} {S : Subgroup G}
    (u : ∀ a : S, m ⊙ᵣ single k ω (a : G) ⟶ m) (c : S → k) (a b : S) :
    stableComp (fun e => c e • u e) a b = (c a * c b) • stableComp u a b := by
  simp only [stableComp]
  rw [hD (c a) (u a), Linear.smul_comp]
  simp only [Linear.comp_smul, smul_smul]

/-- Two cochains of an object whose endomorphisms are the scalars differ by a coboundary. -/
theorem IsStableCochain.cohomologous (hD : IsLinearInLeft k ω D) {m : D} (hm : 𝟙 m ≠ 0)
    (hend : ∀ f : m ⟶ m, ∃ r : k, f = r • 𝟙 m) {S : Subgroup G} {ξ ξ' : S → S → kˣ}
    (h : IsStableCochain (ω := ω) m S ξ) (h' : IsStableCochain (ω := ω) m S ξ') :
    ∃ c : S → kˣ, ∀ a b : S, ξ' a b * c (a * b) = c a * c b * ξ a b := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨u', hu'⟩ := h'
  have hc : ∀ a : S, ∃ r : kˣ, (u' a).hom = (r : k) • (u a).hom := by
    intro a
    obtain ⟨r, hr⟩ := hend ((u a).inv ≫ (u' a).hom)
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hr
      apply hm
      have := congrArg (fun f => (u' a).inv ≫ (u a).hom ≫ f) hr
      simpa using this
    refine ⟨Units.mk0 r hr0, ?_⟩
    have := congrArg (fun f => (u a).hom ≫ f) hr
    simpa using this
  choose c hc using hc
  refine ⟨c, fun a b => Units.ext ?_⟩
  have h1 := hu' a b
  rw [show (fun e => (u' e).hom) = fun e => (c e : k) • (u e).hom from funext hc,
    stableComp_smul hD (fun e => (u e).hom), hu, hc (a * b), Linear.comp_smul, smul_smul,
    smul_smul] at h1
  have h2 := congrArg (fun f => (u (a * b)).inv ≫ m ⊴ᵣ (subgroupTensorIso a b).inv ≫ f) h1
  simp only [Linear.comp_smul] at h2
  rw [← Category.assoc (m ⊴ᵣ _), ← actionHomRight_comp, Iso.inv_hom_id, actionHomRight_id,
    Category.id_comp, Iso.inv_hom_id] at h2
  have h3 : ((c a : k) * c b * ξ a b - ξ' a b * c (a * b)) • 𝟙 m = 0 := by
    rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · simp only [Units.val_mul]
    exact (sub_eq_zero.mp h4).symm
  · exact absurd h4 hm

/-- Isomorphic objects have the same cochains. -/
theorem IsStableCochain.ofIso {m m' : D} {S : Subgroup G} {ξ : S → S → kˣ}
    (h : IsStableCochain (ω := ω) m S ξ) (i : m ≅ m') :
    IsStableCochain (ω := ω) m' S ξ := by
  obtain ⟨u, hu⟩ := h
  refine ⟨fun a => actionLeftMapIso i.symm (single k ω (a : G)) ≪≫ u a ≪≫ i,
    fun a b => ?_⟩
  have hn := actionAssocIso_hom_naturality i.inv (𝟙 (single k ω (a : G)))
    (𝟙 (single k ω (b : G)))
  simp only [id_tensorHom_id, actionHom_id] at hn
  change (αᵣ m' _ _).hom ≫ (i.inv ⊵ᵣ _ ≫ (u a).hom ≫ i.hom) ⊵ᵣ _ ≫
      (i.inv ⊵ᵣ _ ≫ (u b).hom ≫ i.hom) =
    (ξ a b : k) • (m' ⊴ᵣ _ ≫ i.inv ⊵ᵣ _ ≫ (u (a * b)).hom ≫ i.hom)
  simp only [comp_actionHomLeft, Category.assoc]
  rw [← comp_actionHomLeft_assoc i.hom i.inv, Iso.hom_inv_id, id_actionHomLeft, Category.id_comp,
    ← reassoc_of% hn]
  have := congrArg (fun f => i.inv ⊵ᵣ _ ≫ f ≫ i.hom) (hu a b)
  simp only [stableComp, Category.assoc, Linear.comp_smul, Linear.smul_comp] at this
  rw [this, action_exchange_assoc]

/-- A cochain on a subgroup is one on an equal subgroup. -/
theorem IsStableCochain.comapEq {m : D} {S T : Subgroup G} {ξ : S → S → kˣ}
    (h : IsStableCochain (ω := ω) m S ξ) (hST : T = S) (ξ' : T → T → kˣ)
    (hξ : ∀ x y : T, ξ' x y = ξ ⟨x, hST ▸ x.2⟩ ⟨y, hST ▸ y.2⟩) :
    IsStableCochain (ω := ω) m T ξ' := by
  subst hST
  rwa [show ξ' = ξ from funext fun x => funext fun y => hξ x y]

variable {D' : Type*} [Category D'] [Preadditive D'] [Linear k D']
  [MonoidalRightAction (VecG k ω) D']

open Functor.LaxRightLinear in
/-- A linear functor of right module categories carries a cochain of an object to a cochain
of its image. -/
theorem IsStableCochain.map (F : D ⥤ D') [F.Additive] [F.Linear k]
    [F.RightLinear (VecG k ω)] {m : D} {S : Subgroup G} {ξ : S → S → kˣ}
    (h : IsStableCochain (ω := ω) m S ξ) : IsStableCochain (ω := ω) (F.obj m) S ξ := by
  obtain ⟨u, hu⟩ := h
  refine ⟨fun a => Functor.RightLinear.μᵣIso F m (single k ω (a : G)) ≪≫ F.mapIso (u a),
    fun a b => ?_⟩
  have key : stableComp (fun e : S => μᵣ F m (single k ω (e : G)) ≫ F.map (u e).hom) a b =
      μᵣ F m (single k ω (a : G) ⊗ single k ω (b : G)) ≫
        F.map (stableComp (fun e => (u e).hom) a b) := by
    simp only [stableComp, comp_actionHomLeft, Category.assoc, Functor.map_comp]
    rw [μᵣ_associativity_assoc, μᵣ_naturality_left_assoc]
  change stableComp (fun e : S => μᵣ F m (single k ω (e : G)) ≫ F.map (u e).hom) a b =
    (ξ a b : k) • (F.obj m ⊴ᵣ (subgroupTensorIso a b).hom ≫ μᵣ F m _ ≫ F.map (u (a * b)).hom)
  rw [key, hu, Functor.map_smul, Linear.comp_smul, Functor.map_comp, μᵣ_naturality_right_assoc]

end RightAction

end TensorCat
