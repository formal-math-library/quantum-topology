import Canon.Lemmas.StatementNotions.WebsterWilliamson.FibreAction

/-!
# Powers on the Koszul tower of a torus bundle, up to homotopy

Let a map `q` to a space with an endomorphism `φ` be a torus bundle up to a map with contractible
fibres. A lift of `φ` that is the square map on a torus in the fibre over a fixed point acts on a
Koszul tower that begins with the direct image of the constant sheaf, and multiplies its `j`-th term
by `2 ^ j`.
-/

universe w u

open CategoryTheory Limits TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

/-- Let a left adjoint be isomorphic to the composite of two left adjoints, of which the second is
fully faithful. Then the adjunct of the image of the counit of the first is an isomorphism. -/
theorem isIso_homEquiv_counit {C D E : Type*} [Category* C] [Category* D] [Category* E] {L₁ : C ⥤ D}
    {R₁ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) {L₂ : D ⥤ E} {R₂ : E ⥤ D} (adj₂ : L₂ ⊣ R₂) {L₃ : C ⥤ E}
    {R₃ : E ⥤ C} (adj₃ : L₃ ⊣ R₃) (c : L₁ ⋙ L₂ ≅ L₃) (hu : IsIso adj₂.unit) {M : D} {N : E}
    (e : L₂.obj M ≅ N) :
    IsIso (adj₃.homEquiv (R₁.obj M) N
      (c.inv.app (R₁.obj M) ≫ L₂.map (adj₁.counit.app M) ≫ e.hom)) := by
  refine (isIso_iff_yoneda_map_bijective _).2 fun T => ?_
  let F := (adj₁.homEquiv T M).symm.trans (adj₂.fullyFaithfulLOfIsIsoUnit.homEquiv.trans
    (((c.app T).homCongr e).trans (adj₃.homEquiv T N)))
  convert F.bijective using 1
  funext f
  refine (adj₃.homEquiv_naturality_left _ _).symm.trans (congrArg _ ?_)
  have h := c.inv.naturality f
  dsimp at h
  rw [reassoc_of% h, ← Functor.map_comp_assoc]
  exact congrArg (c.inv.app T ≫ L₂.map · ≫ e.hom) (adj₁.homEquiv_counit _ _ _).symm

section Restriction

variable (k : Type u) [CommRing k] {P Q X P' X' : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  {q : P ⟶ X} {a : P ⟶ Q} {b : Q ⟶ X}

/-- The map of the direct images of constant sheaves that a map over the base induces. -/
def restrictDirect (ha : a ≫ b = q) : (directImagePlus k b).obj (constantPlus k Q) ⟶
    (directImagePlus k q).obj (constantPlus k P) :=
  (directImageAdjunction k q).homEquiv _ _ (restrictLift k ha)

variable {k}

/-- The map of direct images is an isomorphism if the map over the base has contractible fibres. -/
theorem isIso_restrictDirect (ha : a ≫ b = q) (hu : IsIso (directImageAdjunction k a).unit) :
    IsIso (restrictDirect k ha) :=
  isIso_homEquiv_counit (directImageAdjunction k b) (directImageAdjunction k a)
    (directImageAdjunction k q) (inverseImageTriangleIso k ha) hu (pullConstantIso a)

/-- Restrictions after the map of direct images that a map over the base induces. -/
theorem map_restrictDirect_restrictLift (ha : a ≫ b = q) {f : P' ⟶ P} {r : P' ⟶ X}
    (e : f ≫ q = r) (e' : (f ≫ a) ≫ b = r) :
    (inverseImagePlus k r).map (restrictDirect k ha) ≫ restrictLift k e = restrictLift k e' := by
  have h₁ := (inverseImageTriangleIso k e).inv.naturality (restrictDirect k ha)
  have h₂ : (inverseImagePlus k q).map (restrictDirect k ha) ≫
      (directImageAdjunction k q).counit.app (constantPlus k P) = restrictLift k ha :=
    ((directImageAdjunction k q).homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  have h₃ := map_restrictLift (k := k) ha (rfl : f ≫ a = _) e e'
  dsimp at h₁
  rw [restrictLift, reassoc_of% h₁, ← Functor.map_comp_assoc, h₂, h₃]
  exact Iso.inv_hom_id_app_assoc _ _ _

/-- The maps of direct images that squares induce compose. -/
theorem map_restrictDirect_pullDirect (ha : a ≫ b = q) {q' : P' ⟶ X'} {g : X' ⟶ X} {f : P' ⟶ P}
    (h : q' ≫ g = f ≫ q) (h' : q' ≫ g = (f ≫ a) ≫ b) :
    (inverseImagePlus k g).map (restrictDirect k ha) ≫ pullDirect k h = pullDirect k h' := by
  have h₁ := (inverseImageTriangleIso k (rfl : q' ≫ g = _)).hom.naturality (restrictDirect k ha)
  dsimp at h₁
  rw [pullDirect_eq_homEquiv h rfl h.symm, pullDirect_eq_homEquiv h' rfl h'.symm]
  refine ((directImageAdjunction k q').homEquiv_naturality_left _ _).symm.trans (congrArg _ ?_)
  rw [reassoc_of% h₁, map_restrictDirect_restrictLift ha h.symm h'.symm]

end Restriction

attribute [local instance] sheafLinear

variable {k : Type} [Field k] {P Q X : TopCat.{0}}
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]
  {q : P ⟶ X} {a : P ⟶ Q} {b : Q ⟶ X} (ha : a ≫ b = q)
  (hu : IsIso (directImageAdjunction k a).unit) {φ : X ⟶ X} {s : P ⟶ P} (h : q ≫ φ = s ≫ q)
  {x : X} (hx : pointMap x ≫ φ = pointMap x) {N : ℕ} {t : TopCat.of (Fin N → Circle) ⟶ P}
  (ht : toPoint _ ≫ pointMap x = (t ≫ a) ≫ b)
  (hb : IsIso ((baseChange k ht).app (constantPlus k Q)))
  (hs : t ≫ s = powMap 2 (Fin N → Circle) ≫ t)
  (hX : ∀ f : constantPlus k X ⟶ constantPlus k X, ∃ r : k, f = r • 𝟙 _) {n : ℕ}
  {d : ∀ j, koszulObj (constantPlus k X) n (j + 1) ⟶ koszulObj (constantPlus k X) n j}
  (T : TriangleTower d) (hT : ∃ m, ∀ j, m ≤ j → IsZero (T.N j))
  (e : T.N 0 ≅ (directImagePlus k b).obj (constantPlus k Q))

include ha hu h hx ht hb hs hX hT e

/-- **Powers on a Koszul tower**, up to homotopy. -/
theorem hasKoszulTower_pullDirect : HasKoszulTower (pullConstantIso φ).hom d (pullDirect k h) := by
  have hκ := isIso_restrictDirect ha hu
  have ht' : toPoint _ ≫ pointMap x = t ≫ q := by rw [ht, Category.assoc, ha]
  have hb' : IsIso ((baseChange k ht').app (constantPlus k P)) := by
    have h₁ := map_restrictDirect_pullDirect (k := k) ha ht' ht
    have h₂ : IsIso (pullDirect k ht) := by
      rw [pullDirect]
      infer_instance
    have h₃ : IsIso (pullDirect k ht') := by
      rw [← h₁] at h₂
      exact IsIso.of_isIso_comp_left ((inverseImagePlus k (pointMap x)).map (restrictDirect k ha)) _
    rw [pullDirect] at h₃
    exact IsIso.of_isIso_comp_right ((baseChange k ht').app (constantPlus k P))
      ((directImagePlus k (toPoint _)).map (pullConstantIso t).hom)
  let e' := e ≪≫ asIso (restrictDirect k ha)
  obtain ⟨S, hS, hS'⟩ := exists_selfMap_koszulπ h hx ht' hb' hs hX T hT e'
  exact ⟨T, hT, e', S,
    by rw [hS, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id], hS'⟩

end StatementNotions.WebsterWilliamson
