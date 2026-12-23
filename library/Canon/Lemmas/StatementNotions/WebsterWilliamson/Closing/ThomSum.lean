import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.UnitsPart
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.VertexThom
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebFrobenius

/-!
# The pieces of the Koszul complex of some characters

Let some characters of a quotient stack be given. The cube of their sum of line bundles has as
classes of its vertices the cohomology of the quotient stack, by the Thom isomorphisms. Here the
isomorphisms for all degrees are one map from the cohomology. The edges of the cube are the products
with the Chern classes.

## Main definitions

* `WebsterWilliamson.QuotientStack.lineSum.thomSum`: the map to the classes of a vertex.

## Main results

* `WebsterWilliamson.QuotientStack.lineSum.precomp_thomSum_insert`: the edges of the cube.
* `WebsterWilliamson.QuotientStack.lineSum.thomSum_mulSum`,
  `WebsterWilliamson.QuotientStack.lineSum.thomSum_pullSum`: products and inverse images.
* `WebsterWilliamson.QuotientStack.lineSum.extRestrict_vertex`: the Frobenius automorphism.
-/

universe w w' v v' u u'

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open StatementNotions.WebsterWilliamson.Edge
open scoped DirectSum TensorProduct

noncomputable section

/-- The action of an exact functor on extensions, for an isomorphic first object. -/
theorem StatementNotions.EtaleCohomology.extMap_eq_comp {A : Type u} [Category.{v} A] [Abelian A]
    [HasExt.{w} A] {B : Type u'} [Category.{v'} B] [Abelian B] [HasExt.{w'} B] {R : Type*}
    [CommRing R] [Linear R A] [Linear R B] (V : A ⥤ B) [V.Additive] [V.Linear R]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V] {X Y : A} {X' Y' : B} (e : V.obj X ≅ X')
    (f : V.obj Y ≅ Y') {n : ℕ} (x : Ext X Y n) :
    extMap R V e f n x = (Ext.mk₀ e.inv).comp (extMap R V (.refl _) f n x) (zero_add n) := by
  rw [extMap_apply, extMap_apply, Iso.refl_inv, Ext.mk₀_id_comp, Ext.comp_assoc_of_third_deg_zero]

/-- An isomorphism of extension groups that is natural for endomorphisms respects the scalars by
which they act. -/
theorem StatementNotions.WebsterWilliamson.extRestrict_eq_smul_of_bijective {A : Type u}
    [Category.{v} A] [Abelian A] [HasExt.{w} A] {B : Type u'} [Category.{v'} B] [Abelian B]
    [HasExt.{w'} B] {R : Type} [CommRing R] [Linear R A] [Linear R B] {K : Type} [Field K]
    [Algebra R K] {X L : A} {Y M : B} {f : X ⟶ X} {g : Y ⟶ Y} {n m : ℕ}
    {e : Ext X L n →ₗ[R] Ext Y M m} (he : Function.Bijective e)
    (h : ∀ x, (Ext.mk₀ g).comp (e x) (zero_add m) = e ((Ext.mk₀ f).comp x (zero_add n))) {r : K}
    (hr : ∀ x : K ⊗[R] Ext X L n, extRestrict R K f L n x = r • x) (y : K ⊗[R] Ext Y M m) :
    extRestrict R K g M m y = r • y := by
  obtain ⟨x, rfl⟩ := (bijective_baseChange (K := K) he).2 y
  rw [← map_smul, ← hr]
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x => exact congrArg (a ⊗ₜ ·) (h x)

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {S T : QuotientStack k}

namespace lineSum

variable {ι : Type} [Finite ι] {χ : ι → Character S} (hπ : (projection χ).IsSmooth) (I : Finset ι)
  (b : ℤ) (n : ℕ)

/-- The class of one degree of a vertex that the Thom isomorphism gives for a class of any
degree. -/
def thomSum : (⨁ m, Piece F ℓ S 0 0 m) →ₗ[ℤ_[ℓ]] Ext (((zeroParts F ℤ_[ℓ] (coordinate χ)).obj I).obj
    ((inverseImage hπ ℤ_[ℓ]).obj (regularSheaf S F ℓ))) (constantSheaf F ℓ ∅ b) n :=
  DirectSum.toModule ℤ_[ℓ] ℕ _ fun m ↦ if h : (0 + m : ℤ) + I.card = b ∧ 2 * m + 0 + 2 * I.card = n
    then vertexThom c @hπ I (regularSheaf S F ℓ) h.1 h.2 else 0

variable {I b n}

theorem thomSum_lof {m : ℕ} (hb : (0 + m : ℤ) + I.card = b) (hn : 2 * m + 0 + 2 * I.card = n)
    (x : Piece F ℓ S 0 0 m) : thomSum c @hπ I b n (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S 0 0) m x) =
      vertexThom c @hπ I (regularSheaf S F ℓ) hb hn x :=
  (DirectSum.toModule_lof ..).trans (LinearMap.congr_fun (dif_pos ⟨hb, hn⟩) x)

theorem thomSum_lof_of_ne {m : ℕ} (h : ¬ ((0 + m : ℤ) + I.card = b ∧ 2 * m + 0 + 2 * I.card = n))
    (x : Piece F ℓ S 0 0 m) :
    thomSum c @hπ I b n (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S 0 0) m x) = 0 :=
  (DirectSum.toModule_lof ..).trans (LinearMap.congr_fun (dif_neg h) x)

/-- The edges of the cube are the products with Chern classes. -/
theorem precomp_thomSum_insert [DecidableEq ι] {s : ι} (hs : s ∉ I) (u : I ⟶ insert s I) :
    (Ext.mk₀ (((zeroParts F ℤ_[ℓ] (coordinate χ)).map u).app ((inverseImage hπ ℤ_[ℓ]).obj
      (regularSheaf S F ℓ)))).precompOfLinear ℤ_[ℓ] _ (zero_add n) ∘ₗ
        thomSum c @hπ (insert s I) b n = thomSum c @hπ I b n ∘ₗ c.mulSum (χ s) := by
  have hI := Finset.card_insert_of_notMem hs
  let p := (Ext.mk₀ (((zeroParts F ℤ_[ℓ] (coordinate χ)).map u).app ((inverseImage hπ ℤ_[ℓ]).obj
    (regularSheaf S F ℓ)))).precompOfLinear ℤ_[ℓ] (constantSheaf F ℓ ∅ b) (zero_add n)
  refine DirectSum.linearMap_ext _ fun m ↦ LinearMap.ext fun x ↦ ?_
  refine Eq.trans ?_ (congrArg (thomSum c @hπ I b n) (c.mulSum_lof (χ s) m x).symm)
  by_cases h : (0 + m : ℤ) + (insert s I).card = b ∧ 2 * m + 0 + 2 * (insert s I).card = n
  · have h₁ : (0 + (m + 1 : ℕ) : ℤ) + I.card = b := by rw [← h.1, hI]; push_cast; ring
    have h₂ : 2 * (m + 1) + 0 + 2 * I.card = n := by rw [← h.2, hI]; ring
    refine (congrArg p (thomSum_lof c @hπ h.1 h.2 x)).trans
      (.trans ?_ (thomSum_lof c @hπ h₁ h₂ _).symm)
    exact mk₀_comp_vertexThom_insert c @hπ I _ hs u h.1 h.2 (by push_cast; ring) (by ring) h₁ h₂ x
  · refine (congrArg p (thomSum_lof_of_ne c @hπ h x)).trans ((map_zero p).trans
      (thomSum_lof_of_ne c @hπ (fun h' ↦ h ⟨?_, ?_⟩) _).symm)
    · rw [← h'.1, hI]; push_cast; ring
    · rw [← h'.2, hI]; ring

/-- The Thom isomorphisms are linear. -/
theorem thomSum_mulSum (θ : Character S) {b' : ℤ} {n' : ℕ} (hb : b + 1 = b') (hn : n + 2 = n') :
    thomSum c @hπ I b' n' ∘ₗ c.mulSum θ =
      (c.chern (θ.pullback (projection χ)) hb).postcompOfLinear ℤ_[ℓ] _ hn ∘ₗ
        thomSum c @hπ I b n := by
  let p := (c.chern (θ.pullback (projection χ)) hb).postcompOfLinear ℤ_[ℓ]
    (((zeroParts F ℤ_[ℓ] (coordinate χ)).obj I).obj ((inverseImage hπ ℤ_[ℓ]).obj
      (regularSheaf S F ℓ))) hn
  refine DirectSum.linearMap_ext _ fun m ↦ LinearMap.ext fun x ↦ ?_
  refine Eq.trans (congrArg (thomSum c @hπ I b' n') (c.mulSum_lof θ m x)) ?_
  by_cases h : (0 + m : ℤ) + I.card = b ∧ 2 * m + 0 + 2 * I.card = n
  · have h₁ : (0 + (m + 1 : ℕ) : ℤ) + I.card = b' := by rw [← hb, ← h.1]; push_cast; ring
    have h₂ : 2 * (m + 1) + 0 + 2 * I.card = n' := by rw [← hn, ← h.2]; ring
    refine (thomSum_lof c @hπ h₁ h₂ _).trans
      (.trans ?_ (congrArg p (thomSum_lof c @hπ h.1 h.2 x)).symm)
    exact vertexThom_comp_chern c @hπ I _ θ h.1 h.2 (by push_cast; ring) (by ring) h₁ h₂ hb hn x
  · refine (thomSum_lof_of_ne c @hπ (fun h' ↦ h ⟨?_, ?_⟩) _).trans
      ((map_zero p).symm.trans (congrArg p (thomSum_lof_of_ne c @hπ h x)).symm)
    · have := h'.1; push_cast at this; linarith
    · have := h'.2; omega

/-- In the lowest degree there are no products. -/
theorem thomSum_mulSum_of_le (θ : Character S) (hb : b ≤ I.card) :
    thomSum c @hπ I b n ∘ₗ c.mulSum θ = 0 := by
  refine DirectSum.linearMap_ext _ fun m ↦ LinearMap.ext fun x ↦ ?_
  refine Eq.trans (congrArg (thomSum c @hπ I b n) (c.mulSum_lof θ m x)) ?_
  exact thomSum_lof_of_ne c @hπ (fun h ↦ by have := h.1; push_cast at this; linarith) _

section Map

variable {χ' : ι → Character T} (hπ' : (projection χ').IsSmooth) {φ : Map S T}
  (hφ : φ.IsSmooth) {h : ∀ i, (χ' i).pullback φ = χ i} (hΦ : (map φ h).IsSmooth)

/-- The Thom isomorphisms are natural for smooth maps. -/
theorem thomSum_pullSum : thomSum c @hπ I b n ∘ₗ pullSum F ℓ hφ 0 0 =
    (Ext.mk₀ (vertexHom @hπ I @hπ' @hφ @hΦ (regularIso F hφ ℓ).inv)).precompOfLinear ℤ_[ℓ] _
      (zero_add n) ∘ₗ extMap ℤ_[ℓ] (inverseImage hΦ ℤ_[ℓ]) (.refl _) (constantIso F hΦ ℓ b) n ∘ₗ
        thomSum c @hπ' I b n := by
  let p := (Ext.mk₀ (vertexHom @hπ I @hπ' @hφ @hΦ (regularIso F hφ ℓ).inv)).precompOfLinear ℤ_[ℓ]
    (constantSheaf F ℓ ∅ b) (zero_add n) ∘ₗ
      extMap ℤ_[ℓ] (inverseImage hΦ ℤ_[ℓ]) (.refl _) (constantIso F hΦ ℓ b) n
  refine DirectSum.linearMap_ext _ fun m ↦ LinearMap.ext fun x ↦ ?_
  refine Eq.trans (congrArg (thomSum c @hπ I b n) (pullSum_lof F ℓ hφ m x)) ?_
  by_cases h : (0 + m : ℤ) + I.card = b ∧ 2 * m + 0 + 2 * I.card = n
  · refine (thomSum_lof c @hπ h.1 h.2 _).trans
      (.trans ?_ (congrArg p (thomSum_lof c @hπ' h.1 h.2 x)).symm)
    refine .trans (congrArg (vertexThom c @hπ I (regularSheaf S F ℓ) h.1 h.2) ?_)
      (vertexHom_comp_vertexThom c @hπ I @hπ' @hφ @hΦ (regularIso F hφ ℓ).inv h.1 h.2 x).symm
    exact extMap_eq_comp _ _ _ x
  · exact (thomSum_lof_of_ne c @hπ h _).trans
      ((map_zero p).symm.trans (congrArg p (thomSum_lof_of_ne c @hπ' h x)).symm)

end Map

section Eigenvalue

variable (K : Type) [Field K] [Algebra ℤ_[ℓ] K]

include c in
/-- The Frobenius automorphism acts on the classes of the vertices by scalars. -/
theorem extRestrict_vertex (hS : S.IsOverOpenWeb) (I : Finset ι) (b : ℤ) (n : ℕ) (x : K ⊗[ℤ_[ℓ]]
    Ext (((zeroParts F ℤ_[ℓ] (coordinate χ)).obj I).obj
      ((inverseImage hπ ℤ_[ℓ]).obj (regularSheaf S F ℓ))) (constantSheaf F ℓ ∅ b) n) :
    extRestrict ℤ_[ℓ] K (((zeroParts F ℤ_[ℓ] (coordinate χ)).obj I).map
      ((inverseImage hπ ℤ_[ℓ]).map (regularEnd F ℓ S))) (constantSheaf F ℓ ∅ b) n x =
        degreeScalar K (Nat.card k) (n - 2 * b) • x := by
  by_cases hn : n < 2 * I.card
  · have : Subsingleton (Ext (((zeroParts F ℤ_[ℓ] (coordinate χ)).obj I).obj
        ((inverseImage hπ ℤ_[ℓ]).obj (regularSheaf S F ℓ))) (constantSheaf F ℓ ∅ b) n) :=
      subsingleton_of_forall_eq 0 (vertex_eq_zero_of_lt c @hπ hn)
    exact Subsingleton.elim _ _
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hn)
    obtain ⟨b, rfl⟩ : ∃ b' : ℤ, b = b' + I.card := ⟨b - I.card, by ring⟩
    refine (extRestrict_eq_smul_of_bijective (bijective_vertexThom c @hπ I (regularSheaf S F ℓ) rfl
      rfl) (mk₀_comp_vertexThom c @hπ I (regularEnd F ℓ S) rfl rfl)
        (c.extRestrict_regularEnd hS K b m) x).trans ?_
    congr 2
    push_cast
    ring

end Eigenvalue

end lineSum

end WebsterWilliamson.QuotientStack
