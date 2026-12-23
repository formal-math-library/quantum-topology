/-
The Fock–Goncharov torus inside the torus of the separate faces.
-/
import Canon.Lemmas.QuantumTrace.SLn.SmallVertex
import Canon.Lemmas.Skein.QuantumTorusLattice

/-!
# The torus of the faces of a triangulation

The exponents of the small vertices of the faces, each face taken for itself, carry the sum of
the forms of the quivers of the faces (`SLnTriangle.faceForm`).  Pulling an exponent of the
surface back to the faces embeds the Fock–Goncharov torus of every triangulation in their torus
(`SLnTriangle.toFaceTorus`), compatibly with cutting, and an exponent of the faces comes from
the surface when it agrees at glued small vertices (`SLnTriangle.exists_faceExponent_eq`).  The
monomials of one face form a quiver family, and those of two faces commute.

So a homomorphism into the torus of a triangulated surface is the same as one into the torus of
its faces with values at glued small vertices matched (`SLnTriangle.exists_algHom_toFaceTorus`).
-/

open scoped Manifold ContDiff
open Finset

noncomputable section

namespace SLnTriangle

open Surface Skein

variable {n : ℕ} {R : Type*} [CommRing R] {F : Type*} [Fintype F]

variable (F n) in
/-- The form of the disjoint faces: the sum of the forms of their quivers. -/
def faceForm : (F × SmallVertex n → ℤ) →+ (F × SmallVertex n → ℤ) →+ ℤ :=
  AddMonoidHom.mk'
    (fun a => AddMonoidHom.mk'
      (fun b => ∑ f : F, ∑ v : SmallVertex n, ∑ w : SmallVertex n,
        triangleQuiver v w * a (f, v) * b (f, w))
      (fun b b' => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]))
    (fun a a' => by
      refine AddMonoidHom.ext fun b => ?_
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Pi.add_apply, mul_add, add_mul,
        Finset.sum_add_distrib])

/-- The form of the faces as the sum over each face of the quiver of the triangle. -/
theorem faceForm_apply (a b : F × SmallVertex n → ℤ) :
    faceForm n F a b = ∑ f : F, ∑ v : SmallVertex n, ∑ w : SmallVertex n,
      triangleQuiver v w * a (f, v) * b (f, w) := rfl

section Surface

variable {S : Type*} [TopologicalSpace S] {E : Type*} (lam : IdealTriangulation S F E)

omit [Fintype F] in
variable (n) in
/-- An exponent of the surface, read on the faces. -/
def faceExponent : (lam.smallVertices n → ℤ) →+ (F × SmallVertex n → ℤ) :=
  AddMonoidHom.mk' (fun a p => a (lam.smallVertex p.1 p.2)) fun _ _ => rfl

omit [Fintype F] in
/-- An exponent of the surface has at a small vertex of a face its value at the image vertex. -/
theorem faceExponent_apply (a : lam.smallVertices n → ℤ) (p : F × SmallVertex n) :
    faceExponent n lam a p = a (lam.smallVertex p.1 p.2) := rfl

omit [Fintype F] in
/-- Every small vertex of the surface belongs to a face. -/
theorem smallVertex_surjective :
    Function.Surjective fun p : F × SmallVertex n => lam.smallVertex p.1 p.2 := by
  rintro ⟨s, ⟨f, b⟩, rfl⟩
  exact ⟨(f, b), rfl⟩

omit [Fintype F] in
/-- An exponent of the surface is determined by its values on the faces. -/
theorem faceExponent_injective : Function.Injective (faceExponent n lam) := fun a b h => by
  funext v
  obtain ⟨p, rfl⟩ := smallVertex_surjective lam v
  exact congrFun h p

/-- Pulling back to the faces carries the form of the surface to the form of the faces. -/
theorem faceForm_faceExponent (a b : lam.smallVertices n → ℤ) :
    faceForm n F (faceExponent n lam a) (faceExponent n lam b) = lam.nForm n a b := rfl

variable (n) in
/-- The torus of a triangulated surface in the torus of its faces. -/
def toFaceTorus (w : Rˣ) :
    FockGoncharovTorus R w lam n →ₐ[R] QuantumTorus R w (faceForm n F) :=
  QuantumTorus.map (faceExponent n lam) (faceForm_faceExponent lam)

/-- The embedding sends a monomial to the monomial of the pulled-back exponent. -/
theorem toFaceTorus_e (w : Rˣ) (a : lam.smallVertices n → ℤ) :
    toFaceTorus n lam w (QuantumTorus.e w (lam.nForm n) a) =
      QuantumTorus.e w (faceForm n F) (faceExponent n lam a) :=
  QuantumTorus.map_e _ _ a

/-- The torus of the triangulation embeds into the torus of its faces. -/
theorem toFaceTorus_injective (w : Rˣ) : Function.Injective (toFaceTorus (R := R) n lam w) :=
  QuantumTorus.map_injective _ _ (faceExponent_injective lam)

/-- **Cutting is the inclusion of the tori in the torus of the faces.** -/
theorem toFaceTorus_comp_cutting {S₀ : Type*} [TopologicalSpace S₀] {E₀ : Type*}
    (lam₀ : IdealTriangulation S₀ F E₀) (w : Rˣ) {pr : S₀ → S}
    (h : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x) :
    (toFaceTorus n lam₀ w).comp (FockGoncharovTorus.cutting w h n) = toFaceTorus n lam w := by
  refine QuantumTorus.algHom_ext fun a => ?_
  rw [AlgHom.comp_apply, FockGoncharovTorus.cutting, QuantumTorus.lift_e, toFaceTorus_e,
    toFaceTorus_e]
  congr 1
  funext p
  simp only [faceExponent_apply]
  exact congrArg a (Subtype.ext (h p.1 p.2.point))

/-- An exponent of the faces agrees at glued small vertices: at two small vertices on two sides
on one edge, at opposite parameters, it has the same value. -/
def IsGlueInvariant (x : F × SmallVertex n → ℤ) : Prop :=
  ∀ (f g : F) (k l : Fin 3) (b c : SmallVertex n), (f, k) ≠ (g, l) → lam.side f k = lam.side g l →
    (b.1 (k + 2) : ℕ) = 0 → (c.1 (l + 2) : ℕ) = 0 → (c.1 l : ℕ) = b.1 (k + 1) →
      x (f, b) = x (g, c)

omit [Fintype F] in
/-- **An exponent of the faces that agrees at glued small vertices comes from the surface.** -/
theorem exists_faceExponent_eq {x : F × SmallVertex n → ℤ} (hx : IsGlueInvariant lam x) :
    ∃ a, faceExponent n lam a = x := by
  choose g hg using smallVertex_surjective (n := n) lam
  refine ⟨fun v => x (g v), funext fun p => ?_⟩
  rw [faceExponent_apply]
  have h : lam.faceMap (g (lam.smallVertex p.1 p.2)).1 (g (lam.smallVertex p.1 p.2)).2.point =
      lam.faceMap p.1 p.2.point := congrArg Subtype.val (hg (lam.smallVertex p.1 p.2))
  obtain ⟨f, b⟩ := p
  dsimp only at h ⊢
  generalize g (lam.smallVertex f b) = p at h ⊢
  obtain ⟨f', b'⟩ := p
  dsimp only at h
  rcases lam.faceMap_eq_faceMap_iff.1 h with ⟨hf, hb⟩ | ⟨k, l, hne, hs, h0, h0', h1, -⟩
  · subst hf
    rw [SmallVertex.point_injective hb]
  · simp only at hne hs h0 h0' h1
    have hn : (n : ℝ) ≠ 0 := by
      have := (b.1 0).2
      exact_mod_cast (by omega : n ≠ 0)
    refine hx f' f k l b' b hne hs ?_ ?_ ?_ <;>
      simp only [SmallVertex.point, div_eq_zero_iff, hn, or_false, div_left_inj' hn] at h0 h0' h1
    · exact_mod_cast h0
    · exact_mod_cast h0'
    · exact_mod_cast h1

/-- The monomial of an exponent that agrees at glued small vertices comes from the surface. -/
theorem e_mem_range (w : Rˣ) {x : F × SmallVertex n → ℤ} (hx : IsGlueInvariant lam x) :
    QuantumTorus.e w (faceForm n F) x ∈ (toFaceTorus (R := R) n lam w).range := by
  obtain ⟨a, rfl⟩ := exists_faceExponent_eq lam hx
  exact ⟨_, toFaceTorus_e lam w a⟩

/-- **Descent.**  A homomorphism into the torus of the faces whose values on a spanning set lie
in the span of glue invariant monomials factors uniquely through the torus of the surface. -/
theorem exists_algHom_toFaceTorus (w : Rˣ) {A : Type*} [Ring A] [Algebra R A]
    (Φ : A →ₐ[R] QuantumTorus R w (faceForm n F)) {G : Set A}
    (hG : Submodule.span R G = ⊤)
    (hΦ : ∀ x ∈ G, Φ x ∈ Submodule.span R
      (QuantumTorus.e w (faceForm n F) '' {x | IsGlueInvariant lam x})) :
    ∃! T : A →ₐ[R] FockGoncharovTorus R w lam n, (toFaceTorus n lam w).comp T = Φ := by
  have hrange : ∀ x, Φ x ∈ (toFaceTorus (R := R) n lam w).range := by
    intro x
    have hx : x ∈ Submodule.span R G := hG ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      refine (Submodule.span_le (p := Subalgebra.toSubmodule
        (toFaceTorus (R := R) n lam w).range)).2 ?_ (hΦ x hx)
      rintro _ ⟨k, hk, rfl⟩
      exact e_mem_range lam w hk
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx => rw [map_smul]; exact Subalgebra.smul_mem _ hx r
  let e := AlgEquiv.ofInjective (toFaceTorus (R := R) n lam w) (toFaceTorus_injective lam w)
  refine ⟨e.symm.toAlgHom.comp (Φ.codRestrict _ hrange), ?_, ?_⟩
  · refine AlgHom.ext fun x => ?_
    exact congrArg Subtype.val (e.apply_symm_apply (Φ.codRestrict _ hrange x))
  · intro T hT
    refine AlgHom.ext fun x => toFaceTorus_injective lam w ?_
    rw [show toFaceTorus n lam w (T x) = Φ x from congrArg (fun φ => φ x) hT]
    exact (congrArg Subtype.val (e.apply_symm_apply (Φ.codRestrict _ hrange x))).symm

end Surface

/-! ### The monomials of one face -/

/-- The exponent of the faces supported on one face. -/
def singleFace (f : F) : (SmallVertex n → ℤ) →+ (F × SmallVertex n → ℤ) :=
  open Classical in
  AddMonoidHom.mk' (fun k p => if p.1 = f then k p.2 else 0) fun k k' => by
    funext p
    simp only [Pi.add_apply, ite_add_ite, add_zero]

omit [Fintype F] in
/-- An exponent on one face keeps its values on that face. -/
theorem singleFace_self (f : F) (k : SmallVertex n → ℤ) (b : SmallVertex n) :
    singleFace f k (f, b) = k b := by
  classical
  simp [singleFace]

omit [Fintype F] in
/-- An exponent on one face vanishes on the other faces. -/
theorem singleFace_of_ne {f g : F} (h : g ≠ f) (k : SmallVertex n → ℤ) (b : SmallVertex n) :
    singleFace f k (g, b) = 0 := by
  classical
  simp [singleFace, h]

/-- Exponents on two different faces are orthogonal for the form of the faces. -/
theorem faceForm_singleFace_of_ne {f g : F} (h : f ≠ g) (k k' : SmallVertex n → ℤ) :
    faceForm n F (singleFace f k) (singleFace g k') = 0 := by
  rw [faceForm_apply]
  refine sum_eq_zero fun f' _ => sum_eq_zero fun v _ => sum_eq_zero fun w _ => ?_
  by_cases hf : f' = f
  · subst hf
    rw [singleFace_of_ne h, mul_zero]
  · rw [singleFace_of_ne hf, mul_zero, zero_mul]

/-- On exponents of one face the form is that of the quiver of the triangle. -/
theorem faceForm_singleFace_self (f : F) (k k' : SmallVertex n → ℤ) :
    faceForm n F (singleFace f k) (singleFace f k') =
      ∑ v : SmallVertex n, ∑ w : SmallVertex n, triangleQuiver v w * k v * k' w := by
  rw [faceForm_apply, Fintype.sum_eq_single f fun g hg => by simp [singleFace_of_ne hg]]
  simp only [singleFace_self]

/-- The monomials of two faces commute. -/
theorem commute_singleFace (w : Rˣ) {f g : F} (h : f ≠ g) (k k' : SmallVertex n → ℤ) :
    Commute (QuantumTorus.e (R := R) w (faceForm n F) (singleFace f k))
      (QuantumTorus.e w (faceForm n F) (singleFace g k')) := by
  rw [Commute, SemiconjBy, QuantumTorus.e_mul_e, QuantumTorus.e_mul_e,
    faceForm_singleFace_of_ne h, faceForm_singleFace_of_ne h.symm, add_comm]

variable {D : Type*} [TopologicalSpace D] {F' E' : Type*} [Fintype F']
  (τ : IdealTriangulation D F' E') (g : F')

/-- The torus of a triangle, placed on the face `f`. -/
def ofTriangle (hg : ∀ g', g' = g) (w : Rˣ) (f : F) :
    FockGoncharovTorus R w τ n →ₐ[R] QuantumTorus R w (faceForm n F) :=
  QuantumTorus.map
    ((singleFace f).comp (AddMonoidHom.mk' (fun a b => a (τ.smallVertex g b)) fun _ _ => rfl))
    fun a b => by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply, faceForm_singleFace_self,
        IdealTriangulation.nForm]
      rw [Fintype.sum_eq_single g fun g' hg' => absurd (hg g') hg']

/-- The torus of a single triangle maps monomials to monomials on one face. -/
theorem ofTriangle_e (hg : ∀ g', g' = g) (w : Rˣ) (f : F) (a : τ.smallVertices n → ℤ) :
    ofTriangle τ g hg w f (QuantumTorus.e w (τ.nForm n) a) =
      QuantumTorus.e w (faceForm n F) (singleFace f fun b => a (τ.smallVertex g b)) :=
  QuantumTorus.map_e _ _ a

/-- The values on two faces commute. -/
theorem commute_ofTriangle (hg : ∀ g', g' = g) (w : Rˣ) {f f' : F} (h : f ≠ f')
    (x y : FockGoncharovTorus R w τ n) :
    Commute (ofTriangle τ g hg w f x) (ofTriangle τ g hg w f' y) := by
  have hy : ∀ a : τ.smallVertices n → ℤ,
      Commute (ofTriangle τ g hg w f (QuantumTorus.e w (τ.nForm n) a))
      (ofTriangle τ g hg w f' y) := fun a => by
    have hy' : y ∈ Submodule.span R (Set.range (QuantumTorus.e w (τ.nForm n))) :=
      by rw [QuantumTorus.span_e]; exact Submodule.mem_top
    induction hy' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      rw [ofTriangle_e, ofTriangle_e]
      exact commute_singleFace w h _ _
    | zero => rw [map_zero]; exact Commute.zero_right _
    | add u v _ _ hu hv => rw [map_add]; exact hu.add_right hv
    | smul r u _ hu => rw [map_smul]; exact hu.smul_right r
  have hx : x ∈ Submodule.span R (Set.range (QuantumTorus.e w (τ.nForm n))) :=
    by rw [QuantumTorus.span_e]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact hy a
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add u v _ _ hu hv => rw [map_add]; exact hu.add_left hv
  | smul r u _ hu => rw [map_smul]; exact hu.smul_left r

end SLnTriangle
