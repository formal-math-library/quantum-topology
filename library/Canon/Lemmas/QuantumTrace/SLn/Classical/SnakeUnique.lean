/-
The local system of the snake matrices is unique.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.SnakeSystem

/-!
# The local system of the snake matrices is unique

A change of frames at the midpoints of the sides that is compatible with the transports through the
faces extends to all points of the surface.  So for odd `n` two local systems given by the same
snake matrices are isomorphic if every side is glued.

## Main statements

* `Surface.IdealTriangulation.exists_gauge_of_sides`: changes of frames extend from the sides.
* `Skein.SnakePaths.IsSnakeSystem.exists_gauge`: the uniqueness.
-/

open CategoryTheory Surface
open FockGoncharov (classTransport classTransport_trans classTransport_refl classTransport_cast)
open scoped MatrixGroups

noncomputable section

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {T : IdealTriangulation S F E}
  {G : Type*} [Group G] {ρ ρ' : FundamentalGroupoid S ⥤ SingleObj G} {c : F × Fin 3 → G}

/-- **A change of frames at the sides extends to the surface**: if it agrees on glued sides and
carries the transports between the sides of each face to each other, it comes from an isomorphism of
local systems. -/
theorem exists_gauge_of_sides (hc : ∀ {p q}, T.IsMate p q → c p = c q)
    (h : ∀ f {a b}, a ≠ b → classTransport ρ' (T.segClass f a b) * c (f, a) =
      c (f, b) * classTransport ρ (T.segClass f a b)) :
    ∃ κ : S → G, ∀ {a b : S} (φ : Path.Homotopic.Quotient a b),
      classTransport ρ' φ = κ b * classTransport ρ φ * (κ a)⁻¹ := by
  have htr : ∀ (τ : FundamentalGroupoid S ⥤ SingleObj G) f x y z,
      classTransport τ (T.faceClass f y z) * classTransport τ (T.faceClass f x y) =
        classTransport τ (T.faceClass f x z) := fun τ f x y z => by
    rw [← classTransport_trans, T.faceClass_trans]
  have hinv : ∀ (τ : FundamentalGroupoid S ⥤ SingleObj G) f x y,
      classTransport τ (T.faceClass f x y) = (classTransport τ (T.faceClass f y x))⁻¹ :=
    fun τ f x y => eq_inv_of_mul_eq_one_left (by rw [htr, T.faceClass_self, classTransport_refl])
  let val : F → Fin 3 → idealTriangle → G := fun f a y =>
    classTransport ρ' (T.faceClass f (triangleMid a) y) * c (f, a) *
      (classTransport ρ (T.faceClass f (triangleMid a) y))⁻¹
  have hval : ∀ f a b y, val f a y = val f b y := fun f a b y => by
    by_cases hab : a = b
    · rw [hab]
    have e : classTransport ρ' (T.faceClass f (triangleMid a) (triangleMid b)) * c (f, a) =
      c (f, b) * classTransport ρ (T.faceClass f (triangleMid a) (triangleMid b)) := h f hab
    simp only [val]
    rw [← htr ρ' f _ (triangleMid b) y, ← htr ρ f _ (triangleMid b) y, mul_assoc _ _ (c (f, a)), e]
    group
  have hmate : ∀ {f g k l} {x y : idealTriangle}, T.IsMate (f, k) (g, l) →
      (x : Fin 3 → ℝ) (k + 2) = 0 → (y : Fin 3 → ℝ) (l + 2) = 0 → T.faceMap f x = T.faceMap g y →
      val f k x = val g l y := fun {f g k l x y} hm hx hy hxy => by
    have e : ∀ τ : FundamentalGroupoid S ⥤ SingleObj G,
        classTransport τ (T.faceClass f (triangleMid k) x) =
          classTransport τ (T.faceClass g (triangleMid l) y) := fun τ => by
      rw [hinv, hinv τ g]
      have h1 := congrArg (classTransport τ)
        (T.pathIn_mate hm hx hy (p := T.faceMap f x) rfl hxy rfl (T.sideMid_eq hm.1 hm.2))
      exact congrArg (·⁻¹) (h1.trans (classTransport_cast τ (T.faceClass g y (triangleMid l)) _ _))
    simp only [val, e, hc hm]
  choose face pt hpt using T.exists_faceMap_eq
  have hκ : ∀ f y, val (face (T.faceMap f y)) 0 (pt (T.faceMap f y)) = val f 0 y := fun f y => by
    rcases T.faceMap_eq_faceMap_iff.1 (hpt (T.faceMap f y)) with
      ⟨hf, hy⟩ | ⟨k, l, hne, hs, hk, hl, -⟩
    · rw [hf, hy]
    · rw [hval _ 0 k, hval f 0 l]
      exact hmate ⟨hne, hs⟩ hk hl (hpt _)
  let κ : S → G := fun z => val (face z) 0 (pt z)
  let e : ∀ z : FundamentalGroupoid S, ρ.obj z ≅ ρ.obj z := fun z =>
    ⟨κ z.as, (κ z.as)⁻¹, inv_mul_cancel (κ z.as), mul_inv_cancel (κ z.as)⟩
  refine ⟨κ, functor_ext (T := T) (ρ := ρ') (ρ' := ρ.copyObj _ e) fun f y z => ?_⟩
  show _ = κ (T.faceMap f z) * classTransport ρ (T.faceClass f y z) * (κ (T.faceMap f y))⁻¹
  simp only [κ, hκ, val]
  rw [← htr ρ' f y (triangleMid 0) z, ← htr ρ f y (triangleMid 0) z, hinv ρ f y, hinv ρ' f y]
  group

end Surface.IdealTriangulation

namespace Skein.SnakePaths

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : Surface.IdealTriangulation S F E}
  {A : Type*} [CommRing A] {n : ℕ} {x : lam.smallVertices n → Aˣ}
  {ρ ρ' : FundamentalGroupoid S ⥤ SingleObj SL(n, A)} {N N' : F × Fin 3 → SL(n, A)}

/-- **The local system of the snake matrices is unique** up to isomorphism, if `n` is odd and every
side is glued. -/
theorem IsSnakeSystem.exists_gauge (hn : Odd n) (hmate : ∀ q, ∃ r, lam.IsMate q r)
    (h : IsSnakeSystem x ρ N) (h' : IsSnakeSystem x ρ' N') :
    ∃ κ : S → SL(n, A), ∀ {a b : S} (φ : Path.Homotopic.Quotient a b),
      classTransport ρ' φ = κ b * classTransport ρ φ * (κ a)⁻¹ := by
  have hone : ∀ {a b : SL(n, A)}, (a : SL(n, A) ⧸ signGroup n A) = b → b = a := fun {a b} e => by
    obtain ⟨ε, hε, e⟩ := exists_sign_of_mk_eq e
    exact Subtype.ext (by rw [e, hε hn]; simp)
  have hc : ∀ {p q}, lam.IsMate p q → (N' p)⁻¹ * N p = (N' q)⁻¹ * N q := fun {p q} hq => by
    have e := hone ((h.uTurn hq).symm.trans (h'.uTurn hq))
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, e, inv_mul_cancel_right]
  refine IdealTriangulation.exists_gauge_of_sides (c := fun q => (N' q)⁻¹ * N q) hc
    fun f a b hab => ?_
  obtain ⟨left, rfl⟩ : ∃ left, b = exitSide a left := by
    revert a b
    decide
  obtain ⟨q, hq⟩ := hmate (f, exitSide a left)
  have e := hone ((h.turn hq).symm.trans (h'.turn hq))
  rw [hc hq, ← mul_inv_cancel_right (N (f, a)) (classTransport ρ _)⁻¹, ← mul_inv_cancel_right
    (N (f, a) * (classTransport ρ (lam.segClass f a (exitSide a left)))⁻¹) (N q)⁻¹, ← e]
  group

end Skein.SnakePaths
