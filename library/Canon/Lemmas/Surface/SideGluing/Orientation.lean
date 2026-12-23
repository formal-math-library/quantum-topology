/-
The directions of the sides of triangles glued to an oriented surface.
-/
import Canon.Lemmas.MarkedSurface.FaceOrientation
import Canon.Lemmas.Surface.SideGluing.Change

/-!
# Triangles glued to an oriented surface

## Main definitions

* `Surface.SideGluing.face`: a triangle without its corners, in the surface.

## Main results

* `Surface.SideGluing.exists_map_ne`: between positively oriented triangles no side is glued to
  another one in the same direction.
* `Surface.SideGluing.exists_positive`: reflections of the triangles make all of them positively
  oriented.
-/

open Set Topology unitInterval MarkedSurface
open scoped Manifold

namespace Surface.SideGluing

open Published2.IdealTriangulation (flap)

variable {F : Type*} {G : SideGluing F}

/-- Off the corners, only glued points are equal in the glued space. -/
theorem point_toSimplex_eq {f g : F} {x : idealTriangle} {y : stdSimplex ℝ (Fin 3)}
    (h : G.point f (toSimplex x) = G.point g y) :
    (f = g ∧ toSimplex x = y) ∨ ∃ p t, p.1 = f ∧ flap p.2 t 0 = toSimplex x ∧
      (G.partner p).1 = g ∧ flap (G.partner p).2 (G.map p t) 0 = y := by
  rcases point_eq_point h with h | ⟨p, t, h1, h2⟩ | h
  · exact Or.inl h
  · obtain ⟨h3, h4⟩ := Sigma.mk.inj_iff.1 h1
    obtain ⟨h5, h6⟩ := Sigma.mk.inj_iff.1 h2
    exact Or.inr ⟨p, t, h3.symm, (eq_of_heq h4).symm, h5.symm, (eq_of_heq h6).symm⟩
  · exact absurd h.1 (not_exists_toSimplex_eq_one x)

/-- A point of a side has a coordinate `0`. -/
theorem coord_eq_zero {k : Fin 3} {t : I} {x : idealTriangle} (h : flap k t 0 = toSimplex x) :
    (x : Fin 3 → ℝ) (k + 2) = 0 :=
  (congrArg (fun x : stdSimplex ℝ (Fin 3) => x (k + 2)) h).symm.trans (flap_add_two k t 0)

/-- The mirror image of a point, from two of its coordinates. -/
theorem mirror_toSimplex {e : stdSimplex ℝ (Fin 3) → stdSimplex ℝ (Fin 3)}
    (he : ∀ x i, e x i = x (Equiv.swap 0 1 i)) {x y : idealTriangle}
    (h0 : (y : Fin 3 → ℝ) 0 = (x : Fin 3 → ℝ) 1) (h1 : (y : Fin 3 → ℝ) 1 = (x : Fin 3 → ℝ) 0) :
    e (toSimplex y) = toSimplex x := by
  refine DFunLike.ext _ _ fun i => (he _ i).trans ?_
  have h2 : (y : Fin 3 → ℝ) 2 = (x : Fin 3 → ℝ) 2 := by
    linarith [idealTriangle_sum_three x.2, idealTriangle_sum_three y.2]
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  exacts [h1, h0, h2]

variable {M : Type*} [TopologicalSpace M] (Θ : G.Space ≃ₜ M)

/-- The triangle `f` without its corners, in a surface with which the glued space is identified. -/
def face (f : F) (x : idealTriangle) : M :=
  Θ (G.point f (toSimplex x))

theorem continuous_face (f : F) : Continuous (face Θ f) :=
  Θ.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp continuous_toSimplex))

/-- The open triangle is embedded. -/
theorem injOn_face_open (f : F) :
    InjOn (fun v => face Θ f (complexTriangle v)) openComplexTriangle := by
  intro v hv w hw h
  rcases point_toSimplex_eq (Θ.injective h) with ⟨-, h⟩ | ⟨p, t, -, h, -⟩
  · have := congrArg (Subtype.val : idealTriangle → Fin 3 → ℝ)
      (isOpenEmbedding_toSimplex.injective h)
    rw [coe_complexTriangle hv.1 hv.2.1.le hv.2.2,
      coe_complexTriangle hw.1 hw.2.1.le hw.2.2] at this
    exact Complex.ext (congrFun this 1) (congrFun this 2)
  · have h0 := coord_eq_zero h
    rw [coe_complexTriangle hv.1 hv.2.1.le hv.2.2] at h0
    obtain ⟨h1, h2, h3⟩ := hv
    generalize p.2 + 2 = i at h0
    fin_cases i <;> simp at h0 <;> linarith

/-- The triangle is embedded near each side. -/
theorem injOn_face_nearSide (f : F) (k : Fin 3) : InjOn (face Θ f) {x | NearSide x k} := by
  intro x hx y hy h
  rcases point_toSimplex_eq (Θ.injective h) with ⟨-, h⟩ | ⟨p, t, h1, h2, h3, h4⟩
  · exact isOpenEmbedding_toSimplex.injective h
  · have e1 : NearSide x p.2 := nearSide_of_side x.2 (coord_eq_zero h2)
    have e2 : NearSide y (G.partner p).2 := nearSide_of_side y.2 (coord_eq_zero h4)
    have hp : G.partner p = p := Prod.ext (h3.trans h1.symm) ((e2.unique hy).trans (hx.unique e1))
    rw [hp, G.map_of_partner_eq p hp, h2] at h4
    exact isOpenEmbedding_toSimplex.injective h4

variable [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  {o : Manifold.Orientation (𝓡∂ 2) M}

/-- **The sides are glued in opposite directions** when all triangles are positively oriented: no
side is glued to another one in the same direction. -/
theorem exists_map_ne (hΘ : ∀ f, IsPositiveFaceMap o (face Θ f)) {p : F × Fin 3}
    (hne : G.partner p ≠ p) : ∃ t, G.map p t ≠ t := by
  by_contra! hp
  obtain ⟨e, he, hek⟩ := exists_mirror
  set q := G.partner p
  -- the triangle on the other side, reflected
  have hE : ∀ p t, ((Equiv.refl F).prodCongr (Equiv.swap (1 : Fin 3) 2) p).1 = p.1 ∧
      e (flap p.2 t 0) = flap ((Equiv.refl F).prodCongr (Equiv.swap (1 : Fin 3) 2) p).2
        (symmHomeomorph t) 0 := fun p t => ⟨rfl, hek p.2 t⟩
  let Ψ := (changeHomeomorph (G := G) (E := fun _ => e) (v := fun _ => symmHomeomorph) hE).trans Θ
  have hψ : ∀ y, face Ψ q.1 y = Θ (G.point q.1 (e (toSimplex y))) := fun y => rfl
  refine not_isPositiveFaceMap_of_swap (hΘ q.1) (continuous_face Θ q.1) (injOn_face_open Θ q.1)
    (continuous_face Ψ q.1) (injOn_face_open Ψ q.1) (fun x y h0 h1 => ?_)
    (isPositiveFaceMap_of_glued (hΘ p.1) (continuous_face Θ p.1) (injOn_face_open Θ p.1)
    (continuous_face Ψ q.1) (injOn_face_open Ψ q.1) (k := p.2) (l := Equiv.swap 1 2 q.2)
    (injOn_face_nearSide Θ p.1 _) (injOn_face_nearSide Ψ q.1 _) (fun x y hx hy h => ?_)
    fun x y h1 h2 h3 => ?_)
  · rw [hψ, face, mirror_toSimplex he h0 h1]
  · have hsw : ∀ l : Fin 3, Equiv.swap 0 1 l = Equiv.swap 1 2 l + 1 ∧
        Equiv.swap 0 1 (l + 1) = Equiv.swap 1 2 l ∧
        Equiv.swap 0 1 (l + 2) = Equiv.swap 1 2 l + 2 := by decide
    obtain ⟨s0, s1, s2⟩ := hsw q.2
    rcases point_toSimplex_eq (Θ.injective h) with ⟨h1, h2⟩ | ⟨p', t, h1, h2, h3, h4⟩
    · have h3 : ∀ i, (x : Fin 3 → ℝ) i = (y : Fin 3 → ℝ) (Equiv.swap 0 1 i) := fun i =>
        (congrArg (fun x : stdSimplex ℝ (Fin 3) => x i) h2).trans (he _ i)
      have h4 : NearSide x q.2 := by
        rw [NearSide, h3, h3, h3, s0, s1, s2]
        exact hy.symm
      exact absurd (Prod.ext h1.symm (h4.unique hx)) hne
    · have h5 : NearSide x p'.2 := nearSide_of_side x.2 (coord_eq_zero h2)
      obtain rfl : p' = p := Prod.ext h1 (h5.unique hx)
      have h6 := (he _ _).symm.trans
        ((congrArg (fun x : stdSimplex ℝ (Fin 3) => x (q.2 + 2)) h4).symm.trans
          (flap_add_two _ _ _))
      rwa [s2] at h6
  · obtain ⟨t, ht⟩ := exists_flap_zero_eq (x := toSimplex x) h1
    obtain ⟨s, hs⟩ := exists_flap_zero_eq (x := toSimplex y) h2
    have h4 : flap (Equiv.swap 1 2 q.2) s 0 (Equiv.swap 1 2 q.2) = flap p.2 t 0 (p.2 + 1) := by
      rw [hs, ht]
      exact h3
    rw [flap_self, flap_add_one, Icc.coe_zero, sub_zero, one_mul, one_mul] at h4
    obtain rfl : s = σ t := Subtype.ext (by rw [coe_symm_eq]; linarith)
    rw [hψ, face, ← hs, hek, ← ht, symm_symm, Equiv.swap_apply_self]
    exact congrArg Θ (Quot.sound ⟨p, t, rfl, by rw [hp]⟩)

/-- **Positive triangles.**  After reflections of some of the triangles all of them are positively
oriented. -/
theorem exists_positive (o : Manifold.Orientation (𝓡∂ 2) M) :
    ∃ (P : Equiv.Perm (F × Fin 3)) (v : F × Fin 3 → I ≃ₜ I)
      (E : F → stdSimplex ℝ (Fin 3) ≃ₜ stdSimplex ℝ (Fin 3))
      (hE : ∀ p t, (P p).1 = p.1 ∧ E p.1 (flap p.2 t 0) = flap (P p).2 (v p t) 0),
      (∀ p, (∀ t, v p t = t) ∨ ∀ t, v p t = σ t) ∧
        ∀ f, IsPositiveFaceMap o (face ((changeHomeomorph (G := G) hE).trans Θ) f) := by
  classical
  obtain ⟨e, he, hek⟩ := exists_mirror
  let pos : F → Prop := fun f => IsPositiveFaceMap o (face Θ f)
  let E : F → stdSimplex ℝ (Fin 3) ≃ₜ stdSimplex ℝ (Fin 3) := fun f => if pos f then .refl _ else e
  let v : F × Fin 3 → I ≃ₜ I := fun p => if pos p.1 then .refl _ else symmHomeomorph
  let P : Equiv.Perm (F × Fin 3) :=
    (Equiv.refl F).prodShear fun f => if pos f then 1 else Equiv.swap 1 2
  have hE : ∀ p t, (P p).1 = p.1 ∧ E p.1 (flap p.2 t 0) = flap (P p).2 (v p t) 0 := by
    intro p t
    refine ⟨rfl, ?_⟩
    by_cases h : pos p.1
    · simp only [E, v, P, if_pos h, Equiv.prodShear_apply]
      rfl
    · simp only [E, v, P, if_neg h, Equiv.prodShear_apply]
      exact hek p.2 t
  refine ⟨P, v, E, hE, fun p => ?_, fun f => ?_⟩
  · by_cases h : pos p.1
    · exact Or.inl fun t => by simp only [v, if_pos h]; rfl
    · exact Or.inr fun t => by simp only [v, if_neg h]; rfl
  · set Ψ := (changeHomeomorph (G := G) hE).trans Θ
    have hψ : ∀ y, face Ψ f y = Θ (G.point f (E f (toSimplex y))) := fun y => rfl
    by_cases h : pos f
    · have : face Ψ f = face Θ f := funext fun y => by
        rw [hψ]
        simp only [E, if_pos h]
        rfl
      rw [this]
      exact h
    · refine (isPositiveFaceMap_or_neg o (continuous_face Ψ f) (injOn_face_open Ψ f)).resolve_right
        fun h' => not_isPositiveFaceMap_of_swap ((isPositiveFaceMap_or_neg o (continuous_face Θ f)
          (injOn_face_open Θ f)).resolve_left h) (continuous_face Θ f) (injOn_face_open Θ f)
          (continuous_face Ψ f) (injOn_face_open Ψ f) (fun x y h0 h1 => ?_) h'
      rw [hψ, face, ← mirror_toSimplex he h0 h1]
      simp only [E, if_neg h]

end Surface.SideGluing
