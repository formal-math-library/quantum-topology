/-
Moves of ideal triangulations give ideal triangulations.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Interiors
import Canon.Lemmas.Topology.TetrahedralGluing.MoveTwoThree
import Canon.Topology.ThreeManifold.CollapsedIdealTriangulation

/-!
# A 2–3 or 3–2 move keeps ideal triangulations

A 2–3 move up to isomorphism gives a homeomorphism of glued spaces which carries the vertices
onto the vertices, so either side of a move is an ideal triangulation of a manifold when the
other is.
-/

open Equiv
open scoped Manifold

universe u v w

namespace TetrahedralGluing

variable {σ σ' : Type v} {A : TetrahedralGluing σ} {B : TetrahedralGluing σ'}

/-- A 2–3 move up to isomorphism gives a homeomorphism of the glued spaces which carries the
vertices exactly onto the vertices. -/
theorem IsTwoThreeMove.exists_homeomorph (h : A.IsTwoThreeMove B) :
    ∃ φ : B.space ≃ₜ A.space,
      φ '' Set.range (fun x : σ' × Fin 4 => B.vertex x.1 x.2) =
        Set.range (fun x : σ × Fin 4 => A.vertex x.1 x.2) := by
  obtain ⟨τ, A₀, B₀, hm, hA, hB⟩ := h
  obtain ⟨φ, hφ⟩ := hm.exists_homeomorph
  obtain ⟨α, hα⟩ := hA.symm.exists_homeomorph
  obtain ⟨β, hβ⟩ := hB.exists_homeomorph
  refine ⟨(β.trans φ).trans α, ?_⟩
  rw [← hα, ← hφ, ← hβ, Set.image_image, Set.image_image]
  rfl

/-- Injectivity on the interiors of simplices is inherited along an isomorphism. -/
theorem InjectiveOnInteriors.of_isIso (hB : B.InjectiveOnInteriors) (h : A.IsIso B) :
    A.InjectiveOnInteriors := by
  obtain ⟨e, π, hπ⟩ := h
  intro t x y hxy he
  have := hB (e t) (relabelPoint (π t)⁻¹ x) (relabelPoint (π t)⁻¹ y) (fun c => hxy _)
    (congrArg (Quot.map (fun p : Σ _ : σ, stdSimplex ℝ (Fin 4) =>
      (⟨e p.1, relabelPoint (π p.1)⁻¹ p.2⟩ : Σ _ : σ', stdSimplex ℝ (Fin 4)))
      fun p q hpq => glued_relabel hπ hpq) he)
  ext c
  have := congrArg (fun z : stdSimplex ℝ (Fin 4) => ((z : Fin 4 → ℝ) (π t c))) this
  simpa using this

section Move

open Bipyramidal

variable {τ : Type v} {K : TetrahedralGluing (τ ⊕ Fin 2)} {L : TetrahedralGluing (τ ⊕ Fin 3)}

/-- After a 2–3 move no simplex is folded onto itself if none was before. -/
theorem InjectiveOnInteriors.of_move (hK : K.InjectiveOnInteriors) (h : IsMove23 K L) :
    L.InjectiveOnInteriors := by
  refine eq_of_mk_eq_of_edges fun t x y a b hab hx hy he => ?_
  have heK : toTwo K ⟨t, x⟩ = toTwo K ⟨t, y⟩ :=
    congrArg (Quot.lift (toTwo K) fun p q => toTwo_respects h) he
  have hxy : ∀ c, x c = 0 ↔ (y c) = 0 := fun c => (hx c).trans (hy c).symm
  obtain t | k := t
  · exact hK _ x y hxy heK
  rcases (hx k.castSucc) with ⟨hk₁, hk₂⟩
  by_cases hk : k.castSucc = a ∨ k.castSucc = b
  · -- an edge off the old apex of the second tetrahedron lies in the first
    have old : ∀ z : stdSimplex ℝ (Fin 4), z k.castSucc = 0 → oldPoint k z = z := fun z hz => by
      refine ext_coord (fun j => ?_) (by simp [hz])
      rcases eq_or_ne j k with rfl | hjk
      · simp [castSucc_ne_three, hz]
      · simp [castSucc_ne_three, hjk, hz]
    have hx0 := hk₂ hk
    have hy0 := (hxy _).1 hx0
    simp only [toTwo, hx0, hy0, old x hx0, old y hy0] at heK
    rw [if_pos (show 0 ≤ (x 3) from x.2.1 3), if_pos (show 0 ≤ (y 3) from y.2.1 3)] at heK
    exact hK _ x y hxy heK
  have hxk : 0 < (x k.castSucc) := (x.2.1 _).lt_of_ne fun e => hk (hk₁ e.symm)
  have hyk : 0 < (y k.castSucc) :=
    (y.2.1 _).lt_of_ne fun e => hk (hk₁ ((hxy _).2 e.symm))
  by_cases h3 : x 3 = 0
  · -- an edge at that apex, off the other one, lies in the second
    have h3' := (hxy 3).1 h3
    have old : ∀ z : stdSimplex ℝ (Fin 4), 0 < (z k.castSucc) → (z 3) = 0 →
        oldPoint k z = relabelPoint (swap k.castSucc 3) z := fun z hz hz3 => by
      refine ext_coord (fun j => ?_) ?_
      · rcases eq_or_ne j k with rfl | hjk
        · simp [castSucc_ne_three, hz3, hz.le]
        · simp [castSucc_ne_three, hjk, hz3, hz.le, swap_apply_of_ne_of_ne]
      · simp [hz3, hz.le]
    simp only [toTwo, h3, h3', not_le.2 hxk, not_le.2 hyk, if_false, old x hxk h3,
      old y hyk h3'] at heK
    have hk' := hK _ (relabelPoint _ x) (relabelPoint _ y) (fun c => hxy _) heK
    ext c
    have := congrArg (fun z : stdSimplex ℝ (Fin 4) => ((z : Fin 4 → ℝ) (swap k.castSucc 3 c))) hk'
    simpa using this
  -- the new edge lies inside the bipyramid
  have h3x : 0 < (x 3) := (x.2.1 3).lt_of_ne (Ne.symm h3)
  have h3y : 0 < (y 3) := (y.2.1 3).lt_of_ne fun e => h3 ((hxy 3).2 e.symm)
  have others : ∀ c, c ≠ k.castSucc → c ≠ 3 → (x c) = 0 := fun c hck hc3 => (hx c).2 (by
    have key : ∀ a b c d e : Fin 4, a ≠ b → d ≠ e → ¬(d = a ∨ d = b) → ¬(e = a ∨ e = b) →
        c ≠ d → c ≠ e → c = a ∨ c = b := by decide
    exact key a b c k.castSucc 3 hab (castSucc_ne_three k) hk (fun e => h3 ((hx 3).2 e)) hck hc3)
  have sum_eq : ∀ z : stdSimplex ℝ (Fin 4), (∀ c, c ≠ k.castSucc → c ≠ 3 → (z c) = 0) →
      (z k.castSucc) + z 3 = 1 := fun z hz => by
    exact (Fintype.sum_eq_add k.castSucc 3 (castSucc_ne_three k)
      fun c hc => hz c hc.1 hc.2).symm.trans z.2.2
  have sx := sum_eq x others
  have sy := sum_eq y fun c h1 h2 => (hxy c).1 (others c h1 h2)
  suffices he3 : x 3 = (y 3) by
    refine ext_coord (fun j => ?_) he3
    rcases eq_or_ne j k with rfl | hjk
    · linarith
    · have h1 := others j.castSucc (by simpa using hjk) (castSucc_ne_three j)
      rw [h1, (hxy _).1 h1]
  have inside : ∀ z : stdSimplex ℝ (Fin 4), 0 < (z k.castSucc) → 0 < (z 3) →
      z 3 ≠ z k.castSucc → ∀ c, oldPoint k z c ≠ 0 := fun z h1 h2 hne c => by
    have hm : 0 < min (z 3) (z k.castSucc) := lt_min h2 h1
    have := z.2.1 c
    simp only [oldPoint_apply]
    split_ifs
    · exact abs_ne_zero.2 (sub_ne_zero.2 hne)
    · positivity
    · positivity
  by_cases hxe : x 3 = x k.castSucc
  · by_contra hne
    have hye : y 3 ≠ (y k.castSucc) := fun e => hne (by linarith)
    simp only [toTwo] at heK
    split_ifs at heK <;>
    · have : oldPoint k y = oldPoint k x := eq_of_heq (Sigma.mk.inj_iff.1
        (eq_of_mk_eq_of_interior (inside y hyk h3y hye) heK.symm)).2
      have h0 : |y 3 - y k.castSucc| = |x 3 - x k.castSucc| := by
        simpa using congrArg (fun z : stdSimplex ℝ (Fin 4) => (z 3)) this
      rw [hxe, sub_self, abs_zero, abs_eq_zero, sub_eq_zero] at h0
      exact hye h0
  · simp only [toTwo] at heK
    split_ifs at heK with h1 h2 h2 <;>
    · obtain ⟨hi, hp⟩ := Sigma.mk.inj_iff.1
        (eq_of_mk_eq_of_interior (inside x hxk h3x hxe) heK)
      first
      | exact absurd (Sum.inr_injective hi) (by decide)
      | have hp' : oldPoint k x = oldPoint k y := eq_of_heq hp
        have h0 : |x 3 - x k.castSucc| = |y 3 - y k.castSucc| := by
          simpa using congrArg (fun z : stdSimplex ℝ (Fin 4) => (z 3)) hp'
        first
        | rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 h2)] at h0
          linarith
        | rw [abs_of_nonpos (sub_nonpos.2 (not_le.1 h1).le),
            abs_of_nonpos (sub_nonpos.2 (not_le.1 h2).le)] at h0
          linarith

/-- Before a 2–3 move no simplex is folded onto itself if none is after. -/
theorem InjectiveOnInteriors.of_move_symm (hL : L.InjectiveOnInteriors) (h : IsMove23 K L) :
    K.InjectiveOnInteriors := by
  refine eq_of_mk_eq_of_edges fun t x y a b hab hx hy he => ?_
  have heL : toThree L ⟨t, x⟩ = toThree L ⟨t, y⟩ :=
    congrArg (Quot.lift (toThree L) fun p q => toThree_respects h) he
  have hxy : ∀ c, x c = 0 ↔ (y c) = 0 := fun c => (hx c).trans (hy c).symm
  obtain t | i := t
  · exact hL _ x y hxy heL
  have key : ∀ a b : Fin 4, a ≠ b → ∃ k : Fin 3, k.castSucc = a ∨ k.castSucc = b := by decide
  obtain ⟨k, hk⟩ := key a b hab
  have hx0 := (hx k.castSucc).2 hk
  have hy0 := (hxy _).1 hx0
  have lx : ∀ j : Fin 3, x k.castSucc ≤ (x j.castSucc) := fun j => hx0.symm ▸ x.2.1 _
  have ly : ∀ j : Fin 3, y k.castSucc ≤ (y j.castSucc) := fun j => hy0.symm ▸ y.2.1 _
  rw [toThree_eq h i k x lx, toThree_eq h i k y ly] at heL
  let π : Perm (Fin 4) := if i = 0 then 1 else swap k.castSucc 3
  have hn : ∀ (z : stdSimplex ℝ (Fin 4)) (hz : ∀ j : Fin 3, z k.castSucc ≤ z j.castSucc),
      (z k.castSucc) = 0 → newPoint i k z hz = relabelPoint π z := fun z hz hz0 => by
    refine ext_coord (fun j => ?_) ?_
    · rcases eq_or_ne j k with rfl | hjk
      · fin_cases i <;> simp [π, castSucc_ne_three, hz0]
      · fin_cases i <;> simp [π, castSucc_ne_three, hjk, hz0, swap_apply_of_ne_of_ne]
    · fin_cases i <;> simp [π, hz0]
  rw [hn x lx hx0, hn y ly hy0] at heL
  have := hL _ (relabelPoint π x) (relabelPoint π y) (fun c => hxy _) heL
  ext c
  have := congrArg (fun z : stdSimplex ℝ (Fin 4) => ((z : Fin 4 → ℝ) (π.symm c))) this
  simpa using this

end Move

/-- The two sides of a 2–3 move up to isomorphism have no folded simplex together. -/
theorem IsTwoThreeMove.injectiveOnInteriors_iff (h : A.IsTwoThreeMove B) :
    A.InjectiveOnInteriors ↔ B.InjectiveOnInteriors := by
  obtain ⟨τ, A₀, B₀, hm, hA, hB⟩ := h
  exact ⟨fun hi => ((hi.of_isIso hA.symm).of_move hm).of_isIso hB,
    fun hi => ((hi.of_isIso hB.symm).of_move_symm hm).of_isIso hA⟩

end TetrahedralGluing

namespace CollapsedIdealTriangulation

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The gluing on either side of a 2–3 move from or to an ideal triangulation is the gluing of an
ideal triangulation of the same manifold. -/
theorem exists_of_twoThreeMove (A : CollapsedIdealTriangulation M) {m : ℕ}
    {L : TetrahedralGluing (Fin m)}
    (h : A.gluing.IsTwoThreeMove L ∨ L.IsTwoThreeMove A.gluing) :
    ∃ B : CollapsedIdealTriangulation M, B.n = m ∧ B.gluing.IsIso L := by
  have key : ∃ φ : L.space ≃ₜ A.gluing.space,
      φ '' Set.range (fun x : Fin m × Fin 4 => L.vertex x.1 x.2) =
        Set.range (fun x : Fin A.n × Fin 4 => A.gluing.vertex x.1 x.2) := by
    rcases h with h | h
    · exact h.exists_homeomorph
    · obtain ⟨φ, hφ⟩ := h.exists_homeomorph
      refine ⟨φ.symm, ?_⟩
      rw [← hφ, Set.image_image]
      simp
  obtain ⟨φ, hφ⟩ := key
  have hL : L.InjectiveOnInteriors := h.elim
    (fun h => h.injectiveOnInteriors_iff.1 A.injectiveOnInteriors)
    fun h => h.injectiveOnInteriors_iff.2 A.injectiveOnInteriors
  refine ⟨⟨m, L, hL, φ.trans A.homeo, ?_⟩, rfl, TetrahedralGluing.IsIso.refl L⟩
  rw [show ⇑(φ.trans A.homeo) = A.homeo ∘ φ from rfl, Set.image_comp, hφ, A.image_vertices]

end CollapsedIdealTriangulation
