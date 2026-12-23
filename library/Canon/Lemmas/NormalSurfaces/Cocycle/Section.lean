/-
Coverings of a glued space with an abelian deck group and the edge cocycles they give.
-/
import Canon.Lemmas.NormalSurfaces.Cocycle.Cover
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Coverings and edge cocycles

A covering of a glued space with the deck group `A` is read on the tetrahedra: each lifts to the
covering, and the positions of the lifted corners relative to chosen lifts of the vertices differ
along an edge by an edge cocycle.  When it is exact, the lifts can be moved to agree on the faces,
and so the covering has a section.
-/

open Equiv Topology

namespace NormalSurfaces

open TetrahedralGluing

/-- Relabelling carries corners to corners. -/
theorem relabelPoint_vertex (e : Perm (Fin 4)) (i : Fin 4) :
    relabelPoint e⁻¹ (stdSimplex.vertex i) = stdSimplex.vertex (e i) := by
  refine Subtype.ext (funext fun k => ?_)
  show (Pi.single i (1 : ℝ) : Fin 4 → ℝ) (e⁻¹ k) = (Pi.single (e i) (1 : ℝ) : Fin 4 → ℝ) k
  simp [Pi.single_apply, Perm.inv_def, symm_apply_eq]

variable {τ : Type} {g : TetrahedralGluing τ}

/-- Two lifts of the two sides of a face agree on it if they agree at one of its corners. -/
theorem lift_eq_on_face {E : Type*} [TopologicalSpace E] {p : E → g.space} (hp : IsCoveringMap p)
    {f : τ × Fin 4} {L L' : stdSimplex ℝ (Fin 4) → E} (hL : Continuous L) (hL' : Continuous L')
    (hpL : ∀ x, p (L x) = Quot.mk _ ⟨f.1, x⟩)
    (hpL' : ∀ x, p (L' x) = Quot.mk _ ⟨(g.partner f).1, x⟩)
    {i : Fin 4} (hi : i ≠ f.2)
    (h : L' (stdSimplex.vertex (g.vertexMap f i)) = L (stdSimplex.vertex i))
    {x : stdSimplex ℝ (Fin 4)} (hx : (x : Fin 4 → ℝ) f.2 = 0) :
    L' (relabelPoint (g.vertexMap f)⁻¹ x) = L x := by
  let γ : unitInterval → stdSimplex ℝ (Fin 4) := fun s =>
    ⟨(1 - (s : ℝ)) • Pi.single i 1 + (s : ℝ) • (x : Fin 4 → ℝ),
      (convex_stdSimplex ℝ (Fin 4)) (single_mem_stdSimplex ℝ i) x.2 (sub_nonneg.2 s.2.2) s.2.1
        (sub_add_cancel _ _)⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hface : ∀ s, (γ s : Fin 4 → ℝ) f.2 = 0 := fun s => by
    show (1 - (s : ℝ)) * (Pi.single i (1 : ℝ) : Fin 4 → ℝ) f.2 +
      (s : ℝ) * (x : Fin 4 → ℝ) f.2 = 0
    simp [Pi.single_eq_of_ne hi.symm, hx]
  have key := congrFun (hp.eq_of_comp_eq
    (g₁ := fun s => L' (relabelPoint (g.vertexMap f)⁻¹ (γ s))) (g₂ := fun s => L (γ s))
    (hL'.comp ((continuous_relabelPoint _).comp hγ)) (hL.comp hγ) (funext fun s => ?_) 0 ?_) 1
  · have h1 : γ 1 = x := Subtype.ext (funext fun k => by
      show (1 - ((1 : unitInterval) : ℝ)) * _ + ((1 : unitInterval) : ℝ) * (x : Fin 4 → ℝ) k = _
      simp
      rfl)
    simpa [h1] using key
  · simp only [Function.comp_apply, hpL, hpL']
    exact (Quot.sound ⟨f.2, hface s, rfl, fun k => by simp⟩).symm
  · have h0 : γ 0 = stdSimplex.vertex i := Subtype.ext (by simp [γ])
    simpa [h0, relabelPoint_vertex] using h

/-- **Coverings whose edge cocycles are exact have sections.** -/
theorem exists_section_of_forall_isExactCocycle {A : Type} [AddCommGroup A] {E : Type*}
    [TopologicalSpace E] [MulAction (Multiplicative A) E] {p : E → g.space}
    (hp : IsQuotientCoveringMap p (Multiplicative A))
    (h : ∀ c : τ → Fin 4 → Fin 4 → A, IsEdgeCocycle g c → IsExactCocycle g c) :
    ∃ s : C(g.space, E), ∀ y, p (s y) = y := by
  have : ContractibleSpace (stdSimplex ℝ (Fin 4)) :=
    (convex_stdSimplex ℝ (Fin 4)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin 4)) :=
    (convex_stdSimplex ℝ (Fin 4)).locallyPathConnectedSpace
  have := hp.toContinuousConstSMul
  have hcov := hp.isCoveringMap
  have hlift : ∀ t, ∃ L : C(stdSimplex ℝ (Fin 4), E), ∀ x, p (L x) = Quot.mk _ ⟨t, x⟩ := fun t => by
    obtain ⟨e₀, he₀⟩ := hp.surjective (Quot.mk g.Glued ⟨t, stdSimplex.vertex 0⟩)
    obtain ⟨F, ⟨-, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
      ⟨fun x => Quot.mk g.Glued ⟨t, x⟩, continuous_quot_mk.comp
        (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)))⟩ (stdSimplex.vertex 0) e₀ he₀
    exact ⟨F, fun x => congrFun hF x⟩
  choose L hL using hlift
  have hfib : ∀ t i, ∃ a : A,
      Multiplicative.ofAdd a • Function.surjInv hp.surjective (g.vertex t i) =
        L t (stdSimplex.vertex i) := fun t i => by
    obtain ⟨b, hb⟩ := hp.apply_eq_iff_mem_orbit.1
      ((hL t (stdSimplex.vertex i)).trans (Function.surjInv_eq hp.surjective (g.vertex t i)).symm)
    exact ⟨b.toAdd, hb⟩
  choose u hu using hfib
  have hvert : ∀ f i, i ≠ f.2 → g.vertex (g.partner f).1 (g.vertexMap f i) = g.vertex f.1 i :=
    fun f i hi => (Quot.sound ⟨f.2, Pi.single_eq_of_ne hi.symm 1, rfl, fun k => by
      simp [Pi.single_apply]⟩).symm
  -- the positions move by one amount along a face
  have hstep : ∀ (f : τ × Fin 4) i, i ≠ f.2 → ∀ j, j ≠ f.2 →
      u (g.partner f).1 (g.vertexMap f j) =
        (u (g.partner f).1 (g.vertexMap f i) - u f.1 i) + u f.1 j := by
    intro f i hi j hj
    set d := u (g.partner f).1 (g.vertexMap f i) - u f.1 i with hd
    have hxj : ((stdSimplex.vertex j : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) f.2 = 0 :=
      Pi.single_eq_of_ne hj.symm 1
    have hi' : L (g.partner f).1 (stdSimplex.vertex (g.vertexMap f i)) =
        Multiplicative.ofAdd d • L f.1 (stdSimplex.vertex i) := by
      rw [← hu, ← hu, hvert f i hi, smul_smul, ← ofAdd_add, hd, sub_add_cancel]
    have hj' := lift_eq_on_face hcov (L := fun x => Multiplicative.ofAdd d • L f.1 x)
      ((L f.1).continuous.const_smul _) (L (g.partner f).1).continuous
      (fun x => by simp [hp.map_smul, hL]) (hL _) hi hi' hxj
    rw [relabelPoint_vertex, ← hu, ← hu, hvert f j hj, smul_smul, ← ofAdd_add] at hj'
    exact Multiplicative.ofAdd.injective (hp.isCancelSMul.right_cancel _ _ _ hj')
  obtain ⟨w, hw, hwu⟩ := h (fun t i j => u t j - u t i)
    ⟨fun t i j k => by abel, fun f i j hi hj => by rw [hstep f i hi j hj]; abel⟩
  -- the moved lifts agree on the faces
  let M : τ → stdSimplex ℝ (Fin 4) → E := fun t x =>
    Multiplicative.ofAdd (w t 0 - u t 0) • L t x
  have hM : ∀ t i, M t (stdSimplex.vertex i) =
      Multiplicative.ofAdd (w t i) • Function.surjInv hp.surjective (g.vertex t i) := fun t i => by
    show Multiplicative.ofAdd _ • L t (stdSimplex.vertex i) = _
    rw [← hu, smul_smul, ← ofAdd_add]
    congr 2
    rw [← sub_eq_zero, show w t 0 - u t 0 + u t i - w t i =
      (u t i - u t 0) - (w t i - w t 0) by abel]
    exact sub_eq_zero.2 (hwu t 0 i)
  have hMc : ∀ t, Continuous (M t) := fun t => (L t).continuous.const_smul _
  refine ⟨⟨Quot.lift (fun q => M q.1 q.2) ?_, continuous_quot_lift _ (continuous_sigma hMc)⟩, ?_⟩
  · rintro ⟨t, x⟩ ⟨t', y⟩ ⟨a, ha, ht, hy⟩
    obtain rfl : (g.partner (t, a)).1 = t' := ht
    obtain rfl : y = relabelPoint (g.vertexMap (t, a))⁻¹ x := DFunLike.ext _ _ fun k => by
      obtain ⟨m, rfl⟩ := (g.vertexMap (t, a)).surjective k
      simpa using hy m
    obtain ⟨i, hi⟩ := exists_ne a
    refine (lift_eq_on_face hcov (L := M t) (L' := M (g.partner (t, a)).1) (hMc _) (hMc _)
      (fun z => by simp [M, hp.map_smul, hL]) (fun z => by simp [M, hp.map_smul, hL]) hi ?_
      ha).symm
    rw [hM, hM, hw (t, a) i hi, hvert (t, a) i hi]
  · rintro ⟨⟨t, x⟩⟩
    show p (M t x) = _
    simp [M, hp.map_smul, hL]

end NormalSurfaces
