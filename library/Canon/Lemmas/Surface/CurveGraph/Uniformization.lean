/-
A punctured surface as the quotient of the upper half-plane by a subgroup of the modular group.
-/
import Canon.Lemmas.FareySet.Development.FullTable
import Canon.Lemmas.FareySet.ArcSystem
import Canon.Lemmas.FareySet.OfSurface
import Canon.Lemmas.Surface.CurveGraph.Axis
import Canon.Lemmas.Surface.CurveGraph.GluedTriangulation
import Canon.Lemmas.Teichmuller.Penner.Developed
import Canon.Lemmas.Teichmuller.Penner.IsotopySurface

/-!
# Modular uniformisation of punctured surfaces

A punctured surface of negative Euler characteristic is glued from ideal triangles in such a way
that every side is glued.  Unfolded into the Farey triangulation, the table of the triangles gives
a subgroup `Γ` of the modular group of index three times the number of triangles, and giving every
cusp its primitive integer vector, so that all lambda lengths are `1`, develops the universal
cover onto the upper half-plane.

## Main statements

* `Surface.exists_isModularUniformization`: the uniformisation.
-/

open scoped MatrixGroups UpperHalfPlane Manifold Topology
open Filter Set FareySet FareySet.Modular Teichmuller

noncomputable section

namespace Surface

/-- The real vector of a cusp. -/
def cuspVec (x : Cusp) : ℝ × ℝ := ((vec x).1, (vec x).2)

/-- The determinant of the vectors of two cusps is their integral determinant. -/
theorem vecDet_cuspVec (x y : Cusp) :
    vecDet (cuspVec x) (cuspVec y) = (Modular.det (vec x) (vec y) : ℝ) := by
  simp [vecDet, cuspVec, Modular.det]

/-- Three cusps in cyclic order have vectors with positive triple determinant. -/
theorem vecDet3_cuspVec_pos {x y z : Cusp} (h : sbtw x y z) :
    0 < vecDet3 (cuspVec x) (cuspVec y) (cuspVec z) := by
  rw [vecDet3, vecDet_cuspVec, vecDet_cuspVec, vecDet_cuspVec, ← Int.cast_mul, ← Int.cast_mul,
    Int.cast_pos, ← sbtw_ofVec_iff (vec_ne_zero x) (vec_ne_zero y) (vec_ne_zero z)]
  simpa only [ofVec_vec] using h

/-- A matrix moves the vector of a cusp to that of the image, up to sign. -/
theorem mobVec_cuspVec (γ : SL(2, ℤ)) (x : Cusp) :
    mobVec (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) (cuspVec x) =
        cuspVec (γ • x) ∨
      mobVec (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) (cuspVec x) =
        -cuspVec (γ • x) := by
  rcases isCoprime_vec_smul γ x with e | e
  · refine Or.inl ?_
    ext <;> simp [mobVec, cuspVec, e, act]
  · refine Or.inr ?_
    ext <;> simp [mobVec, cuspVec, e, act]

end Surface

namespace FareySet.IdealTriangulation

universe u

variable {G : Type u} {C : Type*} [Group G] [CircularOrder C] [MulAction G C] [IsFareyAction G C]
  {ι : Type*}

/-- **The triangulation on a Farey set over a triangulated surface**, for a given labelling with
the laws of the lifted edges and a given map of corners. -/
theorem exists_label_eq_of_isCornerMap {label : Sym2 C → Option ι} {S : Type*}
    [TopologicalSpace S] {n : ℕ} (T₀ : Surface.IdealTriangulation S (Fin n) ι)
    {π : C × C × C → Fin n × Fin 3} (hl : IsLabelling G label)
    (hπ : IsCornerMap G label T₀.side π) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E)
      (p : E → S) (cusp : C → Filter E) (T : IdealTriangulation G p cusp ι), T.label = label := by
  have hF := ‹IsFareyAction G C›
  obtain ⟨E, _, _, _, p, cusp, hp, hne, hdis, hsmul, htend, hend, hconn, hdisc, hlift⟩ :=
    exists_universalCover_of_corner_map hl.label_smul hl.exists_smul_eq
      hl.label_eq_none_of_isDiag hl.not_crosses hl.finite_crosses hl.exists_crosses
      hl.exists_three T₀ π hπ.label_eq hπ.rotate hπ.surj hπ.eq_iff
  exact ⟨E, inferInstance, inferInstance, inferInstance, p, cusp,
    { disjoint_cusp := hdis
      cusp_neBot := hne
      tendsto_cusp := htend
      exists_isPreconnected_cusp := hconn
      map_smul_cusp := hsmul
      exists_le_cusp := fun F hF' ht hc => hend F hF' hc ht
      isQuotientCoveringMap := hp
      exists_disc := hdisc
      eq_one_of_smul_eq := hF.eq_one_of_smul_eq
      eq_one_of_pow_eq_one := hF.eq_one_of_pow_eq_one
      btw_smul := hF.btw_smul
      label := label
      label_smul := hl.label_smul
      exists_smul_eq := hl.exists_smul_eq
      exists_label_eq := fun i => by
        obtain ⟨f, k, hfk⟩ := T₀.side_surjective i
        obtain ⟨v, x, y, hc, hπc⟩ := hπ.surj (f, k)
        exact ⟨s(v, x), by rw [hπ.label_eq v x y hc, hπc, hfk]⟩
      label_eq_none_of_isDiag := hl.label_eq_none_of_isDiag
      not_crosses := hl.not_crosses
      finite_crosses := hl.finite_crosses
      exists_crosses := hl.exists_crosses
      exists_three := hl.exists_three
      exists_surface := ⟨n, T₀, π, hπ.label_eq, hπ.rotate, hπ.surj, hπ.eq_iff, hlift⟩ }, rfl⟩

end FareySet.IdealTriangulation

namespace Surface

/-- **Modular uniformisation.**  A surface of genus `g` with `n ≥ 1` punctures and `2 g + n ≥ 3`
is the quotient of the upper half-plane by a subgroup of the modular group, containing `-1`, of
index `6 (2 g - 2 + n)`, whose cusps form `n` orbits. -/
theorem exists_isModularUniformization {S Sbar : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ} (hS : IsPuncturedSurface ι g n) (hn : 0 < n)
    (h : 3 ≤ 2 * g + n) :
    ∃ (Γ : Subgroup SL(2, ℤ)) (p : ℍ → S), IsModularUniformization Γ p ∧
      Γ.index = 6 * (2 * g + n - 2) ∧
      Nat.card (CuspOrbit Cusp (deckGroup Γ)) = n := by
  classical
  have hT : IsOfType S g 0 n := hS.isOfType
  have : ConnectedSpace S := hT.connectedSpace
  obtain ⟨E, T₀, hall⟩ := hT.exists_idealTriangulation_glued hn (by omega)
  have hs := T₀.side_le_two
  let a₀ : Fin (2 * (2 * g + n - 2)) × Fin 3 := (⟨0, by omega⟩, 0)
  have hconn := Development.exists_walk_of_faceLinked (a₀ := a₀)
    (FareySet.IdealTriangulation.reflTransGen_faceLinked_of_connectedSpace T₀ a₀.1)
  set Γ := Development.loopGroup T₀.side a₀ with hΓ
  have hindex : Γ.index = 6 * (2 * g + n - 2) := by
    rw [hΓ, Development.index_loopGroup hs hall hconn, Nat.card_prod, Nat.card_fin, Nat.card_fin]
    ring
  have hgroup : IsModularSurfaceGroup Γ :=
    ⟨Development.Walk.refl.neg, ⟨by omega⟩,
      fun γ hγ => Development.two_le_abs_trace_of_walk hs hγ⟩
  have := Development.isFareyAction hs (a₀ := a₀)
  obtain ⟨X, _, _, _, q, cusp, T, hlabel⟩ :=
    FareySet.IdealTriangulation.exists_label_eq_of_isCornerMap T₀ (Development.isLabelling hs)
      (Development.isCornerMap hs hconn)
  -- the cusps carry their primitive vectors
  set u : Development.UnfoldedCusp T₀.side a₀ → ℝ × ℝ := fun x => cuspVec x.1
  have hdet : ∀ a b, T.IsEdge s(a, b) → |vecDet (u a) (u b)| = 1 := by
    intro a b hab
    rw [FareySet.IdealTriangulation.IsEdge, hlabel, Development.label_isSome_iff hs] at hab
    obtain ⟨i, hi⟩ := hab
    rw [vecDet_cuspVec, ← Int.cast_abs, hi.abs_det, Int.cast_one]
  obtain ⟨Φ, -, heq⟩ := exists_homeomorph_developed (u := u) T
    (fun a b hab => by
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hab
      exact T.isInnerEdge_of_isOfType hT i a b hi)
    (fun a b c _ habc => vecDet3_cuspVec_pos habc) one_pos
    (fun a b hab => (hdet a b hab).ge) (fun a b hab => (hdet a b hab).le)
  have hdeck : ∀ γ : Γ, ∀ z : X,
      Φ ((⟨_, γ, rfl⟩ : Development.deckGroup T₀.side a₀) • z) = (γ : SL(2, ℤ)) • Φ z :=
    fun γ z => heq _ (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (γ : SL(2, ℤ)))
      (fun c => mobVec_cuspVec _ _) z
  refine ⟨Γ, q ∘ Φ.symm, ⟨hgroup, ?_, ?_, fun z w => ?_⟩, hindex, ?_⟩
  · exact T.isQuotientCoveringMap.isCoveringMap.comp_homeomorph Φ.symm
  · exact T.isQuotientCoveringMap.surjective.comp Φ.symm.surjective
  · rw [Function.comp_apply, Function.comp_apply, eq_comm,
      T.isQuotientCoveringMap.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨⟨_, γ, rfl⟩, hd⟩
      refine ⟨γ, γ.2, ?_⟩
      dsimp only at hd
      rw [← Φ.apply_symm_apply z, ← hdeck, hd, Φ.apply_symm_apply]
    · rintro ⟨γ, hγ, rfl⟩
      refine ⟨⟨_, ⟨γ, hγ⟩, rfl⟩, Φ.injective ?_⟩
      rw [hdeck, Φ.apply_symm_apply, Φ.apply_symm_apply]
  · obtain ⟨pt, -, hrange, horb⟩ := T.exists_punctureMap hS
    have hcusp := Development.isCusp_of_forall_glued hall a₀
    have key : ∀ x y : Cusp, (∃ k : deckGroup Γ, k • x = y) ↔
        pt ⟨x, hcusp x⟩ = pt ⟨y, hcusp y⟩ := by
      intro x y
      refine Iff.trans ?_ (horb _ _).symm
      constructor
      · rintro ⟨k, rfl⟩
        obtain ⟨γ, hγ, hk⟩ := exists_of_mem_deckGroup k
        exact ⟨⟨_, ⟨γ, hγ⟩, rfl⟩, Subtype.ext (hk x).symm⟩
      · rintro ⟨⟨_, γ, rfl⟩, hd⟩
        exact ⟨deck γ, (congrArg Subtype.val hd :)⟩
    let F : CuspOrbit Cusp (deckGroup Γ) → (range pt) :=
      Quotient.lift (fun x => ⟨pt ⟨x, hcusp x⟩, mem_range_self _⟩) fun x y hxy =>
        Subtype.ext ((key y x).1 (MulAction.orbitRel_apply.1 hxy |> MulAction.mem_orbit_iff.1)).symm
    have hF : Function.Bijective F := by
      constructor
      · rintro ⟨x⟩ ⟨y⟩ hxy
        exact CuspOrbit.mk_eq_mk_iff.2 ((key y x).2 (congrArg Subtype.val hxy).symm)
      · rintro ⟨_, c, rfl⟩
        exact ⟨CuspOrbit.mk c.1, rfl⟩
    rw [Nat.card_congr (Equiv.ofBijective F hF), Nat.card_coe_set_eq, hrange]
    exact hS.2.2.2

end Surface
