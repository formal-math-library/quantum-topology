/-
Diffeomorphisms of a surface that keep its arcs, up to a motion of the boundary.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.Components
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Straighten
import Canon.Lemmas.Topology.SquarePath

/-!
# Diffeomorphisms that keep the arcs of a surface

Let `φ` be a diffeomorphism of a compact oriented surface all of whose components have boundary. If
every path between boundary points is moved to its image by a homotopy whose ends follow one motion
of the boundary, then `φ` is isotopic to the identity. If `φ` and the motion fix half discs about
boundary points, so does the isotopy.

## Main results

* `StatementNotions.OpenModuli.mem_isotopyGroup_of_motion`.
-/

open Set Function Topology Filter Manifold
open StableMappingClass StableMappingClass.EarleEells
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- **Squeezing.** A diffeomorphism that fixes half discs, and is isotopic to the identity relative
to a neighbourhood of their centres, is isotopic to it relative to the half discs. -/
theorem IsSqueezable.mem_isotopyGroup {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {K X : Set S} (hKX : IsSqueezable K X)
    {φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S} (hK : ∀ x ∈ K, φ x = x) {U : Set S} (hU : IsOpen U) (hXU : X ⊆ U)
    (h : φ.toEquiv ∈ isotopyGroup (𝓡∂ 2) U) : φ.toEquiv ∈ isotopyGroup (𝓡∂ 2) K := by
  obtain ⟨ψ, hψ0, hψK, hψ1⟩ := hKX.exists_move U hU hXU
  obtain ⟨F, hF0, hF1, hFU⟩ := h
  have hK' : ∀ x ∈ K, φ.symm x = x := fun x hx => by
    conv_lhs => rw [← hK x hx, φ.symm_apply_apply]
  -- the conjugate by the end of the squeezing fixes the half discs on its way
  set a : Equiv.Perm S := ((member ψ 1).toEquiv⁻¹ * φ.toEquiv * (member ψ 1).toEquiv)
  have ha : a ∈ isotopyGroup (𝓡∂ 2) K := by
    refine ⟨conj ψ 1 F, fun x => ?_, fun x => ?_, fun t x hx => ?_⟩ <;> rw [conj_toFun]
    · rw [hF0, ψ.left_inv]
    · rw [hF1]
      rfl
    · rw [hFU t _ (hψ1 x hx), ψ.left_inv]
  -- and the conjugates on the way differ from the diffeomorphism by ones that fix them
  have hb : a * φ.toEquiv⁻¹ ∈ isotopyGroup (𝓡∂ 2) K := by
    set ψ' : Move (𝓡∂ 2) ℝ S := ψ.comap Real.smoothTransition Real.smoothTransition.contDiff
    have hval : ∀ s x, (((ψ'.symm.mul (constMove ℝ φ)).mul ψ').mul (constMove ℝ φ).symm).toFun
        (s, x) = ψ.invFun (Real.smoothTransition s,
          φ (ψ.toFun (Real.smoothTransition s, φ.symm x))) := fun _ _ => rfl
    refine ⟨((ψ'.symm.mul (constMove ℝ φ)).mul ψ').mul (constMove ℝ φ).symm, fun x => ?_,
      fun x => ?_, fun s x hx => ?_⟩ <;> rw [hval]
    · rw [Real.smoothTransition.zero, hψ0, φ.apply_symm_apply, invFun_eq_of_toFun_eq ψ (hψ0 x)]
    · rw [Real.smoothTransition.one]
      rfl
    · rw [hK' x hx, hK _ (hψK _ ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
        x hx), ψ.left_inv]
  have h1 := mul_mem (inv_mem hb) ha
  rwa [mul_inv_rev, inv_inv, inv_mul_cancel_right] at h1

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- If the motion of the boundary is undone near the boundary, what is left keeps the paths between
boundary points. -/
theorem keepsPaths_of_motion {φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S} {N : Move (𝓡∂ 2) ℝ S}
    {h : I × (𝓡∂ 2).boundary S → S}
    (hpath : ∀ (x y : (𝓡∂ 2).boundary S) (p : Path (x : S) y), ∃ H : C(I × I, S),
      (∀ u, H (0, u) = p u) ∧ (∀ u, H (1, u) = φ (p u)) ∧ (∀ t, H (t, 0) = h (t, x)) ∧
        ∀ t, H (t, 1) = h (t, y))
    (hN0 : ∀ x, N.toFun (0, x) = x)
    (hN : ∀ b : (𝓡∂ 2).boundary S, ∃ G : C(I × I, S),
      (∀ t : I, G (0, t) = N.toFun (t, h (t, b))) ∧ (∀ t, G (1, t) = b) ∧
        ∀ s, G (s, 0) = b ∧ G (s, 1) = b) :
    KeepsPaths (φ.trans (member N 1)).toHomeomorph := by
  -- the tracks of the boundary points are null-homotopic
  have hloop : ∀ b : (𝓡∂ 2).boundary S, ∃ p : Path (b : S) b,
      (∀ t : I, N.toFun (t, h (t, b)) = p t) ∧ p.Homotopic (Path.refl _) := fun b => by
    obtain ⟨G, hG0, hG1, hGe⟩ := hN b
    refine ⟨⟨⟨fun t => G (0, t), G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      (hGe 0).1, (hGe 0).2⟩, fun t => (hG0 t).symm,
      ⟨⟨⟨G, fun _ => rfl, hG1⟩, fun s t ht => ?_⟩⟩⟩
    rcases ht with rfl | rfl
    · exact (hGe s).1.trans (hGe 0).1.symm
    · exact (hGe s).2.trans (hGe 0).2.symm
  intro x hx y hy hφx hφy P
  induction P using Path.Homotopic.Quotient.ind with | mk p => ?_
  obtain ⟨H, hH0, hH1, hHx, hHy⟩ := hpath ⟨x, hx⟩ ⟨y, hy⟩ p
  obtain ⟨a, ha, ha'⟩ := hloop ⟨x, hx⟩
  obtain ⟨b, hb, hb'⟩ := hloop ⟨y, hy⟩
  let L : C(I × I, S) := ⟨fun w => N.toFun (w.1, H w), N.contMDiff_toFun.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk H.continuous)⟩
  have hsq := Path.Homotopic.of_square_edges L (left := p) (top := b) (bottom := a)
    (right := (p.map (φ.trans (member N 1)).continuous).cast hφx.symm hφy.symm)
    (fun u => (hN0 _).trans (hH0 u)) (fun t => (congrArg (fun z => N.toFun (t, z)) (hHy t)).trans
      (hb t)) (fun t => (congrArg (fun z => N.toFun (t, z)) (hHx t)).trans (ha t))
    fun u => congrArg (fun z => N.toFun (1, z)) (hH1 u)
  refine Path.Homotopic.Quotient.eq.2 ?_
  exact ((Path.Homotopic.refl_trans _).symm.trans ((ha'.symm.hcomp (.refl _)).trans
    (hsq.symm.trans ((Path.Homotopic.hcomp (.refl _) hb').trans (Path.Homotopic.trans_refl _)))))

variable [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [T2Space S]

/-- **Diffeomorphisms that keep the arcs of a surface, up to a motion of the boundary, are isotopic
to the identity.** -/
theorem mem_isotopyGroup_of_motion (o : Manifold.Orientation (𝓡∂ 2) S)
    (hb : ∀ x : S, (connectedComponent x ∩ (𝓡∂ 2).boundary S).Nonempty) {K X : Set S}
    (hKX : IsSqueezable K X) (hX : X ⊆ (𝓡∂ 2).boundary S) {φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S}
    (hφK : ∀ x ∈ K, φ x = x) {h : I × (𝓡∂ 2).boundary S → (𝓡∂ 2).boundary S} (hh : Continuous h)
    (h0 : ∀ x, h (0, x) = x) (h1 : ∀ x, (h (1, x) : S) = φ x)
    (hhK : ∀ t (x : (𝓡∂ 2).boundary S), (x : S) ∈ K → h (t, x) = x)
    (hpath : ∀ (x y : (𝓡∂ 2).boundary S) (p : Path (x : S) y), ∃ H : C(I × I, S),
      (∀ u, H (0, u) = p u) ∧ (∀ u, H (1, u) = φ (p u)) ∧ (∀ t, H (t, 0) = h (t, x)) ∧
        ∀ t, H (t, 1) = h (t, y)) : φ.toEquiv ∈ isotopyGroup (𝓡∂ 2) K := by
  obtain ⟨N, hN0, hN1, hNG, -, hNX⟩ := exists_straightening o φ hh h0 h1
  obtain ⟨W, hW, hbW, F, hF0, hF1, hFW⟩ :=
    (keepsPaths_of_motion (h := fun w => (h w : S)) hpath hN0 hNG).exists_mem_isotopyGroup o hb hN1
  refine hKX.mem_isotopyGroup hφK (U := interior {x | ∀ s, N.toFun (s, x) = x} ∩ W)
    (isOpen_interior.inter hW) (fun x hx => ⟨mem_interior_iff_mem_nhds.2 (hNX x (hX hx) ?_),
      hbW (hX hx)⟩) ⟨N.symm.mul F, fun x => ?_, fun x => ?_, fun t x hx => ?_⟩
  · filter_upwards [hKX.mem_nhds x hx] with z hz
    exact ⟨hφK z hz, fun hzb t => hhK t ⟨z, hzb⟩ hz⟩
  · show N.invFun (0, F.toFun (0, x)) = x
    rw [hF0, invFun_eq_of_toFun_eq N (hN0 x)]
  · show N.invFun (1, F.toFun (1, x)) = φ x
    rw [hF1]
    exact N.left_inv 1 (φ x)
  · show N.invFun (t, F.toFun (t, x)) = x
    rw [hFW t x hx.2, invFun_eq_of_toFun_eq N (interior_subset hx.1 t)]

end StatementNotions.OpenModuli
