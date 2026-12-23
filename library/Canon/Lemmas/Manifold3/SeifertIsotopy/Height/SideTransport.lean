/-
Loops of a level that generate the group of a side, in general terms.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.UnionGeneration
import Canon.Lemmas.Topology.CircleHasTurns
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Carrying loops from a level into a side

A family of loops of a level that is homotopic in a side to a family in a piece of the side gives,
carried along the homotopy, loops of the piece in the image of the group of the level. In a piece
whose group the turns of a map to the circle read faithfully, two loops with coprime turns are
enough to give every loop.

## Main results

* `Manifold3.mulEquivOfPath_symm_map_mem_range`: carrying along a homotopy.
* `Manifold3.mulEquivOfPath_symm_map_mem_of_homotopic`: moving the point in the piece.
* `Manifold3.surjective_map_of_turns`: coprime turns generate.
* `Manifold3.homotopic_of_forall_eq_map`: paths through a simply connected space.
* `Manifold3.eq_top_of_isOpen_union_side`: a side covered by two open sets.
* `Manifold3.eq_top_of_forall_monoidHom`: a subgroup on which homomorphisms are determined.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology FundamentalGroup
open scoped unitInterval Real

noncomputable section

namespace Manifold3

/-- A subgroup on which every homomorphism of the group is determined is the whole group. -/
theorem eq_top_of_forall_monoidHom.{u} {G : Type u} [Group G] (S : Subgroup G)
    (h : ∀ (K : Type u) [Group K] (f g : G →* K), (∀ x ∈ S, f x = g x) → f = g) : S = ⊤ := by
  have : CategoryTheory.Epi (GrpCat.ofHom S.subtype) := ⟨fun {Z} a b hab =>
    GrpCat.hom_ext (h Z a.hom b.hom fun x hx =>
      DFunLike.congr_fun (congrArg GrpCat.Hom.hom hab) (⟨x, hx⟩ : S))⟩
  exact eq_top_iff.2 fun x _ => by
    obtain ⟨y, rfl⟩ := (GrpCat.epi_iff_surjective _).1 this x
    exact y.2

variable {X T L P : Type*} [TopologicalSpace X] [TopologicalSpace T] [TopologicalSpace L]
  [TopologicalSpace P]

/-- **Carrying along a homotopy.** If the family `ι ∘ u` of points of a level is homotopic in `X`
to the family `j ∘ v` of points of a piece, and `v` is onto on groups, then the group of the piece,
carried back along the track of the base point, comes from the level. -/
theorem mulEquivOfPath_symm_map_mem_range {u : C(T, L)} {v : C(T, P)} {ι : C(L, X)} {j : C(P, X)}
    (F : (ι.comp u).Homotopy (j.comp v)) {t : T} {d : L} (hd : u t = d)
    (hv : Surjective (FundamentalGroup.map v t)) (g : FundamentalGroup P (v t)) :
    fundamentalGroupMulEquivOfPath ((F.evalAt t).cast (congrArg ι hd.symm) rfl).symm
        (FundamentalGroup.map j (v t) g) ∈ (FundamentalGroup.map ι d).range := by
  subst hd
  obtain ⟨q, rfl⟩ := hv g
  refine ⟨FundamentalGroup.map u t q, ?_⟩
  rw [← map_comp_apply, ← map_comp_apply, map_eq_mulEquivOfPath_evalAt F t q]
  exact (fundamentalGroupMulEquivOfPath_symm_apply _ _).symm

/-- **Moving the point in the piece.** Whether the group of the piece, carried back along a path,
lies in a subgroup does not change when the path is continued in the piece. -/
theorem mulEquivOfPath_symm_map_mem_of_homotopic {j : C(P, X)} {d : X}
    {H : Subgroup (FundamentalGroup X d)} {x y : P} {τ : Path d (j x)}
    (hx : ∀ g, fundamentalGroupMulEquivOfPath τ.symm (FundamentalGroup.map j x g) ∈ H)
    (q : Path x y) {τ' : Path d (j y)} (h : τ'.Homotopic (τ.trans (q.map j.continuous)))
    (g : FundamentalGroup P y) :
    fundamentalGroupMulEquivOfPath τ'.symm (FundamentalGroup.map j y g) ∈ H := by
  rw [fundamentalGroupMulEquivOfPath_congr h.symm₂, Path.trans_symm,
    fundamentalGroupMulEquivOfPath_trans]
  have : fundamentalGroupMulEquivOfPath (q.map j.continuous).symm (FundamentalGroup.map j y g) =
      FundamentalGroup.map j x (fundamentalGroupMulEquivOfPath q.symm g) := by
    rw [map_fundamentalGroupMulEquivOfPath j q.symm g]
    rfl
  rw [this]
  exact hx _

/-- Two paths that run through a simply connected space with the same ends are homotopic. -/
theorem homotopic_of_forall_eq_map {K : Type*} [TopologicalSpace K] [SimplyConnectedSpace K]
    (Z : C(K, X)) {a b : X} {p q : Path a b} {x y : K} (p' q' : Path x y)
    (hp : ∀ s, p s = Z (p' s)) (hq : ∀ s, q s = Z (q' s)) : p.Homotopic q := by
  obtain rfl : a = Z x := by simpa using hp 0
  obtain rfl : b = Z y := by simpa using hp 1
  rw [show p = p'.map Z.continuous from Path.ext (funext hp),
    show q = q'.map Z.continuous from Path.ext (funext hq)]
  exact (SimplyConnectedSpace.paths_homotopic p' q').map Z

/-- **A side covered by two open sets.** A subgroup of the group of a side that contains the images
of two open sets covering an open side with the group of the side is the whole group. -/
theorem eq_top_of_isOpen_union_side {O A U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = O) (hUc : IsPathConnected U) (hVc : IsPathConnected V)
    (hW : IsPathConnected (U ∩ V)) {w : X} (hwU : w ∈ U) (hwV : w ∈ V) (hUA : U ⊆ A) (hVA : V ⊆ A)
    (hOA : O ⊆ A) (hsurj : Surjective (FundamentalGroup.map (ContinuousMap.inclusion hOA)
      ⟨w, hUV ▸ Or.inl hwU⟩))
    (S : Subgroup (FundamentalGroup A ⟨w, hUA hwU⟩))
    (hSU : ∀ g, FundamentalGroup.map (ContinuousMap.inclusion hUA) ⟨w, hwU⟩ g ∈ S)
    (hSV : ∀ g, FundamentalGroup.map (ContinuousMap.inclusion hVA) ⟨w, hwV⟩ g ∈ S) : S = ⊤ := by
  subst hUV
  set f := FundamentalGroup.map (ContinuousMap.inclusion hOA)
    (⟨w, Or.inl hwU⟩ : ↥(U ∪ V))
  have hval : ∀ {W : Set X}, W ⊆ U ∪ V → IsPathConnected W →
      IsPathConnected (Subtype.val ⁻¹' W : Set ↥(U ∪ V)) := fun {W} hW' h => by
    rw [IsEmbedding.subtypeVal.isPathConnected_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 hW']
    exact h
  have htop : S.comap f = ⊤ := by
    refine FundamentalGroup.eq_top_of_isOpen_union (U := Subtype.val ⁻¹' U)
      (V := Subtype.val ⁻¹' V) (hU.preimage continuous_subtype_val)
      (hV.preimage continuous_subtype_val) (eq_univ_of_forall fun x => x.2)
      (hval subset_union_left hUc) (hval subset_union_right hVc)
      (hval (inter_subset_left.trans subset_union_left) hW) ⟨hwU, hwV⟩ _ (fun q hq => ?_)
      fun q hq => ?_
    · exact hSU (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ⟨⟨fun s => (⟨(q s).1, hq s⟩ : U), (continuous_subtype_val.comp q.continuous).subtype_mk _⟩,
          Subtype.ext (by simp), Subtype.ext (by simp)⟩))
    · exact hSV (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ⟨⟨fun s => (⟨(q s).1, hq s⟩ : V), (continuous_subtype_val.comp q.continuous).subtype_mk _⟩,
          Subtype.ext (by simp), Subtype.ext (by simp)⟩))
  exact eq_top_iff.2 fun g _ => by
    obtain ⟨g', rfl⟩ := hsurj g
    exact Subgroup.mem_comap.1 (htop.symm ▸ Subgroup.mem_top g')

/-- The turns of a map to the circle on a carried loop are those of the loop. -/
theorem fundamentalGroupEquiv_map_carried {W : C(T, Circle)} (γ : C(Circle, T)) {n : ℤ}
    (hn : Circle.HasTurns (fun τ => W (γ (Circle.exp (2 * π * τ)))) n) {t : T}
    (r : Path (γ 1) t) :
    Circle.fundamentalGroupEquiv (W t) (FundamentalGroup.map W t
      (fundamentalGroupMulEquivOfPath r (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (circleLoop γ))))) = Multiplicative.ofAdd n := by
  rw [map_fundamentalGroupMulEquivOfPath, Circle.fundamentalGroupEquiv_mulEquivOfPath]
  exact hn.fundamentalGroupEquiv_eq ((circleLoop γ).map W.continuous) fun s => rfl

/-- **Coprime turns generate.** In a path connected piece whose group the turns of `W` read
faithfully, a family with two loops of coprime turns is onto on groups. -/
theorem surjective_map_of_turns [PathConnectedSpace T] [PathConnectedSpace P] {W : C(P, Circle)}
    {e : P} (hW : Bijective (FundamentalGroup.map W e)) (v : C(T, P)) {γ γ' : C(Circle, T)}
    {a b : ℤ} (hab : IsCoprime a b)
    (ha : Circle.HasTurns (fun τ => W (v (γ (Circle.exp (2 * π * τ))))) a)
    (hb : Circle.HasTurns (fun τ => W (v (γ' (Circle.exp (2 * π * τ))))) b) (t : T) :
    Surjective (FundamentalGroup.map v t) := by
  let Ψ : FundamentalGroup P (v t) →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv (W (v t))).toMonoidHom.comp (FundamentalGroup.map W (v t))
  have hΨ : Injective Ψ := by
    intro g g' h
    let r : Path e (v t) := PathConnectedSpace.somePath _ _
    obtain ⟨g, rfl⟩ := (fundamentalGroupMulEquivOfPath r).surjective g
    obtain ⟨g', rfl⟩ := (fundamentalGroupMulEquivOfPath r).surjective g'
    have h' := (Circle.fundamentalGroupEquiv (W (v t))).injective h
    rw [map_fundamentalGroupMulEquivOfPath, map_fundamentalGroupMulEquivOfPath] at h'
    exact congrArg _ (hW.1 ((fundamentalGroupMulEquivOfPath _).injective h'))
  let g₁ : FundamentalGroup T t := fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath _ t)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (circleLoop γ)))
  let g₂ : FundamentalGroup T t := fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath _ t)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (circleLoop γ')))
  have h₁ : Ψ (FundamentalGroup.map v t g₁) = Multiplicative.ofAdd a := by
    show Circle.fundamentalGroupEquiv _ (FundamentalGroup.map W (v t) _) = _
    rw [← map_comp_apply]
    exact fundamentalGroupEquiv_map_carried (W := W.comp v) γ ha _
  have h₂ : Ψ (FundamentalGroup.map v t g₂) = Multiplicative.ofAdd b := by
    show Circle.fundamentalGroupEquiv _ (FundamentalGroup.map W (v t) _) = _
    rw [← map_comp_apply]
    exact fundamentalGroupEquiv_map_carried (W := W.comp v) γ' hb _
  intro g
  obtain ⟨x, y, hxy⟩ := hab
  set n : ℤ := Multiplicative.toAdd (Ψ g)
  refine ⟨g₁ ^ (n * x) * g₂ ^ (n * y), hΨ (Multiplicative.toAdd.injective ?_)⟩
  simp only [map_mul, map_zpow, h₁, h₂, toAdd_mul, toAdd_zpow, toAdd_ofAdd, smul_eq_mul]
  linear_combination n * hxy

end Manifold3

end
