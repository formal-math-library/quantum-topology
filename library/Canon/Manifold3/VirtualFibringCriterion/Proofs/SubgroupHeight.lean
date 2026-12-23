/-
Heights of characters of subgroups of finite index on the universal covering of a 3-manifold.
-/
import Canon.Bridge.Proofs.Manifold3.VirtualFibring.Height
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.Covering.CoveringFactor
import Canon.Lemmas.Manifold3.VirtualFibring.Cover

/-!
# Heights of characters of subgroups

A non-trivial integral character of a normal subgroup `N` of finite index of the fundamental group
of a compact 3-manifold is a class of the covering manifold of `N`, and a height of it on the
simply connected covering moves by the character along the loops in `N`.

* `IsCoveringMap.monodromy_map_comp`: monodromy through an intermediate covering.
* `Manifold3.exists_height_of_subgroup`: the height.
-/

open Canon
open scoped Manifold ContDiff Topology

/-- Monodromy through an intermediate covering. -/
theorem IsCoveringMap.monodromy_map_comp {E Y X : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    [TopologicalSpace X] {p : E → X} {q : E → Y} {g : C(Y, X)} (hp : IsCoveringMap p)
    (hq : IsCoveringMap q) (hgq : ∀ e, g (q e) = p e) {y y' : Y}
    (R : Path.Homotopic.Quotient y y') (e : q ⁻¹' {y}) :
    (hp.monodromy (R.map g) ⟨e, (hgq e).symm.trans (congrArg g e.2)⟩).1 = (hq.monodromy R e).1 := by
  induction R using Path.Homotopic.Quotient.ind with | mk r =>
  have h0 : (r : C(unitInterval, Y)) 0 = q e := by simpa using e.2.symm
  rw [← Path.Homotopic.Quotient.mk_map, hp.monodromy_mk_eq_of_lift (r.map g.continuous)
    ⟨e, (hgq e).symm.trans (congrArg g e.2)⟩ (Γ := hq.liftPath r e h0)
    (hq.liftPath r e h0).continuous (fun t => ?_) (hq.liftPath_zero ..),
    hq.monodromy_mk_eq_of_lift r e (Γ := hq.liftPath r e h0) (hq.liftPath r e h0).continuous
      (congr_fun (hq.liftPath_lifts r e h0)) (hq.liftPath_zero ..)]
  exact (hgq _).symm.trans (congrArg g (congr_fun (hq.liftPath_lifts r e h0) t))

namespace Manifold3

/-- **Heights of characters of subgroups of finite index.** -/
theorem exists_height_of_subgroup {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M}
    (N : Subgroup (FundamentalGroup M x₀)) [N.Normal] [N.FiniteIndex]
    {χ : N →* Multiplicative ℤ} (hχ : χ ≠ 1)
    {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    {p : E → M} (hp : IsCoveringMap p) {e₀ : E} (he₀ : p e₀ = x₀) :
    ∃ h : C(E, ℝ),
      (∀ (n : N) (x : M) (Q : Path.Homotopic.Quotient x₀ x),
        h (hp.monodromy ((FundamentalGroup.toPath (n : FundamentalGroup M x₀)).trans Q)
            ⟨e₀, he₀⟩).1 = ((χ n).toAdd : ℝ) + h (hp.monodromy Q ⟨e₀, he₀⟩).1) ∧
      ∀ (R : ℝ) (z : singularChains E 1), z ∈ chainsWithin {e | R ≤ h e} 1 →
        (∃ w, singularBoundary E 1 w = z) →
        ∃ w ∈ chainsWithin {e | R - 2 < h e} 2, singularBoundary E 1 w = z := by
  obtain ⟨M', _, _, _, g, y, hy, _, _, _, _, hg, -, -, -, hrange, hinj⟩ :=
    exists_finite_cover_of_normal x₀ N
  have : LocallyPathConnectedSpace M' :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M'
  obtain ⟨q, ⟨hq0, hqp⟩, -⟩ :=
    hg.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ e₀ y (hy.trans he₀.symm)
  have hgq : ∀ e, g (q e) = p e := congr_fun hqp
  have hq : IsCoveringMap q := hp.of_comp_eq hg q.continuous hqp
  let e : FundamentalGroup M' y ≃* N :=
    (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)
  have hφ : χ.comp e.toMonoidHom ≠ 1 := fun h0 => hχ (MonoidHom.ext fun n => by
    simpa using DFunLike.congr_fun h0 (e.symm n))
  obtain ⟨h, hequiv, hhigh⟩ := exists_height hφ hq (e₀ := e₀) hq0
  refine ⟨h, fun n x Q => ?_, hhigh⟩
  induction Q using Path.Homotopic.Quotient.ind with | mk δ =>
  -- the class of `n` and the path lifted to the covering manifold
  set m := e.symm n with hm
  have hn : (n : FundamentalGroup M x₀) = FundamentalGroup.mapOfEq g hy m := by
    rw [show n = e m from (e.apply_symm_apply n).symm]
    rfl
  set y' := hg.monodromy (Path.Homotopic.Quotient.mk δ) ⟨y, hy⟩
  set Q' := hg.liftPathQuotient (Path.Homotopic.Quotient.mk δ) ⟨y, hy⟩
  have hQ : Q'.map g = (Path.Homotopic.Quotient.mk δ).cast hy y'.2 :=
    hg.map_liftPathQuotient _ _
  have key : ∀ R : Path.Homotopic.Quotient y (y' : M'),
      (hq.monodromy R ⟨e₀, hq0⟩).1 =
        (hp.monodromy ((R.map g).cast hy.symm y'.2.symm) ⟨e₀, he₀⟩).1 := fun R => by
    rw [hp.monodromy_cast]
    exact (hp.monodromy_map_comp hq hgq R ⟨e₀, hq0⟩).symm
  have htr : ∀ {a b c : M'} (A : Path.Homotopic.Quotient a b) (B : Path.Homotopic.Quotient b c),
      (A.trans B).map g = (A.map g).trans (B.map g) := fun A B => by
    induction A using Path.Homotopic.Quotient.ind with | mk a =>
    induction B using Path.Homotopic.Quotient.ind with | mk b =>
    simp [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_trans, Path.map_trans]
  have h1 := hequiv m _ Q'
  rw [key, key, htr, hQ, show χ.comp e.toMonoidHom m = χ n by
    simp [m]] at h1
  rw [hn, FundamentalGroup.mapOfEq_apply]
  have hx : g y'.1 = x := y'.2
  have hends : ∀ {a : M} (h₁ : a = x₀) {b : M} (h₂ : b = x) (A : Path.Homotopic.Quotient a a)
      (B : Path.Homotopic.Quotient x₀ x),
      (A.trans (B.cast h₁ h₂)).cast h₁.symm h₂.symm = (A.cast h₁.symm h₁.symm).trans B := by
    intro a h₁ b h₂ A B
    subst h₁ h₂
    simp
  erw [hends hy hx, Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl] at h1
  exact h1

end Manifold3
