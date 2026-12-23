/-
Paths to the branch points compared with their images under the deck transformation.
-/
import Canon.Lemmas.Surface.BirmanHilden.Deck
import Canon.Lemmas.FundamentalGroup.PathClassCancel
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Mirrored paths

For a path `δ` from a base point `a` of the double covering to a fixed point of the deck
transformation `κ`, the path `δ` followed by the reverse of its image ends at `κ a`; we read it in
the orbifold group of the sphere.  It gives an involution in the class of the marked point below
the end of `δ`.  So a path between fixed points that is homotopic to its image is a loop, and it
is null-homotopic over `∞`.

## Main definitions

* `Path.Homotopic.Quotient.halfLoop`: the path followed by the reverse of its image.

## Main results

* `Surface.BirmanHilden.exists_mirrorHom`: mirrored paths in the orbifold group.
* `Surface.BirmanHilden.exists_halfLoop_meridian`: their values at the branch points.
* `Surface.BirmanHilden.eq_and_mk_eq_refl_of_symmetric`: symmetric paths between branch points.
-/

open OnePoint Set Topology unitInterval
open BranchedCover InvolutionProduct

noncomputable section

namespace Path.Homotopic.Quotient

variable {X : Type*} [TopologicalSpace X] (κ : C(X, X)) {a b x y : X}

/-- A path class to a fixed point, followed by the reverse of its image. -/
def halfLoop (hx : κ x = x) (δ : Path.Homotopic.Quotient a x) :
    Path.Homotopic.Quotient a (κ a) :=
  δ.trans ((δ.map κ).cast rfl hx.symm).symm

/-- Going first along another path. -/
theorem halfLoop_trans (hx : κ x = x) (δ : Path.Homotopic.Quotient a b)
    (r : Path.Homotopic.Quotient b x) :
    halfLoop κ hx (δ.trans r) = δ.trans ((halfLoop κ hx r).trans (δ.map κ).symm) := by
  induction δ using Path.Homotopic.Quotient.ind with | mk δ =>
  induction r using Path.Homotopic.Quotient.ind with | mk r =>
  have h : ((δ.trans r).map κ.continuous).cast rfl hx.symm =
      (δ.map κ.continuous).trans ((r.map κ.continuous).cast rfl hx.symm) := by
    ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs <;> rfl
  simp only [halfLoop, ← mk_trans, ← mk_map, ← mk_cast, ← mk_symm]
  rw [h, Path.trans_symm]
  simp only [mk_trans, trans_assoc]

/-- Going on along a path that is homotopic to its image changes nothing. -/
theorem halfLoop_trans_of_symmetric (hx : κ x = x) (hy : κ y = y)
    (δ : Path.Homotopic.Quotient a x) (τ : Path.Homotopic.Quotient x y)
    (hτ : (τ.map κ).cast hx.symm hy.symm = τ) :
    halfLoop κ hy (δ.trans τ) = halfLoop κ hx δ := by
  induction δ using Path.Homotopic.Quotient.ind with | mk δ =>
  induction τ using Path.Homotopic.Quotient.ind with | mk τ =>
  have h : ((δ.trans τ).map κ.continuous).cast rfl hy.symm =
      ((δ.map κ.continuous).cast rfl hx.symm).trans
        ((τ.map κ.continuous).cast hx.symm hy.symm) := by
    ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs <;> rfl
  simp only [← mk_map, ← mk_cast] at hτ
  simp only [halfLoop, ← mk_trans, ← mk_map, ← mk_cast, ← mk_symm]
  rw [h, Path.trans_symm]
  simp only [mk_trans, mk_symm, hτ, trans_assoc, trans_symm_trans]

end Path.Homotopic.Quotient

namespace Surface.BirmanHilden

variable {n : ℕ} {S : Type*} [TopologicalSpace S] {q : S → OnePoint ℂ}

/-- The part over the unmarked points of the surface is path connected. -/
theorem IsBranchedOver.pathConnectedSpace (hq : IsBranchedOver n q) :
    PathConnectedSpace ↥(q ⁻¹' (branchSet n)ᶜ) := by
  have := pathConnectedSpace_over (p := Prod.map q (id : ℝ → ℝ)) hq
  have h : ∀ y : S × ℝ, y ∈ Prod.map q (id : ℝ → ℝ) ⁻¹' (lineBranch n)ᶜ ↔
      y.1 ∈ q ⁻¹' (branchSet n)ᶜ := fun y => by simp [lineBranch]
  exact (Function.LeftInverse.surjective (g := levelZero h) (f := lineProj h)
    fun _ => Subtype.ext rfl).pathConnectedSpace (lineProj h).continuous

variable (κ : C(S, S))

/-- **Mirrored paths in the orbifold group.** -/
theorem exists_mirrorHom (hn : 1 ≤ n) (hq : IsBranchedOver n q) (hκ : ∀ x, q (κ x) = q x)
    (a : ↥(q ⁻¹' (branchSet n)ᶜ))
    {φ : FundamentalGroup (Compl n) ((branchSet n)ᶜ.restrictPreimage q a) ≃* FreeGroup (Fin n)}
    (hφ : IsFreeBasis φ) :
    ∃ (Θ : FundamentalGroup S (a : S) →* SphereOrbifold n)
      (Ψ : Path.Homotopic.Quotient (a : S) (κ a) → SphereOrbifold n),
      Function.Injective Θ ∧ Θ.range = SphereOrbifold.parity.ker ∧
      (∀ (l : Path.Homotopic.Quotient (a : S) a) (D : Path.Homotopic.Quotient (a : S) (κ a)),
        Ψ (l.trans (D.trans (l.map κ).symm)) = (Θ l)⁻¹ * Ψ D * Θ l) ∧
      ∀ (D : Path (a : S) (κ a)), (∀ t, q (D t) ∉ branchSet n) →
        ∀ (ν : Path ((branchSet n)ᶜ.restrictPreimage q a) ((branchSet n)ᶜ.restrictPreimage q a)),
          (∀ t, (ν t : OnePoint ℂ) = q (D t)) →
            Ψ (Path.Homotopic.Quotient.mk D) = SphereOrbifold.mk (fold (φ
              (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ν)))) := by
  obtain ⟨Θ, hinj, hrange, hsurj, -, -, hΘ⟩ := exists_orbifoldHom hn hq a hφ
  have hE := hq.pathConnectedSpace
  have hmem : κ (a : S) ∈ q ⁻¹' (branchSet n)ᶜ := by
    rw [mem_preimage, hκ]
    exact a.2
  let e : Path a ⟨κ a, hmem⟩ := PathConnectedSpace.somePath _ _
  let X : Path ((branchSet n)ᶜ.restrictPreimage q a) ((branchSet n)ᶜ.restrictPreimage q a) →
      SphereOrbifold n := fun l => SphereOrbifold.mk (fold (φ
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))))
  let qe : Path ((branchSet n)ᶜ.restrictPreimage q a) ((branchSet n)ᶜ.restrictPreimage q a) :=
    (e.map hq.continuous).cast rfl (Subtype.ext (hκ a).symm)
  let e' : Path (a : S) (κ a) := e.map continuous_subtype_val
  have hXtrans : ∀ l l', X (l.trans l') = X l' * X l := fun l l' => by
    simp only [X, ← map_mul]
    rfl
  have hXsymm : ∀ l, X l.symm = (X l)⁻¹ := fun l => by
    simp only [X, ← map_inv]
    rfl
  -- the value on a loop of the unbranched part
  have hloop : ∀ (m : Path a a)
      (ν : Path ((branchSet n)ᶜ.restrictPreimage q a) ((branchSet n)ᶜ.restrictPreimage q a)),
      (∀ t, (ν t : OnePoint ℂ) = q (m t)) →
        Θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (m.map continuous_subtype_val))) = X ν := fun m ν hν => by
    refine (hΘ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m))).trans ?_
    have h : ν = m.map hq.continuous := Path.ext (funext fun t => Subtype.ext (hν t))
    rw [h]
    rfl
  -- the conjugation by the chosen path
  have hK : ∀ l : Path.Homotopic.Quotient (a : S) a,
      Θ ((Path.Homotopic.Quotient.mk e').trans
        ((l.map κ).trans (Path.Homotopic.Quotient.mk e').symm)) =
        (X qe)⁻¹ * Θ l * X qe := fun l => by
    obtain ⟨m, hm⟩ := hsurj l
    obtain ⟨m, rfl⟩ := Path.Homotopic.Quotient.mk_surjective m
    subst hm
    let κm : Path (⟨κ a, hmem⟩ : ↥(q ⁻¹' (branchSet n)ᶜ)) ⟨κ a, hmem⟩ :=
      { toFun := fun t => ⟨κ (m t), by rw [mem_preimage, hκ]; exact (m t).2⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp) }
    have h := hloop (e.trans (κm.trans e.symm))
      (qe.trans ((m.map hq.continuous).trans qe.symm)) fun t => by
        simp only [Path.trans_apply, Path.symm_apply, Function.comp_apply, qe, Path.cast_coe,
          Path.map_coe]
        split_ifs <;> first | rfl | exact (hκ _).symm
    rw [hXtrans, hXtrans, hXsymm, ← hloop m (m.map hq.continuous) fun _ => rfl,
      Path.map_trans, Path.map_trans, ← Path.map_symm] at h
    exact h
  refine ⟨Θ, fun D => X qe * Θ (D.trans (Path.Homotopic.Quotient.mk e').symm), hinj, hrange,
    fun l D => ?_, fun D hD ν hν => ?_⟩
  · have h1 : (l.trans (D.trans (l.map κ).symm)).trans (Path.Homotopic.Quotient.mk e').symm =
        l.trans ((D.trans (Path.Homotopic.Quotient.mk e').symm).trans
          ((Path.Homotopic.Quotient.mk e').trans
            ((l.symm.map κ).trans (Path.Homotopic.Quotient.mk e').symm))) := by
      have hs : l.symm.map κ = (l.map κ).symm := by
        induction l using Path.Homotopic.Quotient.ind with | mk l => rfl
      simp only [hs, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.symm_trans_trans]
    have h2 : ∀ A B : FundamentalGroup S (a : S), Θ (A.trans B) = Θ B * Θ A := fun A B =>
      map_mul Θ B A
    have h3 : Θ l.symm = (Θ l)⁻¹ := map_inv Θ (show FundamentalGroup S (a : S) from l)
    show X qe * Θ _ = _
    rw [h1, h2, h2, hK, h3]
    group
  · let DE : Path a ⟨κ a, hmem⟩ :=
      { toFun := fun t => ⟨D t, hD t⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext D.source
        target' := Subtype.ext D.target }
    have h := hloop (DE.trans e.symm) (ν.trans qe.symm) fun t => by
      simp only [Path.trans_apply, Path.symm_apply, Function.comp_apply, qe, Path.cast_coe,
        Path.map_coe]
      split_ifs <;> first | rfl | exact hν _
    rw [hXtrans, hXsymm, Path.map_trans, ← Path.map_symm] at h
    show X qe * Θ _ = X ν
    rw [← mul_inv_cancel_left (X qe) (X ν)]
    exact congrArg _ h

/-- A path to a branch point whose mirrored path goes once around the marked point below it. -/
theorem exists_halfLoop_meridian (hq : IsBranchedOver n q) (hκ : ∀ x, q (κ x) = q x)
    (hne : (κ : S → S) ≠ id) (a : ↥(q ⁻¹' (branchSet n)ᶜ))
    (c : FlatChart (OnePoint ℂ × ℝ) (lineBranch n)) :
    ∃ (x : S) (hx : κ x = x) (δ : Path (a : S) x) (D : Path (a : S) (κ a)) (b : Compl n)
      (μ : Path b b) (γ : Path b ((branchSet n)ᶜ.restrictPreimage q a))
      (ν : Path ((branchSet n)ᶜ.restrictPreimage q a) ((branchSet n)ᶜ.restrictPreimage q a)),
      (∀ z, z ∈ branchSet n → (∃ s, (z, s) ∈ c.source) → q x = z) ∧
      Path.Homotopic.Quotient.halfLoop κ hx (Path.Homotopic.Quotient.mk δ) =
        Path.Homotopic.Quotient.mk D ∧
      (∀ t, (μ t : OnePoint ℂ) = (c.meridian t : OnePoint ℂ × ℝ).1) ∧
      (∀ t, q (D t) ∉ branchSet n) ∧ (∀ t, (ν t : OnePoint ℂ) = q (D t)) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ν) =
        FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) := by
  obtain ⟨c', hs, hcomm⟩ := FlatChart.exists_lift hq c
  have hfix := hq.deck_apply_eq_self_iff κ.continuous hκ hne
  set G : C(ℂ × ℝ, S) := ⟨fun w => (c'.toHomeomorph.symm w : S × ℝ).1, by fun_prop⟩ with hG
  have hzero : ∀ w : ℂ × ℝ, q (G w) ∈ branchSet n ↔ w.1 = 0 := fun w => by
    have h := c'.mem_iff (c'.toHomeomorph.symm w)
    rw [Homeomorph.apply_symm_apply] at h
    rw [← h]
    exact ⟨fun h => ⟨h, mem_univ _⟩, And.left⟩
  -- the deck transformation is the half turn
  have hneg : ∀ w : ℂ × ℝ, κ (G w) = G (-w.1, w.2) := fun w => by
    obtain ⟨z, t⟩ := w
    set y : S × ℝ := (c'.toHomeomorph.symm (z, t) : S × ℝ) with hy
    set y' : S × ℝ := (κ y.1, y.2) with hy'
    have hpy : Prod.map q (id : ℝ → ℝ) y' = Prod.map q id y := Prod.ext (hκ _) rfl
    have hys : y ∈ c'.source := (c'.toHomeomorph.symm _).2
    have hs' : y' ∈ c'.source := by
      rw [hs, mem_preimage, hpy]
      rwa [hs] at hys
    have hcy := hcomm y hys ((Set.ext_iff.1 hs y).1 hys)
    have hcy' := hcomm y' hs' ((Set.ext_iff.1 hs y').1 hs')
    have he : (⟨Prod.map q (id : ℝ → ℝ) y', (Set.ext_iff.1 hs y').1 hs'⟩ : c.source) =
        ⟨Prod.map q id y, (Set.ext_iff.1 hs y).1 hys⟩ := Subtype.ext hpy
    rw [he, hcy, show (⟨y, hys⟩ : c'.source) = c'.toHomeomorph.symm (z, t) from Subtype.ext rfl,
      Homeomorph.apply_symm_apply] at hcy'
    obtain ⟨h1, h2⟩ := Prod.mk.inj hcy'
    have h4 : (c'.toHomeomorph ⟨y', hs'⟩) = (-z, t) := by
      rcases (sq_eq_sq_iff _ z).1 h1.symm with h3 | h3
      · have h5 : (⟨y', hs'⟩ : c'.source) = c'.toHomeomorph.symm (z, t) := by
          rw [← c'.toHomeomorph.symm_apply_apply ⟨y', hs'⟩]
          exact congrArg _ (Prod.ext h3.symm h2.symm)
        have hz : z = 0 := (hzero (z, t)).1 ((hfix _).1
          (congrArg (fun v : c'.source => (v : S × ℝ).1) h5))
        exact Prod.ext (h3.symm.trans (show z = -z by rw [hz, neg_zero])) h2.symm
      · exact Prod.ext (neg_eq_iff_eq_neg.2 h3).symm h2.symm
    show y'.1 = ((c'.toHomeomorph.symm (-z, t) : S × ℝ)).1
    rw [← h4, Homeomorph.symm_apply_apply]
  set x := G (0, 0) with hxdef
  have hxq : q x ∈ branchSet n := (hzero _).2 rfl
  have hx : κ x = x := by rw [hneg]; simp [x]
  let P₁ : Path ((1 : ℂ), (0 : ℝ)) (0, 0) :=
    { toFun := fun t => (((1 - (t : ℝ) : ℝ) : ℂ), 0)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let P₂ : Path ((-1 : ℂ), (0 : ℝ)) (0, 0) :=
    { toFun := fun t => (-((1 - (t : ℝ) : ℝ) : ℂ), 0)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let arc : Path ((1 : ℂ), (0 : ℝ)) (-1, 0) :=
    { toFun := fun t => (Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I), 0)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp [Complex.exp_pi_mul_I] }
  set y := G ((1 : ℂ), (0 : ℝ)) with hydef
  have hyq : y ∈ q ⁻¹' (branchSet n)ᶜ := fun h => one_ne_zero ((hzero _).1 h)
  have hE := hq.pathConnectedSpace
  let δ₀ : Path a (⟨y, hyq⟩ : ↥(q ⁻¹' (branchSet n)ᶜ)) := PathConnectedSpace.somePath _ _
  let δ₀' : Path (a : S) y := δ₀.map continuous_subtype_val
  let r : Path y x := P₁.map G.continuous
  let h : Path y (κ y) := (arc.map G.continuous).cast rfl (hneg _)
  let D : Path (a : S) (κ a) := δ₀'.trans (h.trans (δ₀'.map κ.continuous).symm)
  have hhr : Path.Homotopic.Quotient.halfLoop κ hx (Path.Homotopic.Quotient.mk r) =
      Path.Homotopic.Quotient.mk h := by
    have h0 : r.trans ((r.map κ.continuous).cast rfl hx.symm).symm =
        ((P₁.trans P₂.symm).map G.continuous).cast rfl (hneg _) := by
      ext t
      simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, Function.comp_apply,
        Path.symm_apply]
      split_ifs
      · rfl
      · exact hneg _
    simp only [Path.Homotopic.Quotient.halfLoop, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans]
    rw [h0, Path.Homotopic.Quotient.eq]
    exact ((SimplyConnectedSpace.paths_homotopic (P₁.trans P₂.symm) arc).map G).pathCast _ _
  have harc : ∀ t, q (h t) ∉ branchSet n := fun t hm =>
    Complex.exp_ne_zero _ ((hzero (arc t)).1 hm)
  have hD : ∀ t, q (D t) ∉ branchSet n := fun t => by
    simp only [D, Path.trans_apply, Path.symm_apply, Function.comp_apply]
    split_ifs
    · exact (δ₀ _).2
    · exact harc _
    · rw [Path.map_coe, Function.comp_apply, hκ]
      exact (δ₀ _).2
  set qE : ↥(q ⁻¹' (branchSet n)ᶜ) → Compl n := (branchSet n)ᶜ.restrictPreimage q with hqE
  let μ : Path (qE ⟨y, hyq⟩) (qE ⟨y, hyq⟩) :=
    { toFun := fun t => ⟨q (h t), harc t⟩
      continuous_toFun := (hq.continuous_fun.comp h.continuous).subtype_mk _
      source' := Subtype.ext (congrArg q h.source)
      target' := Subtype.ext ((congrArg q h.target).trans (hκ y)) }
  let γ : Path (qE ⟨y, hyq⟩) (qE a) := (δ₀.map hq.continuous).symm
  let ν : Path (qE a) (qE a) :=
    { toFun := fun t => ⟨q (D t), hD t⟩
      continuous_toFun := (hq.continuous_fun.comp D.continuous).subtype_mk _
      source' := Subtype.ext (congrArg q D.source)
      target' := Subtype.ext ((congrArg q D.target).trans (hκ a)) }
  refine ⟨x, hx, δ₀'.trans r, D, qE ⟨y, hyq⟩, μ, γ, ν, fun z hz ⟨s, hzs⟩ => ?_, ?_, fun t => ?_,
    hD, fun _ => rfl, ?_⟩
  · -- the axis of the chart stays over one marked point
    have hax : IsPreconnected (range fun u : ℝ => q (G (0, u))) :=
      isPreconnected_range (hq.continuous_fun.comp (G.continuous.comp (by fun_prop)))
    have hsub : (range fun u : ℝ => q (G (0, u))).Subsingleton := by
      by_contra hns
      exact ((finite_branchSet n).subset (range_subset_iff.2 fun u => (hzero _).2 rfl)).not_infinite
        (hax.infinite_of_nontrivial (Set.not_subsingleton_iff.1 hns))
    obtain ⟨⟨y₁, s₁⟩, hy₁, -⟩ := existsUnique_of_mem hq (b := (z, s)) ⟨hz, mem_univ _⟩
    have hy₁s : (y₁, s₁) ∈ c'.source := by
      rw [hs, mem_preimage, hy₁]
      exact hzs
    have hG1 : G (c'.toHomeomorph ⟨_, hy₁s⟩) = y₁ := by
      simp [G]
    have hz0 : (c'.toHomeomorph ⟨_, hy₁s⟩).1 = 0 := (hzero _).1 (by
      rw [hG1, show q y₁ = z from congrArg Prod.fst hy₁]; exact hz)
    refine Eq.trans (hsub ⟨0, rfl⟩ ⟨(c'.toHomeomorph ⟨_, hy₁s⟩).2, rfl⟩) ?_
    dsimp only
    rw [show ((0 : ℂ), (c'.toHomeomorph ⟨_, hy₁s⟩).2) = c'.toHomeomorph ⟨_, hy₁s⟩ from
      Prod.ext hz0.symm rfl, hG1]
    exact congrArg Prod.fst hy₁
  · rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.halfLoop_trans, hhr]
    rfl
  · have h1 := FlatChart.apply_circlePt_of_sq c c' hs hcomm (Real.pi * t)
    rw [show 2 * (Real.pi * (t : ℝ)) = 2 * Real.pi * t by ring] at h1
    exact congrArg Prod.fst h1
  · rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
    refine congrArg (Path.Homotopic.Quotient.mk) (?_ : ν = γ.symm.trans (μ.trans γ))
    ext t
    simp only [ν, γ, μ, D, δ₀', Path.trans_apply, Path.symm_apply, Function.comp_apply,
      Path.coe_mk', ContinuousMap.coe_mk]
    split_ifs <;> simp [hκ] <;> rfl

/-- The involution of a marked point, `none` standing for `∞`. -/
def markInvolution (n : ℕ) (j : Option (Fin n)) : SphereOrbifold n :=
  SphereOrbifold.mk (fold (meridianValue n j))

/-- The marked point, `none` standing for `∞`. -/
def markPoint (n : ℕ) : Option (Fin n) → OnePoint ℂ
  | Option.some k => ((k.val : ℂ) : OnePoint ℂ)
  | none => ∞

/-- Every marked point is one of them. -/
theorem exists_markPoint_eq {z : OnePoint ℂ} (hz : z ∈ branchSet n) : ∃ j, markPoint n j = z := by
  obtain rfl | ⟨w, ⟨k, rfl⟩, rfl⟩ := hz
  exacts [⟨none, rfl⟩, ⟨Option.some k, rfl⟩]

/-- The involution of `∞` is the last one. -/
theorem markInvolution_none (n : ℕ) : markInvolution n none = SphereOrbifold.last n := by
  rw [markInvolution, meridianValue, map_inv, map_inv, map_list_prod, List.map_ofFn]
  exact SphereOrbifold.last_inv

/-- Different marked points have non-conjugate involutions. -/
theorem eq_of_isConj_markInvolution (hn : 2 ≤ n) {i j : Option (Fin n)}
    (h : IsConj (markInvolution n i) (markInvolution n j)) : i = j := by
  have hsome : ∀ k : Fin n,
      markInvolution n (Option.some k) = SphereOrbifold.mk (gen k) := fun _ => rfl
  rcases i with _ | i <;> rcases j with _ | j
  · rfl
  · rw [markInvolution_none, hsome] at h
    exact absurd h.symm (SphereOrbifold.not_isConj_last hn j)
  · rw [markInvolution_none, hsome] at h
    exact absurd h (SphereOrbifold.not_isConj_last hn i)
  · rw [hsome, hsome] at h
    exact congrArg _ (SphereOrbifold.eq_of_isConj h)

/-- **Symmetric paths between branch points.**  A path between two branch points that is
homotopic to its image under the deck transformation is a loop, and is null-homotopic if it
starts over `∞`. -/
theorem eq_and_mk_eq_refl_of_symmetric (hn : 5 ≤ n) (hodd : Odd n) (hq : IsBranchedOver n q)
    (hκ : ∀ x, q (κ x) = q x) (hne : (κ : S → S) ≠ id) {x y : S} (hxq : q x = ∞)
    (hyq : q y ∈ branchSet n) (hx : κ x = x) (hy : κ y = y) (τ : Path.Homotopic.Quotient x y)
    (hτ : (τ.map κ).cast hx.symm hy.symm = τ) :
    ∃ h : y = x, τ.cast rfl h.symm = Path.Homotopic.Quotient.refl x := by
  obtain ⟨φ₀, hφ1, hφ2, -⟩ := exists_freeBasis (n := n) (by omega)
  obtain ⟨a₀, -, -, ha₀, -⟩ := exists_fiber hq
  set a : ↥(q ⁻¹' (branchSet n)ᶜ) := ⟨a₀, by rw [mem_preimage, ha₀]; exact (basePoint n).2⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : FundamentalGroup (Compl n) ((branchSet n)ᶜ.restrictPreimage q a) ≃*
      FreeGroup (Fin n), IsFreeBasis φ := by
    rw [show (branchSet n)ᶜ.restrictPreimage q a = basePoint n from Subtype.ext ha₀]
    exact ⟨φ₀, hφ1, hφ2⟩
  obtain ⟨Θ, Ψ, hinj, hrange, hconj, hD⟩ := exists_mirrorHom κ (by omega) hq hκ a hφ
  have hbranch : ∀ j, ∀ w, q w = markPoint n j → ∀ hw : κ w = w,
      ∃ δ : Path.Homotopic.Quotient (a : S) w,
        IsConj (Ψ (Path.Homotopic.Quotient.halfLoop κ hw δ)) (markInvolution n j) := by
    intro j w hwq hw
    have hmk : markPoint n j ∈ branchSet n := by
      cases j with
      | none => exact mem_insert _ _
      | some k => exact mem_insert_of_mem _ ⟨_, ⟨k, rfl⟩, rfl⟩
    obtain ⟨c, hcs, hcv⟩ : ∃ c : FlatChart (OnePoint ℂ × ℝ) (lineBranch n),
        (markPoint n j, (0 : ℝ)) ∈ c.source ∧
        ∀ (b : Compl n) (μ : Path b b) (γ : Path b _),
          (∀ t, (μ t : OnePoint ℂ) = (c.meridian t : OnePoint ℂ × ℝ).1) →
          IsConj (φ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)))) (meridianValue n j) := by
      cases j with
      | none =>
        obtain ⟨c, hc, hcm⟩ := exists_flatChart_infty (n := n) (by omega)
        exact ⟨c, hc 0, fun b μ γ h => hφ.2 μ γ fun t => (h t).trans (congrArg Prod.fst (hcm t))⟩
      | some k =>
        obtain ⟨c, hc, -, hcm⟩ := exists_flatChart_slot k
        exact ⟨c, hc 0, fun b μ γ h => hφ.1 k μ γ fun t => (h t).trans (congrArg Prod.fst (hcm t))⟩
    obtain ⟨x', hx', δ, D, b, μ, γ, ν, hval, hhalf, hμ, hDmem, hν, hνμ⟩ :=
      exists_halfLoop_meridian κ hq hκ hne a c
    have hx'q := hval _ hmk ⟨0, hcs⟩
    obtain rfl : w = x' := hq.eq_of_mem (x := x') (hx'q.symm ▸ hmk) (hwq.trans hx'q.symm)
    refine ⟨Path.Homotopic.Quotient.mk δ, ?_⟩
    rw [hhalf, hD D hDmem ν hν, hνμ]
    exact MonoidHom.map_isConj (SphereOrbifold.mk.comp fold) (hcv b μ γ hμ)
  obtain ⟨jy, hjy⟩ := exists_markPoint_eq hyq
  obtain ⟨δx, hδx⟩ := hbranch none x hxq hx
  obtain ⟨δy, hδy⟩ := hbranch jy y hjy.symm hy
  -- the mirrored value of a change of the path
  have hchange : ∀ {w : S} (hw : κ w = w) (δ δ' : Path.Homotopic.Quotient (a : S) w),
      Ψ (Path.Homotopic.Quotient.halfLoop κ hw δ') = (Θ (δ'.trans δ.symm))⁻¹ *
        Ψ (Path.Homotopic.Quotient.halfLoop κ hw δ) * Θ (δ'.trans δ.symm) := fun hw δ δ' => by
    rw [← hconj, ← Path.Homotopic.Quotient.halfLoop_trans]
    congr 2
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  have hsym := Path.Homotopic.Quotient.halfLoop_trans_of_symmetric κ hx hy δx τ hτ
  have hjeq : jy = none := by
    refine eq_of_isConj_markInvolution (by omega) (hδy.symm.trans ?_)
    refine IsConj.trans ?_ hδx
    rw [← hsym, hchange hy δy (δx.trans τ)]
    exact isConj_iff.2 ⟨(Θ _)⁻¹, by rw [inv_inv]⟩
  subst hjeq
  obtain rfl : y = x := hq.eq_of_mem (by rw [hxq]; exact mem_insert _ _) (hjy.symm.trans hxq.symm)
  refine ⟨rfl, ?_⟩
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  set l := (δx.trans τ).trans δx.symm with hl
  set W := Ψ (Path.Homotopic.Quotient.halfLoop κ hx δx) with hW
  have hcomm : Commute (Θ l) W := by
    have h := hchange hx δx (δx.trans τ)
    rw [show hy = hx from rfl] at hsym
    rw [hsym, ← hl, ← hW, mul_assoc, eq_inv_mul_iff_mul_eq] at h
    exact h
  obtain ⟨u, hu⟩ := isConj_iff.1 hδx
  rw [markInvolution_none] at hu
  have hpar : SphereOrbifold.parity (Θ l) = 1 := MonoidHom.mem_ker.1 (hrange ▸ ⟨l, rfl⟩)
  have hl1 : Θ l = 1 := by
    rcases SphereOrbifold.eq_one_or_eq_last_of_commute hn (g := u * Θ l * u⁻¹)
      (hu ▸ (hcomm.map (MulAut.conj u).toMonoidHom)) with h | h
    · exact conj_eq_one_iff.1 h
    · have h1 := congrArg SphereOrbifold.parity h
      rw [map_mul, map_mul, map_inv, hpar, SphereOrbifold.parity_last hodd, mul_one,
        mul_inv_cancel] at h1
      exact absurd h1 (by decide)
  have hl0 : l = Path.Homotopic.Quotient.refl (a : S) := hinj (hl1.trans (map_one Θ).symm)
  rw [show τ = (δx.symm.trans l).trans δx by
    simp [hl, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans_trans], hl0]
  simp

end Surface.BirmanHilden
