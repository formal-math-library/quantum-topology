/-
Complete systems of circles for the four manifolds of two disjoint surgeries.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LinkSides
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.SquareDiscs
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.SurgerySquare

/-!
# Systems for two disjoint surgeries

Two disjoint tubes in a based three-manifold lie above one side, and surgeries on either or both
leave it a side. On its surface lie two meridians, two parallels dual to them and further circles:
the further circles with one of each pair are a complete system above the side, of the manifold in
which the knots with parallels in the system are surgered.

## Main results

* `RefinedNotions.IsSurgerySquare.exists_systems`: the four complete systems.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology Real

namespace RefinedNotions

open Canon FurtherTheory.FloerNaturality FloerAnalysis FloerAnalysis.Link GaugeAnalysis.KnotExterior
open Manifold3 Manifold3.TunnelFilling FurtherProofs.ContactClass FurtherProofs.FloerNaturality
open FloerAnalysis.Surgery (sidePoint sidePoint_two sidePoint_injective)
open FurtherProofs.OpenBook (levelFn_eq_of_norm_eq)

variable {X X₁ X₂ Z : BasedThreeManifold} {K C : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {S : Knot.Tube C} {C₁ : Knot.Link (𝓡 3) X₁.carrier 1} {S₁ : Knot.Tube C₁}
  {K₂ : Knot.Link (𝓡 3) X₂.carrier 1} {T₂ : Knot.Tube K₂}

/-- The level function of a tube after surgery on another one. -/
theorem levelFn_toBase (E : DualTube X X₁ T) (hS : ∀ p, E.toBase (S₁ 0 p) = S 0 p)
    (y : X₁.carrier) : levelFn S (E.toBase y) = levelFn S₁ y :=
  levelFn_eq_of_norm_eq fun r => ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, by rw [← h, hS]⟩,
    fun ⟨p, hp, h⟩ => ⟨p, hp, E.toBase.injective ((hS p).trans h)⟩⟩

/-- A complete system with two first circles. -/
theorem isCompleteSystem_cons {W : BasedThreeManifold} {U : BasedSide W} {V : Set W.carrier}
    (hV : U.carrier = V) {F : BasedSurface} {i : C(F, W.carrier)}
    (hi : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ i) (hr : range i = frontier V)
    (h : ∀ x, i x ∈ Vᶜ) {g : ℕ} (hF : Surface.IsOfType F (g + 2) 0 0) {a b : Circle → F}
    {c : Fin g → Circle → F} (ha : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ b)
    (hc : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (c k)) {d : Fin (g + 2) → Circle → F}
    (hd : d = Fin.cons a (Fin.cons b c))
    (hdd : Pairwise fun k l => Disjoint (range (d k)) (range (d l)))
    (hdc : IsConnected (⋃ k, range (d k))ᶜ) (hw : ∀ k, F.point ∉ range (d k))
    (hba : BoundsIn i (.ofCircle a ha) Vᶜ) (hbb : BoundsIn i (.ofCircle b hb) Vᶜ)
    (hbc : ∀ k, BoundsIn i (.ofCircle (c k) (hc k)) Vᶜ) :
    (dyingLoops i h).IsCompleteSystem (Fin.cons (.ofCircle a ha) (Fin.cons (.ofCircle b hb)
      fun k => .ofCircle (c k) (hc k)) : Fin (g + 2) → SimpleClosedCurve (𝓡 2) F) := by
  subst hd
  have hs : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞
      ((Fin.cons a (Fin.cons b c) : Fin (g + 2) → Circle → F) k) :=
    Fin.cases ha (Fin.cases hb hc)
  have h1 := isCompleteSystem_compl hV hi hr h (by omega) hF hs hdd hw hdc
    (Fin.cases hba (Fin.cases hbb hbc))
  rwa [show (fun k => SimpleClosedCurve.ofCircle _ (hs k)) = (Fin.cons (.ofCircle a ha)
    (Fin.cons (.ofCircle b hb) fun k => .ofCircle (c k) (hc k)) :
      Fin (g + 2) → SimpleClosedCurve (𝓡 2) F) from
    funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))] at h1

/-- A surface off the closed tube bounds the same side after surgery. -/
theorem DualTube.isSmoothEmbedding_and_range_eq (E : DualTube X X₁ T) {U : BasedSide X}
    {V : Set X.carrier} (hV : U.carrier = V) {f : X.carrier → ℝ} (hU : U.IsBelow f T.closedTube)
    (hw : X.basepoint ∉ T.closedTube) {F : BasedSurface} {i : C(F, X.carrier)}
    (hi : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ i) (hr : range i = frontier V)
    {i₀ : C(F, X₁.carrier)} (hi₀ : ∀ x, E.toBase (i₀ x) = i x) :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ i₀ ∧ range i₀ = frontier (E.toBase ⁻¹' V) := by
  obtain rfl := hV
  obtain ⟨g, -, -, ⟨Z, k, hs, hk⟩, hdis⟩ := hU
  have hUo : IsOpen U.carrier := hk ▸ isOpen_lt hs.cut.contMDiff.continuous continuous_const
  have hTU : Disjoint T.closedTube (closure U.carrier) :=
    disjoint_left.2 fun x hx => hdis x hx fun h => hw (h ▸ hx)
  have hK : ∀ x, i x ∉ range (K 0) := fun x hx => disjoint_left.1 hTU
    (DualTube.range_subset_closedTube T hx) (frontier_subset_closure (hr ▸ mem_range_self x))
  refine ⟨DualTube.isSmoothEmbedding_of_toBase E hi hK hi₀, ?_⟩
  rw [DualTube.frontier_preimage E hUo hTU, ← hr]
  exact Set.ext fun z => ⟨fun ⟨x, hx⟩ => ⟨x, hx ▸ (hi₀ x).symm⟩, fun ⟨x, hx⟩ =>
    ⟨x, E.toBase.injective ((hi₀ x).trans hx)⟩⟩

/-- **The four complete systems of two disjoint surgeries.** -/
theorem IsSurgerySquare.exists_systems {E₁ : DualTube X X₁ T} {E₂ : DualTube X X₂ S}
    {E₃ : DualTube X₁ Z S₁} {E₄ : DualTube X₂ Z T₂} (Q : IsSurgerySquare E₁ E₂ E₃ E₄)
    (D : LinkSide T S)
    {f : X.carrier → ℝ} (hD : D.side.IsBelow f (T.closedTube ∪ S.closedTube))
    (hfT : ∀ x, levelFn T x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn T y)
    (hfS : ∀ x, levelFn S x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn S y)
    (hT : X.basepoint ∉ T.closedTube) (hS : X.basepoint ∉ S.closedTube) {F : BasedSurface}
    {i : C(F, X.carrier)} {i₁ : C(F, X₁.carrier)} {i₂ : C(F, X₂.carrier)} {i₃ : C(F, Z.carrier)}
    (hi : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ i) (hr : range i = frontier D.side.carrier)
    (hp : i F.point = X.basepoint) (h₁ : ∀ x, E₁.toBase (i₁ x) = i x)
    (h₂ : ∀ x, E₂.toBase (i₂ x) = i x) (h₃ : ∀ x, E₃.toBase (i₃ x) = i₁ x)
    (u : ∀ x, i x ∈ D.side.carrierᶜ) (u₁ : ∀ x, i₁ x ∈ (E₁.toBase ⁻¹' D.side.carrier)ᶜ)
    (u₂ : ∀ x, i₂ x ∈ (E₂.toBase ⁻¹' D.side.carrier)ᶜ)
    (u₃ : ∀ x, i₃ x ∈ (E₃.toBase ⁻¹' (E₁.toBase ⁻¹' D.side.carrier))ᶜ) :
    ∃ (g : ℕ) (μ ν : Fin 2 → SimpleClosedCurve (𝓡 2) F) (c : Fin g → SimpleClosedCurve (𝓡 2) F),
      (∀ k, (ν k).IsTransverse (μ k) ∧ ∃ x, (ν k).range ∩ (μ k).range = {x}) ∧
      (dyingLoops i u).IsCompleteSystem (Fin.cons (μ 0) (Fin.cons (μ 1) c) : Fin (g + 2) → _) ∧
      (dyingLoops i₁ u₁).IsCompleteSystem (Fin.cons (ν 0) (Fin.cons (μ 1) c) : Fin (g + 2) → _) ∧
      (dyingLoops i₂ u₂).IsCompleteSystem (Fin.cons (μ 0) (Fin.cons (ν 1) c) : Fin (g + 2) → _) ∧
      (dyingLoops i₃ u₃).IsCompleteSystem
        (Fin.cons (ν 0) (Fin.cons (ν 1) c) : Fin (g + 2) → _) ∧
      (∀ r, i (μ 0 r) =
        T 0 (D.meridian 0, √(1 + D.level) • (Circle.exp (2 * π * r) : ℂ))) ∧
      ∀ r, i (ν 1 r) =
        S 0 (2 * π * r - D.parallel 1, √(1 + D.level) • (Circle.exp (D.parallel 1) : ℂ)) := by
  have hTS : Disjoint T.closedTube S.closedTube := disjoint_left.2 fun x h1 h2 =>
    (D.lt_or_lt x).elim
      (fun h => (D.level_pos.trans h).not_ge ((mem_closedTube_iff_levelFn x).1 h1))
      fun h => (D.level_pos.trans h).not_ge ((mem_closedTube_iff_levelFn x).1 h2)
  have hc : D.level ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [D.level_pos], D.level_lt_one⟩
  have hfr : range i = frontier (linkBody (M := X.toClosed) D.tube D.tunnel) := by
    rw [hr, D.side_eq, frontier_compl]
  obtain ⟨j, b, c, hbs, hcs, hb, hcj, hsys⟩ := D.isLinkFrame.exists_circles hi hfr
  have hF := isOfType_of_isSmoothHeegaardSplitting D.isLinkFrame.isSplitting hi.isEmbedding hfr
  -- the basepoint
  have hw : ∀ (s : Fin 2 → Bool) (d : Fin (D.count + 2) → Circle → F),
      d = Fin.cons (b 0 (s 0)) (Fin.cons (b 1 (s 1)) c) → ∀ k, F.point ∉ range (d k) := by
    obtain ⟨l, hl⟩ := D.exists_basepoint
    have hbs' : ∀ k s, F.point ∉ range (b k s) := fun k s ⟨u, hu⟩ =>
      disjoint_left.1 (D.isLinkFrame.disjoint_torusCircle k s l) ⟨u, rfl⟩
        ⟨_, hl.trans (hp.symm.trans ((congrArg i hu).symm.trans (hb k s u)))⟩
    have hcs' : ∀ k, F.point ∉ range (c k) := fun k ⟨u, hu⟩ => by
      have h1 : D.tunnel (j.succAbove k) (sidePoint 0 u) = D.tunnel l (sidePoint (1 / 2) 1) :=
        (hcj k u).symm.trans ((congrArg i hu).trans (hp.trans hl.symm))
      obtain ⟨h2, h3, -⟩ := D.isLinkFrame.isTunnelCharts
      obtain rfl : j.succAbove k = l := by_contra fun h =>
        disjoint_left.1 (h3 h) (mem_range_self _) ⟨_, h1.symm⟩
      have h4 := congrArg (· 2) ((h2 _).2 h1)
      simp only [sidePoint_two] at h4
      norm_num at h4
    rintro s d rfl
    exact Fin.cases (hbs' 0 _) (Fin.cases (hbs' 1 _) hcs')
  -- the discs in the given manifold
  let A : Set X.carrier := {x | levelFn T x ≤ D.level}
  let B : Set X.carrier := {x | levelFn S x ≤ D.level}
  have hμ₀ : BoundsIn i (.ofCircle (b 0 false) (hbs 0 false)) A :=
    boundsIn_of_meridian hc (t := D.meridian 0) (d := 0) fun s => by
      rw [SimpleClosedCurve.ofCircle_apply, hb, torusCircle_false,
        D.tube_zero _ _ (Circle.norm_coe _), add_zero]
  have hμ₁ : BoundsIn i (.ofCircle (b 1 false) (hbs 1 false)) B :=
    boundsIn_of_meridian hc (t := D.meridian 1) (d := 0) fun s => by
      rw [SimpleClosedCurve.ofCircle_apply, hb, torusCircle_false,
        D.tube_one _ _ (Circle.norm_coe _), add_zero]
  have hν₀ : BoundsIn i₁ (.ofCircle (b 0 true) (hbs 0 true)) (E₁.toBase ⁻¹' A) :=
    boundsIn_of_parallel E₁ h₁ hc (θ := D.parallel 0) (d := -D.parallel 0) fun s => by
      rw [SimpleClosedCurve.ofCircle_apply, hb, torusCircle_true_exp,
        D.tube_zero _ _ (Circle.norm_coe _), sub_eq_add_neg]
  have hν₁ : BoundsIn i₂ (.ofCircle (b 1 true) (hbs 1 true)) (E₂.toBase ⁻¹' B) :=
    boundsIn_of_parallel E₂ h₂ hc (θ := D.parallel 1) (d := -D.parallel 1) fun s => by
      rw [SimpleClosedCurve.ofCircle_apply, hb, torusCircle_true_exp,
        D.tube_one _ _ (Circle.norm_coe _), sub_eq_add_neg]
  have hcd : ∀ k, BoundsIn i (.ofCircle (c k) (hcs k))
      (linkBody (M := X.toClosed) D.tube D.tunnel \ D.tube.closedTube) := fun k =>
    boundsIn_tunnel (M := X.toClosed) D.isLinkFrame.isTunnelCharts (hcs k) (hcj k)
  -- where they lie
  have hAU : A ⊆ D.side.carrierᶜ := fun x hx => by
    rw [D.side_eq, compl_compl]
    exact Or.inl ((D.mem_closedTube_iff x).2 (Or.inl hx))
  have hBU : B ⊆ D.side.carrierᶜ := fun x hx => by
    rw [D.side_eq, compl_compl]
    exact Or.inl ((D.mem_closedTube_iff x).2 (Or.inr hx))
  have hLU : linkBody (M := X.toClosed) D.tube D.tunnel \ D.tube.closedTube ⊆ D.side.carrierᶜ := by
    rw [D.side_eq, compl_compl]
    exact sdiff_subset
  have hKA : range (K 0) ⊆ A := fun x hx => ((mem_closedTube_iff_levelFn x).1
    (DualTube.range_subset_closedTube T hx)).trans D.level_pos.le
  have hCB : range (C 0) ⊆ B := fun x hx => ((mem_closedTube_iff_levelFn x).1
    (DualTube.range_subset_closedTube S hx)).trans D.level_pos.le
  have hAB : Disjoint A B := disjoint_left.2 fun x h1 h2 =>
    (D.lt_or_lt x).elim (fun h => h.not_ge h1) fun h => h.not_ge h2
  have hLA : Disjoint (linkBody (M := X.toClosed) D.tube D.tunnel \ D.tube.closedTube) A :=
    disjoint_left.2 fun x h1 h2 => h1.2 ((D.mem_closedTube_iff x).2 (Or.inl h2))
  have hLB : Disjoint (linkBody (M := X.toClosed) D.tube D.tunnel \ D.tube.closedTube) B :=
    disjoint_left.2 fun x h1 h2 => h1.2 ((D.mem_closedTube_iff x).2 (Or.inr h2))
  -- the sides of the other manifolds
  obtain ⟨U₁, hU₁, hU₁S⟩ := DualTube.exists_side_isBelow E₁ hfT hT hTS hD
  obtain ⟨U₂, hU₂, -⟩ :=
    DualTube.exists_side_isBelow E₂ hfS hS hTS.symm (union_comm _ _ ▸ hD)
  have hlev := levelFn_toBase E₁ Q.toBase_second
  have hS₁ : E₁.toBase ⁻¹' S.closedTube = S₁.closedTube := Set.ext fun y => by
    rw [mem_preimage, mem_closedTube_iff_levelFn, mem_closedTube_iff_levelFn, hlev]
  rw [hS₁] at hU₁S
  have hw₁ : X₁.basepoint ∉ S₁.closedTube := by
    rw [← hS₁, mem_preimage, E₁.toBase_basepoint]
    exact hS
  obtain ⟨U₃, hU₃⟩ := DualTube.exists_side E₃ (f := f ∘ E₁.toBase) (fun y hy => by
    have h0 : levelFn S (E₁.toBase y) = 0 := (hlev y).trans hy
    have hy' := DualTube.notMem_core E₁ fun h =>
      disjoint_left.1 hTS h ((mem_closedTube_iff_levelFn _).2 h0.le)
    filter_upwards [(E₁.contMDiffAt_toBase y hy').continuousAt.eventually (hfS _ h0)] with z hz
    rw [comp_apply, hz, hlev]) hw₁ hU₁S
  have hDT : D.side.IsBelow f T.closedTube := by
    obtain ⟨k, h1, h2, h3, h4⟩ := hD
    exact ⟨k, h1, fun x hx => h2 x (Or.inl hx), h3, fun x hx => h4 x (Or.inl hx)⟩
  have hDS : D.side.IsBelow f S.closedTube := by
    obtain ⟨k, h1, h2, h3, h4⟩ := hD
    exact ⟨k, h1, fun x hx => h2 x (Or.inr hx), h3, fun x hx => h4 x (Or.inr hx)⟩
  have e₁ := DualTube.isSmoothEmbedding_and_range_eq E₁ rfl hDT hT hi hr h₁
  have e₂ := DualTube.isSmoothEmbedding_and_range_eq E₂ rfl hDS hS hi hr h₂
  have e₃ := DualTube.isSmoothEmbedding_and_range_eq E₃ hU₁ hU₁S hw₁ e₁.1 e₁.2 h₃
  -- the discs in the other manifolds
  have hμ₁' := boundsIn_preimage E₁ h₁ hμ₁ (hAB.symm.mono_right hKA)
  have hμ₀' := boundsIn_preimage E₂ h₂ hμ₀ (hAB.mono_right hCB)
  have hcd₁ := fun k => boundsIn_preimage E₁ h₁ (hcd k) (hLA.mono_right hKA)
  have hcd₂ := fun k => boundsIn_preimage E₂ h₂ (hcd k) (hLB.mono_right hCB)
  have hC₁ : range (C₁ 0) ⊆ E₁.toBase ⁻¹' B := by
    rintro _ ⟨t, rfl⟩
    rw [← S₁.core 0 t, mem_preimage, Q.toBase_second, S.core]
    exact hCB (mem_range_self t)
  have hK₂ : range (K₂ 0) ⊆ E₂.toBase ⁻¹' A := by
    rintro _ ⟨t, rfl⟩
    rw [← T₂.core 0 t, mem_preimage, Q.toBase_first, T.core]
    exact hKA (mem_range_self t)
  have hν₀' := boundsIn_preimage E₃ h₃ hν₀ ((hAB.preimage _).mono_right hC₁)
  have hcd₃ := fun k => boundsIn_preimage E₃ h₃ (hcd₁ k) ((hLB.preimage _).mono_right hC₁)
  have hoff : ∀ x, i x ∉ range (K 0) ∪ range (C 0) := fun x hx => by
    obtain ⟨-, -, -, -, h⟩ := hD
    have h0 := hx.imp (fun h => DualTube.range_subset_closedTube T h)
      fun h => DualTube.range_subset_closedTube S h
    exact h _ h0 (fun h1 => h0.elim (fun h2 => hT (h1 ▸ h2)) fun h2 => hS (h1 ▸ h2))
      (frontier_subset_closure (hr ▸ mem_range_self x))
  have h₃' : ∀ x, E₄.toBase (i₃ x) = i₂ x := fun x => E₂.toBase.injective <| by
    rw [Q.toBase_eq, h₃, h₁, h₂]
    rw [h₃, h₁]
    exact hoff x
  have hν₁' := boundsIn_preimage E₄ h₃' hν₁ ((hAB.symm.preimage _).mono_right hK₂)
  have hZ : E₄.toBase ⁻¹' (E₂.toBase ⁻¹' B) ⊆
      (E₃.toBase ⁻¹' (E₁.toBase ⁻¹' D.side.carrier))ᶜ := fun z hz hz' => by
    have h0 := Q.toBase_eq z fun h => h.elim (fun h => hAU (hKA h) hz') fun h => hBU (hCB h) hz'
    exact hBU (h0 ▸ hz) hz'
  refine ⟨D.count, fun k => .ofCircle (b k false) (hbs k false),
    fun k => .ofCircle (b k true) (hbs k true), fun k => .ofCircle (c k) (hcs k), fun k => ?_, ?_,
    ?_, ?_, ?_, fun r => ?_, fun r => ?_⟩
  · exact isTransverse_parallel_meridian hi (T := D.tube.componentTube k) (a := D.meridian k)
      (θ := D.parallel k) (fun s => (hb k true _).trans (torusCircle_true_exp k _))
      fun s => (hb k false _).trans (torusCircle_false k _)
  · exact isCompleteSystem_cons rfl hi hr u hF (hbs 0 false) (hbs 1 false) hcs rfl
      (hsys ![false, false] _ rfl).1 (hsys ![false, false] _ rfl).2 (hw ![false, false] _ rfl)
      (boundsIn_mono hμ₀ hAU) (boundsIn_mono hμ₁ hBU) fun k => boundsIn_mono (hcd k) hLU
  · exact isCompleteSystem_cons hU₁ e₁.1 e₁.2 u₁ hF (hbs 0 true) (hbs 1 false) hcs rfl
      (hsys ![true, false] _ rfl).1 (hsys ![true, false] _ rfl).2 (hw ![true, false] _ rfl)
      (boundsIn_mono hν₀ (preimage_mono hAU)) (boundsIn_mono hμ₁' (preimage_mono hBU))
      fun k => boundsIn_mono (hcd₁ k) (preimage_mono hLU)
  · exact isCompleteSystem_cons hU₂ e₂.1 e₂.2 u₂ hF (hbs 0 false) (hbs 1 true) hcs rfl
      (hsys ![false, true] _ rfl).1 (hsys ![false, true] _ rfl).2 (hw ![false, true] _ rfl)
      (boundsIn_mono hμ₀' (preimage_mono hAU)) (boundsIn_mono hν₁ (preimage_mono hBU))
      fun k => boundsIn_mono (hcd₂ k) (preimage_mono hLU)
  · exact isCompleteSystem_cons (hU₃.trans (congrArg _ hU₁)) e₃.1 e₃.2 u₃ hF (hbs 0 true)
      (hbs 1 true) hcs rfl (hsys ![true, true] _ rfl).1 (hsys ![true, true] _ rfl).2
      (hw ![true, true] _ rfl) (boundsIn_mono hν₀' (preimage_mono (preimage_mono hAU)))
      (boundsIn_mono hν₁' hZ) fun k => boundsIn_mono (hcd₃ k) (preimage_mono (preimage_mono hLU))
  · rw [SimpleClosedCurve.ofCircle_apply, hb, torusCircle_false,
      D.tube_zero _ _ (Circle.norm_coe _)]
  · rw [SimpleClosedCurve.ofCircle_apply, hb, torusCircle_true_exp,
      D.tube_one _ _ (Circle.norm_coe _)]

end RefinedNotions

end
