/-
Lifts of homeomorphisms that keep a filling system of arcs.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.Homeomorph
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.ArcPairs
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.BoundaryCusp
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.OrderPreserved
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Rigid

/-!
# Lifts of homeomorphisms that keep a filling system

Let `φ` be an orientation-preserving homeomorphism of a surface that keeps a filling system of arcs
and the class of one of them, with its direction. Then `φ` lifts to the universal cover so that
every cusp is fixed. This lift commutes with the deck transformations, and it moves the points over
the free boundary inside their components.

## Main definitions and results

* `StatementNotions.OpenModuli.cuspPairs`: the pairs of cusps of a set of classes of arcs.
* `StatementNotions.OpenModuli.exists_lift_fixing_cusps`: the lift.
* `StatementNotions.OpenModuli.IsBorderedCover.exists_lift_joinedIn`: the lift up to the boundary.
-/

open Set Filter Topology Function Manifold FareySet
open scoped ContDiff Manifold unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

variable {W : Type*} [TopologicalSpace W] {P : Set W} {E : Type*} [TopologicalSpace E]
  {C : Type*} {p : E → {x : W // x ∉ P}} {cusp : C → Filter E}

variable (p cusp) in
/-- The pairs of different cusps joined by the lifts of the arcs of a set of classes. -/
def cuspPairs (A : Set (ArcClass P)) : Set (Sym2 C) :=
  {s | ∃ (γ : Arcs P) (u : Ioo (0 : ℝ) 1 → E) (x y : C), IsLiftedArc p cusp γ.1 u x y ∧
    (.mk γ : ArcClass P) ∈ A ∧ x ≠ y ∧ s = s(x, y)}

/-- The image of a lifted arc. -/
theorem isLiftedArc_map {φ : C(W, W)} {Ψ : E → E} (hΨc : Continuous Ψ)
    (hΨ : ∀ e, (p (Ψ e) : W) = φ (p e)) {Φ : C → C} (hΦ : ∀ c, Tendsto Ψ (cusp c) (cusp (Φ c)))
    {γ : Arcs P} {u : Ioo (0 : ℝ) 1 → E} {x y : C} (h : IsLiftedArc p cusp γ.1 u x y) :
    IsLiftedArc p cusp (φ.comp γ.1) (Ψ ∘ u) (Φ x) (Φ y) where
  continuous := hΨc.comp h.continuous
  proj_eq t := (hΨ _).trans (congrArg φ (h.proj_eq t))
  tendsto_zero := (hΦ x).comp h.tendsto_zero
  tendsto_one := (hΦ y).comp h.tendsto_one

/-- A map that keeps a set of classes of arcs keeps the pairs of cusps. -/
theorem map_mem_cuspPairs {φ : C(W, W)} (hφP : MapsTo φ P P) {Ψ : E → E} (hΨc : Continuous Ψ)
    (hΨ : ∀ e, (p (Ψ e) : W) = φ (p e)) {Φ : C → C} (hΦ : ∀ c, Tendsto Ψ (cusp c) (cusp (Φ c)))
    (hΦi : Injective Φ) {A : Set (ArcClass P)} (hA : ∀ c ∈ A, ArcClass.map φ hφP c ∈ A)
    {s : Sym2 C} (hs : s ∈ cuspPairs p cusp A) : Sym2.map Φ s ∈ cuspPairs p cusp A := by
  obtain ⟨γ, u, x, y, hu, hγ, hxy, rfl⟩ := hs
  exact ⟨_, _, _, _, isLiftedArc_map hΨc hΨ hΦ hu, hA _ hγ, hΦi.ne hxy, rfl⟩

variable {G ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [MulAction G E]
  [SimplyConnectedSpace E] [T2Space W] [CompactSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]
  [IsManifold (𝓡∂ 2) ∞ W] [Finite (ConnectedComponents P)]

/-- **Rigidity.** A homeomorphism that keeps a filling system and the class of one of its arcs has a
lift that fixes all cusps and commutes with the deck transformations. -/
theorem exists_lift_fixing_cusps (o : Orientation (𝓡∂ 2) W) (hP : IsClosed P)
    (hPb : P ⊆ (𝓡∂ 2).boundary W) (T : IdealTriangulation G p cusp ι) {φ : W ≃ₜ W}
    (hφ : o.HomeomorphPreserves o φ) (hφP : MapsTo φ P P)
    (hφP' : MapsTo φ.symm P P) {A : Set (ArcClass P)}
    (hA : IsFilling G (cuspPairs p cusp A))
    (hφA : ∀ c, ArcClass.map (φ : C(W, W)) hφP c ∈ A ↔ c ∈ A)
    {γ : Arcs P} {u : Ioo (0 : ℝ) 1 → E} {x y : C} (hu : IsLiftedArc p cusp γ.1 u x y)
    (hγ : (.mk γ : ArcClass P) ∈ A) (hxy : x ≠ y)
    (hφγ : ArcClass.map (φ : C(W, W)) hφP (.mk γ) = .mk γ) :
    ∃ Ψ : E ≃ₜ E, (∀ e, (p (Ψ e) : W) = φ (p e)) ∧ (∀ (g : G) e, Ψ (g • e) = g • Ψ e) ∧
      ∀ c, map Ψ (cusp c) = cusp c := by
  have := ChartedSpace.secondCountableTopology_of_compactSpace (𝓡∂ 2) W
  have : LocallyPathConnectedSpace W :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) W
  have : LocallyPathConnectedSpace {x : W // x ∉ P} := hP.isOpen_compl.locallyPathConnectedSpace
  obtain ⟨Ψ, ρ, Φ, hΨ, hΨρ, hΨΦ, hΦρ⟩ := GarsideBaxter.DonaldsonThomas.exists_lift_homeomorph T
    (φ.subtype fun x => not_congr ⟨fun h => hφP h, fun h => by simpa using hφP' h⟩)
  have hΨ' : ∀ e, (p (Ψ e) : W) = φ (p e) := fun e => congrArg Subtype.val (hΨ e)
  have hord := sbtw_map_iff_of_homeomorphPreserves hP T hφ hΨ' hΨΦ
  -- a lift which fixes the ends of the arc
  obtain ⟨g, hgx, hgy⟩ := (mk_eq_mk_iff_exists_smul_eq hP hPb T
    (isLiftedArc_map (φ := (φ : C(W, W))) Ψ.continuous hΨ'
      (fun c => (hΨΦ c).le) hu) hu).1 hφγ
  have hcont := T.isQuotientCoveringMap.toContinuousConstSMul
  have := T.isFareyAction
  set Ψ' : E ≃ₜ E := Ψ.trans (Homeomorph.smul g)
  set Φ' : Equiv.Perm C := Φ.trans (MulAction.toPerm g)
  have h1 : ∀ e, (p (Ψ' e) : W) = φ (p e) := fun e =>
    (congrArg Subtype.val (T.isQuotientCoveringMap.map_smul g)).trans (hΨ' e)
  have h2 : ∀ c, map Ψ' (cusp c) = cusp (Φ' c) := fun c => by
    show map ((fun e => g • e) ∘ Ψ) (cusp c) = cusp (g • Φ c)
    rw [← Filter.map_map, hΨΦ, T.map_smul_cusp]
  have hid : ∀ c, Φ' c = c := by
    refine hA.eq_self_of_fixed (fun a b c => (sbtw_smul_iff g).trans (hord a b c))
      (fun a b => ⟨fun h => ?_, fun h => ?_⟩) ⟨γ, u, x, y, hu, hγ, hxy, rfl⟩ hgx hgy
    · have h3 := map_mem_cuspPairs (φ := (φ.symm : C(W, W))) (p := p) (cusp := cusp) (Φ := Φ'.symm)
        hφP' Ψ'.symm.continuous (fun e => ?_) (fun c => ?_) Φ'.symm.injective (A := A)
        (fun c hc => ?_) h
      · simpa using h3
      · exact (φ.symm_apply_eq.2 (by rw [← h1, Ψ'.apply_symm_apply])).symm
      · have h4 := h2 (Φ'.symm c)
        rw [Φ'.apply_symm_apply] at h4
        rw [← h4]
        exact fun s hs => by simpa using hs
      · refine (hφA _).1 ?_
        obtain ⟨δ, rfl⟩ := ZerothHomotopy.mk_surjective c
        rw [ArcClass.map_map]
        have h4 : (φ : C(W, W)).comp (φ.symm : C(W, W)) = .id W :=
          ContinuousMap.ext φ.apply_symm_apply
        simpa only [h4, ArcClass.map_id] using hc
    · exact map_mem_cuspPairs (φ := (φ : C(W, W))) hφP Ψ'.continuous h1
        (fun c => (h2 c).le) Φ'.injective (fun c hc => (hφA c).2 hc) h
  refine ⟨Ψ', h1, fun h e => ?_, fun c => (h2 c).trans (congrArg cusp (hid c))⟩
  -- the group element that belongs to `h` acts like `h` on the cusps
  have h3 : ∀ c, (g * ρ h * g⁻¹) • c = h • c := fun c => by
    have h4 : Φ' (h • c) = (g * ρ h * g⁻¹) • Φ' c := by
      show g • Φ (h • c) = (g * ρ h * g⁻¹) • g • Φ c
      rw [hΦρ, mul_smul, mul_smul, inv_smul_smul]
    rw [hid, hid] at h4
    exact h4.symm
  obtain ⟨a, b, -, hab, -⟩ := T.exists_three
  have h5 : h⁻¹ * (g * ρ h * g⁻¹) = 1 := T.eq_one_of_smul_eq _ a b hab
    (by rw [mul_smul, h3, inv_smul_smul]) (by rw [mul_smul, h3, inv_smul_smul])
  show g • Ψ (h • e) = h • g • Ψ e
  conv_rhs => rw [inv_mul_eq_one.1 h5, mul_smul, mul_smul, inv_smul_smul]
  rw [hΨρ]

variable {X : Type*} [TopologicalSpace X] [MulAction G X] [SimplyConnectedSpace X] {q : X → W}
  {j : E → X}

/-- A lift which fixes the cusps extends over the boundary and moves every point over `P` inside its
part of the boundary. -/
theorem IsBorderedCover.exists_lift_joinedIn (h : IsBorderedCover (G := G) p q j) (hP : IsClosed P)
    (hPb : P ⊆ (𝓡∂ 2).boundary W) (T : IdealTriangulation G p cusp ι) {φ : C(W, W)}
    (hφP : MapsTo φ P P) {Ψ : E → E} (hΨc : Continuous Ψ) (hΨ : ∀ e, (p (Ψ e) : W) = φ (p e))
    (hG : ∀ (g : G) e, Ψ (g • e) = g • Ψ e) (hcusp : ∀ c, Tendsto Ψ (cusp c) (cusp c)) :
    ∃ Ψ' : X → X, Continuous Ψ' ∧ (∀ x, q (Ψ' x) = φ (q x)) ∧
      (∀ (g : G) x, Ψ' (g • x) = g • Ψ' x) ∧ ∀ x, q x ∈ P → JoinedIn (q ⁻¹' P) x (Ψ' x) := by
  have := h.locallyPathConnectedSpace
  have hq := h.isQuotientCoveringMap.isCoveringMap
  have hX := h.isQuotientCoveringMap.toContinuousConstSMul
  have hE := T.isQuotientCoveringMap.toContinuousConstSMul
  obtain ⟨e₀⟩ : Nonempty E := inferInstance
  obtain ⟨Ψ', ⟨h0, hΨ'⟩, -⟩ := hq.existsUnique_continuousMap_lifts (φ.comp ⟨q, hq.continuous⟩)
    (j e₀) (j (Ψ e₀)) (by
      show q (j (Ψ e₀)) = φ (q (j e₀))
      rw [h.proj_eq, h.proj_eq, hΨ])
  have hj : ∀ e, Ψ' (j e) = j (Ψ e) := by
    refine congrFun (hq.eq_of_comp_eq (Ψ'.continuous.comp h.isOpenEmbedding.continuous)
      (h.isOpenEmbedding.continuous.comp hΨc) (funext fun e => ?_) e₀ h0)
    show q (Ψ' (j e)) = q (j (Ψ e))
    rw [h.proj_eq, hΨ, ← h.proj_eq]
    exact congrFun hΨ' (j e)
  have hqΨ : ∀ x, q (Ψ' x) = φ (q x) := congrFun hΨ'
  refine ⟨Ψ', Ψ'.continuous, hqΨ, fun g => ?_, fun x hx => ?_⟩
  · refine congrFun (hq.eq_of_comp_eq (Ψ'.continuous.comp (continuous_const_smul g))
      (Ψ'.continuous.const_smul g) (funext fun x => ?_) (j e₀) ?_)
    · show q (Ψ' (g • x)) = q (g • Ψ' x)
      rw [hqΨ, h.isQuotientCoveringMap.map_smul, h.isQuotientCoveringMap.map_smul, hqΨ]
    · show Ψ' (g • j e₀) = g • Ψ' (j e₀)
      rw [← h.map_smul, hj, hj, hG, h.map_smul]
  · obtain ⟨c, hc, -⟩ := h.existsUnique_cusp T hPb hx
    have hx' : q (Ψ' x) ∈ P := by
      rw [hqΨ]
      exact hφP hx
    obtain ⟨c', hc', -⟩ := h.existsUnique_cusp T hPb hx'
    have h1 : map Ψ (comap j (𝓝 x)) ≤ comap j (𝓝 (Ψ' x)) := by
      rw [← map_le_iff_le_comap, Filter.map_map,
        show j ∘ Ψ = Ψ' ∘ j from funext fun e => (hj e).symm, ← Filter.map_map]
      exact (map_mono map_comap_le).trans Ψ'.continuous.continuousAt
    have h2 := (h.neBot_comap_nhds hPb x).map Ψ
    refine (h.cusp_eq_iff_joinedIn T hP hPb hc hc' hx hx').1 ?_
    by_contra hne
    exact h2.ne (le_bot_iff.1 (T.disjoint_cusp c c' hne ((map_mono hc).trans (hcusp c))
      (h1.trans hc')))

end StatementNotions.OpenModuli
