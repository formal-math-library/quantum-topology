/-
The classes of a base piece on whose loops the system is abelian.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Assembly.Depth
import Canon.Lemmas.TopologicalTheories.Rank.Family.Loops
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# The classes of a base piece

When the values of the system on the loops of a base piece commute, they are the powers of one
element `g`, and the two classes of the piece give twisted cocycles of the space, supported in a
compact part of the interior of the piece, whose intersection matrix is the sign of the piece times
the form of the base knot at `g`.

## Main results

* `FarTopology.Rank.exists_base_classes`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing SingularSimplex Function
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rank

/-- **The classes of a base piece.** -/
theorem exists_base_classes {Y : Type} [TopologicalSpace Y] [T2Space Y] {Γ : Type} [Group Γ]
    {a : singularCochain Y Γ 1} (ha : IsGroupCocycle a) {z : singularChain Y 4} {m : ℕ}
    {M P : Type} [TopologicalSpace M] [TopologicalSpace P] {i : C(M, P)} {zP : singularChain P 4}
    (hb : IsBase m i zP) {e : C(P, Y)} (he : IsPiece e) {s : ℤ} (hag : Agrees e s zP z)
    (hcomm : ∀ (p : P) (g h : FundamentalGroup P p),
      Commute (Linking.cocycleHom ha (e p) (FundamentalGroup.map e p g))
        (Linking.cocycleHom ha (e p) (FundamentalGroup.map e p h))) :
    ∃ (g : Γ) (ψ : Fin 2 → singularCochain Y (MonoidAlgebra ℂ Γ) 2) (K : Set Y),
      IsCompact K ∧ K ⊆ e '' (boundary 4 P)ᶜ ∧ (∀ k, ψ k ∈ equivariantCocycles a Kᶜ) ∧
      Matrix.of (fun k l => equivariantPairing a z (ψ k) (ψ l)) = s • baseForm m g ∧
      ∀ μ : C(Circle, M), Generates μ →
        (g = 1 ↔ Linking.cocycleHom ha ((e.comp i) (μ 1)) (loopClass ((e.comp i).comp μ)) = 1) := by
  obtain ⟨hi, hz', -, μ, ψ₀, b, hμ, hμψ, hb₁, hbψ, φ, hφ, hG⟩ := hb
  obtain ⟨⟨hP, hc, -⟩, hconn, -, -, hbij⟩ := hi.isH1Bordism
  have := hP.pathConnectedSpace
  have := hμ.1
  have ha' := Rho.isGroupCocycle_pullCochain ha e
  let χ : FundamentalGroup P (i (μ 1)) →* Γ := Linking.cocycleHom ha' (i (μ 1))
  have hχ : ∀ (p : P) (g : FundamentalGroup P p), Linking.cocycleHom ha' p g =
      Linking.cocycleHom ha (e p) (FundamentalGroup.map e p g) := fun p g =>
    loopValue_pullCochain ha e p g
  -- the values at a point form an abelian group
  have hH : ∀ (p : P) (x y : (Linking.cocycleHom ha' p).range), x * y = y * x := by
    rintro p ⟨-, g, rfl⟩ ⟨-, h, rfl⟩
    refine Subtype.ext ?_
    exact (congrArg₂ (· * ·) (hχ p g) (hχ p h)).trans
      ((hcomm p g h).eq.trans (congrArg₂ (· * ·) (hχ p h) (hχ p g)).symm)
  let _ : ∀ p, CommGroup (Linking.cocycleHom ha' p).range := fun p =>
    { (inferInstance : Group (Linking.cocycleHom ha' p).range) with mul_comm := hH p }
  set c : χ.range := χ.rangeRestrict (FundamentalGroup.map i (μ 1) (loopClass μ))
  let d : FundamentalGroup P (i (μ 1)) →* χ.range :=
    χ.rangeRestrict * ((zpowersHom χ.range c).comp ψ₀)⁻¹
  have hd : d = 1 := eq_one_of_comp_map_eq_one i hbij.2 (μ 1) d (hμ.2 χ.range _ (by
    show c * (zpowersHom χ.range c (ψ₀ _))⁻¹ = 1
    rw [hμψ]
    simp [zpowersHom_apply]))
  let f : Multiplicative ℤ →* Γ := zpowersHom Γ (c : Γ)
  have hval : ∀ g, χ g = f (ψ₀ g) := fun g => by
    have h := congrArg Subtype.val (mul_inv_eq_one.1 (DFunLike.congr_fun hd g : d g = 1))
    simpa [f, zpowersHom_apply] using h
  -- the system on the piece is that of the piece pushed along `f`
  have hfb : IsGroupCocycle fun σ => f (b σ) := fun σ => by
    simp only [edgeValue, ← map_mul]
    exact congrArg f (hb₁ σ)
  obtain ⟨u, hu⟩ := Twisted.IsCocycle.exists_gauge_of_loops_eq (b := pullCochain e a)
    (isCocycle_of_isGroupCocycle hfb) (isCocycle_of_isGroupCocycle ha') (i (μ 1)) fun γ => by
      show f (b (ofPath γ)) = _
      rw [← Rho.pathSimplex_eq_ofPath, hbψ γ, map_inv]
      exact (congrArg Inv.inv (hval _).symm).trans
        ((inv_inv _).trans (congrArg _ (Rho.pathSimplex_eq_ofPath γ).symm))
  let φ' : Fin 2 → singularCochain P (MonoidAlgebra ℂ Γ) 2 := fun k =>
    Rho.gaugeCochain u (mapCochain f (φ k))
  have hφ' : ∀ k, φ' k ∈ equivariantCocycles (pullCochain e a) (boundary 4 P) := fun k =>
    ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => by
        simp [φ', Rho.gaugeCochain, mapCochain, mem_relativeCochains_iff_forall.1 (hφ k).1 σ hσ],
      by
        rw [← hu, Rho.equivariantCoboundary_gaugeCochain, equivariantCoboundary_mapCochain,
          (hφ k).2]
        funext σ
        simp [Rho.gaugeCochain, mapCochain]⟩
  obtain ⟨ψ, K, hK, hKe, hψ, hpair⟩ := exists_piece_extension hP he hag hz'.1 ha φ' hφ'
  refine ⟨c, ψ, K, hK, hKe, hψ, Matrix.ext fun k l => ?_, fun μ' hμ' => ?_⟩
  · have hval' : equivariantPairing (pullCochain e a) zP (φ' k) (φ' l) =
        baseForm m (c : Γ) k l := by
      rw [equivariantPairing_eq_cupValue, ← hu, Rho.cupValue_gaugeCochain u 2 2 zP rfl,
        cupValue_mapCochain, ← equivariantPairing_eq_cupValue,
        show equivariantPairing b zP (φ k) (φ l) = _ from congrFun (congrFun hG k) l,
        baseForm_eq_map m (c : Γ)]
      rfl
    rw [Matrix.of_apply, hpair, hval']
    rfl
  · rw [← InfectionModule.map_loopClass, FundamentalGroup.map_comp_apply]
    show _ ↔ Linking.cocycleHom ha (e (i (μ' 1))) _ = 1
    rw [← hχ]
    set χ' := Linking.cocycleHom ha' (i (μ' 1))
    constructor
    · intro hc
      obtain ⟨δ⟩ : Nonempty (Path (i (μ 1)) (i (μ' 1))) := ⟨PathConnectedSpace.somePath _ _⟩
      refine (loopValue_eq_one_iff ha' (Linking.inducesHom_cocycleHom ha' (i (μ 1))) δ _).2 ?_
      show χ _ = 1
      rw [hval]
      simp [f, hc, zpowersHom_apply]
    · intro h
      have h1 : χ'.rangeRestrict = 1 := eq_one_of_comp_map_eq_one i hbij.2 (μ' 1) _
        (hμ'.2 χ'.range _ (Subtype.ext h))
      obtain ⟨δ⟩ : Nonempty (Path (i (μ' 1)) (i (μ 1))) := ⟨PathConnectedSpace.somePath _ _⟩
      show χ (FundamentalGroup.map i (μ 1) (loopClass μ)) = 1
      exact (loopValue_eq_one_iff ha' (Linking.inducesHom_cocycleHom ha' (i (μ' 1))) δ _).2
        (congrArg Subtype.val (DFunLike.congr_fun h1 _))

end FarTopology.Rank

end
