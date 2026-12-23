/-
The intersection numbers of classes across the seam.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.Seam.Center
import Canon.Lemmas.TopologicalTheories.Rank.Base.Seam.Classes
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Nondegenerate

/-!
# Intersection numbers of classes across the seam

The supports of the classes of disjoint sets meet only in the half ball, where both are cones of
bounds of their bands.  So their intersection number is a value on the sphere: a fixed unit times
the product of the bound of the first with the band of the second.

## Main results

* `FarTopology.Rank.Base.IsSeamGlued.exists_seamClasses`: the classes and their pairing.
-/

open Set Metric Topology AlgebraicTopology SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.InfiniteRank
open scoped Manifold

noncomputable section

namespace FarTopology.Rank.Base

open Knot.CappedTube (Sphere₃)
open Surface (StandardCut.carrier)

variable {L : Knot.Link (𝓡 3) Sphere₃ 1} {T : Knot.Tube L} {g : ℕ}
  {β : C(StandardCut.carrier g × ℝ, T.exterior)} {W : Type} [TopologicalSpace W]
  {j : C(Ball₄, W)} {j₂ : C(Manifold3.smoothHandlebody g × Circle, W)}
  {Γ : Type} [Group Γ] {a : singularCochain W Γ 1}
  {r : C(seamNhd β j j₂, Manifold3.smoothHandlebody g × Circle)}

/-- The value of the product with a zero cochain on the left. -/
theorem cupValue_zero_left {X : Type} [TopologicalSpace X] (b : singularCochain X Γ 1) (p q n : ℕ)
    (c : singularChain X n) (ψ : singularCochain X (MonoidAlgebra ℂ Γ) q) :
    cupValue b p q n c 0 ψ = 0 := by
  rw [← sub_self (0 : singularCochain X (MonoidAlgebra ℂ Γ) p), cupValue_sub_left, sub_self]

/-- The value of the product on a chain, as a map of groups of chains. -/
theorem cupValue_add_chain {X : Type} [TopologicalSpace X] (b : singularCochain X Γ 1) (p q n : ℕ)
    (c d : singularChain X n) (φ : singularCochain X (MonoidAlgebra ℂ Γ) p)
    (ψ : singularCochain X (MonoidAlgebra ℂ Γ) q) :
    cupValue b p q n (c + d) φ ψ = cupValue b p q n c φ ψ + cupValue b p q n d φ ψ := by
  simp only [cupValue_apply, map_add]

/-- The value of the product on a multiple of a chain. -/
theorem cupValue_zsmul_chain {X : Type} [TopologicalSpace X] (b : singularCochain X Γ 1)
    (p q n : ℕ) (m : ℤ) (c : singularChain X n) (φ : singularCochain X (MonoidAlgebra ℂ Γ) p)
    (ψ : singularCochain X (MonoidAlgebra ℂ Γ) q) :
    cupValue b p q n (m • c) φ ψ = m • cupValue b p q n c φ ψ := by
  simp only [cupValue_apply, map_zsmul]

/-- The value of the product of two cocycles on the boundary of a chain is zero. -/
theorem cupValue_boundary_eq_zero {X : Type} [TopologicalSpace X] {b : singularCochain X Γ 1}
    (hb : IsGroupCocycle b) {p q : ℕ} (w : singularChain X (p + q + 1))
    {φ : singularCochain X (MonoidAlgebra ℂ Γ) p} {ψ : singularCochain X (MonoidAlgebra ℂ Γ) q}
    (hφ : equivariantCoboundary b φ = 0) (hψ : equivariantCoboundary b ψ = 0) :
    cupValue b p q (p + q) (singularChainBoundary X (p + q + 1) w) φ ψ = 0 := by
  rw [cupValue_singularChainBoundary hb, hφ, hψ, map_zero, smul_zero, add_zero, cupValue_zero_left]

/-- **The intersection number of two classes with disjoint sets.** -/
theorem IsSeamClass.equivariantPairing_eq [T2Space W] [CompactSpace W] (h : IsSeamGlued β j j₂)
    (ha : IsGroupCocycle a) (haj : pullCochain j a = fun _ => 1)
    {Z Z' : Set (Manifold3.smoothHandlebody g × Circle)} (hZ : IsAdmissible Z)
    {z zR v : singularChain W 4} {w : singularChain W 5} {zB : singularChain Ball₄ 4}
    (hzB : zB ∈ singularChainsIn Ball₄ {b | ‖(b : EuclideanSpace ℝ (Fin 4))‖ < 3 / 4} 4)
    (hv : v ∈ singularChainsIn W (boundary 4 W) 4)
    (hR : zR ∈ singularChainsIn W (support β j j₂ Z)ᶜ 4 ⊔
      singularChainsIn W (support β j j₂ Z')ᶜ 4)
    (hw : singularChainBoundary W 5 w = z - singularChainPush 4 j zB - zR - v)
    {e₀ : singularChain punctured 3}
    (he₀ : singularChainPush 3 ((ContinuousMap.id Ball₄).restrict punctured) e₀ =
      singularChainBoundary Ball₄ 4 zB)
    {x x' : singularCochain (Manifold3.smoothHandlebody g × Circle) (MonoidAlgebra ℂ Γ) 2}
    {l l' : singularCochain Sphere₃ (MonoidAlgebra ℂ Γ) 1}
    {φ φ' : singularCochain W (MonoidAlgebra ℂ Γ) 2} (hφ : IsSeamClass r a Z x l φ)
    (hφ' : IsSeamClass r a Z' x' l' φ') :
    equivariantPairing a z φ φ' = cupValue (fun _ => (1 : Γ)) 1 2 3
      (singularChainPush 3 direction e₀) l (equivariantCoboundary (fun _ => (1 : Γ)) l') := by
  have hφb : φ ∈ vanishingCochains (boundary 4 W) 2 := (hφ.mem_equivariantCocycles h hZ).1
  -- the parts off the centre
  obtain ⟨zS, hzS, zS', hzS', hsum⟩ := Submodule.mem_sup.1 hR
  have hz : z = singularChainBoundary W 5 w + singularChainPush 4 j zB + zR + v := by
    rw [hw]
    abel
  have hB : cupValue a 2 2 4 (singularChainBoundary W 5 w) φ φ' = 0 :=
    cupValue_boundary_eq_zero ha (p := 2) (q := 2) w hφ.1 hφ'.1
  rw [equivariantPairing_eq_cupValue, hz, cupValue_add_chain, cupValue_add_chain,
    cupValue_add_chain, hB, ← hsum, cupValue_add_chain, cupValue_eq_zero_of_left hzS hφ.2.2.2,
    cupValue_eq_zero_of_right hzS' φ hφ'.2.2.2, cupValue_eq_zero_of_left hv hφb, zero_add,
    add_zero, add_zero, add_zero]
  -- the inner chain
  have hmaps : MapsTo j {b | ‖(b : EuclideanSpace ℝ (Fin 4))‖ < 3 / 4} (range j₂)ᶜ :=
    fun b hb => h.notMem_range_solid (lt_of_lt_of_le hb (by norm_num))
  have hres : ∀ {φ₀ : singularCochain W (MonoidAlgebra ℂ Γ) 2}
      {ψ : singularCochain Ball₄ (MonoidAlgebra ℂ Γ) 2},
      φ₀ - Rho.extendCochain j ψ ∈ vanishingCochains (range j₂)ᶜ 2 →
        pullCochain j φ₀ - ψ ∈
          vanishingCochains {b : Ball₄ | ‖(b : EuclideanSpace ℝ (Fin 4))‖ < 3 / 4} 2 := by
    intro φ₀ ψ h₀
    have h₁ : pullCochain j φ₀ - pullCochain j (Rho.extendCochain j ψ) ∈
        vanishingCochains {b : Ball₄ | ‖(b : EuclideanSpace ℝ (Fin 4))‖ < 3 / 4} 2 :=
      Rho.pullCochain_mem_vanishingCochains j hmaps h₀
    rwa [Rho.pullCochain_extendCochain h.isClosedEmbedding_ball.isEmbedding] at h₁
  have e₁ : cupValue a 2 2 4 (singularChainPush 4 j zB) φ φ' =
      cupValue (pullCochain j a) 2 2 4 zB (pullCochain j φ) (pullCochain j φ') :=
    cupValue_map j 2 2 zB φ φ'
  rw [e₁, haj, cupValue_congr_left hzB (hres hφ.2.2.1),
    cupValue_congr_right hzB _ (hres hφ'.2.2.1)]
  have h1 : IsGroupCocycle (fun _ => (1 : Γ) : singularCochain Ball₄ Γ 1) := fun _ => one_mul 1
  have hst := cupValue_singularChainBoundary h1 1 2 zB (radialCochain l)
    (equivariantCoboundary (fun _ => (1 : Γ)) (radialCochain l'))
  rw [twistedCoboundary_twistedCoboundary h1, map_zero, smul_zero, add_zero] at hst
  rw [← hst]
  -- the trace on the sphere
  have e₂ : cupValue (fun _ => (1 : Γ)) 1 2 3
      (singularChainPush 3 ((ContinuousMap.id Ball₄).restrict punctured) e₀) (radialCochain l)
        (equivariantCoboundary (fun _ => (1 : Γ)) (radialCochain l')) =
      cupValue (fun _ => (1 : Γ)) 1 2 3 e₀
        (pullCochain ((ContinuousMap.id Ball₄).restrict punctured) (radialCochain l))
        (pullCochain ((ContinuousMap.id Ball₄).restrict punctured)
          (equivariantCoboundary (fun _ => (1 : Γ)) (radialCochain l'))) :=
    cupValue_map _ 1 2 e₀ _ _
  rw [show singularChainBoundary Ball₄ (1 + 2 + 1) zB =
    singularChainPush 3 ((ContinuousMap.id Ball₄).restrict punctured) e₀ from he₀.symm]
  refine e₂.trans ?_
  rw [restrict_radialCochain, restrict_coboundary_radialCochain]
  have e₃ : cupValue (fun _ => (1 : Γ)) 1 2 3 (singularChainPush 3 direction e₀) l
        (equivariantCoboundary (fun _ => (1 : Γ)) l') =
      cupValue (pullCochain direction (fun _ => (1 : Γ))) 1 2 3 e₀ (pullCochain direction l)
        (pullCochain direction (equivariantCoboundary (fun _ => (1 : Γ)) l')) :=
    cupValue_map (a := fun _ => (1 : Γ)) direction 1 2 e₀ l
      (equivariantCoboundary (fun _ => (1 : Γ)) l')
  exact e₃.symm

/-- **The classes across the seam and their intersection numbers.** -/
theorem IsSeamGlued.exists_seamClasses [T2Space W] [CompactSpace W] (h : IsSeamGlued β j j₂)
    (ha : IsGroupCocycle a) (haj : pullCochain j a = fun _ => 1) {z : singularChain W 4}
    (hz : IsRelativeFundamentalCycle z) {O : singularChain Sphere₃ 3 → Sphere₃ → Prop}
    (hO : IsOrientation O) {ι : Type} [Finite ι]
    {Z : ι → Set (Manifold3.smoothHandlebody g × Circle)} (hZ : ∀ k, IsAdmissible (Z k))
    {x : ι → singularCochain (Manifold3.smoothHandlebody g × Circle) (MonoidAlgebra ℂ Γ) 2}
    (hx : ∀ k, equivariantCoboundary (pullCochain j₂ a) (x k) = 0)
    (hxZ : ∀ k, x k ∈ vanishingCochains (Z k)ᶜ 2)
    {l : ι → singularCochain Sphere₃ (MonoidAlgebra ℂ Γ) 1}
    {w : ι → singularCochain Sphere₃ (MonoidAlgebra ℂ Γ) 2}
    (hlw : ∀ k, equivariantCoboundary (fun _ => (1 : Γ)) (l k) = w k)
    (hwZ : ∀ k, w k ∈ vanishingCochains (seamImage β (Z k))ᶜ 2)
    (hband : ∀ k, pullCochain ((bandSphere β).restrict (seamInterior g)) (w k) =
      pullCochain ((bandSolid g).restrict (seamInterior g)) (x k)) :
    ∃ (s : ℤ) (c : singularChain Sphere₃ 3) (φ : ι → singularCochain W (MonoidAlgebra ℂ Γ) 2),
      IsUnit s ∧ IsOrientedFundamentalChain O univ c ∧
      (∀ k k', Disjoint (Z k) (Z k') → c ∈ singularChainsIn Sphere₃ (seamImage β (Z k))ᶜ 3 ⊔
        singularChainsIn Sphere₃ (seamImage β (Z k'))ᶜ 3) ∧
      (∀ k, φ k ∈ equivariantCocycles a (boundary 4 W)) ∧
      (∀ k k', Disjoint (Z k) (Z k') → equivariantPairing a z (φ k) (φ k') =
        s • cupValue (fun _ => (1 : Γ)) 1 2 3 c (l k) (w k')) ∧
      ∀ k k' (Z'' : Set (Manifold3.smoothHandlebody g × Circle))
        (η : singularCochain (Manifold3.smoothHandlebody g × Circle) (MonoidAlgebra ℂ Γ) 1),
        IsAdmissible Z'' → η ∈ vanishingCochains Z''ᶜ 1 →
        equivariantCoboundary (pullCochain j₂ a) η = x k' - x k →
          ∃ θ ∈ vanishingCochains (boundary 4 W) 1,
            equivariantCoboundary a θ = φ k' - φ k := by
  obtain ⟨r, hra, hr₂, hr₁⟩ := h.exists_retraction_cocycle ha haj
  choose φ hφ using fun k => h.exists_isSeamClass ha haj hra hr₂ hr₁ (hZ k) (hx k) (hxZ k)
    (hlw k) (hwZ k) (hband k)
  obtain ⟨zB, zR, v, w₀, hzB, hv, hR, hRS, hw₀, hd⟩ := h.exists_central_split hz hZ
  obtain ⟨e₀, he₀, hde₀, he⟩ := h.exists_trace hZ hR hRS hd
  obtain ⟨m, hm, hfund⟩ := h.exists_isUnit_trace hz hzB hv hR hw₀ he₀ hde₀ hO
  refine ⟨m, _, φ, hm, hfund, fun k k' hkk => Submodule.smul_mem _ m (he k k' hkk),
    fun k => (hφ k).mem_equivariantCocycles h (hZ k), fun k k' hkk => ?_,
    fun k k' Z'' η hZ'' hη hd' => ?_⟩
  · rw [cupValue_zsmul_chain, smul_smul, Int.isUnit_mul_self hm, one_zsmul, ← hlw k']
    exact (hφ k).equivariantPairing_eq h ha haj (hZ k) hzB hv (hRS k k' hkk) hw₀ he₀ (hφ k')
  · exact (hφ k).exists_primitive_sub h ha haj hra hr₂ hr₁ (hZ k) (hZ k') hZ''
      ((hlw k).symm ▸ hwZ k) ((hlw k').symm ▸ hwZ k') ((hlw k).symm ▸ hband k)
      ((hlw k').symm ▸ hband k') (hφ k') hη hd'

end FarTopology.Rank.Base

end
