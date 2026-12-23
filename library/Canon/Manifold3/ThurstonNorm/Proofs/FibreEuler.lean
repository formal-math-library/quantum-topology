/-
The Euler characteristic of the fibre of a forward map and the norm of its class.
-/
import Canon.Bridge.Proofs.Surface.EulerChar
import Canon.Lemmas.CircleFibration.Components
import Canon.Lemmas.CircleFibration.FundamentalGroup
import Canon.Lemmas.CircleFibration.SphereDiscFibre
import Canon.Lemmas.CircleFibration.FibreType
import Canon.Lemmas.CircleFibration.NormLowerBound
import Canon.Lemmas.CircleFibration.WindingClass
import Canon.Manifold3.ThurstonNorm.Proofs.ForwardField
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerComponents
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Surface.ChiMinus

/-!
# The fibre of a forward map computes the norm of its class

The fibre of a map to the circle that is forward along a field has homeomorphic components of one
type `(g, n)`, so it has Euler characteristic `χ = d (2 - 2 g - n)`, and it realises the Thurston
norm, which is therefore the negative part of `χ`.  A positive `χ` needs spherical or disc
components, and then the class is injective on the fundamental group.

## Main results

* `Circle.nonempty_homeomorph_fibre_of_angularSpeed_pos`: all fibres are homeomorphic.
* `Manifold3.exists_fibre_pieces`, `Manifold3.exists_hasChiMinus_fibre_eq_norm`: the fibre of a
  forward map realises the norm, in pieces of one type.
* `Manifold3.exists_hasEulerChar_fibre`: the norm from the Euler characteristic of a fibre.
-/

open scoped Topology Manifold ContDiff
open Set

namespace Circle

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W]

/-- The flow of a forward field carries every fibre to every other. -/
theorem nonempty_homeomorph_fibre_of_angularSpeed_pos {g : W → Circle}
    (hg : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ))
    {v : (x : W) → TangentSpace (𝓡∂ n) x}
    (hv : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ n) W)))
    (htan : ∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (v x) 0 = 0)
    (hpos : ∀ x, 0 < angularSpeed (𝓡∂ n) g x (v x)) (a b : Circle) :
    Nonempty (↥(g ⁻¹' {a}) ≃ₜ ↥(g ⁻¹' {b})) := by
  have hw1 : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent 1 (fun x => (⟨x,
      (angularSpeed (𝓡∂ n) g x (v x))⁻¹ • v x⟩ : TangentBundle (𝓡∂ n) W)) :=
    (((contMDiff_angularSpeed hg hv).inv₀ fun x => (hpos x).ne').of_le (by simp)).smul_section
      (hv.of_le (by simp))
  obtain ⟨Θ, hΘc, hΘ0, hΘ, hΘadd⟩ := Manifold.exists_continuous_flow_of_tangent hw1 fun x hx =>
    mul_eq_zero_of_right _ (htan x hx)
  have h1 : ∀ t x, g (Θ t x) = Circle.exp t * g x := fun t x => by
    rw [apply_eq_exp_mul_of_angularSpeed_eq_one (hg.of_le (by simp))
      (fun y => (angularSpeed_smul g y _ (show EuclideanSpace ℝ (Fin n) from v y)).trans
        (inv_mul_cancel₀ (hpos y).ne')) (hΘ x) t, hΘ0]
  obtain ⟨t, ht⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ (b * a⁻¹))
  have hs : ∀ s : ℝ, Continuous (Θ s) := fun s =>
    hΘc.comp (continuous_const.prodMk continuous_id)
  refine ⟨(({ toFun := Θ t
              invFun := Θ (-t)
              left_inv := fun x => by rw [← hΘadd, neg_add_cancel, hΘ0]
              right_inv := fun x => by rw [← hΘadd, add_neg_cancel, hΘ0]
              continuous_toFun := hs t
              continuous_invFun := hs (-t) } : W ≃ₜ W)).subtype fun x => ?_⟩
  show g x = a ↔ g (Θ t x) = b
  rw [h1, ht.2, mul_assoc, mul_eq_left, inv_mul_eq_one]
  exact eq_comm

end Circle

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}

/-- **The pieces of a fibre.**  The fibre through the base point of a map forward along a field
is cut into surfaces of one type, that of the component of the base point, and their complexities
add up to the norm of the class. -/
theorem exists_fibre_pieces (o : Manifold.Orientation (𝓡∂ 3) N) {g : C(N, Circle)}
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ))
    {v : (x : N) → TangentSpace (𝓡∂ 3) x}
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
    (hpos : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) g x (v x))
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) = φ γ) :
    ∃ (d G n : ℕ) (C : Fin d → Set ↥(g ⁻¹' {g x₀})), (∀ i, IsOpen (C i)) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧ ⋃ i, C i = univ ∧
      (∀ i, Surface.IsOfType (C i) G n 0) ∧
      Surface.IsOfType ↥(connectedComponentIn (g ⁻¹' {g x₀}) x₀) G n 0 ∧
      thurstonNormOfHom φ = ((d * Surface.chiMinusOfType G n : ℕ) : ℕ∞) := by
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hf := Circle.exists_trivialization_of_angularSpeed_pos hg hv htan hpos
  have hφ1 := Circle.ne_one_of_trivializations g hf hφ
  obtain ⟨Φ, m, hΦ⟩ := Topology.CircleBundle.exists_isUnwrapping g hf x₀
  obtain ⟨hcard, hopen, htrans⟩ :=
    Topology.CircleBundle.card_connectedComponents_fibre g hΦ hφ hφ1
  have htrans' : ∀ y z : ↥(g ⁻¹' {g x₀}), ∃ e : ↥(g ⁻¹' {g x₀}) ≃ₜ ↥(g ⁻¹' {g x₀}),
      e y ∈ connectedComponent z := fun y z =>
    let ⟨j, hj⟩ := htrans y z
    ⟨m ^ j, hj⟩
  obtain ⟨c, hc⟩ := Circle.exists_hasChiMinus_fibre o hg (g x₀) fun x _ =>
    ⟨v x, htan x, (hpos x).ne'⟩
  obtain ⟨G, n, k, C, hk, hCo, hCd, hCu, hCt, hC₀⟩ :=
    hc.exists_cover_isOfType htrans' ⟨x₀, rfl⟩
  obtain ⟨j₀⟩ := Topology.CircleBundle.nonempty_homeomorph_connectedComponentIn
    (F := g ⁻¹' {g x₀}) (x := x₀) rfl
  rw [hcard] at hk
  have hchi : Surface.HasChiMinus ↥(g ⁻¹' {g x₀}) (k * Surface.chiMinusOfType G n) :=
    ⟨k, C, fun _ => G, fun _ => n, hCo, hCd, hCu, hCt, by simp⟩
  refine ⟨k, G, n, C, hCo, hCd, hCu, hCt, hC₀.of_homeomorph j₀, le_antisymm
    (Topology.CircleBundle.thurstonNormOfHom_le_of_hasChiMinus_fibre g hf hφ hchi) ?_⟩
  refine le_iInf fun S => le_iInf fun d => le_iInf fun hS => le_iInf fun hd => ?_
  exact_mod_cast Topology.CircleBundle.mul_chiMinusOfType_le_of_isDualSurface x₀ φ g hf hφ
    (hk ▸ hcard) hopen htrans' (hC₀.of_homeomorph j₀) hS hd

/-- Every fibre of a forward map realises the norm. -/
theorem exists_hasChiMinus_fibre_eq_norm (o : Manifold.Orientation (𝓡∂ 3) N) {g : C(N, Circle)}
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ))
    {v : (x : N) → TangentSpace (𝓡∂ 3) x}
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
    (hpos : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) g x (v x))
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) = φ γ) (b : Circle) :
    ∃ c : ℕ, Surface.HasChiMinus ↥(g ⁻¹' {b}) c ∧ thurstonNormOfHom φ = c := by
  obtain ⟨d, G, n, C, hCo, hCd, hCu, hCt, -, hnorm⟩ :=
    exists_fibre_pieces o hg hv htan hpos hφ
  obtain ⟨e⟩ := Circle.nonempty_homeomorph_fibre_of_angularSpeed_pos hg hv htan hpos (g x₀) b
  exact ⟨_, Surface.HasChiMinus.of_homeomorph
    ⟨d, C, fun _ => G, fun _ => n, hCo, hCd, hCu, hCt, by simp⟩ e, hnorm⟩

/-- **The fibre of a forward map computes the norm.**  Every fibre of a map forward along a field
has an Euler characteristic `χ`, the norm of the class is `max (-χ) 0`, and if `χ > 0` the class
is injective on the fundamental group. -/
theorem exists_hasEulerChar_fibre (o : Manifold.Orientation (𝓡∂ 3) N) {g : C(N, Circle)}
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ))
    {v : (x : N) → TangentSpace (𝓡∂ 3) x}
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
    (hpos : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) g x (v x))
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) = φ γ) (b : Circle) :
    ∃ χ : ℤ, Canon.HasEulerChar ↥(g ⁻¹' {b}) χ ∧
      thurstonNormOfHom φ = ((-χ).toNat : ℕ∞) ∧ (0 < χ → Function.Injective φ) := by
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨k, G, n, C, hCo, hCd, hCu, hCt, hC, hnorm⟩ :=
    exists_fibre_pieces o hg hv htan hpos hφ
  obtain ⟨Φ, m, hΦ⟩ := Topology.CircleBundle.exists_isUnwrapping g
    (Circle.exists_trivialization_of_angularSpeed_pos hg hv htan hpos) x₀
  have hEuler : Canon.HasEulerChar ↥(g ⁻¹' {g x₀}) (k * (2 - 2 * (G : ℤ) - n)) := by
    have h := Canon.HasEulerChar.iUnion_sum C hCo Finset.univ (hCd.set_pairwise _)
      (fun _ => 2 - 2 * (G : ℤ) - n) fun j _ => (hCt j).hasEulerChar
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h.of_homeomorph
      ((Homeomorph.setCongr (by simpa using hCu)).trans (Homeomorph.Set.univ _))
  obtain ⟨e⟩ := Circle.nonempty_homeomorph_fibre_of_angularSpeed_pos hg hv htan hpos (g x₀) b
  refine ⟨_, hEuler.of_homeomorph e, ?_, fun hχ => ?_⟩
  · have h1 : (-((k : ℤ) * (2 - 2 * (G : ℤ) - n))).toNat = k * Surface.chiMinusOfType G n := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      rcases le_or_gt (2 * G + n) 2 with h | h
      · rw [show Surface.chiMinusOfType G n = 0 by simp [Surface.chiMinusOfType]; omega, mul_zero]
        have : 0 ≤ (k : ℤ) * (2 - 2 * (G : ℤ) - n) := mul_nonneg (by positivity) (by omega)
        omega
      · rw [Surface.chiMinusOfType, ← mul_neg,
          show -(2 - 2 * (G : ℤ) - n) = ((2 * G + n - 2 : ℕ) : ℤ) by omega, ← Nat.cast_mul,
          Int.toNat_natCast]
    rw [h1, hnorm]
  · have hG : G = 0 ∧ n ≤ 1 := by
      have := pos_of_mul_pos_right hχ (Int.natCast_nonneg k)
      omega
    have : SimplyConnectedSpace ↥(connectedComponentIn (g ⁻¹' {g x₀}) x₀) := by
      obtain ⟨rfl, hn⟩ := hG
      interval_cases n
      · have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
          EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
        obtain ⟨h⟩ := hC.nonempty_homeomorph_sphere
        exact h.toHomotopyEquiv.simplyConnectedSpace
      · have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
          (convex_closedBall (0 : ℂ) 1).contractibleSpace (Metric.nonempty_closedBall.2 zero_le_one)
        obtain ⟨h⟩ := hC.nonempty_homeomorph_complexClosedBall
        have := h.contractibleSpace
        infer_instance
    obtain ⟨-, hrange⟩ := Topology.CircleBundle.injective_map_component_and_range_eq_ker g hΦ hφ
    refine (MonoidHom.ker_eq_bot_iff φ).1 ?_
    rw [← hrange, MonoidHom.range_eq_map, Subsingleton.elim (⊤ : Subgroup (FundamentalGroup _ _)) ⊥,
      Subgroup.map_bot]

end Manifold3
