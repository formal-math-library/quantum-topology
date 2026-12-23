/-
The isomorphisms of two certified lattices and the families of their actions on the ends.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.ConstantFamilies
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.LatticeEnds

/-!
# Complete lists of isomorphisms of lattices

When every pair of tuples from the lists of large certificates is either realised by a listed
isomorphism or by none, every isomorphism that keeps the torsion-free subgroup is a listed one
followed by an inner automorphism.  The actions of the listed ones on the marked ends are then
constant families that describe the actions of all, and the index of the listed one is known.

## Main results

* `LowDimensionalTopology.LatticeData.IsCertificate.exists_conj_eq`: completeness of a list.
* `LowDimensionalTopology.LatticeData.IsCertificate.exists_index`,
  `LowDimensionalTopology.LatticeData.IsCertificate.describes_constFamilies`: the families.
-/

open Real Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord
open LowDimensionalTopology.GraphSystems LowDimensionalTopology.AffineGluing

noncomputable section

namespace LowDimensionalTopology

namespace LatticeData

variable {G G' J J' I I' : Type*} [Group G] [Group G'] {D : LatticeData G J}
  {D' : LatticeData G' J'} {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
  {ρ' : G' →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} {K : Subgroup G}
  {K' : Subgroup G'}

namespace IsCertificate

/-- **A list that meets every pair of short tuples is complete up to inner automorphisms.** -/
theorem exists_conj_eq [Finite J] [Finite J'] [K.Normal] [K.FiniteIndex] [K'.Normal]
    [K'.FiniteIndex] (htf : ∀ g ∈ K, IsOfFinOrder g → g = 1)
    (htf' : ∀ g ∈ K', IsOfFinOrder g → g = 1) {L : LatticeData G I} {L' : LatticeData G' I'}
    (h : D.IsCertificate ρ K) (h' : D'.IsCertificate ρ' K') (hsmall : D.IsSmallFor D' ρ)
    (hL : L.IsCertificate ρ K) (hL' : L'.IsCertificate ρ' K') (hc : L.center = D.center)
    (hc' : L'.center = D'.center) (S : Finset G) (S' : Finset G')
    (hS : ∀ s ∈ S, D'.bigRadius ^ 2 * cosh (dist (ρ s D.center) D.center) ≤ L'.twiceCosh)
    (hS' : ∀ s ∈ S', D'.bigRadius ^ 2 * cosh (dist (ρ' s D'.center) D'.center) ≤ L.twiceCosh)
    (hgen : Subgroup.closure (S : Set G) = ⊤) {ι : Type*} (ψ : ι → G ≃* G')
    (hlist : ∀ φ : G ≃* G', K.map φ.toMonoidHom = K' → (∀ s ∈ S, φ s ∈ L'.nearList) →
      (∀ s ∈ S', φ.symm s ∈ L.nearList) → ∃ k, ∀ s ∈ S, ψ k s = φ s)
    (φ : G ≃* G') (hK : K.map φ.toMonoidHom = K') :
    ∃ (k : ι) (x : G'), ∀ g, φ g = x * ψ k g * x⁻¹ := by
  obtain ⟨γ, h1, h2⟩ :=
    h.exists_conj_mem_list htf htf' h' hsmall hL hL' hc hc' S S' hS hS' φ hK
  have hK' : K.map (φ.trans (MulAut.conj γ⁻¹)).toMonoidHom = K' := by
    rw [show (φ.trans (MulAut.conj γ⁻¹)).toMonoidHom =
      (MulAut.conj γ⁻¹).toMonoidHom.comp φ.toMonoidHom from rfl, ← Subgroup.map_map, hK]
    exact Subgroup.Normal.map_conj_eq K' γ⁻¹
  obtain ⟨k, hk⟩ := hlist (φ.trans (MulAut.conj γ⁻¹)) hK'
    (fun s hs => by simpa using h1 s hs) (fun s hs => by simpa using h2 s hs)
  refine ⟨k, γ, fun g => ?_⟩
  have he : (ψ k).toMonoidHom = (φ.trans (MulAut.conj γ⁻¹)).toMonoidHom :=
    MonoidHom.eq_of_eqOn_dense hgen fun s hs => hk s hs
  rw [show ψ k g = (φ.trans (MulAut.conj γ⁻¹)) g from DFunLike.congr_fun he g]
  simp [mul_assoc]

variable {ends ends' : List ℕ} {m : ℕ → MarkedEnd G} {m' : ℕ → MarkedEnd G'}
  {ι : Type*} {ψ : ι → G ≃* G'} {data : ι → EndData}

/-- **The actions of an isomorphism on the ends are those of the listed one of its class.** -/
theorem exists_index (h' : D'.IsCertificate ρ' K') (hm' : D'.Marks ends' m')
    (hends : ∀ k, ∀ a ∈ data k, a.1.1 ∈ ends)
    (hdata : ∀ k, ∀ a ∈ data k, a.1.2 ∈ ends' ∧
      (m a.1.1).ActsBy (ψ k).toMonoidHom (m' a.1.2) (const a.2))
    (hcomplete : ∀ φ : G ≃* G', K.map φ.toMonoidHom = K' →
      ∃ (k : ι) (x : G'), ∀ g, φ g = x * ψ k g * x⁻¹)
    {φ : G ≃* G'} (hK : K.map φ.toMonoidHom = K') {σ : ℕ → ℕ}
    {M : ℕ → Matrix (Fin 2) (Fin 2) ℤ}
    (hact : ∀ e ∈ ends, σ e ∈ ends' ∧ (m e).ActsBy φ.toMonoidHom (m' (σ e)) (M e)) :
    ∃ k, (∃ x, ∀ g, φ g = x * ψ k g * x⁻¹) ∧
      ∀ a ∈ data k, σ a.1.1 = a.1.2 ∧ M a.1.1 = const a.2 := by
  obtain ⟨k, x, hx⟩ := hcomplete φ hK
  refine ⟨k, ⟨x, hx⟩, fun a ha => ?_⟩
  obtain ⟨hσ, hM⟩ := hact _ (hends k a ha)
  exact h'.actsBy_unique hm' hσ (hdata k a ha).1 hM ((hdata k a ha).2.conj hx)

/-- **The families of a certified pair of lattices** describe the isomorphisms that keep the
torsion-free subgroup. -/
theorem describes_constFamilies (h' : D'.IsCertificate ρ' K') (hm' : D'.Marks ends' m')
    {l : List ι} (hl : ∀ k, k ∈ l) (hψ : ∀ k, K.map (ψ k).toMonoidHom = K')
    (hnodup : ∀ k, ((data k).map fun a => a.1.1).Nodup)
    (hends : ∀ k e, (∃ a ∈ data k, a.1.1 = e) ↔ e ∈ ends)
    (hdata : ∀ k, ∀ a ∈ data k, a.1.2 ∈ ends' ∧
      (m a.1.1).ActsBy (ψ k).toMonoidHom (m' a.1.2) (const a.2))
    (hcomplete : ∀ φ : G ≃* G', K.map φ.toMonoidHom = K' →
      ∃ (k : ι) (x : G'), ∀ g, φ g = x * ψ k g * x⁻¹) :
    Describes (fun σ M => ∃ φ : G ≃* G', K.map φ.toMonoidHom = K' ∧
        ∀ e ∈ ends, σ e ∈ ends' ∧ (m e).ActsBy φ.toMonoidHom (m' (σ e)) (M e))
      ends ((l.map data).map constFamily) :=
  GraphSystems.describes_constFamilies (List.forall_mem_map.2 fun k _ => hnodup k)
    (List.forall_mem_map.2 fun k _ => hends k)
    (List.forall_mem_map.2 fun k _ σ M h => ⟨ψ k, hψ k, fun e he => by
      obtain ⟨a, ha, rfl⟩ := (hends k e).2 he
      obtain ⟨hσ, hM⟩ := h a ha
      rw [hσ, hM]
      exact hdata k a ha⟩)
    fun σ M ⟨φ, hK, hact⟩ => by
      obtain ⟨k, -, hk⟩ := h'.exists_index hm' (fun k a ha => (hends k _).1 ⟨a, ha, rfl⟩)
        hdata hcomplete hK hact
      exact ⟨data k, List.mem_map_of_mem (hl k), hk⟩

end IsCertificate

end LatticeData

end LowDimensionalTopology
