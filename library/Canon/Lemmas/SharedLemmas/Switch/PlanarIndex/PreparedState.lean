/-
Representations obtained from a product state by an automorphism cut at every slope.
-/
import Canon.Lemmas.SharedLemmas.Switch.PlanarIndex.ConeDecomposition
import Canon.Lemmas.SharedLemmas.Switch.PlanarIndex.Stability
import Canon.Lemmas.SharedLemmas.Switch.PlanarIndex.Transport

/-!
# Cuttable automorphisms

An automorphism is cuttable when for every positive slope it is, up to an inner automorphism, a
decomposition along the two cuts of that slope.  After composing an irreducible representation
with a product vector with such an automorphism every cone is a frame, so the cocycle of cone
data is defined and its class does not depend on the cone or on the data; a further automorphism
cut compatibly with a symmetry carries cone data to cone data with the same cocycle.

## Main results

* `SharedLemmas.Quantum.Lattice.IsCuttable.isConeFrame`: the frames.
* `SharedLemmas.Quantum.Lattice.IsCuttable.exists_coboundary`: independence of the cone and of the
  data.
* `SharedLemmas.Quantum.Lattice.IsCuttableWith.exists_moved_data`: stability.
-/

open SharedLemmas Quantum.Lattice SharedLemmas.Quantum.Lattice.IsQuasiLocalAlgebra
open scoped InnerProductSpace

universe u

namespace SharedLemmas.Quantum.Lattice

variable {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι}
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- At every slope `α` is an inner automorphism after a decomposition along the two cuts. -/
def IsCuttable (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (α : A ≃⋆ₐ[ℂ] A) : Prop :=
  ∀ s : ℝ, 0 < s → ∃ (u : unitary A) (σ τ : A ≃⋆ₐ[ℂ] A), IsConePair hι s σ τ ∧
    α = Unitary.conjStarAlgAut ℂ A u * (σ * τ)

/-- At every slope `α` has such a decomposition commuting with the automorphisms of `B`. -/
def IsCuttableWith (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (B : Set (A ≃⋆ₐ[ℂ] A))
    (α : A ≃⋆ₐ[ℂ] A) : Prop :=
  ∀ s : ℝ, 0 < s → ∃ (u : unitary A) (σ τ : A ≃⋆ₐ[ℂ] A), IsConePair hι s σ τ ∧
    (∀ b ∈ B, Commute σ b ∧ Commute τ b) ∧ α = Unitary.conjStarAlgAut ℂ A u * (σ * τ)

/-- A compatible decomposition is a decomposition. -/
theorem IsCuttableWith.isCuttable {B : Set (A ≃⋆ₐ[ℂ] A)} {α : A ≃⋆ₐ[ℂ] A}
    (h : IsCuttableWith hι B α) : IsCuttable hι α := fun s hs => by
  obtain ⟨u, σ, τ, hp, -, he⟩ := h s hs
  exact ⟨u, σ, τ, hp, he⟩

/-- The unitary map of an inner automorphism in a representation. -/
theorem exists_conj_eq (π₀ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (u : unitary A) (f : A ≃⋆ₐ[ℂ] A) :
    ∃ e : H ≃ₗᵢ[ℂ] H, ∀ a, e.conjStarAlgEquiv (π₀.comp (f : A →⋆ₐ[ℂ] A) a) =
      π₀.comp ((Unitary.conjStarAlgAut ℂ A u * f : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A) a := by
  let y : unitary (H →L[ℂ] H) := ⟨π₀ u, Unitary.mem_iff.2
    ⟨by rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem u.2, map_one],
      by rw [← map_star, ← map_mul, Unitary.mul_star_self_of_mem u.2, map_one]⟩⟩
  refine ⟨Unitary.linearIsometryEquiv y, fun a => ?_⟩
  show _ = π₀ (Unitary.conjStarAlgAut ℂ A u (f a))
  rw [Unitary.conjStarAlgAut_apply, map_mul, map_mul, map_star]
  exact ContinuousLinearMap.ext fun x => rfl

/-- **Cuttable automorphisms give frames.** -/
theorem IsCuttable.isConeFrame {α : A ≃⋆ₐ[ℂ] A} (hα : IsCuttable hι α)
    {π₀ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : π₀.IsIrreducibleRep) {Ω : H} (hΩ : ‖Ω‖ = 1)
    (hprod : ∀ Γ : Set (Fin 2 → ℤ), ∀ a ∈ hι.regionAlgebra Γ, ∀ b ∈ hι.regionAlgebra Γᶜ,
      ⟪Ω, π₀ (a * b) Ω⟫_ℂ = ⟪Ω, π₀ a Ω⟫_ℂ * ⟪Ω, π₀ b Ω⟫_ℂ)
    {θ : ℝ} (hθ : 0 < θ) :
    IsConeFrame hι (π₀.comp (α : A →⋆ₐ[ℂ] A)) (slopeCone θ ∩ leftHalf)
      (slopeCone θ ∩ rightHalf) := by
  obtain ⟨u, σ, τ, hp, rfl⟩ := hα (2 * θ) (by linarith)
  obtain ⟨e, he⟩ := exists_conj_eq π₀ u (σ * τ)
  exact (hp.isConeFrame hπ hΩ hprod (by linarith)).map he

variable {G : Type*} [Group G] {β : G →* (A ≃⋆ₐ[ℂ] A)}

/-- Cone data in a cone are data in every wider one. -/
theorem IsConeData.mono {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {L R L' R' : Set (Fin 2 → ℤ)}
    {ηL ηR : G → A ≃⋆ₐ[ℂ] A} {W : G → unitary (H →L[ℂ] H)}
    (hD : IsConeData hι π L R β ηL ηR W) (hL : L ⊆ L') (hR : R ⊆ R') :
    IsConeData hι π L' R' β ηL ηR W :=
  ⟨fun g => hι.supportedAut_mono hL (hD.left_mem g),
    fun g => hι.supportedAut_mono hR (hD.right_mem g), hD.preserving, hD.implements⟩

/-- **The class does not depend on the cone or on the data.** -/
theorem IsCuttable.exists_coboundary {α : A ≃⋆ₐ[ℂ] A} (hα : IsCuttable hι α)
    {π₀ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : π₀.IsIrreducibleRep) {Ω : H} (hΩ : ‖Ω‖ = 1)
    (hprod : ∀ Γ : Set (Fin 2 → ℤ), ∀ a ∈ hι.regionAlgebra Γ, ∀ b ∈ hι.regionAlgebra Γᶜ,
      ⟪Ω, π₀ (a * b) Ω⟫_ℂ = ⟪Ω, π₀ a Ω⟫_ℂ * ⟪Ω, π₀ b Ω⟫_ℂ)
    {θ θ' : ℝ} (hθ : 0 < θ) {ηL ηR ηL' ηR' : G → A ≃⋆ₐ[ℂ] A}
    {W W' : G → unitary (H →L[ℂ] H)} {u u' : G → G → unitary (H →L[ℂ] H)}
    {c c' : G → G → G → Circle}
    (hD : IsConeData hι (π₀.comp (α : A →⋆ₐ[ℂ] A)) (slopeCone θ ∩ leftHalf)
      (slopeCone θ ∩ rightHalf) β ηL ηR W)
    (hD' : IsConeData hι (π₀.comp (α : A →⋆ₐ[ℂ] A)) (slopeCone θ' ∩ leftHalf)
      (slopeCone θ' ∩ rightHalf) β ηL' ηR' W')
    (hu : ∀ g, hι.Implements Set.univ (coneTwist β ηR g)
      ((π₀.comp (α : A →⋆ₐ[ℂ] A)).comp (hι.regionAlgebra Set.univ).subtype) (u g))
    (hu' : ∀ g, hι.Implements Set.univ (coneTwist β ηR' g)
      ((π₀.comp (α : A →⋆ₐ[ℂ] A)).comp (hι.regionAlgebra Set.univ).subtype) (u' g))
    (hc : TwistedConjugation.IsObstruction (Unitary.scalarHom H) W u c)
    (hc' : TwistedConjugation.IsObstruction (Unitary.scalarHom H) W' u' c') :
    ∃ a : G → G → Circle, ∀ g h k,
      c' g h k = c g h k * (a g h * a (g * h) k) / (a h k * a g (h * k)) := by
  have hm : ∀ t, t ≤ max θ θ' → ∀ S, slopeCone t ∩ S ⊆ slopeCone (max θ θ') ∩ S := fun t ht S =>
    Set.inter_subset_inter_left _ (slopeCone_mono ht)
  exact (hD.mono (hm θ (le_max_left _ _) _) (hm θ (le_max_left _ _) _)).exists_coboundary
    (hα.isConeFrame hπ hΩ hprod (lt_max_of_lt_left hθ))
    (hD'.mono (hm θ' (le_max_right _ _) _) (hm θ' (le_max_right _ _) _)) hu hu' hc hc'

/-- **Stability.** A cuttable automorphism that commutes, cut by cut, with the symmetry carries
cone data to cone data of the composite with the same unitaries and so the same cocycle. -/
theorem IsCuttableWith.exists_moved_data {γ : A ≃⋆ₐ[ℂ] A} {b : G → A ≃⋆ₐ[ℂ] A}
    (hγ : IsCuttableWith hι (Set.range b) γ) (hb : ∀ g, b g ∈ hι.regionPreserving)
    (hU : ∀ g, ∀ a ∈ hι.regionAlgebra upperHalf, β g a = b g a)
    (hDn : ∀ g, ∀ a ∈ hι.regionAlgebra lowerHalf, β g a = a)
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {θ : ℝ} (hθ : 0 < θ) {ηL ηR : G → A ≃⋆ₐ[ℂ] A}
    {W : G → unitary (H →L[ℂ] H)} {u : G → G → unitary (H →L[ℂ] H)} {c : G → G → G → Circle}
    (hD : IsConeData hι π (slopeCone θ ∩ leftHalf) (slopeCone θ ∩ rightHalf) β ηL ηR W)
    (hu : ∀ g, hι.Implements Set.univ (coneTwist β ηR g)
      (π.comp (hι.regionAlgebra Set.univ).subtype) (u g))
    (hc : TwistedConjugation.IsObstruction (Unitary.scalarHom H) W u c) :
    ∃ θ' > 0, ∃ (ηL' ηR' : G → A ≃⋆ₐ[ℂ] A) (W' : G → unitary (H →L[ℂ] H))
      (u' : G → G → unitary (H →L[ℂ] H)),
      IsConeData hι (π.comp (γ : A →⋆ₐ[ℂ] A)) (slopeCone θ' ∩ leftHalf) (slopeCone θ' ∩ rightHalf)
        β ηL' ηR' W' ∧
      (∀ g, hι.Implements Set.univ (coneTwist β ηR' g)
        ((π.comp (γ : A →⋆ₐ[ℂ] A)).comp (hι.regionAlgebra Set.univ).subtype) (u' g)) ∧
      TwistedConjugation.IsObstruction (Unitary.scalarHom H) W' u' c := by
  obtain ⟨y, σ, τ, hp, hcomm, rfl⟩ := hγ (4 * θ) (by linarith)
  obtain ⟨Θ, τL, τR, hτL, hτR, hΘ, hΘτ, hΘc⟩ := hp.exists_outer_factor
  set F := σ * Θ
  have hF : ∀ g, Commute F (β g) := fun g =>
    (hp.commute_strips (hD.preserving g) (hcomm _ ⟨g, rfl⟩).1 (hU g) (hDn g)).mul_left
      (hΘc (b g) (β g) (hb g) (hD.preserving g) (hcomm _ ⟨g, rfl⟩).2 (hU g) (hDn g))
  have hout : F ∈ hι.supportedAut (slopeCone θ)ᶜ :=
    mul_mem (hι.supportedAut_mono
        (Set.compl_subset_compl.2 (slopeCone_mono (by linarith))) hp.strips_mem_supportedAut)
      (hι.supportedAut_mono (Set.compl_subset_compl.2 (slopeCone_mono (by linarith))) hΘ)
  have hFc : ∀ S, ∀ f ∈ hι.supportedAut (slopeCone θ ∩ S), Commute F f := fun S f hf =>
    hι.commute_of_supportedAut hout hf (Set.disjoint_left.2 fun p hp hp' => hp hp'.1)
  have hdis : Disjoint (slopeCone (4 * θ / 2) ∩ leftHalf) (slopeCone (4 * θ / 2) ∩ rightHalf) :=
    Set.disjoint_left.2 fun p hl hr => (mem_halves p).1.1 hr.2 hl.2
  have hle : ∀ S, slopeCone θ ∩ S ⊆ slopeCone (4 * θ / 2) ∩ S := fun S =>
    Set.inter_subset_inter_left _ (slopeCone_mono (by linarith))
  have h1 := hD.comp (F := F) hdis (hle _) (hle _) hF (hFc _) (hFc _) hτL hτR
  have h2 := fun g => hD.implements_movedAut (F := F) (γR := τR) hdis (hle _) (hFc _) hτL (hu g)
  have hcomp : (π.comp (F : A →⋆ₐ[ℂ] A)).comp ((τL * τR : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A) =
      π.comp ((σ * τ : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A) := StarAlgHom.ext fun a => by
    show π (σ (Θ ((τL * τR) a))) = π (σ (τ a))
    rw [← StarAlgEquiv.mul_apply Θ, hΘτ]
  obtain ⟨e, he⟩ := exists_conj_eq π y (σ * τ)
  rw [hcomp] at h1 h2
  exact ⟨4 * θ / 2, by linarith, _, _, _, _, h1.map he, fun g => (implements_map_iff he).2 (h2 g),
    hc.map e⟩

end SharedLemmas.Quantum.Lattice
