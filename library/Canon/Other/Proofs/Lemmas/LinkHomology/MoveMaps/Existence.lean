import Canon.Other.Proofs.Lemmas.LinkHomology.MoveMaps.Bigon
import Canon.Other.Proofs.Lemmas.LinkHomology.MoveMaps.Curl
import Canon.Other.Proofs.Lemmas.LinkHomology.MoveMaps.Triangle
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The maps of a Reidemeister move exist and are unique up to homotopy

For planar diagrams every move has a chain map associated to it and one associated to its inverse;
they are homotopy inverse, and any other such map is homotopic to them.
-/

namespace Canon.LinkHomology.ReidemeisterMove

open LinearMap

variable {R : Type*} [CommRing R] {D D' : LinkDiagram}

/-- The extension pair of a move in the first three forms gives its maps. -/
private theorem exists_maps_of_pair {m : ReidemeisterMove D D'}
    {C : (KhovanovGenerator D.toUnorientedDiagram → R) →
      (KhovanovGenerator D'.toUnorientedDiagram → R) → Prop}
    (h : ∃ f g, IsExtensionPair C f g)
    (hm : ∀ φ, m.IsMoveMap R φ ↔ IsKhovanovChainMap R D D' 0 φ ∧ ∀ v w, C v w → φ v = w)
    (hi : ∀ φ, m.IsInverseMoveMap R φ ↔ IsKhovanovChainMap R D' D 0 φ ∧ ∀ v w, C v w → φ w = v) :
    ∃ f g, m.IsMoveMap R f ∧ m.IsInverseMoveMap R g ∧
      AreChainHomotopic R D D LinearMap.id (g ∘ₗ f) ∧
      AreChainHomotopic R D' D' LinearMap.id (f ∘ₗ g) ∧
      (∀ φ, m.IsMoveMap R φ → AreChainHomotopic R D D' φ f) ∧
      ∀ ψ, m.IsInverseMoveMap R ψ → AreChainHomotopic R D' D ψ g := by
  obtain ⟨f, g, h⟩ := h
  exact ⟨f, g, (hm f).2 ⟨h.isChainMap, h.map_eq⟩, (hi g).2 ⟨h.isChainMap_inv, h.inv_eq⟩,
    h.homotopic_left, h.homotopic_right,
    fun φ hφ => h.homotopic ((hm φ).1 hφ).1 ((hm φ).1 hφ).2,
    fun ψ hψ => h.homotopic_inv ((hi ψ).1 hψ).1 ((hi ψ).1 hψ).2⟩

theorem exists_maps (m : ReidemeisterMove D D') (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    ∃ f g, m.IsMoveMap R f ∧ m.IsInverseMoveMap R g ∧
      AreChainHomotopic R D D LinearMap.id (g ∘ₗ f) ∧
      AreChainHomotopic R D' D' LinearMap.id (f ∘ₗ g) ∧
      (∀ φ, m.IsMoveMap R φ → AreChainHomotopic R D D' φ f) ∧
      ∀ ψ, m.IsInverseMoveMap R ψ → AreChainHomotopic R D' D ψ g := by
  cases m with
  | one M =>
    exact exists_maps_of_pair (R := R) (m := .one M) (M.exists_extensionPair hD hD')
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  | two M =>
    exact exists_maps_of_pair (R := R) (m := .two M) (M.exists_extensionPair hD')
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  | three M =>
    exact exists_maps_of_pair (R := R) (m := .three M) (M.exists_extensionPair hD hD')
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  | mirrorThree M =>
    have hm : D.mirror.IsPlanar := (D.isPlanar_rotate_iff _).2 hD
    have hm' : D'.mirror.IsPlanar := (D'.isPlanar_rotate_iff _).2 hD'
    obtain ⟨F, G, h⟩ := M.exists_extensionPair (R := R) hm hm'
    refine ⟨mirrorAdjoint G, mirrorAdjoint F,
      ⟨isKhovanovChainMap_mirrorAdjoint hD hD' h.isChainMap_inv, fun v v' w' hvw => ?_⟩,
      ⟨isKhovanovChainMap_mirrorAdjoint hD' hD h.isChainMap, fun w v' w' hvw => ?_⟩,
      ?_, ?_, fun φ hφ => ?_, fun ψ hψ => ?_⟩
    · rw [mirrorAdjoint_pairing, h.inv_eq v' w' hvw]
    · rw [mirrorAdjoint_pairing, h.map_eq v' w' hvw]
    · have := h.homotopic_left.mirrorAdjoint hD hD
      rwa [mirrorAdjoint_id, mirrorAdjoint_comp] at this
    · have := h.homotopic_right.mirrorAdjoint hD' hD'
      rwa [mirrorAdjoint_id, mirrorAdjoint_comp] at this
    · have hT : AreChainHomotopic R D'.mirror D.mirror (mirrorCoadjoint φ) G := by
        refine h.homotopic_inv (isKhovanovChainMap_mirrorCoadjoint hD hD' hφ.1)
          fun v' w' hvw => dotProduct_eq _ _ fun u => ?_
        obtain ⟨v, rfl⟩ := (mirrorEquiv R D).surjective u
        have := hφ.2 v v' w' hvw
        rw [mirrorCoadjoint_pairing, mirrorDual_eq] at this
        simpa [dotProduct_comm] using this
      have := hT.mirrorAdjoint hD hD'
      rwa [mirrorAdjoint_coadjoint] at this
    · have hT : AreChainHomotopic R D.mirror D'.mirror (mirrorCoadjoint ψ) F := by
        refine h.homotopic (isKhovanovChainMap_mirrorCoadjoint hD' hD hψ.1)
          fun v' w' hvw => dotProduct_eq _ _ fun u => ?_
        obtain ⟨w, rfl⟩ := (mirrorEquiv R D').surjective u
        have := hψ.2 w v' w' hvw
        rw [mirrorCoadjoint_pairing, mirrorDual_eq] at this
        simpa [dotProduct_comm] using this
      have := hT.mirrorAdjoint hD' hD
      rwa [mirrorAdjoint_coadjoint] at this

/-- Two maps associated to one move agree on homology. -/
theorem IsMoveMap.sub_mem_boundaries {m : ReidemeisterMove D D'} (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) {φ φ' : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)}
    (hφ : m.IsMoveMap R φ) (hφ' : m.IsMoveMap R φ') {i j : ℤ}
    {z : KhovanovGenerator D.toUnorientedDiagram → R} (hz : z ∈ khovanovCycles R D i j) :
    φ z - φ' z ∈ khovanovBoundaries R D' i j := by
  obtain ⟨f, g, -, -, -, -, hu, -⟩ := m.exists_maps (R := R) hD hD'
  exact ((hu φ hφ).trans (hu φ' hφ').symm).sub_mem_boundaries hD' (LinearMap.mem_ker.1 hz.2)
    (by simpa using hφ.1.mem_chains hz.1) (by simpa using hφ'.1.mem_chains hz.1)

variable {m : ReidemeisterMove D D'}
  {φ φ' : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
    (KhovanovGenerator D'.toUnorientedDiagram → R)}
  {ψ ψ' : (KhovanovGenerator D'.toUnorientedDiagram → R) →ₗ[R]
    (KhovanovGenerator D.toUnorientedDiagram → R)}

theorem IsInverseMoveMap.sub_mem_boundaries (hD : D.IsPlanar)
    (hD' : D'.IsPlanar)
    (h : m.IsInverseMoveMap R ψ) (h' : m.IsInverseMoveMap R ψ') {i j : ℤ}
    {w : KhovanovGenerator D'.toUnorientedDiagram → R} (hw : w ∈ khovanovCycles R D' i j) :
    ψ w - ψ' w ∈ khovanovBoundaries R D i j := by
  obtain ⟨-, g, -, -, -, -, -, hu⟩ := m.exists_maps (R := R) hD hD'
  refine ((hu _ h).trans (hu _ h').symm).sub_mem_boundaries hD hw.2 ?_ ?_
  · simpa using (h.1.mem_cycles hw).1
  · simpa using (h'.1.mem_cycles hw).1

theorem IsMoveMap.inverse_comp (hD : D.IsPlanar) (hD' : D'.IsPlanar) (h : m.IsMoveMap R φ)
    (h' : m.IsInverseMoveMap R ψ) :
    AreChainHomotopic R D D LinearMap.id (ψ ∘ₗ φ) ∧
      AreChainHomotopic R D' D' LinearMap.id (φ ∘ₗ ψ) := by
  obtain ⟨f, g, hf, hg, hgf, hfg, hu, hu'⟩ := m.exists_maps (R := R) hD hD'
  exact ⟨hgf.trans ((hu _ h).symm.comp_left hg.1 |>.trans ((hu' _ h').symm.comp_right h.1)),
    hfg.trans ((hu' _ h').symm.comp_left hf.1 |>.trans ((hu _ h).symm.comp_right h'.1))⟩

/-- A move map induces an isomorphism of Khovanov homology. -/
theorem IsMoveMap.bijective_homologyMap (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (h : m.IsMoveMap R φ) (i j : ℤ) : Function.Bijective (h.1.homologyMap i j) := by
  obtain ⟨-, ψ, -, h', -⟩ := m.exists_maps (R := R) hD hD'
  obtain ⟨h₁, h₂⟩ := h.inverse_comp hD hD' h'
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [h.1.homologyMap_mk, Submodule.Quotient.mk_eq_zero] at hx
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    have hz : ψ (φ z.1) ∈ khovanovBoundaries R D i j := by simpa using h'.1.mem_boundaries hx
    have := h₁.sub_mem_boundaries hD (z := z.1) z.2.2 (by simpa using z.2.1)
      (by simpa using (h'.1.mem_cycles (h.1.mem_cycles z.2)).1)
    have := Submodule.add_mem _ this hz
    simpa using this
  · intro y
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hw : ψ w.1 ∈ khovanovCycles R D i j := by simpa using h'.1.mem_cycles w.2
    refine ⟨Submodule.Quotient.mk ⟨ψ w.1, hw⟩, ?_⟩
    rw [h.1.homologyMap_mk, Submodule.Quotient.eq]
    have := h₂.symm.sub_mem_boundaries hD' (z := w.1) w.2.2
      (by simpa using (h.1.mem_cycles hw).1) (by simpa using w.2.1)
    simpa using this

end Canon.LinkHomology.ReidemeisterMove
