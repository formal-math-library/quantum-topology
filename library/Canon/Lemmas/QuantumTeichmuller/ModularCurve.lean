/-
The modular groupoid of surfaces uniformised by subgroups of the modular group: symmetries of
the Farey set from the modular group, and the half-twist of the sphere with three punctures.
-/
import Canon.Lemmas.QuantumTeichmuller.MarkedEmbedding
import Canon.Lemmas.FareySet.CuspSymmetry

/-!
# Symmetries of the Farey sets of the modular curves

For a surface uniformised by a subgroup `Γ` of the modular group, the Farey set is the set of
cusps of the upper half plane with the action of `Γ`.  A matrix of the modular group that
normalises `Γ`, up to the sign of the matrices, acts on the cusps by a symmetry of this Farey
set, a lift of a mapping class of the surface.  This applies to every matrix when `Γ` is a
principal congruence subgroup or the fundamental group of the sphere with three punctures.  On
the sphere, the translation by `1` is a lift of the half-twist that exchanges two punctures: it
carries the Farey triangulation to itself with the indices `1` and `2` of its edges exchanged.

## Main results

* `FareySet.Modular.toPerm_mem_orderNormalizer_of_normal`,
  `FareySet.Modular.toPerm_mem_orderNormalizer_sanov`: the modular group acts by symmetries of the
  Farey set of a normal subgroup and of the sphere with three punctures.
* `FareySet.Modular.double_not_mem_orderNormalizer_Gamma`: the doubling of the cusps is not a
  symmetry of the Farey set of a modular curve of level at least `3`.
* `FareySet.Modular.shift_smul_thricePuncturedSphere`: the image of the Farey triangulation of
  the sphere with three punctures under the translation by `1`.
* `FareySet.Modular.modularClass_thricePuncturedSphere_reindex_eq`: the six indexings of the
  Farey triangulation of the sphere with three punctures have one combinatorial type.
* `FareySet.IdealTriangulation.exists_injective_end_of_forall_reindex`: then the permutations
  of the indices act faithfully by automorphisms of this type.
* `FareySet.Modular.modularClass_reindex_ne_of_isFlip`: the flip of the Farey triangulation of
  the sphere with three punctures has another combinatorial type.
-/

open CategoryTheory

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {ι : Type*}
variable {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E}

/-- Two re-indexings of a triangulation that agree are re-indexings by the same permutation. -/
theorem reindex_left_injective (T : IdealTriangulation G p cusp ι) :
    Function.Injective T.reindex := by
  intro σ τ h
  ext i
  obtain ⟨s, hs⟩ := T.exists_label_eq (σ i)
  have h1 := (label_reindex_eq_some_iff T σ s i).mpr hs
  rw [h] at h1
  have h2 := (label_reindex_eq_some_iff T τ s i).mp h1
  rw [hs] at h2
  exact Option.some.inj h2

/-- If the mapping classes act freely on the triangulation `T` and every re-indexing of `T` has the
combinatorial type of `T`, then the classes of the pairs `(T, T.reindex σ)` are automorphisms of
this type, different for different permutations `σ` of the indices, and they compose as the
permutations. -/
theorem exists_injective_end_of_forall_reindex {T : IdealTriangulation G p cusp ι}
    (hT : ∀ φ : orderNormalizer G C, φ • T = T → φ ∈ deckSymmetries G C)
    (h : ∀ σ : Equiv.Perm ι, (T.reindex σ).modularClass = T.modularClass) :
    ∃ F : Equiv.Perm ι → (T.modularClass ⟶ T.modularClass), Function.Injective F ∧
      (∀ σ, T.IsModularHom (T.reindex σ) (F σ)) ∧ ∀ σ τ, F (σ * τ) = F σ ≫ F τ := by
  choose F hF using fun σ => exists_isModularHom_of_modularClass_eq rfl (h σ)
  refine ⟨F, fun σ τ hστ => ?_, hF, fun σ τ => ?_⟩
  · have h1 := hF σ
    rw [hστ] at h1
    exact reindex_left_injective T (h1.eq_right (hF τ))
  · obtain ⟨φ, hφ⟩ := modularClass_eq_iff.mp (h σ).symm
    have h2 := (hF τ).smul φ
    rw [smul_reindex, hφ, reindex_reindex] at h2
    exact (hF (σ * τ)).unique hT ((hF σ).comp h2)

end IdealTriangulation

/-- A symmetry of the Farey set maps two cusps of the same orbit of the fundamental group, two
lifts of the same puncture, to two cusps of the same orbit. -/
theorem orderNormalizer.exists_smul_apply_eq {G : Type*} {C : Type*} [Group G] [CircularOrder C]
    [MulAction G C] (φ : orderNormalizer G C) {x y : C} (h : ∃ g : G, g • x = y) :
    ∃ g : G, g • (φ : Equiv.Perm C) x = (φ : Equiv.Perm C) y := by
  obtain ⟨g, rfl⟩ := h
  obtain ⟨g', hg'⟩ := φ.2.2.1 g
  exact ⟨g', (hg' x).symm⟩

namespace Modular

open scoped MatrixGroups

open IdealTriangulation

/-- A matrix of the modular group acts on the cusps by a symmetry of the Farey set of the
surface uniformised by a subgroup `Γ` as soon as the conjugates by the matrix and by its inverse
of the elements of `Γ` act on the cusps as elements of `Γ`. -/
theorem toPerm_mem_orderNormalizer_of_conj {Γ : Subgroup SL(2, ℤ)} (g : SL(2, ℤ))
    (h1 : ∀ h ∈ Γ, ∃ h' ∈ Γ, ∀ x : Cusp, h' • x = (g * h * g⁻¹) • x)
    (h2 : ∀ h ∈ Γ, ∃ h' ∈ Γ, ∀ x : Cusp, h' • x = (g⁻¹ * h * g) • x) :
    MulAction.toPerm g ∈ orderNormalizer Γ Cusp := by
  refine ⟨fun a b c => btw_smul_iff_of_modular g a b c, fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, hk, hkx⟩ := h1 h h.2
    refine ⟨⟨k, hk⟩, fun x => ?_⟩
    change g • (h : SL(2, ℤ)) • x = k • g • x
    rw [hkx, mul_smul, mul_smul, inv_smul_smul]
  · obtain ⟨k, hk, hkx⟩ := h2 h h.2
    refine ⟨⟨k, hk⟩, fun x => ?_⟩
    change g • k • x = (h : SL(2, ℤ)) • g • x
    rw [hkx, mul_smul, mul_smul, smul_inv_smul]

/-- Every matrix of the modular group acts on the cusps by a symmetry of the Farey set of the
surface uniformised by a normal subgroup of the modular group. -/
theorem toPerm_mem_orderNormalizer_of_normal (Γ : Subgroup SL(2, ℤ)) [hΓ : Γ.Normal]
    (g : SL(2, ℤ)) : MulAction.toPerm g ∈ orderNormalizer Γ Cusp := by
  refine toPerm_mem_orderNormalizer_of_conj g (fun h hh => ⟨_, hΓ.conj_mem h hh g, fun x => rfl⟩)
    (fun h hh => ⟨_, ?_, fun x => rfl⟩)
  have h3 := hΓ.conj_mem h hh g⁻¹
  rwa [inv_inv] at h3

/-- Every matrix of the modular group acts on the cusps by a symmetry of the Farey set of the
sphere with three punctures. -/
theorem toPerm_mem_orderNormalizer_sanov (g : SL(2, ℤ)) :
    MulAction.toPerm g ∈ orderNormalizer sanov Cusp := by
  refine toPerm_mem_orderNormalizer_of_conj g (fun h hh => exists_mem_sanov_smul_eq_conj g hh)
    (fun h hh => ?_)
  have h3 := exists_mem_sanov_smul_eq_conj g⁻¹ hh
  rwa [inv_inv] at h3

/-- The doubling of the cusps is not a symmetry of the Farey set of the modular curve of level
`N + 3`: it does not normalise the action of the fundamental group. -/
theorem double_not_mem_orderNormalizer_Gamma (N : ℕ) :
    double ∉ orderNormalizer (CongruenceSubgroup.Gamma (N + 3)) Cusp := by
  intro h
  obtain ⟨g, hg⟩ := h.2.1 ⟨lower ((N + 3 : ℕ) : ℤ), lower_mem_Gamma (N + 3)⟩
  exact not_exists_double_lower_smul N ⟨g, g.2, hg⟩

/-- A matrix of the modular group that permutes the three punctures of the sphere by a
permutation `π`, compatible with the rule for the third puncture, and acts on the cusps by a
symmetry, carries the Farey triangulation of the sphere to itself with the indices of its edges
permuted by `π`. -/
theorem smul_thricePuncturedSphere_of_kind {g : SL(2, ℤ)} {π : Equiv.Perm (Fin 3)}
    (hg : ∀ x : Cusp, kind (vec (g • x)) = π (kind (vec x)))
    (hπ : ∀ k l : Fin 3, -(π k + π l) = π (-(k + l)))
    (h : MulAction.toPerm g ∈ orderNormalizer sanov Cusp) :
    (⟨MulAction.toPerm g, h⟩ : orderNormalizer sanov Cusp) • thricePuncturedSphere =
      thricePuncturedSphere.reindex π := by
  apply ext_label
  funext s
  induction s using Sym2.ind with
  | _ x y =>
    change sphereLabel (g⁻¹ • x) (g⁻¹ • y) = (sphereLabel x y).map π.symm
    exact sphereLabel_inv_smul_of_kind hg hπ x y

/-- The translation by `1` carries the Farey triangulation of the sphere with three punctures to
itself with the indices `1` and `2` of its edges exchanged. -/
theorem shift_smul_thricePuncturedSphere (h : MulAction.toPerm shift ∈ orderNormalizer sanov Cusp) :
    (⟨MulAction.toPerm shift, h⟩ : orderNormalizer sanov Cusp) • thricePuncturedSphere =
      thricePuncturedSphere.reindex (Equiv.swap 1 2) :=
  smul_thricePuncturedSphere_of_kind kind_vec_shift_smul (by decide) h

/-- The rotation of order four carries the Farey triangulation of the sphere with three
punctures to itself with the indices `0` and `1` of its edges exchanged. -/
theorem rotation_smul_thricePuncturedSphere
    (h : MulAction.toPerm rotation ∈ orderNormalizer sanov Cusp) :
    (⟨MulAction.toPerm rotation, h⟩ : orderNormalizer sanov Cusp) • thricePuncturedSphere =
      thricePuncturedSphere.reindex (Equiv.swap 0 1) :=
  smul_thricePuncturedSphere_of_kind kind_vec_rotation_smul (by decide) h

/-- Every re-indexing of the Farey triangulation of the sphere with three punctures is its image
under a symmetry of the Farey set: the mapping classes of the sphere permute its three
punctures, and with them the three edges, in all ways. -/
theorem exists_smul_thricePuncturedSphere_eq_reindex (σ : Equiv.Perm (Fin 3)) :
    ∃ φ : orderNormalizer sanov Cusp,
      φ • thricePuncturedSphere = thricePuncturedSphere.reindex σ := by
  have hmul : ∀ σ τ : Equiv.Perm (Fin 3),
      (∃ φ : orderNormalizer sanov Cusp,
        φ • thricePuncturedSphere = thricePuncturedSphere.reindex σ) →
      (∃ φ : orderNormalizer sanov Cusp,
        φ • thricePuncturedSphere = thricePuncturedSphere.reindex τ) →
      ∃ φ : orderNormalizer sanov Cusp,
        φ • thricePuncturedSphere = thricePuncturedSphere.reindex (σ * τ) := by
    rintro σ τ ⟨φ, hφ⟩ ⟨ψ, hψ⟩
    exact ⟨φ * ψ, by rw [mul_smul, hψ, smul_reindex, hφ, reindex_reindex]⟩
  have ha : ∃ φ : orderNormalizer sanov Cusp,
      φ • thricePuncturedSphere = thricePuncturedSphere.reindex (Equiv.swap 1 2) :=
    ⟨_, shift_smul_thricePuncturedSphere (toPerm_mem_orderNormalizer_sanov shift)⟩
  have hb : ∃ φ : orderNormalizer sanov Cusp,
      φ • thricePuncturedSphere = thricePuncturedSphere.reindex (Equiv.swap 0 1) :=
    ⟨_, rotation_smul_thricePuncturedSphere (toPerm_mem_orderNormalizer_sanov rotation)⟩
  have h1 : ∃ φ : orderNormalizer sanov Cusp,
      φ • thricePuncturedSphere = thricePuncturedSphere.reindex 1 :=
    ⟨1, by rw [one_smul, reindex_one]⟩
  have key : ∀ σ : Equiv.Perm (Fin 3), σ = 1 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 1 ∨
      σ = Equiv.swap 1 2 * Equiv.swap 0 1 ∨ σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
      σ = Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 1 2 := by decide
  rcases key σ with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h1, ha, hb, hmul _ _ ha hb, hmul _ _ hb ha, hmul _ _ (hmul _ _ ha hb) ha]

/-- Every re-indexing of the Farey triangulation of the sphere with three punctures has the
combinatorial type of the Farey triangulation. -/
theorem modularClass_thricePuncturedSphere_reindex_eq (σ : Equiv.Perm (Fin 3)) :
    (thricePuncturedSphere.reindex σ).modularClass = thricePuncturedSphere.modularClass := by
  obtain ⟨φ, hφ⟩ := exists_smul_thricePuncturedSphere_eq_reindex σ
  rw [← hφ]
  exact modularClass_smul _ _

/-- In a triangulation of the sphere with three punctures that has, for some indexing of its
edges, the combinatorial type of the Farey triangulation, the two ends of every edge are lifts
of different punctures. -/
theorem kind_ne_of_modularClass_reindex_eq
    {T' : ModelTriangulation sanov Cusp (Fin 3)}
    {σ : Equiv.Perm (Fin 3)}
    (h : (T'.reindex σ).modularClass = thricePuncturedSphere.modularClass) {x y : Cusp}
    (hxy : T'.IsEdge s(x, y)) : kind (vec x) ≠ kind (vec y) := by
  obtain ⟨φ, hφ⟩ := modularClass_eq_iff.mp h.symm
  have h1 : (T'.reindex σ).IsEdge s(x, y) := by
    change ((T'.label s(x, y)).map σ.symm).isSome
    rw [Option.isSome_map]
    exact hxy
  rw [← hφ] at h1
  have h2 : (sphereLabel (((φ⁻¹ : orderNormalizer sanov Cusp) : Equiv.Perm Cusp) x)
      (((φ⁻¹ : orderNormalizer sanov Cusp) : Equiv.Perm Cusp) y)).isSome := h1
  have h3 := kind_ne_of_abs_det_eq_one (sphereLabel_isSome.mp h2)
  intro hk
  exact h3 ((exists_smul_eq_iff _ _).mp
    (orderNormalizer.exists_smul_apply_eq φ⁻¹ ((exists_smul_eq_iff x y).mpr hk)))

/-- On the sphere with three punctures, the triangulation obtained from the Farey triangulation
by the flip in the edge of index `0` does not have the combinatorial type of the Farey
triangulation, whatever the indexing of its edges: its new edge joins two lifts of the same
puncture, the cusps `∞` and `1/2`. -/
theorem modularClass_reindex_ne_of_isFlip
    {T' : ModelTriangulation sanov Cusp (Fin 3)}
    (h : thricePuncturedSphere.IsFlip T' 0) (σ : Equiv.Perm (Fin 3)) :
    (T'.reindex σ).modularClass ≠ thricePuncturedSphere.modularClass := by
  intro hc
  obtain ⟨T₀, hT₀, hl⟩ := exists_isFlip_thricePuncturedSphere
  rw [hT₀.unique h] at hl
  have he : T'.IsEdge s(infty, ofRat (1 / 2)) := T'.isEdge_of_label_eq_some hl
  refine kind_ne_of_modularClass_reindex_eq hc he ?_
  rw [vec_infty, vec_half]
  decide

/-- The translation by `2`, an element of the fundamental group of the sphere with three
punctures, acts on the cusps by a symmetry other than the identity. -/
theorem smulPerm_translation_ne_one :
    (smulPerm (⟨translation, translation_mem⟩ : sanov) : orderNormalizer sanov Cusp) ≠ 1 := by
  intro h
  have h1 := congrArg (fun φ : orderNormalizer sanov Cusp => (φ : Equiv.Perm Cusp) (ofRat 0)) h
  change translation • ofRat 0 = ofRat 0 at h1
  rw [translation_smul_ofRat] at h1
  have h2 := ofRat_injective h1
  norm_num at h2

end Modular

end FareySet
