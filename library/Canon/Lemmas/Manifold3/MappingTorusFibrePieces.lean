/-
The fibre of a torus bundle over the circle as a geometric decomposition.
-/
import Canon.Lemmas.Manifold3.MappingTorusFibre
import Canon.Lemmas.Manifold3.SeifertProduct
import Canon.Lemmas.Manifold3.ThickenedTorus
import Canon.Manifold3.GeometricDecomposition

/-!
# Cutting a torus bundle along a fibre

Let `q : (S¹ × S¹) × ℝ → M` present `M` as the mapping torus of a homeomorphism `φ` of the torus.
The fibre `range fun y => q (y, 0)` is a two-sided incompressible torus, and its complement is
the image of the open strip `(S¹ × S¹) × (0, 1)`, on which `q` is an open embedding: the
complement is an open thickened torus, connected and Seifert fibred. So the fibre alone is a
geometric decomposition of `M`.

* `Manifold3.MappingTorusFibre.image_strip_eq_compl`: the complement of the fibre is the image
  of the open strip.
* `Manifold3.MappingTorusFibre.stripHomeomorph`: the open strip as the interior of the thickened
  torus `(S¹ × [0, 1]) × S¹`.
* `Manifold3.MappingTorusFibre.nonempty_seifertFibration_compl`,
  `Manifold3.MappingTorusFibre.isPreconnected_compl`,
  `Manifold3.MappingTorusFibre.nonempty_seifertFibration_connectedComponentIn_compl`: the
  complement of the fibre is connected and Seifert fibred.
* `Manifold3.MappingTorusFibre.isGeometricDecomposition_singleton`: the fibre of a torus bundle
  without boundary points is a geometric decomposition.
-/

open Set Topology

namespace Manifold3

namespace MappingTorusFibre

section Strip

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {φ : X ≃ₜ X} {q : X × ℝ → M}

/-- The complement of the fibre of a mapping torus over the base point of the circle is the
image of the open strip `X × (0, 1)`. -/
theorem image_strip_eq_compl (h : MappingTorusB.IsPresentation φ q) :
    q '' {a : X × ℝ | a.2 ∈ Ioo (0 : ℝ) (0 + 1)} = (range fun y : X => q (y, 0))ᶜ := by
  ext m
  constructor
  · rintro ⟨a, ha, rfl⟩ ⟨y, hy⟩
    obtain ⟨n, hn⟩ := h.apply_eq_iff.1 hy
    have h1 : a.2 = (0 : ℝ) + n := congrArg Prod.snd hn
    have h2 : (0 : ℝ) < n := by
      have := ha.1
      linarith
    have h3 : (n : ℝ) < 1 := by
      have := ha.2
      linarith
    have h4 : (0 : ℤ) < n := by exact_mod_cast h2
    have h5 : n < 1 := by exact_mod_cast h3
    omega
  · intro hm
    obtain ⟨a, ha, rfl⟩ : m ∈ q '' {a : X × ℝ | a.2 ∈ Ico (0 : ℝ) (0 + 1)} := by
      rw [h.image_Ico]
      exact mem_univ m
    refine ⟨a, ⟨lt_of_le_of_ne ha.1 fun h0 => hm ⟨a.1, ?_⟩, ha.2⟩, rfl⟩
    exact congrArg q (Prod.ext rfl h0)

end Strip

/-- The open strip `(S¹ × S¹) × (0, 1)` is homeomorphic to the interior `(S¹ × (0, 1)) × S¹` of
the thickened torus `(S¹ × [0, 1]) × S¹`, by exchanging the last two coordinates. -/
def stripHomeomorph :
    ↥(Prod.fst ⁻¹' {y : Circle × Icc (0 : ℝ) 1 | (y.2 : ℝ) ∈ Ioo (0 : ℝ) (0 + 1)} :
        Set ((Circle × Icc (0 : ℝ) 1) × Circle)) ≃ₜ
      ↥{a : (Circle × Circle) × ℝ | a.2 ∈ Ioo (0 : ℝ) (0 + 1)} where
  toFun p := ⟨((p.1.1.1, p.1.2), (p.1.1.2 : ℝ)), p.2⟩
  invFun a := ⟨((a.1.1.1, ⟨a.1.2, ⟨a.2.1.le, by
    have := a.2.2
    simp only [zero_add] at this
    exact this.le⟩⟩), a.1.1.2), a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _))
      (by fun_prop)
    fun_prop

variable {M : Type*} [TopologicalSpace M] {φ : Circle × Circle ≃ₜ Circle × Circle}
  {q : (Circle × Circle) × ℝ → M}

/-- The complement of a fibre of a torus bundle over the circle admits a Seifert fibration: it
is an open thickened torus. -/
theorem nonempty_seifertFibration_compl (h : MappingTorusB.IsPresentation φ q) :
    Nonempty (SeifertFibration ↥(range fun y : Circle × Circle => q (y, 0))ᶜ) := by
  obtain ⟨S⟩ := nonempty_seifertFibration_preimage_fst ThickenedTorus.hasDiscNhds_annulus
    ThickenedTorus.isOrientableManifold
    (U := {y : Circle × Icc (0 : ℝ) 1 | (y.2 : ℝ) ∈ Ioo (0 : ℝ) (0 + 1)})
    (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd))
  have hemb := (h.isOpenEmbedding_restrict_Ioo 0).comp stripHomeomorph.isOpenEmbedding
  have hrange : range ({a : (Circle × Circle) × ℝ | a.2 ∈ Ioo (0 : ℝ) (0 + 1)}.domRestrict q ∘
      stripHomeomorph) = (range fun y : Circle × Circle => q (y, 0))ᶜ := by
    rw [range_comp, stripHomeomorph.range_coe, image_univ, ← image_strip_eq_compl h]
    ext m
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.1, a.2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  exact ⟨S.map (hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange))⟩

/-- The complement of a fibre of a torus bundle over the circle is connected. -/
theorem isPreconnected_compl (h : MappingTorusB.IsPresentation φ q) :
    IsPreconnected (range fun y : Circle × Circle => q (y, 0))ᶜ := by
  rw [← image_strip_eq_compl h]
  have h1 : {a : (Circle × Circle) × ℝ | a.2 ∈ Ioo (0 : ℝ) (0 + 1)} =
      univ ×ˢ Ioo (0 : ℝ) (0 + 1) := by
    ext a
    simp
  rw [h1]
  exact (isPreconnected_univ.prod isPreconnected_Ioo).image _ h.continuous.continuousOn

/-- Every piece of a torus bundle over the circle cut along a fibre, and there is only one, is
Seifert fibred. -/
theorem nonempty_seifertFibration_connectedComponentIn_compl
    (h : MappingTorusB.IsPresentation φ q) {x : M}
    (hx : x ∉ range fun y : Circle × Circle => q (y, 0)) :
    Nonempty (SeifertFibration
      (connectedComponentIn (range fun y : Circle × Circle => q (y, 0))ᶜ x)) := by
  rw [(isPreconnected_compl h).connectedComponentIn hx]
  exact nonempty_seifertFibration_compl h

/-- A fibre of a torus bundle over the circle that is a 3-manifold without boundary points is a
geometric decomposition by itself: it is a two-sided incompressible torus, and it cuts the
bundle into an open thickened torus, which is Seifert fibred. -/
theorem isGeometricDecomposition_singleton (h : MappingTorusB.IsPresentation φ q)
    (hM : TopManifold.IsTopologicalManifold 3 M) (hb : TopManifold.boundary 3 M = ∅) :
    IsGeometricDecomposition {range fun y : Circle × Circle => q (y, 0)} := by
  refine ⟨finite_singleton _, pairwiseDisjoint_singleton _ _, ?_, fun x hx => Or.inl ?_⟩
  · rintro _ rfl
    exact ⟨⟨(homeomorph h).symm⟩, isTwoSided h hb,
      (isLoopIncompressible h).isIncompressible_of_torus hM ⟨(homeomorph h).symm⟩⟩
  · rw [sUnion_singleton] at hx ⊢
    exact nonempty_seifertFibration_connectedComponentIn_compl h hx

end MappingTorusFibre

end Manifold3
