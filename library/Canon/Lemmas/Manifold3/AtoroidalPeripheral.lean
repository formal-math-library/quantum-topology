/-
In an atoroidal space every free abelian subgroup of rank two is peripheral.
-/
import Canon.FundamentalGroup.Peripheral
import Canon.Lemmas.FundamentalGroup.TorusMap
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.Manifold3.SeifertBoundary
import Canon.Manifold3.Atoroidal

/-!
# Free abelian subgroups of rank two in atoroidal spaces

A subgroup isomorphic to `ℤ²` is the image of the group of a singular torus, so in an atoroidal
space it lies in a conjugate of a boundary group.  The interior of a Seifert fibred manifold is
Seifert fibred.

## Main results

* `Manifold3.exists_peripheral_of_isAtoroidal`
* `Manifold3.nonempty_seifertFibration_compl_boundary`
-/

open Set Topology FundamentalGroup

namespace Manifold3

/-- In an atoroidal space every subgroup of the fundamental group isomorphic to `ℤ²` lies in a
member of the peripheral structure. -/
theorem exists_peripheral_of_isAtoroidal {X : Type*} [TopologicalSpace X] (hX : IsAtoroidal X)
    (x : X) (H : Subgroup (FundamentalGroup X x)) (hH : Nonempty (H ≃* Multiplicative (ℤ × ℤ))) :
    ∃ C ∈ FundamentalGroup.peripheralStructureB 3 X x, ∃ K ∈ C, H ≤ K := by
  obtain ⟨e⟩ := hH
  let E : H ≃* Multiplicative ℤ × Multiplicative ℤ :=
    e.trans (MulEquiv.prodMultiplicative ℤ ℤ)
  set a : FundamentalGroup X x := ↑(E.symm (Multiplicative.ofAdd 1, 1))
  set b : FundamentalGroup X x := ↑(E.symm (1, Multiplicative.ofAdd 1))
  have hc : Commute a b := by
    show a * b = b * a
    rw [← Subgroup.coe_mul, ← Subgroup.coe_mul, ← map_mul, ← map_mul, mul_comm]
  obtain ⟨f, w, hf⟩ := exists_torus_map_of_commute hc
  let p₀ : Circle × Circle := (Circle.exp 0, Circle.exp 0)
  have htor : ∀ α, torusHom a b hc p₀ α = ↑(E.symm (torusEquiv p₀.1 p₀.2 α)) := fun α => by
    rw [torusHom_apply]
    have h : torusEquiv p₀.1 p₀.2 α =
        (Multiplicative.ofAdd (1 : ℤ), 1) ^ (torusEquiv p₀.1 p₀.2 α).1.toAdd *
          (1, Multiplicative.ofAdd (1 : ℤ)) ^ (torusEquiv p₀.1 p₀.2 α).2.toAdd := by
      refine Prod.ext ?_ ?_ <;>
        simp [← ofAdd_zsmul]
    rw [h, map_mul, map_zpow, map_zpow, Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_zpow,
      ← h]
  have hinj₀ : Function.Injective (map f p₀) := fun α β hαβ => by
    have := congrArg (fundamentalGroupMulEquivOfPath w) hαβ
    rw [hf, hf, htor, htor] at this
    exact (torusEquiv p₀.1 p₀.2).injective (E.symm.injective (Subtype.ext this))
  have hinj : ∀ p, Function.Injective (map f p) := fun p α β hαβ => by
    have : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    let γ : Path p p₀ := PathConnectedSpace.somePath p p₀
    refine (fundamentalGroupMulEquivOfPath γ).injective (hinj₀ ?_)
    rw [map_fundamentalGroupMulEquivOfPath, map_fundamentalGroupMulEquivOfPath, hαβ]
  obtain ⟨g, ⟨G⟩, hg⟩ := hX f hinj
  let A : TopManifold.boundary 3 X := ⟨g p₀, hg p₀⟩
  let γ : Path (A : X) x := (G.evalAt p₀).symm.trans w
  refine ⟨_, ⟨A, γ, rfl⟩, _, ⟨1, rfl⟩, fun h hh => ?_⟩
  let α := (torusEquiv p₀.1 p₀.2).symm (E ⟨h, hh⟩)
  let g' : C(Circle × Circle, TopManifold.boundary 3 X) :=
    ⟨fun p => ⟨g p, hg p⟩, g.continuous.subtype_mk _⟩
  have hα : fundamentalGroupMulEquivOfPath γ (map g p₀ α) = h := by
    rw [map_eq_mulEquivOfPath_evalAt G p₀ α, fundamentalGroupMulEquivOfPath_trans,
      fundamentalGroupMulEquivOfPath_symm_apply, hf, htor]
    simp [α]
  refine Subgroup.mem_map.2 ⟨h, Subgroup.mem_map.2 ⟨map g p₀ α, ⟨map g' p₀ α, ?_⟩, hα⟩,
    show MulAut.conj (1 : FundamentalGroup X x) h = h by rw [map_one]; rfl⟩
  exact (map_comp_apply ⟨((↑) : TopManifold.boundary 3 X → X), continuous_subtype_val⟩ g' p₀ α).symm

/-- The interior of a Seifert fibred manifold is Seifert fibred. -/
theorem nonempty_seifertFibration_compl_boundary {M : Type*} [TopologicalSpace M]
    (S : SeifertFibration M) (hcl : IsClosed (TopManifold.boundary 3 M)) :
    Nonempty (SeifertFibration ↥(TopManifold.boundary 3 M)ᶜ) :=
  ⟨S.restrictCompl _ hcl fun _ ha _ hab => S.mem_boundary_of_rel ha (S.fibres.symm hab)⟩

end Manifold3
