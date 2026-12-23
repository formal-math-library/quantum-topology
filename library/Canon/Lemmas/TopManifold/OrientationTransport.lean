/-
Transport of orientations along homeomorphisms between spaces in any universes.
-/
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.AlgebraicTopology.RelChainClass
import Canon.Lemmas.CWComplex.CellularComparison.Core
import Canon.TopManifold.ROrientation

/-!
# Orientations along homeomorphisms across universes

Singular chains of finite combinations of simplices are carried along continuous maps between
spaces of different universes, compatibly with boundaries and carriers.  So a `ℤ`-orientation
passes along a homeomorphism, which brings the statements proved for spaces in `Type` to compact
manifolds in every universe.

## Main definitions

* `AlgebraicTopology.singularChainTransport`: the image of a chain under a continuous map.

## Main results

* `AlgebraicTopology.homologousRel_of_relChainClass_eq`: chains of equal classes are homologous.
* `TopManifold.ROrientation.nonempty_of_homeomorph`
-/

open CategoryTheory Simplicial Opposite Set

universe u v

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- Two cycles modulo a subset with the same class are homologous relative to it. -/
theorem homologousRel_of_relChainClass_eq {S : Set X} {d : ℕ} {z z' : singularChain X (d + 1)}
    (hz : singularChainBoundary X (d + 1) z ∈ singularChainsIn X S d)
    (hz' : singularChainBoundary X (d + 1) z' ∈ singularChainsIn X S d)
    (h : relChainClass S (d + 1) z = relChainClass S (d + 1) z') : HomologousRel S z z' := by
  obtain ⟨w, hw⟩ := (cycleClass_eq_cycleClass_iff ℤ (d + 1) _ _
    (isCycle_toRelativeChain hz) (isCycle_toRelativeChain hz')).1 h
  obtain ⟨v, rfl⟩ := toRelativeChain_surjective S (d + 2) w
  rw [← toRelativeChain_singularChainBoundary, ← map_sub, ← sub_eq_zero, ← map_sub,
    toRelativeChain_eq_zero_iff] at hw
  have key : ∀ a b c : singularChain X (d + 1), -a = c - b - (a - (b - c)) := fun a b c => by abel
  exact ⟨-v, _, hw, (map_neg _ v).trans (key _ z z')⟩

/-- The image of a chain under a continuous map, for spaces in any universes. -/
def singularChainTransport (f : C(X, Y)) (n : ℕ) : singularChain X n →ₗ[ℤ] singularChain Y n :=
  Finsupp.lmapDomain ℤ ℤ fun σ => SingularSimplex.ofMap (f.comp (SingularSimplex.toMap σ))

/-- Carriers go along. -/
theorem singularChainTransport_mem {f : C(X, Y)} {S : Set X} {T : Set Y} (hf : MapsTo f S T)
    {n : ℕ} {c : singularChain X n} (hc : c ∈ singularChainsIn X S n) :
    singularChainTransport f n c ∈ singularChainsIn Y T n := by
  classical
  rw [mem_singularChainsIn_iff] at hc ⊢
  intro τ hτ t
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
  rw [SingularSimplex.toMap_ofMap]
  exact hf (hc σ hσ t)

/-- The boundary commutes with the transport of chains. -/
theorem singularChainBoundary_transport (f : C(X, Y)) (n : ℕ) (c : singularChain X (n + 1)) :
    singularChainBoundary Y (n + 1) (singularChainTransport f (n + 1) c) =
      singularChainTransport f n (singularChainBoundary X (n + 1) c) := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [singularChainTransport, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    singularChainBoundary_single_succ, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2

/-- A relative cycle goes to a relative cycle. -/
theorem boundary_transport_mem {f : C(X, Y)} {S : Set X} {T : Set Y} (hf : MapsTo f S T)
    {d : ℕ} {c : singularChain X (d + 1)}
    (hc : singularChainBoundary X (d + 1) c ∈ singularChainsIn X S d) :
    singularChainBoundary Y (d + 1) (singularChainTransport f (d + 1) c) ∈
      singularChainsIn Y T d := by
  rw [singularChainBoundary_transport]
  exact singularChainTransport_mem hf hc

/-- Homologous chains have homologous images. -/
theorem HomologousRel.transport {f : C(X, Y)} {S : Set X} {T : Set Y} (hf : MapsTo f S T)
    {n : ℕ} {c c' : singularChain X n} (h : HomologousRel S c c') :
    HomologousRel T (singularChainTransport f n c) (singularChainTransport f n c') := by
  obtain ⟨w, u, hu, hw⟩ := h
  refine ⟨singularChainTransport f (n + 1) w, singularChainTransport f n u,
    singularChainTransport_mem hf hu, ?_⟩
  rw [singularChainBoundary_transport, hw, map_sub, map_sub]

/-- A map with a right inverse undoes the transport along it. -/
theorem singularChainTransport_leftInverse {f : C(X, Y)} {g : C(Y, X)} (h : ∀ y, f (g y) = y)
    (n : ℕ) (c : singularChain Y n) :
    singularChainTransport f n (singularChainTransport g n c) = c := by
  simp only [singularChainTransport, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  refine (Finsupp.mapDomain_congr fun σ _ => ?_).trans Finsupp.mapDomain_id
  rw [Function.comp_apply, SingularSimplex.toMap_ofMap, ← ContinuousMap.comp_assoc,
    show f.comp g = ContinuousMap.id Y from ContinuousMap.ext h, ContinuousMap.id_comp,
    SingularSimplex.ofMap_toMap]
  rfl

end AlgebraicTopology

namespace TopManifold

open AlgebraicTopology

/-- A `ℤ`-orientation passes along a homeomorphism, whatever the universes. -/
theorem ROrientation.nonempty_of_homeomorph {X : Type u} [TopologicalSpace X] {Y : Type v}
    [TopologicalSpace Y] {d : ℕ} (h : X ≃ₜ Y) (μ : ROrientation ℤ (d + 1) X) :
    Nonempty (ROrientation ℤ (d + 1) Y) := by
  let f : C(X, Y) := h
  let g : C(Y, X) := h.symm
  have hf : ∀ {y : Y}, MapsTo f ({h.symm y}ᶜ : Set X) {y}ᶜ := fun {y} x hx hxy =>
    hx (h.injective ((mem_singleton_iff.1 hxy).trans (h.apply_symm_apply y).symm))
  have hg : ∀ {y : Y}, MapsTo g ({y}ᶜ : Set Y) {h.symm y}ᶜ := fun {y} p hp hpy =>
    hp (h.symm.injective (mem_singleton_iff.1 hpy))
  choose z hzb hz using fun y : Y =>
    exists_relChainClass_eq ({h.symm y}ᶜ : Set X) d (μ.toFun (h.symm y)).val
  let val := fun y : Y =>
    relChainClass ({y}ᶜ : Set Y) (d + 1) (singularChainTransport f (d + 1) (z y))
  have hgen : ∀ y, Submodule.span ℤ {val y} = ⊤ := fun y => by
    refine eq_top_iff.2 fun κ _ => Submodule.mem_span_singleton.2 ?_
    obtain ⟨w, hwb, rfl⟩ := exists_relChainClass_eq ({y}ᶜ : Set Y) d κ
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 ((μ.toFun (h.symm y)).span_eq_top.symm ▸
      Submodule.mem_top : relChainClass _ (d + 1) (singularChainTransport g (d + 1) w) ∈ _)
    have hmb : singularChainBoundary X (d + 1) (m • z y) ∈
        singularChainsIn X {h.symm y}ᶜ d := by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (hzb y)
    have hm' : relChainClass ({h.symm y}ᶜ : Set X) (d + 1) (m • z y) =
        relChainClass _ (d + 1) (singularChainTransport g (d + 1) w) := by
      rw [← hm, relChainClass_zsmul (n := d + 1) (hzb y), hz y]
      exact (int_smul_eq_zsmul _ m _).symm
    have hrel := (homologousRel_of_relChainClass_eq hmb (boundary_transport_mem hg hwb)
      hm').transport (hf (y := y))
    rw [singularChainTransport_leftInverse h.apply_symm_apply, map_smul] at hrel
    refine ⟨m, ?_⟩
    rw [← relChainClass_eq_of_homologousRel (n := d + 1)
      (z := m • singularChainTransport f (d + 1) (z y))
      ?_ hrel, relChainClass_zsmul (n := d + 1) (boundary_transport_mem (d := d) hf (hzb y))]
    · exact int_smul_eq_zsmul _ m _
    · rw [map_smul]
      exact Submodule.smul_mem _ _ (boundary_transport_mem (d := d) hf (hzb y))
  refine ⟨⟨fun y => ⟨val y, hgen y⟩, fun y => ?_⟩⟩
  obtain ⟨U, hU, hyU, κ, -, hκ⟩ := μ.locally_consistent (h.symm y)
  obtain ⟨w, hwb, rfl⟩ := exists_relChainClass_eq Uᶜ d κ
  have hfU : MapsTo f Uᶜ (h.symm ⁻¹' U)ᶜ := fun x hx hx' =>
    hx (by simpa [f] using hx')
  set ζ := relChainClass (h.symm ⁻¹' U)ᶜ (d + 1) (singularChainTransport f (d + 1) w)
  have hres : ∀ p (hp : p ∈ h.symm ⁻¹' U),
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 hp) (d + 1)).hom ζ = val p := fun p hp => by
    rw [restrict_relChainClass (n := d + 1) (singleton_subset_iff.2 hp)
      (boundary_transport_mem (d := d) hfU hwb)]
    have hpU : h.symm p ∈ U := hp
    have hx := hκ (h.symm p) hpU
    rw [restrict_relChainClass (n := d + 1) (singleton_subset_iff.2 hpU) hwb, ← hz p] at hx
    have hwb' : singularChainBoundary X (d + 1) w ∈ singularChainsIn X {h.symm p}ᶜ d :=
      singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hpU)) d hwb
    exact relChainClass_eq_of_homologousRel (n := d + 1) (boundary_transport_mem (d := d) hf hwb')
      ((homologousRel_of_relChainClass_eq hwb' (hzb p) hx).transport hf)
  exact ⟨h.symm ⁻¹' U, hU.preimage h.symm.continuous, hyU, ζ,
    fun p hp => by rw [hres p hp]; exact hgen p, hres⟩

end TopManifold
