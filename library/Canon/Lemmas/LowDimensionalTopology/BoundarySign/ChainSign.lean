/-
The sign of a map between orientations given by relative chains.
-/
import Canon.Lemmas.AlgebraicTopology.LocalDetectionExcision
import Canon.Lemmas.LowDimensionalTopology.Topology.OrientationSign

/-!
# The sign of a map read off chains

An orientation of an open subspace can be given by a chain of the space: a local class is positive
when the space sees it as the chain.  An open embedding of connected subspaces that is an
injective map of the spaces near one point has sign one when that map carries the one chain to
the other there.

## Main results

* `LowDimensionalTopology.BoundarySign.hasOrientationSign_one_of_chain`.
-/

open AlgebraicTopology Set Topology

namespace LowDimensionalTopology.BoundarySign

/-- **A map that carries the chain to the chain at one point has sign one.** -/
theorem hasOrientationSign_one_of_chain {M N I J : Type} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace I] [TopologicalSpace J] [T2Space M] [T2Space N] [T2Space I] [T2Space J]
    [PreconnectedSpace I] {n : ℕ} (hn : n ≠ 0) {ι : C(I, M)} {κ : C(J, N)}
    (hκ : IsOpenEmbedding κ) {z : singularChain M n}
    {w : singularChain N n} {O : singularChain I n → I → Prop} {P : singularChain J n → J → Prop}
    (hO : IsOrientation O) (hP : IsOrientation P)
    (hOz : MapsOrientation ι O fun c x => HomologousRel {x}ᶜ c z)
    (hPw : MapsOrientation κ P fun c x => HomologousRel {x}ᶜ c w)
    {φ : C(I, J)} (hφ : IsOpenEmbedding φ) {f : C(M, N)} (hf : Function.Injective f) {q : I}
    (hfix : ∀ᶠ y in 𝓝 q, κ (φ y) = f (ι y))
    (hzw : HomologousRel {f (ι q)}ᶜ (singularChainPush n f z) w) :
    HasOrientationSign φ O P 1 := by
  have : Nonempty I := ⟨q⟩
  obtain ⟨u, hu⟩ := exists_hasOrientationSign hO hP hn hφ
  suffices h : u = 1 by rwa [← h]
  obtain ⟨W, hW, hWo, hqW⟩ := eventually_nhds_iff.1 hfix
  let j : C(W, I) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : IsOpenEmbedding j := hWo.isOpenEmbedding_subtypeVal
  have himg : j '' {(⟨q, hqW⟩ : W)} = {q} := image_singleton
  obtain ⟨N₀, hN₀, c₀, hc₀, hOc₀⟩ := hO.exists_nhds q
  obtain ⟨cW, -, hcW⟩ := exists_homologousRel_singularChainPush hj
    (K := {(⟨q, hqW⟩ : W)}) (by rw [himg]; exact isClosed_singleton) c₀ (by
      rw [himg]
      exact singularChainsIn_mono
        (compl_subset_compl.2 (singleton_subset_iff.2 (mem_of_mem_nhds hN₀))) _ hc₀)
  rw [himg] at hcW
  have hc := hO.of_homologousRel (hOc₀ q (mem_of_mem_nhds hN₀)) hcW
  have hq : κ (φ q) = f (ι q) := hW q hqW
  have h1 : HomologousRel {f (ι q)}ᶜ
      (singularChainPush n κ (u • singularChainPush n φ (singularChainPush n j cW))) w :=
    hq ▸ hPw _ _ (hu _ _ hc)
  have h2 := (hOz _ _ hc).singularChainPush_compl hf
  rw [image_singleton] at h2
  have h3 : singularChainPush n κ (singularChainPush n φ (singularChainPush n j cW)) =
      singularChainPush n f (singularChainPush n ι (singularChainPush n j cW)) := by
    simp only [← singularChainPush_comp]
    exact congrArg (fun g => singularChainPush n g cW) (ContinuousMap.ext fun y => hW y.1 y.2)
  rw [Units.smul_def, map_zsmul, h3] at h1
  have h4 : HomologousRel {f (ι q)}ᶜ ((u : ℤ) • w) w :=
    ((h2.trans hzw).zsmul (u : ℤ)).symm.trans h1
  obtain ⟨N₁, hN₁, d, -, hPd⟩ := hP.exists_nhds (φ q)
  have hd := hPd _ (mem_of_mem_nhds hN₁)
  have h5 : HomologousRel {f (ι q)}ᶜ (singularChainPush n κ d) w := hq ▸ hPw _ _ hd
  have h6 := ((h5.zsmul (u : ℤ)).trans (h4.trans h5.symm)).symm.sub_zero
  rw [← map_zsmul, ← map_sub] at h6
  have h7 : HomologousRel {φ q}ᶜ ((u : ℤ) • d - d) 0 := by
    refine homologousRel_compl_of_singularChainPush hκ (K := {φ q}) ?_ ?_
    · rw [image_singleton]; exact isClosed_singleton
    · rw [image_singleton, hq]; exact h6
  have h8 := hP.eq_zero_of_homologousRel_zsmul hn hd (k := (u : ℤ) - 1)
    (by rwa [sub_smul, one_smul])
  exact Units.ext (by rw [Units.val_one]; omega)

end LowDimensionalTopology.BoundarySign
