import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.BoundingClass
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapDualityClosed
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapTheoryPoint
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ModTwoCocycle

/-!
# Half dies: classes of the boundary that extend

Modulo two, the product of two classes of the boundary surface of a compact 3-manifold that extend
over the manifold is zero, as the surface bounds. By duality in the surface, if all classes extend
then there are none.

## Main results

* `Canon.subsingleton_hom_zmodTwo_of_forall_extends`
-/

noncomputable section

open Finsupp Set Topology

namespace Canon

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X]

/-- Modulo two the coboundary of the trivial twist is the sum over the faces. -/
lemma coboundary_trivial_eq_modTwoCoboundary {n : ℕ} (a : SingularSimplex X n → ZMod 2) :
    (EdgeTwist.trivial X (ZMod 2)).coboundary n a = LinkHomology.modTwoCoboundary X n a :=
  funext fun σ ↦ by
    simp [EdgeTwist.coboundary_apply, trivial_height, LinkHomology.modTwoCoboundary_apply,
      CharTwo.neg_eq]

/-- The cap product commutes with induced maps. -/
lemma cap_trivial_pushTwisted {R : Type} [CommRing R] {k j n : ℕ} (h : k + j = n) (f : C(S, X))
    (φ : SingularSimplex X k → R) (c : TwistedChains S R n) :
    (EdgeTwist.trivial X R).cap h φ (pushTwisted R f n c) =
      pushTwisted R f j ((EdgeTwist.trivial S R).cap h (fun σ ↦ φ (f.comp σ)) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a =>
    rw [← smul_single_one σ a]
    simp only [map_smul, pushTwisted_single, EdgeTwist.cap_single, EdgeTwist.realize_single,
      one_zsmul]
    rfl

/-- A cocycle modulo two that vanishes on the loops at a point is a coboundary. -/
theorem exists_coboundary_eq_of_forall_loop [PathConnectedSpace S] (s : S)
    {d : SingularSimplex S 1 → ZMod 2} (hd : LinkHomology.modTwoCoboundary S 1 d = 0)
    (hl : ∀ l : Path s s, d (Hurewicz.pathSimplex l) = 0) :
    ∃ g, (EdgeTwist.trivial S (ZMod 2)).coboundary 0 g = d := by
  obtain ⟨D, hD, hDσ⟩ := LinkHomology.exists_loopHom s hd
  have hD1 : ∀ δ, (D δ).toAdd = 0 := fun δ ↦ by
    obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective δ
    exact (hD l).trans (hl l)
  refine ⟨fun τ ↦ d (Hurewicz.pathSimplex (GroupCocycle.basePath s (τ (simplexVertex 0)))),
    funext fun σ ↦ ?_⟩
  rw [hDσ σ, hD1, coboundary_trivial_eq_modTwoCoboundary,
    LinkHomology.modTwoCoboundary_apply, Fin.sum_univ_two, face_eq_const, face_eq_const]
  exact (add_comm _ _).trans (zero_add _).symm

/-- A class modulo two of a surface on which the cup products with all classes vanish is zero;
here the products are read as values on a cap product with a fundamental cycle. -/
theorem exists_coboundary_eq_of_forall_cap_eq_zero [CompactSpace S]
    (hS : IsTopologicalManifoldWithBoundary 2 S) {z : TwistedChains S (ZMod 2) 2}
    (hz : chainBoundary S (ZMod 2) 1 z = 0)
    (hzn : ∀ s, ¬ IsRelNull (manifoldBoundary 2 S) {s} z) {a : SingularSimplex S 1 → ZMod 2}
    (ha : (EdgeTwist.trivial S (ZMod 2)).coboundary 1 a = 0)
    (h : ∀ b : SingularSimplex S 1 → ZMod 2, (EdgeTwist.trivial S (ZMod 2)).coboundary 1 b = 0 →
      linearCombination (ZMod 2) b
        ((EdgeTwist.trivial S (ZMod 2)).cap (show 1 + 1 = 2 from rfl) a z) = 0) :
    ∃ g, (EdgeTwist.trivial S (ZMod 2)).coboundary 0 g = a := by
  have := hS.t2Space
  have hμ : (EdgeTwist.trivial S (ZMod 2)).boundary 1 z ∈
      twistedWithin (ZMod 2) (manifoldBoundary 2 S) 1 := by
    rw [show (EdgeTwist.trivial S (ZMod 2)).boundary 1 z = 0 from hz]
    exact zero_mem _
  have hgen : ∀ s, IsLocalGenerator (manifoldBoundary 2 S) s z := fun s ↦ by
    obtain ⟨N, hN, g, -, hg⟩ := hS.exists_nhds_isLocalGenerator (m := 0) s
    have hgR := hS.mapCoeffs_isLocalGenerator (R := ZMod 2) (hg s (mem_of_mem_nhds hN))
    obtain ⟨c, hc⟩ := hgR.exists_smul z (Submodule.mem_sup_right hμ)
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) c with rfl | rfl
    · exact absurd (by simpa using hc) (hzn s)
    · exact hgR.of_isRelNull_sub (by simpa using (hc.sub hc).sub hc)
  refine EdgeTwist.exists_coboundary_eq_of_cap_eq_boundary hz
    ((EdgeTwist.trivial (univ : Set S) (ZMod 2)).capTheory_isAcyclicOn_univ_of_isLocalGenerator
      (m := 0) hS isOpen_univ hμ fun s _ ↦ hgen s)
    (k := 0) (j := 1) rfl ha ?_
  exact exists_boundary_eq_of_forall_coboundary_eq_zero h

/-- Half dies: if all homomorphisms to `ℤ/2` of the group of the boundary surface of a compact
3-manifold extend to the group of the manifold, then there is only the trivial one. -/
theorem subsingleton_hom_zmodTwo_of_forall_extends [CompactSpace X] [PathConnectedSpace X]
    [PathConnectedSpace S] (hX : IsTopologicalManifoldWithBoundary 3 X) (f : C(S, X))
    (hf : IsEmbedding f) (hfr : range f = manifoldBoundary 3 X) (s : S)
    (hext : ∀ χ : FundamentalGroup S s →* Multiplicative (ZMod 2),
      ∃ ψ : FundamentalGroup X (f s) →* Multiplicative (ZMod 2),
        ψ.comp (FundamentalGroup.map f s) = χ) :
    Subsingleton (FundamentalGroup S s →* Multiplicative (ZMod 2)) := by
  have := hX.t2Space
  -- the surface
  let e : manifoldBoundary 3 X ≃ₜ S :=
    (hf.toHomeomorph.trans (Homeomorph.setCongr hfr)).symm
  have := compactSpace_manifoldBoundary (n := 3) (X := X)
  have : CompactSpace S := e.compactSpace
  have : T2Space S := hf.t2Space
  have : SecondCountableTopology S := have := hX.secondCountable; hf.secondCountableTopology
  have hSi : manifoldInterior 2 S = univ := by
    rw [← image_manifoldInterior e, hX.manifoldInterior_boundary_eq_univ, image_univ,
      e.range_coe]
  have hS := isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hSi
  -- a fundamental chain and its boundary
  obtain ⟨μ, -, hμ, hμn⟩ := hX.exists_relCycle_of_isClopen isClopen_univ isCompact_univ
  rw [univ_inter, ← hfr] at hμ
  obtain ⟨z, hz⟩ := exists_pushTwisted_eq_of_range hf hμ
  have hz0 : chainBoundary S (ZMod 2) 1 z = 0 := pushTwisted_injective hf.injective <| by
    rw [map_zero, chainBoundary_pushTwisted, hz, EdgeTwist.boundary_boundary]
  have hzn : ∀ t, ¬ IsRelNull (manifoldBoundary 2 S) {t} z := fun t ⟨u, hu⟩ ↦ by
    rw [manifoldBoundary_eq_empty_iff.2 hSi, awayChains_empty_left] at hu
    have hu' := pushTwisted_mem_within f (A := {t}ᶜ) (B := {f t}ᶜ)
      (fun p hp h ↦ hp (hf.injective h)) hu
    rw [map_sub, chainBoundary_pushTwisted, hz, ← map_sub] at hu'
    have hB : f t ∈ manifoldBoundary 3 X := hfr ▸ mem_range_self t
    refine hμn (f t) trivial ?_
    have h1 := (hX.isRelAcyclic_boundary hB _ (show IsRelCycle ∅ {f t}
      (μ - pushTwisted (ZMod 2) f 3 u) by rwa [IsRelCycle, awayChains_empty_left])).of_empty
      (B := manifoldBoundary 3 X)
    have h2 : IsRelNull (manifoldBoundary 3 X) {f t} (pushTwisted (ZMod 2) f 3 u) :=
      isRelNull_of_mem (Submodule.mem_sup_right (twistedWithin_mono hfr.le
        (pushTwisted_mem_within f (A := univ) (fun p _ ↦ mem_range_self p)
          (by rw [twistedWithin_univ]; trivial))))
    simpa using h1.add h2
  -- homomorphisms as cocycles of the manifold
  have hcoc : ∀ χ : FundamentalGroup S s →* Multiplicative (ZMod 2),
      ∃ a : SingularSimplex X 1 → ZMod 2, (EdgeTwist.trivial X (ZMod 2)).coboundary 1 a = 0 ∧
        ∀ l : Path s s, (χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))).toAdd =
          a (f.comp (Hurewicz.pathSimplex l)) := fun χ ↦ by
    obtain ⟨ψ, rfl⟩ := hext χ
    obtain ⟨a, ha, hal⟩ := LinkHomology.exists_cocycle_of_hom (f s) ψ
    exact ⟨a, by rw [coboundary_trivial_eq_modTwoCoboundary, ha],
      fun l ↦ (hal (l.map f.continuous)).trans (congrArg a (ContinuousMap.ext fun _ ↦ rfl))⟩
  refine subsingleton_of_forall_eq 1 fun χ ↦ MonoidHom.ext fun γ ↦ ?_
  obtain ⟨a, ha, hal⟩ := hcoc χ
  have hac : (EdgeTwist.trivial S (ZMod 2)).coboundary 1 (fun σ ↦ a (f.comp σ)) = 0 :=
    funext fun σ ↦ (coboundary_trivial_comp f a σ).trans (congrFun ha _)
  obtain ⟨g, hg⟩ := exists_coboundary_eq_of_forall_cap_eq_zero hS hz0 hzn hac fun b hb ↦ by
    obtain ⟨A, hA, -⟩ := LinkHomology.exists_loopHom s
      (a := b) (by rw [← coboundary_trivial_eq_modTwoCoboundary, hb])
    obtain ⟨b', hb', hbl⟩ := hcoc A
    set d : SingularSimplex S 1 → ZMod 2 := fun σ ↦ b σ - b' (f.comp σ) with hd
    have hdc : LinkHomology.modTwoCoboundary S 1 d = 0 := by
      rw [← coboundary_trivial_eq_modTwoCoboundary, hd]
      refine funext fun σ ↦ ?_
      rw [show (fun σ ↦ b σ - b' (f.comp σ)) = b - fun σ ↦ b' (f.comp σ) from rfl, map_sub,
        Pi.sub_apply, hb, coboundary_trivial_comp f b' σ, hb']
      simp
    obtain ⟨G, hG⟩ := exists_coboundary_eq_of_forall_loop s hdc fun l ↦
      sub_eq_zero.2 ((hA l).symm.trans (hbl l))
    rw [show b = (fun σ ↦ b' (f.comp σ)) + (EdgeTwist.trivial S (ZMod 2)).coboundary 0 G by
      rw [hG, hd]; funext σ; simp]
    set c := (EdgeTwist.trivial S (ZMod 2)).cap (show 1 + 1 = 2 from rfl)
      (fun σ ↦ a (f.comp σ)) z with hc
    have hsplit : ∀ u v : SingularSimplex S 1 → ZMod 2, linearCombination (ZMod 2) (u + v) c =
        linearCombination (ZMod 2) u c + linearCombination (ZMod 2) v c := fun u v ↦ by
      simp [linearCombination_apply, Finsupp.sum, mul_add, Finset.sum_add_distrib]
    rw [hsplit, ← EdgeTwist.linearCombination_boundary]
    have hc0 : chainBoundary S (ZMod 2) 0 c = 0 := by
      have := (EdgeTwist.trivial S (ZMod 2)).boundary_cap (k := 1) (m := 0)
        (fun σ ↦ a (f.comp σ)) z
      rw [show (EdgeTwist.trivial S (ZMod 2)).boundary (1 + 0) z = 0 from hz0,
        EdgeTwist.trivial_inv, hac, map_zero, map_zero, LinearMap.zero_apply, sub_zero,
        smul_zero] at this
      exact this
    rw [show (EdgeTwist.trivial S (ZMod 2)).boundary 0 c = 0 from hc0, map_zero, add_zero]
    have hpush : linearCombination (ZMod 2) (fun σ ↦ b' (f.comp σ)) c =
        linearCombination (ZMod 2) b' (pushTwisted (ZMod 2) f 1 c) := by
      rw [pushTwisted, lmapDomain_apply, linearCombination_mapDomain]
      rfl
    rw [hpush, hc, ← cap_trivial_pushTwisted, hz]
    have hbd := (EdgeTwist.trivial X (ZMod 2)).boundary_cap (k := 1) (m := 1) a μ
    rw [EdgeTwist.trivial_inv, ha, map_zero, LinearMap.zero_apply, sub_zero] at hbd
    have hval := congrArg (linearCombination (ZMod 2) b') hbd
    rw [EdgeTwist.linearCombination_boundary, hb', map_smul] at hval
    simpa [linearCombination_apply, eq_comm] using hval
  -- the values on loops vanish
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  refine Multiplicative.toAdd.injective ((hal l).trans ?_)
  show (fun σ ↦ a (f.comp σ)) (Hurewicz.pathSimplex l) = 0
  rw [← hg]
  have h := (EdgeTwist.trivial S (ZMod 2)).linearCombination_boundary g
    (single (Hurewicz.pathSimplex l) 1)
  rw [trivial_boundary_pathSimplex, sub_self, map_zero, linearCombination_single, one_smul] at h
  exact h.symm

end Canon
