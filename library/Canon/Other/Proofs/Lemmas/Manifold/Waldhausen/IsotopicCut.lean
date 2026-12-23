import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.CutCore
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceIso
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.IsotopicGluing

/-!
# Isotopic rigidity passes back along a cut

A map that fixes the path classes of a set and is the identity on further points, each joined to
the set among such points, fixes the path classes of all these points. So when a homeomorphism of a
side that fixes the path classes of the edge can be moved, relative to the edge, to one that is the
identity on the closed slab of a surface, it fixes the path classes of the edge of the core, and
isotopic rigidity of the core gives that of the side.

## Main results

* `Canon.FixesPathClasses.union`, `Canon.FixesPathClasses.comap`
* `Canon.Chartwise.isIsotopicallyRigid_of_cutCore`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A B : Set X}

/-- Fixing path classes is inherited by fewer points. -/
theorem FixesPathClasses.mono (h : B ⊆ A) {f : C(X, X)} (hf : FixesPathClasses A f) :
    FixesPathClasses B f :=
  fun x hx y hy => hf x (h hx) y (h hy)

/-- Maps that fix path classes compose. -/
theorem FixesPathClasses.comp {f g : C(X, X)} (hg : FixesPathClasses A g)
    (hf : FixesPathClasses A f) : FixesPathClasses A (g.comp f) := by
  intro x hx y hy p
  obtain ⟨hfx, hfy, hfp⟩ := hf x hx y hy p
  obtain ⟨hgx, hgy, hgp⟩ := hg x hx y hy p
  refine ⟨(congrArg g hfx).trans hgx, (congrArg g hfy).trans hgy, ?_⟩
  convert ((hfp.map g).pathCast hgx.symm hgy.symm).trans hgp using 1
  exact Path.ext (funext fun t => rfl)

/-- The end of an isotopy relative to a set fixes the path classes of the set. -/
theorem IsIsotopicToIdRel.fixesPathClasses {f : X ≃ₜ X} (hf : IsIsotopicToIdRel A f) :
    FixesPathClasses A (f : C(X, X)) := by
  obtain ⟨F, -, hF0, hF1, hFA⟩ := hf
  intro x hx y hy p
  have hfix : ∀ z ∈ A, f z = z := fun z hz =>
    congrArg Prod.snd ((hF1 z).symm.trans (hFA 1 z hz))
  refine ⟨hfix x hx, hfix y hy, Nonempty.intro ?_⟩
  exact Path.Homotopy.symm
    { toFun := fun q => (F (q.1, p q.2)).2
      continuous_toFun := by fun_prop
      map_zero_left := fun t => by simp [hF0]
      map_one_left := fun t => by simp [hF1]
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · simp [hFA s x hx]
        · simp [hFA s y hy] }

/-- A map that fixes the path classes of `A` and the points of `B`, each of which is joined to `A`
in `B`, fixes the path classes of both. -/
theorem FixesPathClasses.union {f : C(X, X)} (hf : FixesPathClasses A f) (hB : EqOn f id B)
    (hj : ∀ x ∈ B, ∃ a ∈ A, JoinedIn B a x) : FixesPathClasses (A ∪ B) f := by
  have hjoin : ∀ x ∈ A ∪ B, ∃ a ∈ A, ∃ α : Path a x, ∀ t, f (α t) = α t := by
    rintro x (hx | hx)
    · exact ⟨x, hx, Path.refl x, fun _ => hf.apply_eq hx⟩
    · obtain ⟨a, ha, h⟩ := hj x hx
      exact ⟨a, ha, h.somePath, fun t => hB (h.somePath_mem t)⟩
  intro x hx y hy p
  obtain ⟨a, ha, α, hα⟩ := hjoin x hx
  obtain ⟨b, hb, β, hβ⟩ := hjoin y hy
  have hfx : f x = x := by simpa using hα 1
  have hfy : f y = y := by simpa using hβ 1
  refine ⟨hfx, hfy, ?_⟩
  obtain ⟨hfa, hfb, h⟩ := hf a ha b hb (α.trans (p.trans β.symm))
  have he : ((α.trans (p.trans β.symm)).map f.continuous).cast hfa.symm hfb.symm =
      α.trans (((p.map f.continuous).cast hfx.symm hfy.symm).trans β.symm) := by
    ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply,
      Path.symm_apply]
    split_ifs <;> simp [hα, hβ]
  rw [he, ← Path.Homotopic.Quotient.eq] at h
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h
  have h' := congrArg (fun r => (Path.Homotopic.Quotient.mk α).symm.trans
    (r.trans (Path.Homotopic.Quotient.mk β))) h
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl] at h'
  simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at h'
  exact Path.Homotopic.Quotient.eq.1 h'

/-- Fixing path classes pulls back along an injective map that is injective on path classes. -/
theorem FixesPathClasses.comap {j : C(Y, X)} (hj : Injective j)
    (hjc : ∀ x y : Y, Injective fun p : Quotient x y => p.map j) {f : C(X, X)} {g : C(Y, Y)}
    (h : ∀ y, f (j y) = j (g y)) (hf : FixesPathClasses A f) : FixesPathClasses (j ⁻¹' A) g := by
  intro x hx y hy p
  obtain ⟨hfx, hfy, hp⟩ := hf _ hx _ hy (p.map j.continuous)
  refine ⟨hj ((h x).symm.trans hfx), hj ((h y).symm.trans hfy),
    Path.Homotopic.Quotient.eq.1 (hjc x y ?_)⟩
  show (Path.Homotopic.Quotient.mk _).map j = (Path.Homotopic.Quotient.mk p).map j
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.eq]
  convert hp using 1
  exact Path.ext (funext fun t => (h _).symm)

namespace Chartwise

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]
  {k k' : N → ℝ}
  [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ k x}] [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ k x}]

/-- Isotopic rigidity passes back from the core of a π₁-injective two-sided surface, each
component of which meets the edge, when homeomorphisms that fix the path classes of the edge can
be moved relative to it to fix the closed slab. -/
theorem isIsotopicallyRigid_of_cutCore
    (hbd : manifoldBoundary 3 {x // 0 ≤ k x} = {x : {x // 0 ≤ k x} | k x = 0})
    (hk : IsCompactSide k) (hkc : IsConnected {x | 0 ≤ k x}) {S : Set {x // 0 ≤ k x}}
    (hS : IsSmoothTwoSidedSurface S) (hinj : IsPi1Injective S)
    (hmeet : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 {x // 0 ≤ k x}).Nonempty)
    (D : CutFrame S) (hk' : IsCompactSide k') (e : D.cutCore ≃ₜ {x // 0 ≤ k' x})
    (hmove : ∀ f : {x // 0 ≤ k x} ≃ₜ {x // 0 ≤ k x},
      FixesPathClasses {x : {x // 0 ≤ k x} | k x = 0} (f : C(_, _)) →
        ∃ φ, IsIsotopicToIdRel {x : {x // 0 ≤ k x} | k x = 0} φ ∧
          EqOn (f.trans φ) id (D.slab '' {p | |(p.2 : ℝ)| ≤ 1}))
    (hr : IsIsotopicallyRigid k') : IsIsotopicallyRigid k := by
  intro f hf
  have : CompactSpace {x // 0 ≤ k x} := isCompact_iff_compactSpace.1 hk.isCompact
  have : ConnectedSpace {x // 0 ≤ k x} := isConnected_iff_connectedSpace.1 hkc
  set A : Set {x // 0 ≤ k x} := {x | k x = 0}
  obtain ⟨φ, hφ, hband⟩ := hmove f hf
  suffices hg : IsIsotopicToIdRel A (f.trans φ) by
    convert hg.trans hφ.symm using 1
    ext x
    simp
  set g := f.trans φ
  set W : Set {x // 0 ≤ k x} := D.slab '' {p | |(p.2 : ℝ)| ≤ 1}
  have hgA : FixesPathClasses A (g : C(_, _)) := hφ.fixesPathClasses.comp hf
  have hfix : FixesPathClasses (A ∪ W) (g : C(_, _)) := by
    refine hgA.union hband ?_
    rintro _ ⟨⟨w, t⟩, ht, rfl⟩
    obtain ⟨y, hy, hwy⟩ := (hS.exists_joinedIn_boundary hmeet).2 w w.2
    refine ⟨D.slab (⟨y, hwy.target_mem⟩, t), hbd.le ((D.slab_mem_boundary _).2 hy), ?_⟩
    exact ⟨((hwy.joined_subtype.somePath).map (D.isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const) : Continuous fun z : S => D.slab (z, t))).symm,
      fun u => by
        exact ⟨((hwy.joined_subtype.somePath) (σ u), t), ht, rfl⟩⟩
  have hfixW : ∀ x ∈ W, g x = x := hband
  have hcore : ∀ x, x ∈ D.cutCore ↔ g x ∈ D.cutCore := fun x => by
    refine not_iff_not.1 ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := not_not.1 h
      rw [hfixW _ ⟨p, (show |(p.2 : ℝ)| < 1 from hp).le, rfl⟩]
      exact h
    · obtain ⟨p, hp, hpx⟩ := not_not.1 h
      have := hfixW _ ⟨p, (show |(p.2 : ℝ)| < 1 from hp).le, hpx⟩
      rwa [g.injective this] at h
  let gC : D.cutCore ≃ₜ D.cutCore := g.subtype hcore
  -- the map on the side of the core
  let g' : {x // 0 ≤ k' x} ≃ₜ {x // 0 ≤ k' x} := e.symm.trans (gC.trans e)
  have hcopy : ∀ x : D.cutCore, k' (e x).1 = 0 ↔ (x : {x // 0 ≤ k x}) ∈ A ∪ W := fun x => by
    rw [D.apply_eq_zero_iff_of_homeomorph_cutCore hk hbd hS.1 hk' e x, hbd]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨p, hp, hpx⟩
      exact ⟨p, (show |(p.2 : ℝ)| = 1 from hp).le, hpx⟩
    · rintro ⟨p, hp, hpx⟩
      refine ⟨p, (show |(p.2 : ℝ)| ≤ 1 from hp).antisymm (not_lt.1 fun h => x.2 ⟨p, h, hpx⟩), hpx⟩
  have hg' : FixesPathClasses {y : {x // 0 ≤ k' x} | k' y = 0} (g' : C(_, _)) := by
    refine FixesPathClasses.mono (fun y hy => ?_) (FixesPathClasses.comap
      (j := (e.symm : C({x // 0 ≤ k' x}, D.cutCore))) e.symm.injective (fun x y p q h => ?_)
      (f := (gC : C(D.cutCore, D.cutCore))) (fun y => (e.symm_apply_apply _).symm)
      (FixesPathClasses.comap (j := ⟨Subtype.val, continuous_subtype_val⟩)
        Subtype.val_injective
        (D.injective_map_cutCore hS hinj fun x hx => .inl (hmeet x hx)) (fun _ => rfl) hfix))
    · have := (hcopy (e.symm y)).1 (by rw [e.apply_symm_apply]; exact hy)
      exact this
    · exact (quotientHomeomorphEquiv e.symm rfl rfl).injective (by
        simpa [quotientHomeomorphEquiv] using h)
  have hC := (hr g' hg').conj e.symm
  refine (isIsotopicToIdRel_of_eqOn (C := D.cutCore) (B := A ∪ W) D.isClosed_cutCore
    ((isClosed_eq (hk.contMDiff.continuous.comp continuous_subtype_val) continuous_const).union
      (D.isClosed_slab_image_le hS.1 (by norm_num))) ?_ ?_ gC (fun _ => rfl) ?_).mono
        subset_union_left
  · refine eq_univ_of_forall fun x => (em (x ∈ D.cutCore)).imp id fun h => ?_
    obtain ⟨p, hp, rfl⟩ := not_not.1 h
    exact .inr ⟨p, (show |(p.2 : ℝ)| < 1 from hp).le, rfl⟩
  · rintro x (hx | hx)
    exacts [hgA.apply_eq hx, hband hx]
  · refine (?_ : IsIsotopicToIdRel (e.symm '' {y : {x // 0 ≤ k' x} | k' y = 0}) gC).mono
      fun (x : D.cutCore) (hx : (x : {x // 0 ≤ k x}) ∈ A ∪ W) =>
        show x ∈ e.symm '' {y : {x // 0 ≤ k' x} | k' y = 0} from
          ⟨e x, (hcopy x).2 hx, e.symm_apply_apply x⟩
    convert hC using 1
    ext x
    simp [g', gC]

end Chartwise

end Canon

end
