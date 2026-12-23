/-
Manifolds built from matching blueprints are homeomorphic.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BlueprintParts
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.BuiltPlanes
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.EndMove
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.EndSign
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.Regluing

/-!
# Matching blueprints

A homeomorphism of cores of one sign with matching labels and pairs is moved, one end at a time,
until it carries each end to the end of the matching band up to the reflection of the disc.  The
two reflections of a band agree by the sign, so it extends over the bands.

## Main results

* `LowDimensionalTopology.Blueprint.glues`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Topology Function AlgebraicTopology
open Canon (manifoldBoundary manifoldInterior IsTopologicalManifoldWithBoundary)
open scoped ComplexConjugate

noncomputable section

namespace LowDimensionalTopology

open CylinderPush (Disc)

/-- Two families with one multiset of values differ by a bijection of the indices. -/
theorem exists_equiv_of_map_eq {α β γ : Type*} [Fintype α] [Fintype β] {f : α → γ} {g : β → γ}
    (h : (Finset.univ : Finset α).val.map f = (Finset.univ : Finset β).val.map g) :
    ∃ π : α ≃ β, ∀ a, g (π a) = f a := by
  classical
  have hc : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := fun c => by
    have h' := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at h'
    simp only [Fintype.card_subtype]
    convert h' using 2 <;> simp [Finset.card_def, eq_comm]
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c),
    Equiv.ofFiberEquiv_map fun c => Fintype.equivOfCardEq (hc c)⟩

/-- The reflection of the unit disc. -/
def conjDisc : Disc ≃ₜ Disc :=
  Complex.conjLIE.toHomeomorph.subtype fun z => by simp

namespace Blueprint

variable {X Y ι κ : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The label at an end. -/
def endLabel {V : Type} {m : ℕ} (g : Fin m → V × V) (k : Fin m × Bool) : V :=
  if k.2 then (g k.1).1 else (g k.1).2

/-- The end of a band is in the component of its label. -/
theorem exists_mem_endLabel {K V : Type} [TopologicalSpace K] {P : Blueprint K V ι}
    {D : DiscSystem X} {φ : K ≃ₜ D.core} {g : Fin D.num → V × V}
    (hends : ∀ i (z : Disc) (s : Bool), ∃ x ∈ P.vert (if s then (g i).1 else (g i).2),
      (φ x : X) = D.band (i, z, if s then 1 else -1)) (k : D.Side) (z : Disc) :
    ∃ x ∈ P.vert (endLabel g k), (φ x : X) = D.band (k.1, z, DiscSystem.height k.2) :=
  hends k.1 z k.2

/-- The orientation of a core read in the manifold. -/
theorem mapsOrientation_symm_core {K V : Type} [TopologicalSpace K] [T2Space X]
    {hX : IsTopologicalManifoldWithBoundary 3 X}
    {O : singularChain (manifoldInterior 3 X) 3 → manifoldInterior 3 X → Prop}
    (hO : IsOrientation O) {P : Blueprint K V ι} (hP : P.IsProper) {D : DiscSystem X}
    {φ : K ≃ₜ D.core}
    (hφ : HasOrientationSign ((D.coreInteriorMap hX).comp (interiorMap φ)) P.orient O 1) :
    MapsOrientation (interiorMap φ.symm) (pullbackOrientation (D.coreInteriorMap hX) O)
      P.orient :=
  mapsOrientation_of_inverse hP.isOrientation
    (hO.pullback (D.isOpenEmbedding_coreInteriorMap hX).isLocalHomeomorph) (f := interiorMap φ)
    (fun _ => Subtype.ext (φ.symm_apply_apply _)) (fun _ => Subtype.ext (φ.apply_symm_apply _))
    (mapsOrientation_pullback (D.coreInteriorMap_injective hX) (hasOrientationSign_one_iff.1 hφ))

/-- **Manifolds built from matching blueprints are homeomorphic.** -/
theorem glues {hX : IsTopologicalManifoldWithBoundary 3 X}
    {O : singularChain (manifoldInterior 3 X) 3 → manifoldInterior 3 X → Prop} {col : ι → Set X}
    {hY : IsTopologicalManifoldWithBoundary 3 Y}
    {O' : singularChain (manifoldInterior 3 Y) 3 → manifoldInterior 3 Y → Prop} {col' : κ → Set Y}
    (hO : IsOrientation O) (hO' : IsOrientation O') : Glues hX O col hY O' col' := by
  classical
  intro K L V W _ _ _ _ P Q h σ e hP hQ hbP hbQ hsign hvert hedges
  have := hX.t2Space
  have := hY.t2Space
  obtain ⟨D, φ, g, hφ, -, hg, hends⟩ := hbP
  obtain ⟨E, φ', g', hφ', -, hg', hends'⟩ := hbQ
  obtain ⟨π, hπ⟩ := exists_equiv_of_map_eq (f := Prod.map σ σ ∘ g) (g := g') (by
    rw [← Multiset.map_map, ← hg, ← hedges, hg'])
  have := hQ.compactSpace
  have := hQ.isManifold.t2Space
  let pD := D.corePlane hX φ
  let pE : D.Side → ℂ → manifoldBoundary 3 L := fun k => E.corePlane hY φ' (π k.1, k.2)
  have hlab : ∀ k : D.Side, endLabel g' (π k.1, k.2) = σ (endLabel g k) := fun k => by
    obtain ⟨i, s⟩ := k
    cases s <;> simp [endLabel, hπ]
  have hpD : ∀ k, range (pD k) ⊆ Subtype.val ⁻¹' P.vert (endLabel g k) := fun k =>
    hP.range_corePlane_subset D hX φ (exists_mem_endLabel hends k)
  have hpE : ∀ k, range (pE k) ⊆ Subtype.val ⁻¹' Q.vert (σ (endLabel g k)) := fun k =>
    hlab k ▸ hQ.range_corePlane_subset E hY φ' (exists_mem_endLabel hends' (π k.1, k.2))
  have hEdisj : ∀ k l, (range (pE k) ∩ range (pE l)).Nonempty → k = l := by
    rintro k l ⟨x, ⟨w, hw⟩, ⟨w', hw'⟩⟩
    have := E.eq_of_corePlane_eq hY φ' (hw.trans hw'.symm)
    exact Prod.ext (π.injective (Prod.ext_iff.1 this).1) (Prod.ext_iff.1 this).2
  have huniq : ∀ {v w : W} {x : L}, x ∈ Q.vert v → x ∈ Q.vert w → v = w := fun {v w x} hv hw =>
    by_contra fun hne => disjoint_left.1 (hQ.isColouring.disjoint hne) hv hw
  -- the ends are placed one at a time
  have hall : ∀ T : Finset D.Side, ∃ h' : K ≃ₜ L,
      HasOrientationSign (interiorMap h') P.orient Q.orient e ∧
      (∀ v, MapsTo h' (P.vert v) (Q.vert (σ v))) ∧
      ∀ k ∈ T, ∃ r : ℂ → ℂ, (r = id ∨ r = conj) ∧
        ∀ z, ‖z‖ ≤ 1 → h' (pD k z) = pE k (r z) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨h, hsign, fun v x hx => (hvert v).le (mem_image_of_mem h hx), by simp⟩
    | insert k T hk ih =>
      obtain ⟨h', hs, hmaps, hT⟩ := ih
      let v' := σ (endLabel g k)
      set U : Set (manifoldBoundary 3 L) :=
        Subtype.val ⁻¹' Q.vert v' \ ⋃ l ∈ T, pE l '' closedBall 0 1 with hU
      have hUo : IsOpen U := (hQ.isColouring.isOpen_preimage v').sdiff
        (isClosed_biUnion_finset fun l _ =>
          ((isCompact_closedBall 0 1).image
            (E.isOpenEmbedding_corePlane hY φ' _).continuous).isClosed)
      have hvc : IsPreconnected (Subtype.val ⁻¹' Q.vert v' : Set (manifoldBoundary 3 L)) := by
        refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
        rw [image_preimage_eq_of_subset]
        · exact (hQ.isConnected v').isPreconnected
        · rw [Subtype.range_coe, ← hQ.isColouring.iUnion_eq]
          exact subset_iUnion Q.vert v'
      have hUc : IsPreconnected U := isPreconnected_diff_discs hvc T
        (fun l => E.isOpenEmbedding_corePlane hY φ' _) hEdisj fun l _ => by
          by_cases hl : σ (endLabel g l) = v'
          · exact Or.inl (hl ▸ hpE l)
          · exact Or.inr (disjoint_left.2 fun x hx hx' => hl (huniq (hpE l hx) hx'))
      have hf : range (boundaryMap h' ∘ pD k) ⊆ U := by
        rintro _ ⟨w, rfl⟩
        refine ⟨hmaps _ (hpD k ⟨w, rfl⟩), fun hmem => ?_⟩
        simp only [mem_iUnion] at hmem
        obtain ⟨l, hl, z, hz, hze⟩ := hmem
        obtain ⟨r, hr, hre⟩ := hT l hl
        have hrz : ‖r z‖ ≤ 1 := by
          rcases hr with rfl | rfl <;> simpa using mem_closedBall_zero_iff.1 hz
        have hrr : r (r z) = z := by rcases hr with rfl | rfl <;> simp
        have h1 : h' (pD k w) = h' (pD l (r z)) := by
          rw [hre (r z) hrz, hrr]
          exact (congrArg Subtype.val hze).symm
        exact hk (D.eq_of_corePlane_eq hX φ (Subtype.ext (h'.injective h1)) ▸ hl)
      have hgU : range (pE k) ⊆ U := fun x hx => by
        refine ⟨hpE k hx, fun hmem => ?_⟩
        simp only [mem_iUnion] at hmem
        obtain ⟨l, hl, hxl⟩ := hmem
        exact hk (hEdisj k l ⟨x, hx, image_subset_range _ _ hxl⟩ ▸ hl)
      obtain ⟨ψ, r, hr, hψ, hfix, hkeep, hψs⟩ := exists_homeomorph_disc_move hQ.isManifold
        hQ.isOrientation hUo hUc
        ((boundaryMap h').isOpenEmbedding.comp (D.isOpenEmbedding_corePlane hX φ k))
        (E.isOpenEmbedding_corePlane hY φ' _) hf hgU
      refine ⟨h'.trans ψ, ?_, fun v x hx => ?_, fun l hl => ?_⟩
      · have := hs.comp hψs
        rwa [one_mul, ← interiorMap_trans] at this
      · have hy := hmaps v hx
        have hb : h' x ∈ manifoldBoundary 3 L :=
          hQ.isColouring.iUnion_eq.le (mem_iUnion.2 ⟨_, hy⟩)
        show ψ (h' x) ∈ Q.vert (σ v)
        by_cases hxU : (⟨h' x, hb⟩ : manifoldBoundary 3 L) ∈ U
        · obtain ⟨q, hq, hqe⟩ := hkeep _ hxU
          rw [show ψ (h' x) = (q : L) from hqe, huniq hy hxU.1]
          exact hq.1
        · rwa [show ψ (h' x) = h' x from hfix _ hxU]
      · rcases Finset.mem_insert.1 hl with rfl | hl
        · exact ⟨r, hr, hψ⟩
        · obtain ⟨r', hr', hre⟩ := hT l hl
          refine ⟨r', hr', fun z hz => ?_⟩
          have hrz : ‖r' z‖ ≤ 1 := by rcases hr' with rfl | rfl <;> simpa using hz
          show ψ (h' (pD l z)) = _
          rw [hre z hz]
          exact hfix _ fun hmem => hmem.2 (mem_biUnion (Finset.mem_coe.2 hl)
            ⟨r' z, mem_closedBall_zero_iff.2 hrz, rfl⟩)
  obtain ⟨h', hs, -, hT⟩ := hall Finset.univ
  choose r hr hre using fun k => hT k (Finset.mem_univ k)
  let k₀ : D.core ≃ₜ E.core := φ.symm.trans (h'.trans φ')
  have hk₀ : HasOrientationSign ((E.coreInteriorMap hY).comp (interiorMap k₀))
      (pullbackOrientation (D.coreInteriorMap hX) O) O' e := by
    have h1 := (hasOrientationSign_one_iff.2 (mapsOrientation_symm_core hO hP hφ)).comp
      (hs.comp hφ')
    rwa [one_mul, mul_one, show (((E.coreInteriorMap hY).comp (interiorMap φ')).comp
      (interiorMap h')).comp (interiorMap φ.symm) =
        (E.coreInteriorMap hY).comp (interiorMap k₀) from
          ContinuousMap.ext fun x => Subtype.ext rfl] at h1
  have hkend : ∀ (k : D.Side) (z : Disc) (hp : D.band (k.1, z, DiscSystem.height k.2) ∈ D.core)
      (hz : r k z ∈ closedBall 0 1), (k₀ ⟨D.band (k.1, z, DiscSystem.height k.2), hp⟩ : Y) =
        E.band (π k.1, ⟨r k z, hz⟩, DiscSystem.height k.2) := by
    intro k z hp hz
    have hzn := mem_closedBall_zero_iff.1 z.2
    have h1 : φ.symm ⟨D.band (k.1, z, DiscSystem.height k.2), hp⟩ = (pD k z : K) :=
      φ.symm_apply_eq.2 (Subtype.ext (D.coe_apply_corePlane hX φ k hzn).symm)
    show (φ' (h' (φ.symm _)) : Y) = _
    rw [h1, hre k z hzn]
    exact E.coe_apply_corePlane hY φ' (π k.1, k.2) (mem_closedBall_zero_iff.1 hz)
  have hagree : ∀ i, r (i, true) = r (i, false) := fun i =>
    D.reflection_eq E hX hY hO hO' hk₀ (i := i) (j := π i) (r := fun b => r (i, b))
      (fun b => hr (i, b)) fun b z hp hz => hkend (i, b) z hp hz
  refine D.nonempty_homeomorph_of_ends E k₀ π
    (fun i => if r (i, true) = id then Homeomorph.refl Disc else conjDisc) ?_
  rintro ⟨i, z, t⟩ ht hp
  obtain ⟨b, rfl⟩ : ∃ b, t = DiscSystem.height b := by
    rcases (abs_eq zero_le_one).1 ht with rfl | rfl
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  have hb : r (i, b) = r (i, true) := by cases b <;> simp [hagree i]
  have hz : r (i, b) z ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff]
    rcases hr (i, b) with h | h <;> simpa [h] using mem_closedBall_zero_iff.1 z.2
  rw [hkend (i, b) z hp hz]
  refine congrArg E.band (Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl))
  show r (i, b) z = _
  rw [hb]
  rcases hr (i, true) with h | h
  · rw [if_pos h, h]
    rfl
  · rw [if_neg, h]
    · rfl
    · rw [h]
      intro h'
      have := congrFun h' Complex.I
      norm_num [Complex.ext_iff] at this

end Blueprint

end LowDimensionalTopology

end
