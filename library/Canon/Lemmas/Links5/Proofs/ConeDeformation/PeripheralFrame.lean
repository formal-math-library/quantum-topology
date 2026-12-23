import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.Bridge.Proofs.Hyperbolic.Ends
import Canon.Bridge.Proofs.Hyperbolic.FiniteVolumeInvariance
import Canon.Lemmas.Links5.Proofs.ConeDeformation.CuspFrame
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspPeripheralPair

/-!
# The cusp of a manifold with one boundary torus

Let the interior of a compact orientable manifold with one boundary torus carry a complete
hyperbolic structure. The meridian and the longitude of the torus, moved into the interior, are
generators of its cusp, and the neighbourhoods of the torus are the sets that contain a high part of
the cusp.

## Main results

* `IsCuspFrame.conj`: a conjugate of generators of a cusp in a frame.
* `exists_isCuspFrame_of_isPeripheralPair`: a peripheral pair has a frame.
-/

noncomputable section

open Hyperbolic Set Topology
open scoped MatrixGroups unitInterval

namespace Links5.ConeDeformation

/-- The closed half-line is homeomorphic to the half-open interval. -/
def halfLineHomeomorph : Ici (0 : ℝ) ≃ₜ Ico (0 : ℝ) 1 where
  toFun s := ⟨s / (1 + s), div_nonneg s.2 (add_nonneg zero_le_one s.2), by
    have := mem_Ici.1 s.2
    rw [div_lt_one (by positivity)]
    linarith⟩
  invFun r := ⟨r / (1 - r), div_nonneg r.2.1 (sub_nonneg.2 r.2.2.le)⟩
  left_inv s := Subtype.ext (by
    have := mem_Ici.1 s.2
    have : (1 + (s : ℝ)) ≠ 0 := by positivity
    field_simp
    ring)
  right_inv r := Subtype.ext (by
    have : 1 - (r : ℝ) ≠ 0 := (sub_pos.2 r.2.2).ne'
    field_simp
    ring)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_subtype_val.div
      (continuous_const.add continuous_subtype_val) fun s => ?_) _
    exact (add_pos_of_pos_of_nonneg one_pos (mem_Ici.1 s.2)).ne'
  continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.div
      (continuous_const.sub continuous_subtype_val) fun r => (sub_pos.2 r.2.2).ne') _

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- A conjugate of generators of a cusp in a frame are generators of the cusp in the moved frame. -/
theorem IsCuspFrame.conj {m l : S.Γ} {g : SL(2, ℂ)} {a b : ℂ} (h : IsCuspFrame S m l g a b)
    (δ : S.Γ) {A : SL(2, ℂ)} (hA : moebius A = δ) :
    IsCuspFrame S (δ * m * δ⁻¹) (δ * l * δ⁻¹) (A * g) a b := by
  have hA' : ∀ p : UpperHalfSpace, (A * g) • p = (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) :=
    fun p => by rw [mul_smul, ← hA]; rfl
  have key : ∀ (γ : S.Γ) (w : ℂ),
      (∀ p, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • UpperHalfSpace.shift w p) →
      ∀ p, ((δ * γ * δ⁻¹ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) ((A * g) • p) =
        (A * g) • UpperHalfSpace.shift w p := fun γ w hγ p => by
    rw [hA', hA', ← hγ]
    exact congrArg (fun q => (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
      ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) q)) (IsometryEquiv.inv_apply_self _ _)
  refine ⟨h.linearIndependent, key m a h.left, key l b h.right, fun γ hγ hne => ?_⟩
  have hball : horoball (A * g) = (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball g := by
    simp only [horoball, image_image, hA']
  rw [hball] at hne
  obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, q, hq, hpq⟩ := hne
  have h1 := h.mem_closure _ (S.Γ.mul_mem (S.Γ.mul_mem (S.Γ.inv_mem δ.2) hγ) δ.2) ⟨q, ⟨p, hp, by
    show (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ (γ ((δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p)) = q
    rw [← hpq, IsometryEquiv.inv_apply_self]⟩, hq⟩
  have h2 := Subgroup.mem_map_of_mem
    (MulAut.conj (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace)).toMonoidHom h1
  rw [MonoidHom.map_closure, image_pair] at h2
  have h3 : (MulAut.conj (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace)).toMonoidHom
      ((δ : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ * γ * (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace)) =
      γ := by
    simp [mul_assoc]
  rw [h3] at h2
  exact h2

variable {M : Type*} [TopologicalSpace M] {e : Unit → Canon.Torus → M}

/-- **A peripheral pair has a frame**: the meridian and the longitude of the boundary torus are
generators of its cusp, and the neighbourhoods of the torus given by subsets of hyperbolic space are
those whose translates contain a high part of the cusp. -/
theorem exists_isCuspFrame_of_isPeripheralPair (hM : Canon.IsCuspedHyperbolicManifold M e)
    (S : CompleteStructure (Canon.manifoldInterior 3 M)) {m l : S.Γ}
    (hml : Canon.IsPeripheralPair e S.otherHomeomorph () (otherGroupEquiv S.Γ m)
      (otherGroupEquiv S.Γ l)) :
    ∃ g a b, IsCuspFrame S m l g a b ∧ ∀ N : Set UpperHalfSpace,
      Canon.cuspRegion e S.otherHomeomorph (fun _ => UpperHalfSpace.toOther '' N) () ∈
          𝓝ˢ (range (e ())) ↔
        ∃ T, ∀ p, T < height g p → ∃ γ : S.Γ, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p ∈ N := by
  have hN := TopManifold.IsTopologicalManifold.ofOther hM.isManifold
  have : T2Space M := hN.t2Space
  have hb := hN.compl_boundary_eq_other
  have hι : IsEmbedding (Subtype.val : Canon.manifoldInterior 3 M → M) := IsEmbedding.subtypeVal
  have hr : range (Subtype.val : Canon.manifoldInterior 3 M → M) =
      (TopManifold.boundary 3 M)ᶜ := by rw [Subtype.range_coe, hb]
  have hτ := hM.isEmbedding ()
  have hbd : range (e ()) = TopManifold.boundary 3 M := by
    rw [hN.boundary_eq_other, ← hM.iUnion_range]
    exact (iUnion_const (s := range (e ()))).symm
  have : Nonempty (Canon.manifoldInterior 3 M) := ⟨S.proj (UpperHalfSpace.mk 0 1 one_pos)⟩
  have hX : Canon.IsOrientableManifold 3 (Canon.manifoldInterior 3 M) :=
    hM.isOrientable.of_isOpenEmbedding Canon.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
  have hS : S.volume < ⊤ := by
    obtain ⟨v, hv⟩ := hM.finiteVolume
    obtain ⟨S', hS'⟩ := CompleteStructure.exists_volume_eq_of_hasHyperbolicVolume hv
    exact S'.volume_lt_top_of_isOrientableManifold S hX (hS' ▸ ENNReal.ofReal_lt_top)
  obtain ⟨n, ⟨c₀⟩⟩ := S.exists_cuspBasis hX hS
  obtain ⟨g, a, b, h⟩ := c₀.isCuspBasis.exists_isCuspCoordinates
  obtain ⟨c', hc', hc0', hcb'⟩ := Manifold3.exists_collar_of_torus hN hτ hbd.subset
  obtain ⟨e', he', hce'⟩ := Manifold3.exists_isTorusEnd_of_collar hι hr hc' hcb'
  obtain ⟨i, hi⟩ := h.exists_isEndAtCusp he'
  obtain ⟨F, t₀, M', L', hproj, hequiv, hball, hgen⟩ := h.exists_lift he' hi
  -- the collar, parametrised by a half-line
  let c : C(Canon.Torus × Ici (0 : ℝ), M) :=
    ⟨fun q => c' (q.1, halfLineHomeomorph q.2), hc'.continuous.comp
      (continuous_fst.prodMk (halfLineHomeomorph.continuous.comp continuous_snd))⟩
  have hc : IsOpenEmbedding c :=
    hc'.comp (IsOpenEmbedding.id.prodMap halfLineHomeomorph.isOpenEmbedding)
  have hc0 : ∀ z, c (z, ⟨0, self_mem_Ici⟩) = e () z := fun z => by
    rw [← hc0']
    exact congrArg c' (Prod.ext rfl (Subtype.ext (zero_div _)))
  have hU : Canon.manifoldInterior 3 M = (range (e ()))ᶜ := by rw [hbd, hb]
  have hmem := fun z => Canon.CuspCollar.collar_mem hc hc0 hU z ⟨1, mem_Ici.2 zero_le_one⟩ one_pos
  obtain ⟨w, hw⟩ := Canon.CuspCollar.exists_isTorusLift hc hc0 hU S.isUniformizingGroup_orbitSpace
    hml hmem
  -- the lift of the end
  let f : C(Canon.Torus, MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3) :=
    ⟨fun z => S.otherHomeomorph (e' (z, t₀ + Real.exp 0)), S.otherHomeomorph.continuous.comp
      (he'.isOpenEmbedding.continuous.comp (by fun_prop))⟩
  have hf : f.Homotopic (Canon.CuspCollar.torus (φ := S.otherHomeomorph) hmem) := by
    refine ⟨{ toFun := fun x => S.otherHomeomorph (e' (x.2, (1 - (x.1 : ℝ)) * (t₀ + Real.exp 0)))
              continuous_toFun := S.otherHomeomorph.continuous.comp
                (he'.isOpenEmbedding.continuous.comp (by fun_prop))
              map_zero_left := fun z => ?_
              map_one_left := fun z => ?_ }⟩
    · show S.otherHomeomorph (e' (z, (1 - 0) * (t₀ + Real.exp 0))) = _
      rw [sub_zero, one_mul]
      rfl
    · refine congrArg S.otherHomeomorph (Subtype.ext ?_)
      show (e' (z, (1 - 1) * (t₀ + Real.exp 0)) : M) = c' (z, _)
      rw [hce']
      refine congrArg c' (Prod.ext rfl (Subtype.ext ?_))
      show (1 + Real.exp ((1 - 1) * (t₀ + Real.exp 0)))⁻¹ = (1 : ℝ) / (1 + 1)
      rw [sub_self, zero_mul, Real.exp_zero, one_div]
  have hw' : Canon.IsTorusLift f ⟨fun v => UpperHalfSpace.toOther (F (v.1, v.2, 0)), by fun_prop⟩
      (otherGroupEquiv S.Γ L') (otherGroupEquiv S.Γ M') := by
    refine ⟨fun x y => ⟨?_, ?_⟩, fun v => ?_⟩
    · have h1 := hequiv 1 0 x y 0
      simp only [Int.cast_one, Int.cast_zero, add_zero, zpow_one, zpow_zero, mul_one] at h1
      show UpperHalfSpace.toOther (F (x + 1, y, 0)) = _
      rw [h1]
      exact (otherGroupEquiv_smul M' _).symm
    · have h1 := hequiv 0 1 x y 0
      simp only [Int.cast_one, Int.cast_zero, add_zero, zpow_one, zpow_zero, one_mul] at h1
      show UpperHalfSpace.toOther (F (x, y + 1, 0)) = _
      rw [h1]
      exact (otherGroupEquiv_smul L' _).symm
    · refine (S.otherHomeomorph_proj _).symm.trans ?_
      rw [hproj]
      rfl
  obtain ⟨w'', hw''⟩ := hw'.exists_of_homotopic S.isUniformizingGroup_orbitSpace hf
  obtain ⟨δ', hm, hl⟩ := hw''.exists_conj S.isUniformizingGroup_orbitSpace hw
  obtain ⟨δ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ'
  have hm' : m = δ * L' * δ⁻¹ := (otherGroupEquiv S.Γ).injective (by simpa using hm)
  have hl' : l = δ * M' * δ⁻¹ := (otherGroupEquiv S.Γ).injective (by simpa using hl)
  -- the frame
  obtain ⟨A, hA⟩ := S.le_orientationPreserving_of_isOrientableManifold hX δ.2
  obtain ⟨a', b', hframe⟩ : ∃ a' b', IsCuspFrame S L' M' (g i) a' b' := by
    obtain ⟨-, -, -, a', b', h'⟩ := h.exists_cuspBasis_of_closure_eq (Equiv.refl _)
      (M := Function.update c₀.meridian i L') (L := Function.update c₀.longitude i M') fun j => by
        rcases eq_or_ne j i with rfl | hj
        · rw [Function.update_self, Function.update_self, pair_comm]
          exact hgen
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
          rfl
    have h1 := h'.shift_meridian i
    have h2 := h'.shift_longitude i
    have h3 := h'.eq_of_nonempty i i
    rw [Function.update_self] at h1 h2
    rw [Function.update_self, Function.update_self] at h3
    exact ⟨a' i, b' i, h'.linearIndependent i, h1, h2, fun γ hγ hne => (h3 γ hγ hne).2⟩
  refine ⟨A * g i, a', b', hm' ▸ hl' ▸ hframe.conj δ hA, fun N => ?_⟩
  have hAg : ∀ p : UpperHalfSpace, (A * g i) • p =
      (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) := fun p => by rw [mul_smul, ← hA]; rfl
  have hreg : ∀ x : Canon.manifoldInterior 3 M, (x : M) ∈ Canon.cuspRegion e S.otherHomeomorph
      (fun _ => UpperHalfSpace.toOther '' N) () ↔ ∃ p ∈ N, S.proj p = x := by
    intro x
    have hx : (x : M) ∉ range (e ()) := hU.subset x.2
    constructor
    · rintro (h1 | ⟨y, ⟨_, ⟨p, hp, rfl⟩, hpy⟩, hyx⟩)
      · exact absurd h1 hx
      · obtain rfl : y = x := Subtype.ext hyx
        exact ⟨p, hp, S.otherHomeomorph.injective ((S.otherHomeomorph_proj p).trans hpy)⟩
    · rintro ⟨p, hp, rfl⟩
      exact Or.inr ⟨_, ⟨_, ⟨p, hp, rfl⟩, (S.otherHomeomorph_proj p).symm⟩, rfl⟩
  rw [mem_nhdsSet_iff_exists]
  constructor
  · rintro ⟨V, hV, hτV, hVN⟩
    have := hM.compactSpace
    have hK : IsCompact ((Subtype.val : Canon.manifoldInterior 3 M → M) ⁻¹' Vᶜ) :=
      hι.isInducing.isCompact_preimage' hV.isClosed_compl.isCompact fun y hy => by
        rw [hr, ← hbd]
        exact fun h1 => hy (hτV h1)
    obtain ⟨t, ht⟩ := he'.exists_disjoint_of_isCompact hK
    obtain ⟨T, -, hT⟩ := hi.exists_cusp_subset t
    refine ⟨T, fun p hp => ?_⟩
    have h1 : S.proj p ∈ S.deepCusp (g i) T := by
      refine ⟨g i • (A * g i)⁻¹ • p, ⟨_, hp, rfl⟩, ?_⟩
      rw [← S.proj_apply_of_mem δ.2, ← hAg, smul_inv_smul]
    have h2 : (S.proj p : M) ∈ V := by
      by_contra h2
      exact disjoint_left.1 ht (hT h1) h2
    obtain ⟨q, hq, hqp⟩ := (hreg _).1 (hVN h2)
    obtain ⟨γ, hγ, hγq⟩ := S.proj_eq_iff_exists_mem.1 hqp.symm
    exact ⟨⟨γ, hγ⟩, hγq ▸ hq⟩
  · rintro ⟨T, hT⟩
    obtain ⟨t, ht⟩ := hi.exists_end_subset (max T 1) (le_max_right _ _)
    refine ⟨c' '' {q | (q.2 : ℝ) < Manifold3.collarHeight t}, hc'.isOpenMap _
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const), ?_, ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨(z, ⟨0, le_rfl, one_pos⟩), Manifold3.collarHeight_pos t, hc0' z⟩
    · rintro _ ⟨q, hq, rfl⟩
      rcases q.2.2.1.eq_or_lt with h0 | hpos
      · left
        refine ⟨q.1, ?_⟩
        rw [← hc0']
        exact congrArg c' (Prod.ext rfl (Subtype.ext h0))
      have heq := Manifold3.collarHeight_log hpos
      have h1 : c' q = e' (q.1, Real.log ((q.2 : ℝ)⁻¹ - 1)) := by rw [hce', heq]
      rw [h1, hreg]
      obtain ⟨_, ⟨p, hp, rfl⟩, hpe⟩ := ht (mem_image_of_mem e'
        (show (q.1, Real.log ((q.2 : ℝ)⁻¹ - 1)) ∈ {q | t < q.2} from by
          by_contra hle
          have := Manifold3.collarHeight_le_iff.2 (not_lt.1 hle)
          rw [heq] at this
          exact (show (q.2 : ℝ) < _ from hq).not_ge this))
      obtain ⟨γ, hγ⟩ := hT ((A * g i) • p) (by
        rw [height_smul]
        exact (le_max_left _ _).trans_lt hp)
      refine ⟨_, hγ, ?_⟩
      rw [S.proj_apply_of_mem γ.2, hAg, S.proj_apply_of_mem δ.2, hpe]

end Links5.ConeDeformation

end
